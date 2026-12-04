/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KHessianIntegral

import PaperLib.Analysis.NonlinearPotentialPDE.KHW.KrylovHarnack
import PaperLib.Analysis.NonlinearPotentialPDE.KHW.MatrixConeRep
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Interior Evans–Krylov $C^{2,\alpha}$ Regularity

This module proves the interior Evans–Krylov $C^{2,\alpha_0}$ a priori estimate on concentric
balls $B(x_0, R) \subset B(x_0, 2R)$ for $C^2$ solutions of concave uniformly elliptic fully
nonlinear equations $F(D^2 u(x)) = g(x)$ (Gilbarg–Trudinger Theorem 17.14), together with its
matrix-shifted interior generalization $F(D^2 u(x) + \Phi(x)) = g(x)$ and global $\mathbb{R}^N$
scalar-shift corollary $F(D^2 u(x) + \phi(x) I) = g(x)$. The proof combines Gilbarg–Trudinger
Lemma 17.13 (`MatrixConeRep`), a localized finite-difference Krylov–Safonov Weak Harnack
inequality (`KrylovHarnack`), hole-filling oscillation contraction, and dyadic iteration.

## Main declarations

* `PaperLib.Analysis.NonlinearPotentialPDE.KHW.exists_evansKrylov_interior_holder_add_matrix`:
  interior Evans–Krylov $C^{2,\alpha_0}$ estimate on concentric balls $B(x_0, R) \subset B(x_0, 2R)$
  for $F(D^2 u(x) + \Phi(x)) = g(x)$.
* `PaperLib.Analysis.NonlinearPotentialPDE.KHW.exists_evansKrylov_interior_holder`: canonical
  interior Evans–Krylov $C^{2,\alpha_0}$ estimate on concentric balls $B(x_0, R) \subset B(x_0, 2R)$
  for $F(D^2 u(x)) = g(x)$.
* `PaperLib.Analysis.NonlinearPotentialPDE.KHW.exists_evansKrylov_global_holder`: global
  $\mathbb{R}^N$ Evans–Krylov $C^{2,\alpha_0}$ corollary for $F(D^2 u(x) + \phi(x) I) = g(x)$.

## Source correspondence

* D. Gilbarg & N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 17.14.
* L. A. Caffarelli & X. Cabré, *Fully Nonlinear Elliptic Equations*, Chapter 6.
* L. C. Evans, *Classical solutions of fully nonlinear, convex, second-order elliptic equations*,
  Comm. Pure Appl. Math. 35 (1982), 333–363.
* N. V. Krylov, *Boundedly inhomogeneous elliptic and parabolic equations*,
  Izv. Akad. Nauk SSSR Ser. Mat. 46 (1982), 487–523.
-/

noncomputable section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace
open TauCeti.PDE

namespace PaperLib.Analysis.NonlinearPotentialPDE.KHW

section InteriorEvansKrylov

/-- Subadditivity of `t ↦ t ^ p` for `0 < p ≤ 1` and `0 ≤ a, b`. -/
private lemma rpow_add_le_add_rpow {p a b : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ p ≤ a ^ p + b ^ p := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
  · simp [show a = 0 by linarith, show b = 0 by linarith, hp0.ne']
  · have hdiv : a / (a + b) + b / (a + b) = 1 := by field_simp [hpos.ne']
    have hpow : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ≤ t ^ p := fun t ht0 ht1 ↦ by
      rcases eq_or_lt_of_le ht0 with h | h
      · rw [← h, Real.zero_rpow hp0.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge h ht1 hp1
    have hsum : 1 ≤ (a / (a + b)) ^ p + (b / (a + b)) ^ p := by
      linarith [hpow _ (div_nonneg ha hpos.le) ((div_le_one hpos).mpr (by linarith)),
        hpow _ (div_nonneg hb hpos.le) ((div_le_one hpos).mpr (by linarith))]
    rw [Real.div_rpow ha hpos.le, Real.div_rpow hb hpos.le, ← add_div,
      le_div_iff₀ (Real.rpow_pos_of_pos hpos p), one_mul] at hsum
    exact hsum

/-- Finset subadditivity of `t ↦ t ^ p` for `0 < p ≤ 1`. -/
private lemma rpow_sum_le_sum_rpow {ι : Type*} (s : Finset ι) {f : ι → ℝ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i) ^ p ≤ ∑ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hp0.ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rpow_add_le_add_rpow hp0 hp1 (hf a (Finset.mem_insert_self a s))
      (Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).trans
      (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Reverse power-sum bound: for `0 < p` and nonnegative `f`,
`∑ i ∈ s, (f i) ^ p ≤ (s.card : ℝ) * (∑ i ∈ s, f i) ^ p`. -/
private lemma sum_rpow_le_card_mul_rpow_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ} {p : ℝ}
    (hp0 : 0 < p) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ p ≤ (s.card : ℝ) * (∑ i ∈ s, f i) ^ p :=
  (Finset.sum_le_sum fun i hi ↦ Real.rpow_le_rpow (hf i hi) (Finset.single_le_sum hf hi)
    hp0.le).trans_eq (by simp [nsmul_eq_mul])

/-- Continuity of `y ↦ γᵀ (euclidHessian u y) γ` on an open set where `u` is `C²`. -/
private lemma continuousOn_hessian_dir {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (γ : EuclideanSpace ℝ (Fin N)) :
    ContinuousOn (fun y ↦ γ.ofLp ⬝ᵥ (euclidHessian u y *ᵥ γ.ofLp)) U := by
  have hsum : ∀ {s : Finset (Fin N)} {f : Fin N → EuclideanSpace ℝ (Fin N) → ℝ},
      (∀ k ∈ s, ContinuousOn (f k) U) → ContinuousOn (fun y ↦ ∑ k ∈ s, f k y) U := by
    intro s; induction s using Finset.induction_on with
    | empty => intro _ _; simpa using continuousOn_const
    | insert a s ha ih =>
      intro f hf
      convert (hf a (Finset.mem_insert_self a s)).add
        (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)) using 1
      ext y; exact Finset.sum_insert ha
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine hsum fun i _ ↦ hsum fun j _ ↦ continuousOn_const.mul (ContinuousOn.mul (fun y hy ↦
    (lpv_cda_hessMat_apply (n := 0) (hu.contDiffAt (hU.mem_nhds hy)) i j
      ).continuousAt.continuousWithinAt) continuousOn_const)

/-- Local mean-value identity for centered second difference quotients on an open set `s`. -/
private lemma secondDiff_eq_hessian_quad_on {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin N))} (hs : IsOpen s) (hu : ContDiffOn ℝ 2 u s)
    (x γ : EuclideanSpace ℝ (Fin N)) {h : ℝ} (hh : 0 < h)
    (hseg : ∀ t ∈ Icc (-h) h, x + t • γ ∈ s) :
    ∃ θ ∈ Ioo (-h) h,
      (u (x + h • γ) - 2 * u x + u (x - h • γ)) / h ^ 2 =
        γ.ofLp ⬝ᵥ (euclidHessian u (x + θ • γ) *ᵥ γ.ofLp) := by
  let ψ : ℝ → ℝ := fun t ↦ u (x + t • γ)
  let ψ' : ℝ → ℝ := fun t ↦ fderiv ℝ u (x + t • γ) γ
  let ψ'' : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ u) (x + t • γ) γ γ
  have hline : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ x + r • γ) γ t := fun t ↦ by
    simpa using (hasDerivAt_id t).smul_const γ |>.const_add x
  have hcd_at : ∀ t ∈ Icc (-h) h, ContDiffAt ℝ 2 u (x + t • γ) := fun t ht ↦
    hu.contDiffAt (hs.mem_nhds (hseg t ht))
  have hψ1 : ∀ t ∈ Icc (-h) h, HasDerivAt ψ (ψ' t) t := fun t ht ↦
    (((hcd_at t ht).differentiableAt two_ne_zero).hasFDerivAt).comp_hasDerivAt t (hline t)
  have hψ2 : ∀ t ∈ Icc (-h) h, HasDerivAt ψ' (ψ'' t) t := fun t ht ↦ by
    have hdf := (((hcd_at t ht).fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hline t)
    simpa [ψ', ψ'', Function.comp_def] using hdf.clm_apply (hasDerivAt_const t γ)
  let η : ℝ → ℝ := fun t ↦ ψ t - ψ (t - h)
  have hη : ∀ t ∈ Icc 0 h, HasDerivAt η (ψ' t - ψ' (t - h)) t := fun t ht ↦
    (hψ1 t ⟨by linarith [ht.1], ht.2⟩).sub (by
      simpa [Function.comp_def, mul_one] using (hψ1 (t - h)
        ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp t ((hasDerivAt_id t).sub_const h))
  obtain ⟨r, hr, hslope1⟩ := exists_hasDerivAt_eq_slope η (fun t ↦ ψ' t - ψ' (t - h)) hh
    (fun t ht ↦ (hη t ht).continuousAt.continuousWithinAt) (fun t ht ↦ hη t ⟨ht.1.le, ht.2.le⟩)
  have hr_sub : Icc (r - h) r ⊆ Icc (-h) h := fun t ht ↦
    ⟨by linarith [hr.1, ht.1], by linarith [hr.2, ht.2]⟩
  obtain ⟨θ, hθ, hslope2⟩ := exists_hasDerivAt_eq_slope ψ' ψ'' (by linarith : r - h < r)
    (fun t ht ↦ (hψ2 t (hr_sub ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦ hψ2 t (hr_sub ⟨ht.1.le, ht.2.le⟩))
  have hθ_mem : θ ∈ Ioo (-h) h := ⟨by linarith [hr.1, hθ.1], by linarith [hr.2, hθ.2]⟩
  refine ⟨θ, hθ_mem, ?_⟩
  rw [← fderiv_fderiv_eq_dotProduct_hessianMatrix (hcd_at θ ⟨hθ_mem.1.le, hθ_mem.2.le⟩) γ γ]
  have hlhs : (u (x + h • γ) - 2 * u x + u (x - h • γ)) / h ^ 2 =
      (ψ h - 2 * ψ 0 + ψ (-h)) / h ^ 2 := by
    simp only [ψ, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg]
  have h1 : ψ h - 2 * ψ 0 + ψ (-h) = η h - η 0 := by simp only [η, sub_self, zero_sub]; ring
  have h2 : η h - η 0 = h * (ψ' r - ψ' (r - h)) := by
    rw [sub_zero] at hslope1; linarith [(eq_div_iff hh.ne').mp hslope1]
  have h3 : ψ' r - ψ' (r - h) = h * ψ'' θ := by
    rw [show r - (r - h) = h by ring] at hslope2; linarith [(eq_div_iff hh.ne').mp hslope2]
  rw [hlhs]; change (ψ h - 2 * ψ 0 + ψ (-h)) / h ^ 2 = ψ'' θ
  rw [h1, h2, h3]; field_simp [hh.ne']

/-- Local Weak Harnack inequality for directional Hessian defects `M_γ(32 √N R) - ∂_{γγ} u`
on `ball x₀ R`, requiring `u ∈ C²(ball x₀ (32 √N R + δ₀))` and uniform ellipticity on
`ball x₀ (32 √N R)`. -/
private lemma weakHarnack_hessian_dir_ball (N : ℕ) [NeZero N] {κ : ℝ} (hκ : 0 < κ) :
    ∃ C_W p₀ : ℝ, 0 < C_W ∧ 0 < p₀ ∧ p₀ ≤ 1 / 2 ∧
      ∀ ⦃lam Lam R δ₀ K₀ : ℝ⦄ ⦃x₀ γ : EuclideanSpace ℝ (Fin N)⦄
        ⦃a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ⦄
        ⦃u : EuclideanSpace ℝ (Fin N) → ℝ⦄,
        0 < R → 0 < δ₀ → 0 ≤ K₀ → ‖γ‖ = 1 →
        UniformlyEllipticOn (ball x₀ (32 * √(N : ℝ) * R)) a lam Lam → Lam ≤ κ * lam →
        ContDiffOn ℝ 2 u (ball x₀ (32 * √(N : ℝ) * R + δ₀)) →
        (∀ h : ℝ, 0 < h → h < δ₀ → ∀ x ∈ ball x₀ (32 * √(N : ℝ) * R),
          -K₀ ≤ ∑ i, ∑ j, a x i j *
            fderiv ℝ (fderiv ℝ (fun y ↦
              (u (y + h • γ) - 2 * u y + u (y - h • γ)) / h ^ 2)) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) →
        let uγ : EuclideanSpace ℝ (Fin N) → ℝ :=
          fun y ↦ γ.ofLp ⬝ᵥ (euclidHessian u y *ᵥ γ.ofLp)
        let Mbig : ℝ := sSup (uγ '' closedBall x₀ (32 * √(N : ℝ) * R))
        let Msmall : ℝ := sSup (uγ '' closedBall x₀ R)
        (volume (ball x₀ R)).toReal⁻¹ * (∫ x in ball x₀ R, (Mbig - uγ x) ^ p₀) ≤
          (C_W * (Mbig - Msmall + R ^ 2 * K₀ / lam)) ^ p₀ := by
  obtain ⟨C_W, p₀, hC_W, hp₀_pos, hp₀_half, hWH⟩ := exists_weakHarnack_ball N hκ
  refine ⟨C_W, p₀, hC_W, hp₀_pos, hp₀_half, ?_⟩
  intro lam Lam R δ₀ K₀ x₀ γ a u hR hδ₀ hK₀ hγ ha hLam hu hsub
  set ρ : ℝ := 32 * √(N : ℝ)
  have hN_pos : 0 < N := NeZero.pos N
  have hsqN : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hN_pos)
  have hρ_gt : 1 < ρ := by dsimp only [ρ]; nlinarith
  have hρR_pos : 0 < ρ * R := by positivity
  let U : Set (EuclideanSpace ℝ (Fin N)) := ball x₀ (ρ * R + δ₀)
  let Umid : Set (EuclideanSpace ℝ (Fin N)) := closedBall x₀ (ρ * R + δ₀ / 2)
  have hU_open : IsOpen U := isOpen_ball
  have hUmid_sub : Umid ⊆ U := closedBall_subset_ball (by linarith)
  let uγ : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ γ.ofLp ⬝ᵥ (euclidHessian u y *ᵥ γ.ofLp)
  have huγ_contOn : ContinuousOn uγ U := continuousOn_hessian_dir hU_open hu γ
  have huγ_cont_mid : ContinuousOn uγ Umid := huγ_contOn.mono hUmid_sub
  have hcball_big_sub : closedBall x₀ (ρ * R) ⊆ Umid := closedBall_subset_closedBall (by linarith)
  have hcball_small_sub : closedBall x₀ R ⊆ closedBall x₀ (ρ * R) :=
    closedBall_subset_closedBall (by nlinarith)
  set Mbig : ℝ := sSup (uγ '' closedBall x₀ (ρ * R))
  set Msmall : ℝ := sSup (uγ '' closedBall x₀ R)
  have hbig_ne : (uγ '' closedBall x₀ (ρ * R)).Nonempty :=
    ⟨uγ x₀, x₀, mem_closedBall_self hρR_pos.le, rfl⟩
  have hbig_bdd : BddAbove (uγ '' closedBall x₀ (ρ * R)) :=
    ((isCompact_closedBall x₀ (ρ * R)).image_of_continuousOn
      (huγ_cont_mid.mono hcball_big_sub)).bddAbove
  have hsmall_ne : (uγ '' closedBall x₀ R).Nonempty := ⟨uγ x₀, x₀, mem_closedBall_self hR.le, rfl⟩
  have hsmall_bdd : BddAbove (uγ '' closedBall x₀ R) :=
    ((isCompact_closedBall x₀ R).image_of_continuousOn
      (huγ_cont_mid.mono (hcball_small_sub.trans hcball_big_sub))).bddAbove
  have hbig_ge : ∀ y ∈ closedBall x₀ (ρ * R), uγ y ≤ Mbig := fun y hy ↦
    le_csSup hbig_bdd ⟨y, hy, rfl⟩
  let hn : ℕ → ℝ := fun n ↦ (δ₀ / 2) / ((n : ℝ) + 1)
  have hhn_pos : ∀ n, 0 < hn n := fun n ↦ by positivity
  have hhn_le_half : ∀ n, hn n ≤ δ₀ / 2 := fun n ↦ div_le_self (by positivity) (by linarith)
  have hhn_lt : ∀ n, hn n < δ₀ := fun n ↦ lt_of_le_of_lt (hhn_le_half n) (by linarith)
  have hhn_tend : Tendsto hn atTop (𝓝 0) := by
    simpa [hn, div_eq_mul_inv, one_div] using
      tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let Mn : ℕ → ℝ := fun n ↦ sSup (uγ '' closedBall x₀ (ρ * R + hn n))
  let wn : ℕ → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun n y ↦ (u (y + hn n • γ) - 2 * u y + u (y - hn n • γ)) / (hn n) ^ 2
  have hcb_n_sub : ∀ n, closedBall x₀ (ρ * R + hn n) ⊆ Umid := fun n ↦
    closedBall_subset_closedBall (by linarith [hhn_le_half n])
  have hMn_ge : ∀ n, ∀ y ∈ closedBall x₀ (ρ * R + hn n), uγ y ≤ Mn n := fun n y hy ↦
    le_csSup (((isCompact_closedBall x₀ (ρ * R + hn n)).image_of_continuousOn
      (huγ_cont_mid.mono (hcb_n_sub n))).bddAbove) ⟨y, hy, rfl⟩
  have hMn_tend : Tendsto Mn atTop (𝓝 Mbig) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have huc := (isCompact_closedBall x₀ (ρ * R + δ₀ / 2)).uniformContinuousOn_of_continuous
      huγ_cont_mid
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hhn_tend) δ hδ
    refine ⟨N₀, fun n hnN ↦ ?_⟩
    have hhn_lt_δ : hn n < δ := by
      have := hN₀ n hnN; rwa [Real.dist_eq, sub_zero, abs_of_pos (hhn_pos n)] at this
    have hMn_ge_big : Mbig ≤ Mn n := csSup_le_csSup (((isCompact_closedBall x₀
      (ρ * R + hn n)).image_of_continuousOn (huγ_cont_mid.mono (hcb_n_sub n))).bddAbove)
      hbig_ne (image_mono (closedBall_subset_closedBall (by linarith [hhn_pos n])))
    have hMn_le_big : Mn n ≤ Mbig + ε / 2 := by
      refine csSup_le ⟨uγ x₀, x₀, mem_closedBall_self (by linarith [hhn_pos n]), rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      by_cases hz_in : z ∈ closedBall x₀ (ρ * R)
      · linarith [hbig_ge z hz_in]
      · have hdist_gt : ρ * R < ‖z - x₀‖ := by rwa [mem_closedBall, dist_eq_norm, not_le] at hz_in
        have hnorm_pos : 0 < ‖z - x₀‖ := lt_trans hρR_pos hdist_gt
        have hdist_le : ‖z - x₀‖ ≤ ρ * R + hn n := by rwa [mem_closedBall, dist_eq_norm] at hz
        let z' : EuclideanSpace ℝ (Fin N) := x₀ + (ρ * R / ‖z - x₀‖) • (z - x₀)
        have hz'_mem : z' ∈ closedBall x₀ (ρ * R) := by
          rw [mem_closedBall, dist_eq_norm, show z' - x₀ = (ρ * R / ‖z - x₀‖) • (z - x₀) by
            simp [z'], norm_smul, Real.norm_of_nonneg (by positivity),
            div_mul_cancel₀ _ hnorm_pos.ne']
        have hdist_zz' : dist z z' < δ := by
          rw [dist_eq_norm, show z - z' = (1 - ρ * R / ‖z - x₀‖) • (z - x₀) by
            simp only [z', sub_smul, one_smul]; abel, norm_smul,
            Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hnorm_pos).mpr hdist_gt.le)),
            sub_mul, one_mul, div_mul_cancel₀ _ hnorm_pos.ne']
          linarith
        have huc_z := hδ_uc z (hcb_n_sub n hz) z' (hcball_big_sub hz'_mem) hdist_zz'
        rw [Real.dist_eq] at huc_z; linarith [(abs_lt.mp huc_z).2, hbig_ge z' hz'_mem]
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hMn_ge_big)]; linarith
  have hdist_shift : ∀ {z : EuclideanSpace ℝ (Fin N)} {t : ℝ},
      z ∈ closedBall x₀ (ρ * R) → dist (z + t • γ) x₀ ≤ |t| + ρ * R := fun {z t} hz ↦ by
    calc dist (z + t • γ) x₀ ≤ dist (z + t • γ) z + dist z x₀ := dist_triangle _ _ _
      _ = |t| + dist z x₀ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hγ, mul_one, Real.norm_eq_abs]
      _ ≤ |t| + ρ * R := add_le_add le_rfl (mem_closedBall.mp hz)
  have hseg_U : ∀ n, ∀ z ∈ closedBall x₀ (ρ * R), ∀ t ∈ Icc (-hn n) (hn n),
      z + t • γ ∈ U := fun n z hz t ht ↦ mem_ball.mpr
    ((hdist_shift hz).trans_lt (by linarith [abs_le.mpr ht, hhn_lt n]))
  have hwn_tend : ∀ y ∈ closedBall x₀ (ρ * R), Tendsto (fun n ↦ wn n y) atTop (𝓝 (uγ y)) := by
    intro y hy; rw [Metric.tendsto_atTop]; intro ε hε
    have hy_U : y ∈ U := hUmid_sub (hcball_big_sub hy)
    obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.mp
      ((huγ_contOn y hy_U).continuousAt (hU_open.mem_nhds hy_U)) ε hε
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hhn_tend) δ hδ
    refine ⟨N₀, fun n hnN ↦ ?_⟩
    obtain ⟨θ, hθ, hθeq⟩ := secondDiff_eq_hessian_quad_on hU_open hu y γ (hhn_pos n) (hseg_U n y hy)
    rw [show wn n y = uγ (y + θ • γ) from hθeq]; refine hδc ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hγ, mul_one, Real.norm_eq_abs]
    have h1 := hN₀ n hnN; rw [Real.dist_eq, sub_zero, abs_of_pos (hhn_pos n)] at h1
    linarith [abs_lt.mpr hθ]
  have hpoint : ∀ y ∈ ball x₀ R,
      (volume (ball x₀ R)).toReal⁻¹ * (∫ x in ball x₀ R, (Mbig - uγ x) ^ p₀) ≤
        (C_W * (Mbig - uγ y + R ^ 2 * K₀ / lam)) ^ p₀ := by
    intro y hy
    have hstep : ∀ n : ℕ,
        (volume (ball x₀ R)).toReal⁻¹ * (∫ x in ball x₀ R, (Mn n - wn n x) ^ p₀) ≤
          (C_W * ((Mn n - wn n y) + R ^ 2 * K₀ / lam)) ^ p₀ := fun n ↦ by
      have hwn_le : ∀ x ∈ closedBall x₀ (ρ * R), wn n x ≤ Mn n := fun x hx ↦ by
        obtain ⟨θ, hθ, hθeq⟩ :=
          secondDiff_eq_hessian_quad_on hU_open hu x γ (hhn_pos n) (hseg_U n x hx)
        rw [show wn n x = uγ (x + θ • γ) from hθeq]
        exact hMn_ge n (x + θ • γ) (mem_closedBall.mpr
          ((hdist_shift hx).trans (by linarith [(abs_lt.mpr hθ).le])))
      let Vn : Set (EuclideanSpace ℝ (Fin N)) := ball x₀ (ρ * R + (δ₀ - hn n))
      have hVn_open : IsOpen Vn := isOpen_ball
      have hVn_shift : ∀ s : ℝ, |s| ≤ hn n → ∀ z ∈ Vn, z + s • γ ∈ U := fun s hs z hz ↦ by
        rw [mem_ball] at hz ⊢
        calc dist (z + s • γ) x₀ ≤ dist (z + s • γ) z + dist z x₀ := dist_triangle _ _ _
          _ = |s| + dist z x₀ := by
              rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hγ, mul_one, Real.norm_eq_abs]
          _ < ρ * R + δ₀ := by linarith
      have hcball_Vn : closedBall x₀ (ρ * R) ⊆ Vn := closedBall_subset_ball (by linarith [hhn_lt n])
      have hball_Vn : ball x₀ (ρ * R) ⊆ Vn := ball_subset_closedBall.trans hcball_Vn
      have hwn_cd : ContDiffOn ℝ 2 (wn n) Vn := by
        have h1 : ContDiffOn ℝ 2 (fun x ↦ u (x + hn n • γ)) Vn :=
          hu.comp (contDiffOn_id.add contDiffOn_const)
            (hVn_shift (hn n) (by rw [abs_of_pos (hhn_pos n)]))
        have h2 : ContDiffOn ℝ 2 (fun x ↦ u (x - hn n • γ)) Vn := by
          have hm : MapsTo (fun x ↦ x + -(hn n • γ)) Vn U := fun z hz ↦ by
            simpa [neg_smul] using hVn_shift (-hn n) (by rw [abs_neg, abs_of_pos (hhn_pos n)]) z hz
          simpa only [Function.comp_def, id_eq, sub_eq_add_neg] using
            hu.comp (contDiffOn_id.add contDiffOn_const) hm
        exact ((h1.sub (contDiffOn_const.mul (hu.mono
          (ball_subset_ball (by linarith [hhn_pos n]))))).add h2).div_const _
      have hvn_cd : ContDiffOn ℝ 2 (fun x ↦ Mn n - wn n x) Vn := contDiffOn_const.sub hwn_cd
      have hvn_super : ∀ x ∈ ball x₀ (ρ * R),
          ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ (fun z ↦ Mn n - wn n z)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ K₀ := fun x hx ↦ by
        have hwn_at : ContDiffAt ℝ 2 (wn n) x := hwn_cd.contDiffAt (hVn_open.mem_nhds (hball_Vn hx))
        have hderiv : fderiv ℝ (fderiv ℝ (fun z ↦ Mn n - wn n z)) x =
            -(fderiv ℝ (fderiv ℝ (wn n)) x) := by
          have heq : (fun z ↦ Mn n - wn n z) = (fun _ ↦ Mn n) + (-1 : ℝ) • wn n := by
            ext z; simp [sub_eq_add_neg]
          have hd1 : fderiv ℝ ((fun _ ↦ Mn n) + (-1 : ℝ) • wn n) =ᶠ[𝓝 x]
              (-1 : ℝ) • fderiv ℝ (wn n) := by
            filter_upwards [hVn_open.mem_nhds (hball_Vn hx)] with z hz
            have hz_at := hwn_cd.contDiffAt (hVn_open.mem_nhds hz)
            rw [fderiv_add (differentiableAt_const _)
                ((hz_at.differentiableAt two_ne_zero).const_smul _),
              fderiv_const_apply, zero_add, fderiv_const_smul (hz_at.differentiableAt two_ne_zero)]
            rfl
          rw [heq, hd1.fderiv_eq, fderiv_const_smul ((hwn_at.fderiv_right (m := 1)
            (by norm_num)).differentiableAt one_ne_zero), neg_one_smul]
        rw [hderiv]; simp only [neg_apply, mul_neg, Finset.sum_neg_distrib]
        linarith [hsub (hn n) (hhn_pos n) (hhn_lt n) x hx]
      exact hWH hR (sub_nonneg.mpr (hwn_le y (ball_subset_closedBall (ball_subset_ball
          (by nlinarith) hy)))) hK₀ ha hLam
        (hvn_cd.continuousOn.mono hcball_Vn) (hvn_cd.mono hball_Vn)
        (fun x hx ↦ sub_nonneg.mpr (hwn_le x hx)) hvn_super ⟨y, hy, le_rfl⟩
    obtain ⟨B, hB⟩ := (isCompact_closedBall x₀ (ρ * R + δ₀ / 2)).exists_bound_of_continuousOn
      huγ_cont_mid
    have hbound_dom : ∀ n, ∀ x ∈ ball x₀ R, ‖(Mn n - wn n x) ^ p₀‖ ≤ (2 * B) ^ p₀ := fun n x hx ↦ by
      have hx_big : x ∈ closedBall x₀ (ρ * R) :=
        ball_subset_closedBall (ball_subset_ball (by nlinarith) hx)
      obtain ⟨θ, hθ, hθeq⟩ :=
        secondDiff_eq_hessian_quad_on hU_open hu x γ (hhn_pos n) (hseg_U n x hx_big)
      have hθ_mem : x + θ • γ ∈ Umid := mem_closedBall.mpr
        ((hdist_shift hx_big).trans (by linarith [(abs_lt.mpr hθ).le, hhn_le_half n]))
      have hwn_abs : |wn n x| ≤ B := by
        rw [show wn n x = uγ (x + θ • γ) from hθeq]; simpa [Real.norm_eq_abs] using hB _ hθ_mem
      have hMn_le_B : Mn n ≤ B := csSup_le
        ⟨uγ x₀, x₀, mem_closedBall_self (by linarith [hhn_pos n]), rfl⟩ fun _ ⟨z, hz, hr⟩ ↦
          hr ▸ (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB z (hcb_n_sub n hz))
      have hwn_le_Mn : wn n x ≤ Mn n := by
        rw [show wn n x = uγ (x + θ • γ) from hθeq]
        exact hMn_ge n _ (mem_closedBall.mpr
          ((hdist_shift hx_big).trans (by linarith [(abs_lt.mpr hθ).le])))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hwn_le_Mn) _)]
      exact Real.rpow_le_rpow (sub_nonneg.mpr hwn_le_Mn)
        (by linarith [(abs_le.mp hwn_abs).1]) hp₀_pos.le
    have hlhs_tend : Tendsto (fun n ↦ (volume (ball x₀ R)).toReal⁻¹ *
        ∫ x in ball x₀ R, (Mn n - wn n x) ^ p₀) atTop
        (𝓝 ((volume (ball x₀ R)).toReal⁻¹ * ∫ x in ball x₀ R, (Mbig - uγ x) ^ p₀)) := by
      refine tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence
        (fun _ ↦ (2 * B) ^ p₀) ?_ (integrableOn_const measure_ball_lt_top.ne) ?_ ?_)
      · intro n
        have hball_sub_U : ball x₀ R ⊆ U :=
          ball_subset_closedBall.trans (hcball_small_sub.trans (hcball_big_sub.trans hUmid_sub))
        have hadd_sub : ∀ x ∈ ball x₀ R, x + hn n • γ ∈ U := fun x hx ↦
          hseg_U n x (ball_subset_closedBall (ball_subset_ball (by nlinarith) hx)) (hn n)
            ⟨by linarith [hhn_pos n], le_rfl⟩
        have hsub_sub : ∀ x ∈ ball x₀ R, x - hn n • γ ∈ U := fun x hx ↦ by
          simpa [sub_eq_add_neg, neg_smul] using hseg_U n x
            (ball_subset_closedBall (ball_subset_ball (by nlinarith) hx)) (-hn n)
            ⟨le_rfl, by linarith [hhn_pos n]⟩
        exact ((Real.continuous_rpow_const hp₀_pos.le).comp_continuousOn
          (continuousOn_const.sub ((((hu.continuousOn.comp (continuousOn_id.add
            continuousOn_const) hadd_sub).sub (continuousOn_const.mul
            (hu.continuousOn.mono hball_sub_U))).add (hu.continuousOn.comp
            (continuousOn_id.sub continuousOn_const) hsub_sub)).div_const _))).aestronglyMeasurable
          measurableSet_ball
      · intro n; filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        exact hbound_dom n x hx
      · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        exact (Real.continuous_rpow_const hp₀_pos.le).continuousAt.tendsto.comp
          (hMn_tend.sub (hwn_tend x (ball_subset_closedBall (ball_subset_ball (by nlinarith) hx))))
    have hrhs_tend : Tendsto (fun n ↦ (C_W * ((Mn n - wn n y) + R ^ 2 * K₀ / lam)) ^ p₀) atTop
        (𝓝 ((C_W * (Mbig - uγ y + R ^ 2 * K₀ / lam)) ^ p₀)) :=
      (Real.continuous_rpow_const hp₀_pos.le).continuousAt.tendsto.comp (tendsto_const_nhds.mul
        ((hMn_tend.sub (hwn_tend y (ball_subset_closedBall
          (ball_subset_ball (by nlinarith) hy)))).add tendsto_const_nhds))
    exact le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall hstep)
  obtain ⟨yMax, hyMax_mem, hyMax_is⟩ :=
    (isCompact_closedBall x₀ R).exists_isMaxOn ⟨x₀, mem_closedBall_self hR.le⟩
      (huγ_cont_mid.mono (hcball_small_sub.trans hcball_big_sub))
  have hMsmall_eq : Msmall = uγ yMax := le_antisymm
    (csSup_le hsmall_ne fun r ⟨z, hz, hr⟩ ↦ hr ▸ isMaxOn_iff.mp hyMax_is z hz)
    (le_csSup hsmall_bdd ⟨yMax, hyMax_mem, rfl⟩)
  let yn : ℕ → EuclideanSpace ℝ (Fin N) := fun n ↦ x₀ + (1 - ((n : ℝ) + 2)⁻¹) • (yMax - x₀)
  have hyn_mem : ∀ n, yn n ∈ ball x₀ R := fun n ↦ by
    rw [mem_ball, dist_eq_norm, show yn n - x₀ = (1 - ((n : ℝ) + 2)⁻¹) • (yMax - x₀) by simp [yn],
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith)))]
    have hyMax_le : ‖yMax - x₀‖ ≤ R := by rwa [mem_closedBall, dist_eq_norm] at hyMax_mem
    have hinv_pos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    calc (1 - ((n : ℝ) + 2)⁻¹) * ‖yMax - x₀‖ ≤ (1 - ((n : ℝ) + 2)⁻¹) * R :=
          mul_le_mul_of_nonneg_left hyMax_le (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith)))
      _ < 1 * R := mul_lt_mul_of_pos_right (by linarith) hR
      _ = R := one_mul R
  have hyn_tend : Tendsto yn atTop (𝓝 yMax) := by
    have hc : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (by
        have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa [Function.comp_def, Nat.cast_add, add_assoc, one_div,
          show (1 : ℝ) + 1 = 2 by norm_num] using h.comp (tendsto_add_atTop_nat 1))
    simpa [yn] using (tendsto_const_nhds (x := x₀)).add
      (hc.smul (tendsto_const_nhds (x := yMax - x₀)))
  have hyMax_U : yMax ∈ U := hUmid_sub (hcball_big_sub (hcball_small_sub hyMax_mem))
  have hrhs_tend : Tendsto (fun n ↦ (C_W * (Mbig - uγ (yn n) + R ^ 2 * K₀ / lam)) ^ p₀) atTop
      (𝓝 ((C_W * (Mbig - Msmall + R ^ 2 * K₀ / lam)) ^ p₀)) := by
    rw [hMsmall_eq]
    exact (Real.continuous_rpow_const hp₀_pos.le).continuousAt.tendsto.comp (tendsto_const_nhds.mul
      ((tendsto_const_nhds.sub (((huγ_contOn yMax hyMax_U).continuousAt
        (hU_open.mem_nhds hyMax_U)).tendsto.comp hyn_tend)).add tendsto_const_nhds))
  exact ge_of_tendsto hrhs_tend (Eventually.of_forall fun n ↦ hpoint (yn n) (hyn_mem n))

/-- Single-scale hole-filling oscillation contraction step for the Evans–Krylov theorem:
given continuous directional second derivatives `uDir l` on `closedBall x₀ (ρ * R)` satisfying
the finite-difference weak Harnack inequality and the mean-value / rank-one representation
identity, the total oscillation `W(r) = ∑ l, osc_{B(x₀, r)} uDir l` contracts by
`W(R) ≤ θ * W(ρ * R) + C_step * R`. -/
private lemma evansKrylov_osc_step {N M : ℕ} {lam β₀ β₁ C_W p₀ K₀ K₁ ρ : ℝ}
    (hlam : 0 < lam) (hβ₀ : 0 < β₀) (hβ_le : β₀ ≤ β₁) (hC_W : 0 < C_W)
    (hp₀_pos : 0 < p₀) (hp₀_le1 : p₀ ≤ 1) (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hρ_gt1 : 1 < ρ)
    (uDir : Fin M → EuclideanSpace ℝ (Fin N) → ℝ) (x₀ : EuclideanSpace ℝ (Fin N))
    {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (huDir_cont : ∀ l, ContinuousOn (uDir l) (closedBall x₀ (ρ * R)))
    (hdiff_rep : ∀ x ∈ ball x₀ R, ∀ y ∈ closedBall x₀ R,
      ∃ β : Fin M → ℝ, (∀ l, β₀ ≤ β l ∧ β l ≤ β₁) ∧
        ∑ l : Fin M, β l * (uDir l x - uDir l y) ≤ K₁ * R)
    (hwh_each : ∀ l : Fin M,
      (volume (ball x₀ R)).toReal⁻¹ *
          ∫ x in ball x₀ R, (sSup (uDir l '' closedBall x₀ (ρ * R)) - uDir l x) ^ p₀ ≤
        (C_W * (sSup (uDir l '' closedBall x₀ (ρ * R)) - sSup (uDir l '' closedBall x₀ R) +
          R ^ 2 * K₀ / lam)) ^ p₀) :
    let W (r : ℝ) : ℝ := ∑ l : Fin M,
      (sSup (uDir l '' closedBall x₀ r) - sInf (uDir l '' closedBall x₀ r))
    let C_hom : ℝ := ((M : ℝ) + 1) ^ (p₀⁻¹) * (β₁ / β₀) * C_W
    let θ : ℝ := (M : ℝ) * C_hom / (1 + (M : ℝ) * C_hom)
    let C_inh : ℝ := (M : ℝ) * ((M : ℝ) + 1) ^ (p₀⁻¹) *
      (K₁ / β₀ + (β₁ / β₀) * C_W * (M : ℝ) * (K₀ / lam))
    let C_step : ℝ := C_inh / (1 + (M : ℝ) * C_hom)
    W R ≤ θ * W (ρ * R) + C_step * R := by
  intro W C_hom θ C_inh C_step
  have hβ₁ : 0 < β₁ := lt_of_lt_of_le hβ₀ hβ_le
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1
  have hρR : 0 < ρ * R := by positivity
  have hsub_ball : closedBall x₀ R ⊆ closedBall x₀ (ρ * R) :=
    closedBall_subset_closedBall (by nlinarith)
  let Msup (l : Fin M) (r : ℝ) : ℝ := sSup (uDir l '' closedBall x₀ r)
  let Minf (l : Fin M) (r : ℝ) : ℝ := sInf (uDir l '' closedBall x₀ r)
  have hM_ge : ∀ l, ∀ z ∈ closedBall x₀ (ρ * R), uDir l z ≤ Msup l (ρ * R) := fun l z hz ↦
    le_csSup (((isCompact_closedBall x₀ (ρ * R)).image_of_continuousOn
      (huDir_cont l)).bddAbove) ⟨z, hz, rfl⟩
  have hM_mono : ∀ l, Msup l R ≤ Msup l (ρ * R) := fun l ↦ csSup_le_csSup
    (((isCompact_closedBall x₀ (ρ * R)).image_of_continuousOn (huDir_cont l)).bddAbove)
    ⟨uDir l x₀, x₀, mem_closedBall_self hR.le, rfl⟩ (image_mono hsub_ball)
  have hm_mono : ∀ l, Minf l (ρ * R) ≤ Minf l R := fun l ↦ csInf_le_csInf
    (((isCompact_closedBall x₀ (ρ * R)).image_of_continuousOn (huDir_cont l)).bddBelow)
    ⟨uDir l x₀, x₀, mem_closedBall_self hR.le, rfl⟩ (image_mono hsub_ball)
  have hpt_l0 : ∀ (l₀ : Fin M) (x : EuclideanSpace ℝ (Fin N)), x ∈ ball x₀ R →
      Msup l₀ (ρ * R) - Minf l₀ R ≤
        K₁ / β₀ * R + (β₁ / β₀) * ∑ l : Fin M, (Msup l (ρ * R) - uDir l x) := by
    intro l₀ x hx
    have hx_big : x ∈ closedBall x₀ (ρ * R) := hsub_ball (ball_subset_closedBall hx)
    have hxy : ∀ y ∈ closedBall x₀ R,
        Msup l₀ (ρ * R) - uDir l₀ y ≤
          K₁ / β₀ * R + (β₁ / β₀) * ∑ l : Fin M, (Msup l (ρ * R) - uDir l x) := by
      intro y hy
      have hy_big : y ∈ closedBall x₀ (ρ * R) := hsub_ball hy
      obtain ⟨β, hβ_bd, hsum_le⟩ := hdiff_rep x hx y hy
      have hiso : β l₀ * (uDir l₀ x - uDir l₀ y) ≤
          K₁ * R + ∑ l ∈ Finset.univ.erase l₀, β l * (uDir l y - uDir l x) := by
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun l : Fin M ↦ β l * (uDir l x - uDir l y)) (Finset.mem_univ l₀)
        have hneg : -(∑ l ∈ Finset.univ.erase l₀, β l * (uDir l x - uDir l y)) =
            ∑ l ∈ Finset.univ.erase l₀, β l * (uDir l y - uDir l x) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by ring
        linarith
      have hother : ∑ l ∈ Finset.univ.erase l₀, β l * (uDir l y - uDir l x) ≤
          β₁ * ∑ l ∈ Finset.univ.erase l₀, (Msup l (ρ * R) - uDir l x) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l _ ↦ ?_
        calc β l * (uDir l y - uDir l x)
            ≤ β l * (Msup l (ρ * R) - uDir l x) := mul_le_mul_of_nonneg_left
              (sub_le_sub_right (hM_ge l y hy_big) _) (hβ₀.le.trans (hβ_bd l).1)
          _ ≤ β₁ * (Msup l (ρ * R) - uDir l x) :=
              mul_le_mul_of_nonneg_right (hβ_bd l).2 (sub_nonneg.mpr (hM_ge l x hx_big))
      have hdiv_β : uDir l₀ x - uDir l₀ y ≤
          K₁ / β₀ * R + (β₁ / β₀) * ∑ l ∈ Finset.univ.erase l₀, (Msup l (ρ * R) - uDir l x) := by
        have hcomb := hiso.trans (add_le_add le_rfl hother)
        have hrhs_nn : 0 ≤ K₁ * R +
            β₁ * ∑ l ∈ Finset.univ.erase l₀, (Msup l (ρ * R) - uDir l x) :=
          add_nonneg (mul_nonneg hK₁ hR.le) (mul_nonneg hβ₁.le
            (Finset.sum_nonneg fun l _ ↦ sub_nonneg.mpr (hM_ge l x hx_big)))
        have h1 := (le_div_iff₀' (lt_of_lt_of_le hβ₀ (hβ_bd l₀).1)).mpr hcomb
        have h2 := div_le_div_of_nonneg_left hrhs_nn hβ₀ (hβ_bd l₀).1
        linarith [show (K₁ * R + β₁ * ∑ l ∈ Finset.univ.erase l₀,
          (Msup l (ρ * R) - uDir l x)) / β₀ = K₁ / β₀ * R + (β₁ / β₀) *
            ∑ l ∈ Finset.univ.erase l₀, (Msup l (ρ * R) - uDir l x) by ring]
      have hadd_l0 : Msup l₀ (ρ * R) - uDir l₀ x ≤ (β₁ / β₀) * (Msup l₀ (ρ * R) - uDir l₀ x) := by
        have hratio : 1 ≤ β₁ / β₀ := (one_le_div hβ₀).mpr hβ_le
        nlinarith [sub_nonneg.mpr (hM_ge l₀ x hx_big)]
      have hsum_all : (β₁ / β₀) * (Msup l₀ (ρ * R) - uDir l₀ x) +
          (β₁ / β₀) * ∑ l ∈ Finset.univ.erase l₀, (Msup l (ρ * R) - uDir l x) =
          (β₁ / β₀) * ∑ l : Fin M, (Msup l (ρ * R) - uDir l x) := by
        rw [← mul_add, Finset.add_sum_erase Finset.univ
          (fun l ↦ Msup l (ρ * R) - uDir l x) (Finset.mem_univ l₀)]
      linarith
    obtain ⟨yMin, hyMin_mem, hyMin_is⟩ := (isCompact_closedBall x₀ R).exists_isMinOn
      ⟨x₀, mem_closedBall_self hR.le⟩ ((huDir_cont l₀).mono hsub_ball)
    have hMinf_eq : Minf l₀ R = uDir l₀ yMin := le_antisymm
      (csInf_le (((isCompact_closedBall x₀ R).image_of_continuousOn
        ((huDir_cont l₀).mono hsub_ball)).bddBelow) ⟨yMin, hyMin_mem, rfl⟩)
      (le_csInf ⟨uDir l₀ x₀, x₀, mem_closedBall_self hR.le, rfl⟩
        fun _ ⟨z, hz, hr⟩ ↦ hr ▸ isMinOn_iff.mp hyMin_is z hz)
    rw [hMinf_eq]; exact hxy yMin hyMin_mem
  have hvol_pos : 0 < (volume (ball x₀ R)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ hR).ne' measure_ball_lt_top.ne
  have hl0_bound : ∀ l₀ : Fin M,
      Msup l₀ (ρ * R) - Minf l₀ R ≤ ((M : ℝ) + 1) ^ (p₀⁻¹) * (K₁ / β₀ * R +
        (β₁ / β₀) * C_W * ∑ l : Fin M, (Msup l (ρ * R) - Msup l R + R ^ 2 * K₀ / lam)) := by
    intro l₀
    have hlhs_nn : 0 ≤ Msup l₀ (ρ * R) - Minf l₀ R := by
      have h1 := csInf_le (((isCompact_closedBall x₀ R).image_of_continuousOn
        ((huDir_cont l₀).mono hsub_ball)).bddBelow) ⟨x₀, mem_closedBall_self hR.le, rfl⟩
      linarith [hM_ge l₀ x₀ (mem_closedBall_self hρR.le)]
    have havg_le : (Msup l₀ (ρ * R) - Minf l₀ R) ^ p₀ ≤
        (K₁ / β₀ * R) ^ p₀ + (β₁ / β₀) ^ p₀ * ∑ l : Fin M, (volume (ball x₀ R)).toReal⁻¹ *
          ∫ x in ball x₀ R, (Msup l (ρ * R) - uDir l x) ^ p₀ := by
      have hint_l : ∀ l : Fin M,
          IntegrableOn (fun x ↦ (Msup l (ρ * R) - uDir l x) ^ p₀) (ball x₀ R) volume := fun l ↦
        (((Real.continuous_rpow_const hp₀_pos.le).comp_continuousOn
          (continuousOn_const.sub ((huDir_cont l).mono hsub_ball))).integrableOn_compact
          (isCompact_closedBall x₀ R)).mono_set ball_subset_closedBall
      have hint_sum := integrable_finsetSum Finset.univ fun l _ ↦ hint_l l
      have hint_c1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ (K₁ / β₀ * R) ^ p₀)
          (ball x₀ R) volume := integrableOn_const measure_ball_lt_top.ne
      have hint_c0 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦
          (Msup l₀ (ρ * R) - Minf l₀ R) ^ p₀) (ball x₀ R) volume :=
        integrableOn_const measure_ball_lt_top.ne
      have hint_rhs : IntegrableOn (fun x ↦ (K₁ / β₀ * R) ^ p₀ +
          (β₁ / β₀) ^ p₀ * ∑ l : Fin M, (Msup l (ρ * R) - uDir l x) ^ p₀) (ball x₀ R) volume :=
        hint_c1.add (hint_sum.const_mul ((β₁ / β₀) ^ p₀))
      have hpt_rpow : ∀ x ∈ ball x₀ R, (Msup l₀ (ρ * R) - Minf l₀ R) ^ p₀ ≤
          (K₁ / β₀ * R) ^ p₀ + (β₁ / β₀) ^ p₀ *
            ∑ l : Fin M, (Msup l (ρ * R) - uDir l x) ^ p₀ := fun x hx ↦ by
        have hdx : ∀ l : Fin M, 0 ≤ Msup l (ρ * R) - uDir l x := fun l ↦
          sub_nonneg.mpr (hM_ge l x (hsub_ball (ball_subset_closedBall hx)))
        have hsum_nn : 0 ≤ ∑ l : Fin M, (Msup l (ρ * R) - uDir l x) :=
          Finset.sum_nonneg fun l _ ↦ hdx l
        calc (Msup l₀ (ρ * R) - Minf l₀ R) ^ p₀
            ≤ (K₁ / β₀ * R + (β₁ / β₀) * ∑ l : Fin M, (Msup l (ρ * R) - uDir l x)) ^ p₀ :=
              Real.rpow_le_rpow hlhs_nn (hpt_l0 l₀ x hx) hp₀_pos.le
          _ ≤ (K₁ / β₀ * R) ^ p₀ +
                ((β₁ / β₀) * ∑ l : Fin M, (Msup l (ρ * R) - uDir l x)) ^ p₀ :=
              rpow_add_le_add_rpow hp₀_pos hp₀_le1 (by positivity) (by positivity)
          _ = (K₁ / β₀ * R) ^ p₀ +
                (β₁ / β₀) ^ p₀ * (∑ l : Fin M, (Msup l (ρ * R) - uDir l x)) ^ p₀ := by
              rw [Real.mul_rpow (by positivity) hsum_nn]
          _ ≤ (K₁ / β₀ * R) ^ p₀ +
                (β₁ / β₀) ^ p₀ * ∑ l : Fin M, (Msup l (ρ * R) - uDir l x) ^ p₀ := by
              refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
                (rpow_sum_le_sum_rpow Finset.univ hp₀_pos hp₀_le1 fun l _ ↦ hdx l) (by positivity))
      have hint_le := setIntegral_mono_on hint_c0 hint_rhs measurableSet_ball hpt_rpow
      rw [setIntegral_const, smul_eq_mul, Measure.real_def,
        integral_add hint_c1 (hint_sum.const_mul ((β₁ / β₀) ^ p₀)), setIntegral_const,
        smul_eq_mul, Measure.real_def, integral_const_mul,
        integral_finsetSum Finset.univ fun l _ ↦ hint_l l] at hint_le
      have hdiv := mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hvol_pos).le
      rwa [← mul_assoc, inv_mul_cancel₀ hvol_pos.ne', one_mul, mul_add, ← mul_assoc,
        inv_mul_cancel₀ hvol_pos.ne', one_mul, mul_left_comm _ ((β₁ / β₀) ^ p₀),
        Finset.mul_sum] at hdiv
    set t0 : ℝ := K₁ / β₀ * R
    let tl : Fin M → ℝ := fun l ↦ (β₁ / β₀) * C_W * (Msup l (ρ * R) - Msup l R + R ^ 2 * K₀ / lam)
    have ht0_nn : 0 ≤ t0 := by positivity
    have htl_nn : ∀ l, 0 ≤ tl l := fun l ↦
      mul_nonneg (by positivity) (add_nonneg (sub_nonneg.mpr (hM_mono l)) (by positivity))
    have hS_nn : 0 ≤ ∑ l : Fin M, tl l := Finset.sum_nonneg fun l _ ↦ htl_nn l
    have hpow_le : (Msup l₀ (ρ * R) - Minf l₀ R) ^ p₀ ≤
        ((M : ℝ) + 1) * (t0 + ∑ l : Fin M, tl l) ^ p₀ := by
      have h1 : (Msup l₀ (ρ * R) - Minf l₀ R) ^ p₀ ≤ t0 ^ p₀ + ∑ l : Fin M, (tl l) ^ p₀ := by
        calc (Msup l₀ (ρ * R) - Minf l₀ R) ^ p₀
            ≤ t0 ^ p₀ + (β₁ / β₀) ^ p₀ *
                ∑ l : Fin M, (C_W * (Msup l (ρ * R) - Msup l R + R ^ 2 * K₀ / lam)) ^ p₀ :=
              havg_le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun l _ ↦ hwh_each l) (Real.rpow_nonneg (by positivity) _)))
          _ = t0 ^ p₀ + ∑ l : Fin M, (tl l) ^ p₀ := by
              congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
              dsimp only [tl]; rw [mul_assoc (β₁ / β₀), ← Real.mul_rpow (by positivity)
                (mul_nonneg hC_W.le (add_nonneg (sub_nonneg.mpr (hM_mono l)) (by positivity)))]
      have h2 : t0 ^ p₀ ≤ (t0 + ∑ l : Fin M, tl l) ^ p₀ :=
        Real.rpow_le_rpow ht0_nn (le_add_of_nonneg_right hS_nn) hp₀_pos.le
      have h3a : ∑ l : Fin M, (tl l) ^ p₀ ≤ (M : ℝ) * (∑ l : Fin M, tl l) ^ p₀ := by
        simpa [Fintype.card_fin] using
          sum_rpow_le_card_mul_rpow_sum Finset.univ hp₀_pos (fun l _ ↦ htl_nn l)
      have h3 : ∑ l : Fin M, (tl l) ^ p₀ ≤ (M : ℝ) * (t0 + ∑ l : Fin M, tl l) ^ p₀ :=
        h3a.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hS_nn (le_add_of_nonneg_left ht0_nn) hp₀_pos.le) (Nat.cast_nonneg M))
      linarith
    have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hlhs_nn p₀) hpow_le (inv_pos.mpr hp₀_pos).le
    rw [← Real.rpow_mul hlhs_nn, mul_inv_cancel₀ hp₀_pos.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg (add_nonneg ht0_nn hS_nn) _),
      ← Real.rpow_mul (add_nonneg ht0_nn hS_nn), mul_inv_cancel₀ hp₀_pos.ne',
      Real.rpow_one] at hroot
    have hsum_tl : ∑ l : Fin M, tl l =
        (β₁ / β₀) * C_W * ∑ l : Fin M, (Msup l (ρ * R) - Msup l R + R ^ 2 * K₀ / lam) := by
      simp only [tl, Finset.mul_sum]
    rwa [hsum_tl] at hroot
  have hsum_osc : W R ≤ (M : ℝ) * C_hom * (W (ρ * R) - W R) + C_inh * R := by
    have h1 : W R ≤ ∑ l₀ : Fin M, (Msup l₀ (ρ * R) - Minf l₀ R) :=
      Finset.sum_le_sum fun l₀ _ ↦ sub_le_sub_right (hM_mono l₀) _
    have h2 : ∑ l : Fin M, (Msup l (ρ * R) - Msup l R) ≤ W (ρ * R) - W R := by
      dsimp only [W]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun l _ ↦ by linarith [hm_mono l]
    have hR2_le : R ^ 2 ≤ R := by nlinarith
    have hinner : K₁ / β₀ * R + (β₁ / β₀) * C_W *
        ∑ l : Fin M, (Msup l (ρ * R) - Msup l R + R ^ 2 * K₀ / lam) ≤
        (β₁ / β₀) * C_W * (W (ρ * R) - W R) +
          (K₁ / β₀ + (β₁ / β₀) * C_W * (M : ℝ) * (K₀ / lam)) * R := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hterm_R : (M : ℝ) * (R ^ 2 * K₀ / lam) ≤ (M : ℝ) * (K₀ / lam) * R := by
        have : R ^ 2 * K₀ / lam ≤ K₀ / lam * R := by
          rw [mul_div_assoc, mul_comm (K₀ / lam) R]
          exact mul_le_mul_of_nonneg_right hR2_le (div_nonneg hK₀ hlam.le)
        nlinarith [Nat.cast_nonneg (α := ℝ) M]
      nlinarith [show 0 ≤ (β₁ / β₀) * C_W by positivity]
    calc W R ≤ ∑ l₀ : Fin M, (Msup l₀ (ρ * R) - Minf l₀ R) := h1
      _ ≤ ∑ _l₀ : Fin M, (((M : ℝ) + 1) ^ (p₀⁻¹) * (K₁ / β₀ * R +
            (β₁ / β₀) * C_W * ∑ l : Fin M, (Msup l (ρ * R) - Msup l R + R ^ 2 * K₀ / lam))) :=
          Finset.sum_le_sum fun l₀ _ ↦ hl0_bound l₀
      _ = (M : ℝ) * (((M : ℝ) + 1) ^ (p₀⁻¹) * (K₁ / β₀ * R + (β₁ / β₀) * C_W *
            ∑ l : Fin M, (Msup l (ρ * R) - Msup l R + R ^ 2 * K₀ / lam))) := by
          simp [nsmul_eq_mul]
      _ ≤ (M : ℝ) * (((M : ℝ) + 1) ^ (p₀⁻¹) * ((β₁ / β₀) * C_W * (W (ρ * R) - W R) +
            (K₁ / β₀ + (β₁ / β₀) * C_W * (M : ℝ) * (K₀ / lam)) * R)) := by gcongr
      _ = (M : ℝ) * C_hom * (W (ρ * R) - W R) + C_inh * R := by dsimp only [C_hom, C_inh]; ring
  have hC_hom_nn : 0 ≤ C_hom := by dsimp only [C_hom]; positivity
  have hdenom : 0 < 1 + (M : ℝ) * C_hom := by positivity
  have hdiv := (le_div_iff₀' hdenom).mpr (by linarith :
    (1 + (M : ℝ) * C_hom) * W R ≤ (M : ℝ) * C_hom * W (ρ * R) + C_inh * R)
  calc W R ≤ ((M : ℝ) * C_hom * W (ρ * R) + C_inh * R) / (1 + (M : ℝ) * C_hom) := hdiv
    _ = θ * W (ρ * R) + C_step * R := by dsimp only [θ, C_step]; ring

/-- Entrywise trace bound for a symmetric nonnegative matrix `A` with `ξᵀ A ξ ≤ Lam ‖ξ‖²`
paired with an entrywise bounded matrix `B`. -/
private lemma abs_trace_mul_le_of_isHermitian_bounds {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℝ} {Lam C : ℝ} (hA : A.IsHermitian)
    (hA_lo : ∀ ξ : Fin N → ℝ, 0 ≤ ξ ⬝ᵥ (A *ᵥ ξ))
    (hA_hi : ∀ ξ : Fin N → ℝ, ξ ⬝ᵥ (A *ᵥ ξ) ≤ Lam * (ξ ⬝ᵥ ξ))
    (hB : ∀ i j, |B i j| ≤ C) :
    |(A * B).trace| ≤ (N : ℝ) ^ 2 * Lam * C := by
  by_cases hN : N = 0
  · subst hN; simp
  have : NeZero N := ⟨hN⟩
  have hLam_nn : 0 ≤ Lam := by
    have h2 := hA_hi (EuclideanSpace.single (0 : Fin N) (1 : ℝ)).ofLp
    have hd : (EuclideanSpace.single (0 : Fin N) (1 : ℝ)).ofLp ⬝ᵥ
        (EuclideanSpace.single (0 : Fin N) (1 : ℝ)).ofLp = 1 := by simp [dotProduct]
    rw [hd, mul_one] at h2; linarith [hA_lo (EuclideanSpace.single (0 : Fin N) (1 : ℝ)).ofLp]
  have hA_entry : ∀ i j : Fin N, |A i j| ≤ Lam := fun i j ↦ by
    have hbd := abs_dotProduct_mulVec_le_of_isHermitian hA hLam_nn hA_lo hA_hi
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    have hq : (EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ
        (A *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) = A i j := by simp [dotProduct, Matrix.mulVec]
    have hnorm : ∀ k : Fin N, ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := fun k ↦ by simp
    simpa [hq, hnorm] using hbd
  rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
    Finset.abs_sum_le_sum_abs _ _).trans ?_)
  calc ∑ i : Fin N, ∑ j : Fin N, |A i j * B j i|
      ≤ ∑ _i : Fin N, ∑ _j : Fin N, Lam * C := Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul (hA_entry i j) (hB j i) (abs_nonneg _) hLam_nn
    _ = (N : ℝ) ^ 2 * Lam * C := by simp [nsmul_eq_mul]; ring

/-- Invariance of the Euclidean Hessian under parabolic rescaling `z ↦ R⁻² u(x₀ + R • z)`. -/
private lemma euclidHessian_rescale {N : ℕ} {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (x₀ : EuclideanSpace ℝ (Fin N)) {R : ℝ} (hR : 0 < R) (z : EuclideanSpace ℝ (Fin N))
    (hu : ContDiffAt ℝ 2 u (x₀ + R • z)) :
    euclidHessian (fun w ↦ (R ^ 2)⁻¹ * u (x₀ + R • w)) z =
      euclidHessian u (x₀ + R • z) := by
  let g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun w ↦ x₀ + R • w
  have hg_cd : ContDiff ℝ 2 g := contDiff_const.add (contDiff_id.const_smul R)
  have hg_fderiv : ∀ w, HasFDerivAt g (R • ContinuousLinearMap.id ℝ _) w := fun w ↦ by
    simpa [g] using ((hasFDerivAt_id w).const_smul R).const_add x₀
  have hcd_ug : ContDiffAt ℝ 2 (fun y ↦ u (g y)) z := hu.comp z hg_cd.contDiffAt
  have hcd_res : ContDiffAt ℝ 2 (fun w ↦ (R ^ 2)⁻¹ * u (x₀ + R • w)) z :=
    contDiffAt_const.mul hcd_ug
  have hcd_loc : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 2 u (g w) :=
    hg_cd.continuous.continuousAt.eventually (hu.eventually (by decide))
  have hdf_eq : (fun w ↦ fderiv ℝ (fun y ↦ (R ^ 2)⁻¹ * u (g y)) w) =ᶠ[𝓝 z]
      (fun w ↦ R⁻¹ • fderiv ℝ u (g w)) := by
    filter_upwards [hcd_loc] with w hw
    have h1 : HasFDerivAt (fun y ↦ u (g y))
        ((fderiv ℝ u (g w)).comp (R • ContinuousLinearMap.id ℝ _)) w :=
      (hw.differentiableAt two_ne_zero).hasFDerivAt.comp w (hg_fderiv w)
    have h1s : HasFDerivAt (fun y ↦ (R ^ 2)⁻¹ * u (g y))
        ((R ^ 2)⁻¹ • ((fderiv ℝ u (g w)).comp (R • ContinuousLinearMap.id ℝ _))) w :=
      h1.const_smul (R ^ 2)⁻¹
    rw [h1s.fderiv]; ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    field_simp [hR.ne']
  have hdiff_df : DifferentiableAt ℝ (fderiv ℝ u) (g z) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 : HasFDerivAt (fun w ↦ R⁻¹ • fderiv ℝ u (g w))
      (R⁻¹ • ((fderiv ℝ (fderiv ℝ u) (g z)).comp (R • ContinuousLinearMap.id ℝ _))) z :=
    (hdiff_df.hasFDerivAt.comp z (hg_fderiv z)).const_smul R⁻¹
  have hfd2 : fderiv ℝ (fderiv ℝ (fun y ↦ (R ^ 2)⁻¹ * u (x₀ + R • y))) z =
      R⁻¹ • ((fderiv ℝ (fderiv ℝ u) (g z)).comp (R • ContinuousLinearMap.id ℝ _)) := by
    change fderiv ℝ (fderiv ℝ (fun y ↦ (R ^ 2)⁻¹ * u (g y))) z = _
    rw [hdf_eq.fderiv_eq, h2.fderiv]
  ext i j
  have hed : ∀ M' : Matrix (Fin N) (Fin N) ℝ, (EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ
      (M' *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) = M' i j := fun M' ↦ by
    simp [dotProduct, Matrix.mulVec]
  rw [← hed (euclidHessian _ z), ← fderiv_fderiv_eq_dotProduct_hessianMatrix hcd_res, hfd2,
    ← hed (euclidHessian u (x₀ + R • z))]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul,
    smul_eq_mul, fderiv_fderiv_eq_dotProduct_hessianMatrix hu, g, hed]
  field_simp [hR.ne']

/-- Finite-difference subsolution inequality for `Δ²_{h,γ} u` from concavity of `F`. -/
private lemma evansKrylov_diff2_subsolution {N : ℕ} {lam Lam C2Φ C2g : ℝ}
    (hlam : 0 < lam) {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {K : Set (Matrix (Fin N) (Fin N) ℝ)}
    {F : Matrix (Fin N) (Fin N) ℝ → ℝ}
    {DF : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hDF_ell : ∀ A ∈ K, (DF A).IsHermitian ∧
      (∀ ξ : Fin N → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (DF A *ᵥ ξ)) ∧
      (∀ ξ : Fin N → ℝ, ξ ⬝ᵥ (DF A *ᵥ ξ) ≤ Lam * (ξ ⬝ᵥ ξ)))
    (hF_conc : ∀ A ∈ K, ∀ B ∈ K, F B - F A ≤ (DF A * (B - A)).trace)
    (hu : ContDiffOn ℝ 2 u U)
    (hA_mem : ∀ x ∈ U, euclidHessian u x + Φ x ∈ K)
    (hPDE : ∀ x ∈ U, F (euclidHessian u x + Φ x) = g x)
    (hΦ_d2 : ∀ x ∈ U, ∀ γ h, ‖γ‖ = 1 → 0 < h → x + h • γ ∈ U → x - h • γ ∈ U →
      ∀ i j, |(Φ (x + h • γ) i j - 2 * Φ x i j + Φ (x - h • γ) i j) / h ^ 2| ≤ C2Φ)
    (hg_d2 : ∀ x ∈ U, ∀ γ h, ‖γ‖ = 1 → 0 < h → x + h • γ ∈ U → x - h • γ ∈ U →
      |(g (x + h • γ) - 2 * g x + g (x - h • γ)) / h ^ 2| ≤ C2g)
    {γ : EuclideanSpace ℝ (Fin N)} (hγ : ‖γ‖ = 1) {h : ℝ} (hh : 0 < h)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ U) (hx_add : x + h • γ ∈ U)
    (hx_sub : x - h • γ ∈ U) :
    -(C2g + (N : ℝ) ^ 2 * Lam * C2Φ) ≤
      ∑ i, ∑ j, DF (euclidHessian u x + Φ x) i j *
        fderiv ℝ (fderiv ℝ (fun y ↦ (u (y + h • γ) - 2 * u y + u (y - h • γ)) / h ^ 2)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  let A : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ := fun y ↦ euclidHessian u y + Φ y
  let a : Matrix (Fin N) (Fin N) ℝ := DF (A x)
  have h1 := hF_conc _ (hA_mem x hx) _ (hA_mem _ hx_add)
  have h2 := hF_conc _ (hA_mem x hx) _ (hA_mem _ hx_sub)
  rw [hPDE x hx, hPDE _ hx_add] at h1; rw [hPDE x hx, hPDE _ hx_sub] at h2
  have htr_add : (a * (A (x + h • γ) - A x)).trace + (a * (A (x - h • γ) - A x)).trace =
      (a * (A (x + h • γ) - (2 : ℝ) • A x + A (x - h • γ))).trace := by
    rw [← Matrix.trace_add, ← mul_add]; congr 2; ext i j; simp; ring
  have hsum : (g (x + h • γ) - 2 * g x + g (x - h • γ)) / h ^ 2 ≤
      (a * ((h ^ 2)⁻¹ • (A (x + h • γ) - (2 : ℝ) • A x + A (x - h • γ)))).trace := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  let w : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun y ↦ (u (y + h • γ) - 2 * u y + u (y - h • γ)) / h ^ 2
  have hu_at : ContDiffAt ℝ 2 u x := hu.contDiffAt (hU.mem_nhds hx)
  have hcd1 : ContDiffAt ℝ 2 (fun y ↦ u (y + h • γ)) x :=
    (hu.contDiffAt (hU.mem_nhds hx_add)).comp x (contDiffAt_id.add contDiffAt_const)
  have hcd2 : ContDiffAt ℝ 2 (fun y ↦ u (y - h • γ)) x :=
    (hu.contDiffAt (hU.mem_nhds hx_sub)).comp x (contDiffAt_id.sub contDiffAt_const)
  have hw_cd : ContDiffAt ℝ 2 w x :=
    ((hcd1.sub (contDiffAt_const.mul hu_at)).add hcd2).div_const _
  have hw_hess : euclidHessian w x =
      (h ^ 2)⁻¹ • (euclidHessian u (x + h • γ) - (2 : ℝ) • euclidHessian u x +
        euclidHessian u (x - h • γ)) := by
    let f1 : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ u (y + h • γ)
    let f2 : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ (-2 : ℝ) • u y
    let f3 : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ u (y - h • γ)
    have hcd1' : ContDiffAt ℝ 2 f1 x := hcd1
    have hcd2' : ContDiffAt ℝ 2 f3 x := hcd2
    have hw_eq : w = fun y ↦ (h ^ 2)⁻¹ • (f1 + (f2 + f3)) y := by
      ext y; simp only [w, f1, f2, f3, Pi.add_apply, smul_eq_mul, div_eq_inv_mul]; ring
    have hcd_neg : ContDiffAt ℝ 2 f2 x := hu_at.const_smul (-2)
    have hcd3 : ContDiffAt ℝ 2 (f2 + f3) x := hcd_neg.add hcd2'
    have hd_smul : ∀ (c : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ), ContDiffAt ℝ 2 f x →
        fderiv ℝ (fderiv ℝ (fun y ↦ c • f y)) x = c • fderiv ℝ (fderiv ℝ f) x := fun c f hf ↦ by
      have hd1 : fderiv ℝ (fun y ↦ c • f y) =ᶠ[𝓝 x] fun y ↦ c • fderiv ℝ f y := by
        filter_upwards [hf.eventually (by decide)] with z hz
        exact fderiv_const_smul (hz.differentiableAt two_ne_zero) c
      rw [hd1.fderiv_eq]
      exact fderiv_const_smul
        ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero) c
    have hd_add : ∀ {f₁ f₂ : EuclideanSpace ℝ (Fin N) → ℝ},
        ContDiffAt ℝ 2 f₁ x → ContDiffAt ℝ 2 f₂ x →
        fderiv ℝ (fderiv ℝ (f₁ + f₂)) x = fderiv ℝ (fderiv ℝ f₁) x + fderiv ℝ (fderiv ℝ f₂) x := by
      intro f₁ f₂ hf₁ hf₂
      have hd1 : fderiv ℝ (f₁ + f₂) =ᶠ[𝓝 x] fderiv ℝ f₁ + fderiv ℝ f₂ := by
        filter_upwards [hf₁.eventually (by decide), hf₂.eventually (by decide)] with z hz1 hz2
        exact fderiv_add (hz1.differentiableAt two_ne_zero) (hz2.differentiableAt two_ne_zero)
      rw [hd1.fderiv_eq]
      exact fderiv_add ((hf₁.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
        ((hf₂.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    have hf1_fd : fderiv ℝ (fderiv ℝ f1) x = fderiv ℝ (fderiv ℝ u) (x + h • γ) :=
      fderiv_fderiv_comp_add_right u (h • γ) x
    have hf3_fd : fderiv ℝ (fderiv ℝ f3) x = fderiv ℝ (fderiv ℝ u) (x - h • γ) := by
      rw [show f3 = fun y ↦ u (y + -(h • γ)) by ext y; simp [f3, sub_eq_add_neg]]
      simpa [sub_eq_add_neg] using fderiv_fderiv_comp_add_right u (-(h • γ)) x
    have hfd2_w : fderiv ℝ (fderiv ℝ w) x = (h ^ 2)⁻¹ • (fderiv ℝ (fderiv ℝ u) (x + h • γ) +
        ((-2 : ℝ) • fderiv ℝ (fderiv ℝ u) x + fderiv ℝ (fderiv ℝ u) (x - h • γ))) := by
      rw [hw_eq, hd_smul (h ^ 2)⁻¹ (f1 + (f2 + f3)) (hcd1'.add hcd3), hd_add hcd1' hcd3,
        hd_add hcd_neg hcd2', hd_smul (-2) u hu_at, hf1_fd, hf3_fd]
    ext i j
    have hed : ∀ M' : Matrix (Fin N) (Fin N) ℝ, (EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ
        (M' *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) = M' i j := fun M' ↦ by
      simp [dotProduct, Matrix.mulVec]
    rw [← hed (euclidHessian w x), ← fderiv_fderiv_eq_dotProduct_hessianMatrix hw_cd, hfd2_w]
    simp only [smul_apply, add_apply, smul_eq_mul, fderiv_fderiv_eq_dotProduct_hessianMatrix hu_at,
      fderiv_fderiv_eq_dotProduct_hessianMatrix (hu.contDiffAt (hU.mem_nhds hx_add)),
      fderiv_fderiv_eq_dotProduct_hessianMatrix (hu.contDiffAt (hU.mem_nhds hx_sub)), hed,
      Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply]
    ring
  let d2Φ : Matrix (Fin N) (Fin N) ℝ :=
    (h ^ 2)⁻¹ • (Φ (x + h • γ) - (2 : ℝ) • Φ x + Φ (x - h • γ))
  have hA_diff : (h ^ 2)⁻¹ • (A (x + h • γ) - (2 : ℝ) • A x + A (x - h • γ)) =
      euclidHessian w x + d2Φ := by
    rw [hw_hess]; ext i j
    simp only [A, d2Φ, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring
  rw [hA_diff, mul_add, Matrix.trace_add] at hsum
  rw [sum_mul_fderiv_fderiv_eq_trace_hessianMatrix (hDF_ell _ (hA_mem x hx)).1 hw_cd]
  have hg_bd := (abs_le.mp (hg_d2 x hx γ h hγ hh hx_add hx_sub)).1
  have hd2Φ_bd : ∀ i j, |d2Φ i j| ≤ C2Φ := fun i j ↦ by
    have h1 := hΦ_d2 x hx γ h hγ hh hx_add hx_sub i j
    rwa [show (Φ (x + h • γ) i j - 2 * Φ x i j + Φ (x - h • γ) i j) / h ^ 2 = d2Φ i j by
      simp only [d2Φ, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring]
      at h1
  have htr_d2Φ : |(a * d2Φ).trace| ≤ (N : ℝ) ^ 2 * Lam * C2Φ :=
    abs_trace_mul_le_of_isHermitian_bounds (hDF_ell _ (hA_mem x hx)).1
      (fun ξ ↦ le_trans (mul_nonneg hlam.le (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (ξ k)))
        ((hDF_ell _ (hA_mem x hx)).2.1 ξ))
      (hDF_ell _ (hA_mem x hx)).2.2 hd2Φ_bd
  linarith [(le_abs_self _).trans htr_d2Φ]

/-- Unit-ball interior Evans–Krylov $C^{2,\alpha_0}$ estimate on `ball 0 1 ⊂ ball 0 2` for
`F(D²u(x) + Φ(x)) = g(x)`. -/
private lemma evansKrylov_unitBall_add_matrix (N : ℕ) [NeZero N] {lam Lam : ℝ}
    (hlam : 0 < lam) (hle : lam ≤ Lam) :
    ∃ (α₀ : ℝ≥0) (C : ℝ), 0 < α₀ ∧ α₀ < 1 ∧ 0 < C ∧
      ∀ {M₂ LΦ C2Φ Lg C2g : ℝ},
        0 ≤ M₂ → 0 ≤ LΦ → 0 ≤ C2Φ → 0 ≤ Lg → 0 ≤ C2g →
        ∀ (K : Set (Matrix (Fin N) (Fin N) ℝ))
          (F : Matrix (Fin N) (Fin N) ℝ → ℝ)
          (DF : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
          (u : EuclideanSpace ℝ (Fin N) → ℝ)
          (Φ : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
          (g : EuclideanSpace ℝ (Fin N) → ℝ),
          (∀ A ∈ K, (DF A).IsHermitian ∧
            (∀ ξ : Fin N → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (DF A *ᵥ ξ)) ∧
            (∀ ξ : Fin N → ℝ, ξ ⬝ᵥ (DF A *ᵥ ξ) ≤ Lam * (ξ ⬝ᵥ ξ))) →
          (∀ A ∈ K, ∀ B ∈ K, F B - F A ≤ (DF A * (B - A)).trace) →
          (∀ A ∈ K, ∀ B ∈ K, ∃ a : Matrix (Fin N) (Fin N) ℝ, a.IsHermitian ∧
            (∀ ξ : Fin N → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a *ᵥ ξ)) ∧
            (∀ ξ : Fin N → ℝ, ξ ⬝ᵥ (a *ᵥ ξ) ≤ Lam * (ξ ⬝ᵥ ξ)) ∧
            F B - F A = (a * (B - A)).trace) →
          ContDiffOn ℝ 2 u (ball (0 : EuclideanSpace ℝ (Fin N)) 2) →
          (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2, euclidHessian u x + Φ x ∈ K) →
          (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2, F (euclidHessian u x + Φ x) = g x) →
          (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2, ∀ i j, |euclidHessian u x i j| ≤ M₂) →
          (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2,
            ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2,
              ∀ i j, |Φ x i j - Φ y i j| ≤ LΦ * dist x y) →
          (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2, ∀ γ h, ‖γ‖ = 1 → 0 < h →
            x + h • γ ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2 →
            x - h • γ ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2 →
            ∀ i j, |(Φ (x + h • γ) i j - 2 * Φ x i j + Φ (x - h • γ) i j) / h ^ 2| ≤ C2Φ) →
          (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2,
            ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2, |g x - g y| ≤ Lg * dist x y) →
          (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2, ∀ γ h, ‖γ‖ = 1 → 0 < h →
            x + h • γ ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2 →
            x - h • γ ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2 →
            |(g (x + h • γ) - 2 * g x + g (x - h • γ)) / h ^ 2| ≤ C2g) →
          ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1,
            ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ i j,
              |euclidHessian u x i j - euclidHessian u y i j| ≤
                C * (M₂ + LΦ + C2Φ + Lg + C2g) * dist x y ^ (α₀ : ℝ) := by
  have hLam : 0 < Lam := lt_of_lt_of_le hlam hle
  have hN_pos : 0 < N := NeZero.pos N
  have hsqN : 1 ≤ √(N : ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hN_pos)
  set ρ : ℝ := 32 * √(N : ℝ)
  have hρ_gt1 : 1 < ρ := by dsimp only [ρ]; nlinarith
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1
  set κ : ℝ := Lam / lam
  have hκ_pos : 0 < κ := by positivity
  obtain ⟨M, γ, β₀, β₁, hM_pos, hβ₀, hβ_le, hγ_norm, hγ_entry, hγ_rep⟩ :=
    exists_unitVec_rankOne_rep N hN_pos hlam hle
  have hβ₁ : 0 < β₁ := lt_of_lt_of_le hβ₀ hβ_le
  obtain ⟨C_W, p₀, hC_W, hp₀_pos, hp₀_half, hWH_dir⟩ := weakHarnack_hessian_dir_ball N hκ_pos
  have hp₀_le1 : p₀ ≤ 1 := by linarith
  have hM_r : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  set C_hom : ℝ := ((M : ℝ) + 1) ^ (p₀⁻¹) * (β₁ / β₀) * C_W
  have hC_hom : 0 < C_hom := by positivity
  set θ : ℝ := (M : ℝ) * C_hom / (1 + (M : ℝ) * C_hom)
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt1 : θ < 1 := by dsimp only [θ]; rw [div_lt_one (by positivity)]; linarith
  set α_r : ℝ := min (1 / 2) (-(Real.log θ) / (2 * Real.log ρ))
  have hlog_ρ : 0 < Real.log ρ := Real.log_pos hρ_gt1
  have hlog_θ : Real.log θ < 0 := Real.log_neg hθ_pos hθ_lt1
  have hα_pos : 0 < α_r := lt_min (by norm_num) (div_pos (neg_pos.mpr hlog_θ) (by positivity))
  have hα_lt1 : α_r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hθ_lt_ρα : θ < ρ ^ (-α_r) := by
    have h1 : α_r * Real.log ρ ≤ -(Real.log θ) / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hlog_ρ.le).trans_eq (by field_simp)
    calc θ = Real.exp (Real.log θ) := (Real.exp_log hθ_pos).symm
      _ < Real.exp (-α_r * Real.log ρ) := Real.exp_lt_exp.mpr (by linarith)
      _ = ρ ^ (-α_r) := by rw [Real.rpow_def_of_pos hρ_pos, mul_comm]
  set c_N : ℝ := 1 + (N : ℝ) ^ 2 * Lam
  set c_inh : ℝ := (M : ℝ) * ((M : ℝ) + 1) ^ (p₀⁻¹) *
    (2 * ρ * c_N / β₀ + (β₁ / β₀) * C_W * (M : ℝ) * (c_N / lam))
  set c_step : ℝ := c_inh / (1 + (M : ℝ) * C_hom)
  set c_W₀ : ℝ := 2 * (M : ℝ) * (N : ℝ) ^ 2
  set c_dyad : ℝ := max c_W₀ (c_step * ρ⁻¹ / (ρ ^ (-α_r) - θ))
  have hdiff_pos : 0 < ρ ^ (-α_r) - θ := sub_pos.mpr hθ_lt_ρα
  have hc_dyad : 0 ≤ c_dyad := (by positivity : 0 ≤ c_W₀).trans (le_max_left _ _)
  set C : ℝ := max (2 * (2 : ℝ) ^ α_r) (c_dyad * (2 * ρ) ^ α_r)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨⟨α_r, hα_pos.le⟩, C, by exact_mod_cast hα_pos, by exact_mod_cast hα_lt1, hC_pos, ?_⟩
  intro M₂ LΦ C2Φ Lg C2g hM₂ hLΦ hC2Φ hLg hC2g K F DF u Φ g
    hDF_ell hF_conc hF_mv hu hA_mem hPDE hM₂_u hΦ_lip hΦ_d2 hg_lip hg_d2
  set S : ℝ := M₂ + LΦ + C2Φ + Lg + C2g
  have hS_nn : 0 ≤ S := by positivity
  set K₀ : ℝ := C2g + (N : ℝ) ^ 2 * Lam * C2Φ
  set K₁ : ℝ := 2 * ρ * (Lg + (N : ℝ) ^ 2 * Lam * LΦ)
  have hK₀ : 0 ≤ K₀ := by positivity
  have hK₁ : 0 ≤ K₁ := by positivity
  set C_inh : ℝ := (M : ℝ) * ((M : ℝ) + 1) ^ (p₀⁻¹) *
    (K₁ / β₀ + (β₁ / β₀) * C_W * (M : ℝ) * (K₀ / lam))
  set C_step : ℝ := C_inh / (1 + (M : ℝ) * C_hom)
  have hC_step_nn : 0 ≤ C_step := by positivity
  have hK₀_le : K₀ ≤ c_N * S := (add_le_add (show C2g ≤ S by dsimp only [S]; linarith)
    (mul_le_mul_of_nonneg_left (show C2Φ ≤ S by dsimp only [S]; linarith)
      (by positivity))).trans_eq (by dsimp only [c_N]; ring)
  have hK₁_le : K₁ ≤ 2 * ρ * c_N * S := (mul_le_mul_of_nonneg_left (add_le_add
    (show Lg ≤ S by dsimp only [S]; linarith) (mul_le_mul_of_nonneg_left
      (show LΦ ≤ S by dsimp only [S]; linarith) (by positivity))) (by positivity)).trans_eq
    (by dsimp only [c_N]; ring)
  have hC_step_le : C_step ≤ c_step * S := by
    have hC_inh_le : C_inh ≤ c_inh * S := calc
      C_inh ≤ (M : ℝ) * ((M : ℝ) + 1) ^ (p₀⁻¹) * ((2 * ρ * c_N * S) / β₀ +
          (β₁ / β₀) * C_W * (M : ℝ) * ((c_N * S) / lam)) := by dsimp only [C_inh]; gcongr
        _ = c_inh * S := by dsimp only [c_inh]; ring
    calc C_step ≤ (c_inh * S) / (1 + (M : ℝ) * C_hom) :=
          div_le_div_of_nonneg_right hC_inh_le (by positivity)
      _ = c_step * S := by dsimp only [c_step]; ring
  set W₀ : ℝ := 2 * (M : ℝ) * (N : ℝ) ^ 2 * M₂
  set A_dyad : ℝ := c_dyad * S
  have hW₀_le : W₀ ≤ A_dyad :=
    (mul_le_mul_of_nonneg_left (by dsimp only [S]; linarith : M₂ ≤ S) (by positivity :
      0 ≤ c_W₀)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS_nn)
  have hC_step_dyad : C_step * ρ⁻¹ ≤ (ρ ^ (-α_r) - θ) * A_dyad := by
    have h2 : c_step * ρ⁻¹ ≤ (ρ ^ (-α_r) - θ) * c_dyad := by
      linarith [(div_le_iff₀ hdiff_pos).mp (le_max_right c_W₀ (c_step * ρ⁻¹ / (ρ ^ (-α_r) - θ)))]
    calc C_step * ρ⁻¹ ≤ (c_step * ρ⁻¹) * S := by nlinarith [hC_step_le, inv_pos.mpr hρ_pos]
      _ ≤ ((ρ ^ (-α_r) - θ) * c_dyad) * S := mul_le_mul_of_nonneg_right h2 hS_nn
      _ = (ρ ^ (-α_r) - θ) * A_dyad := by dsimp only [A_dyad]; ring
  let B₂ : Set (EuclideanSpace ℝ (Fin N)) := ball 0 2
  have hB₂_open : IsOpen B₂ := isOpen_ball
  let A : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ := fun x ↦ euclidHessian u x + Φ x
  let a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ := fun x ↦ DF (A x)
  have ha_ell_on : ∀ {s : Set (EuclideanSpace ℝ (Fin N))}, s ⊆ B₂ →
      UniformlyEllipticOn s a lam Lam := fun hs ↦
    uniformlyEllipticOn_of_isHermitian_bounds hlam hle
      (fun x hx ↦ (hDF_ell _ (hA_mem x (hs hx))).1)
      (fun x hx ↦ (hDF_ell _ (hA_mem x (hs hx))).2.1)
      (fun x hx ↦ (hDF_ell _ (hA_mem x (hs hx))).2.2)
  have hLam_κ : Lam ≤ κ * lam := by dsimp only [κ]; rw [div_mul_cancel₀ _ hlam.ne']
  let uDir : Fin M → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun l y ↦ (γ l).ofLp ⬝ᵥ (euclidHessian u y *ᵥ (γ l).ofLp)
  have huDir_contOn : ∀ l, ContinuousOn (uDir l) B₂ := fun l ↦
    continuousOn_hessian_dir hB₂_open hu (γ l)
  have huDir_bound : ∀ l, ∀ y ∈ B₂, |uDir l y| ≤ (N : ℝ) ^ 2 * M₂ := fun l y hy ↦ by
    have hcoord : ∀ i : Fin N, |(γ l).ofLp i| ≤ 1 := fun i ↦ by
      have := PiLp.norm_apply_le (γ l) i; rwa [Real.norm_eq_abs, hγ_norm l] at this
    simp only [uDir, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
      Finset.abs_sum_le_sum_abs _ _).trans ?_)
    calc ∑ i : Fin N, ∑ j : Fin N, |(γ l).ofLp i * (euclidHessian u y i j * (γ l).ofLp j)|
        ≤ ∑ _i : Fin N, ∑ _j : Fin N, M₂ := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_mul]
            exact (mul_le_mul (hcoord i) (mul_le_mul (hM₂_u y hy i j) (hcoord j)
              (abs_nonneg _) hM₂) (by positivity) zero_le_one).trans_eq (by ring)
      _ = (N : ℝ) ^ 2 * M₂ := by simp [nsmul_eq_mul]; ring
  have hosc_bound : ∀ x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1, ∀ j : ℕ,
      ∑ l : Fin M, (sSup (uDir l '' closedBall x₀ ((1 / 2 : ℝ) * ρ ^ (-(j : ℤ)))) -
        sInf (uDir l '' closedBall x₀ ((1 / 2 : ℝ) * ρ ^ (-(j : ℤ))))) ≤
        A_dyad * ρ ^ (-α_r * (j : ℝ)) := by
    intro x₀ hx₀ j
    have hx₀_norm : dist x₀ 0 < 1 := mem_ball.mp hx₀
    let Msup (l : Fin M) (r : ℝ) : ℝ := sSup (uDir l '' closedBall x₀ r)
    let Minf (l : Fin M) (r : ℝ) : ℝ := sInf (uDir l '' closedBall x₀ r)
    let W (r : ℝ) : ℝ := ∑ l : Fin M, (Msup l r - Minf l r)
    have hstep_W : ∀ R : ℝ, 0 < R → ρ * R ≤ 1 / 2 → W R ≤ θ * W (ρ * R) + C_step * R := by
      intro R hR hρR_le
      have hR_le_ρR : R ≤ ρ * R := le_mul_of_one_le_left hR.le hρ_gt1.le
      have hR_le1 : R ≤ 1 := hR_le_ρR.trans (hρR_le.trans (by norm_num))
      have hcball_sub_B₂ : closedBall x₀ (ρ * R) ⊆ B₂ := fun z hz ↦ by
        rw [mem_ball]; exact (dist_triangle z x₀ 0).trans_lt (by linarith [mem_closedBall.mp hz])
      have hball_big_sub : ball x₀ (ρ * R + 1 / 4) ⊆ B₂ := fun z hz ↦ by
        rw [mem_ball] at hz ⊢; exact (dist_triangle z x₀ 0).trans_lt (by linarith)
      have hball_mid_sub : ball x₀ (ρ * R) ⊆ B₂ := ball_subset_closedBall.trans hcball_sub_B₂
      have hball_small_sub : ball x₀ R ⊆ B₂ := (ball_subset_ball hR_le_ρR).trans hball_mid_sub
      have hcball_small_sub : closedBall x₀ R ⊆ B₂ :=
        (closedBall_subset_closedBall hR_le_ρR).trans hcball_sub_B₂
      refine evansKrylov_osc_step hlam hβ₀ hβ_le hC_W hp₀_pos hp₀_le1 hK₀ hK₁ hρ_gt1
        uDir x₀ hR hR_le1 (fun l ↦ (huDir_contOn l).mono hcball_sub_B₂) ?_ ?_
      · intro x hx y hy
        have hx_B₂ : x ∈ B₂ := hball_small_sub hx
        have hy_B₂ : y ∈ B₂ := hcball_small_sub hy
        obtain ⟨abar, habar_h, habar_lo, habar_hi, habar_eq⟩ :=
          hF_mv _ (hA_mem y hy_B₂) _ (hA_mem x hx_B₂)
        rw [hPDE x hx_B₂, hPDE y hy_B₂] at habar_eq
        obtain ⟨β, hβ_bd, hβ_tr⟩ := hγ_rep abar habar_h habar_lo habar_hi
        refine ⟨β, hβ_bd, ?_⟩
        have hA_sub : A x - A y = (euclidHessian u x - euclidHessian u y) + (Φ x - Φ y) := by
          ext i j; simp [A]; ring
        rw [hA_sub, mul_add, Matrix.trace_add, hβ_tr] at habar_eq
        have hsum_dir : ∑ l : Fin M, β l * (uDir l x - uDir l y) =
            g x - g y - (abar * (Φ x - Φ y)).trace := by
          have hlin : ∑ l : Fin M, β l * ((γ l).ofLp ⬝ᵥ
              ((euclidHessian u x - euclidHessian u y) *ᵥ (γ l).ofLp)) =
              ∑ l : Fin M, β l * (uDir l x - uDir l y) :=
            Finset.sum_congr rfl fun l _ ↦ by simp only [uDir, Matrix.sub_mulVec, dotProduct_sub]
          linarith
        have hdist_xy : dist x y ≤ 2 * ρ * R := by
          calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle _ _ _
            _ = dist x x₀ + dist y x₀ := by rw [dist_comm x₀ y]
            _ ≤ R + R := add_le_add (mem_ball.mp hx).le (mem_closedBall.mp hy)
            _ ≤ 2 * ρ * R := by linarith
        have hg1 : g x - g y ≤ Lg * dist x y := (le_abs_self _).trans (hg_lip x hx_B₂ y hy_B₂)
        have htr_Φ : |(abar * (Φ x - Φ y)).trace| ≤ (N : ℝ) ^ 2 * Lam * (LΦ * dist x y) :=
          abs_trace_mul_le_of_isHermitian_bounds habar_h
            (fun ξ ↦ le_trans (mul_nonneg hlam.le
              (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (ξ k))) (habar_lo ξ))
            habar_hi (fun i j ↦ hΦ_lip x hx_B₂ y hy_B₂ i j)
        have hneg_tr : -(abar * (Φ x - Φ y)).trace ≤ (N : ℝ) ^ 2 * Lam * LΦ * dist x y := by
          linarith [neg_le_abs ((abar * (Φ x - Φ y)).trace)]
        calc ∑ l : Fin M, β l * (uDir l x - uDir l y)
            = g x - g y - (abar * (Φ x - Φ y)).trace := hsum_dir
          _ ≤ (Lg + (N : ℝ) ^ 2 * Lam * LΦ) * dist x y := by linarith
          _ ≤ (Lg + (N : ℝ) ^ 2 * Lam * LΦ) * (2 * ρ * R) :=
              mul_le_mul_of_nonneg_left hdist_xy (by positivity)
          _ = K₁ * R := by dsimp only [K₁]; ring
      · intro l
        refine hWH_dir hR (by norm_num : (0 : ℝ) < 1 / 4) hK₀ (hγ_norm l)
          (ha_ell_on hball_mid_sub) hLam_κ (hu.mono hball_big_sub) ?_
        intro h hh_pos hh_lt x hx
        have hshift : ∀ s : ℝ, |s| < 1 / 4 → x + s • γ l ∈ B₂ := fun s hs ↦ hball_big_sub (by
          rw [mem_ball] at hx ⊢
          calc dist (x + s • γ l) x₀ ≤ dist (x + s • γ l) x + dist x x₀ := dist_triangle _ _ _
            _ = |s| + dist x x₀ := by
                rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hγ_norm l, mul_one,
                  Real.norm_eq_abs]
            _ < ρ * R + 1 / 4 := by linarith)
        have hx_add := hshift h (by rwa [abs_of_pos hh_pos])
        have hx_sub : x - h • γ l ∈ B₂ := by
          simpa [sub_eq_add_neg, neg_smul] using hshift (-h) (by rwa [abs_neg, abs_of_pos hh_pos])
        exact evansKrylov_diff2_subsolution hlam hB₂_open hDF_ell hF_conc hu hA_mem hPDE
          hΦ_d2 hg_d2 (hγ_norm l) hh_pos (hball_mid_sub hx) hx_add hx_sub
    induction j with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one, mul_zero, Real.rpow_zero]
      have hcb_half_sub : closedBall x₀ (1 / 2 : ℝ) ⊆ B₂ := fun z hz ↦ by
        rw [mem_ball]; exact (dist_triangle z x₀ 0).trans_lt (by linarith [mem_closedBall.mp hz])
      have hW1 : W (1 / 2) ≤ W₀ := by
        calc W (1 / 2) = ∑ l : Fin M, (Msup l (1 / 2) - Minf l (1 / 2)) := rfl
          _ ≤ ∑ _l : Fin M, (2 * (N : ℝ) ^ 2 * M₂) := Finset.sum_le_sum fun l _ ↦ by
              have hsup : Msup l (1 / 2) ≤ (N : ℝ) ^ 2 * M₂ :=
                csSup_le ⟨uDir l x₀, x₀, mem_closedBall_self (by norm_num), rfl⟩ fun _ ⟨z, hz, hr⟩ ↦
                  hr ▸ (le_abs_self _).trans (huDir_bound l z (hcb_half_sub hz))
              have hinf : -((N : ℝ) ^ 2 * M₂) ≤ Minf l (1 / 2) :=
                le_csInf ⟨uDir l x₀, x₀, mem_closedBall_self (by norm_num), rfl⟩ fun _ ⟨z, hz, hr⟩ ↦
                  hr ▸ (abs_le.mp (huDir_bound l z (hcb_half_sub hz))).1
              linarith
          _ = W₀ := by simp [W₀, nsmul_eq_mul]; ring
      exact hW1.trans hW₀_le
    | succ j ih =>
      have hRj_pos : 0 < (1 / 2 : ℝ) * ρ ^ (-((j + 1 : ℕ) : ℤ)) :=
        mul_pos (by norm_num) (zpow_pos hρ_pos _)
      have hρ_mul : ρ * ((1 / 2 : ℝ) * ρ ^ (-((j + 1 : ℕ) : ℤ))) =
          (1 / 2 : ℝ) * ρ ^ (-(j : ℤ)) := by
        rw [mul_left_comm, show -((j + 1 : ℕ) : ℤ) = -(j : ℤ) - 1 by omega,
          zpow_sub_one₀ hρ_pos.ne', mul_comm (ρ ^ (-(j : ℤ))), ← mul_assoc ρ ρ⁻¹,
          mul_inv_cancel₀ hρ_pos.ne', one_mul]
      have hρR_le : ρ * ((1 / 2 : ℝ) * ρ ^ (-((j + 1 : ℕ) : ℤ))) ≤ 1 / 2 := by
        rw [hρ_mul]
        exact mul_le_of_le_one_right (by norm_num) (by
          rw [_root_.zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hρ_gt1.le))
      have hstep := hstep_W ((1 / 2 : ℝ) * ρ ^ (-((j + 1 : ℕ) : ℤ))) hRj_pos hρR_le
      rw [hρ_mul] at hstep
      have hpow_le : (1 / 2 : ℝ) * ρ ^ (-((j + 1 : ℕ) : ℤ)) ≤ ρ⁻¹ * ρ ^ (-α_r * (j : ℝ)) := by
        have hlhs : ρ ^ (-((j + 1 : ℕ) : ℤ)) = ρ⁻¹ * ρ ^ (-(j : ℝ)) := by
          rw [show -((j + 1 : ℕ) : ℤ) = -(1 : ℤ) + -(j : ℤ) by omega,
            zpow_add₀ hρ_pos.ne', _root_.zpow_neg_one, ← Real.rpow_intCast, Int.cast_neg,
            Int.cast_natCast]
        have hexp : -(j : ℝ) ≤ -α_r * (j : ℝ) := by
          rw [neg_mul]; exact neg_le_neg (mul_le_of_le_one_left (Nat.cast_nonneg j) hα_lt1.le)
        calc (1 / 2 : ℝ) * ρ ^ (-((j + 1 : ℕ) : ℤ))
            ≤ 1 * ρ ^ (-((j + 1 : ℕ) : ℤ)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (zpow_pos hρ_pos _).le
          _ = ρ⁻¹ * ρ ^ (-(j : ℝ)) := by rw [one_mul, hlhs]
          _ ≤ ρ⁻¹ * ρ ^ (-α_r * (j : ℝ)) := mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hρ_gt1.le hexp) (inv_pos.mpr hρ_pos).le
      have hexp_succ : ρ ^ (-α_r * ((j + 1 : ℕ) : ℝ)) = ρ ^ (-α_r) * ρ ^ (-α_r * (j : ℝ)) := by
        rw [← Real.rpow_add hρ_pos]; congr 1; push_cast; ring
      exact calc W ((1 / 2 : ℝ) * ρ ^ (-((j + 1 : ℕ) : ℤ)))
          ≤ θ * W ((1 / 2 : ℝ) * ρ ^ (-(j : ℤ))) +
              C_step * ((1 / 2 : ℝ) * ρ ^ (-((j + 1 : ℕ) : ℤ))) := hstep
        _ ≤ θ * (A_dyad * ρ ^ (-α_r * (j : ℝ))) + C_step * (ρ⁻¹ * ρ ^ (-α_r * (j : ℝ))) :=
            add_le_add (mul_le_mul_of_nonneg_left ih hθ_pos.le)
              (mul_le_mul_of_nonneg_left hpow_le hC_step_nn)
        _ = (θ * A_dyad + C_step * ρ⁻¹) * ρ ^ (-α_r * (j : ℝ)) := by ring
        _ ≤ (ρ ^ (-α_r) * A_dyad) * ρ ^ (-α_r * (j : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hρ_pos.le _)
        _ = A_dyad * ρ ^ (-α_r * ((j + 1 : ℕ) : ℝ)) := by rw [hexp_succ]; ring
  intro x hx y hy i j
  have hx_B₂ : x ∈ B₂ := ball_subset_ball (by norm_num) hx
  have hy_B₂ : y ∈ B₂ := ball_subset_ball (by norm_num) hy
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with hd0 | hdpos
  · have hxy : x = y := dist_eq_zero.mp hd0.symm; subst hxy; rw [sub_self, abs_zero]; positivity
  · by_cases hd_half : 1 / 2 ≤ dist x y
    · have h1 : |euclidHessian u x i j - euclidHessian u y i j| ≤ 2 * M₂ := by
        linarith [abs_sub (euclidHessian u x i j) (euclidHessian u y i j),
          hM₂_u x hx_B₂ i j, hM₂_u y hy_B₂ i j]
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ α_r * dist x y ^ α_r := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hdpos.le]
        exact Real.one_le_rpow (by linarith) hα_pos.le
      have hM₂_le : M₂ ≤ S := by dsimp only [S]; linarith
      have hC_ge : 2 * (2 : ℝ) ^ α_r ≤ C := le_max_left _ _
      calc |euclidHessian u x i j - euclidHessian u y i j|
          ≤ 2 * M₂ := h1
        _ ≤ 2 * S := mul_le_mul_of_nonneg_left hM₂_le (by norm_num)
        _ = (2 * 1) * S := by ring
        _ ≤ (2 * ((2 : ℝ) ^ α_r * dist x y ^ α_r)) * S :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) hS_nn
        _ = (2 * (2 : ℝ) ^ α_r) * S * dist x y ^ α_r := by ring
        _ ≤ C * S * dist x y ^ α_r := by gcongr
    · push Not at hd_half
      have hd'_pos : 0 < 2 * dist x y := by positivity
      set m : ℕ := ⌊-Real.logb ρ (2 * dist x y)⌋₊
      have hlog_pos : 0 < -Real.logb ρ (2 * dist x y) :=
        neg_pos.mpr (Real.logb_neg hρ_gt1 hd'_pos (by linarith))
      have hm_le : (m : ℝ) ≤ -Real.logb ρ (2 * dist x y) := Nat.floor_le hlog_pos.le
      have hm_gt : -Real.logb ρ (2 * dist x y) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hd_le : dist x y ≤ (1 / 2 : ℝ) * ρ ^ (-(m : ℤ)) := by
        have h2 := Real.rpow_le_rpow_of_exponent_le hρ_gt1.le
          (show Real.logb ρ (2 * dist x y) ≤ -(m : ℝ) by linarith)
        rw [Real.rpow_logb hρ_pos hρ_gt1.ne' hd'_pos] at h2
        have h2' : 2 * dist x y ≤ ρ ^ (-(m : ℤ)) := by simpa [Real.rpow_intCast] using h2
        linarith
      have hd_ge : ρ ^ (-((m : ℝ) + 1)) ≤ 2 * dist x y := by
        have h2 := Real.rpow_le_rpow_of_exponent_le hρ_gt1.le
          (show -((m : ℝ) + 1) ≤ Real.logb ρ (2 * dist x y) by linarith)
        rwa [Real.rpow_logb hρ_pos hρ_gt1.ne' hd'_pos] at h2
      have hdiff_symm : (euclidHessian u x - euclidHessian u y).IsHermitian :=
        (hessianMatrix_isHermitian_of_contDiffAt (hu.contDiffAt (hB₂_open.mem_nhds hx_B₂))).sub
          (hessianMatrix_isHermitian_of_contDiffAt (hu.contDiffAt (hB₂_open.mem_nhds hy_B₂)))
      have hdir_le : ∀ l : Fin M,
          |(γ l).ofLp ⬝ᵥ ((euclidHessian u x - euclidHessian u y) *ᵥ (γ l).ofLp)| ≤
            A_dyad * ρ ^ (-α_r * (m : ℝ)) := fun l ↦ by
        rw [show (γ l).ofLp ⬝ᵥ ((euclidHessian u x - euclidHessian u y) *ᵥ (γ l).ofLp) =
            uDir l x - uDir l y by simp [uDir, Matrix.sub_mulVec, dotProduct_sub]]
        set rm : ℝ := (1 / 2 : ℝ) * ρ ^ (-(m : ℤ))
        have hx_in : x ∈ closedBall x rm :=
          mem_closedBall_self (mul_nonneg (by norm_num) (zpow_pos hρ_pos _).le)
        have hy_in : y ∈ closedBall x rm := by rw [mem_closedBall, dist_comm]; exact hd_le
        have hcb_m_sub : closedBall x rm ⊆ B₂ := fun z hz ↦ by
          rw [mem_ball]
          have hpow1 : rm ≤ 1 / 2 := mul_le_of_le_one_right (by norm_num) (by
            rw [_root_.zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hρ_gt1.le))
          exact (dist_triangle z x 0).trans_lt (by linarith [mem_closedBall.mp hz, mem_ball.mp hx])
        have hcont_l : ∀ l', ContinuousOn (uDir l') (closedBall x rm) := fun l' ↦
          (huDir_contOn l').mono hcb_m_sub
        have hbddA := ((isCompact_closedBall x rm).image_of_continuousOn (hcont_l l)).bddAbove
        have hbddB := ((isCompact_closedBall x rm).image_of_continuousOn (hcont_l l)).bddBelow
        have habs : |uDir l x - uDir l y| ≤
            sSup (uDir l '' closedBall x rm) - sInf (uDir l '' closedBall x rm) := by
          refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
          · linarith [le_csSup hbddA ⟨x, hx_in, rfl⟩, csInf_le hbddB ⟨y, hy_in, rfl⟩]
          · linarith [le_csSup hbddA ⟨y, hy_in, rfl⟩, csInf_le hbddB ⟨x, hx_in, rfl⟩]
        have hsingle := Finset.single_le_sum (f := fun l' : Fin M ↦
            sSup (uDir l' '' closedBall x rm) - sInf (uDir l' '' closedBall x rm))
          (fun l' _ ↦ by
            have h1 := csInf_le (((isCompact_closedBall x rm).image_of_continuousOn
              (hcont_l l')).bddBelow) ⟨x, hx_in, rfl⟩
            have h2 := le_csSup (((isCompact_closedBall x rm).image_of_continuousOn
              (hcont_l l')).bddAbove) ⟨x, hx_in, rfl⟩
            linarith) (Finset.mem_univ l)
        exact habs.trans (hsingle.trans (by dsimp only [rm]; exact hosc_bound x hx m))
      have hentry := hγ_entry (euclidHessian u x - euclidHessian u y)
        (A_dyad * ρ ^ (-α_r * (m : ℝ))) hdiff_symm hdir_le i j
      simp only [Matrix.sub_apply] at hentry
      have hscale : A_dyad * ρ ^ (-α_r * (m : ℝ)) ≤ A_dyad * (2 * ρ) ^ α_r * dist x y ^ α_r := by
        have hpow_d : ρ ^ (-α_r * ((m : ℝ) + 1)) ≤ (2 : ℝ) ^ α_r * dist x y ^ α_r := by
          have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hρ_pos.le _) hd_ge hα_pos.le
          rwa [← Real.rpow_mul hρ_pos.le,
            show -((m : ℝ) + 1) * α_r = -α_r * ((m : ℝ) + 1) by ring,
            Real.mul_rpow (by norm_num) hdpos.le] at h1
        have hsplit : ρ ^ (-α_r * (m : ℝ)) = ρ ^ α_r * ρ ^ (-α_r * ((m : ℝ) + 1)) := by
          rw [← Real.rpow_add hρ_pos]; congr 1; ring
        have h2ρ : ρ ^ α_r * (2 : ℝ) ^ α_r = (2 * ρ) ^ α_r := by
          rw [← Real.mul_rpow hρ_pos.le (by norm_num), mul_comm]
        calc A_dyad * ρ ^ (-α_r * (m : ℝ))
            = A_dyad * ρ ^ α_r * ρ ^ (-α_r * ((m : ℝ) + 1)) := by rw [hsplit, ← mul_assoc]
          _ ≤ A_dyad * ρ ^ α_r * ((2 : ℝ) ^ α_r * dist x y ^ α_r) := mul_le_mul_of_nonneg_left
              hpow_d (mul_nonneg (mul_nonneg hc_dyad hS_nn) (Real.rpow_nonneg hρ_pos.le _))
          _ = A_dyad * (2 * ρ) ^ α_r * dist x y ^ α_r := by
              rw [← mul_assoc, mul_assoc A_dyad (ρ ^ α_r) ((2 : ℝ) ^ α_r), h2ρ]
      have hC_ge : c_dyad * (2 * ρ) ^ α_r ≤ C := le_max_right _ _
      calc |euclidHessian u x i j - euclidHessian u y i j|
          ≤ A_dyad * ρ ^ (-α_r * (m : ℝ)) := hentry
        _ ≤ A_dyad * (2 * ρ) ^ α_r * dist x y ^ α_r := hscale
        _ = (c_dyad * (2 * ρ) ^ α_r) * S * dist x y ^ α_r := by dsimp only [A_dyad]; ring
        _ ≤ C * S * dist x y ^ α_r := by gcongr

/-- **Interior Evans–Krylov $C^{2,\alpha_0}$ Estimate with Matrix Shift**:
for `N ≥ 1` and `0 < lam ≤ Lam`, there exist a universal Hölder exponent `α₀ ∈ (0, 1)` and a
universal constant `C > 0`, depending ONLY on `(N, lam, Lam)`, such that for any center
`x₀ ∈ ℝ^N`, radius `R > 0`, bounds `M₂, LΦ, C2Φ, Lg, C2g ≥ 0`, and any `u ∈ C²(B(x₀, 2R))`
solving `F(D²u(x) + Φ(x)) = g(x)` on `B(x₀, 2R)` where `F` is concave and uniformly elliptic
with constants `(lam, Lam)` on `K ⊇ (D²u + Φ)(B(x₀, 2R))`, `|D²u(x)_{ij}| ≤ M₂`, and `Φ, g`
are Lipschitz with bounded second difference quotients on `B(x₀, 2R)`, one has
`|D²u(x)_{ij} - D²u(y)_{ij}|` bounded by
`C * (M₂ + R * LΦ + R^2 * C2Φ + R * Lg + R^2 * C2g) * (dist x y / R) ^ α₀`
for all `x, y ∈ B(x₀, R)` and `i, j ∈ Fin N`. -/
public theorem exists_evansKrylov_interior_holder_add_matrix (N : ℕ) [NeZero N] {lam Lam : ℝ}
    (hlam : 0 < lam) (hle : lam ≤ Lam) :
    ∃ (α₀ : ℝ≥0) (C : ℝ), 0 < α₀ ∧ α₀ < 1 ∧ 0 < C ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {R M₂ LΦ C2Φ Lg C2g : ℝ},
        0 < R → 0 ≤ M₂ → 0 ≤ LΦ → 0 ≤ C2Φ → 0 ≤ Lg → 0 ≤ C2g →
        ∀ (K : Set (Matrix (Fin N) (Fin N) ℝ))
          (F : Matrix (Fin N) (Fin N) ℝ → ℝ)
          (DF : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
          (u : EuclideanSpace ℝ (Fin N) → ℝ)
          (Φ : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
          (g : EuclideanSpace ℝ (Fin N) → ℝ),
          (∀ A ∈ K, (DF A).IsHermitian ∧
            (∀ ξ : Fin N → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (DF A *ᵥ ξ)) ∧
            (∀ ξ : Fin N → ℝ, ξ ⬝ᵥ (DF A *ᵥ ξ) ≤ Lam * (ξ ⬝ᵥ ξ))) →
          (∀ A ∈ K, ∀ B ∈ K, F B - F A ≤ (DF A * (B - A)).trace) →
          (∀ A ∈ K, ∀ B ∈ K, ∃ a : Matrix (Fin N) (Fin N) ℝ, a.IsHermitian ∧
            (∀ ξ : Fin N → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a *ᵥ ξ)) ∧
            (∀ ξ : Fin N → ℝ, ξ ⬝ᵥ (a *ᵥ ξ) ≤ Lam * (ξ ⬝ᵥ ξ)) ∧
            F B - F A = (a * (B - A)).trace) →
          ContDiffOn ℝ 2 u (ball x₀ (2 * R)) →
          (∀ x ∈ ball x₀ (2 * R), euclidHessian u x + Φ x ∈ K) →
          (∀ x ∈ ball x₀ (2 * R), F (euclidHessian u x + Φ x) = g x) →
          (∀ x ∈ ball x₀ (2 * R), ∀ i j, |euclidHessian u x i j| ≤ M₂) →
          (∀ x ∈ ball x₀ (2 * R), ∀ y ∈ ball x₀ (2 * R),
            ∀ i j, |Φ x i j - Φ y i j| ≤ LΦ * dist x y) →
          (∀ x ∈ ball x₀ (2 * R), ∀ γ h, ‖γ‖ = 1 → 0 < h →
            x + h • γ ∈ ball x₀ (2 * R) → x - h • γ ∈ ball x₀ (2 * R) →
            ∀ i j, |(Φ (x + h • γ) i j - 2 * Φ x i j + Φ (x - h • γ) i j) / h ^ 2| ≤ C2Φ) →
          (∀ x ∈ ball x₀ (2 * R), ∀ y ∈ ball x₀ (2 * R), |g x - g y| ≤ Lg * dist x y) →
          (∀ x ∈ ball x₀ (2 * R), ∀ γ h, ‖γ‖ = 1 → 0 < h →
            x + h • γ ∈ ball x₀ (2 * R) → x - h • γ ∈ ball x₀ (2 * R) →
            |(g (x + h • γ) - 2 * g x + g (x - h • γ)) / h ^ 2| ≤ C2g) →
          ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, ∀ i j,
            |euclidHessian u x i j - euclidHessian u y i j| ≤
              C * (M₂ + R * LΦ + R ^ 2 * C2Φ + R * Lg + R ^ 2 * C2g) *
                (dist x y / R) ^ (α₀ : ℝ) := by
  obtain ⟨α₀, C, hα₀_pos, hα₀_lt1, hC_pos, hunit⟩ :=
    evansKrylov_unitBall_add_matrix N hlam hle
  refine ⟨α₀, C, hα₀_pos, hα₀_lt1, hC_pos, fun x₀ R M₂ LΦ C2Φ Lg C2g hR hM₂ hLΦ hC2Φ hLg hC2g
      K F DF u Φ g hDF_ell hF_conc hF_mv hu hA_mem hPDE hM₂_u hΦ_lip hΦ_d2 hg_lip hg_d2
      x hx y hy i j ↦ ?_⟩
  let u' : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ (R ^ 2)⁻¹ * u (x₀ + R • z)
  let Φ' : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ := fun z ↦ Φ (x₀ + R • z)
  let g' : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ g (x₀ + R • z)
  have hmap_ball : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2, x₀ + R • z ∈ ball x₀ (2 * R) := by
    intro z hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
    rw [mem_ball, dist_zero_right] at hz; nlinarith
  have hdist_scale : ∀ z₁ z₂ : EuclideanSpace ℝ (Fin N),
      dist (x₀ + R • z₁) (x₀ + R • z₂) = R * dist z₁ z₂ := fun z₁ z₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hR.le]
  have haff : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin N) ↦ x₀ + R • z) :=
    contDiff_const.add (contDiff_id.const_smul R)
  have hu'_cd : ContDiffOn ℝ 2 u' (ball (0 : EuclideanSpace ℝ (Fin N)) 2) :=
    contDiffOn_const.mul (hu.comp haff.contDiffOn hmap_ball)
  have hu'_hess : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 2,
      euclidHessian u' z = euclidHessian u (x₀ + R • z) := fun z hz ↦
    euclidHessian_rescale x₀ hR z (hu.contDiffAt (isOpen_ball.mem_nhds (hmap_ball z hz)))
  have hmap_add : ∀ {z γ : EuclideanSpace ℝ (Fin N)} {h : ℝ}, z + h • γ ∈ ball 0 2 →
      (x₀ + R • z) + (R * h) • γ ∈ ball x₀ (2 * R) := fun hz ↦ by
    simpa [smul_add, mul_smul, add_assoc] using hmap_ball _ hz
  have hmap_sub : ∀ {z γ : EuclideanSpace ℝ (Fin N)} {h : ℝ}, z - h • γ ∈ ball 0 2 →
      (x₀ + R • z) - (R * h) • γ ∈ ball x₀ (2 * R) := fun hz ↦ by
    simpa [smul_sub, mul_smul, add_sub_assoc] using hmap_ball _ hz
  have hunit_app := hunit hM₂ (mul_nonneg hR.le hLΦ) (mul_nonneg (sq_nonneg R) hC2Φ)
    (mul_nonneg hR.le hLg) (mul_nonneg (sq_nonneg R) hC2g)
    K F DF u' Φ' g' hDF_ell hF_conc hF_mv hu'_cd
    (fun z hz ↦ by rw [hu'_hess z hz]; exact hA_mem _ (hmap_ball z hz))
    (fun z hz ↦ by rw [hu'_hess z hz]; exact hPDE _ (hmap_ball z hz))
    (fun z hz a b ↦ by rw [hu'_hess z hz]; exact hM₂_u _ (hmap_ball z hz) a b)
    (fun z₁ hz₁ z₂ hz₂ a b ↦ by
      have h := hΦ_lip _ (hmap_ball z₁ hz₁) _ (hmap_ball z₂ hz₂) a b
      rw [hdist_scale] at h; simpa [Φ', mul_assoc, mul_left_comm, mul_comm] using h)
    (fun z hz γ h hγ hh h_add h_sub a b ↦ by
      have hb := hΦ_d2 _ (hmap_ball z hz) γ (R * h) hγ (mul_pos hR hh)
        (hmap_add h_add) (hmap_sub h_sub) a b
      rw [show (Φ' (z + h • γ) a b - 2 * Φ' z a b + Φ' (z - h • γ) a b) / h ^ 2 = R ^ 2 *
        ((Φ ((x₀ + R • z) + (R * h) • γ) a b - 2 * Φ (x₀ + R • z) a b +
          Φ ((x₀ + R • z) - (R * h) • γ) a b) / (R * h) ^ 2) by
        simp only [Φ', smul_add, smul_sub, mul_smul, add_assoc, add_sub_assoc]
        field_simp [hR.ne', hh.ne'], abs_mul, abs_of_nonneg (sq_nonneg R)]
      exact mul_le_mul_of_nonneg_left hb (sq_nonneg R))
    (fun z₁ hz₁ z₂ hz₂ ↦ by
      have h := hg_lip _ (hmap_ball z₁ hz₁) _ (hmap_ball z₂ hz₂)
      rw [hdist_scale] at h; simpa [g', mul_assoc, mul_left_comm, mul_comm] using h)
    (fun z hz γ h hγ hh h_add h_sub ↦ by
      have hb := hg_d2 _ (hmap_ball z hz) γ (R * h) hγ (mul_pos hR hh)
        (hmap_add h_add) (hmap_sub h_sub)
      rw [show (g' (z + h • γ) - 2 * g' z + g' (z - h • γ)) / h ^ 2 = R ^ 2 *
        ((g ((x₀ + R • z) + (R * h) • γ) - 2 * g (x₀ + R • z) +
          g ((x₀ + R • z) - (R * h) • γ)) / (R * h) ^ 2) by
        simp only [g', smul_add, smul_sub, mul_smul, add_assoc, add_sub_assoc]
        field_simp [hR.ne', hh.ne'], abs_mul, abs_of_nonneg (sq_nonneg R)]
      exact mul_le_mul_of_nonneg_left hb (sq_nonneg R))
  let zx : EuclideanSpace ℝ (Fin N) := R⁻¹ • (x - x₀)
  let zy : EuclideanSpace ℝ (Fin N) := R⁻¹ • (y - x₀)
  have hmem_unit : ∀ w ∈ ball x₀ R, R⁻¹ • (w - x₀) ∈ ball (0 : EuclideanSpace ℝ (Fin N)) 1 := by
    intro w hw; rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le]
    rw [mem_ball, dist_eq_norm] at hw
    exact (mul_lt_mul_of_pos_left hw (inv_pos.mpr hR)).trans_eq (inv_mul_cancel₀ hR.ne')
  have hres := hunit_app zx (hmem_unit x hx) zy (hmem_unit y hy) i j
  rw [hu'_hess zx (ball_subset_ball (by norm_num) (hmem_unit x hx)),
    hu'_hess zy (ball_subset_ball (by norm_num) (hmem_unit y hy)),
    show x₀ + R • zx = x by simp [zx, smul_smul, hR.ne'],
    show x₀ + R • zy = y by simp [zy, smul_smul, hR.ne'],
    show dist zx zy = dist x y / R by
      rw [dist_eq_norm, dist_eq_norm, show zx - zy = R⁻¹ • (x - y) by simp [zx, zy, ← smul_sub],
        norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le, div_eq_inv_mul]] at hres
  exact hres

/-- **Interior Evans–Krylov $C^{2,\alpha_0}$ Estimate** (Gilbarg–Trudinger, Theorem 17.14):
for `N ≥ 1` and `0 < lam ≤ Lam`, there exist a universal Hölder exponent `α₀ ∈ (0, 1)` and a
universal constant `C > 0`, depending ONLY on `(N, lam, Lam)`, such that for any center
`x₀ ∈ ℝ^N`, radius `R > 0`, bounds `M₂, Lg, C2g ≥ 0`, and any `u ∈ C²(B(x₀, 2R))` solving
`F(D²u(x)) = g(x)` on `B(x₀, 2R)` where `F` is concave and uniformly elliptic with constants
`(lam, Lam)` on `K ⊇ D²u(B(x₀, 2R))`, `|D²u(x)_{ij}| ≤ M₂`, and `g` is `Lg`-Lipschitz with
centered second difference quotients bounded by `C2g` on `B(x₀, 2R)`, one has
`|D²u(x)_{ij} - D²u(y)_{ij}| ≤ C * (M₂ + R * Lg + R^2 * C2g) * (dist x y / R) ^ α₀`
for all `x, y ∈ B(x₀, R)` and `i, j ∈ Fin N`. -/
public theorem exists_evansKrylov_interior_holder (N : ℕ) [NeZero N] {lam Lam : ℝ}
    (hlam : 0 < lam) (hle : lam ≤ Lam) :
    ∃ (α₀ : ℝ≥0) (C : ℝ), 0 < α₀ ∧ α₀ < 1 ∧ 0 < C ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin N)) {R M₂ Lg C2g : ℝ},
        0 < R → 0 ≤ M₂ → 0 ≤ Lg → 0 ≤ C2g →
        ∀ (K : Set (Matrix (Fin N) (Fin N) ℝ))
          (F : Matrix (Fin N) (Fin N) ℝ → ℝ)
          (DF : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
          (u g : EuclideanSpace ℝ (Fin N) → ℝ),
          (∀ A ∈ K, (DF A).IsHermitian ∧
            (∀ ξ : Fin N → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (DF A *ᵥ ξ)) ∧
            (∀ ξ : Fin N → ℝ, ξ ⬝ᵥ (DF A *ᵥ ξ) ≤ Lam * (ξ ⬝ᵥ ξ))) →
          (∀ A ∈ K, ∀ B ∈ K, F B - F A ≤ (DF A * (B - A)).trace) →
          (∀ A ∈ K, ∀ B ∈ K, ∃ a : Matrix (Fin N) (Fin N) ℝ, a.IsHermitian ∧
            (∀ ξ : Fin N → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a *ᵥ ξ)) ∧
            (∀ ξ : Fin N → ℝ, ξ ⬝ᵥ (a *ᵥ ξ) ≤ Lam * (ξ ⬝ᵥ ξ)) ∧
            F B - F A = (a * (B - A)).trace) →
          ContDiffOn ℝ 2 u (ball x₀ (2 * R)) →
          (∀ x ∈ ball x₀ (2 * R), euclidHessian u x ∈ K) →
          (∀ x ∈ ball x₀ (2 * R), F (euclidHessian u x) = g x) →
          (∀ x ∈ ball x₀ (2 * R), ∀ i j, |euclidHessian u x i j| ≤ M₂) →
          (∀ x ∈ ball x₀ (2 * R), ∀ y ∈ ball x₀ (2 * R), |g x - g y| ≤ Lg * dist x y) →
          (∀ x ∈ ball x₀ (2 * R), ∀ γ h, ‖γ‖ = 1 → 0 < h →
            x + h • γ ∈ ball x₀ (2 * R) → x - h • γ ∈ ball x₀ (2 * R) →
            |(g (x + h • γ) - 2 * g x + g (x - h • γ)) / h ^ 2| ≤ C2g) →
          ∀ x ∈ ball x₀ R, ∀ y ∈ ball x₀ R, ∀ i j,
            |euclidHessian u x i j - euclidHessian u y i j| ≤
              C * (M₂ + R * Lg + R ^ 2 * C2g) * (dist x y / R) ^ (α₀ : ℝ) := by
  obtain ⟨α₀, C, hα₀_pos, hα₀_lt1, hC_pos, hint⟩ :=
    exists_evansKrylov_interior_holder_add_matrix N hlam hle
  refine ⟨α₀, C, hα₀_pos, hα₀_lt1, hC_pos, fun x₀ R M₂ Lg C2g hR hM₂ hLg hC2g K F DF u g
      hDF_ell hF_conc hF_mv hu hA_mem hPDE hM₂_u hg_lip hg_d2 x hx y hy i j ↦ ?_⟩
  simpa using hint x₀ hR hM₂ le_rfl le_rfl hLg hC2g K F DF u (fun _ ↦ 0) g hDF_ell hF_conc
    hF_mv hu (fun z hz ↦ by simpa using hA_mem z hz) (fun z hz ↦ by simpa using hPDE z hz)
    hM₂_u (fun _ _ _ _ _ _ ↦ by simp) (fun _ _ _ _ _ _ _ _ _ _ ↦ by simp)
    hg_lip hg_d2 x hx y hy i j

/-- **Global Interior Evans–Krylov $C^{2,\alpha_0}$ Estimate**:
for `N ≥ 1` and `0 < lam ≤ Lam`, there exists a universal Hölder exponent `α₀ ∈ (0, 1)` depending
ONLY on `(N, lam, Lam)` such that for any bounds `M₂, Cφ, Cg ≥ 0`, there is a constant
`C_H = C_H(N, lam, Lam, M₂, Cφ, Cg) > 0` with the following property:
if `u ∈ C²(ℝ^N)` solves `F(D²u(x) + φ(x) I) = g(x)` everywhere with `D²u(x) + φ(x) I ∈ K`, where
`F` is concave and uniformly elliptic on `K` with constants `(lam, Lam)`, `|D²u_{ij}| ≤ M₂`,
`φ, g` are globally Lipschitz and have bounded second difference quotients (`≤ Cφ, Cg`), then
`|D²u(x)_{ij} - D²u(y)_{ij}| ≤ C_H ‖x - y‖^{α₀}` for all `x, y ∈ ℝ^N` and `i, j ∈ Fin N`. -/
public theorem exists_evansKrylov_global_holder (N : ℕ) [NeZero N] {lam Lam : ℝ}
    (hlam : 0 < lam) (hle : lam ≤ Lam) :
    ∃ α₀ : ℝ≥0, 0 < α₀ ∧ α₀ < 1 ∧
      ∀ (M₂ Cφ Cg : ℝ), 0 ≤ M₂ → 0 ≤ Cφ → 0 ≤ Cg →
        ∃ C_H : ℝ, 0 < C_H ∧
          ∀ (K : Set (Matrix (Fin N) (Fin N) ℝ))
            (F : Matrix (Fin N) (Fin N) ℝ → ℝ)
            (DF : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
            (u φ g : EuclideanSpace ℝ (Fin N) → ℝ),
            (∀ A ∈ K, (DF A).IsHermitian ∧
              (∀ ξ : Fin N → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (DF A *ᵥ ξ)) ∧
              (∀ ξ : Fin N → ℝ, ξ ⬝ᵥ (DF A *ᵥ ξ) ≤ Lam * (ξ ⬝ᵥ ξ))) →
            (∀ A ∈ K, ∀ B ∈ K, F B - F A ≤ (DF A * (B - A)).trace) →
            (∀ A ∈ K, ∀ B ∈ K, ∃ a : Matrix (Fin N) (Fin N) ℝ, a.IsHermitian ∧
              (∀ ξ : Fin N → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a *ᵥ ξ)) ∧
              (∀ ξ : Fin N → ℝ, ξ ⬝ᵥ (a *ᵥ ξ) ≤ Lam * (ξ ⬝ᵥ ξ)) ∧
              F B - F A = (a * (B - A)).trace) →
            ContDiff ℝ 2 u →
            (∀ x, euclidHessian u x + φ x • 1 ∈ K) →
            (∀ x, F (euclidHessian u x + φ x • 1) = g x) →
            (∀ x i j, |euclidHessian u x i j| ≤ M₂) →
            (∀ x y, |φ x - φ y| ≤ Cφ * dist x y) →
            (∀ x γ h, ‖γ‖ = 1 → 0 < h →
              |(φ (x + h • γ) - 2 * φ x + φ (x - h • γ)) / h ^ 2| ≤ Cφ) →
            (∀ x y, |g x - g y| ≤ Cg * dist x y) →
            (∀ x γ h, ‖γ‖ = 1 → 0 < h →
              |(g (x + h • γ) - 2 * g x + g (x - h • γ)) / h ^ 2| ≤ Cg) →
            ∀ x y i j, |euclidHessian u x i j - euclidHessian u y i j| ≤
              C_H * dist x y ^ (α₀ : ℝ) := by
  obtain ⟨α₀, C, hα₀_pos, hα₀_lt1, _, hint⟩ :=
    exists_evansKrylov_interior_holder_add_matrix N hlam hle
  refine ⟨α₀, hα₀_pos, hα₀_lt1, fun M₂ Cφ Cg hM₂ hCφ hCg ↦ ?_⟩
  set C_H : ℝ := max (2 * M₂ + 1) (C * (M₂ + 2 * Cφ + 2 * Cg))
  have hC_H : 0 < C_H := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨C_H, hC_H, fun K F DF u φ g hDF_ell hF_conc hF_mv hu hA_mem hPDE
      hM₂_u hφ_lip hφ_d2 hg_lip hg_d2 x y i j ↦ ?_⟩
  by_cases hd1 : 1 ≤ dist x y
  · calc |euclidHessian u x i j - euclidHessian u y i j|
        ≤ 2 * M₂ := by
          linarith [abs_sub (euclidHessian u x i j) (euclidHessian u y i j),
            hM₂_u x i j, hM₂_u y i j]
      _ ≤ C_H * 1 := by linarith [le_max_left (2 * M₂ + 1) (C * (M₂ + 2 * Cφ + 2 * Cg))]
      _ ≤ C_H * dist x y ^ (α₀ : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow hd1 hα₀_pos.le) hC_H.le
  · push Not at hd1
    let Φ : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ := fun z ↦ φ z • 1
    have hres := hint x one_pos hM₂ hCφ hCφ hCg hCg K F DF u Φ g
      hDF_ell hF_conc hF_mv hu.contDiffOn (fun z _ ↦ hA_mem z) (fun z _ ↦ hPDE z)
      (fun z _ a b ↦ hM₂_u z a b)
      (fun z₁ _ z₂ _ a b ↦ by simp only [Φ, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
                              split_ifs <;> simp [hφ_lip, mul_nonneg hCφ dist_nonneg])
      (fun z _ γ h hγ hh _ _ a b ↦ by
        simp only [Φ, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> simp [hφ_d2 z γ h hγ hh, hCφ])
      (fun z₁ _ z₂ _ ↦ hg_lip z₁ z₂) (fun z _ γ h hγ hh _ _ ↦ hg_d2 z γ h hγ hh)
      x (mem_ball_self zero_lt_one) y (by rw [mem_ball, dist_comm]; exact hd1) i j
    rw [show C * (M₂ + 1 * Cφ + 1 ^ 2 * Cφ + 1 * Cg + 1 ^ 2 * Cg) * (dist x y / 1) ^ (α₀ : ℝ) =
      C * (M₂ + 2 * Cφ + 2 * Cg) * dist x y ^ (α₀ : ℝ) by rw [div_one]; ring] at hres
    exact hres.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))

/-- Non-vacuity witness for `exists_evansKrylov_interior_holder` on `ℝ¹`. -/
private example :
    ∃ (α₀ : ℝ≥0) (C : ℝ), 0 < α₀ ∧ α₀ < 1 ∧ 0 < C ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin 1), ∀ x ∈ ball x₀ 1, ∀ y ∈ ball x₀ 1, ∀ i j,
        |euclidHessian (fun _ ↦ (0 : ℝ)) x i j - euclidHessian (fun _ ↦ (0 : ℝ)) y i j| ≤
          C * (0 + 1 * 0 + 1 ^ 2 * 0) * (dist x y / 1) ^ (α₀ : ℝ) := by
  obtain ⟨α₀, C, hα₀, hα₁, hC, h⟩ :=
    exists_evansKrylov_interior_holder 1 (lam := 1) (Lam := 1) one_pos le_rfl
  exact ⟨α₀, C, hα₀, hα₁, hC, fun x₀ x hx y hy i j ↦ h x₀ one_pos le_rfl le_rfl le_rfl univ
    Matrix.trace (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ _ ↦ ⟨isHermitian_one, fun _ ↦ by simp, fun _ ↦ by simp⟩)
    (fun _ _ _ _ ↦ by simp [Matrix.trace_sub])
    (fun _ _ _ _ ↦ ⟨1, isHermitian_one, fun _ ↦ by simp, fun _ ↦ by simp, by simp [trace_sub]⟩)
    contDiffOn_const (fun _ _ ↦ mem_univ _) (fun _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp [euclidHessian_apply]) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ _ _ _ _ ↦ by simp) x hx y hy i j⟩

end InteriorEvansKrylov

end PaperLib.Analysis.NonlinearPotentialPDE.KHW
