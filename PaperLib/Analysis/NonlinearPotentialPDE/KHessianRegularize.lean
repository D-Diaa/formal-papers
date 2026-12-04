/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianMollify
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianSubharmonic

import PaperLib.Analysis.NonlinearPotentialPDE.BallHessianSolver
import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeDuality
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Regularization of Viscosity $k$-Subharmonic Functions by Radial Mollification

Builds on `KHessianMollify` and `KHessianSubharmonic` to establish the full smoothing theory for
locally bounded viscosity $k$-subharmonic functions:

1. **Subharmonic radial mean-value inequality**: via a piecewise-linear shell partition of
   `radMollifier r`, classical harmonic ball solvers, Moreau–Yosida sup-convolution, and
   Stone–Weierstrass smooth approximation, any bounded upper semicontinuous function satisfying
   harmonic comparison on balls obeys `w 0 ≤ ∫ x, radMollifier r x * w x`.
2. **Mollification of viscosity $k$-subharmonic functions**: pulling back by symmetric positive
   definite square roots `L` (`L * L = B`) of dual-admissible matrices `B ∈ Γ_k^*`, Fubini's
   theorem, and conic duality (`isKAdmissibleMatrix_iff_forall_dual`) prove:
   - `pv_isKAdm_hess_moll`: `pvMoll ε uR` has $k$-admissible Hessian;
   - `le_mollify_of_isKSubharmonicOn`: `uR x₀ ≤ pvMoll ε uR x₀`;
   - `mollify_mono_of_isKSubharmonicOn`: `ε₁ ≤ ε₂ → pvMoll ε₁ uR x₀ ≤ pvMoll ε₂ uR x₀`;
   - `tendsto_mollify_of_isKSubharmonicOn`: `pvMoll ε uR x₀ ↓ uR x₀` as `ε → 0⁺`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal

namespace TauCeti.PDE

section KHessianRegularize

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### 1. Subharmonic Radial Mean-Value Inequality via Shell Partition and Moreau–Yosida -/

/-- Classical Laplacian comparison principle on `ball (0 : E) ρ`: if `Δ v ≤ Δ u` in `ball 0 ρ` and
`u ≤ v` on `sphere 0 ρ`, then `u ≤ v` on `closedBall 0 ρ`. -/
private theorem isMaxPrinciple_laplacian_ball {ρ : ℝ} (hρ : 0 < ρ) {u v : E → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (ball (0 : E) ρ)) (hu_cont : ContinuousOn u (closedBall (0 : E) ρ))
    (hv_c2 : ContDiffOn ℝ 2 v (ball (0 : E) ρ)) (hv_cont : ContinuousOn v (closedBall (0 : E) ρ))
    (hlap : ∀ x ∈ ball (0 : E) ρ, (euclidHessian v x).trace ≤ (euclidHessian u x).trace)
    (hbdry : ∀ y ∈ sphere (0 : E) ρ, u y ≤ v y) :
    ∀ x ∈ closedBall (0 : E) ρ, u x ≤ v x := by
  intro x hx
  have hle_eps : ∀ ε : ℝ, 0 < ε → u x - v x ≤ ε * ρ ^ 2 := fun ε hε => by
    let w : E → ℝ := fun y => u y - v y + ε * (‖y - 0‖ ^ 2 - ρ ^ 2)
    have hw_cont : ContinuousOn w (closedBall (0 : E) ρ) :=
      (hu_cont.sub hv_cont).add (continuousOn_const.mul
        (((continuous_id.sub continuous_const).norm.pow 2).sub continuous_const).continuousOn)
    obtain ⟨xStar, hxStar_cl, hmax⟩ :=
      (isCompact_closedBall (0 : E) ρ).exists_isMaxOn ⟨x, hx⟩ hw_cont
    have hxStar_sph : xStar ∈ sphere (0 : E) ρ := by
      by_contra hnot
      have hxStar_ball : xStar ∈ ball (0 : E) ρ := by
        rw [mem_ball, dist_eq_norm, sub_zero]
        have hle : ‖xStar‖ ≤ ρ := mem_closedBall_zero_iff.mp hxStar_cl
        have hne : ‖xStar‖ ≠ ρ := fun heq => hnot (by simpa [mem_sphere_zero_iff_norm] using heq)
        exact lt_of_le_of_ne hle hne
      let q : E → ℝ := fun y => ε * ‖y - 0‖ ^ 2 + (-(ε * ρ ^ 2))
      have hq_c2 : ContDiff ℝ 2 q :=
        (contDiff_const.mul ((contDiff_norm_sq ℝ).comp
          (contDiff_id.sub contDiff_const))).add contDiff_const
      have hw_eq : w = fun y => (u y - v y) + q y := funext fun y => by
        dsimp only [w, q]; ring
      have hw_c2 : ContDiffOn ℝ 2 w (ball (0 : E) ρ) := by
        rw [hw_eq]; exact (hu_c2.sub hv_c2).add hq_c2.contDiffOn
      have hloc : IsLocalMax w xStar :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hxStar_ball) fun y hy =>
          hmax (ball_subset_closedBall hy)
      have hpsd : (-euclidHessian w xStar).PosSemidef :=
        posSemidef_neg_hessianMatrix_of_isLocalMax isOpen_ball hxStar_ball hw_c2 hloc
      have htr_nonpos : (euclidHessian w xStar).trace ≤ 0 := by
        have hnn : 0 ≤ (-euclidHessian w xStar).trace := by
          have hsum : (-euclidHessian w xStar).trace =
              ∑ i : Fin (n + 1), hpsd.isHermitian.eigenvalues i := by
            simpa [RCLike.re_to_real] using hpsd.isHermitian.trace_eq_sum_eigenvalues
          rw [hsum]
          exact Finset.sum_nonneg fun i _ => hpsd.eigenvalues_nonneg i
        rw [Matrix.trace_neg] at hnn
        linarith
      have hq_hess : euclidHessian q xStar =
          (2 * ε) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
        have hq_eq : q = fun y => (2 * ε) / 2 * ‖y - 0‖ ^ 2 + (-(ε * ρ ^ 2)) := funext fun y => by
          dsimp only [q]; ring
        rw [hq_eq, hessianMatrix_quad_sub]
      have hw_hess : euclidHessian w xStar =
          euclidHessian u xStar - euclidHessian v xStar + (2 * ε) • 1 := by
        rw [hw_eq, hessianMatrix_add_on isOpen_ball hxStar_ball (hu_c2.sub hv_c2) hq_c2.contDiffOn,
          hessianMatrix_sub_on isOpen_ball hxStar_ball hu_c2 hv_c2, hq_hess]
      rw [hw_hess, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fin, smul_eq_mul, Nat.cast_add, Nat.cast_one] at htr_nonpos
      have hpos_tr : 0 < 2 * ε * (n + 1 : ℝ) := by positivity
      linarith [hlap xStar hxStar_ball]
    have hwStar_nonpos : w xStar ≤ 0 := by
      have hnorm : ‖xStar - 0‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hxStar_sph
      dsimp only [w]
      rw [hnorm, sub_self, mul_zero, add_zero]
      linarith [hbdry xStar hxStar_sph]
    have hwx_le : w x ≤ 0 := (hmax hx).trans hwStar_nonpos
    dsimp only [w] at hwx_le
    nlinarith [sq_nonneg ‖x - 0‖]
  have hsub : u x - v x ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have h1 := hle_eps ((u x - v x) / (2 * ρ ^ 2)) (div_pos hpos (by positivity))
    have h2 : (u x - v x) / (2 * ρ ^ 2) * ρ ^ 2 = (u x - v x) / 2 := by
      have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ.ne'
      field_simp [hρ2]
    linarith
  linarith

/-- Radial profile of `radMollifier r`: `radMollifier r x = radProfile r ‖x‖`. -/
private def radProfile (r t : ℝ) : ℝ :=
  (radBumpIntegral n)⁻¹ * r⁻¹ ^ (n + 1) * radBump (t / r)

private lemma radMollifier_eq_radProfile {r : ℝ} (hr : 0 < r) (x : E) :
    radMollifier (n := n) r x = radProfile (n := n) r ‖x‖ := by
  rw [radMollifier_def]
  unfold radProfile
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), div_eq_inv_mul]

private lemma radProfile_nonneg {r : ℝ} (hr : 0 < r) (t : ℝ) :
    0 ≤ radProfile (n := n) r t :=
  mul_nonneg (mul_nonneg (inv_nonneg.mpr (radBumpIntegral_pos n).le)
    (pow_nonneg (inv_nonneg.mpr hr.le) _)) (radBump_nonneg _)

private lemma continuous_radProfile (r : ℝ) : Continuous (radProfile (n := n) r) :=
  continuous_const.mul (contDiff_radBump.continuous.comp (continuous_id.div_const r))

private lemma radProfile_eq_zero_of_ge {r t : ℝ} (hr : 0 < r) (ht : r ≤ t) :
    radProfile (n := n) r t = 0 := by
  unfold radProfile
  have habs : 1 ≤ |t / r| := by
    rw [abs_of_nonneg (div_nonneg (hr.le.trans ht) hr.le), one_le_div hr]
    exact ht
  rw [radBump_eq_zero_of_one_le_abs habs, mul_zero]

private lemma radProfile_eq_const_of_le_half {r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t)
    (ht : t ≤ r / 2) :
    radProfile (n := n) r t = radProfile (n := n) r 0 := by
  unfold radProfile
  have habs : |t / r| ≤ 1 / 2 := by
    rw [abs_of_nonneg (div_nonneg ht0 hr.le), div_le_iff₀ hr]
    linarith
  rw [zero_div, radBump_eq_one_of_abs_le_half habs, radBump_eq_one_of_abs_le_half (by simp)]

/-- **Shell-partition radial mean-value inequality against a smooth majorant**: if `w` obeys
harmonic comparison on `ball 0 R` and `w ≤ ψ` on `closedBall 0 R₁` (`0 < r < R₁ < R`) with
`ψ ∈ C^∞(E)`, then `w 0 ≤ ∫ x, radMollifier r x * ψ x`. -/
private theorem le_integral_radMollifier_of_smooth_majorant {r R₁ R : ℝ}
    (hr : 0 < r) (hrR₁ : r < R₁) (hR₁R : R₁ < R) {w ψ : E → ℝ}
    (hw_harm : ∀ {ρ : ℝ}, 0 < ρ → ρ < R → ∀ {h : E → ℝ},
      ContDiffOn ℝ 2 h (ball (0 : E) ρ) → ContinuousOn h (closedBall (0 : E) ρ) →
      (∀ x ∈ ball (0 : E) ρ, (euclidHessian h x).trace = 0) →
      (∀ y ∈ sphere (0 : E) ρ, w y ≤ h y) →
      ∀ x ∈ ball (0 : E) ρ, w x ≤ h x)
    (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hw_le : ∀ x ∈ closedBall (0 : E) R₁, w x ≤ ψ x) :
    w 0 ≤ ∫ x : E, radMollifier (n := n) r x * ψ x := by
  have hR₁_pos : 0 < R₁ := hr.trans hrR₁
  have hψ_c2 : ContDiff ℝ 2 ψ := hψ_cd.of_le (by norm_cast)
  have hψ_c5 : ContDiff ℝ 5 ψ := hψ_cd.of_le (by norm_cast)
  have hlap_cont : Continuous (fun x : E => (euclidHessian ψ x).trace) := by
    have hcomp : ∀ i : Fin (n + 1), Continuous (fun x : E => khPartDeriv i (khPartDeriv i ψ) x) :=
      fun i => by
        have h1 : ContDiff ℝ 1 (khPartDeriv i ψ) :=
          (hψ_c2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
        exact (h1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hsum : Continuous
        (fun x : E => ∑ i : Fin (n + 1), khPartDeriv i (khPartDeriv i ψ) x) := by
      refine Finset.induction_on (s := (Finset.univ : Finset (Fin (n + 1)))) ?_ ?_
      · simp [continuous_const]
      · intro a s ha ih
        exact ((hcomp a).add ih).congr fun x => by simp [Finset.sum_insert ha]
    refine hsum.congr fun x => ?_
    rw [trace_hessianMatrix_eq_sum_partialDeriv]
  obtain ⟨xL, _, hLmax⟩ := (isCompact_closedBall (0 : E) R₁).exists_isMaxOn
    ⟨0, mem_closedBall_self hR₁_pos.le⟩ hlap_cont.continuousOn
  set L : ℝ := max (euclidHessian ψ xL).trace 0
  have hL_nn : 0 ≤ L := le_max_right _ _
  have hlap_le : ∀ x ∈ closedBall (0 : E) R₁, (euclidHessian ψ x).trace ≤ L := fun x hx =>
    (hLmax hx).trans (le_max_left _ _)
  have hbound : ∀ m : ℕ,
      w 0 ≤ (∫ x : E, radMollifier (n := n) r x * ψ x) +
        (3 * L * R₁ / (n + 1 : ℝ)) * (r / (m + 2 : ℝ)) := fun m => by
    set δ : ℝ := r / (m + 2 : ℝ)
    have hδ_pos : 0 < δ := div_pos hr (by positivity)
    have hδ_le_half : 2 * δ ≤ r := by
      dsimp only [δ]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    let a : ℕ → ℝ := fun k => (k : ℝ) * δ
    let Φ : ℕ → ℝ → ℝ := fun k t => max 0 (min 1 ((a (k + 2) - t) / δ))
    have hΦ_cont : ∀ k, Continuous (Φ k) := fun k =>
      continuous_const.max (continuous_const.min
        ((continuous_const.sub continuous_id).div_const δ))
    have hΦ_mono : ∀ k t, Φ k t ≤ Φ (k + 1) t := fun k t => by
      dsimp only [Φ, a]
      refine max_le_max le_rfl (min_le_min le_rfl ?_)
      refine div_le_div_of_nonneg_right ?_ hδ_pos.le
      push_cast
      nlinarith
    have hΦ_one : ∀ k t, t ≤ a (k + 1) → Φ k t = 1 := fun k t ht => by
      dsimp only [Φ, a] at ht ⊢
      have hge : 1 ≤ ((↑(k + 2) * δ - t) / δ) := by
        rw [one_le_div hδ_pos]
        push_cast at ht ⊢
        linarith
      rw [min_eq_left hge, max_eq_right zero_le_one]
    have hΦ_zero : ∀ k t, a (k + 2) ≤ t → Φ k t = 0 := fun k t ht => by
      dsimp only [Φ, a] at ht ⊢
      have hle : (↑(k + 2) * δ - t) / δ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le
      rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
    let χ : ℕ → ℝ → ℝ := fun j t => if j = 0 then Φ 0 t else Φ j t - Φ (j - 1) t
    have hχ_cont : ∀ j, Continuous (χ j) := fun j => by
      dsimp only [χ]
      split_ifs
      · exact hΦ_cont 0
      · exact (hΦ_cont j).sub (hΦ_cont (j - 1))
    have hχ_nn : ∀ j t, 0 ≤ χ j t := fun j t => by
      dsimp only [χ]
      split_ifs with hj
      · exact le_max_left _ _
      · have hj1 : j = (j - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj)).symm
        have hle : Φ (j - 1) t ≤ Φ j t := by
          conv_rhs => rw [hj1]
          exact hΦ_mono (j - 1) t
        linarith
    have hχ_sum : ∀ k t, ∑ j ∈ Finset.range (k + 1), χ j t = Φ k t := fun k t => by
      induction k with
      | zero => simp [χ]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        dsimp only [χ]
        simp
    have hχ_const : ∀ j, ∀ t ∈ Icc (0 : ℝ) (δ / 2), χ j t = χ j 0 := fun j t ht => by
      have ht_le_d : t ≤ a 1 := by dsimp only [a]; simp; linarith [ht.2]
      have h0_le_d : (0 : ℝ) ≤ a 1 := by dsimp only [a]; simp; linarith
      dsimp only [χ]
      split_ifs with hj
      · rw [hΦ_one 0 t ht_le_d, hΦ_one 0 0 h0_le_d]
      · have h1 : a 1 ≤ a j := by
          dsimp only [a]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj) hδ_pos.le
        have h2 : a j ≤ a (j + 1) := by
          dsimp only [a]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hδ_pos.le
        have hjm : (j - 1) + 1 = j := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj)
        rw [hΦ_one j t (ht_le_d.trans (h1.trans h2)), hΦ_one j 0 (h0_le_d.trans (h1.trans h2)),
          hΦ_one (j - 1) t (by rw [hjm]; exact ht_le_d.trans h1),
          hΦ_one (j - 1) 0 (by rw [hjm]; exact h0_le_d.trans h1)]
    have hχ_hi : ∀ j t, a (j + 2) ≤ t → χ j t = 0 := fun j t ht => by
      dsimp only [χ]
      split_ifs with hj
      · subst hj; exact hΦ_zero 0 t ht
      · have hjm : (j - 1) + 2 ≤ j + 2 := by omega
        have ha_le : a ((j - 1) + 2) ≤ a (j + 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hjm) hδ_pos.le
        rw [hΦ_zero j t ht, hΦ_zero (j - 1) t (ha_le.trans ht), sub_self]
    have hχ_lo : ∀ j t, t ≤ a j → j ≠ 0 → χ j t = 0 := fun j t ht hj => by
      dsimp only [χ]
      simp only [hj, ↓reduceIte]
      have hjm : (j - 1) + 1 = j := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj)
      have ha_le : a j ≤ a (j + 1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hδ_pos.le
      rw [hΦ_one j t (ht.trans ha_le), hΦ_one (j - 1) t (by rw [hjm]; exact ht), sub_self]
    let g : ℕ → ℝ → ℝ := fun j t => χ j t * radProfile (n := n) r t
    have hg_cont : ∀ j, Continuous (g j) := fun j => (hχ_cont j).mul (continuous_radProfile r)
    have hg_nn : ∀ j t, 0 ≤ g j t := fun j t => mul_nonneg (hχ_nn j t) (radProfile_nonneg hr t)
    have hg_supp_r : ∀ j t, r ≤ t → g j t = 0 := fun j t ht => by
      dsimp only [g]; rw [radProfile_eq_zero_of_ge hr ht, mul_zero]
    have hg_const : ∀ j, ∀ t ∈ Icc (0 : ℝ) (δ / 2), g j t = g j 0 := fun j t ht => by
      dsimp only [g]
      rw [hχ_const j t ht, radProfile_eq_const_of_le_half hr ht.1 (by linarith [ht.2, hδ_le_half])]
    have hg_sum : ∀ x : E,
        ∑ j ∈ Finset.range (m + 2), g j ‖x‖ = radMollifier (n := n) r x := fun x => by
      rw [radMollifier_eq_radProfile hr x]
      dsimp only [g]
      rw [← Finset.sum_mul, hχ_sum (m + 1) ‖x‖]
      by_cases hx : ‖x‖ ≤ r
      · have hr_eq : r = a (m + 2) := by
          dsimp only [a, δ]
          have hm0 : (m + 2 : ℝ) ≠ 0 := by positivity
          push_cast
          field_simp [hm0]
        rw [hΦ_one (m + 1) ‖x‖ (by simpa only [← hr_eq] using hx), one_mul]
      · rw [radProfile_eq_zero_of_ge hr (le_of_not_ge hx), mul_zero]
    have hg_csupp : ∀ j, HasCompactSupport (fun x : E => g j ‖x‖) := fun j =>
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) r) fun x hx => by
        simp only [Function.mem_support, ne_eq] at hx
        by_contra hnot
        rw [mem_closedBall_zero_iff, not_le] at hnot
        exact hx (hg_supp_r j ‖x‖ hnot.le)
    have hg_int : ∀ j, Integrable (fun x : E => g j ‖x‖) := fun j =>
      ((hg_cont j).comp continuous_norm).integrable_of_hasCompactSupport (hg_csupp j)
    have hgψ_int : ∀ j, Integrable (fun x : E => ψ x * g j ‖x‖) := fun j =>
      (hψ_c2.continuous.mul ((hg_cont j).comp continuous_norm)).integrable_of_hasCompactSupport
        ((hg_csupp j).mul_left)
    have hshell : ∀ j ∈ Finset.range (m + 2),
        (∫ x : E, g j ‖x‖) * w 0 ≤
          ∫ x : E, (ψ x + (3 * L * R₁ / (n + 1 : ℝ)) * δ) * g j ‖x‖ := fun j _ => by
      set ρ' : ℝ := min (a (j + 2)) r
      set ρ : ℝ := ρ' + min ((R₁ - r) / 2) δ
      have hρ'_ge : 2 * δ ≤ ρ' := by
        refine le_min ?_ hδ_le_half
        dsimp only [a]
        have hj2 : (2 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 j
        nlinarith
      have hδ_lt_ρ' : δ / 2 < ρ' := by linarith
      have hstep_pos : 0 < min ((R₁ - r) / 2) δ := lt_min (half_pos (sub_pos.mpr hrR₁)) hδ_pos
      have hρ'_lt_ρ : ρ' < ρ := by dsimp only [ρ]; linarith
      have hρ_pos : 0 < ρ := (half_pos hδ_pos).trans (hδ_lt_ρ'.trans hρ'_lt_ρ)
      have hρ_lt_R₁ : ρ < R₁ := by
        dsimp only [ρ, ρ']
        have h1 : min (a (j + 2)) r ≤ r := min_le_right _ _
        have h2 : min ((R₁ - r) / 2) δ ≤ (R₁ - r) / 2 := min_le_left _ _
        linarith
      have hρ_lt_R : ρ < R := hρ_lt_R₁.trans hR₁R
      obtain ⟨h, hh_cont, hh_c4, hh_harm, hh_bdry⟩ :=
        exists_ball_harmonic_classical_sol (x₀ := (0 : E)) hρ_pos hψ_c5
      have hh_c2 : ContDiffOn ℝ 2 h (ball (0 : E) ρ) := hh_c4.of_le (by norm_cast)
      have hw0_le : w 0 ≤ h 0 := by
        refine hw_harm hρ_pos hρ_lt_R hh_c2 hh_cont hh_harm (fun y hy => ?_) 0
          (mem_ball_self hρ_pos)
        rw [hh_bdry y hy]
        have hy_cl : y ∈ closedBall (0 : E) R₁ := by
          rw [mem_closedBall_zero_iff]
          have hyn : ‖y‖ = ρ := by simpa [mem_sphere_zero_iff_norm] using hy
          linarith
        exact hw_le y hy_cl
      have hg_supp_ρ' : ∀ t, ρ' ≤ t → g j t = 0 := fun t ht => by
        by_cases hmin : a (j + 2) ≤ r
        · have hρ'_eq : ρ' = a (j + 2) := min_eq_left hmin
          dsimp only [g]; rw [hχ_hi j t (by linarith), zero_mul]
        · have hρ'_eq : ρ' = r := min_eq_right (le_of_not_ge hmin)
          exact hg_supp_r j t (by linarith)
      have hmv : ∫ x : E, h x * g j ‖x‖ = (∫ x : E, g j ‖x‖) * h 0 :=
        integral_harmonic_mul_radial (half_pos hδ_pos) hδ_lt_ρ' hρ'_lt_ρ hh_c2 hh_harm
          (hg_cont j) (hg_const j) hg_supp_ρ'
      let v : E → ℝ := fun x => ψ x + (L / (2 * (n + 1 : ℝ))) * (ρ ^ 2 - ‖x - 0‖ ^ 2)
      have hv_c2 : ContDiffOn ℝ 2 v (ball (0 : E) ρ) :=
        (hψ_c2.add (contDiff_const.mul (contDiff_const.sub
          ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))))).contDiffOn
      have hv_cont : ContinuousOn v (closedBall (0 : E) ρ) :=
        (hψ_c2.continuous.add (continuous_const.mul (continuous_const.sub
          (((continuous_id.sub continuous_const).norm.pow 2))))).continuousOn
      have hh_le_v : ∀ x ∈ closedBall (0 : E) ρ, h x ≤ v x := by
        refine isMaxPrinciple_laplacian_ball hρ_pos hh_c2 hh_cont hv_c2 hv_cont (fun x hx => ?_)
          (fun y hy => ?_)
        · have hx_R₁ : x ∈ closedBall (0 : E) R₁ :=
            closedBall_subset_closedBall hρ_lt_R₁.le (ball_subset_closedBall hx)
          let q : E → ℝ := fun z =>
            ((-L / (n + 1 : ℝ)) / 2) * ‖z - 0‖ ^ 2 + (L / (2 * (n + 1 : ℝ))) * ρ ^ 2
          have hq_c2 : ContDiff ℝ 2 q :=
            (contDiff_const.mul ((contDiff_norm_sq ℝ).comp
              (contDiff_id.sub contDiff_const))).add contDiff_const
          have hv_eq : v = fun z => ψ z + q z := funext fun z => by
            dsimp only [v, q]
            have hn : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hn]
            ring
          have hv_hess : euclidHessian v x =
              euclidHessian ψ x + (-L / (n + 1 : ℝ)) • 1 := by
            rw [hv_eq, hessianMatrix_add_on isOpen_ball hx hψ_c2.contDiffOn hq_c2.contDiffOn,
              hessianMatrix_quad_sub]
          rw [hh_harm x hx, hv_hess, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
            Fintype.card_fin, smul_eq_mul]
          have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
          have hcalc : (-L / (n + 1 : ℝ)) * (n + 1 : ℝ) = -L := by field_simp [hpos]
          rw [Nat.cast_add, Nat.cast_one, hcalc]
          linarith [hlap_le x hx_R₁]
        · have hyn : ‖y - 0‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hy
          rw [hh_bdry y hy]
          dsimp only [v]
          rw [hyn, sub_self, mul_zero, add_zero]
      have hhg_int : Integrable (fun x : E => h x * g j ‖x‖) := by
        have hts : tsupport (fun x : E => g j ‖x‖) ⊆ ball (0 : E) ρ :=
          (closure_minimal (fun x hx => by
            simp only [Function.mem_support, ne_eq] at hx
            by_contra hnot
            rw [mem_closedBall_zero_iff, not_le] at hnot
            exact hx (hg_supp_ρ' ‖x‖ hnot.le)) isClosed_closedBall).trans
            (closedBall_subset_ball hρ'_lt_ρ)
        have hcont : Continuous (fun x : E => h x * g j ‖x‖) := by
          rw [continuous_iff_continuousAt]
          intro x
          by_cases hx : x ∈ ball (0 : E) ρ
          · exact (hh_c2.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)).mul
              ((hg_cont j).comp continuous_norm).continuousAt
          · have hx_not : x ∉ tsupport (fun z : E => g j ‖z‖) := fun hm => hx (hts hm)
            have hev : (fun z : E => h z * g j ‖z‖) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
              filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx_not] with z hz
              have hg0 : g j ‖z‖ = 0 := by
                by_contra hne; exact hz (subset_tsupport _ hne)
              simp [hg0]
            exact continuousAt_const.congr hev.symm
        exact hcont.integrable_of_hasCompactSupport (hg_csupp j).mul_left
      have hrhs_int : Integrable
          (fun x : E => (ψ x + (3 * L * R₁ / (n + 1 : ℝ)) * δ) * g j ‖x‖) := by
        have heq : (fun x : E => (ψ x + (3 * L * R₁ / (n + 1 : ℝ)) * δ) * g j ‖x‖) =
            fun x => ψ x * g j ‖x‖ + ((3 * L * R₁ / (n + 1 : ℝ)) * δ) * g j ‖x‖ :=
          funext fun x => by ring
        rw [heq]
        exact (hgψ_int j).add ((hg_int j).const_mul _)
      have hint_g_nn : 0 ≤ ∫ x : E, g j ‖x‖ := integral_nonneg fun x => hg_nn j ‖x‖
      calc (∫ x : E, g j ‖x‖) * w 0
          ≤ (∫ x : E, g j ‖x‖) * h 0 := mul_le_mul_of_nonneg_left hw0_le hint_g_nn
        _ = ∫ x : E, h x * g j ‖x‖ := hmv.symm
        _ ≤ ∫ x : E, (ψ x + (3 * L * R₁ / (n + 1 : ℝ)) * δ) * g j ‖x‖ := by
            refine integral_mono hhg_int hrhs_int fun x => ?_
            dsimp only
            by_cases hgx : g j ‖x‖ = 0
            · rw [hgx, mul_zero, mul_zero]
            · have hx_le_ρ' : ‖x‖ ≤ ρ' := by
                by_contra hgt; exact hgx (hg_supp_ρ' ‖x‖ (le_of_not_ge hgt))
              have hx_ge_a : a j ≤ ‖x‖ := by
                by_cases hj0 : j = 0
                · subst hj0; dsimp only [a]; simp [norm_nonneg]
                · by_contra hlt
                  have hχ0 : χ j ‖x‖ = 0 := hχ_lo j ‖x‖ (le_of_not_ge hlt) hj0
                  exact hgx (by dsimp only [g]; rw [hχ0, zero_mul])
              have hx_cl : x ∈ closedBall (0 : E) ρ :=
                mem_closedBall_zero_iff.mpr (hx_le_ρ'.trans hρ'_lt_ρ.le)
              have hdiff_le : ρ - ‖x‖ ≤ 3 * δ := by
                have h1 : ρ ≤ a (j + 2) + δ := by
                  dsimp only [ρ, ρ']
                  linarith [min_le_left (a (j + 2)) r, min_le_right ((R₁ - r) / 2) δ]
                have h2 : a (j + 2) - a j = 2 * δ := by
                  dsimp only [a]; push_cast; ring
                linarith
              have hsum_le : ρ + ‖x‖ ≤ 2 * R₁ := by linarith [hρ_lt_R₁, hx_le_ρ', hρ'_lt_ρ]
              have hsq_le : ρ ^ 2 - ‖x - 0‖ ^ 2 ≤ 6 * R₁ * δ := by
                rw [sub_zero]
                have hfac : ρ ^ 2 - ‖x‖ ^ 2 = (ρ - ‖x‖) * (ρ + ‖x‖) := by ring
                rw [hfac]
                have hnonneg1 : 0 ≤ ρ - ‖x‖ := by linarith [hx_le_ρ', hρ'_lt_ρ]
                have hnonneg2 : 0 ≤ ρ + ‖x‖ := by linarith [hρ_pos, norm_nonneg x]
                nlinarith
              have hv_le : h x ≤ ψ x + (3 * L * R₁ / (n + 1 : ℝ)) * δ := by
                have h1 := hh_le_v x hx_cl
                dsimp only [v] at h1
                have h2 : (L / (2 * (n + 1 : ℝ))) * (ρ ^ 2 - ‖x - 0‖ ^ 2) ≤
                    (L / (2 * (n + 1 : ℝ))) * (6 * R₁ * δ) :=
                  mul_le_mul_of_nonneg_left hsq_le (by positivity)
                have h3 : (L / (2 * (n + 1 : ℝ))) * (6 * R₁ * δ) =
                    (3 * L * R₁ / (n + 1 : ℝ)) * δ := by
                  have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
                  field_simp [hpos]; ring
                linarith
              exact mul_le_mul_of_nonneg_right hv_le (hg_nn j ‖x‖)
    have hsum_ineq := Finset.sum_le_sum hshell
    have hlhs_eq : ∑ j ∈ Finset.range (m + 2), (∫ x : E, g j ‖x‖) * w 0 = w 0 := by
      rw [← Finset.sum_mul, ← integral_finsetSum _ fun j _ => hg_int j]
      have h1 : (∫ x : E, ∑ j ∈ Finset.range (m + 2), g j ‖x‖) =
          ∫ x : E, radMollifier (n := n) r x :=
        integral_congr_ae (Filter.Eventually.of_forall hg_sum)
      rw [h1, integral_radMollifier hr, one_mul]
    have hrhs_eq : ∑ j ∈ Finset.range (m + 2),
          (∫ x : E, (ψ x + (3 * L * R₁ / (n + 1 : ℝ)) * δ) * g j ‖x‖) =
        (∫ x : E, radMollifier (n := n) r x * ψ x) + (3 * L * R₁ / (n + 1 : ℝ)) * δ := by
      have hint_j : ∀ j ∈ Finset.range (m + 2),
          Integrable (fun x : E => (ψ x + (3 * L * R₁ / (n + 1 : ℝ)) * δ) * g j ‖x‖) := by
        intro j _
        have heq : (fun x : E => (ψ x + (3 * L * R₁ / (n + 1 : ℝ)) * δ) * g j ‖x‖) =
            fun x => ψ x * g j ‖x‖ + ((3 * L * R₁ / (n + 1 : ℝ)) * δ) * g j ‖x‖ :=
          funext fun x => by ring
        rw [heq]; exact (hgψ_int j).add ((hg_int j).const_mul _)
      rw [← integral_finsetSum _ hint_j]
      have hcongr : (fun x : E => ∑ j ∈ Finset.range (m + 2),
            (ψ x + (3 * L * R₁ / (n + 1 : ℝ)) * δ) * g j ‖x‖) =
          fun x => radMollifier (n := n) r x * ψ x +
            ((3 * L * R₁ / (n + 1 : ℝ)) * δ) * radMollifier (n := n) r x := funext fun x => by
        rw [← Finset.mul_sum, hg_sum x]; ring
      have hrm_int : Integrable (radMollifier (n := n) r) :=
        (contDiff_radMollifier r).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_radMollifier hr)
      have hrmψ_int : Integrable (fun x : E => radMollifier (n := n) r x * ψ x) :=
        ((contDiff_radMollifier r).continuous.mul hψ_c2.continuous).integrable_of_hasCompactSupport
          (hasCompactSupport_radMollifier hr).mul_right
      rw [hcongr, integral_add hrmψ_int (hrm_int.const_mul _), integral_const_mul,
        integral_radMollifier hr, mul_one]
    linarith
  by_contra hgt
  push Not at hgt
  set gap : ℝ := w 0 - ∫ x : E, radMollifier (n := n) r x * ψ x
  have hgap : 0 < gap := sub_pos.mpr hgt
  obtain ⟨m, hm⟩ := exists_nat_gt ((3 * L * R₁ / (n + 1 : ℝ)) * r / gap)
  have hm2_pos : (0 : ℝ) < (m + 2 : ℝ) := by positivity
  have herr_lt : (3 * L * R₁ / (n + 1 : ℝ)) * (r / (m + 2 : ℝ)) < gap := by
    have hmul : (3 * L * R₁ / (n + 1 : ℝ)) * r / gap < (m + 2 : ℝ) := by linarith
    rw [div_lt_iff₀ hgap] at hmul
    rw [← mul_div_assoc, div_lt_iff₀ hm2_pos]
    linarith
  linarith [hbound m]

/-- **Subharmonic radial mean-value inequality**: if `0 < r < R₁ < R` and `w : E → ℝ` is upper
semicontinuous and bounded on `closedBall 0 R₁` and obeys harmonic comparison on every ball
`ball 0 ρ` (`0 < ρ < R`), then `w 0 ≤ ∫ x, radMollifier r x * w x`. -/
theorem le_integral_radMollifier_of_harm_comp {r R₁ R : ℝ}
    (hr : 0 < r) (hrR₁ : r < R₁) (hR₁R : R₁ < R) {w : E → ℝ}
    (hw_usc : UpperSemicontinuousOn w (closedBall (0 : E) R₁))
    {M_lo M_hi : ℝ} (hw_bdd : ∀ x ∈ closedBall (0 : E) R₁, M_lo ≤ w x ∧ w x ≤ M_hi)
    (hw_harm : ∀ {ρ : ℝ}, 0 < ρ → ρ < R → ∀ {h : E → ℝ},
      ContDiffOn ℝ 2 h (ball (0 : E) ρ) → ContinuousOn h (closedBall (0 : E) ρ) →
      (∀ x ∈ ball (0 : E) ρ, (euclidHessian h x).trace = 0) →
      (∀ y ∈ sphere (0 : E) ρ, w y ≤ h y) →
      ∀ x ∈ ball (0 : E) ρ, w x ≤ h x) :
    w 0 ≤ ∫ x : E, radMollifier (n := n) r x * w x := by
  have hR₁_pos : 0 < R₁ := hr.trans hrR₁
  let K : Set E := closedBall (0 : E) R₁
  have hK_ne : K.Nonempty := ⟨0, mem_closedBall_self hR₁_pos.le⟩
  let f : ℕ → E → ℝ := fun m x => sSup ((fun y : E => w y - (m + 1 : ℝ) * ‖x - y‖) '' K)
  have hf_bddAbove : ∀ (m : ℕ) (x : E),
      BddAbove ((fun y : E => w y - (m + 1 : ℝ) * ‖x - y‖) '' K) := by
    intro m x
    refine ⟨M_hi, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hm1 : (0 : ℝ) ≤ (m + 1 : ℝ) := by positivity
    nlinarith [(hw_bdd y hy).2, norm_nonneg (x - y)]
  have hf_ge : ∀ m, ∀ x ∈ K, w x ≤ f m x := fun m x hx => by
    have hmem : w x - (m + 1 : ℝ) * ‖x - x‖ ∈ (fun y : E => w y - (m + 1 : ℝ) * ‖x - y‖) '' K :=
      ⟨x, hx, rfl⟩
    have hle := le_csSup (hf_bddAbove m x) hmem
    simpa only [sub_self, norm_zero, mul_zero, sub_zero] using hle
  have hf_le : ∀ m x, f m x ≤ M_hi := fun m x => by
    refine csSup_le (hK_ne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hm1 : (0 : ℝ) ≤ (m + 1 : ℝ) := by positivity
    nlinarith [(hw_bdd y hy).2, norm_nonneg (x - y)]
  have hf_lip : ∀ m x₁ x₂, |f m x₁ - f m x₂| ≤ (m + 1 : ℝ) * ‖x₁ - x₂‖ := by
    have hone : ∀ m x₁ x₂, f m x₁ ≤ f m x₂ + (m + 1 : ℝ) * ‖x₁ - x₂‖ := fun m x₁ x₂ => by
      refine csSup_le (hK_ne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      have htri : ‖x₂ - y‖ ≤ ‖x₁ - y‖ + ‖x₁ - x₂‖ := by
        calc ‖x₂ - y‖ = ‖(x₁ - y) - (x₁ - x₂)‖ := by abel_nf
          _ ≤ ‖x₁ - y‖ + ‖x₁ - x₂‖ := norm_sub_le _ _
      have hle2 : w y - (m + 1 : ℝ) * ‖x₂ - y‖ ≤ f m x₂ :=
        le_csSup (hf_bddAbove m x₂) ⟨y, hy, rfl⟩
      have hm1 : (0 : ℝ) ≤ (m + 1 : ℝ) := by positivity
      nlinarith
    intro m x₁ x₂
    rw [abs_le]
    constructor
    · have h21 := hone m x₂ x₁
      rw [norm_sub_rev] at h21
      linarith
    · linarith [hone m x₁ x₂]
  have hf_cont : ∀ m, Continuous (f m) := fun m => by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (m + 2 : ℝ), div_pos hε (by positivity), fun y hy => ?_⟩
    rw [Real.dist_eq]
    have hlip := hf_lip m y x
    rw [dist_eq_norm] at hy
    have hlt : (m + 1 : ℝ) * ‖y - x‖ < ε := by
      have hm1 : (m + 1 : ℝ) < (m + 2 : ℝ) := by linarith
      have hm2 : (0 : ℝ) < (m + 2 : ℝ) := by positivity
      calc (m + 1 : ℝ) * ‖y - x‖
          ≤ (m + 1 : ℝ) * (ε / (m + 2 : ℝ)) := mul_le_mul_of_nonneg_left hy.le (by positivity)
        _ < (m + 2 : ℝ) * (ε / (m + 2 : ℝ)) :=
            mul_lt_mul_of_pos_right hm1 (div_pos hε hm2)
        _ = ε := mul_div_cancel₀ ε hm2.ne'
    linarith
  have hf_tendsto : ∀ x ∈ K, Tendsto (fun m : ℕ => f m x) atTop (𝓝 (w x)) := fun x hx => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have husc : {y : E | w y < w x + ε / 2} ∈ 𝓝[K] x := hw_usc x hx (w x + ε / 2) (by linarith)
    rw [Metric.mem_nhdsWithin_iff] at husc
    obtain ⟨δ, hδ, hδ_lt⟩ := husc
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((M_hi - M_lo) / δ)
    refine ⟨M₀, fun m hm => ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hge : w x ≤ f m x := hf_ge m x hx
    have hle : f m x ≤ w x + ε / 2 := by
      refine csSup_le (hK_ne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      by_cases hdy : dist y x < δ
      · have hwy : w y < w x + ε / 2 := hδ_lt ⟨hdy, hy⟩
        have hm1 : (0 : ℝ) ≤ (m + 1 : ℝ) := by positivity
        nlinarith [norm_nonneg (x - y)]
      · have hnorm_ge : δ ≤ ‖x - y‖ := by
          rw [← dist_eq_norm, dist_comm]; exact le_of_not_gt hdy
        have hM_le : (M_hi - M_lo) / δ < (m + 1 : ℝ) := by
          have : (M₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
          linarith
        have hmul : M_hi - M_lo ≤ (m + 1 : ℝ) * δ := by
          rw [div_lt_iff₀ hδ] at hM_le; linarith
        have hprod : M_hi - M_lo ≤ (m + 1 : ℝ) * ‖x - y‖ :=
          hmul.trans (mul_le_mul_of_nonneg_left hnorm_ge (by positivity))
        linarith [(hw_bdd y hy).2, (hw_bdd x hx).1]
    constructor <;> linarith
  have hex_ψ : ∀ m : ℕ, ∃ ψ : E → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      (∀ x ∈ K, f m x ≤ ψ x ∧ ψ x ≤ f m x + 1 / (m + 1 : ℝ)) := fun m => by
    obtain ⟨g, hg_cd, hg_approx⟩ := exists_contDiff_approx_compact
      (isCompact_closedBall (0 : E) R₁) (hf_cont m).continuousOn
      (ε := 1 / (2 * (m + 1 : ℝ))) (by positivity)
    refine ⟨fun x => g x + 1 / (2 * (m + 1 : ℝ)), hg_cd.add contDiff_const, fun x hx => ?_⟩
    have habs := (abs_lt.mp (hg_approx x hx))
    have hhalf : 1 / (2 * (m + 1 : ℝ)) + 1 / (2 * (m + 1 : ℝ)) = 1 / (m + 1 : ℝ) := by
      have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hm1]; ring
    constructor <;> linarith
  choose ψ hψ_cd hψ_est using hex_ψ
  have hstep : ∀ m : ℕ, w 0 ≤ ∫ x : E, radMollifier (n := n) r x * ψ m x := fun m =>
    le_integral_radMollifier_of_smooth_majorant hr hrR₁ hR₁R hw_harm (hψ_cd m) fun x hx =>
      (hf_ge m x hx).trans (hψ_est m x hx).1
  set C : ℝ := max |M_lo| |M_hi + 1|
  have hC_nn : 0 ≤ C := le_trans (abs_nonneg M_lo) (le_max_left _ _)
  have hbound_int : Integrable (fun x : E => radMollifier (n := n) r x * C) :=
    ((contDiff_radMollifier r).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_radMollifier hr)).mul_const C
  have hlim : Tendsto (fun m : ℕ => ∫ x : E, radMollifier (n := n) r x * ψ m x) atTop
      (𝓝 (∫ x : E, radMollifier (n := n) r x * w x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x : E => radMollifier (n := n) r x * C)
      (fun m => ((contDiff_radMollifier r).continuous.mul
        (hψ_cd m).continuous).aestronglyMeasurable)
      hbound_int (fun m => Filter.Eventually.of_forall fun x => ?_)
      (Filter.Eventually.of_forall fun x => ?_)
    · by_cases hx : ‖x‖ < r
      · have hxK : x ∈ K := mem_closedBall_zero_iff.mpr (hx.le.trans hrR₁.le)
        rw [norm_mul, Real.norm_of_nonneg (radMollifier_nonneg hr x), Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (radMollifier_nonneg hr x)
        have hlo : M_lo ≤ ψ m x := (hw_bdd x hxK).1.trans ((hf_ge m x hxK).trans (hψ_est m x hxK).1)
        have hhi : ψ m x ≤ M_hi + 1 := by
          have h1 : 1 / (m + 1 : ℝ) ≤ 1 :=
            div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
          linarith [(hψ_est m x hxK).2, hf_le m x]
        rw [abs_le]
        constructor
        · have : -|M_lo| ≤ M_lo := neg_abs_le M_lo
          linarith [le_max_left |M_lo| |M_hi + 1|]
        · have : M_hi + 1 ≤ |M_hi + 1| := le_abs_self (M_hi + 1)
          linarith [le_max_right |M_lo| |M_hi + 1|]
      · rw [radMollifier_eq_zero_of_le_norm hr (not_lt.mp hx), zero_mul, norm_zero, zero_mul]
    · by_cases hx : ‖x‖ < r
      · have hxK : x ∈ K := mem_closedBall_zero_iff.mpr (hx.le.trans hrR₁.le)
        have hψ_lim : Tendsto (fun m : ℕ => ψ m x) atTop (𝓝 (w x)) := by
          have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1 : ℝ)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have hhi_lim : Tendsto (fun m : ℕ => f m x + 1 / (m + 1 : ℝ)) atTop (𝓝 (w x)) := by
            simpa only [add_zero] using (hf_tendsto x hxK).add hinv
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hf_tendsto x hxK) hhi_lim
            (fun m => (hψ_est m x hxK).1) (fun m => (hψ_est m x hxK).2)
        exact hψ_lim.const_mul (radMollifier (n := n) r x)
      · have h0 : radMollifier (n := n) r x = 0 := radMollifier_eq_zero_of_le_norm hr (not_lt.mp hx)
        simp only [h0, zero_mul]
        exact tendsto_const_nhds
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall hstep)

/-! ### 2. Measurability, Matrix Square Roots, and Mollification of $k$-Subharmonic Functions -/

/-- Any upper semicontinuous function on an open set `U ⊆ E` has measurable zero-extension
`U.indicator f`. -/
theorem measurable_indicator_of_upperSemicontinuousOn {U : Set E} (hU : IsOpen U)
    {f : E → ℝ} (hf : UpperSemicontinuousOn f U) :
    Measurable (U.indicator f) := by
  refine measurable_of_Iio fun c => ?_
  have hpre : U.indicator f ⁻¹' Iio c =
      (U ∩ f ⁻¹' Iio c) ∪ (Uᶜ ∩ if (0 : ℝ) < c then Set.univ else ∅) := by
    ext x
    by_cases hx : x ∈ U
    · simp [hx]
    · by_cases hc : (0 : ℝ) < c <;> simp [hx, hc]
  rw [hpre]
  have hopen1 : IsOpen (U ∩ f ⁻¹' Iio c) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hev : ∀ᶠ y in 𝓝[U] x, f y < c := hf x hx.1 c hx.2
    rw [hU.nhdsWithin_eq hx.1] at hev
    exact Filter.inter_mem (hU.mem_nhds hx.1) hev
  have hmeas2 : MeasurableSet (Uᶜ ∩ if (0 : ℝ) < c then Set.univ else ∅) := by
    split_ifs
    · exact hU.measurableSet.compl.inter MeasurableSet.univ
    · exact hU.measurableSet.compl.inter MeasurableSet.empty
  exact hopen1.measurableSet.union hmeas2

/-- Any bounded upper semicontinuous function on an open set `U ⊆ E` has locally integrable
zero-extension `U.indicator f`. -/
theorem locallyIntegrable_indicator_of_upperSemicontinuousOn_bdd {U : Set E} (hU : IsOpen U)
    {f : E → ℝ} (hf : UpperSemicontinuousOn f U) {M : ℝ} (hbdd : ∀ x ∈ U, |f x| ≤ M) :
    LocallyIntegrable (U.indicator f) volume := by
  intro x
  refine ⟨closedBall x 1, closedBall_mem_nhds x zero_lt_one, ?_⟩
  have hmeas : AEStronglyMeasurable (U.indicator f) (volume.restrict (closedBall x 1)) :=
    (measurable_indicator_of_upperSemicontinuousOn hU hf).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  have hbound : ∀ y, ‖U.indicator f y‖ₑ ≤ ENNReal.ofReal (max M 0) := fun y => by
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy]
      exact (hbdd y hy).trans (le_max_left M 0)
    · rw [indicator_of_notMem hy, abs_zero]
      exact le_max_right M 0
  calc ∫⁻ y, ‖U.indicator f y‖ₑ ∂(volume.restrict (closedBall x 1))
      ≤ ∫⁻ _y, ENNReal.ofReal (max M 0) ∂(volume.restrict (closedBall x 1)) :=
        lintegral_mono hbound
    _ = ENNReal.ofReal (max M 0) * volume (closedBall x 1) := by
        rw [setLIntegral_const]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall x 1).measure_lt_top

/-- Symmetric square root and inverse of a real symmetric positive definite matrix. -/
private theorem exists_posDef_sqrt {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hB : B.PosDef) :
    ∃ L Linv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ,
      Lᵀ = L ∧ Linvᵀ = Linv ∧ L * L = B ∧ L * Linv = 1 ∧ Linv * L = 1 := by
  set U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    (hB.isHermitian.eigenvectorUnitary : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hB.isHermitian.eigenvectorUnitary
  have hU_tmul : Uᵀ * U = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hU_mul
  have hspec : B = U * Matrix.diagonal hB.isHermitian.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.comp_def]
      using hB.isHermitian.spectral_theorem
  let d : Fin (n + 1) → ℝ := fun i => √(hB.isHermitian.eigenvalues i)
  let dinv : Fin (n + 1) → ℝ := fun i => (√(hB.isHermitian.eigenvalues i))⁻¹
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := U * Matrix.diagonal d * Uᵀ
  let Linv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := U * Matrix.diagonal dinv * Uᵀ
  refine ⟨L, Linv, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [L]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  · dsimp only [Linv]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  · dsimp only [L]
    have h1 : (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal d * Uᵀ) =
        U * (Matrix.diagonal d * Matrix.diagonal d) * Uᵀ := by
      calc (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal d * Uᵀ)
          = U * (Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal d) * Uᵀ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal d * Matrix.diagonal d) * Uᵀ := by
              rw [hU_tmul, Matrix.mul_one]
    rw [h1, Matrix.diagonal_mul_diagonal, hspec]
    have hdd : Matrix.diagonal (fun i => d i * d i) =
        Matrix.diagonal hB.isHermitian.eigenvalues := by
      congr 1; ext i
      exact Real.mul_self_sqrt (hB.eigenvalues_pos i).le
    rw [hdd]
  · dsimp only [L, Linv]
    have h1 : (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal dinv * Uᵀ) =
        U * (Matrix.diagonal d * Matrix.diagonal dinv) * Uᵀ := by
      calc (U * Matrix.diagonal d * Uᵀ) * (U * Matrix.diagonal dinv * Uᵀ)
          = U * (Matrix.diagonal d * (Uᵀ * U) * Matrix.diagonal dinv) * Uᵀ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal d * Matrix.diagonal dinv) * Uᵀ := by
              rw [hU_tmul, Matrix.mul_one]
    rw [h1, Matrix.diagonal_mul_diagonal]
    have hdd : Matrix.diagonal (fun i => d i * dinv i) = 1 := by
      rw [← Matrix.diagonal_one]
      congr 1; ext i
      exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hB.eigenvalues_pos i)).ne'
    rw [hdd, Matrix.mul_one, hU_mul]
  · dsimp only [L, Linv]
    have h1 : (U * Matrix.diagonal dinv * Uᵀ) * (U * Matrix.diagonal d * Uᵀ) =
        U * (Matrix.diagonal dinv * Matrix.diagonal d) * Uᵀ := by
      calc (U * Matrix.diagonal dinv * Uᵀ) * (U * Matrix.diagonal d * Uᵀ)
          = U * (Matrix.diagonal dinv * (Uᵀ * U) * Matrix.diagonal d) * Uᵀ := by
              simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal dinv * Matrix.diagonal d) * Uᵀ := by
              rw [hU_tmul, Matrix.mul_one]
    rw [h1, Matrix.diagonal_mul_diagonal]
    have hdd : Matrix.diagonal (fun i => dinv i * d i) = 1 := by
      rw [← Matrix.diagonal_one]
      congr 1; ext i
      exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hB.eigenvalues_pos i)).ne'
    rw [hdd, Matrix.mul_one, hU_mul]

/-- Continuous linear map on `E` induced by a matrix `M`. -/
private def matCLM (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (M.mulVec v.ofLp)
      map_add' := fun u v => by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c v => by ext i; simp [Matrix.mulVec_smul] }

private lemma matCLM_single (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (j : Fin (n + 1)) :
    matCLM M (EuclideanSpace.single j (1 : ℝ)) =
      ∑ k : Fin (n + 1), M k j • EuclideanSpace.single k (1 : ℝ) := by
  ext i
  change (M.mulVec (EuclideanSpace.single j (1 : ℝ)).ofLp) i =
    (∑ k : Fin (n + 1), M k j • EuclideanSpace.single k (1 : ℝ)).ofLp i
  rw [Matrix.mulVec, dotProduct]
  simp [EuclideanSpace.single, Finset.sum_apply, Pi.single_apply]

private lemma matCLM_mul (M₁ M₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (v : E) :
    matCLM (M₁ * M₂) v = matCLM M₁ (matCLM M₂ v) := by
  ext i
  change ((M₁ * M₂).mulVec v.ofLp) i = (M₁.mulVec (M₂.mulVec v.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma matCLM_one (v : E) : matCLM (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) v = v := by
  ext i
  change ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).mulVec v.ofLp) i = v.ofLp i
  rw [Matrix.one_mulVec]

/-- Chain rule for the Hessian under an affine transformation `w ↦ a + matCLM M w`. -/
private theorem hessianMatrix_comp_affine_mat {D : Set E} (hD : IsOpen D) {g : E → ℝ}
    (hg : ContDiffOn ℝ 2 g D) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (a z : E)
    (hz : a + matCLM M z ∈ D) :
    euclidHessian (fun w : E => g (a + matCLM M w)) z =
      Mᵀ * euclidHessian g (a + matCLM M z) * M := by
  let T : E → E := fun w => a + matCLM M w
  have hT_cont : Continuous T := continuous_const.add (matCLM M).continuous
  have hT_fd : ∀ w : E, HasFDerivAt T (matCLM M) w := fun w => by
    simpa only [zero_add] using (hasFDerivAt_const a w).fun_add ((matCLM M).hasFDerivAt (x := w))
  have hU_open : IsOpen (T ⁻¹' D) := hD.preimage hT_cont
  have hzU : z ∈ T ⁻¹' D := hz
  have hpd1 : ∀ j : Fin (n + 1),
      khPartDeriv j (fun w : E => g (T w)) =ᶠ[𝓝 z]
        fun w => ∑ k : Fin (n + 1), M k j * khPartDeriv k g (T w) := fun j => by
    filter_upwards [hU_open.mem_nhds hzU] with w hw
    have hg_diff : DifferentiableAt ℝ g (T w) :=
      (hg.contDiffAt (hD.mem_nhds hw)).differentiableAt (by norm_num)
    have hcomp := hg_diff.hasFDerivAt.comp w (hT_fd w)
    change _root_.fderiv ℝ (g ∘ T) w (EuclideanSpace.single j 1) = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, matCLM_single, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  ext i j
  rw [hessianMatrix_eq_partialDeriv]
  rw [show khPartDeriv i (khPartDeriv j (fun w : E => g (a + matCLM M w))) z =
      _root_.fderiv ℝ (khPartDeriv j (fun w : E => g (T w))) z (EuclideanSpace.single i 1)
      from rfl, (hpd1 j).fderiv_eq]
  have hterm_fd : ∀ k : Fin (n + 1),
      HasFDerivAt (fun w : E => M k j * khPartDeriv k g (T w))
        (M k j • ((_root_.fderiv ℝ (khPartDeriv k g) (T z)).comp (matCLM M))) z := fun k => by
    have h1 : ContDiffOn ℝ 1 (khPartDeriv k g) D :=
      (hg.fderiv_of_isOpen hD (m := 1) (by norm_num)).clm_apply contDiffOn_const
    have hdiff : DifferentiableAt ℝ (khPartDeriv k g) (T z) :=
      (h1.contDiffAt (hD.mem_nhds hz)).differentiableAt one_ne_zero
    exact (hdiff.hasFDerivAt.comp z (hT_fd z)).const_mul (M k j)
  have hsum_fd : HasFDerivAt
      (fun w : E => ∑ k : Fin (n + 1), M k j * khPartDeriv k g (T w))
      (∑ k : Fin (n + 1),
        M k j • ((_root_.fderiv ℝ (khPartDeriv k g) (T z)).comp (matCLM M))) z := by
    refine Finset.induction_on (s := (Finset.univ : Finset (Fin (n + 1)))) ?_ ?_
    · simpa using hasFDerivAt_const (0 : ℝ) z
    · intro k s hk ih
      have hadd := (hterm_fd k).fun_add ih
      simpa only [Finset.sum_insert hk] using hadd
  rw [hsum_fd.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]
  have hlhs : ∑ k : Fin (n + 1), M k j *
        (_root_.fderiv ℝ (khPartDeriv k g) (T z)) (matCLM M (EuclideanSpace.single i 1)) =
      ∑ k : Fin (n + 1), (∑ l : Fin (n + 1), M l i * euclidHessian g (T z) l k) * M k j := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [matCLM_single, map_sum, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, smul_eq_mul, hessianMatrix_eq_partialDeriv]
    rfl
  rw [hlhs]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rfl

/-- Restriction of a viscosity $k$-subharmonic function that equals a real function `uR` on an open
ball `ball x₀ R ⊆ Ω` is upper semicontinuous on `ball x₀ R`. -/
private lemma upperSemicontinuousOn_of_eq_coe {k : ℕ} {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → EReal} (hu : IsKSubharmonicOn k Ω u) {uR : E → ℝ} {x₀ : E} {R : ℝ}
    (hball_sub : ball x₀ R ⊆ Ω) (huR : ∀ x ∈ ball x₀ R, u x = (uR x : EReal)) :
    UpperSemicontinuousOn uR (ball x₀ R) := by
  intro y hy c hc
  have h1 : ∀ᶠ z in 𝓝[Ω] y, u z < (c : EReal) :=
    hu.upperSemicontinuousOn y (hball_sub hy) (c : EReal) (by
      dsimp only
      rw [huR y hy, EReal.coe_lt_coe_iff]
      exact hc)
  rw [hΩ.nhdsWithin_eq (hball_sub hy)] at h1
  rw [isOpen_ball.nhdsWithin_eq hy]
  filter_upwards [h1, isOpen_ball.mem_nhds hy] with z hz hz_ball
  rw [huR z hz_ball, EReal.coe_lt_coe_iff] at hz
  exact hz

/-- Ellipsoidal radial mean-value inequality for a viscosity $k$-subharmonic function pulled back
by a symmetric square root `L` of a positive definite dual-admissible matrix `B = L * L`. -/
private theorem le_mollify_comp_matCLM_of_isKSubharmonicOn {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → EReal} (hu : IsKSubharmonicOn k Ω u)
    {uR : E → ℝ} {x₀ : E} {R_big : ℝ} (hball_sub : ball x₀ R_big ⊆ Ω)
    (huR : ∀ x ∈ ball x₀ R_big, u x = (uR x : EReal))
    {M_lo M_hi : ℝ} (hbdd : ∀ x ∈ ball x₀ R_big, M_lo ≤ uR x ∧ uR x ≤ M_hi)
    {B L Linv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hB_dual : IsDualKAdmissibleMatrix k B) (hB_pd : B.PosDef)
    (_hL_symm : Lᵀ = L) (hLinv_symm : Linvᵀ = Linv)
    (hLL : L * L = B) (hLLinv : L * Linv = 1) (hLinvL : Linv * L = 1)
    {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (himg : ∀ z ∈ ball (0 : E) R, x₀ + matCLM L z ∈ ball x₀ R_big) :
    uR x₀ ≤ ∫ z : E, radMollifier (n := n) r z * uR (x₀ + matCLM L z) := by
  let w : E → ℝ := fun z => uR (x₀ + matCLM L z)
  have hw0 : w 0 = uR x₀ := by simp [w]
  set R₁ : ℝ := (r + R) / 2
  have hrR₁ : r < R₁ := by dsimp only [R₁]; linarith
  have hR₁R : R₁ < R := by dsimp only [R₁]; linarith
  have huR_usc : UpperSemicontinuousOn uR (ball x₀ R_big) :=
    upperSemicontinuousOn_of_eq_coe hΩ hu hball_sub huR
  have hw_usc : UpperSemicontinuousOn w (closedBall (0 : E) R₁) := by
    intro z hz c hc
    have hz_ball : z ∈ ball (0 : E) R := closedBall_subset_ball hR₁R hz
    have h1 : ∀ᶠ y in 𝓝 (x₀ + matCLM L z), uR y < c := by
      have := huR_usc (x₀ + matCLM L z) (himg z hz_ball) c hc
      rwa [isOpen_ball.nhdsWithin_eq (himg z hz_ball)] at this
    have hcont : ContinuousAt (fun ζ : E => x₀ + matCLM L ζ) z :=
      (continuous_const.add (matCLM L).continuous).continuousAt
    exact (hcont.eventually h1).filter_mono nhdsWithin_le_nhds
  have hw_bdd : ∀ z ∈ closedBall (0 : E) R₁, M_lo ≤ w z ∧ w z ≤ M_hi := fun z hz =>
    hbdd _ (himg z (closedBall_subset_ball hR₁R hz))
  have hw_harm : ∀ {ρ : ℝ}, 0 < ρ → ρ < R → ∀ {h : E → ℝ},
      ContDiffOn ℝ 2 h (ball (0 : E) ρ) → ContinuousOn h (closedBall (0 : E) ρ) →
      (∀ z ∈ ball (0 : E) ρ, (euclidHessian h z).trace = 0) →
      (∀ q ∈ sphere (0 : E) ρ, w q ≤ h q) →
      ∀ z ∈ ball (0 : E) ρ, w z ≤ h z := by
    intro ρ hρ hρR h hh_c2 hh_cont hh_harm hbdry z hz
    let e : E ≃ₜ E :=
      { toFun := fun ζ => x₀ + matCLM L ζ
        invFun := fun y => matCLM Linv (y - x₀)
        left_inv := fun ζ => by
          simp only [add_sub_cancel_left, ← matCLM_mul, hLinvL, matCLM_one]
        right_inv := fun y => by
          simp only [← matCLM_mul, hLLinv, matCLM_one, add_sub_cancel]
        continuous_toFun := continuous_const.add (matCLM L).continuous
        continuous_invFun := (matCLM Linv).continuous.comp (continuous_id.sub continuous_const) }
    let D : Set E := e '' ball (0 : E) ρ
    have hD_open : IsOpen D := e.isOpenMap _ isOpen_ball
    have hD_cl : closure D = e '' closedBall (0 : E) ρ := by
      rw [← e.image_closure, closure_ball (0 : E) hρ.ne']
    have hD_comp : IsCompact (closure D) := by
      rw [hD_cl]; exact (isCompact_closedBall (0 : E) ρ).image e.continuous
    have hD_sub_ball : closure D ⊆ ball x₀ R_big := by
      rw [hD_cl]
      rintro _ ⟨ζ, hζ, rfl⟩
      exact himg ζ (closedBall_subset_ball hρR hζ)
    have hD_pre : IsPrecompactSubdomain D Ω :=
      (isPrecompactSubdomain_iff D Ω).mpr ⟨hD_open, hD_comp, hD_sub_ball.trans hball_sub⟩
    let hTil : E → ℝ := fun y => h (e.symm y)
    have hhTil_c2 : ContDiffOn ℝ 2 hTil D := by
      have hsymm_cd : ContDiff ℝ 2 (fun y : E => e.symm y) :=
        (matCLM Linv).contDiff.comp (contDiff_id.sub contDiff_const)
      refine hh_c2.comp hsymm_cd.contDiffOn ?_
      rintro _ ⟨ζ, hζ, rfl⟩
      simpa [e.symm_apply_apply] using hζ
    have hhTil_cont : ContinuousOn hTil (closure D) := by
      refine hh_cont.comp e.symm.continuous.continuousOn ?_
      rw [hD_cl]
      rintro _ ⟨ζ, hζ, rfl⟩
      simpa [e.symm_apply_apply] using hζ
    have hhTil_op : ∀ y ∈ D, (B * euclidHessian hTil y).trace = 0 := fun y hy => by
      have hsymm_eq : hTil = fun x : E => h ((-matCLM Linv x₀) + matCLM Linv x) :=
        funext fun x => by
        dsimp only [hTil]
        change h (matCLM Linv (x - x₀)) = _
        congr 1
        rw [map_sub, sub_eq_add_neg]
        exact add_comm _ _
      have hy_ball : (-matCLM Linv x₀) + matCLM Linv y ∈ ball (0 : E) ρ := by
        rcases hy with ⟨ζ, hζ, rfl⟩
        have h1 : (-matCLM Linv x₀) + matCLM Linv (e ζ) = ζ := by
          change (-matCLM Linv x₀) + matCLM Linv (x₀ + matCLM L ζ) = ζ
          rw [map_add, neg_add_cancel_left, ← matCLM_mul, hLinvL, matCLM_one]
        rwa [h1]
      have hH := hessianMatrix_comp_affine_mat isOpen_ball hh_c2 Linv (-matCLM Linv x₀) y hy_ball
      rw [hsymm_eq, hH]
      have hcyc : (B * (Linvᵀ * euclidHessian h ((-matCLM Linv x₀) + matCLM Linv y) * Linv)).trace =
          (Linv * B * Linvᵀ * euclidHessian h ((-matCLM Linv x₀) + matCLM Linv y)).trace := by
        calc (B * (Linvᵀ * euclidHessian h ((-matCLM Linv x₀) + matCLM Linv y) * Linv)).trace
            = ((B * Linvᵀ * euclidHessian h ((-matCLM Linv x₀) + matCLM Linv y)) * Linv).trace := by
                simp only [Matrix.mul_assoc]
          _ = (Linv * (B * Linvᵀ * euclidHessian h ((-matCLM Linv x₀) + matCLM Linv y))).trace :=
                Matrix.trace_mul_comm _ _
          _ = (Linv * B * Linvᵀ * euclidHessian h ((-matCLM Linv x₀) + matCLM Linv y)).trace := by
                simp only [Matrix.mul_assoc]
      have hid : Linv * B * Linvᵀ = 1 := by
        rw [← hLL, hLinv_symm]
        calc Linv * (L * L) * Linv
            = (Linv * L) * (L * Linv) := by simp only [Matrix.mul_assoc]
          _ = 1 * 1 := by rw [hLinvL, hLLinv]
          _ = 1 := Matrix.one_mul 1
      rw [hcyc, hid, Matrix.one_mul, hh_harm _ hy_ball]
    have hD_bdry : ∀ y ∈ frontier D, u y ≤ (hTil y : EReal) := fun y hy => by
      have hy_cl : y ∈ closure D := hy.1
      have hy_not : y ∉ D := by
        have hnot := hy.2
        rwa [hD_open.interior_eq] at hnot
      rw [hD_cl] at hy_cl
      rcases hy_cl with ⟨ζ, hζ_cl, rfl⟩
      have hζ_not : ζ ∉ ball (0 : E) ρ := fun hmem => hy_not ⟨ζ, hmem, rfl⟩
      have hζ_sph : ζ ∈ sphere (0 : E) ρ := by
        rw [mem_sphere_zero_iff_norm]
        exact le_antisymm (mem_closedBall_zero_iff.mp hζ_cl)
          (le_of_not_gt (by simpa [mem_ball_zero_iff] using hζ_not))
      have he_ball : e ζ ∈ ball x₀ R_big := himg ζ (closedBall_subset_ball hρR hζ_cl)
      rw [huR (e ζ) he_ball, EReal.coe_le_coe_iff]
      dsimp only [hTil]
      rw [e.symm_apply_apply]
      exact hbdry ζ hζ_sph
    have hcomp := le_of_dual_harmonic hk1 hkN hΩ hu hB_dual hB_pd hD_pre hhTil_c2 hhTil_cont
      hhTil_op hD_bdry (e z) ⟨z, hz, rfl⟩
    rw [huR (e z) (himg z (ball_subset_ball hρR.le hz)), EReal.coe_le_coe_iff] at hcomp
    dsimp only [hTil] at hcomp
    rw [e.symm_apply_apply] at hcomp
    exact hcomp
  rw [← hw0]
  exact le_integral_radMollifier_of_harm_comp hr hrR₁ hR₁R hw_usc hw_bdd hw_harm

/-- Local congruence of `pvMoll ε`: depends only on values in `closedBall x ε`. -/
theorem mollify_congr_closedBall {ε : ℝ} (hε : 0 < ε) {f g : E → ℝ} {x : E}
    (heq : ∀ y ∈ closedBall x ε, f y = g y) :
    pvMoll (n := n) ε f x = pvMoll (n := n) ε g x := by
  rw [mollify_apply, mollify_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  by_cases hy : ‖y‖ < ε
  · have hmem : x - y ∈ closedBall x ε := by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact hy.le
    rw [heq (x - y) hmem]
  · rw [radMollifier_eq_zero_of_le_norm hε (not_lt.mp hy), zero_mul, zero_mul]

/-- **Preservation of $k$-admissibility under radial mollification**: if `u` is viscosity
$k$-subharmonic on open `Ω` and agrees with a bounded real function `uR` on `ball x₀ R` (`⊆ Ω`),
then for any `0 < ε < R`, `pvMoll ε uR` is `C^∞` near `x₀` and its Hessian at `x₀` is
$k$-admissible. -/
theorem pv_isKAdm_hess_moll {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → EReal} (hu : IsKSubharmonicOn k Ω u)
    {uR : E → ℝ} {x₀ : E} {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R)
    (hball_sub : ball x₀ R ⊆ Ω)
    (huR : ∀ x ∈ ball x₀ R, u x = (uR x : EReal))
    {M : ℝ} (hbdd : ∀ x ∈ ball x₀ R, |uR x| ≤ M) :
    IsKAdmissibleMatrix k (euclidHessian (pvMoll (n := n) ε uR) x₀) := by
  let U : Set E := ball x₀ R
  let uInd : E → ℝ := U.indicator uR
  have huR_usc : UpperSemicontinuousOn uR U :=
    upperSemicontinuousOn_of_eq_coe hΩ hu hball_sub huR
  have huInd_meas : Measurable uInd :=
    measurable_indicator_of_upperSemicontinuousOn isOpen_ball huR_usc
  have huInd_locInt : LocallyIntegrable uInd volume :=
    locallyIntegrable_indicator_of_upperSemicontinuousOn_bdd isOpen_ball huR_usc hbdd
  have hmoll_cd : ContDiff ℝ (⊤ : ℕ∞) (pvMoll (n := n) ε uInd) :=
    contDiff_pvMoll hε huInd_locInt
  have hmoll_c2 : ContDiff ℝ 2 (pvMoll (n := n) ε uInd) := hmoll_cd.of_le (by norm_cast)
  have hev_eq : pvMoll (n := n) ε uR =ᶠ[𝓝 x₀] pvMoll (n := n) ε uInd := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (sub_pos.mpr hεR))] with x hx
    refine mollify_congr_closedBall hε fun y hy => ?_
    have hyU : y ∈ U := by
      rw [mem_ball, dist_eq_norm]
      have hx_lt : ‖x - x₀‖ < R - ε := by simpa [mem_ball, dist_eq_norm] using hx
      have hy_le : ‖y - x‖ ≤ ε := by simpa [mem_closedBall, dist_eq_norm] using hy
      calc ‖y - x₀‖ = ‖(y - x) + (x - x₀)‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_add_le _ _
        _ < R := by linarith
    exact (indicator_of_mem hyU uR).symm
  have hhess_eq : euclidHessian (pvMoll (n := n) ε uR) x₀ =
      euclidHessian (pvMoll (n := n) ε uInd) x₀ := by
    ext i j
    have hfd : ∀ᶠ z in 𝓝 x₀, _root_.fderiv ℝ (pvMoll (n := n) ε uR) z =
        _root_.fderiv ℝ (pvMoll (n := n) ε uInd) z :=
      hev_eq.eventuallyEq_nhds.mono fun z hz => hz.fderiv_eq
    have hpd : khPartDeriv j (pvMoll (n := n) ε uR) =ᶠ[𝓝 x₀]
        khPartDeriv j (pvMoll (n := n) ε uInd) :=
      hfd.mono fun z hz => by rw [khPartDeriv_def, khPartDeriv_def, hz]
    rw [hessianMatrix_eq_partialDeriv, hessianMatrix_eq_partialDeriv]
    rw [khPartDeriv_def, khPartDeriv_def, hpd.fderiv_eq]
  rw [hhess_eq]
  have hherm : (euclidHessian (pvMoll (n := n) ε uInd) x₀).IsHermitian :=
    pv_hessian_isHerm isOpen_univ hmoll_c2.contDiffOn (mem_univ x₀)
  rw [isKAdmissibleMatrix_iff_forall_dual hk1 hkN hherm]
  intro B hB_dual hB_pd
  obtain ⟨L, Linv, hL_symm, hLinv_symm, hLL, hLLinv, hLinvL⟩ := exists_posDef_sqrt hB_pd
  let G : E → ℝ := fun z => pvMoll (n := n) ε uInd (x₀ + matCLM L z)
  have hG_c2 : ContDiff ℝ 2 G :=
    hmoll_c2.comp (contDiff_const.add (matCLM L).contDiff)
  set RG : ℝ := (R - ε) / (2 * (‖matCLM L‖ + 1))
  have hRG_pos : 0 < RG := div_pos (sub_pos.mpr hεR) (by positivity)
  have hL_bound : ‖matCLM L‖ * (2 * RG) < R - ε := by
    dsimp only [RG]
    have hden : 0 < ‖matCLM L‖ + 1 := by positivity
    have h1 : ‖matCLM L‖ * (2 * ((R - ε) / (2 * (‖matCLM L‖ + 1)))) =
        (‖matCLM L‖ / (‖matCLM L‖ + 1)) * (R - ε) := by
      field_simp [hden.ne']
    rw [h1]
    have hlt1 : ‖matCLM L‖ / (‖matCLM L‖ + 1) < 1 := (div_lt_one hden).mpr (by linarith)
    nlinarith [sub_pos.mpr hεR]
  have hG_submv : ∀ r ∈ Ioo 0 RG, G 0 ≤ pvMoll (n := n) r G 0 := fun r hr => by
    have hr_pos : 0 < r := hr.1
    have hr_lt : r < RG := hr.2
    let F : E → E → ℝ := fun z y =>
      radMollifier (n := n) r z * (radMollifier (n := n) ε y * uInd (x₀ + matCLM L z - y))
    have hF_meas : Measurable (Function.uncurry F) := by
      have hcomp_cont : Continuous (fun p : E × E => x₀ + matCLM L p.1 - p.2) :=
        (continuous_const.add ((matCLM L).continuous.comp continuous_fst)).sub continuous_snd
      exact ((contDiff_radMollifier r).continuous.measurable.comp measurable_fst).mul
        (((contDiff_radMollifier ε).continuous.measurable.comp measurable_snd).mul
          (huInd_meas.comp hcomp_cont.measurable))
    have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
      have hrm_r : Integrable (radMollifier (n := n) r) volume :=
        (contDiff_radMollifier r).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_radMollifier hr_pos)
      have hrm_ε : Integrable (radMollifier (n := n) ε) volume :=
        (contDiff_radMollifier ε).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_radMollifier hε)
      have hdom : Integrable (fun p : E × E =>
          (max M 0) * (radMollifier (n := n) r p.1 * radMollifier (n := n) ε p.2))
          (volume.prod volume) := (hrm_r.mul_prod hrm_ε).const_mul (max M 0)
      refine hdom.mono' hF_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
      dsimp only [Function.uncurry, F]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (radMollifier_nonneg hr_pos p.1),
        Real.norm_of_nonneg (radMollifier_nonneg hε p.2), Real.norm_eq_abs]
      have hu_le : |uInd (x₀ + matCLM L p.1 - p.2)| ≤ max M 0 := by
        dsimp only [uInd]
        by_cases hmem : x₀ + matCLM L p.1 - p.2 ∈ U
        · rw [indicator_of_mem hmem]; exact (hbdd _ hmem).trans (le_max_left M 0)
        · rw [indicator_of_notMem hmem, abs_zero]; exact le_max_right M 0
      have hr1 := radMollifier_nonneg hr_pos p.1
      have hr2 := radMollifier_nonneg hε p.2
      nlinarith [mul_nonneg hr1 hr2]
    have hmoll_eq : pvMoll (n := n) r G 0 =
        ∫ y : E, radMollifier (n := n) ε y *
          (∫ z : E, radMollifier (n := n) r z * uInd (x₀ - y + matCLM L z)) := by
      rw [mollify_eq_integral_add]
      have hlhs : ∫ z : E, radMollifier (n := n) r z * G (0 + z) =
          ∫ z : E, ∫ y : E, F z y := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only [G, F]
        rw [zero_add, mollify_apply, ← integral_const_mul]
      rw [hlhs, integral_integral_swap hF_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only [F]
      have hcomm : (fun z : E => radMollifier (n := n) r z *
            (radMollifier (n := n) ε y * uInd (x₀ + matCLM L z - y))) =
          fun z => radMollifier (n := n) ε y *
            (radMollifier (n := n) r z * uInd (x₀ - y + matCLM L z)) := funext fun z => by
        rw [add_sub_right_comm]; ring
      rw [hcomm, integral_const_mul]
    rw [hmoll_eq]
    have hG0_eq : G 0 = ∫ y : E, radMollifier (n := n) ε y * uInd (x₀ - y) := by
      dsimp only [G]; rw [map_zero, add_zero, mollify_apply]
    rw [hG0_eq]
    have hint_lhs : Integrable (fun y : E => radMollifier (n := n) ε y * uInd (x₀ - y)) := by
      have hrm_ε : Integrable (radMollifier (n := n) ε) volume :=
        (contDiff_radMollifier ε).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_radMollifier hε)
      have hmeas : Measurable (fun y : E => radMollifier (n := n) ε y * uInd (x₀ - y)) :=
        (contDiff_radMollifier ε).continuous.measurable.mul
          (huInd_meas.comp (continuous_const.sub continuous_id).measurable)
      refine (hrm_ε.const_mul (max M 0)).mono' hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_mul, Real.norm_of_nonneg (radMollifier_nonneg hε y), Real.norm_eq_abs]
      have hu_le : |uInd (x₀ - y)| ≤ max M 0 := by
        dsimp only [uInd]
        by_cases hmem : x₀ - y ∈ U
        · rw [indicator_of_mem hmem]; exact (hbdd _ hmem).trans (le_max_left M 0)
        · rw [indicator_of_notMem hmem, abs_zero]; exact le_max_right M 0
      nlinarith [radMollifier_nonneg hε y]
    have hint_rhs : Integrable (fun y : E => radMollifier (n := n) ε y *
        (∫ z : E, radMollifier (n := n) r z * uInd (x₀ - y + matCLM L z))) := by
      have h1 := hF_int.swap.integral_prod_left
      refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
      simp only [Function.comp_apply, Prod.swap_prod_mk, Function.uncurry_apply_pair, F]
      have hcomm : (fun z : E => radMollifier (n := n) r z *
            (radMollifier (n := n) ε y * uInd (x₀ + matCLM L z - y))) =
          fun z => radMollifier (n := n) ε y *
            (radMollifier (n := n) r z * uInd (x₀ - y + matCLM L z)) := funext fun z => by
        rw [add_sub_right_comm]; ring
      rw [hcomm, integral_const_mul]
    refine integral_mono hint_lhs hint_rhs fun y => ?_
    dsimp only
    by_cases hy : ‖y‖ < ε
    · refine mul_le_mul_of_nonneg_left ?_ (radMollifier_nonneg hε y)
      set x₁ : E := x₀ - y
      have hR1_pos : 0 < R - ε := sub_pos.mpr hεR
      have hsub1 : ball x₁ (R - ε) ⊆ U := fun z hz => by
        rw [mem_ball, dist_eq_norm] at hz ⊢
        calc ‖z - x₀‖ = ‖(z - x₁) - y‖ := by dsimp only [x₁]; abel_nf
          _ ≤ ‖z - x₁‖ + ‖y‖ := norm_sub_le _ _
          _ < R := by linarith
      have himg1 : ∀ z ∈ ball (0 : E) (2 * RG), x₁ + matCLM L z ∈ ball x₁ (R - ε) := fun z hz => by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        have hz_lt : ‖z‖ < 2 * RG := by simpa [mem_ball, dist_eq_norm] using hz
        calc ‖matCLM L z‖ ≤ ‖matCLM L‖ * ‖z‖ := (matCLM L).le_opNorm z
          _ ≤ ‖matCLM L‖ * (2 * RG) := mul_le_mul_of_nonneg_left hz_lt.le (norm_nonneg _)
          _ < R - ε := hL_bound
      have hx₁_U : x₁ ∈ U := hsub1 (mem_ball_self hR1_pos)
      have hpt := le_mollify_comp_matCLM_of_isKSubharmonicOn hk1 hkN hΩ hu
        (hsub1.trans hball_sub) (fun z hz => huR z (hsub1 hz))
        (fun z hz => abs_le.mp (hbdd z (hsub1 hz)))
        hB_dual hB_pd hL_symm hLinv_symm hLL hLLinv hLinvL hr_pos (by linarith : r < 2 * RG) himg1
      dsimp only [uInd]
      rw [indicator_of_mem hx₁_U]
      refine hpt.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_))
      dsimp only
      by_cases hz : ‖z‖ < r
      · have hz_ball : z ∈ ball (0 : E) (2 * RG) := by
          rw [mem_ball_zero_iff]; linarith
        rw [indicator_of_mem (hsub1 (himg1 z hz_ball))]
      · rw [radMollifier_eq_zero_of_le_norm hr_pos (not_lt.mp hz), zero_mul, zero_mul]
    · rw [radMollifier_eq_zero_of_le_norm hε (not_lt.mp hy), zero_mul, zero_mul]
  have hG_lap_nn : 0 ≤ (euclidHessian G 0).trace :=
    laplacian_nonneg_of_le_mollify hRG_pos hG_c2.contDiffOn hG_submv
  have hG_hess : euclidHessian G 0 = Lᵀ * euclidHessian (pvMoll (n := n) ε uInd) x₀ * L := by
    have h1 := hessianMatrix_comp_affine_mat isOpen_univ hmoll_c2.contDiffOn L x₀ 0 (mem_univ _)
    simpa only [G, map_zero, add_zero] using h1
  rw [hG_hess] at hG_lap_nn
  have hcyc : (Lᵀ * euclidHessian (pvMoll (n := n) ε uInd) x₀ * L).trace =
      (B * euclidHessian (pvMoll (n := n) ε uInd) x₀).trace := by
    rw [hL_symm, Matrix.trace_mul_comm (L * euclidHessian (pvMoll (n := n) ε uInd) x₀) L,
      ← Matrix.mul_assoc, hLL]
  linarith

/-- **Sub-mean-value upper bound for mollification of viscosity $k$-subharmonic functions**:
`uR x₀ ≤ pvMoll ε uR x₀`. -/
theorem le_mollify_of_isKSubharmonicOn {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → EReal} (hu : IsKSubharmonicOn k Ω u)
    {uR : E → ℝ} {x₀ : E} {R ε : ℝ} (hε : 0 < ε) (hεR : ε < R)
    (hball_sub : ball x₀ R ⊆ Ω)
    (huR : ∀ x ∈ ball x₀ R, u x = (uR x : EReal))
    {M : ℝ} (hbdd : ∀ x ∈ ball x₀ R, |uR x| ≤ M) :
    uR x₀ ≤ pvMoll (n := n) ε uR x₀ := by
  have h1_pd : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one, fun v hv => ?_⟩
    rw [Matrix.one_mulVec, dotProduct]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    have hsq_pos : 0 < star (v i) * v i := by
      simpa [star_trivial] using mul_self_pos.mpr hi
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ star (v j) * v j :=
      fun j _ => by simpa [star_trivial] using mul_self_nonneg (v j)
    exact lt_of_lt_of_le hsq_pos (Finset.single_le_sum hterm_nn (Finset.mem_univ i))
  rw [mollify_eq_integral_add]
  have h1 := le_mollify_comp_matCLM_of_isKSubharmonicOn hk1 hkN hΩ hu hball_sub huR
    (fun x hx => abs_le.mp (hbdd x hx))
    (isDualKAdmissibleMatrix_one hk1) h1_pd
    Matrix.transpose_one Matrix.transpose_one (Matrix.one_mul 1) (Matrix.one_mul 1)
    (Matrix.one_mul 1) hε hεR (fun z hz => by
      rw [matCLM_one]
      simpa [mem_ball, dist_eq_norm] using hz)
  simpa only [matCLM_one] using h1

/-- **Monotonicity of radial mollification** in `ε` for viscosity $k$-subharmonic functions:
`0 < ε₁ ≤ ε₂ < R → pvMoll ε₁ uR x₀ ≤ pvMoll ε₂ uR x₀`. -/
theorem mollify_mono_of_isKSubharmonicOn {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → EReal} (hu : IsKSubharmonicOn k Ω u)
    {uR : E → ℝ} {x₀ : E} {R ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (h12 : ε₁ ≤ ε₂) (hε₂R : ε₂ < R)
    (hball_sub : ball x₀ R ⊆ Ω)
    (huR : ∀ x ∈ ball x₀ R, u x = (uR x : EReal))
    {M : ℝ} (hbdd : ∀ x ∈ ball x₀ R, |uR x| ≤ M) :
    pvMoll (n := n) ε₁ uR x₀ ≤ pvMoll (n := n) ε₂ uR x₀ := by
  rcases eq_or_lt_of_le h12 with rfl | h12_lt
  · exact le_rfl
  have hε₂ : 0 < ε₂ := hε₁.trans h12_lt
  let U : Set E := ball x₀ R
  let uInd : E → ℝ := U.indicator uR
  have huR_usc : UpperSemicontinuousOn uR U :=
    upperSemicontinuousOn_of_eq_coe hΩ hu hball_sub huR
  have huInd_meas : Measurable uInd :=
    measurable_indicator_of_upperSemicontinuousOn isOpen_ball huR_usc
  have huInd_locInt : LocallyIntegrable uInd volume :=
    locallyIntegrable_indicator_of_upperSemicontinuousOn_bdd isOpen_ball huR_usc hbdd
  have hmoll_eq_ind : ∀ {ε : ℝ}, 0 < ε → ε < R →
      pvMoll (n := n) ε uR x₀ = pvMoll (n := n) ε uInd x₀ := fun {ε} hε hεR =>
    mollify_congr_closedBall hε fun y hy =>
      (indicator_of_mem (closedBall_subset_ball hεR hy) uR).symm
  rw [hmoll_eq_ind hε₁ (h12_lt.trans hε₂R), hmoll_eq_ind hε₂ hε₂R]
  have hcomm : ∀ {ε δ : ℝ}, 0 < ε → 0 < δ →
      pvMoll (n := n) ε (pvMoll (n := n) δ uInd) x₀ =
        pvMoll (n := n) δ (pvMoll (n := n) ε uInd) x₀ := fun {ε δ} hε hδ => by
    let F : E → E → ℝ := fun y z =>
      radMollifier (n := n) ε y * (radMollifier (n := n) δ z * uInd (x₀ - y - z))
    have hF_meas : Measurable (Function.uncurry F) :=
      ((contDiff_radMollifier ε).continuous.measurable.comp measurable_fst).mul
        (((contDiff_radMollifier δ).continuous.measurable.comp measurable_snd).mul
          (huInd_meas.comp
            (((continuous_const.sub continuous_fst).sub continuous_snd).measurable)))
    have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
      have hrm1 : Integrable (radMollifier (n := n) ε) volume :=
        (contDiff_radMollifier ε).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_radMollifier hε)
      have hrm2 : Integrable (radMollifier (n := n) δ) volume :=
        (contDiff_radMollifier δ).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_radMollifier hδ)
      refine ((hrm1.mul_prod hrm2).const_mul (max M 0)).mono' hF_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      dsimp only [Function.uncurry, F]
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (radMollifier_nonneg hε p.1),
        Real.norm_of_nonneg (radMollifier_nonneg hδ p.2), Real.norm_eq_abs]
      have hu_le : |uInd (x₀ - p.1 - p.2)| ≤ max M 0 := by
        dsimp only [uInd]
        by_cases hm : x₀ - p.1 - p.2 ∈ U
        · rw [indicator_of_mem hm]; exact (hbdd _ hm).trans (le_max_left M 0)
        · rw [indicator_of_notMem hm, abs_zero]; exact le_max_right M 0
      nlinarith [mul_nonneg (radMollifier_nonneg hε p.1) (radMollifier_nonneg hδ p.2)]
    rw [mollify_apply, mollify_apply]
    have hlhs : ∫ y : E, radMollifier (n := n) ε y * pvMoll (n := n) δ uInd (x₀ - y) =
        ∫ y : E, ∫ z : E, F y z :=
      integral_congr_ae (Filter.Eventually.of_forall fun y => by
        dsimp only [F]; rw [mollify_apply, ← integral_const_mul])
    have hrhs : ∫ z : E, radMollifier (n := n) δ z * pvMoll (n := n) ε uInd (x₀ - z) =
        ∫ z : E, ∫ y : E, F y z :=
      integral_congr_ae (Filter.Eventually.of_forall fun z => by
        dsimp only [F]
        rw [mollify_apply, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        rw [sub_right_comm]; ring)
    rw [hlhs, hrhs, integral_integral_swap hF_int]
  set δ₀ : ℝ := (R - ε₂) / 2
  have hδ₀_pos : 0 < δ₀ := half_pos (sub_pos.mpr hε₂R)
  have hstep : ∀ δ ∈ Ioo 0 δ₀,
      pvMoll (n := n) δ (pvMoll (n := n) ε₁ uInd) x₀ ≤
        pvMoll (n := n) δ (pvMoll (n := n) ε₂ uInd) x₀ := fun δ hδ => by
    rw [← hcomm hε₁ hδ.1, ← hcomm hε₂ hδ.1]
    have hv_c2 : ContDiff ℝ 2 (pvMoll (n := n) δ uInd) :=
      (contDiff_pvMoll hδ.1 huInd_locInt).of_le (by norm_cast)
    have hε₂_lt : ε₂ < R - δ := by
      dsimp only [δ₀] at hδ
      linarith [hδ.2]
    refine mollify_mono_of_contDiffOn_subharmonic hε₁ h12_lt hε₂_lt hv_c2.contDiffOn fun y hy => ?_
    have hy_lt : ‖y - x₀‖ < R - δ := by simpa [mem_ball, dist_eq_norm] using hy
    set Ry : ℝ := R - ‖y - x₀‖
    have hδ_Ry : δ < Ry := by dsimp only [Ry]; linarith
    have hball_y : ball y Ry ⊆ U := fun z hz => by
      rw [mem_ball, dist_eq_norm] at hz ⊢
      calc ‖z - x₀‖ = ‖(z - y) + (y - x₀)‖ := by abel_nf
        _ ≤ ‖z - y‖ + ‖y - x₀‖ := norm_add_le _ _
        _ < R := by linarith
    have hadm := pv_isKAdm_hess_moll (uR := uInd) hk1 hkN hΩ hu hδ.1 hδ_Ry
      (hball_y.trans hball_sub)
      (fun z hz => by
        dsimp only [uInd]
        rw [indicator_of_mem (hball_y hz)]
        exact huR z (hball_y hz))
      (fun z hz => by
        dsimp only [uInd]
        rw [indicator_of_mem (hball_y hz)]
        exact hbdd z (hball_y hz))
    rw [← elemSymmMatrix_one (Nat.succ_pos n)]
    exact ((isKAdmissibleMatrix_iff k _).mp hadm).2 1 le_rfl hk1
  have hlim_of : ∀ {ε : ℝ} (hε : 0 < ε),
      Tendsto (fun δ : ℝ => pvMoll (n := n) δ (pvMoll (n := n) ε uInd) x₀) (𝓝[>] 0)
        (𝓝 (pvMoll (n := n) ε uInd x₀)) := fun {ε} hε => by
    have hcont : Continuous (pvMoll (n := n) ε uInd) :=
      (contDiff_pvMoll hε huInd_locInt).continuous
    refine tendsto_mollify_of_continuousAt hδ₀_pos (fun δ hδ => ?_) hcont.continuousAt
    exact ((contDiff_radMollifier δ).continuous.mul
      (hcont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hasCompactSupport_radMollifier hδ.1).mul_right
  exact le_of_tendsto_of_tendsto (hlim_of hε₁) (hlim_of hε₂)
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ₀_pos) hstep)

/-- **Pointwise convergence of radial mollification** for viscosity $k$-subharmonic functions:
`pvMoll ε uR x₀ → uR x₀` as `ε → 0⁺`. -/
theorem tendsto_mollify_of_isKSubharmonicOn {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ n + 1)
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → EReal} (hu : IsKSubharmonicOn k Ω u)
    {uR : E → ℝ} {x₀ : E} {R : ℝ} (hR : 0 < R) (hball_sub : ball x₀ R ⊆ Ω)
    (huR : ∀ x ∈ ball x₀ R, u x = (uR x : EReal))
    {M : ℝ} (hbdd : ∀ x ∈ ball x₀ R, |uR x| ≤ M) :
    Tendsto (fun ε : ℝ => pvMoll (n := n) ε uR x₀) (𝓝[>] 0) (𝓝 (uR x₀)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have husc : ∀ᶠ y in 𝓝[Ω] x₀, u y < ((uR x₀ + η / 2 : ℝ) : EReal) := by
    refine hu.upperSemicontinuousOn x₀ (hball_sub (mem_ball_self hR)) _ (by
      dsimp only
      rw [huR x₀ (mem_ball_self hR), EReal.coe_lt_coe_iff]
      linarith)
  rw [hΩ.nhdsWithin_eq (hball_sub (mem_ball_self hR))] at husc
  obtain ⟨δ₁, hδ₁, hδ₁_lt⟩ := Metric.mem_nhds_iff.mp husc
  set δ : ℝ := min δ₁ R
  have hδ_pos : 0 < δ := lt_min hδ₁ hR
  refine ⟨δ, hδ_pos, fun ε hε_pos hε_lt => ?_⟩
  have hε0 : 0 < ε := hε_pos
  have hε_ltδ : ε < δ := by
    have : |ε| < δ := by simpa [Real.dist_eq] using hε_lt
    rwa [abs_of_pos hε0] at this
  have hεR : ε < R := hε_ltδ.trans_le (min_le_right _ _)
  have hlo : uR x₀ ≤ pvMoll (n := n) ε uR x₀ :=
    le_mollify_of_isKSubharmonicOn hk1 hkN hΩ hu hε0 hεR hball_sub huR hbdd
  have hhi : pvMoll (n := n) ε uR x₀ ≤ uR x₀ + η / 2 := by
    let uInd : E → ℝ := (ball x₀ R).indicator uR
    have huR_usc : UpperSemicontinuousOn uR (ball x₀ R) :=
      upperSemicontinuousOn_of_eq_coe hΩ hu hball_sub huR
    have hrm_int : Integrable (radMollifier (n := n) ε) volume :=
      (contDiff_radMollifier ε).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_radMollifier hε0)
    have hint_lhs : Integrable (fun y : E => radMollifier (n := n) ε y * uInd (x₀ - y)) := by
      have hmeas : Measurable (fun y : E => radMollifier (n := n) ε y * uInd (x₀ - y)) :=
        (contDiff_radMollifier ε).continuous.measurable.mul
          ((measurable_indicator_of_upperSemicontinuousOn isOpen_ball huR_usc).comp
            (continuous_const.sub continuous_id).measurable)
      refine (hrm_int.const_mul (max M 0)).mono' hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_mul, Real.norm_of_nonneg (radMollifier_nonneg hε0 y), Real.norm_eq_abs]
      have hu_le : |uInd (x₀ - y)| ≤ max M 0 := by
        dsimp only [uInd]
        by_cases hm : x₀ - y ∈ ball x₀ R
        · rw [indicator_of_mem hm]; exact (hbdd _ hm).trans (le_max_left M 0)
        · rw [indicator_of_notMem hm, abs_zero]; exact le_max_right M 0
      nlinarith [radMollifier_nonneg hε0 y]
    rw [mollify_congr_closedBall hε0 (g := uInd) fun y hy =>
        (indicator_of_mem (closedBall_subset_ball hεR hy) uR).symm, mollify_apply]
    calc ∫ y : E, radMollifier (n := n) ε y * uInd (x₀ - y)
        ≤ ∫ y : E, radMollifier (n := n) ε y * (uR x₀ + η / 2) := by
            refine integral_mono hint_lhs (hrm_int.mul_const _) fun y => ?_
            dsimp only
            by_cases hy : ‖y‖ < ε
            · have hy_ball : x₀ - y ∈ ball x₀ R := by
                rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
                exact hy.trans hεR
              have hy_δ₁ : x₀ - y ∈ ball x₀ δ₁ := by
                rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
                exact hy.trans (hε_ltδ.trans_le (min_le_left _ _))
              have hlt : uR (x₀ - y) < uR x₀ + η / 2 := by
                have hlt_e : u (x₀ - y) < ((uR x₀ + η / 2 : ℝ) : EReal) := hδ₁_lt hy_δ₁
                rwa [huR (x₀ - y) hy_ball, EReal.coe_lt_coe_iff] at hlt_e
              dsimp only [uInd]
              rw [indicator_of_mem hy_ball]
              exact mul_le_mul_of_nonneg_left hlt.le (radMollifier_nonneg hε0 y)
            · rw [radMollifier_eq_zero_of_le_norm hε0 (not_lt.mp hy), zero_mul, zero_mul]
      _ = uR x₀ + η / 2 := by rw [integral_mul_const, integral_radMollifier hε0, one_mul]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end KHessianRegularize

end TauCeti.PDE
