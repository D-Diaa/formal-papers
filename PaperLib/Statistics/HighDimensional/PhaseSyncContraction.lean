module

public import PaperLib.Optimization.FirstOrder.LeaveOneOut
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Phase Synchronization Contraction, Leave-One-Out Induction, and SDP Tightness

This module establishes the sharp phase-aligned contraction of the generalized power method (GPM)
on the incoherence-regularized complex unit torus basin, proves finite-horizon leave-one-out
induction together with tiny-ball trapping and Cauchy convergence to an exact GPM fixed point, and
derives the dual-certificate semidefinite program (SDP) tightness and uniqueness theorem.

## Main results

- `PaperLib.Optimization.phaseSyncDist_gpmStep_contraction`: sharp phase-aligned GPM contraction
  bound `phaseSyncDist (gpmStep C x) (gpmStep C y) ≤ (13 * ‖W‖ / n) * phaseSyncDist x y`.
- `PaperLib.Optimization.phaseSyncDist_gpmStep_z_s_le`: one-step error bound
  `phaseSyncDist (gpmStep C x) z_s ≤ 6 * ‖W‖ / √n` from the incoherence basin.
- `PaperLib.Optimization.gpm_loo_induction_and_fixedPoint`: finite-horizon leave-one-out induction,
  tiny-ball trapping, exact GPM fixed-point existence, and geometric convergence for all `t : ℕ`.
- `PaperLib.Optimization.sdp_unique_of_gpm_fixedPoint_in_basin`: dual-certificate SDP tightness and
  uniqueness characterization `U = z_hat z_hat^*` for any GPM fixed point `z_hat` in the basin.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix.Norms.L2Operator Matrix
open Filter Metric Optimization Set Topology

namespace PaperLib.Optimization

/-! ### Private Helpers for Torus Geometry and Matrix Operations -/

private lemma phaseSyncDist_smul_left {n : ℕ} {w : ℂ} (hw : ‖w‖ = 1)
    (u v : EuclideanSpace ℂ (Fin n)) : phaseSyncDist (w • u) v = phaseSyncDist u v := by
  have hle : ∀ {c : ℂ}, ‖c‖ = 1 → ∀ x y : EuclideanSpace ℂ (Fin n),
      phaseSyncDist (c • x) y ≤ phaseSyncDist x y := by
    intro c hc x y
    obtain ⟨α, -, hα⟩ := exists_norm_sub_exp_smul_eq_phaseSyncDist x y
    let e : ℂ := Complex.exp ((α : ℂ) * Complex.I)
    have hce : ‖c * e‖ = 1 := by rw [norm_mul, hc, Complex.norm_exp_ofReal_mul_I, mul_one]
    calc phaseSyncDist (c • x) y ≤ ‖c • x - (c * e) • y‖ :=
          phaseSyncDist_le_norm_sub_smul _ _ hce
      _ = ‖c • (x - e • y)‖ := by rw [smul_sub, mul_smul]
      _ = phaseSyncDist x y := by rw [norm_smul, hc, one_mul, hα]
  have hw_inv : ‖w⁻¹‖ = 1 := by rw [norm_inv, hw, inv_one]
  have hne : w ≠ 0 := fun h ↦ by simp [h] at hw
  refine le_antisymm (hle hw u v) ?_
  have h := hle hw_inv (w • u) v
  rwa [inv_smul_smul₀ hne] at h

private lemma phaseSyncDist_smul_right {n : ℕ} {w : ℂ} (hw : ‖w‖ = 1)
    (u v : EuclideanSpace ℂ (Fin n)) : phaseSyncDist u (w • v) = phaseSyncDist u v := by
  rw [phaseSyncDist_symm, phaseSyncDist_smul_left hw, phaseSyncDist_symm]

private lemma phaseSyncDist_le_of_unit_smul {n : ℕ} {w₁ w₂ : ℂ} (hw₁ : ‖w₁‖ = 1) (hw₂ : ‖w₂‖ = 1)
    (p q : EuclideanSpace ℂ (Fin n)) : phaseSyncDist (w₁ • p) (w₂ • q) ≤ ‖p - q‖ := by
  rw [phaseSyncDist_smul_left hw₁, phaseSyncDist_smul_right hw₂]
  exact phaseSyncDist_le_norm_sub p q

private lemma continuous_phaseSyncDist_left {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    Continuous fun x : EuclideanSpace ℂ (Fin n) ↦ phaseSyncDist x v := by
  refine Metric.continuous_iff.2 fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]; rw [dist_eq_norm] at hy
  have h1 := phaseSyncDist_triangle y x v
  have h2 := phaseSyncDist_triangle x y v
  have h3 := phaseSyncDist_le_norm_sub y x
  have h4 : phaseSyncDist x y ≤ ‖y - x‖ := by
    rw [← norm_sub_rev]; exact phaseSyncDist_le_norm_sub x y
  constructor <;> linarith

private lemma vecMulVec_mulVec_eq_inner_smul {n : ℕ} (z_s z : EuclideanSpace ℂ (Fin n)) :
    WithLp.toLp 2 (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) *ᵥ z.ofLp) =
      ⟪z_s, z⟫_ℂ • z_s := by
  ext k
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, PiLp.inner_apply,
    PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, Complex.star_def, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

private lemma norm_inner_ge_of_phaseSyncDist_le {n : ℕ}
    {z_s z : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    (hz : z ∈ complexUnitTorus n)
    (hdist : phaseSyncDist z z_s ≤ (1 / 4 : ℝ) * Real.sqrt n) :
    (31 / 32 : ℝ) * (n : ℝ) ≤ ‖⟪z_s, z⟫_ℂ‖ := by
  obtain ⟨α, -, hα⟩ := exists_norm_sub_exp_smul_eq_phaseSyncDist z z_s
  let u : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  have hsq : ‖z - u • z_s‖ ^ 2 ≤ (1 / 16 : ℝ) * (n : ℝ) := by
    calc ‖z - u • z_s‖ ^ 2 ≤ ((1 / 4 : ℝ) * Real.sqrt n) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hα.le.trans hdist) 2
      _ = (1 / 16 : ℝ) * (Real.sqrt n) ^ 2 := by ring
      _ = (1 / 16 : ℝ) * (n : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  have hexp : ‖z - u • z_s‖ ^ 2 =
      ‖z‖ ^ 2 - 2 * RCLike.re ⟪z, u • z_s⟫_ℂ + ‖u • z_s‖ ^ 2 := norm_sub_sq (𝕜 := ℂ) z (u • z_s)
  have hz_sq : ‖z‖ ^ 2 = (n : ℝ) := norm_sq_eq_of_mem_unitTorus hz
  have huzs_sq : ‖u • z_s‖ ^ 2 = (n : ℝ) :=
    norm_sq_eq_of_mem_unitTorus (smul_mem_unitTorus hu hz_s)
  have hre : (31 / 32 : ℝ) * (n : ℝ) ≤ (⟪z, u • z_s⟫_ℂ).re := by
    change (31 / 32 : ℝ) * (n : ℝ) ≤ RCLike.re ⟪z, u • z_s⟫_ℂ; linarith
  calc (31 / 32 : ℝ) * (n : ℝ) ≤ (⟪z, u • z_s⟫_ℂ).re := hre
    _ ≤ ‖⟪z, u • z_s⟫_ℂ‖ := Complex.re_le_norm _
    _ = ‖⟪z_s, z⟫_ℂ‖ := by rw [inner_smul_right, norm_mul, hu, one_mul, norm_inner_symm]

private lemma norm_proj_sub_proj_le_two_div {a b : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : r < ‖a‖) (hb : r < ‖b‖) :
    ‖((‖a‖⁻¹ : ℝ) : ℂ) * a - ((‖b‖⁻¹ : ℝ) : ℂ) * b‖ ≤ (2 / r) * ‖a - b‖ := by
  have ha0 : 0 < ‖a‖ := lt_trans hr ha
  have hb0 : 0 < ‖b‖ := lt_trans hr hb
  let ua : ℂ := ((‖a‖⁻¹ : ℝ) : ℂ) * a
  let ub : ℂ := ((‖b‖⁻¹ : ℝ) : ℂ) * b
  have hub : ‖ub‖ = 1 := by simp [ub, inv_mul_cancel₀ hb0.ne']
  have ha_eq : (‖a‖ : ℂ) * ua = a := by
    simp only [ua, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha0.ne',
      Complex.ofReal_one, one_mul]
  have hb_eq : (‖b‖ : ℂ) * ub = b := by
    simp only [ub, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hb0.ne',
      Complex.ofReal_one, one_mul]
  have hsub : (‖a‖ : ℂ) * (ua - ub) = (a - b) - (((‖a‖ - ‖b‖ : ℝ) : ℂ) * ub) := by
    calc (‖a‖ : ℂ) * (ua - ub) = (‖a‖ : ℂ) * ua - (‖b‖ : ℂ) * ub -
          (((‖a‖ - ‖b‖ : ℝ) : ℂ) * ub) := by push_cast; ring
      _ = (a - b) - (((‖a‖ - ‖b‖ : ℝ) : ℂ) * ub) := by rw [ha_eq, hb_eq]
  have h1 : ‖a‖ * ‖ua - ub‖ = ‖(‖a‖ : ℂ) * (ua - ub)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have h2 : ‖(((‖a‖ - ‖b‖ : ℝ) : ℂ) * ub)‖ ≤ ‖a - b‖ := by
    rw [norm_mul, hub, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_norm_sub_norm_le a b
  have h3 : r * ‖ua - ub‖ ≤ 2 * ‖a - b‖ := by
    calc r * ‖ua - ub‖ ≤ ‖a‖ * ‖ua - ub‖ := mul_le_mul_of_nonneg_right ha.le (norm_nonneg _)
      _ = ‖(a - b) - (((‖a‖ - ‖b‖ : ℝ) : ℂ) * ub)‖ := by rw [h1, hsub]
      _ ≤ ‖a - b‖ + ‖(((‖a‖ - ‖b‖ : ℝ) : ℂ) * ub)‖ := norm_sub_le _ _
      _ ≤ 2 * ‖a - b‖ := by linarith
  rw [show (2 / r) * ‖a - b‖ = (2 * ‖a - b‖) / r by ring]
  exact (le_div_iff₀ hr).2 (by linarith)

private lemma norm_torusProj_sub_le {n : ℕ} {r : ℝ} (hr : 0 < r)
    {a b : EuclideanSpace ℂ (Fin n)}
    (ha : ∀ k : Fin n, r < ‖a k‖) (hb : ∀ k : Fin n, r < ‖b k‖) :
    ‖torusProj a - torusProj b‖ ≤ (2 / r) * ‖a - b‖ := by
  have hcoord (k : Fin n) : ‖(torusProj a - torusProj b) k‖ ≤ (2 / r) * ‖(a - b) k‖ := by
    have hna : a k ≠ 0 := norm_pos_iff.1 (lt_trans hr (ha k))
    have hnb : b k ≠ 0 := norm_pos_iff.1 (lt_trans hr (hb k))
    change ‖torusProj a k - torusProj b k‖ ≤ _
    rw [torusProj_apply, torusProj_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hna),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnb)]
    exact norm_proj_sub_proj_le_two_div hr (ha k) (hb k)
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  have hsum : ∑ k : Fin n, ‖(torusProj a - torusProj b) k‖ ^ 2 ≤ ((2 / r) * ‖a - b‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hcoord k) 2
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))

private lemma gpmStep_eq_unit_smul_torusProj_pert {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ}
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ complexUnitTorus n)
    (hz_dist : phaseSyncDist z z_s ≤ (1 / 4 : ℝ) * Real.sqrt n)
    (hz_inc : ∀ k : Fin n, ‖(W *ᵥ z.ofLp) k‖ ≤ (1 / 4 : ℝ) * (n : ℝ)) :
    let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
    let s := ⟪z_s, z⟫_ℂ
    let a := z_s + s⁻¹ • WithLp.toLp 2 (W *ᵥ z.ofLp)
    (3 / 4 : ℝ) * (n : ℝ) ≤ ‖s‖ ∧ (∀ k : Fin n, (1 / 2 : ℝ) < ‖a k‖) ∧
      ∃ u : ℂ, ‖u‖ = 1 ∧ gpmStep C z = u • torusProj a := by
  intro C s a
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hs_lb : (3 / 4 : ℝ) * (n : ℝ) ≤ ‖s‖ := by
    linarith [norm_inner_ge_of_phaseSyncDist_le hz_s hz hz_dist]
  have hs_pos : 0 < ‖s‖ := by linarith
  have hs_ne : s ≠ 0 := norm_pos_iff.1 hs_pos
  have ha_lb : ∀ k : Fin n, (1 / 2 : ℝ) < ‖a k‖ := by
    intro k
    have hdiv : ‖s⁻¹ * (W *ᵥ z.ofLp) k‖ ≤ 1 / 3 := by
      rw [norm_mul, norm_inv, inv_mul_eq_div]
      refine (div_le_div₀ (by positivity) (hz_inc k) (by positivity) hs_lb).trans_eq ?_
      field_simp
    have htri := norm_sub_le (a k) (s⁻¹ * (W *ᵥ z.ofLp) k)
    have hsub : a k - s⁻¹ * (W *ᵥ z.ofLp) k = z_s k := by
      change (z_s k + s⁻¹ * (W *ᵥ z.ofLp) k) - s⁻¹ * (W *ᵥ z.ofLp) k = z_s k; ring
    rw [hsub, hz_s k] at htri; linarith
  let u : ℂ := ((‖s‖⁻¹ : ℝ) : ℂ) * s
  have hu : ‖u‖ = 1 := by simp [u, inv_mul_cancel₀ hs_pos.ne']
  refine ⟨hs_lb, ha_lb, u, hu, ?_⟩
  have hCz : WithLp.toLp 2 (C *ᵥ z.ofLp) = s • a := by
    have hsplit : WithLp.toLp 2 (C *ᵥ z.ofLp) =
        WithLp.toLp 2 (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) *ᵥ z.ofLp) +
          WithLp.toLp 2 (W *ᵥ z.ofLp) := by ext k; simp [C, Matrix.add_mulVec]
    rw [hsplit, vecMulVec_mulVec_eq_inner_smul]
    simp only [a, smul_add, smul_inv_smul₀ hs_ne]; rfl
  have hs_eq : s • a = u • ((‖s‖ : ℝ) • a) := by
    ext k; simp only [PiLp.smul_apply, smul_eq_mul, Complex.real_smul, u]
    have hmul : ((‖s‖⁻¹ : ℝ) : ℂ) * s * (‖s‖ : ℂ) = s := by
      rw [mul_right_comm, ← Complex.ofReal_mul, inv_mul_cancel₀ hs_pos.ne',
        Complex.ofReal_one, one_mul]
    rw [← mul_assoc, hmul]
  have hne_scaled : ∀ k : Fin n, ((‖s‖ : ℝ) • a) k ≠ 0 := fun k ↦ by
    change (‖s‖ : ℝ) • a k ≠ 0; rw [Complex.real_smul]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hs_pos.ne')
      (norm_pos_iff.1 (lt_trans (by norm_num) (ha_lb k)))
  rw [gpmStep_def, hCz, hs_eq, torusProj_phase_equiv hu hne_scaled, torusProj_smul_pos hs_pos]

private lemma norm_col_le_opNorm {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    ‖WithLp.toLp 2 (fun l : Fin n ↦ W l k)‖ ≤ ‖W‖ := by
  let ek : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single k (1 : ℂ)
  have hek : ‖ek‖ = 1 := by simp [ek, PiLp.norm_single]
  have hcol : WithLp.toLp 2 (fun l : Fin n ↦ W l k) = WithLp.toLp 2 (W *ᵥ ek.ofLp) := by
    ext l; simp only [Matrix.mulVec, dotProduct, ek, PiLp.single_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hcol]; simpa [hek] using W.l2_opNorm_mulVec ek

private lemma mulVec_apply_eq_inner_col {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W.IsHermitian) (k : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    (W *ᵥ z.ofLp) k = ⟪WithLp.toLp 2 (fun l : Fin n ↦ W l k), z⟫_ℂ := by
  simp only [Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [← hW.apply k l, mul_comm, Complex.star_def]

private lemma norm_mulVec_apply_le_of_phaseSyncDist {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) (k : Fin n)
    (x y : EuclideanSpace ℂ (Fin n)) :
    ‖(W *ᵥ x.ofLp) k‖ ≤ ‖(W *ᵥ y.ofLp) k‖ + ‖W‖ * phaseSyncDist x y := by
  obtain ⟨α, -, hα⟩ := exists_norm_sub_exp_smul_eq_phaseSyncDist x y
  let u : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  let wk : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun l : Fin n ↦ W l k
  have hsplit : ⟪wk, x⟫_ℂ = ⟪wk, x - u • y⟫_ℂ + u * ⟪wk, y⟫_ℂ := by
    rw [← inner_smul_right, ← inner_add_right, sub_add_cancel]
  rw [mulVec_apply_eq_inner_col hW k x, mulVec_apply_eq_inner_col hW k y, hsplit]
  calc ‖⟪wk, x - u • y⟫_ℂ + u * ⟪wk, y⟫_ℂ‖
        ≤ ‖⟪wk, x - u • y⟫_ℂ‖ + ‖u * ⟪wk, y⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖wk‖ * ‖x - u • y‖ + ‖⟪wk, y⟫_ℂ‖ := by
        rw [norm_mul, hu, one_mul]
        exact add_le_add (norm_inner_le_norm wk (x - u • y)) le_rfl
    _ ≤ ‖W‖ * phaseSyncDist x y + ‖⟪wk, y⟫_ℂ‖ := by
        rw [hα]
        exact add_le_add (mul_le_mul_of_nonneg_right (norm_col_le_opNorm W k)
          (phaseSyncDist_nonneg x y)) le_rfl
    _ = ‖⟪wk, y⟫_ℂ‖ + ‖W‖ * phaseSyncDist x y := add_comm _ _

private lemma norm_C_mulVec_ge {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ}
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ complexUnitTorus n)
    (hz_dist : phaseSyncDist z z_s ≤ (1 / 4 : ℝ) * Real.sqrt n)
    (hz_inc : ∀ k : Fin n, ‖(W *ᵥ z.ofLp) k‖ ≤ (1 / 4 : ℝ) * (n : ℝ)) (k : Fin n) :
    (23 / 32 : ℝ) * (n : ℝ) ≤
      ‖((Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) *ᵥ z.ofLp) k‖ := by
  have hs := norm_inner_ge_of_phaseSyncDist_le hz_s hz hz_dist
  have hdecomp : ((Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) *ᵥ z.ofLp) k -
      (W *ᵥ z.ofLp) k = ⟪z_s, z⟫_ℂ * z_s k := by
    have h1 := congr_arg (fun v : EuclideanSpace ℂ (Fin n) ↦ v k)
      (vecMulVec_mulVec_eq_inner_smul z_s z)
    change (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) *ᵥ z.ofLp) k = ⟪z_s, z⟫_ℂ * z_s k at h1
    rw [Matrix.add_mulVec, Pi.add_apply, h1]; ring
  have htri := norm_sub_le
    (((Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) *ᵥ z.ofLp) k) ((W *ᵥ z.ofLp) k)
  rw [hdecomp, norm_mul, hz_s k, mul_one] at htri
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  linarith [hz_inc k]

/-! ### Sharp GPM Contraction and One-Step Error Bound -/

/-- Sharp phase-aligned GPM contraction on the incoherence-regularized complex unit torus basin. -/
theorem phaseSyncDist_gpmStep_contraction {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    (W : Matrix (Fin n) (Fin n) ℂ)
    {x y : EuclideanSpace ℂ (Fin n)}
    (hx_torus : x ∈ complexUnitTorus n) (hy_torus : y ∈ complexUnitTorus n)
    (hx_dist : phaseSyncDist x z_s ≤ (1 / 4 : ℝ) * Real.sqrt n)
    (hy_dist : phaseSyncDist y z_s ≤ (1 / 4 : ℝ) * Real.sqrt n)
    (hx_inc : ∀ k : Fin n, ‖(W *ᵥ x.ofLp) k‖ ≤ (1 / 4 : ℝ) * (n : ℝ))
    (hy_inc : ∀ k : Fin n, ‖(W *ᵥ y.ofLp) k‖ ≤ (1 / 4 : ℝ) * (n : ℝ)) :
    let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
    phaseSyncDist (gpmStep C x) (gpmStep C y) ≤
      (13 * ‖W‖ / (n : ℝ)) * phaseSyncDist x y := by
  intro C
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨α, -, hα⟩ := exists_norm_sub_exp_smul_eq_phaseSyncDist x y
  let u : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  let y' : EuclideanSpace ℂ (Fin n) := u • y
  have hy'_torus : y' ∈ complexUnitTorus n := smul_mem_unitTorus hu hy_torus
  have hy'_dist : phaseSyncDist y' z_s ≤ (1 / 4 : ℝ) * Real.sqrt n := by
    rwa [phaseSyncDist_smul_left hu]
  have hy'_inc : ∀ k : Fin n, ‖(W *ᵥ y'.ofLp) k‖ ≤ (1 / 4 : ℝ) * (n : ℝ) := fun k ↦ by
    have hmul : (W *ᵥ y'.ofLp) k = u * (W *ᵥ y.ofLp) k := by simp [y', Matrix.mulVec_smul]
    rw [hmul, norm_mul, hu, one_mul]; exact hy_inc k
  have hCy_ne : ∀ k : Fin n, (C *ᵥ y.ofLp) k ≠ 0 := fun k ↦
    norm_pos_iff.1 (lt_of_lt_of_le (by positivity)
      (norm_C_mulVec_ge hn hz_s hy_torus hy_dist hy_inc k))
  have hrot : gpmStep C y' = u • gpmStep C y := by
    rw [gpmStep_def, gpmStep_def, ← torusProj_phase_equiv hu hCy_ne]
    congr 1; ext k; simp [y', Matrix.mulVec_smul]
  obtain ⟨hsx_lb, hax_lb, ux, hux, hgx⟩ :=
    gpmStep_eq_unit_smul_torusProj_pert hn hz_s hx_torus hx_dist hx_inc
  obtain ⟨hsy_lb, hay_lb, uy, huy, hgy'⟩ :=
    gpmStep_eq_unit_smul_torusProj_pert hn hz_s hy'_torus hy'_dist hy'_inc
  let sx : ℂ := ⟪z_s, x⟫_ℂ
  let sy : ℂ := ⟪z_s, y'⟫_ℂ
  let ax : EuclideanSpace ℂ (Fin n) := z_s + sx⁻¹ • WithLp.toLp 2 (W *ᵥ x.ofLp)
  let ay : EuclideanSpace ℂ (Fin n) := z_s + sy⁻¹ • WithLp.toLp 2 (W *ᵥ y'.ofLp)
  have hdist_le : phaseSyncDist (gpmStep C x) (gpmStep C y) ≤ 4 * ‖ax - ay‖ := by
    rw [show phaseSyncDist (gpmStep C x) (gpmStep C y) =
      phaseSyncDist (gpmStep C x) (gpmStep C y') by rw [hrot, phaseSyncDist_smul_right hu],
      hgx, hgy']
    calc phaseSyncDist (ux • torusProj ax) (uy • torusProj ay)
          ≤ ‖torusProj ax - torusProj ay‖ := phaseSyncDist_le_of_unit_smul hux huy _ _
      _ ≤ (2 / (1 / 2 : ℝ)) * ‖ax - ay‖ := norm_torusProj_sub_le (by norm_num) hax_lb hay_lb
      _ = 4 * ‖ax - ay‖ := by norm_num
  have hsx_ne : sx ≠ 0 := norm_pos_iff.1 (by linarith)
  have hsy_ne : sy ≠ 0 := norm_pos_iff.1 (by linarith)
  have hdiff : ax - ay = sx⁻¹ • WithLp.toLp 2 (W *ᵥ (x - y').ofLp) +
      ((⟪z_s, y' - x⟫_ℂ) / (sx * sy)) • WithLp.toLp 2 (W *ᵥ y'.ofLp) := by
    have hinv : sx⁻¹ - sy⁻¹ = ⟪z_s, y' - x⟫_ℂ / (sx * sy) := by
      rw [← show sy - sx = ⟪z_s, y' - x⟫_ℂ by simp [sx, sy, inner_sub_right]]
      field_simp [hsx_ne, hsy_ne]
    ext k
    simp only [ax, ay, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hk : (z_s k + sx⁻¹ * (W *ᵥ x.ofLp) k) - (z_s k + sy⁻¹ * (W *ᵥ y'.ofLp) k) =
        sx⁻¹ * ((W *ᵥ x.ofLp) k - (W *ᵥ y'.ofLp) k) + (sx⁻¹ - sy⁻¹) * (W *ᵥ y'.ofLp) k := by ring
    have hsub_mv : (W *ᵥ x.ofLp) k - (W *ᵥ y'.ofLp) k = (W *ᵥ (x - y').ofLp) k :=
      (congr_fun (Matrix.mulVec_sub W x.ofLp y'.ofLp) k).symm
    rw [hk, hinv, hsub_mv]
  have hterm1 : ‖sx⁻¹ • WithLp.toLp 2 (W *ᵥ (x - y').ofLp)‖ ≤
      (4 / 3 : ℝ) * (‖W‖ / (n : ℝ)) * ‖x - y'‖ := by
    rw [norm_smul, norm_inv]
    have hinv_le : ‖sx‖⁻¹ ≤ 4 / (3 * (n : ℝ)) := by
      rw [inv_eq_one_div]
      calc 1 / ‖sx‖ ≤ 1 / ((3 / 4 : ℝ) * n) := one_div_le_one_div_of_le (by positivity) hsx_lb
        _ = 4 / (3 * (n : ℝ)) := by field_simp
    calc ‖sx‖⁻¹ * ‖WithLp.toLp 2 (W *ᵥ (x - y').ofLp)‖
          ≤ (4 / (3 * (n : ℝ))) * (‖W‖ * ‖x - y'‖) :=
            mul_le_mul hinv_le (W.l2_opNorm_mulVec (x - y')) (norm_nonneg _) (by positivity)
      _ = (4 / 3 : ℝ) * (‖W‖ / (n : ℝ)) * ‖x - y'‖ := by ring
  have hterm2 : ‖((⟪z_s, y' - x⟫_ℂ) / (sx * sy)) • WithLp.toLp 2 (W *ᵥ y'.ofLp)‖ ≤
      (16 / 9 : ℝ) * (‖W‖ / (n : ℝ)) * ‖x - y'‖ := by
    rw [norm_smul, norm_div, norm_mul]
    have hnum : ‖⟪z_s, y' - x⟫_ℂ‖ ≤ Real.sqrt n * ‖x - y'‖ := by
      calc ‖⟪z_s, y' - x⟫_ℂ‖ ≤ ‖z_s‖ * ‖y' - x‖ := norm_inner_le_norm _ _
        _ = Real.sqrt n * ‖x - y'‖ := by rw [norm_eq_sqrt_of_mem_unitTorus hz_s, norm_sub_rev]
    have hfrac : ‖⟪z_s, y' - x⟫_ℂ‖ / (‖sx‖ * ‖sy‖) ≤
        (Real.sqrt n * ‖x - y'‖) / ((9 / 16 : ℝ) * (n : ℝ) ^ 2) :=
      div_le_div₀ (by positivity) hnum (by positivity) (by nlinarith)
    have hWy' : ‖WithLp.toLp 2 (W *ᵥ y'.ofLp)‖ ≤ ‖W‖ * Real.sqrt n := by
      calc ‖WithLp.toLp 2 (W *ᵥ y'.ofLp)‖ ≤ ‖W‖ * ‖y'‖ := W.l2_opNorm_mulVec y'
        _ = ‖W‖ * Real.sqrt n := by rw [norm_eq_sqrt_of_mem_unitTorus hy'_torus]
    calc (‖⟪z_s, y' - x⟫_ℂ‖ / (‖sx‖ * ‖sy‖)) * ‖WithLp.toLp 2 (W *ᵥ y'.ofLp)‖
          ≤ ((Real.sqrt n * ‖x - y'‖) / ((9 / 16 : ℝ) * (n : ℝ) ^ 2)) * (‖W‖ * Real.sqrt n) :=
            mul_le_mul hfrac hWy' (norm_nonneg _) (by positivity)
      _ = (16 / 9 : ℝ) * (‖W‖ / (n : ℝ)) * ‖x - y'‖ := by
            have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
            have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
            calc ((Real.sqrt n * ‖x - y'‖) / ((9 / 16 : ℝ) * (n : ℝ) ^ 2)) * (‖W‖ * Real.sqrt n)
                  = (Real.sqrt n * Real.sqrt n) * ‖W‖ * ‖x - y'‖ / ((9 / 16 : ℝ) * (n : ℝ) ^ 2) :=
                    by ring
              _ = (n : ℝ) * ‖W‖ * ‖x - y'‖ / ((9 / 16 : ℝ) * (n : ℝ) ^ 2) := by rw [hsq]
              _ = (16 / 9 : ℝ) * (‖W‖ / (n : ℝ)) * ‖x - y'‖ := by field_simp
  have hax_ay : ‖ax - ay‖ ≤ (28 / 9 : ℝ) * (‖W‖ / (n : ℝ)) * phaseSyncDist x y := by
    rw [hdiff]
    calc ‖sx⁻¹ • WithLp.toLp 2 (W *ᵥ (x - y').ofLp) +
            ((⟪z_s, y' - x⟫_ℂ) / (sx * sy)) • WithLp.toLp 2 (W *ᵥ y'.ofLp)‖
          ≤ (4 / 3 : ℝ) * (‖W‖ / (n : ℝ)) * ‖x - y'‖ +
              (16 / 9 : ℝ) * (‖W‖ / (n : ℝ)) * ‖x - y'‖ :=
            (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
      _ = (28 / 9 : ℝ) * (‖W‖ / (n : ℝ)) * phaseSyncDist x y := by rw [hα]; ring
  have hnn : 0 ≤ (‖W‖ / (n : ℝ)) * phaseSyncDist x y :=
    mul_nonneg (div_nonneg (norm_nonneg W) hn_pos.le) (phaseSyncDist_nonneg x y)
  calc phaseSyncDist (gpmStep C x) (gpmStep C y) ≤ 4 * ‖ax - ay‖ := hdist_le
    _ ≤ (112 / 9 : ℝ) * ((‖W‖ / (n : ℝ)) * phaseSyncDist x y) := by linarith
    _ ≤ 13 * ((‖W‖ / (n : ℝ)) * phaseSyncDist x y) := mul_le_mul_of_nonneg_right (by norm_num) hnn
    _ = (13 * ‖W‖ / (n : ℝ)) * phaseSyncDist x y := by ring

/-- One-step distance bound to the planted signal `z_s` after a GPM step from the basin. -/
theorem phaseSyncDist_gpmStep_z_s_le {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    (W : Matrix (Fin n) (Fin n) ℂ)
    {x : EuclideanSpace ℂ (Fin n)} (hx_torus : x ∈ complexUnitTorus n)
    (hx_dist : phaseSyncDist x z_s ≤ (1 / 4 : ℝ) * Real.sqrt n)
    (hx_inc : ∀ k : Fin n, ‖(W *ᵥ x.ofLp) k‖ ≤ (1 / 4 : ℝ) * (n : ℝ)) :
    let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
    phaseSyncDist (gpmStep C x) z_s ≤ 6 * ‖W‖ / Real.sqrt n := by
  intro C
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  obtain ⟨hs_lb, ha_lb, u, hu, hgx⟩ :=
    gpmStep_eq_unit_smul_torusProj_pert hn hz_s hx_torus hx_dist hx_inc
  let s : ℂ := ⟪z_s, x⟫_ℂ
  let a : EuclideanSpace ℂ (Fin n) := z_s + s⁻¹ • WithLp.toLp 2 (W *ᵥ x.ofLp)
  have hzs_lb : ∀ k : Fin n, (1 / 2 : ℝ) < ‖z_s k‖ := fun k ↦ by rw [hz_s k]; norm_num
  have h1 : phaseSyncDist (gpmStep C x) z_s ≤ 4 * ‖a - z_s‖ := by
    rw [hgx]
    have hzs_eq : z_s = (1 : ℂ) • torusProj z_s := by
      rw [one_smul, torusProj_eq_self_of_mem_unitTorus hz_s]
    calc phaseSyncDist (u • torusProj a) z_s
          = phaseSyncDist (u • torusProj a) ((1 : ℂ) • torusProj z_s) := by rw [← hzs_eq]
      _ ≤ ‖torusProj a - torusProj z_s‖ := phaseSyncDist_le_of_unit_smul hu norm_one _ _
      _ ≤ (2 / (1 / 2 : ℝ)) * ‖a - z_s‖ := norm_torusProj_sub_le (by norm_num) ha_lb hzs_lb
      _ = 4 * ‖a - z_s‖ := by norm_num
  have hnorm_diff : ‖a - z_s‖ ≤ (4 / 3 : ℝ) * (‖W‖ / Real.sqrt n) := by
    rw [show a - z_s = s⁻¹ • WithLp.toLp 2 (W *ᵥ x.ofLp) by simp [a], norm_smul, norm_inv]
    have hinv : ‖s‖⁻¹ ≤ 4 / (3 * (n : ℝ)) := by
      rw [inv_eq_one_div]
      calc 1 / ‖s‖ ≤ 1 / ((3 / 4 : ℝ) * n) := one_div_le_one_div_of_le (by positivity) hs_lb
        _ = 4 / (3 * (n : ℝ)) := by field_simp
    have hWx : ‖WithLp.toLp 2 (W *ᵥ x.ofLp)‖ ≤ ‖W‖ * Real.sqrt n := by
      calc ‖WithLp.toLp 2 (W *ᵥ x.ofLp)‖ ≤ ‖W‖ * ‖x‖ := W.l2_opNorm_mulVec x
        _ = ‖W‖ * Real.sqrt n := by rw [norm_eq_sqrt_of_mem_unitTorus hx_torus]
    calc ‖s‖⁻¹ * ‖WithLp.toLp 2 (W *ᵥ x.ofLp)‖
          ≤ (4 / (3 * (n : ℝ))) * (‖W‖ * Real.sqrt n) :=
            mul_le_mul hinv hWx (norm_nonneg _) (by positivity)
      _ = (4 / 3 : ℝ) * (‖W‖ / Real.sqrt n) := by
            have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
            have hne : Real.sqrt n ≠ 0 := hsq_pos.ne'
            calc (4 / (3 * (n : ℝ))) * (‖W‖ * Real.sqrt n)
                  = (4 / 3 : ℝ) * (‖W‖ * Real.sqrt n / (Real.sqrt n * Real.sqrt n)) := by
                      rw [hsq]; ring
              _ = (4 / 3 : ℝ) * (‖W‖ / Real.sqrt n) := by field_simp
  have hnn : 0 ≤ ‖W‖ / Real.sqrt n := div_nonneg (norm_nonneg W) hsq_pos.le
  calc phaseSyncDist (gpmStep C x) z_s ≤ 4 * ‖a - z_s‖ := h1
    _ ≤ (16 / 3 : ℝ) * (‖W‖ / Real.sqrt n) := by linarith
    _ ≤ 6 * (‖W‖ / Real.sqrt n) := mul_le_mul_of_nonneg_right (by norm_num) hnn
    _ = 6 * ‖W‖ / Real.sqrt n := by ring

/-! ### Finite-Horizon Leave-One-Out Induction and Exact Fixed Point -/

private lemma gpmIter_mem_unitTorus {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    {z₀ : EuclideanSpace ℂ (Fin n)} (hz₀ : z₀ ∈ complexUnitTorus n) (t : ℕ) :
    gpmIter C z₀ t ∈ complexUnitTorus n := by
  induction t with
  | zero => simpa [gpmIter_zero] using hz₀
  | succ t _ => rw [gpmIter_succ]; exact gpmStep_mem_unitTorus _ _

private lemma norm_zeroRowCol_mulVec_apply_le {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℂ) (k j : Fin n) {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ complexUnitTorus n) :
    ‖(zeroRowCol W k *ᵥ z.ofLp) j‖ ≤ ‖(W *ᵥ z.ofLp) j‖ + ‖W‖ := by
  by_cases hjk : j = k
  · subst hjk
    have h0 : (zeroRowCol W j *ᵥ z.ofLp) j = 0 := by
      simp only [Matrix.mulVec, dotProduct, zeroRowCol_apply]
      exact Finset.sum_eq_zero fun l _ ↦ by simp
    rw [h0, norm_zero]; exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  · have hdiff : (zeroRowCol W k *ᵥ z.ofLp) j = (W *ᵥ z.ofLp) j - W j k * z k := by
      simp only [Matrix.mulVec, dotProduct, zeroRowCol_apply]
      have hsub : (∑ l : Fin n, (if j = k ∨ l = k then 0 else W j l) * z l) -
          (∑ l : Fin n, W j l * z l) = -(W j k * z k) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
        · simp [hjk]
        · intro l _ hlk; simp [hjk, hlk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      linear_combination hsub
    have hWjk : ‖W j k‖ ≤ ‖W‖ :=
      (PiLp.norm_apply_le (WithLp.toLp 2 fun l : Fin n ↦ W l k) j).trans (norm_col_le_opNorm W k)
    rw [hdiff]
    calc ‖(W *ᵥ z.ofLp) j - W j k * z k‖ ≤ ‖(W *ᵥ z.ofLp) j‖ + ‖W j k * z k‖ := norm_sub_le _ _
      _ = ‖(W *ᵥ z.ofLp) j‖ + ‖W j k‖ := by rw [norm_mul, hz k, mul_one]
      _ ≤ ‖(W *ᵥ z.ofLp) j‖ + ‖W‖ := add_le_add le_rfl hWjk

private lemma phaseSyncDist_gpmStep_zeroRowCol_le_of_basin {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) (k : Fin n)
    {y : EuclideanSpace ℂ (Fin n)} (hy : y ∈ complexUnitTorus n)
    (hy_dist : phaseSyncDist y z_s ≤ (1 / 4 : ℝ) * Real.sqrt n)
    (hy_inc : ∀ j : Fin n, ‖(W *ᵥ y.ofLp) j‖ ≤ (1 / 4 : ℝ) * (n : ℝ))
    (hy_inc_k : ∀ j : Fin n, ‖(zeroRowCol W k *ᵥ y.ofLp) j‖ ≤ (1 / 4 : ℝ) * (n : ℝ)) :
    let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
    let Ck := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + zeroRowCol W k
    phaseSyncDist (gpmStep C y) (gpmStep Ck y) ≤
      (4 / (n : ℝ)) * (‖(W *ᵥ y.ofLp) k‖ + ‖W‖) := by
  intro C Ck
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hCy : ∀ j : Fin n, (n : ℝ) / 2 < ‖(WithLp.toLp 2 (C *ᵥ y.ofLp)) j‖ := fun j ↦
    lt_of_lt_of_le (by linarith) (norm_C_mulVec_ge hn hz_s hy hy_dist hy_inc j)
  have hCky : ∀ j : Fin n, (n : ℝ) / 2 < ‖(WithLp.toLp 2 (Ck *ᵥ y.ofLp)) j‖ := fun j ↦
    lt_of_lt_of_le (by linarith) (norm_C_mulVec_ge hn hz_s hy hy_dist hy_inc_k j)
  have hstep : ‖gpmStep C y - gpmStep Ck y‖ ≤
      (4 / (n : ℝ)) * ‖WithLp.toLp 2 ((W - zeroRowCol W k) *ᵥ y.ofLp)‖ := by
    rw [gpmStep_def, gpmStep_def]
    have h := norm_torusProj_sub_le (show (0 : ℝ) < (n : ℝ) / 2 by positivity) hCy hCky
    have hdiff : WithLp.toLp 2 (C *ᵥ y.ofLp) - WithLp.toLp 2 (Ck *ᵥ y.ofLp) =
        WithLp.toLp 2 ((W - zeroRowCol W k) *ᵥ y.ofLp) := by
      ext j; simp [C, Ck, Matrix.add_mulVec, Matrix.sub_mulVec]
    rwa [show (2 : ℝ) / ((n : ℝ) / 2) = 4 / (n : ℝ) by ring, hdiff] at h
  have hbd : ‖WithLp.toLp 2 ((W - zeroRowCol W k) *ᵥ y.ofLp)‖ ≤ ‖(W *ᵥ y.ofLp) k‖ + ‖W‖ := by
    calc ‖WithLp.toLp 2 ((W - zeroRowCol W k) *ᵥ y.ofLp)‖
          ≤ ‖⟪WithLp.toLp 2 (fun l : Fin n ↦ W l k), y⟫_ℂ‖ +
              ‖WithLp.toLp 2 (fun l : Fin n ↦ W l k)‖ * ‖y k‖ :=
            norm_sub_zeroRowCol_mulVec_le hW k y
      _ = ‖(W *ᵥ y.ofLp) k‖ + ‖WithLp.toLp 2 (fun l : Fin n ↦ W l k)‖ := by
          rw [mulVec_apply_eq_inner_col hW k y, hy k, mul_one]
      _ ≤ ‖(W *ᵥ y.ofLp) k‖ + ‖W‖ := add_le_add le_rfl (norm_col_le_opNorm W k)
  exact (phaseSyncDist_le_norm_sub _ _).trans
    (hstep.trans (mul_le_mul_of_nonneg_left hbd (by positivity)))

private lemma hermitian_quadForm_im_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (x : Fin n → ℂ) : (star x ⬝ᵥ (A *ᵥ x)).im = 0 := by
  have hstar : star (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x) := by
    calc star (star x ⬝ᵥ (A *ᵥ x))
          = (star (A *ᵥ x)) ⬝ᵥ (star (star x)) := by simp [dotProduct, star_sum, mul_comm]
      _ = (star x ᵥ* Aᴴ) ⬝ᵥ x := by rw [star_star, Matrix.star_mulVec]
      _ = star x ⬝ᵥ (Aᴴ *ᵥ x) := (Matrix.dotProduct_mulVec _ _ _).symm
      _ = star x ⬝ᵥ (A *ᵥ x) := by rw [hA.eq]
  have him : -(star x ⬝ᵥ (A *ᵥ x)).im = (star x ⬝ᵥ (A *ᵥ x)).im := by
    simpa [Complex.star_def] using congr_arg Complex.im hstar
  linarith

private lemma gpmStep_eq_self_of_phase_fixed_in_basin {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) (hW_op : ‖W‖ ≤ (n : ℝ) / 100)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ complexUnitTorus n)
    (hz_dist : phaseSyncDist z z_s ≤ (1 / 4 : ℝ) * Real.sqrt n)
    (hz_inc : ∀ k : Fin n, ‖(W *ᵥ z.ofLp) k‖ ≤ (1 / 4 : ℝ) * (n : ℝ))
    (hzero : phaseSyncDist (gpmStep (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) z) z = 0) :
    gpmStep (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) z = z := by
  let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨α, hrot⟩ := phaseSyncDist_eq_zero_iff.1 hzero
  let u : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  have hCz_pos : ∀ k : Fin n, 0 < ‖(C *ᵥ z.ofLp) k‖ := fun k ↦
    lt_of_lt_of_le (by positivity) (norm_C_mulVec_ge hn hz_s hz hz_dist hz_inc k)
  have hCz_eq : ∀ k : Fin n, (C *ᵥ z.ofLp) k = (‖(C *ᵥ z.ofLp) k‖ : ℂ) * (u * z k) := fun k ↦ by
    have hk := congr_arg (fun v : EuclideanSpace ℂ (Fin n) ↦ v k) hrot
    have hne : (C *ᵥ z.ofLp) k ≠ 0 := norm_pos_iff.1 (hCz_pos k)
    change gpmStep C z k = u * z k at hk
    rw [gpmStep_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hk
    calc (C *ᵥ z.ofLp) k
          = (‖(C *ᵥ z.ofLp) k‖ : ℂ) * (((‖(C *ᵥ z.ofLp) k‖⁻¹ : ℝ) : ℂ) * (C *ᵥ z.ofLp) k) := by
              rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (hCz_pos k).ne',
                Complex.ofReal_one, one_mul]
      _ = (‖(C *ᵥ z.ofLp) k‖ : ℂ) * (u * z k) := by rw [hk]
  let R : ℝ := ∑ k : Fin n, ‖(C *ᵥ z.ofLp) k‖
  have hR_pos : 0 < R :=
    Finset.sum_pos (fun k _ ↦ hCz_pos k) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hquad_uR : star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp) = u * (R : ℂ) := by
    simp only [dotProduct, Pi.star_apply, R, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_lhs => rw [hCz_eq k]
    have hzk : star (z k) * z k = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz k]; norm_num
    calc star (z k) * ((‖(C *ᵥ z.ofLp) k‖ : ℂ) * (u * z k))
          = u * (‖(C *ᵥ z.ofLp) k‖ : ℂ) * (star (z k) * z k) := by ring
      _ = u * (‖(C *ᵥ z.ofLp) k‖ : ℂ) := by rw [hzk, mul_one]
  have hC_herm : C.IsHermitian :=
    (by ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm] :
      (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp)).IsHermitian).add hW
  have him_zero : (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).im = 0 :=
    hermitian_quadForm_im_zero hC_herm z.ofLp
  have hre_pos : 0 < (star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp)).re := by
    have hrank : star z.ofLp ⬝ᵥ (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) *ᵥ z.ofLp) =
        ((‖⟪z_s, z⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : star z.ofLp ⬝ᵥ (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) *ᵥ z.ofLp) =
          ⟪z, ⟪z_s, z⟫_ℂ • z_s⟫_ℂ := by
        rw [← vecMulVec_mulVec_eq_inner_smul z_s z]
        simp only [dotProduct, Pi.star_apply, PiLp.inner_apply, RCLike.inner_apply,
          Complex.star_def]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [h1, inner_smul_right, ← inner_conj_symm z_s z, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.norm_conj]
    have hW_bd : ‖star z.ofLp ⬝ᵥ (W *ᵥ z.ofLp)‖ ≤ ‖W‖ * (n : ℝ) := by
      have heq : star z.ofLp ⬝ᵥ (W *ᵥ z.ofLp) = ⟪z, WithLp.toLp 2 (W *ᵥ z.ofLp)⟫_ℂ := by
        simp only [dotProduct, Pi.star_apply, PiLp.inner_apply, RCLike.inner_apply,
          Complex.star_def]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [heq]
      calc ‖⟪z, WithLp.toLp 2 (W *ᵥ z.ofLp)⟫_ℂ‖
            ≤ ‖z‖ * ‖WithLp.toLp 2 (W *ᵥ z.ofLp)‖ := norm_inner_le_norm _ _
        _ ≤ ‖z‖ * (‖W‖ * ‖z‖) := mul_le_mul_of_nonneg_left (W.l2_opNorm_mulVec z) (norm_nonneg _)
        _ = ‖W‖ * ‖z‖ ^ 2 := by ring
        _ = ‖W‖ * (n : ℝ) := by rw [norm_sq_eq_of_mem_unitTorus hz]
    have hW_re : -(‖W‖ * (n : ℝ)) ≤ (star z.ofLp ⬝ᵥ (W *ᵥ z.ofLp)).re := by
      linarith [(abs_le.1 ((Complex.abs_re_le_norm _).trans hW_bd)).1]
    have hs := norm_inner_ge_of_phaseSyncDist_le hz_s hz hz_dist
    rw [show star z.ofLp ⬝ᵥ (C *ᵥ z.ofLp) =
      star z.ofLp ⬝ᵥ (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) *ᵥ z.ofLp) +
        star z.ofLp ⬝ᵥ (W *ᵥ z.ofLp) by rw [Matrix.add_mulVec, dotProduct_add],
      Complex.add_re, hrank, Complex.ofReal_re]
    nlinarith
  have hu_im : u.im = 0 := by
    have h := congr_arg Complex.im hquad_uR
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at h
    rw [him_zero] at h; exact (mul_eq_zero.1 h.symm).resolve_right hR_pos.ne'
  have hu_re_pos : 0 < u.re := by
    have h := congr_arg Complex.re hquad_uR
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
    rw [h] at hre_pos; exact pos_of_mul_pos_left hre_pos hR_pos.le
  have hu_one : u = 1 := by
    have h := Complex.normSq_eq_norm_sq u
    rw [hu, one_pow, Complex.normSq_apply, hu_im] at h
    have hre_eq : u.re = 1 := by nlinarith
    exact Complex.ext hre_eq hu_im
  simpa [C, u, hu_one] using hrot

private lemma gpm_loo_stageA {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) (hW_op : ‖W‖ ≤ (n : ℝ) / 100)
    {z₀ : EuclideanSpace ℂ (Fin n)} (hz₀ : z₀ ∈ complexUnitTorus n)
    (hz₀_dist : phaseSyncDist z₀ z_s ≤ (1 / 8 : ℝ) * Real.sqrt n)
    {z₀_k : Fin n → EuclideanSpace ℂ (Fin n)}
    (hz₀_k : ∀ k : Fin n, z₀_k k ∈ complexUnitTorus n)
    {γ b_loo : ℝ} (hγ0 : 0 ≤ γ)
    (hinit_loo : ∀ k : Fin n, phaseSyncDist z₀ (z₀_k k) ≤ γ)
    (hstep_γ : (1 / 4 : ℝ) * γ + (4 / (n : ℝ)) * (b_loo + ‖W‖) ≤ γ)
    (hinc_close : b_loo + 2 * ‖W‖ * γ + ‖W‖ ≤ (n : ℝ) / 16)
    (hγ_rad : γ ≤ (1 / 8 : ℝ) * Real.sqrt n) {T : ℕ}
    (hloo_inner : ∀ k : Fin n, ∀ t : ℕ, t ≤ T →
      ‖∑ l : Fin n, star (W l k) *
        gpmIter (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + zeroRowCol W k) (z₀_k k) t l‖ ≤
          b_loo) :
    let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
    ∀ t : ℕ, t ≤ T →
      phaseSyncDist (gpmIter C z₀ t) z_s ≤ (1 / 8 : ℝ) * Real.sqrt n ∧
      (∀ j : Fin n, ‖(W *ᵥ (gpmIter C z₀ t).ofLp) j‖ ≤ (n : ℝ) / 16) := by
  intro C
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hcontr_rate : 13 * ‖W‖ / (n : ℝ) ≤ 1 / 4 := by rw [div_le_iff₀ hn_pos]; linarith
  have hstep_zs : 6 * ‖W‖ / Real.sqrt n ≤ (1 / 8 : ℝ) * Real.sqrt n := by
    rw [div_le_iff₀ hsq_pos]
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc 6 * ‖W‖ ≤ 6 * ((n : ℝ) / 100) := by linarith
      _ ≤ (1 / 8 : ℝ) * (Real.sqrt n * Real.sqrt n) := by rw [hsq]; linarith
      _ = (1 / 8 : ℝ) * Real.sqrt n * Real.sqrt n := by ring
  let Ck : Fin n → Matrix (Fin n) (Fin n) ℂ :=
    fun k ↦ Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + zeroRowCol W k
  let z := gpmIter C z₀
  let zk := fun k ↦ gpmIter (Ck k) (z₀_k k)
  have hloo_mv : ∀ k t, t ≤ T → ‖(W *ᵥ (zk k t).ofLp) k‖ ≤ b_loo := fun k t ht ↦ by
    have heq : (W *ᵥ (zk k t).ofLp) k = ∑ l : Fin n, star (W l k) * zk k t l := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [← hW.apply k l]
    rw [heq]; exact hloo_inner k t ht
  have hind : ∀ t : ℕ, t ≤ T →
      phaseSyncDist (z t) z_s ≤ (1 / 8 : ℝ) * Real.sqrt n ∧
      (∀ k : Fin n, phaseSyncDist (z t) (zk k t) ≤ γ) := by
    intro t; induction t with
    | zero => intro _; exact ⟨hz₀_dist, hinit_loo⟩
    | succ t ih =>
      intro ht1
      have ht : t ≤ T := Nat.le_of_succ_le ht1
      obtain ⟨hz_dist_t, hloo_t⟩ := ih ht
      have hz_inc_t : ∀ j : Fin n, ‖(W *ᵥ (z t).ofLp) j‖ ≤ (n : ℝ) / 16 := fun j ↦ by
        calc ‖(W *ᵥ (z t).ofLp) j‖
              ≤ ‖(W *ᵥ (zk j t).ofLp) j‖ + ‖W‖ * phaseSyncDist (z t) (zk j t) :=
                norm_mulVec_apply_le_of_phaseSyncDist hW j (z t) (zk j t)
          _ ≤ b_loo + ‖W‖ * γ :=
                add_le_add (hloo_mv j t ht) (mul_le_mul_of_nonneg_left (hloo_t j) (norm_nonneg W))
          _ ≤ (n : ℝ) / 16 := by nlinarith [norm_nonneg W]
      have hz_dist_succ : phaseSyncDist (z (t + 1)) z_s ≤ (1 / 8 : ℝ) * Real.sqrt n := by
        have h1 := phaseSyncDist_gpmStep_z_s_le hn hz_s W (gpmIter_mem_unitTorus C hz₀ t)
          (by linarith) (fun j ↦ by linarith [hz_inc_t j])
        exact h1.trans hstep_zs
      refine ⟨hz_dist_succ, fun k ↦ ?_⟩
      have hzk_dist : phaseSyncDist (zk k t) z_s ≤ (1 / 4 : ℝ) * Real.sqrt n := by
        have htri := phaseSyncDist_triangle (zk k t) (z t) z_s
        rw [phaseSyncDist_symm (zk k t) (z t)] at htri; linarith [hloo_t k]
      have hzk_inc : ∀ j : Fin n, ‖(W *ᵥ (zk k t).ofLp) j‖ ≤ b_loo + 2 * ‖W‖ * γ := fun j ↦ by
        have h1 := norm_mulVec_apply_le_of_phaseSyncDist hW j (zk k t) (z t)
        rw [phaseSyncDist_symm] at h1
        have h2 := norm_mulVec_apply_le_of_phaseSyncDist hW j (z t) (zk j t)
        have h3 := mul_le_mul_of_nonneg_left (hloo_t k) (norm_nonneg W)
        have h4 := mul_le_mul_of_nonneg_left (hloo_t j) (norm_nonneg W)
        linarith [hloo_mv j t ht]
      have hzk_inc_k : ∀ j : Fin n,
          ‖(zeroRowCol W k *ᵥ (zk k t).ofLp) j‖ ≤ (1 / 4 : ℝ) * (n : ℝ) := fun j ↦ by
        linarith [norm_zeroRowCol_mulVec_apply_le W k j (gpmIter_mem_unitTorus (Ck k) (hz₀_k k) t),
          hzk_inc j]
      have hterm1 : phaseSyncDist (gpmStep C (z t)) (gpmStep C (zk k t)) ≤ (1 / 4 : ℝ) * γ :=
        (phaseSyncDist_gpmStep_contraction hn hz_s W (gpmIter_mem_unitTorus C hz₀ t)
          (gpmIter_mem_unitTorus (Ck k) (hz₀_k k) t) (by linarith) hzk_dist
          (fun j ↦ by linarith [hz_inc_t j])
          (fun j ↦ by linarith [hzk_inc j, norm_nonneg W])).trans
          (mul_le_mul hcontr_rate (hloo_t k) (phaseSyncDist_nonneg _ _) (by norm_num))
      have hterm2 : phaseSyncDist (gpmStep C (zk k t)) (gpmStep (Ck k) (zk k t)) ≤
          (4 / (n : ℝ)) * (b_loo + ‖W‖) :=
        (phaseSyncDist_gpmStep_zeroRowCol_le_of_basin hn hz_s hW k
          (gpmIter_mem_unitTorus (Ck k) (hz₀_k k) t) hzk_dist
          (fun j ↦ by linarith [hzk_inc j, norm_nonneg W]) hzk_inc_k).trans
          (mul_le_mul_of_nonneg_left (add_le_add (hloo_mv k t ht) le_rfl) (by positivity))
      exact (phaseSyncDist_triangle _ _ _).trans ((add_le_add hterm1 hterm2).trans hstep_γ)
  intro t ht
  obtain ⟨hd, hl⟩ := hind t ht
  refine ⟨hd, fun j ↦ ?_⟩
  calc ‖(W *ᵥ (z t).ofLp) j‖
        ≤ ‖(W *ᵥ (zk j t).ofLp) j‖ + ‖W‖ * phaseSyncDist (z t) (zk j t) :=
          norm_mulVec_apply_le_of_phaseSyncDist hW j (z t) (zk j t)
    _ ≤ b_loo + ‖W‖ * γ :=
          add_le_add (hloo_mv j t ht) (mul_le_mul_of_nonneg_left (hl j) (norm_nonneg W))
    _ ≤ (n : ℝ) / 16 := by nlinarith [norm_nonneg W]

private lemma gpm_loo_stageB {n : ℕ} (hn : 16 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) (hW_op : ‖W‖ ≤ (n : ℝ) / 100)
    {z₀ : EuclideanSpace ℂ (Fin n)} (hz₀ : z₀ ∈ complexUnitTorus n)
    {T : ℕ} (hT1 : 1 ≤ T) (hT_pow : (n : ℝ) ^ 2 ≤ (4 : ℝ) ^ (T - 1))
    (hStageA : ∀ t : ℕ, t ≤ T →
      phaseSyncDist (gpmIter (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) z₀ t) z_s ≤
          (1 / 8 : ℝ) * Real.sqrt n ∧
      (∀ j : Fin n,
        ‖(W *ᵥ (gpmIter (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) z₀ t).ofLp) j‖ ≤
          (n : ℝ) / 16)) :
    let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
    let z := gpmIter C z₀
    let r_tiny : ℝ := 2 / ((n : ℝ) * Real.sqrt n)
    (∀ x ∈ complexUnitTorus n, phaseSyncDist x (z (T - 1)) ≤ r_tiny →
      phaseSyncDist x z_s ≤ (7 / 100 : ℝ) * Real.sqrt n ∧
      (∀ j : Fin n, ‖(W *ᵥ x.ofLp) j‖ ≤ (1 / 4 : ℝ) * (n : ℝ))) ∧
    (∀ t : ℕ, T - 1 ≤ t → phaseSyncDist (z t) (z (T - 1)) ≤ r_tiny) ∧
    (∀ t : ℕ,
      phaseSyncDist (z t) z_s ≤ (1 / 4 : ℝ) * Real.sqrt n ∧
      (∀ j : Fin n, ‖(W *ᵥ (z t).ofLp) j‖ ≤ (1 / 4 : ℝ) * (n : ℝ))) ∧
    (∀ t : ℕ,
      phaseSyncDist (z (t + 1)) (z t) ≤ (1 / 4 : ℝ) ^ t * ((1 / 4 : ℝ) * Real.sqrt n)) := by
  intro C z r_tiny
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hsq_ge4 : (4 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by linarith)
  have hcontr_rate : 13 * ‖W‖ / (n : ℝ) ≤ 1 / 4 := by rw [div_le_iff₀ hn_pos]; linarith
  have hz_torus : ∀ t : ℕ, z t ∈ complexUnitTorus n := gpmIter_mem_unitTorus C hz₀
  have hT_ge2 : 2 ≤ T := by
    by_contra hlt; have h0 : T - 1 = 0 := by omega
    rw [h0, pow_zero] at hT_pow; nlinarith
  have hstep_le_T : ∀ t : ℕ, t < T →
      phaseSyncDist (z (t + 1)) (z t) ≤ (1 / 4 : ℝ) ^ t * ((1 / 4 : ℝ) * Real.sqrt n) := by
    intro t; induction t with
    | zero =>
      intro _; rw [zero_add, pow_zero, one_mul]
      have htri := phaseSyncDist_triangle (z 1) z_s (z 0)
      rw [phaseSyncDist_symm z_s (z 0)] at htri
      linarith [(hStageA 1 hT1).1, (hStageA 0 (Nat.zero_le T)).1]
    | succ t ih =>
      intro ht
      have hprev := ih (Nat.lt_of_succ_lt ht)
      have hc := phaseSyncDist_gpmStep_contraction hn1 hz_s W (hz_torus (t + 1)) (hz_torus t)
        (by linarith [(hStageA (t + 1) (Nat.le_of_lt ht)).1])
        (by linarith [(hStageA t (Nat.le_of_lt (Nat.lt_of_succ_lt ht))).1])
        (fun j ↦ by linarith [(hStageA (t + 1) (Nat.le_of_lt ht)).2 j])
        (fun j ↦ by linarith [(hStageA t (Nat.le_of_lt (Nat.lt_of_succ_lt ht))).2 j])
      calc phaseSyncDist (z (t + 2)) (z (t + 1))
            ≤ (13 * ‖W‖ / (n : ℝ)) * phaseSyncDist (z (t + 1)) (z t) := hc
        _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ t * ((1 / 4 : ℝ) * Real.sqrt n)) :=
            mul_le_mul hcontr_rate hprev (phaseSyncDist_nonneg _ _) (by norm_num)
        _ = (1 / 4 : ℝ) ^ (t + 1) * ((1 / 4 : ℝ) * Real.sqrt n) := by rw [pow_succ']; ring
  have hzTm1_zs : phaseSyncDist (z (T - 1)) z_s ≤ (6 / 100 : ℝ) * Real.sqrt n := by
    have hTm2 : T - 2 < T := by omega
    rw [show T - 1 = (T - 2) + 1 by omega]
    have h1 := phaseSyncDist_gpmStep_z_s_le hn1 hz_s W (hz_torus (T - 2))
      (by linarith [(hStageA (T - 2) (Nat.le_of_lt hTm2)).1])
      (fun j ↦ by linarith [(hStageA (T - 2) (Nat.le_of_lt hTm2)).2 j])
    have hrate : 6 * ‖W‖ / Real.sqrt n ≤ (6 / 100 : ℝ) * Real.sqrt n := by
      rw [div_le_iff₀ hsq_pos]
      have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      calc 6 * ‖W‖ ≤ 6 * ((n : ℝ) / 100) := by linarith
        _ = (6 / 100 : ℝ) * (Real.sqrt n * Real.sqrt n) := by rw [hsq]; ring
        _ = (6 / 100 : ℝ) * Real.sqrt n * Real.sqrt n := by ring
    exact h1.trans hrate
  have hB_props : ∀ x ∈ complexUnitTorus n, phaseSyncDist x (z (T - 1)) ≤ r_tiny →
      phaseSyncDist x z_s ≤ (7 / 100 : ℝ) * Real.sqrt n ∧
      (∀ j : Fin n, ‖(W *ᵥ x.ofLp) j‖ ≤ (1 / 4 : ℝ) * (n : ℝ)) := by
    intro x _ hx
    have hr_small : r_tiny ≤ (1 / 100 : ℝ) * Real.sqrt n := by
      simp only [r_tiny]; rw [div_le_iff₀ (by positivity)]
      have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      calc (2 : ℝ) ≤ (1 / 100 : ℝ) * (n : ℝ) ^ 2 := by nlinarith
        _ = (1 / 100 : ℝ) * (n : ℝ) * (Real.sqrt n * Real.sqrt n) := by rw [hsq]; ring
        _ = (1 / 100 : ℝ) * Real.sqrt n * ((n : ℝ) * Real.sqrt n) := by ring
    refine ⟨by linarith [phaseSyncDist_triangle x (z (T - 1)) z_s], fun j ↦ ?_⟩
    have h1 := norm_mulVec_apply_le_of_phaseSyncDist hW j x (z (T - 1))
    have h2 := (hStageA (T - 1) (Nat.sub_le T 1)).2 j
    have h3 : ‖W‖ * phaseSyncDist x (z (T - 1)) ≤ ((n : ℝ) / 100) * r_tiny :=
      mul_le_mul hW_op hx (phaseSyncDist_nonneg _ _) (by positivity)
    have h4 : ((n : ℝ) / 100) * r_tiny ≤ 1 := by
      simp only [r_tiny]; have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      rw [show (n : ℝ) / 100 * (2 / ((n : ℝ) * Real.sqrt n)) = 2 / (100 * Real.sqrt n) by
        field_simp, div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hstep_Tm1 : phaseSyncDist (z T) (z (T - 1)) ≤ 1 / ((n : ℝ) * Real.sqrt n) := by
    have h1 := hstep_le_T (T - 1) (by omega)
    rw [show (T - 1) + 1 = T by omega] at h1
    have hpow : (1 / 4 : ℝ) ^ (T - 1) ≤ 1 / (n : ℝ) ^ 2 := by
      rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity) hT_pow
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    calc phaseSyncDist (z T) (z (T - 1))
          ≤ (1 / 4 : ℝ) ^ (T - 1) * ((1 / 4 : ℝ) * Real.sqrt n) := h1
      _ ≤ (1 / (n : ℝ) ^ 2) * Real.sqrt n :=
            mul_le_mul hpow (by linarith) (by positivity) (by positivity)
      _ = 1 / ((n : ℝ) * Real.sqrt n) := by
            have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
            have hsq_ne : Real.sqrt n ≠ 0 := hsq_pos.ne'
            rw [div_mul_eq_mul_div, one_mul,
              div_eq_div_iff (pow_ne_zero 2 hn_ne) (mul_ne_zero hn_ne hsq_ne)]
            calc Real.sqrt n * ((n : ℝ) * Real.sqrt n)
                  = (n : ℝ) * (Real.sqrt n * Real.sqrt n) := by ring
              _ = 1 * (n : ℝ) ^ 2 := by rw [hsq]; ring
  have hB_inv : ∀ x ∈ complexUnitTorus n, phaseSyncDist x (z (T - 1)) ≤ r_tiny →
      phaseSyncDist (gpmStep C x) (z (T - 1)) ≤ r_tiny := by
    intro x hxt hx
    have hT_eq : z T = gpmStep C (z (T - 1)) := by
      conv_lhs => rw [show T = (T - 1) + 1 by omega]
      exact gpmIter_succ C z₀ (T - 1)
    have hcontr := phaseSyncDist_gpmStep_contraction hn1 hz_s W hxt (hz_torus (T - 1))
      (by linarith [(hB_props x hxt hx).1]) (by linarith [hzTm1_zs]) (hB_props x hxt hx).2
      (fun j ↦ by linarith [(hStageA (T - 1) (Nat.sub_le T 1)).2 j])
    have h1 : phaseSyncDist (gpmStep C x) (z T) ≤ (1 / 4 : ℝ) * r_tiny := by
      rw [hT_eq]
      exact hcontr.trans (mul_le_mul hcontr_rate hx (phaseSyncDist_nonneg _ _) (by norm_num))
    have htri := phaseSyncDist_triangle (gpmStep C x) (z T) (z (T - 1))
    have hd_pos : 0 ≤ 1 / ((n : ℝ) * Real.sqrt n) := by positivity
    have hr_eq : r_tiny = 2 * (1 / ((n : ℝ) * Real.sqrt n)) := by simp [r_tiny]; ring
    linarith
  have hz_mem_B : ∀ t : ℕ, T - 1 ≤ t → phaseSyncDist (z t) (z (T - 1)) ≤ r_tiny := by
    intro t ht; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht; clear ht
    induction m with
    | zero => rw [add_zero, phaseSyncDist_self]; positivity
    | succ m ih => rw [← add_assoc]; exact hB_inv _ (hz_torus _) ih
  have hz_basin : ∀ t : ℕ,
      phaseSyncDist (z t) z_s ≤ (1 / 4 : ℝ) * Real.sqrt n ∧
      (∀ j : Fin n, ‖(W *ᵥ (z t).ofLp) j‖ ≤ (1 / 4 : ℝ) * (n : ℝ)) := fun t ↦ by
    by_cases ht : t ≤ T
    · exact ⟨by linarith [(hStageA t ht).1], fun j ↦ by linarith [(hStageA t ht).2 j]⟩
    · have ht' : T - 1 ≤ t := by omega
      exact ⟨by linarith [(hB_props (z t) (hz_torus t) (hz_mem_B t ht')).1],
        (hB_props (z t) (hz_torus t) (hz_mem_B t ht')).2⟩
  have hstep_all : ∀ t : ℕ,
      phaseSyncDist (z (t + 1)) (z t) ≤ (1 / 4 : ℝ) ^ t * ((1 / 4 : ℝ) * Real.sqrt n) := by
    intro t; induction t with
    | zero => exact hstep_le_T 0 (by omega)
    | succ t ih =>
      have hc := phaseSyncDist_gpmStep_contraction hn1 hz_s W (hz_torus (t + 1)) (hz_torus t)
        (hz_basin (t + 1)).1 (hz_basin t).1 (hz_basin (t + 1)).2 (hz_basin t).2
      calc phaseSyncDist (z (t + 2)) (z (t + 1))
            ≤ (13 * ‖W‖ / (n : ℝ)) * phaseSyncDist (z (t + 1)) (z t) := hc
        _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ t * ((1 / 4 : ℝ) * Real.sqrt n)) :=
            mul_le_mul hcontr_rate ih (phaseSyncDist_nonneg _ _) (by norm_num)
        _ = (1 / 4 : ℝ) ^ (t + 1) * ((1 / 4 : ℝ) * Real.sqrt n) := by rw [pow_succ']; ring
  exact ⟨hB_props, hz_mem_B, hz_basin, hstep_all⟩

private noncomputable def alignedSeq {n : ℕ} (z : ℕ → EuclideanSpace ℂ (Fin n)) :
    ℕ → EuclideanSpace ℂ (Fin n)
  | 0 => z 0
  | t + 1 =>
    let α : ℝ :=
      Classical.choose (exists_norm_sub_exp_smul_eq_phaseSyncDist (alignedSeq z t) (z (t + 1)))
    Complex.exp ((α : ℂ) * Complex.I) • z (t + 1)

private lemma alignedSeq_phase {n : ℕ} (z : ℕ → EuclideanSpace ℂ (Fin n)) (t : ℕ) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ alignedSeq z t = w • z t := by
  cases t with
  | zero => exact ⟨1, norm_one, by simp [alignedSeq]⟩
  | succ t =>
    let α : ℝ :=
      Classical.choose (exists_norm_sub_exp_smul_eq_phaseSyncDist (alignedSeq z t) (z (t + 1)))
    exact ⟨Complex.exp ((α : ℂ) * Complex.I), Complex.norm_exp_ofReal_mul_I α, rfl⟩

private lemma alignedSeq_dist_succ {n : ℕ} (z : ℕ → EuclideanSpace ℂ (Fin n)) (t : ℕ) :
    dist (alignedSeq z t) (alignedSeq z (t + 1)) = phaseSyncDist (z (t + 1)) (z t) := by
  obtain ⟨wt, hwt, hzt⟩ := alignedSeq_phase z t
  have hspec :=
    (Classical.choose_spec
      (exists_norm_sub_exp_smul_eq_phaseSyncDist (alignedSeq z t) (z (t + 1)))).2
  rw [dist_eq_norm]
  calc ‖alignedSeq z t - alignedSeq z (t + 1)‖
        = phaseSyncDist (alignedSeq z t) (z (t + 1)) := hspec
    _ = phaseSyncDist (z t) (z (t + 1)) := by rw [hzt, phaseSyncDist_smul_left hwt]
    _ = phaseSyncDist (z (t + 1)) (z t) := phaseSyncDist_symm _ _

private lemma gpm_loo_stageC {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) (hW_op : ‖W‖ ≤ (n : ℝ) / 100)
    {z₀ : EuclideanSpace ℂ (Fin n)} (hz₀ : z₀ ∈ complexUnitTorus n)
    (hz₀_dist : phaseSyncDist z₀ z_s ≤ (1 / 8 : ℝ) * Real.sqrt n)
    {T : ℕ} {r_tiny : ℝ}
    (hB_props : ∀ x ∈ complexUnitTorus n,
      phaseSyncDist x (gpmIter (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) z₀ (T - 1)) ≤
        r_tiny →
      phaseSyncDist x z_s ≤ (7 / 100 : ℝ) * Real.sqrt n ∧
      (∀ j : Fin n, ‖(W *ᵥ x.ofLp) j‖ ≤ (1 / 4 : ℝ) * (n : ℝ)))
    (hz_mem_B : ∀ t : ℕ, T - 1 ≤ t →
      phaseSyncDist (gpmIter (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) z₀ t)
        (gpmIter (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) z₀ (T - 1)) ≤ r_tiny)
    (hz_basin : ∀ t : ℕ,
      phaseSyncDist (gpmIter (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) z₀ t) z_s ≤
        (1 / 4 : ℝ) * Real.sqrt n ∧
      (∀ j : Fin n,
        ‖(W *ᵥ (gpmIter (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) z₀ t).ofLp) j‖ ≤
          (1 / 4 : ℝ) * (n : ℝ)))
    (hstep_all : ∀ t : ℕ,
      phaseSyncDist (gpmIter (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) z₀ (t + 1))
        (gpmIter (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) z₀ t) ≤
        (1 / 4 : ℝ) ^ t * ((1 / 4 : ℝ) * Real.sqrt n)) :
    let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
    ∃ z_hat ∈ complexUnitTorus n,
      phaseSyncDist z_hat z_s ≤ (1 / 4 : ℝ) * Real.sqrt n ∧
      (∀ k : Fin n, ‖(W *ᵥ z_hat.ofLp) k‖ ≤ (1 / 4 : ℝ) * (n : ℝ)) ∧
      gpmStep C z_hat = z_hat ∧
      (∀ t : ℕ, phaseSyncDist (gpmIter C z₀ t) z_hat ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ t * Real.sqrt n)
    := by
  intro C
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcontr_rate : 13 * ‖W‖ / (n : ℝ) ≤ 1 / 4 := by rw [div_le_iff₀ hn_pos]; linarith
  let z := gpmIter C z₀
  have hz_torus : ∀ t : ℕ, z t ∈ complexUnitTorus n := gpmIter_mem_unitTorus C hz₀
  let z_tilde := alignedSeq z
  have hz_tilde_phase : ∀ t : ℕ, ∃ w : ℂ, ‖w‖ = 1 ∧ z_tilde t = w • z t := alignedSeq_phase z
  have hz_tilde_step : ∀ t : ℕ,
      dist (z_tilde t) (z_tilde (t + 1)) ≤ ((1 / 4 : ℝ) * Real.sqrt n) * (1 / 4 : ℝ) ^ t := by
    intro t; rw [alignedSeq_dist_succ, mul_comm]; exact hstep_all t
  obtain ⟨z_hat, hz_hat_lim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 4) ((1 / 4 : ℝ) * Real.sqrt n) (by norm_num) hz_tilde_step)
  have hz_hat_torus : z_hat ∈ complexUnitTorus n := by
    refine (isClosed_unitTorus n).mem_of_tendsto hz_hat_lim (Filter.Eventually.of_forall fun t ↦ ?_)
    obtain ⟨wt, hwt, hzt⟩ := hz_tilde_phase t
    rw [hzt]; exact smul_mem_unitTorus hwt (hz_torus t)
  have hz_hat_r : phaseSyncDist z_hat (z (T - 1)) ≤ r_tiny := by
    have hlim := ((continuous_phaseSyncDist_left (z (T - 1))).tendsto z_hat).comp hz_hat_lim
    refine le_of_tendsto hlim (Filter.eventually_atTop.2 ⟨T - 1, fun t ht ↦ ?_⟩)
    obtain ⟨wt, hwt, hzt⟩ := hz_tilde_phase t
    change phaseSyncDist (z_tilde t) (z (T - 1)) ≤ r_tiny
    rw [hzt, phaseSyncDist_smul_left hwt]; exact hz_mem_B t ht
  obtain ⟨hz_hat_7, hz_hat_inc⟩ := hB_props z_hat hz_hat_torus hz_hat_r
  have hz_hat_dist : phaseSyncDist z_hat z_s ≤ (1 / 4 : ℝ) * Real.sqrt n := by
    linarith [Real.sqrt_nonneg n]
  have hfix_dist : phaseSyncDist (gpmStep C z_hat) z_hat = 0 := by
    refine le_antisymm ?_ (phaseSyncDist_nonneg _ _)
    have hupper : ∀ t : ℕ, phaseSyncDist (gpmStep C z_hat) z_hat ≤
        (5 / 4 : ℝ) * ‖z_tilde t - z_hat‖ + (1 / 4 : ℝ) ^ t * ((1 / 4 : ℝ) * Real.sqrt n) := by
      intro t; obtain ⟨wt, hwt, hzt⟩ := hz_tilde_phase t
      have hzt_dist : phaseSyncDist z_hat (z t) ≤ ‖z_tilde t - z_hat‖ := by
        rw [phaseSyncDist_symm, ← phaseSyncDist_smul_left hwt, ← hzt]
        exact phaseSyncDist_le_norm_sub _ _
      have h1 : phaseSyncDist (gpmStep C z_hat) (z (t + 1)) ≤ (1 / 4 : ℝ) * ‖z_tilde t - z_hat‖ :=
        (phaseSyncDist_gpmStep_contraction hn hz_s W hz_hat_torus (hz_torus t)
          hz_hat_dist (hz_basin t).1 hz_hat_inc (hz_basin t).2).trans
          (mul_le_mul hcontr_rate hzt_dist (phaseSyncDist_nonneg _ _) (by norm_num))
      have h2 : phaseSyncDist (z t) z_hat ≤ ‖z_tilde t - z_hat‖ := by
        rw [phaseSyncDist_symm]; exact hzt_dist
      linarith [phaseSyncDist_triangle (gpmStep C z_hat) (z (t + 1)) z_hat,
        phaseSyncDist_triangle (z (t + 1)) (z t) z_hat, hstep_all t]
    have hlim_rhs : Tendsto (fun t : ℕ ↦ (5 / 4 : ℝ) * ‖z_tilde t - z_hat‖ +
        (1 / 4 : ℝ) ^ t * ((1 / 4 : ℝ) * Real.sqrt n)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℕ ↦ ‖z_tilde t - z_hat‖) atTop (𝓝 0) := by
        simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.1 hz_hat_lim
      have h2 : Tendsto (fun t : ℕ ↦ (1 / 4 : ℝ) ^ t) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using (h1.const_mul (5 / 4 : ℝ)).add (h2.mul_const ((1 / 4 : ℝ) * Real.sqrt n))
    exact ge_of_tendsto hlim_rhs (Filter.Eventually.of_forall hupper)
  have hfix : gpmStep C z_hat = z_hat :=
    gpmStep_eq_self_of_phase_fixed_in_basin hn hz_s hW hW_op hz_hat_torus hz_hat_dist
      hz_hat_inc hfix_dist
  have hconv : ∀ t : ℕ,
      phaseSyncDist (z t) z_hat ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ t * Real.sqrt n := by
    have hpow : ∀ t : ℕ, phaseSyncDist (z t) z_hat ≤ (1 / 4 : ℝ) ^ t * phaseSyncDist z₀ z_hat := by
      intro t; induction t with
      | zero => simp [z, gpmIter_zero]
      | succ t ih =>
        have hc : phaseSyncDist (z (t + 1)) (gpmStep C z_hat) ≤
            (13 * ‖W‖ / (n : ℝ)) * phaseSyncDist (z t) z_hat :=
          phaseSyncDist_gpmStep_contraction hn hz_s W (hz_torus t) hz_hat_torus
            (hz_basin t).1 hz_hat_dist (hz_basin t).2 hz_hat_inc
        rw [hfix] at hc
        calc phaseSyncDist (z (t + 1)) z_hat
              ≤ (13 * ‖W‖ / (n : ℝ)) * phaseSyncDist (z t) z_hat := hc
          _ ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ t * phaseSyncDist z₀ z_hat) :=
              mul_le_mul hcontr_rate ih (phaseSyncDist_nonneg _ _) (by norm_num)
          _ = (1 / 4 : ℝ) ^ (t + 1) * phaseSyncDist z₀ z_hat := by rw [pow_succ']; ring
    have hinit_hat : phaseSyncDist z₀ z_hat ≤ (1 / 4 : ℝ) * Real.sqrt n := by
      have htri := phaseSyncDist_triangle z₀ z_s z_hat
      rw [phaseSyncDist_symm z_s z_hat] at htri; linarith [Real.sqrt_nonneg n]
    intro t
    calc phaseSyncDist (z t) z_hat ≤ (1 / 4 : ℝ) ^ t * phaseSyncDist z₀ z_hat := hpow t
      _ ≤ (1 / 2 : ℝ) ^ t * ((1 / 4 : ℝ) * Real.sqrt n) :=
          mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) t) hinit_hat
            (phaseSyncDist_nonneg _ _) (by positivity)
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ t * Real.sqrt n := by ring
  exact ⟨z_hat, hz_hat_torus, hz_hat_dist, hz_hat_inc, hfix, hconv⟩

/-- Finite-horizon leave-one-out induction, tiny-ball trapping, exact GPM fixed-point existence,
and geometric convergence for all `t : ℕ`. -/
theorem gpm_loo_induction_and_fixedPoint {n : ℕ} (hn : 16 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian)
    (hW_op : ‖W‖ ≤ (n : ℝ) / 100)
    {z₀ : EuclideanSpace ℂ (Fin n)} (hz₀ : z₀ ∈ complexUnitTorus n)
    (hz₀_dist : phaseSyncDist z₀ z_s ≤ (1 / 8 : ℝ) * Real.sqrt n)
    {z₀_k : Fin n → EuclideanSpace ℂ (Fin n)}
    (hz₀_k : ∀ k : Fin n, z₀_k k ∈ complexUnitTorus n)
    {γ b_loo : ℝ} (hγ0 : 0 ≤ γ)
    (hinit_loo : ∀ k : Fin n, phaseSyncDist z₀ (z₀_k k) ≤ γ)
    (hstep_γ : (1 / 4 : ℝ) * γ + (4 / (n : ℝ)) * (b_loo + ‖W‖) ≤ γ)
    (hinc_close : b_loo + 2 * ‖W‖ * γ + ‖W‖ ≤ (n : ℝ) / 16)
    (hγ_rad : γ ≤ (1 / 8 : ℝ) * Real.sqrt n)
    {T : ℕ} (hT1 : 1 ≤ T) (hT_pow : (n : ℝ) ^ 2 ≤ (4 : ℝ) ^ (T - 1))
    (hloo_inner : ∀ k : Fin n, ∀ t : ℕ, t ≤ T →
      ‖∑ l : Fin n, star (W l k) *
        gpmIter (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + zeroRowCol W k) (z₀_k k) t l‖ ≤
          b_loo) :
    let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
    ∃ z_hat ∈ complexUnitTorus n,
      phaseSyncDist z_hat z_s ≤ (1 / 4 : ℝ) * Real.sqrt n ∧
      (∀ k : Fin n, ‖(W *ᵥ z_hat.ofLp) k‖ ≤ (1 / 4 : ℝ) * (n : ℝ)) ∧
      gpmStep C z_hat = z_hat ∧
      (∀ t : ℕ, phaseSyncDist (gpmIter C z₀ t) z_hat ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ t * Real.sqrt n)
    := by
  have hn1 : 1 ≤ n := by omega
  have hA := gpm_loo_stageA hn1 hz_s hW hW_op hz₀ hz₀_dist hz₀_k hγ0 hinit_loo hstep_γ hinc_close
    hγ_rad hloo_inner
  obtain ⟨hB_props, hz_mem_B, hz_basin, hstep_all⟩ :=
    gpm_loo_stageB hn hz_s hW hW_op hz₀ hT1 hT_pow hA
  exact gpm_loo_stageC hn1 hz_s hW hW_op hz₀ hz₀_dist hB_props hz_mem_B hz_basin hstep_all

/-! ### Dual-Certificate SDP Tightness and Uniqueness -/

private lemma posSemidef_vecMulVec_self {n : ℕ} (hn : 1 ≤ n)
    (z : EuclideanSpace ℂ (Fin n)) :
    (Matrix.vecMulVec z.ofLp (star z.ofLp)).PosSemidef := by
  let k0 : Fin n := ⟨0, hn⟩
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ if i = k0 then star (z j) else 0
  rw [Matrix.posSemidef_iff_eq_conjTranspose_mul_self]
  refine ⟨A, ?_⟩
  ext k l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, A, Matrix.of_apply,
    Matrix.vecMulVec_apply, Pi.star_apply]
  rw [Finset.sum_eq_single k0]
  · simp
  · intro i _ hik; simp [hik]
  · intro hk; exact absurd (Finset.mem_univ k0) hk

private lemma sdp_dual_cert_orth_lower_bound {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW_op : ‖W‖ ≤ (n : ℝ) / 4)
    {z_hat : EuclideanSpace ℂ (Fin n)} (hz_hat : z_hat ∈ complexUnitTorus n)
    (hz_dist : phaseSyncDist z_hat z_s ≤ (1 / 4 : ℝ) * Real.sqrt n)
    (hz_inc : ∀ k : Fin n, ‖(W *ᵥ z_hat.ofLp) k‖ ≤ (1 / 4 : ℝ) * (n : ℝ))
    {v : EuclideanSpace ℂ (Fin n)} (hv : ⟪z_hat, v⟫_ℂ = 0) :
    let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
    let M := Matrix.diagonal (fun k ↦ (‖(C *ᵥ z_hat.ofLp) k‖ : ℂ)) - C
    (13 / 32 : ℝ) * (n : ℝ) * ‖v‖ ^ 2 ≤ (star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)).re := by
  intro C M
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let S : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun k ↦ (‖(C *ᵥ z_hat.ofLp) k‖ : ℂ)
  have hCz_lb := norm_C_mulVec_ge hn hz_s hz_hat hz_dist hz_inc
  have hS_re : (23 / 32 : ℝ) * (n : ℝ) * ‖v‖ ^ 2 ≤ (star v.ofLp ⬝ᵥ (S *ᵥ v.ofLp)).re := by
    have hsum : (star v.ofLp ⬝ᵥ (S *ᵥ v.ofLp)).re =
        ∑ k : Fin n, ‖(C *ᵥ z_hat.ofLp) k‖ * ‖v k‖ ^ 2 := by
      simp only [dotProduct, S, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hvk : star (v k) * v k = ((‖v k‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [show star (v k) * ((‖(C *ᵥ z_hat.ofLp) k‖ : ℂ) * v k) =
        ((‖(C *ᵥ z_hat.ofLp) k‖ * ‖v k‖ ^ 2 : ℝ) : ℂ) by
          calc star (v k) * ((‖(C *ᵥ z_hat.ofLp) k‖ : ℂ) * v k)
                = (‖(C *ᵥ z_hat.ofLp) k‖ : ℂ) * (star (v k) * v k) := by ring
            _ = ((‖(C *ᵥ z_hat.ofLp) k‖ * ‖v k‖ ^ 2 : ℝ) : ℂ) := by
                rw [hvk, Complex.ofReal_mul],
        Complex.ofReal_re]
    rw [hsum, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hCz_lb k) (sq_nonneg _)
  have hrank_re :
      (star v.ofLp ⬝ᵥ (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) *ᵥ v.ofLp)).re ≤
        (1 / 16 : ℝ) * (n : ℝ) * ‖v‖ ^ 2 := by
    have h1 : (star v.ofLp ⬝ᵥ (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) *ᵥ v.ofLp)).re =
        ‖⟪z_s, v⟫_ℂ‖ ^ 2 := by
      have hdot : star v.ofLp ⬝ᵥ (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) *ᵥ v.ofLp) =
          ⟪v, ⟪z_s, v⟫_ℂ • z_s⟫_ℂ := by
        rw [← vecMulVec_mulVec_eq_inner_smul z_s v]
        simp only [dotProduct, Pi.star_apply, PiLp.inner_apply, RCLike.inner_apply,
          Complex.star_def]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hdot, inner_smul_right, ← inner_conj_symm z_s v, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.norm_conj]
    obtain ⟨α, -, hα⟩ := exists_norm_sub_exp_smul_eq_phaseSyncDist z_s z_hat
    let u : ℂ := Complex.exp ((α : ℂ) * Complex.I)
    have hnorm_in : ‖⟪z_s, v⟫_ℂ‖ ≤ (1 / 4 : ℝ) * Real.sqrt n * ‖v‖ := by
      rw [show ⟪z_s, v⟫_ℂ = ⟪z_s - u • z_hat, v⟫_ℂ by
        rw [inner_sub_left, inner_smul_left, hv, mul_zero, sub_zero]]
      have hd : ‖z_s - u • z_hat‖ ≤ (1 / 4 : ℝ) * Real.sqrt n := by
        rw [hα, phaseSyncDist_symm]; exact hz_dist
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg v))
    rw [h1]
    calc ‖⟪z_s, v⟫_ℂ‖ ^ 2 ≤ ((1 / 4 : ℝ) * Real.sqrt n * ‖v‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_in 2
      _ = (1 / 16 : ℝ) * (Real.sqrt n) ^ 2 * ‖v‖ ^ 2 := by ring
      _ = (1 / 16 : ℝ) * (n : ℝ) * ‖v‖ ^ 2 := by rw [Real.sq_sqrt hn_pos.le]
  have hW_re : (star v.ofLp ⬝ᵥ (W *ᵥ v.ofLp)).re ≤ (1 / 4 : ℝ) * (n : ℝ) * ‖v‖ ^ 2 := by
    have heq : star v.ofLp ⬝ᵥ (W *ᵥ v.ofLp) = ⟪v, WithLp.toLp 2 (W *ᵥ v.ofLp)⟫_ℂ := by
      simp only [dotProduct, Pi.star_apply, PiLp.inner_apply, RCLike.inner_apply, Complex.star_def]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hbd : ‖⟪v, WithLp.toLp 2 (W *ᵥ v.ofLp)⟫_ℂ‖ ≤ ‖W‖ * ‖v‖ ^ 2 := by
      calc ‖⟪v, WithLp.toLp 2 (W *ᵥ v.ofLp)⟫_ℂ‖
            ≤ ‖v‖ * ‖WithLp.toLp 2 (W *ᵥ v.ofLp)‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖W‖ * ‖v‖) := mul_le_mul_of_nonneg_left (W.l2_opNorm_mulVec v) (norm_nonneg _)
        _ = ‖W‖ * ‖v‖ ^ 2 := by ring
    calc (star v.ofLp ⬝ᵥ (W *ᵥ v.ofLp)).re ≤ ‖star v.ofLp ⬝ᵥ (W *ᵥ v.ofLp)‖ := Complex.re_le_norm _
      _ ≤ ‖W‖ * ‖v‖ ^ 2 := by rw [heq]; exact hbd
      _ ≤ (1 / 4 : ℝ) * (n : ℝ) * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hsplit : (star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp)).re =
      (star v.ofLp ⬝ᵥ (S *ᵥ v.ofLp)).re -
        (star v.ofLp ⬝ᵥ (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) *ᵥ v.ofLp)).re -
        (star v.ofLp ⬝ᵥ (W *ᵥ v.ofLp)).re := by
    have h1 : star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) =
        star v.ofLp ⬝ᵥ (S *ᵥ v.ofLp) -
          (star v.ofLp ⬝ᵥ (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) *ᵥ v.ofLp) +
            star v.ofLp ⬝ᵥ (W *ᵥ v.ofLp)) := by
      simp only [M, S, C, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add]
    rw [h1, Complex.sub_re, Complex.add_re]; ring
  linarith

private lemma sdp_dual_cert_quadForm_nonneg {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian) (hW_op : ‖W‖ ≤ (n : ℝ) / 4)
    {z_hat : EuclideanSpace ℂ (Fin n)} (hz_hat : z_hat ∈ complexUnitTorus n)
    (hz_dist : phaseSyncDist z_hat z_s ≤ (1 / 4 : ℝ) * Real.sqrt n)
    (hz_inc : ∀ k : Fin n, ‖(W *ᵥ z_hat.ofLp) k‖ ≤ (1 / 4 : ℝ) * (n : ℝ))
    (hMz_zero : (Matrix.diagonal (fun k ↦
      (‖((Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) *ᵥ z_hat.ofLp) k‖ : ℂ)) -
        (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W)) *ᵥ z_hat.ofLp = 0)
    (x : EuclideanSpace ℂ (Fin n)) :
    let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
    let M := Matrix.diagonal (fun k ↦ (‖(C *ᵥ z_hat.ofLp) k‖ : ℂ)) - C
    0 ≤ (star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)).re ∧
    ((star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)).re = 0 → ∃ c : ℂ, x = c • z_hat) := by
  intro C M
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let c : ℂ := ((n : ℝ)⁻¹ : ℂ) * ⟪z_hat, x⟫_ℂ
  let v : EuclideanSpace ℂ (Fin n) := x - c • z_hat
  have hz_self : ⟪z_hat, z_hat⟫_ℂ = (n : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖z_hat‖ : ℂ) ^ 2) = (n : ℂ)
    rw [← Complex.ofReal_pow, norm_sq_eq_of_mem_unitTorus hz_hat, Complex.ofReal_natCast]
  have hv_orth : ⟪z_hat, v⟫_ℂ = 0 := by
    simp only [v, inner_sub_right, inner_smul_right, hz_self, c]
    have hinv : ((n : ℝ)⁻¹ : ℂ) * (n : ℂ) = 1 := by
      rw [← Complex.ofReal_natCast]; exact inv_mul_cancel₀ (by exact_mod_cast hn_pos.ne')
    calc ⟪z_hat, x⟫_ℂ - ((n : ℝ)⁻¹ : ℂ) * ⟪z_hat, x⟫_ℂ * (n : ℂ)
          = ⟪z_hat, x⟫_ℂ - ⟪z_hat, x⟫_ℂ * (((n : ℝ)⁻¹ : ℂ) * (n : ℂ)) := by ring
      _ = 0 := by rw [hinv, mul_one, sub_self]
  have hM_herm : M.IsHermitian := by
    have hS : (Matrix.diagonal fun k ↦ (‖(C *ᵥ z_hat.ofLp) k‖ : ℂ)).IsHermitian := by
      ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have hrank : (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp)).IsHermitian := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
    exact hS.sub (hrank.add hW)
  have hquad_eq : star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) = star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
    have hx : x.ofLp = v.ofLp + c • z_hat.ofLp := by ext k; simp [v]
    have hMx : M *ᵥ x.ofLp = M *ᵥ v.ofLp := by
      rw [hx, Matrix.mulVec_add, Matrix.mulVec_smul, hMz_zero, smul_zero, add_zero]
    have hcross : star z_hat.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = 0 := by
      have h1 : star (star v.ofLp ⬝ᵥ (M *ᵥ z_hat.ofLp)) = star z_hat.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
        calc star (star v.ofLp ⬝ᵥ (M *ᵥ z_hat.ofLp))
              = (star (M *ᵥ z_hat.ofLp)) ⬝ᵥ (star (star v.ofLp)) := by
                  simp [dotProduct, star_sum, mul_comm]
          _ = (star z_hat.ofLp ᵥ* Mᴴ) ⬝ᵥ v.ofLp := by rw [star_star, Matrix.star_mulVec]
          _ = star z_hat.ofLp ⬝ᵥ (Mᴴ *ᵥ v.ofLp) := (Matrix.dotProduct_mulVec _ _ _).symm
          _ = star z_hat.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by rw [hM_herm.eq]
      rw [← h1, hMz_zero, dotProduct_zero, star_zero]
    rw [hMx, hx, star_add, add_dotProduct, star_smul, smul_dotProduct, hcross, smul_zero, add_zero]
  have hlb := sdp_dual_cert_orth_lower_bound hn hz_s hW_op hz_hat hz_dist hz_inc hv_orth
  rw [hquad_eq]
  refine ⟨le_trans (by positivity) hlb, fun h0 ↦ ?_⟩
  have hv0 : v = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 (by nlinarith))
  exact ⟨c, sub_eq_zero.1 hv0⟩

/-- Dual-certificate SDP tightness and uniqueness: any GPM fixed point `z_hat` in the
incoherence-regularized basin yields the unique rank-one optimal solution
`U = z_hat z_hat^*` of the complex phase-synchronization SDP. -/
theorem sdp_unique_of_gpm_fixedPoint_in_basin {n : ℕ} (hn : 1 ≤ n)
    {z_s : EuclideanSpace ℂ (Fin n)} (hz_s : z_s ∈ complexUnitTorus n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsHermitian)
    (hW_op : ‖W‖ ≤ (n : ℝ) / 4)
    {z_hat : EuclideanSpace ℂ (Fin n)} (hz_hat : z_hat ∈ complexUnitTorus n)
    (hz_dist : phaseSyncDist z_hat z_s ≤ (1 / 4 : ℝ) * Real.sqrt n)
    (hz_inc : ∀ k : Fin n, ‖(W *ᵥ z_hat.ofLp) k‖ ≤ (1 / 4 : ℝ) * (n : ℝ))
    (hfix : gpmStep (Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W) z_hat = z_hat)
    (U : Matrix (Fin n) (Fin n) ℂ) :
    let C := Matrix.vecMulVec z_s.ofLp (star z_s.ofLp) + W
    ((U.PosSemidef ∧ ∀ k : Fin n, U k k = 1) ∧
      ∀ V : Matrix (Fin n) (Fin n) ℂ, (V.PosSemidef ∧ ∀ k : Fin n, V k k = 1) →
        (-(C * U).trace.re) ≤ (-(C * V).trace.re)) ↔
      U = Matrix.vecMulVec z_hat.ofLp (star z_hat.ofLp) := by
  intro C
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let U_hat : Matrix (Fin n) (Fin n) ℂ := Matrix.vecMulVec z_hat.ofLp (star z_hat.ofLp)
  let S : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun k ↦ (‖(C *ᵥ z_hat.ofLp) k‖ : ℂ)
  let M : Matrix (Fin n) (Fin n) ℂ := S - C
  have hCz_eq : ∀ k : Fin n, (C *ᵥ z_hat.ofLp) k = (‖(C *ᵥ z_hat.ofLp) k‖ : ℂ) * z_hat k := by
    intro k
    have hpos : 0 < ‖(C *ᵥ z_hat.ofLp) k‖ :=
      lt_of_lt_of_le (by positivity) (norm_C_mulVec_ge hn hz_s hz_hat hz_dist hz_inc k)
    have hk := congr_arg (fun v : EuclideanSpace ℂ (Fin n) ↦ v k) hfix
    change gpmStep C z_hat k = z_hat k at hk
    rw [gpmStep_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (norm_pos_iff.1 hpos))] at hk
    calc (C *ᵥ z_hat.ofLp) k
          = (‖(C *ᵥ z_hat.ofLp) k‖ : ℂ) *
              (((‖(C *ᵥ z_hat.ofLp) k‖⁻¹ : ℝ) : ℂ) * (C *ᵥ z_hat.ofLp) k) := by
              rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne',
                Complex.ofReal_one, one_mul]
      _ = (‖(C *ᵥ z_hat.ofLp) k‖ : ℂ) * z_hat k := by rw [hk]
  have hMz_zero : M *ᵥ z_hat.ofLp = 0 := by
    ext k
    simp only [M, S, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, Pi.zero_apply]
    exact sub_eq_zero.2 (hCz_eq k).symm
  have hM_quad := sdp_dual_cert_quadForm_nonneg hn hz_s hW hW_op hz_hat hz_dist hz_inc hMz_zero
  have htr_re : ∀ A : Matrix (Fin n) (Fin n) ℂ, (M * (Aᴴ * A)).trace.re =
      ∑ i : Fin n,
        (star (WithLp.toLp 2 (fun k : Fin n ↦ Aᴴ k i)).ofLp ⬝ᵥ
          (M *ᵥ (WithLp.toLp 2 (fun k : Fin n ↦ Aᴴ k i)).ofLp)).re := fun A ↦ by
    have hcyc : (M * (Aᴴ * A)).trace = (A * (M * Aᴴ)).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [hcyc, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ congr_arg Complex.re ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec, Pi.star_apply,
      Matrix.conjTranspose_apply, star_star]
  have hgap : ∀ V : Matrix (Fin n) (Fin n) ℂ, (V.PosSemidef ∧ ∀ k : Fin n, V k k = 1) →
      (C * U_hat).trace.re - (C * V).trace.re = (M * V).trace.re ∧ 0 ≤ (M * V).trace.re := by
    intro V ⟨hV_psd, hV_diag⟩
    have hSV : (S * V).trace = ∑ k : Fin n, (‖(C *ᵥ z_hat.ofLp) k‖ : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, S, Matrix.diagonal_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hV_diag k, mul_one]
    have hCU : (C * U_hat).trace = ∑ k : Fin n, (‖(C *ᵥ z_hat.ofLp) k‖ : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, U_hat, Matrix.vecMulVec_apply,
        Pi.star_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hrow : (∑ l : Fin n, C k l * (z_hat l * star (z_hat k))) =
          star (z_hat k) * (C *ᵥ z_hat.ofLp) k := by
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      have hzk : star (z_hat k) * z_hat k = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_hat k]
        norm_num
      conv_lhs => rw [hrow, hCz_eq k]
      rw [← mul_assoc, mul_comm (star (z_hat k)), mul_assoc, hzk, mul_one]
    have hdiff : (C * U_hat).trace - (C * V).trace = (M * V).trace := by
      rw [hCU, ← hSV, ← Matrix.trace_sub, ← Matrix.sub_mul]
    obtain ⟨A, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.1 hV_psd
    refine ⟨by rw [← Complex.sub_re, hdiff], ?_⟩
    rw [htr_re A]; exact Finset.sum_nonneg fun i _ ↦ (hM_quad _).1
  have hU_hat_feas : U_hat.PosSemidef ∧ ∀ k : Fin n, U_hat k k = 1 := by
    refine ⟨posSemidef_vecMulVec_self hn z_hat, fun k ↦ ?_⟩
    simp only [U_hat, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_hat k]; norm_num
  constructor
  · rintro ⟨⟨hU_psd, hU_diag⟩, hU_opt⟩
    have hopt_hat := hU_opt U_hat hU_hat_feas
    obtain ⟨hgap_eq, hgap_nn⟩ := hgap U ⟨hU_psd, hU_diag⟩
    have hMU_zero : (M * U).trace.re = 0 := by linarith
    obtain ⟨A, hU_eq⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.1 hU_psd
    have htr_zero : ∑ i : Fin n,
        (star (WithLp.toLp 2 (fun k : Fin n ↦ Aᴴ k i)).ofLp ⬝ᵥ
          (M *ᵥ (WithLp.toLp 2 (fun k : Fin n ↦ Aᴴ k i)).ofLp)).re = 0 := by
      rw [← htr_re A, ← hU_eq]; exact hMU_zero
    have hcol_zero : ∀ i : Fin n,
        ∃ c : ℂ, WithLp.toLp 2 (fun k : Fin n ↦ Aᴴ k i) = c • z_hat := fun i ↦
      (hM_quad _).2 ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ (hM_quad _).1)).1 htr_zero i
        (Finset.mem_univ i))
    choose c hc using hcol_zero
    have hAH_eq : ∀ k i : Fin n, Aᴴ k i = c i * z_hat k := fun k i ↦
      congr_arg (fun v : EuclideanSpace ℂ (Fin n) ↦ v k) (hc i)
    have hA_eq : ∀ i l : Fin n, A i l = star (c i) * star (z_hat l) := fun i l ↦ by
      simpa [Matrix.conjTranspose_apply, star_mul, mul_comm] using congr_arg star (hAH_eq l i)
    have hU_entry : ∀ k l : Fin n,
        U k l = (∑ i : Fin n, c i * star (c i)) * (z_hat k * star (z_hat l)) := fun k l ↦ by
      rw [hU_eq, Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hAH_eq k i, hA_eq i l]; ring
    have hsum_c : (∑ i : Fin n, c i * star (c i)) = 1 := by
      let k0 : Fin n := ⟨0, hn⟩
      have h1 := hU_entry k0 k0
      rw [hU_diag k0] at h1
      have hzk : z_hat k0 * star (z_hat k0) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_hat k0]; norm_num
      rw [hzk, mul_one] at h1; exact h1.symm
    ext k l; rw [hU_entry k l, hsum_c, one_mul]; rfl
  · rintro rfl
    refine ⟨hU_hat_feas, fun V hV ↦ ?_⟩
    obtain ⟨hgap_eq, hgap_nn⟩ := hgap V hV
    linarith

end PaperLib.Optimization

end
