/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import PaperLib.Analysis.PDE.SemilinearHeat.SimilarityCarriers

import Mathlib.Topology.Order.Compact

/-!
# Positivity of Homogeneous Outer Blow-Up Polynomials

Deduces global nonnegativity of a homogeneous degree-$m$ polynomial $P(\xi) =
\sum_{|\alpha| = m} c_\alpha \xi^\alpha$ on $\mathbb{R}^n$ from uniform convergence of a
uniformly bounded rescaled field $w(e^{(1 / 2 - 1 / m) s} \xi, s)$ to the outer flat blow-up
profile $\kappa(p) (1 + \kappa(p)^{-p} P(\xi))^{-1 / (p - 1)}$ on every closed ball
$\overline{B}_{K_0}(0)$, proved under standard Lean axioms.

## Main results

* `PaperLib.SemilinearHeat.nonneg_homogeneous_mvPoly_of_outer_tendsto`: uniform outer profile
  convergence of a uniformly bounded function forces $P(\xi) \ge 0$ for all $\xi \in \mathbb{R}^n$.

## References

* J. J. L. Velázquez, *Higher-dimensional blow up for semilinear parabolic equations*, Comm.
  Partial Differential Equations 17 (1992), no. 9–10, 1567–1596, Section 2.
* J. J. L. Velázquez, *Classification of singularities for blowing up solutions in higher
  dimensions*, Trans. Amer. Math. Soc. 338 (1993), no. 1, 441–464, Theorem 1.

## Tags

semilinear heat equation, blow-up profile, homogeneous polynomial, positivity
-/

public section

namespace PaperLib.SemilinearHeat

open _root_.SemilinearHeat
open scoped Topology

/-- Scoped `Fintype` instance on homogeneous multi-indices
`{α : Fin n → ℕ // ∑ i, α i = m}` via `Finset.Nat.antidiagonalTuple`. -/
scoped instance instFintypeHomogeneousMultiIndex (n m : ℕ) :
    Fintype {α : Fin n → ℕ // ∑ i, α i = m} :=
  Fintype.ofEquiv (Finset.Nat.antidiagonalTuple n m)
    (Equiv.subtypeEquivRight fun _ ↦ Finset.Nat.mem_antidiagonalTuple)

/-- If a uniformly bounded field `w` converges uniformly on every ball `‖ξ‖ ≤ K₀` as `s → +∞` to
the flat outer blow-up profile `κ(p) (1 + κ(p)^{-p} P(ξ))^{-1 / (p - 1)}` for a homogeneous
degree-`m` polynomial `P(ξ) = ∑_{|α| = m} c_α ξ^α` (`m ≥ 3`, `p > 1`), then `P(ξ) ≥ 0` for all
`ξ ∈ ℝ^n`. -/
theorem nonneg_homogeneous_mvPoly_of_outer_tendsto {n m : ℕ} {p s₀ M₀ : ℝ}
    (hp : 1 < p) (hM₀ : 0 < M₀) (hm : 3 ≤ m)
    {w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hw_bdd : ∀ s ≥ s₀, ∀ y : EuclideanSpace ℝ (Fin n), |w y s| ≤ M₀)
    {c : {α : Fin n → ℕ // ∑ i, α i = m} → ℝ}
    (hext : ∀ K₀ > 0, Filter.Tendsto (fun s ↦ sSup ((fun ξ : EuclideanSpace ℝ (Fin n) ↦
        |w (Real.exp ((1 / 2 - 1 / (m : ℝ)) * s) • ξ) s -
          blowUpKappa p * (1 + (blowUpKappa p) ^ (-p) *
            ∑ α : {α : Fin n → ℕ // ∑ i, α i = m}, c α * ∏ i, ξ i ^ (α.1 i)) ^
              (-(1 / (p - 1)))|) '' Metric.closedBall 0 K₀)) Filter.atTop (𝓝 0)) :
    ∀ ξ : EuclideanSpace ℝ (Fin n),
      0 ≤ ∑ α : {α : Fin n → ℕ // ∑ i, α i = m}, c α * ∏ i, ξ i ^ (α.1 i) := by
  let P : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun ξ ↦ ∑ α : {α : Fin n → ℕ // ∑ i, α i = m}, c α * ∏ i, ξ i ^ (α.1 i)
  have hP_smul (t : ℝ) (u : EuclideanSpace ℝ (Fin n)) : P (t • u) = t ^ m * P u := by
    simp only [P, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hstep (i : Fin n) : (t • u) i ^ α.1 i = t ^ α.1 i * u i ^ α.1 i := by
      rw [PiLp.smul_apply, smul_eq_mul, mul_pow]
    simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, α.2]; ring
  have hP_zero : P 0 = 0 := by
    have h0 := hP_smul 0 0; rwa [zero_smul, zero_pow (by omega : m ≠ 0), zero_mul] at h0
  have hP_cont : Continuous P := by dsimp only [P]; fun_prop
  by_contra! hneg
  rcases hneg with ⟨ξ₀, hP_ξ₀⟩
  change P ξ₀ < 0 at hP_ξ₀
  have hξ₀_norm_pos : 0 < ‖ξ₀‖ :=
    norm_pos_iff.mpr fun h0 ↦ by rw [h0, hP_zero] at hP_ξ₀; exact lt_irrefl 0 hP_ξ₀
  have hu₀_mem : (‖ξ₀‖⁻¹) • ξ₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hξ₀_norm_pos), inv_mul_cancel₀ hξ₀_norm_pos.ne']
  have hP_u₀ : P ((‖ξ₀‖⁻¹) • ξ₀) < 0 := by
    have heq : ‖ξ₀‖ ^ m * P ((‖ξ₀‖⁻¹) • ξ₀) = P ξ₀ := by
      rw [← hP_smul, smul_smul, mul_inv_cancel₀ hξ₀_norm_pos.ne', one_smul]
    exact neg_of_mul_neg_right (heq.trans_lt hP_ξ₀) (pow_nonneg hξ₀_norm_pos.le m)
  obtain ⟨η₀, hη₀_mem, hη₀_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hP_cont.continuousOn
  let μ₀ : ℝ := -P η₀
  have hμ₀_pos : 0 < μ₀ := neg_pos.mpr ((hη₀_min hu₀_mem).trans_lt hP_u₀)
  let κ : ℝ := blowUpKappa p
  have hκ_pos : 0 < κ := blowUpKappa_pos hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let δ : ℝ := min (1 / 2) ((κ / (M₀ + 2)) ^ (p - 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have h1_sub_δ : 0 < 1 - δ := by have : δ ≤ 1 / 2 := min_le_left _ _; linarith
  have hδ_large : M₀ + 2 ≤ κ * δ ^ (-(1 / (p - 1))) := by
    have hrpow : δ ^ (1 / (p - 1)) ≤ κ / (M₀ + 2) :=
      (Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) (one_div_pos.mpr hp1).le).trans_eq (by
        rw [← Real.rpow_mul (by positivity : 0 ≤ κ / (M₀ + 2)),
          mul_one_div_cancel hp1.ne', Real.rpow_one])
    rw [Real.rpow_neg hδ_pos.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hδ_pos _)]
    exact (le_div_iff₀' (by positivity : 0 < M₀ + 2)).mp hrpow
  let K₀ : ℝ := ((1 - δ) * κ ^ p / μ₀) ^ (1 / (m : ℝ))
  have hK₀_pos : 0 < K₀ := Real.rpow_pos_of_pos (by positivity) _
  have hK₀_pow : K₀ ^ m = (1 - δ) * κ ^ p / μ₀ := by
    rw [← Real.rpow_natCast K₀ m]; dsimp only [K₀]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hm_pos.ne', Real.rpow_one]
  have hκ_cancel : κ ^ (-p) * κ ^ p = 1 := by
    rw [← Real.rpow_add hκ_pos, neg_add_cancel, Real.rpow_zero]
  have hbase_ge : ∀ ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) K₀,
      δ ≤ 1 + κ ^ (-p) * P ξ := by
    intro ξ hξ
    have hη_mem : K₀⁻¹ • ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hξ ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hK₀_pos)]
      exact (inv_mul_le_iff₀ hK₀_pos).mpr (by simpa using hξ)
    have hP_ge : -((1 - δ) * κ ^ p) ≤ P ξ := by
      rw [show ξ = K₀ • (K₀⁻¹ • ξ) by rw [smul_smul, mul_inv_cancel₀ hK₀_pos.ne', one_smul],
        hP_smul, hK₀_pow]
      have hmin : -μ₀ ≤ P (K₀⁻¹ • ξ) := by
        have h := hη₀_min hη_mem; change P η₀ ≤ P _ at h; dsimp only [μ₀]; linarith
      have hmul := mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ (1 - δ) * κ ^ p / μ₀)
      rwa [mul_neg, div_mul_cancel₀ _ hμ₀_pos.ne'] at hmul
    have hmul := mul_le_mul_of_nonneg_left hP_ge (Real.rpow_pos_of_pos hκ_pos (-p)).le
    rw [mul_neg, mul_left_comm, hκ_cancel, mul_one] at hmul; linarith
  let ξ₁ : EuclideanSpace ℝ (Fin n) := K₀ • η₀
  have hξ₁_mem : ξ₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) K₀ := by
    rw [Metric.mem_closedBall, dist_zero_right] at hη₀_mem ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hK₀_pos]
    exact mul_le_of_le_one_right hK₀_pos.le hη₀_mem
  have hbase_ξ₁ : 1 + κ ^ (-p) * P ξ₁ = δ := by
    dsimp only [ξ₁]
    rw [hP_smul, hK₀_pow, show P η₀ = -μ₀ by dsimp [μ₀]; ring, mul_neg,
      div_mul_cancel₀ _ hμ₀_pos.ne', mul_neg, mul_left_comm, hκ_cancel, mul_one]; ring
  obtain ⟨s₁, hs₁⟩ := Filter.eventually_atTop.mp
    (((hext K₀ hK₀_pos).eventually (Iio_mem_nhds one_pos)).and (Filter.eventually_ge_atTop s₀))
  obtain ⟨hsup_lt, hs₁_s0⟩ := hs₁ s₁ le_rfl
  let f_s : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦
    |w (Real.exp ((1 / 2 - 1 / (m : ℝ)) * s₁) • ξ) s₁ -
      κ * (1 + κ ^ (-p) * P ξ) ^ (-(1 / (p - 1)))|
  have hbdd_above : BddAbove (f_s '' Metric.closedBall 0 K₀) := by
    refine ⟨M₀ + κ * δ ^ (-(1 / (p - 1))), ?_⟩
    rintro _ ⟨ξ, hξ, rfl⟩
    have hb := hbase_ge ξ hξ
    rw [show f_s ξ = _ from rfl]
    refine (abs_sub _ _).trans (add_le_add (hw_bdd s₁ hs₁_s0 _) ?_)
    rw [abs_of_nonneg (mul_nonneg hκ_pos.le (Real.rpow_nonneg (hδ_pos.le.trans hb) _))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hδ_pos hb (neg_nonpos.mpr (one_div_pos.mpr hp1).le)) hκ_pos.le
  have hf_ξ₁ : 2 ≤ f_s ξ₁ := by
    dsimp only [f_s]; rw [hbase_ξ₁]
    have htri := abs_sub_abs_le_abs_sub (κ * δ ^ (-(1 / (p - 1))))
      (w (Real.exp ((1 / 2 - 1 / (m : ℝ)) * s₁) • ξ₁) s₁)
    rw [abs_of_pos (mul_pos hκ_pos (Real.rpow_pos_of_pos hδ_pos _)), abs_sub_comm] at htri
    linarith [hw_bdd s₁ hs₁_s0 (Real.exp ((1 / 2 - 1 / (m : ℝ)) * s₁) • ξ₁), hδ_large]
  have h2_le_sup : (2 : ℝ) ≤ sSup (f_s '' Metric.closedBall 0 K₀) :=
    hf_ξ₁.trans (le_csSup hbdd_above ⟨ξ₁, hξ₁_mem, rfl⟩)
  change sSup (f_s '' Metric.closedBall 0 K₀) < 1 at hsup_lt; linarith

end PaperLib.SemilinearHeat
