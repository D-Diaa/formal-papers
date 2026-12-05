/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.GreedyBasis.Lorentz
public import PaperLib.Analysis.GreedyBasis.Characterizations

import PaperLib.Analysis.GreedyBasis.DyadicHardy
import PaperLib.Analysis.GreedyBasis.DyadicSlice

/-!
# Garrigós–Hernández–de Natividade Lorentz Embeddings for Unconditional Bases

Proves the Garrigós–Hernández–de Natividade Lorentz embedding theorem (G. Garrigós, E. Hernández,
and M. de Natividade, *Adv. Comput. Math.* 37 (2012), 255–283): for any unconditional Markushevich
basis $\mathcal{B}$ in a quasi-Banach space $X$ whose left democracy function $h_l(m)$ is doubling,
any $\alpha > 0$, and any $q \in (0, \infty]$,
$$\ell_{k^\alpha h_r(k)}^q(\mathcal{B}, X) \hookrightarrow \mathcal{A}_q^\alpha(\mathcal{B}, X)
  \hookrightarrow \ell_{k^\alpha h_l(k)}^q(\mathcal{B}, X).$$
Includes the quantitative `p`-Banach version, Aoki–Rolewicz transfer to arbitrary quasi-Banach
spaces, exact equivalence for `C₀(ℕ, ℝ)`, and an exponent-sharpness counterexample showing that
`\mathcal{A}_q^\alpha(C₀)` never embeds into `\ell_{k^\beta}^q(C₀)` for $\beta > \alpha$.

## Main declarations

- `GreedyBasis.MarkushevichBasis.pBanach_hasClassEmbedding_lorentz_rightDemocracy_classicalApprox`
- `GreedyBasis.MarkushevichBasis.pBanach_hasClassEmbedding_classicalApprox_lorentz_leftDemocracy`
- `GreedyBasis.MarkushevichBasis.pBanach_ghn_lorentz_approx_embeddings`
- `GreedyBasis.MarkushevichBasis.hasClassEmbedding_lorentz_rightDemocracy_classicalApprox`
- `GreedyBasis.MarkushevichBasis.hasClassEmbedding_classicalApprox_lorentz_leftDemocracy`
- `GreedyBasis.MarkushevichBasis.ghn_lorentz_approx_embeddings`
- `ZeroAtInftyContinuousMap.markushevichBasis_ghn_lorentz_embeddings`
- `ZeroAtInftyContinuousMap.markushevichBasis_not_hasClassEmbedding_classicalApprox_lorentz_gt`
-/

public section

open Filter Finset Function Set
open PaperLib
open scoped ENNReal Topology ZeroAtInfty

namespace GreedyBasis

namespace MarkushevichBasis

/-! ### Section 1: Quantitative `p`-Banach GHN Lorentz embeddings -/

section PBanachEmbeddings

/-- Quantitative `p`-Banach upper GHN embedding: for any `K_u`-unconditional Markushevich basis in
a `p`-subadditive quasi-normed space, any `α > 0`, and any `q ∈ (0, ∞]`,
`ℓ^q_{k^α h_r(k)}(b, X) ↪ \mathcal{A}_q^α(b, X)` (requiring no doubling hypothesis on `h_l`). -/
theorem pBanach_hasClassEmbedding_lorentz_rightDemocracy_classicalApprox {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Norm X] [UniformSpace X] [Bornology X]
    {b : MarkushevichBasis 𝕜 X} {K p K_u α : ℝ} {q : ENNReal}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (hu : b.IsUnconditionalWith K_u) (hα : 0 < α) (hq : 0 < q) :
    HasClassEmbedding
      (fun x ↦ b.lorentzNorm hX (fun k ↦ (k : ℝ) ^ α * b.rightDemocracy k) q x)
      (fun x ↦ b.classicalApproxNorm α q x) := by
  rw [hasClassEmbedding_iff]
  have hAp_pos : 0 < NormedSpace.pConvexityConst p := NormedSpace.pConvexityConst_pos hp.pos
  by_cases hqt : q = ⊤
  · subst hqt
    have h2neg_pos : (0 : ℝ) < (2 : ℝ) ^ (-(α * p)) := Real.rpow_pos_of_pos zero_lt_two _
    have h2neg_lt : (2 : ℝ) ^ (-(α * p)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (mul_pos hα hp.pos))
    set C_s : ℝ := (1 - (2 : ℝ) ^ (-(α * p))) ^ (-(1 / p))
    set C_top : ℝ := NormedSpace.pConvexityConst p * C_s * (2 : ℝ) ^ (α + 1 / p)
    have hCs_pos : 0 < C_s := Real.rpow_pos_of_pos (sub_pos.mpr h2neg_lt) _
    refine ⟨NormedSpace.pConvexityConst p * C_s + C_top, by positivity, fun x ↦ ?_⟩
    set L : ENNReal := b.lorentzNorm hX (fun k ↦ (k : ℝ) ^ α * b.rightDemocracy k) ⊤ x
    by_cases hL_top : L = ⊤
    · rw [hL_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
      exact le_top
    set M : ℝ := L.toReal
    have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
    have hL_eq : L = ENNReal.ofReal M := (ENNReal.ofReal_toReal hL_top).symm
    have hpt_L : ∀ k : ℕ, 1 ≤ k →
        (k : ℝ) ^ α * b.rightDemocracy k * b.decreasingCoord hX (k - 1) x ≤ M := fun k hk ↦ by
      have h1 := ofReal_mul_le_approxClassSemiNorm_top
        (fun n ↦ if n = 0 then 0 else b.decreasingCoord hX (n - 1) x)
        (fun n ↦ (n : ℝ) ^ α * b.rightDemocracy n) hk
      rw [← b.lorentzNorm_def hX, ite_eq_right (by omega)] at h1
      have h2 : ENNReal.ofReal
          ((k : ℝ) ^ α * b.rightDemocracy k * b.decreasingCoord hX (k - 1) x) ≤
          ENNReal.ofReal M := h1.trans_eq hL_eq
      exact (ENNReal.ofReal_le_ofReal_iff hM_nn).mp h2
    obtain ⟨π, hπ⟩ := b.exists_isGreedyOrdering hX x
    have hdyadic_σ : ∀ r : ℕ,
        b.sigmaError (2 ^ r - 1) x ≤
          NormedSpace.pConvexityConst p * C_s * (2 : ℝ) ^ (-((r : ℝ) * α)) * M := fun r ↦ by
      have hterm : ∀ j : ℕ, r ≤ j →
          (b.rightDemocracy (2 ^ j) * b.decreasingCoord hX (2 ^ j - 1) x) ^ p ≤
            ((2 : ℝ) ^ (-((r : ℝ) * α * p)) * M ^ p) *
              ((2 : ℝ) ^ (-(α * p))) ^ (j - r) := fun j hrj ↦ by
        have h2j_pos : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ zero_lt_two
        have hkj := hpt_L (2 ^ j) h2j_pos
        have h2jα_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) ^ α := by
          have : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast h2j_pos
          positivity
        have hprod_le : b.rightDemocracy (2 ^ j) * b.decreasingCoord hX (2 ^ j - 1) x ≤
            (2 : ℝ) ^ (-((j : ℝ) * α)) * M := by
          have hdiv : b.rightDemocracy (2 ^ j) * b.decreasingCoord hX (2 ^ j - 1) x ≤
              M / ((2 ^ j : ℕ) : ℝ) ^ α :=
            (le_div_iff₀' h2jα_pos).mpr (by simpa only [mul_assoc] using hkj)
          refine hdiv.trans_eq ?_
          rw [div_eq_inv_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 j,
            ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two]
        have hpow := Real.rpow_le_rpow
          (mul_nonneg (b.rightDemocracy_nonneg hX _) (b.decreasingCoord_nonneg hX _ x))
          hprod_le hp.pos.le
        refine hpow.trans_eq ?_
        rw [Real.mul_rpow (by positivity) hM_nn, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(α * p))) (j - r), ← Real.rpow_mul zero_le_two]
        have hj_eq : (j : ℝ) = (r : ℝ) + ((j - r : ℕ) : ℝ) := by
          exact_mod_cast (Nat.add_sub_of_le hrj).symm
        calc (2 : ℝ) ^ (-((j : ℝ) * α) * p) * M ^ p
            = ((2 : ℝ) ^ (-((r : ℝ) * α * p)) * (2 : ℝ) ^ (-(α * p) * ((j - r : ℕ) : ℝ))) *
                M ^ p := by
              rw [← Real.rpow_add two_pos]; congr 2; rw [hj_eq]; ring
          _ = _ := by ring
      have htsum_geom :
          (∑' j : ℕ, if r ≤ j then
              ENNReal.ofReal ((b.rightDemocracy (2 ^ j) * b.decreasingCoord hX (2 ^ j - 1) x) ^ p)
            else 0) ≤
            ENNReal.ofReal
              ((2 : ℝ) ^ (-((r : ℝ) * α * p)) * M ^ p * (1 - (2 : ℝ) ^ (-(α * p)))⁻¹) := by
        have h1 :
            (∑' j : ℕ, if r ≤ j then
                ENNReal.ofReal ((b.rightDemocracy (2 ^ j) *
                  b.decreasingCoord hX (2 ^ j - 1) x) ^ p) else 0) ≤
              ENNReal.ofReal ((2 : ℝ) ^ (-((r : ℝ) * α * p)) * M ^ p) *
                ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(α * p))) ^ k) := by
          have hshift :
              (∑' j : ℕ, if r ≤ j then
                  ENNReal.ofReal ((b.rightDemocracy (2 ^ j) *
                    b.decreasingCoord hX (2 ^ j - 1) x) ^ p) else 0) =
                ∑' k : ℕ, ENNReal.ofReal ((b.rightDemocracy (2 ^ (r + k)) *
                  b.decreasingCoord hX (2 ^ (r + k) - 1) x) ^ p) := by
            have hs := CompleteLattice.summable.sum_add_tsum_nat_add'
              (f := fun j : ℕ ↦ if r ≤ j then
                ENNReal.ofReal ((b.rightDemocracy (2 ^ j) *
                  b.decreasingCoord hX (2 ^ j - 1) x) ^ p) else 0) (k := r)
            have hr0 : (∑ i ∈ Finset.range r, if r ≤ i then
                ENNReal.ofReal ((b.rightDemocracy (2 ^ i) *
                  b.decreasingCoord hX (2 ^ i - 1) x) ^ p) else 0) = 0 :=
              Finset.sum_eq_zero fun i hi ↦ ite_eq_right (not_le_of_gt (Finset.mem_range.mp hi))
            rw [hr0, zero_add] at hs; rw [← hs]
            exact tsum_congr fun k ↦ by rw [Nat.add_comm k r, ite_eq_left (Nat.le_add_right r k)]
          rw [hshift, ← ENNReal.tsum_mul_left]
          refine tsum_le_tsum fun k ↦ ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.rpow_nonneg hM_nn p))]
          simpa only [Nat.add_sub_cancel_left] using ENNReal.ofReal_le_ofReal
            (hterm (r + k) (Nat.le_add_right r k))
        have hgeom : (∑' k : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (-(α * p))) ^ k)) ≤
            ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(α * p)))⁻¹) := by
          rw [ENNReal.tsum_eq_iSup_nat]
          refine iSup_le fun R ↦ ?_
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ pow_nonneg h2neg_pos.le _)]
          exact ENNReal.ofReal_le_ofReal (sum_geom_le h2neg_pos.le h2neg_lt _)
        exact h1.trans ((mul_le_mul_right hgeom _).trans_eq
          (ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.rpow_nonneg hM_nn p))).symm)
      have hσ_enn := (sigmaError_two_pow_sub_one_rpow_le hX hp hu hπ r).trans
        ((mul_le_mul_right htsum_geom _).trans_eq
          (ENNReal.ofReal_mul (by positivity)).symm)
      have hσ_real : b.sigmaError (2 ^ r - 1) x ^ p ≤
          NormedSpace.pConvexityConst p ^ p *
            ((2 : ℝ) ^ (-((r : ℝ) * α * p)) * M ^ p * (1 - (2 : ℝ) ^ (-(α * p)))⁻¹) :=
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
          (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hM_nn p))
            (inv_nonneg.mpr (sub_pos.mpr h2neg_lt).le)))).mp hσ_enn
      have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (b.sigmaError_nonneg hX _ x) p)
        hσ_real (one_div_pos.mpr hp.pos).le
      rw [← Real.rpow_mul (b.sigmaError_nonneg hX _ x), mul_one_div_cancel hp.pos.ne',
        Real.rpow_one] at hroot
      refine hroot.trans_eq ?_
      have h1p_pos : 0 < 1 - (2 : ℝ) ^ (-(α * p)) := sub_pos.mpr h2neg_lt
      rw [Real.mul_rpow (by positivity) (mul_nonneg (mul_nonneg (by positivity)
            (Real.rpow_nonneg hM_nn p)) (inv_nonneg.mpr h1p_pos.le)),
        Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg hM_nn p))
          (inv_nonneg.mpr h1p_pos.le),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hM_nn p),
        ← Real.rpow_mul hAp_pos.le, ← Real.rpow_mul hM_nn, mul_one_div_cancel hp.pos.ne',
        Real.rpow_one, Real.rpow_one, ← Real.rpow_mul zero_le_two,
        Real.inv_rpow h1p_pos.le, ← Real.rpow_neg h1p_pos.le]
      have hexp : -((r : ℝ) * α * p) * (1 / p) = -((r : ℝ) * α) := by field_simp [hp.pos.ne']
      rw [hexp]; dsimp only [C_s]; ring
    have hx_norm : ‖x‖ ≤ NormedSpace.pConvexityConst p * C_s * M := by
      have h0 := hdyadic_σ 0
      have hσ0 : b.sigmaError 0 x = ‖x‖ := by
        refine le_antisymm (b.sigmaError_le_norm hX 0 x) ?_
        rw [b.sigmaError_def]
        refine le_csInf ⟨‖x‖, ∅, fun _ ↦ 0, Finset.card_empty, by simp⟩ ?_
        rintro _ ⟨A, c, hAc, rfl⟩
        rw [Finset.card_eq_zero.mp hAc, Finset.sum_empty, sub_zero]
      simpa [hσ0] using h0
    have hsemi_le : approxClassSemiNorm (fun n ↦ b.sigmaError n x)
        (WeightDilation.powerWeight α) ⊤ ≤ ENNReal.ofReal (C_top * M) := by
      rw [approxClassSemiNorm_top_le_iff]
      intro n hn
      let r : ℕ := Nat.log 2 n
      have hpow_le_n : 2 ^ r ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hn_lt_pow : n < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self one_lt_two n
      have hσ_ant : b.sigmaError n x ≤ b.sigmaError (2 ^ r - 1) x :=
        b.sigmaError_antitone hX x (by omega)
      have hnα : WeightDilation.powerWeight α n ≤ (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) * α) := by
        rw [WeightDilation.powerWeight_apply]
        calc (n : ℝ) ^ α ≤ ((2 ^ (r + 1) : ℕ) : ℝ) ^ α :=
              Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn_lt_pow.le) hα.le
          _ = (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) * α) := by
              rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 (r + 1),
                ← Real.rpow_mul zero_le_two]
      refine ENNReal.ofReal_le_ofReal ?_
      calc WeightDilation.powerWeight α n * b.sigmaError n x
          ≤ (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) * α) *
              (NormedSpace.pConvexityConst p * C_s * (2 : ℝ) ^ (-((r : ℝ) * α)) * M) :=
            mul_le_mul hnα (hσ_ant.trans (hdyadic_σ r)) (b.sigmaError_nonneg hX n x) (by positivity)
        _ ≤ C_top * M := by
            have h2pow : (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) * α) * (2 : ℝ) ^ (-((r : ℝ) * α)) =
                (2 : ℝ) ^ α := by
              rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
            have h2α_le : (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (α + 1 / p) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [one_div_pos.mpr hp.pos])
            have hLHS : (2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) * α) *
                (NormedSpace.pConvexityConst p * C_s * (2 : ℝ) ^ (-((r : ℝ) * α)) * M) =
                NormedSpace.pConvexityConst p * C_s *
                  ((2 : ℝ) ^ (((r + 1 : ℕ) : ℝ) * α) *
                    (2 : ℝ) ^ (-((r : ℝ) * α))) * M := by ring
            rw [hLHS, h2pow]
            dsimp only [C_top]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2α_le (mul_nonneg hAp_pos.le hCs_pos.le)) hM_nn
    rw [b.classicalApproxNorm_eq, b.approxNorm_def, approxClassNorm_def, hL_eq]
    calc ENNReal.ofReal ‖x‖ + approxClassSemiNorm (fun n ↦ b.sigmaError n x)
          (WeightDilation.powerWeight α) ⊤
        ≤ ENNReal.ofReal (NormedSpace.pConvexityConst p * C_s * M) +
            ENNReal.ofReal (C_top * M) := add_le_add (ENNReal.ofReal_le_ofReal hx_norm) hsemi_le
      _ = ENNReal.ofReal (NormedSpace.pConvexityConst p * C_s + C_top) * ENNReal.ofReal M := by
          rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hAp_pos.le hCs_pos.le) hM_nn)
              (mul_nonneg (by positivity) hM_nn),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  · set r₀ : ℝ := q.toReal
    have hr₀ : 0 < r₀ := ENNReal.toReal_pos hq.ne' hqt
    obtain ⟨C_H, hCH_pos, hCH⟩ := dyadic_tail_hardy_ennreal hp.pos hr₀ hα
    set C_blk : ℝ := 1 + (2 : ℝ) ^ ((α + 1 / p) * r₀ + 1)
    set C_tot : ℝ := NormedSpace.pConvexityConst p *
      (1 + (2 : ℝ) ^ (α * r₀)) ^ (1 / r₀) * C_H ^ (1 / r₀) * C_blk ^ (1 / r₀)
    have hCtot_pos : 0 < C_tot := by positivity
    refine ⟨2 * C_tot, by positivity, fun x ↦ ?_⟩
    obtain ⟨π, hπ⟩ := b.exists_isGreedyOrdering hX x
    let u : ℕ → ℝ := fun j ↦
      (2 : ℝ) ^ ((j : ℝ) * α) * b.rightDemocracy (2 ^ j) * b.decreasingCoord hX (2 ^ j - 1) x
    have hu_nn : ∀ j : ℕ, 0 ≤ u j := fun j ↦
      mul_nonneg (mul_nonneg (by positivity) (b.rightDemocracy_nonneg hX _))
        (b.decreasingCoord_nonneg hX _ x)
    have hσ_r_le : ∀ r : ℕ,
        ENNReal.ofReal (((2 : ℝ) ^ ((r : ℝ) * α) * b.sigmaError (2 ^ r - 1) x) ^ r₀) ≤
          ENNReal.ofReal (NormedSpace.pConvexityConst p ^ r₀) *
            (∑' j : ℕ, if r ≤ j then
                ENNReal.ofReal ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * α * p)) * u j ^ p)
              else 0) ^ (r₀ / p) := fun r ↦ by
      have h1 := sigmaError_two_pow_sub_one_rpow_le hX hp hu hπ r
      have hmul_2r := mul_le_mul_right h1 (ENNReal.ofReal ((2 : ℝ) ^ ((r : ℝ) * α * p)))
      have hLHS : ENNReal.ofReal ((2 : ℝ) ^ ((r : ℝ) * α * p)) *
          ENNReal.ofReal (b.sigmaError (2 ^ r - 1) x ^ p) =
          ENNReal.ofReal (((2 : ℝ) ^ ((r : ℝ) * α) * b.sigmaError (2 ^ r - 1) x) ^ p) := by
        rw [← ENNReal.ofReal_mul (by positivity),
          Real.mul_rpow (by positivity) (b.sigmaError_nonneg hX _ x),
          ← Real.rpow_mul zero_le_two]
      have hRHS_tsum :
          ENNReal.ofReal ((2 : ℝ) ^ ((r : ℝ) * α * p)) *
            (ENNReal.ofReal (NormedSpace.pConvexityConst p ^ p) *
              ∑' j : ℕ, if r ≤ j then
                ENNReal.ofReal ((b.rightDemocracy (2 ^ j) *
                  b.decreasingCoord hX (2 ^ j - 1) x) ^ p) else 0) =
            ENNReal.ofReal (NormedSpace.pConvexityConst p ^ p) *
              ∑' j : ℕ, if r ≤ j then
                ENNReal.ofReal ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * α * p)) * u j ^ p) else 0 := by
        rw [← mul_assoc, mul_comm (ENNReal.ofReal ((2 : ℝ) ^ ((r : ℝ) * α * p))), mul_assoc,
          ← ENNReal.tsum_mul_left]
        congr 1; refine tsum_congr fun j ↦ ?_
        split_ifs with hrj
        · rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp only [u]
          rw [Real.mul_rpow (mul_nonneg (by positivity) (b.rightDemocracy_nonneg hX _))
            (b.decreasingCoord_nonneg hX _ x),
            Real.mul_rpow (by positivity) (b.rightDemocracy_nonneg hX _),
            ← Real.rpow_mul zero_le_two]
          have hj_eq : (j : ℝ) = (r : ℝ) + ((j - r : ℕ) : ℝ) := by
            exact_mod_cast (Nat.add_sub_of_le hrj).symm
          calc (2 : ℝ) ^ ((r : ℝ) * α * p) *
                ((b.rightDemocracy (2 ^ j) * b.decreasingCoord hX (2 ^ j - 1) x) ^ p)
              = (2 : ℝ) ^ ((r : ℝ) * α * p) *
                  (b.rightDemocracy (2 ^ j) ^ p * b.decreasingCoord hX (2 ^ j - 1) x ^ p) := by
                rw [Real.mul_rpow (b.rightDemocracy_nonneg hX _) (b.decreasingCoord_nonneg hX _ x)]
            _ = ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * α * p)) * (2 : ℝ) ^ (((j : ℝ) * α) * p)) *
                  b.rightDemocracy (2 ^ j) ^ p * b.decreasingCoord hX (2 ^ j - 1) x ^ p := by
                rw [← Real.rpow_add two_pos]
                have hexp : -(((j - r : ℕ) : ℝ) * α * p) + (j : ℝ) * α * p =
                    (r : ℝ) * α * p := by rw [hj_eq]; ring
                rw [hexp]; ring
            _ = _ := by ring
        · simp
      rw [hLHS, hRHS_tsum] at hmul_2r
      have hpow := ENNReal.rpow_le_rpow hmul_2r (div_pos hr₀ hp.pos).le
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (mul_nonneg (by positivity)
          (b.sigmaError_nonneg hX _ x)) p) (div_pos hr₀ hp.pos).le,
        ← Real.rpow_mul (mul_nonneg (by positivity) (b.sigmaError_nonneg hX _ x)),
        ENNReal.mul_rpow_of_nonneg _ _ (div_pos hr₀ hp.pos).le,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (div_pos hr₀ hp.pos).le,
        ← Real.rpow_mul hAp_pos.le] at hpow
      have hexp : p * (r₀ / p) = r₀ := by field_simp [hp.pos.ne']
      rwa [hexp] at hpow
    have hnorm_r0 : ENNReal.ofReal (‖x‖ ^ r₀) ≤
        ENNReal.ofReal (NormedSpace.pConvexityConst p ^ r₀) *
          (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * α * p)) * u j ^ p)) ^ (r₀ / p) := by
      have h0 := hσ_r_le 0
      have hσ0 : b.sigmaError 0 x = ‖x‖ := by
        refine le_antisymm (b.sigmaError_le_norm hX 0 x) ?_
        rw [b.sigmaError_def]
        refine le_csInf ⟨‖x‖, ∅, fun _ ↦ 0, Finset.card_empty, by simp⟩ ?_
        rintro _ ⟨A, c, hAc, rfl⟩
        rw [Finset.card_eq_zero.mp hAc, Finset.sum_empty, sub_zero]
      simpa [hσ0] using h0
    have hsemi_r0 :
        (∑' n : ℕ+, ENNReal.ofReal (WeightDilation.powerWeight α n * b.sigmaError n x) ^ r₀ /
            (n : ENNReal)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (α * r₀) * NormedSpace.pConvexityConst p ^ r₀) *
            ∑' r : ℕ, (∑' j : ℕ, if r ≤ j then
                ENNReal.ofReal ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * α * p)) * u j ^ p)
              else 0) ^ (r₀ / p) := by
      have hfin_R : ∀ R : ℕ,
          (∑ k ∈ pnatIcc (2 ^ R - 1),
              ENNReal.ofReal (WeightDilation.powerWeight α k * b.sigmaError k x) ^ r₀ /
                (k : ENNReal)) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (α * r₀)) *
              ∑' r : ℕ,
                ENNReal.ofReal (((2 : ℝ) ^ ((r : ℝ) * α) * b.sigmaError (2 ^ r - 1) x) ^ r₀) :=
        fun R ↦ by
          have hreal := dyadic_rpow_sum_split (fun k ↦ (b.sigmaError k x) ^ r₀) R
            (fun k ↦ Real.rpow_nonneg (b.sigmaError_nonneg hX k x) r₀)
            (fun k₁ k₂ hk ↦ Real.rpow_le_rpow (b.sigmaError_nonneg hX k₂ x)
              (b.sigmaError_antitone hX x hk) hr₀.le) (mul_pos hα hr₀)
          have hLHS_eq :
              (∑ k ∈ pnatIcc (2 ^ R - 1),
                ENNReal.ofReal (WeightDilation.powerWeight α k * b.sigmaError k x) ^ r₀ /
                  (k : ENNReal)) =
              ENNReal.ofReal (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ R - 1),
                (k : ℝ) ^ (α * r₀) * (b.sigmaError k x) ^ r₀ / (k : ℝ)) := by
            rw [sum_pnatIcc (2 ^ R - 1) (fun n ↦ ENNReal.ofReal
                (WeightDilation.powerWeight α n * b.sigmaError n x) ^ r₀ / (n : ENNReal)),
              ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ div_nonneg (mul_nonneg (by positivity)
                (Real.rpow_nonneg (b.sigmaError_nonneg hX k x) r₀)) (Nat.cast_nonneg k))]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
            rw [WeightDilation.powerWeight_apply,
              ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by positivity)
                (b.sigmaError_nonneg hX k x)) hr₀.le,
              ENNReal.ofReal_div_of_pos hk_pos, ENNReal.ofReal_natCast,
              Real.mul_rpow (by positivity) (b.sigmaError_nonneg hX k x),
              ← Real.rpow_mul hk_pos.le]
          rw [hLHS_eq]
          refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_sum_of_nonneg (fun r _ ↦ mul_nonneg (by positivity)
              (Real.rpow_nonneg (b.sigmaError_nonneg hX _ x) r₀))]
          refine mul_le_mul_right ?_ _
          have hcongr_r :
              ∑ r ∈ Finset.range R, ENNReal.ofReal
                ((2 : ℝ) ^ ((r : ℝ) * (α * r₀)) * (b.sigmaError (2 ^ r - 1) x) ^ r₀) =
              ∑ r ∈ Finset.range R, ENNReal.ofReal
                (((2 : ℝ) ^ ((r : ℝ) * α) * b.sigmaError (2 ^ r - 1) x) ^ r₀) :=
            Finset.sum_congr rfl fun r _ ↦ by
              congr 1
              rw [Real.mul_rpow (by positivity) (b.sigmaError_nonneg hX _ x),
                ← Real.rpow_mul zero_le_two, mul_assoc]
          rw [hcongr_r]
          exact sum_le_tsum (Finset.range R)
      have htsum_sup :
          (∑' n : ℕ+, ENNReal.ofReal (WeightDilation.powerWeight α n * b.sigmaError n x) ^ r₀ /
              (n : ENNReal)) ≤
            ENNReal.ofReal ((2 : ℝ) ^ (α * r₀)) *
              ∑' r : ℕ,
                ENNReal.ofReal
                  (((2 : ℝ) ^ ((r : ℝ) * α) * b.sigmaError (2 ^ r - 1) x) ^ r₀) := by
        rw [tsum_eq_iSup_sum]
        refine iSup_le fun s ↦ ?_
        let N : ℕ := s.sup PNat.val
        have hs_sub : s ⊆ pnatIcc (2 ^ (N + 1) - 1) := fun k hk ↦ by
          rw [mem_pnatIcc]
          have hkN : (k : ℕ) ≤ N := Finset.le_sup (f := PNat.val) hk
          have hN_pow : N ≤ 2 ^ (N + 1) - 1 := by
            have := Nat.lt_two_pow_self (n := N + 1); omega
          exact hkN.trans hN_pow
        exact (Finset.sum_le_sum_of_subset hs_sub).trans (hfin_R (N + 1))
      refine htsum_sup.trans ?_
      calc ENNReal.ofReal ((2 : ℝ) ^ (α * r₀)) *
            ∑' r : ℕ, ENNReal.ofReal (((2 : ℝ) ^ ((r : ℝ) * α) * b.sigmaError (2 ^ r - 1) x) ^ r₀)
          ≤ ENNReal.ofReal ((2 : ℝ) ^ (α * r₀)) *
              ∑' r : ℕ, ENNReal.ofReal (NormedSpace.pConvexityConst p ^ r₀) *
                (∑' j : ℕ, if r ≤ j then
                    ENNReal.ofReal ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * α * p)) * u j ^ p)
                  else 0) ^ (r₀ / p) := mul_le_mul_right (tsum_le_tsum hσ_r_le) _
        _ = _ := by
            rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hsum_both :
        ENNReal.ofReal (‖x‖ ^ r₀) +
          (∑' n : ℕ+, ENNReal.ofReal (WeightDilation.powerWeight α n * b.sigmaError n x) ^ r₀ /
              (n : ENNReal)) ≤
          ENNReal.ofReal (C_tot ^ r₀) *
            ∑' k : ℕ+, ENNReal.ofReal
              (((k : ℝ) ^ α * b.rightDemocracy k *
                b.decreasingCoord hX ((k : ℕ) - 1) x) ^ r₀) / (k : ENNReal) := by
      set H₁ : ENNReal :=
        (∑' j : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-((j : ℝ) * α * p)) * u j ^ p)) ^ (r₀ / p)
      set H₂ : ENNReal :=
        ∑' r : ℕ, (∑' j : ℕ, if r ≤ j then
            ENNReal.ofReal ((2 : ℝ) ^ (-(((j - r : ℕ) : ℝ) * α * p)) * u j ^ p)
          else 0) ^ (r₀ / p)
      set c₀ : ℝ := (1 + (2 : ℝ) ^ (α * r₀)) * NormedSpace.pConvexityConst p ^ r₀
      have hc₀_pos : 0 < c₀ := by positivity
      have h1 : ENNReal.ofReal (NormedSpace.pConvexityConst p ^ r₀) ≤ ENNReal.ofReal c₀ :=
        ENNReal.ofReal_le_ofReal (by
          dsimp only [c₀]
          nlinarith [Real.rpow_pos_of_pos two_pos (α * r₀), Real.rpow_pos_of_pos hAp_pos r₀])
      have h2 : ENNReal.ofReal ((2 : ℝ) ^ (α * r₀) * NormedSpace.pConvexityConst p ^ r₀) ≤
          ENNReal.ofReal c₀ :=
        ENNReal.ofReal_le_ofReal (by dsimp only [c₀]; linarith [Real.rpow_pos_of_pos hAp_pos r₀])
      have hcomb : ENNReal.ofReal (‖x‖ ^ r₀) +
          (∑' n : ℕ+, ENNReal.ofReal (WeightDilation.powerWeight α n * b.sigmaError n x) ^ r₀ /
              (n : ENNReal)) ≤ ENNReal.ofReal c₀ * (H₁ + H₂) := by
        calc _ ≤ ENNReal.ofReal c₀ * H₁ + ENNReal.ofReal c₀ * H₂ :=
              add_le_add (hnorm_r0.trans (mul_le_mul_left h1 _))
                (hsemi_r0.trans (mul_le_mul_left h2 _))
          _ = ENNReal.ofReal c₀ * (H₁ + H₂) := (mul_add _ _ _).symm
      have hhardy := hCH u hu_nn
      have hblk := b.dyadic_lorentz_block_sum_le hX hp hα hr₀ x
      calc _ ≤ ENNReal.ofReal c₀ * (H₁ + H₂) := hcomb
        _ ≤ ENNReal.ofReal c₀ * (ENNReal.ofReal C_H * ∑' j : ℕ, ENNReal.ofReal (u j ^ r₀)) :=
            mul_le_mul_right hhardy _
        _ ≤ ENNReal.ofReal c₀ * (ENNReal.ofReal C_H *
              (ENNReal.ofReal C_blk * ∑' k : ℕ+, ENNReal.ofReal
                (((k : ℝ) ^ α * b.rightDemocracy k *
                  b.decreasingCoord hX ((k : ℕ) - 1) x) ^ r₀) / (k : ENNReal))) :=
            mul_le_mul_right (mul_le_mul_right hblk _) _
        _ = _ := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hc₀_pos.le,
              ← ENNReal.ofReal_mul (mul_nonneg hc₀_pos.le hCH_pos.le)]
            congr 2
            dsimp only [C_tot, c₀]
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow hAp_pos.le (by positivity),
              ← Real.rpow_mul (by positivity), ← Real.rpow_mul hCH_pos.le,
              ← Real.rpow_mul (by positivity), one_div_mul_cancel hr₀.ne',
              Real.rpow_one, Real.rpow_one, Real.rpow_one]
            ring
    have hroot_both := ENNReal.rpow_le_rpow hsum_both (one_div_pos.mpr hr₀).le
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hr₀).le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hr₀).le,
      ← Real.rpow_mul hCtot_pos.le, mul_one_div_cancel hr₀.ne', Real.rpow_one] at hroot_both
    have hnorm_bound : ENNReal.ofReal ‖x‖ ≤
        ENNReal.ofReal C_tot *
          b.lorentzNorm hX (fun k ↦ (k : ℝ) ^ α * b.rightDemocracy k) q x := by
      have hle1 : ENNReal.ofReal ‖x‖ ≤
          (ENNReal.ofReal (‖x‖ ^ r₀) +
            (∑' n : ℕ+, ENNReal.ofReal (WeightDilation.powerWeight α n * b.sigmaError n x) ^ r₀ /
                (n : ENNReal))) ^ (1 / r₀) := by
        calc ENNReal.ofReal ‖x‖
            = (ENNReal.ofReal (‖x‖ ^ r₀)) ^ (1 / r₀) := by
              rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hX.norm_nonneg x) r₀)
                (one_div_pos.mpr hr₀).le, ← Real.rpow_mul (hX.norm_nonneg x),
                mul_one_div_cancel hr₀.ne', Real.rpow_one]
          _ ≤ _ := ENNReal.rpow_le_rpow le_self_add (one_div_pos.mpr hr₀).le
      refine hle1.trans (hroot_both.trans_eq ?_)
      rw [b.lorentzNorm_def, approxClassSemiNorm_of_ne_top _ _ hqt]
      congr 2
      exact tsum_congr fun k ↦ by
        simp only [Nat.ne_of_gt k.pos, ↓reduceIte]
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (b.rightDemocracy_nonneg hX k)) (b.decreasingCoord_nonneg hX _ x)) hr₀.le]
    have hsemi_bound :
        approxClassSemiNorm (fun n ↦ b.sigmaError n x) (WeightDilation.powerWeight α) q ≤
          ENNReal.ofReal C_tot *
            b.lorentzNorm hX (fun k ↦ (k : ℝ) ^ α * b.rightDemocracy k) q x := by
      rw [approxClassSemiNorm_of_ne_top _ _ hqt]
      refine (ENNReal.rpow_le_rpow le_add_self (one_div_pos.mpr hr₀).le).trans
        (hroot_both.trans_eq ?_)
      rw [b.lorentzNorm_def, approxClassSemiNorm_of_ne_top _ _ hqt]
      congr 2
      exact tsum_congr fun k ↦ by
        simp only [Nat.ne_of_gt k.pos, ↓reduceIte]
        rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (b.rightDemocracy_nonneg hX k)) (b.decreasingCoord_nonneg hX _ x)) hr₀.le]
    rw [b.classicalApproxNorm_eq, b.approxNorm_def, approxClassNorm_def]
    calc ENNReal.ofReal ‖x‖ +
          approxClassSemiNorm (fun n ↦ b.sigmaError n x) (WeightDilation.powerWeight α) q
        ≤ ENNReal.ofReal C_tot *
            b.lorentzNorm hX (fun k ↦ (k : ℝ) ^ α * b.rightDemocracy k) q x +
          ENNReal.ofReal C_tot *
            b.lorentzNorm hX (fun k ↦ (k : ℝ) ^ α * b.rightDemocracy k) q x :=
          add_le_add hnorm_bound hsemi_bound
      _ = ENNReal.ofReal (2 * C_tot) *
            b.lorentzNorm hX (fun k ↦ (k : ℝ) ^ α * b.rightDemocracy k) q x := by
          rw [← add_mul, ← ENNReal.ofReal_add hCtot_pos.le hCtot_pos.le]
          congr 2; ring

/-- Quantitative `p`-Banach lower GHN embedding: for any `K_u`-unconditional Markushevich basis in
a `p`-subadditive quasi-normed space whose left democracy function `h_l` is `d`-doubling (`d ≥ 1`),
any `α > 0`, and any `q ∈ (0, ∞]`,
`\mathcal{A}_q^α(b, X) ↪ ℓ^q_{k^α h_l(k)}(b, X)`. -/
theorem pBanach_hasClassEmbedding_classicalApprox_lorentz_leftDemocracy {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Norm X] [UniformSpace X] [Bornology X]
    {b : MarkushevichBasis 𝕜 X} {K p K_u d α : ℝ} {q : ENNReal}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (hu : b.IsUnconditionalWith K_u) (hd : 1 ≤ d)
    (hdoub : ∀ m : ℕ, 1 ≤ m → b.leftDemocracy (2 * m) ≤ d * b.leftDemocracy m)
    (hα : 0 < α) (hq : 0 < q) :
    HasClassEmbedding
      (fun x ↦ b.classicalApproxNorm α q x)
      (fun x ↦ b.lorentzNorm hX (fun k ↦ (k : ℝ) ^ α * b.leftDemocracy k) q x) := by
  rw [hasClassEmbedding_iff]
  obtain ⟨hKu0, _⟩ := (b.isUnconditionalWith_iff K_u).mp hu
  have hAp_pos : 0 < NormedSpace.pConvexityConst p := NormedSpace.pConvexityConst_pos hp.pos
  set C₀ : ℝ := d ^ 2 * ((4 : ℝ) ^ (1 / p) * (NormedSpace.pConvexityConst p) ^ 2 * K_u) *
    (3 : ℝ) ^ α
  have hC₀_pos : 0 < C₀ := by positivity
  have hpt_ge2 : ∀ (x : X) {k : ℕ}, 2 ≤ k →
      (k : ℝ) ^ α * b.leftDemocracy k * b.decreasingCoord hX (k - 1) x ≤
        C₀ * (WeightDilation.powerWeight α (k / 2) * b.sigmaError (k / 2) x) :=
    fun x {k} hk ↦ by
      have hm1 : 1 ≤ k / 2 := by omega
      have hk_le_3m : (k : ℝ) ≤ 3 * ((k / 2 : ℕ) : ℝ) := by
        have : k ≤ 3 * (k / 2) := by omega
        exact_mod_cast this
      have hkα_le : (k : ℝ) ^ α ≤ (3 : ℝ) ^ α * WeightDilation.powerWeight α (k / 2) := by
        rw [WeightDilation.powerWeight_apply, ← Real.mul_rpow (by norm_num)
          (Nat.cast_nonneg _)]
        exact Real.rpow_le_rpow (Nat.cast_nonneg k) hk_le_3m hα.le
      have hprod := decreasingCoord_mul_leftDemocracy_le_of_doubling hX hp hu hd hdoub x hk
      calc (k : ℝ) ^ α * b.leftDemocracy k * b.decreasingCoord hX (k - 1) x
          = (k : ℝ) ^ α * (b.decreasingCoord hX (k - 1) x * b.leftDemocracy k) := by ring
        _ ≤ ((3 : ℝ) ^ α * WeightDilation.powerWeight α (k / 2)) *
              (d ^ 2 * ((4 : ℝ) ^ (1 / p) * (NormedSpace.pConvexityConst p) ^ 2 * K_u) *
                b.sigmaError (k / 2) x) :=
            mul_le_mul hkα_le hprod
              (mul_nonneg (b.decreasingCoord_nonneg hX _ x) (b.leftDemocracy_nonneg hX k))
              (mul_nonneg (by positivity)
                ((WeightDilation.isDoublingWeight_powerWeight hα).isWeight.nonneg hm1))
        _ = C₀ * (WeightDilation.powerWeight α (k / 2) * b.sigmaError (k / 2) x) := by
            dsimp only [C₀]; ring
  by_cases hqt : q = ⊤
  · subst hqt
    refine ⟨max K_u C₀, lt_of_lt_of_le hKu0 (le_max_left _ _), fun x ↦ ?_⟩
    rw [b.lorentzNorm_def, approxClassSemiNorm_top_le_iff, b.classicalApproxNorm_eq,
      b.approxNorm_def, approxClassNorm_def]
    intro k hk
    rw [ite_eq_right (by omega)]
    by_cases hk2 : 2 ≤ k
    · calc ENNReal.ofReal ((k : ℝ) ^ α * b.leftDemocracy k * b.decreasingCoord hX (k - 1) x)
          ≤ ENNReal.ofReal (C₀ *
              (WeightDilation.powerWeight α (k / 2) * b.sigmaError (k / 2) x)) :=
            ENNReal.ofReal_le_ofReal (hpt_ge2 x hk2)
        _ = ENNReal.ofReal C₀ *
              ENNReal.ofReal (WeightDilation.powerWeight α (k / 2) * b.sigmaError (k / 2) x) :=
            ENNReal.ofReal_mul hC₀_pos.le
        _ ≤ ENNReal.ofReal (max K_u C₀) *
              approxClassSemiNorm (fun n ↦ b.sigmaError n x)
                (WeightDilation.powerWeight α) ⊤ :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _))
              (ofReal_mul_le_approxClassSemiNorm_top (fun n ↦ b.sigmaError n x)
                (WeightDilation.powerWeight α) (by omega : 1 ≤ k / 2))
        _ ≤ ENNReal.ofReal (max K_u C₀) *
              (ENNReal.ofReal ‖x‖ +
                approxClassSemiNorm (fun n ↦ b.sigmaError n x)
                  (WeightDilation.powerWeight α) ⊤) :=
            mul_le_mul_right le_add_self _
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      have h1 : ((1 : ℕ) : ℝ) ^ α * b.leftDemocracy 1 * b.decreasingCoord hX (1 - 1) x ≤
          K_u * ‖x‖ := by
        simpa [mul_comm] using decreasingCoord_zero_mul_leftDemocracy_one_le hX hu x
      calc ENNReal.ofReal (((1 : ℕ) : ℝ) ^ α * b.leftDemocracy 1 * b.decreasingCoord hX (1 - 1) x)
          ≤ ENNReal.ofReal (K_u * ‖x‖) := ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal K_u * ENNReal.ofReal ‖x‖ := ENNReal.ofReal_mul hKu0.le
        _ ≤ ENNReal.ofReal (max K_u C₀) * ENNReal.ofReal ‖x‖ :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
        _ ≤ ENNReal.ofReal (max K_u C₀) *
              (ENNReal.ofReal ‖x‖ +
                approxClassSemiNorm (fun n ↦ b.sigmaError n x)
                  (WeightDilation.powerWeight α) ⊤) :=
            mul_le_mul_right le_self_add _
  · set r₀ : ℝ := q.toReal
    have hr₀ : 0 < r₀ := ENNReal.toReal_pos hq.ne' hqt
    set C_fin : ℝ := max K_u (C₀ * (2 : ℝ) ^ (1 / r₀))
    have hCfin_pos : 0 < C_fin := lt_of_lt_of_le hKu0 (le_max_left _ _)
    refine ⟨(2 : ℝ) ^ (1 / r₀) * C_fin, by positivity, fun x ↦ ?_⟩
    have hsum_le :
        (∑' k : ℕ+, ENNReal.ofReal
            (((k : ℝ) ^ α * b.leftDemocracy k *
              if (k : ℕ) = 0 then 0 else b.decreasingCoord hX ((k : ℕ) - 1) x)) ^ r₀ /
              (k : ENNReal)) ≤
          ENNReal.ofReal (K_u ^ r₀) * ENNReal.ofReal (‖x‖ ^ r₀) +
            ENNReal.ofReal ((C₀ * (2 : ℝ) ^ (1 / r₀)) ^ r₀) *
              (∑' m : ℕ+, ENNReal.ofReal
                (WeightDilation.powerWeight α m * b.sigmaError m x) ^ r₀ / (m : ENNReal)) := by
      set f_term : ℕ+ → ENNReal := fun k ↦
        ENNReal.ofReal (((k : ℝ) ^ α * b.leftDemocracy k *
          if (k : ℕ) = 0 then 0 else b.decreasingCoord hX ((k : ℕ) - 1) x)) ^ r₀ / (k : ENNReal)
      set g_term : ℕ+ → ENNReal := fun m ↦
        ENNReal.ofReal (WeightDilation.powerWeight α m * b.sigmaError m x) ^ r₀ / (m : ENNReal)
      have hfin_N : ∀ N : ℕ,
          (∑ k ∈ pnatIcc (2 * N + 1), f_term k) ≤
            ENNReal.ofReal (K_u ^ r₀) * ENNReal.ofReal (‖x‖ ^ r₀) +
              ENNReal.ofReal (2 * C₀ ^ r₀) * ∑ m ∈ pnatIcc N, g_term m := fun N ↦ by
        rw [sum_pnatIcc (2 * N + 1) (fun n ↦
          ENNReal.ofReal (((n : ℝ) ^ α * b.leftDemocracy n *
            if n = 0 then 0 else b.decreasingCoord hX (n - 1) x)) ^ r₀ / (n : ENNReal)),
          sum_pnatIcc N (fun m ↦
            ENNReal.ofReal (WeightDilation.powerWeight α m * b.sigmaError m x) ^ r₀ /
              (m : ENNReal))]
        have hIcc_split : Finset.Icc (1 : ℕ) (2 * N + 1) =
            {1} ∪ (Finset.Icc (1 : ℕ) N).biUnion (fun m ↦ {2 * m, 2 * m + 1}) := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
            Finset.mem_insert]
          constructor
          · intro ⟨hk1, hkhi⟩
            by_cases hk_eq1 : k = 1
            · exact Or.inl hk_eq1
            · right; refine ⟨k / 2, ⟨by omega, by omega⟩, by omega⟩
          · rintro (rfl | ⟨m, ⟨hm1, hmN⟩, rfl | rfl⟩) <;> omega
        have hdisj1 : Disjoint ({1} : Finset ℕ)
            ((Finset.Icc (1 : ℕ) N).biUnion (fun m ↦ {2 * m, 2 * m + 1})) := by
          rw [Finset.disjoint_singleton_left]
          simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
          rintro ⟨m, ⟨hm1, _⟩, h1 | h2⟩ <;> omega
        have hdisj_bi : Pairwise (Disjoint on fun m : ℕ ↦ ({2 * m, 2 * m + 1} : Finset ℕ)) := by
          intro m₁ m₂ hne
          change Disjoint ({2 * m₁, 2 * m₁ + 1} : Finset ℕ) ({2 * m₂, 2 * m₂ + 1} : Finset ℕ)
          rw [Finset.disjoint_left]; intro k hk₁ hk₂
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk₁ hk₂
          rcases hk₁ with rfl | rfl <;> rcases hk₂ with h | h <;> omega
        rw [hIcc_split, Finset.sum_union hdisj1, Finset.sum_singleton,
          Finset.sum_biUnion (hdisj_bi.set_pairwise _)]
        refine add_le_add ?_ ?_
        · simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.cast_one, Real.one_rpow, one_mul,
            div_one]
          have h1 := decreasingCoord_zero_mul_leftDemocracy_one_le hX hu x
          rw [mul_comm] at h1
          have hpow := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h1) hr₀.le
          rwa [ENNReal.ofReal_mul hKu0.le, ENNReal.mul_rpow_of_nonneg _ _ hr₀.le,
            ENNReal.ofReal_rpow_of_nonneg hKu0.le hr₀.le,
            ENNReal.ofReal_rpow_of_nonneg (hX.norm_nonneg x) hr₀.le] at hpow
        · rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hne_pair : 2 * m ≠ 2 * m + 1 := by omega
          rw [Finset.sum_pair hne_pair]
          have hpair_bound : ∀ k : ℕ, 2 ≤ k → k / 2 = m → 2 * m ≤ k →
              ENNReal.ofReal (((k : ℝ) ^ α * b.leftDemocracy k *
                if k = 0 then 0 else b.decreasingCoord hX (k - 1) x)) ^ r₀ / (k : ENNReal) ≤
              ENNReal.ofReal (C₀ ^ r₀) *
                (ENNReal.ofReal (WeightDilation.powerWeight α m * b.sigmaError m x) ^ r₀ /
                  (m : ENNReal)) := fun k hk2 hdiv _h2mk ↦ by
            rw [ite_eq_right (by omega)]
            have hpt := hpt_ge2 x hk2
            rw [hdiv] at hpt
            have hpow := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hpt) hr₀.le
            rw [ENNReal.ofReal_mul hC₀_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hr₀.le,
              ENNReal.ofReal_rpow_of_nonneg hC₀_pos.le hr₀.le] at hpow
            have hmk : (m : ENNReal) ≤ (k : ENNReal) := by exact_mod_cast (by omega : m ≤ k)
            calc _ ≤ (ENNReal.ofReal (C₀ ^ r₀) *
                    ENNReal.ofReal (WeightDilation.powerWeight α m * b.sigmaError m x) ^ r₀) /
                    (k : ENNReal) := ENNReal.div_le_div_right hpow _
              _ ≤ (ENNReal.ofReal (C₀ ^ r₀) *
                    ENNReal.ofReal (WeightDilation.powerWeight α m * b.sigmaError m x) ^ r₀) /
                    (m : ENNReal) := ENNReal.div_le_div_left hmk _
              _ = _ := mul_div_assoc _ _ _
          have hb1 := hpair_bound (2 * m) (by omega) (by omega) le_rfl
          have hb2 := hpair_bound (2 * m + 1) (by omega) (by omega) (by omega)
          calc _ ≤ ENNReal.ofReal (C₀ ^ r₀) *
                  (ENNReal.ofReal (WeightDilation.powerWeight α m * b.sigmaError m x) ^ r₀ /
                    (m : ENNReal)) +
                ENNReal.ofReal (C₀ ^ r₀) *
                  (ENNReal.ofReal (WeightDilation.powerWeight α m * b.sigmaError m x) ^ r₀ /
                    (m : ENNReal)) := add_le_add hb1 hb2
            _ = _ := by
                rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
                congr 2; ring
      rw [tsum_eq_iSup_sum]
      refine iSup_le fun s ↦ ?_
      let N : ℕ := s.sup PNat.val
      have hs_sub : s ⊆ pnatIcc (2 * N + 1) := fun k hk ↦ by
        rw [mem_pnatIcc]
        have hkN : (k : ℕ) ≤ N := Finset.le_sup (f := PNat.val) hk
        omega
      have h2C : 2 * C₀ ^ r₀ = (C₀ * (2 : ℝ) ^ (1 / r₀)) ^ r₀ := by
        rw [Real.mul_rpow hC₀_pos.le (by positivity), ← Real.rpow_mul zero_le_two,
          one_div_mul_cancel hr₀.ne', Real.rpow_one, mul_comm]
      refine (Finset.sum_le_sum_of_subset hs_sub).trans ((hfin_N N).trans ?_)
      rw [h2C]
      exact add_le_add_right (mul_le_mul_right (sum_le_tsum (pnatIcc N)) _) _
    have hsum_Cfin :
        (∑' k : ℕ+, ENNReal.ofReal
            (((k : ℝ) ^ α * b.leftDemocracy k *
              if (k : ℕ) = 0 then 0 else b.decreasingCoord hX ((k : ℕ) - 1) x)) ^ r₀ /
              (k : ENNReal)) ≤
          ENNReal.ofReal (C_fin ^ r₀) *
            (ENNReal.ofReal ‖x‖ ^ r₀ +
              (∑' m : ℕ+, ENNReal.ofReal
                (WeightDilation.powerWeight α m * b.sigmaError m x) ^ r₀ / (m : ENNReal))) := by
      have h1 : ENNReal.ofReal (K_u ^ r₀) ≤ ENNReal.ofReal (C_fin ^ r₀) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hKu0.le (le_max_left _ _) hr₀.le)
      have h2 : ENNReal.ofReal ((C₀ * (2 : ℝ) ^ (1 / r₀)) ^ r₀) ≤ ENNReal.ofReal (C_fin ^ r₀) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) (le_max_right _ _) hr₀.le)
      calc _ ≤ ENNReal.ofReal (C_fin ^ r₀) * ENNReal.ofReal (‖x‖ ^ r₀) +
              ENNReal.ofReal (C_fin ^ r₀) *
                (∑' m : ℕ+, ENNReal.ofReal
                  (WeightDilation.powerWeight α m * b.sigmaError m x) ^ r₀ / (m : ENNReal)) :=
            hsum_le.trans (add_le_add (mul_le_mul_left h1 _) (mul_le_mul_left h2 _))
        _ = _ := by
            rw [← mul_add, ENNReal.ofReal_rpow_of_nonneg (hX.norm_nonneg x) hr₀.le]
    have hroot := ENNReal.rpow_le_rpow hsum_Cfin (one_div_pos.mpr hr₀).le
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hr₀).le,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_pos.mpr hr₀).le,
      ← Real.rpow_mul hCfin_pos.le, mul_one_div_cancel hr₀.ne', Real.rpow_one] at hroot
    rw [b.lorentzNorm_def, approxClassSemiNorm_of_ne_top _ _ hqt,
      b.classicalApproxNorm_eq, b.approxNorm_def, approxClassNorm_def,
      approxClassSemiNorm_of_ne_top _ _ hqt]
    set A_x : ENNReal := ENNReal.ofReal ‖x‖
    set S_x : ENNReal :=
      ∑' m : ℕ+, ENNReal.ofReal (WeightDilation.powerWeight α m * b.sigmaError m x) ^ r₀ /
        (m : ENNReal)
    set B_x : ENNReal := S_x ^ (1 / r₀)
    have hBx_pow : B_x ^ r₀ = S_x := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hr₀.ne', ENNReal.rpow_one]
    have hAB : (A_x ^ r₀ + S_x) ^ (1 / r₀) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (1 / r₀)) * (A_x + B_x) := by
      have hsum2 : A_x ^ r₀ + S_x ≤ ENNReal.ofReal 2 * (A_x + B_x) ^ r₀ := by
        rw [← hBx_pow]
        calc A_x ^ r₀ + B_x ^ r₀
            ≤ (A_x + B_x) ^ r₀ + (A_x + B_x) ^ r₀ :=
              add_le_add (ENNReal.rpow_le_rpow le_self_add hr₀.le)
                (ENNReal.rpow_le_rpow le_add_self hr₀.le)
          _ = (1 + 1) * (A_x + B_x) ^ r₀ := by rw [add_mul, one_mul]
          _ = ENNReal.ofReal 2 * (A_x + B_x) ^ r₀ := by
              congr 1
              rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one zero_le_one]
              norm_num
      have hroot2 := ENNReal.rpow_le_rpow hsum2 (one_div_pos.mpr hr₀).le
      rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hr₀).le,
        ENNReal.ofReal_rpow_of_nonneg zero_le_two (one_div_pos.mpr hr₀).le,
        ← ENNReal.rpow_mul, mul_one_div_cancel hr₀.ne', ENNReal.rpow_one] at hroot2
    calc _ ≤ ENNReal.ofReal C_fin * (A_x ^ r₀ + S_x) ^ (1 / r₀) := hroot
      _ ≤ ENNReal.ofReal C_fin * (ENNReal.ofReal ((2 : ℝ) ^ (1 / r₀)) * (A_x + B_x)) :=
          mul_le_mul_right hAB _
      _ = ENNReal.ofReal ((2 : ℝ) ^ (1 / r₀) * C_fin) * (A_x + B_x) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hCfin_pos.le, mul_comm C_fin]

/-- Combined quantitative `p`-Banach Garrigós–Hernández–de Natividade Lorentz embeddings. -/
theorem pBanach_ghn_lorentz_approx_embeddings {𝕜 X : Type*} [RCLike 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [Norm X] [UniformSpace X] [Bornology X]
    {b : MarkushevichBasis 𝕜 X} {K p K_u d α : ℝ} {q : ENNReal}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (hu : b.IsUnconditionalWith K_u) (hd : 1 ≤ d)
    (hdoub : ∀ m : ℕ, 1 ≤ m → b.leftDemocracy (2 * m) ≤ d * b.leftDemocracy m)
    (hα : 0 < α) (hq : 0 < q) :
    HasClassEmbedding
        (fun x ↦ b.lorentzNorm hX (fun k ↦ (k : ℝ) ^ α * b.rightDemocracy k) q x)
        (fun x ↦ b.classicalApproxNorm α q x) ∧
      HasClassEmbedding
        (fun x ↦ b.classicalApproxNorm α q x)
        (fun x ↦ b.lorentzNorm hX (fun k ↦ (k : ℝ) ^ α * b.leftDemocracy k) q x) :=
  ⟨b.pBanach_hasClassEmbedding_lorentz_rightDemocracy_classicalApprox hX hp hu hα hq,
   b.pBanach_hasClassEmbedding_classicalApprox_lorentz_leftDemocracy hX hp hu hd hdoub hα hq⟩

end PBanachEmbeddings

/-! ### Section 2: General quasi-Banach GHN Lorentz embeddings via Aoki–Rolewicz transfer -/

section QuasiBanachEmbeddings

private def ofX {X : Type*} (N : X → ℝ) (x : X) : WithRenorm X N := x

private def toX {X : Type*} {N : X → ℝ} (x : WithRenorm X N) : X := x

private lemma norm_cmp {X : Type*} [Norm X] {N : X → ℝ} {c₁ c₂ : ℝ}
    (hlo : ∀ x : X, c₁ * ‖x‖ ≤ N x) (hhi : ∀ x : X, N x ≤ c₂ * ‖x‖)
    (y : WithRenorm X N) (x : X) (heq : toX y = x) : c₁ * ‖x‖ ≤ ‖y‖ ∧ ‖y‖ ≤ c₂ * ‖x‖ := by
  rw [show ‖y‖ = N x from heq ▸ WithRenorm.norm_eq N y]
  exact ⟨hlo x, hhi x⟩

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
  [UniformSpace X] [Bornology X]

/-- Upper Garrigós–Hernández–de Natividade Lorentz embedding in an arbitrary quasi-Banach space:
for any unconditional Markushevich basis `b` in a `K`-quasi-normed space `X`, any `α > 0`, and any
`q ∈ (0, ∞]`, `ℓ^q_{k^α h_r(k)}(b, X) ↪ \mathcal{A}_q^α(b, X)`. -/
theorem hasClassEmbedding_lorentz_rightDemocracy_classicalApprox
    {b : MarkushevichBasis 𝕜 X} {K α : ℝ} {q : ENNReal}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hu : b.IsUnconditional)
    (hα : 0 < α) (hq : 0 < q) :
    HasClassEmbedding
      (fun x ↦ b.lorentzNorm hX (fun k ↦ (k : ℝ) ^ α * b.rightDemocracy k) q x)
      (fun x ↦ b.classicalApproxNorm α q x) := by
  rw [hasClassEmbedding_iff]
  let N : X → ℝ := WithRenorm.aokiRolewiczNorm (X := X) K
  let c₁ : ℝ := (4 : ℝ) ^ (-(1 / NormedSpace.aokiRolewiczExponent K))
  have hc₁ : 0 < c₁ := by positivity
  have hlo : ∀ x : X, c₁ * ‖x‖ ≤ N x := fun x ↦ hX.isQuasiNorm.le_pNormRenorm x
  have hhi : ∀ x : X, N x ≤ 1 * ‖x‖ := fun x ↦ by
    simpa only [one_mul] using hX.isQuasiNorm.pNormRenorm_le x
  let hX' := WithRenorm.isQuasiNormedSpace_aokiRolewicz (𝕜 := 𝕜) hX
  let hp' := WithRenorm.isPSubadditiveNorm_aokiRolewicz (𝕜 := 𝕜) hX
  let b' := WithRenorm.transferBasis N hX b hc₁ one_pos hlo hhi
  obtain ⟨K_u', hu'⟩ := b'.isUnconditional_iff.mp
    ((WithRenorm.isUnconditional_iff hX b hc₁ one_pos hlo hhi).mpr hu)
  obtain ⟨C', hC'_pos, hC'_le⟩ := (hasClassEmbedding_iff _ _).mp
    (b'.pBanach_hasClassEmbedding_lorentz_rightDemocracy_classicalApprox hX' hp' hu' hα hq)
  refine ⟨C' / c₁, div_pos hC'_pos hc₁, fun x ↦ ?_⟩
  let x' : WithRenorm X N := ofX N x
  have hr_le : ∀ k : ℕ, b'.rightDemocracy k ≤ b.rightDemocracy k := fun k ↦ by
    rw [b'.rightDemocracy_def, b.rightDemocracy_def]
    refine csSup_le ⟨0, ∅, fun _ ↦ 1, Nat.zero_le k,
      isUnitSign_const_one.isUnitSignOn _, by simp [hX'.norm_zero]⟩ ?_
    rintro _ ⟨A, ε, hAk, hε, rfl⟩
    have hnorm_le : ‖b'.indicatorSum ε A‖ ≤ ‖b.indicatorSum ε A‖ := by
      have hcmp := (norm_cmp hlo hhi (b'.indicatorSum ε A) (b.indicatorSum ε A)
        (by rw [b'.indicatorSum_def, b.indicatorSum_def]; rfl)).2
      simpa only [one_mul] using hcmp
    exact hnorm_le.trans (le_csSup (b.bddAbove_rightDemocracy_set hX k) ⟨A, ε, hAk, hε, rfl⟩)
  have hlor_le : b'.lorentzNorm hX' (fun k ↦ (k : ℝ) ^ α * b'.rightDemocracy k) q x' ≤
      b.lorentzNorm hX (fun k ↦ (k : ℝ) ^ α * b.rightDemocracy k) q x := by
    have hmono := b'.lorentzNorm_mono_weight hX' (C := 1) hq zero_le_one
      (w₁ := fun k ↦ (k : ℝ) ^ α * b'.rightDemocracy k)
      (w₂ := fun k ↦ (k : ℝ) ^ α * b.rightDemocracy k)
      (fun k _ ↦ by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (hr_le k) (by positivity)) x'
    rw [ENNReal.ofReal_one, one_mul] at hmono
    exact hmono.trans_eq (WithRenorm.lorentzNorm_transferBasis hX b hc₁ one_pos hlo hhi hX' _ q x)
  have hsigma_lo : ∀ n : ℕ, b.sigmaError n x ≤ c₁⁻¹ * b'.sigmaError n x' := fun n ↦ by
    rw [inv_mul_eq_div, le_div_iff₀' hc₁, b'.sigmaError_def]
    refine le_csInf ⟨‖x'‖, Finset.range n, fun _ ↦ 0, Finset.card_range n, by simp⟩ ?_
    rintro _ ⟨A, c, hAc, rfl⟩
    have hnorm : c₁ * ‖x - ∑ m ∈ A, c m • b m‖ ≤ ‖x' - ∑ m ∈ A, c m • b' m‖ :=
      (norm_cmp hlo hhi (x' - ∑ m ∈ A, c m • b' m) (x - ∑ m ∈ A, c m • b m) rfl).1
    refine (mul_le_mul_of_nonneg_left ?_ hc₁.le).trans hnorm
    rw [b.sigmaError_def]
    exact csInf_le ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ hX.norm_nonneg _⟩ ⟨A, c, hAc, rfl⟩
  have happrox_le : b.classicalApproxNorm α q x ≤
      ENNReal.ofReal c₁⁻¹ * b'.classicalApproxNorm α q x' := by
    rw [b.classicalApproxNorm_eq, b'.classicalApproxNorm_eq, b.approxNorm_def, b'.approxNorm_def,
      approxClassNorm_def, approxClassNorm_def, mul_add]
    refine add_le_add ?_ ?_
    · rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc₁.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [inv_mul_eq_div, le_div_iff₀' hc₁]
      exact (norm_cmp hlo hhi x' x rfl).1
    · exact approxClassSemiNorm_mono hq (inv_nonneg.mpr hc₁.le)
        (fun n hn ↦ (WeightDilation.isDoublingWeight_powerWeight hα).isWeight.nonneg hn)
        (fun n _ ↦ hsigma_lo n)
  calc b.classicalApproxNorm α q x
      ≤ ENNReal.ofReal c₁⁻¹ * b'.classicalApproxNorm α q x' := happrox_le
    _ ≤ ENNReal.ofReal c₁⁻¹ *
          (ENNReal.ofReal C' *
            b'.lorentzNorm hX' (fun k ↦ (k : ℝ) ^ α * b'.rightDemocracy k) q x') :=
        mul_le_mul_right (hC'_le x') _
    _ ≤ ENNReal.ofReal c₁⁻¹ *
          (ENNReal.ofReal C' *
            b.lorentzNorm hX (fun k ↦ (k : ℝ) ^ α * b.rightDemocracy k) q x) :=
        mul_le_mul_right (mul_le_mul_right hlor_le _) _
    _ = ENNReal.ofReal (C' / c₁) *
          b.lorentzNorm hX (fun k ↦ (k : ℝ) ^ α * b.rightDemocracy k) q x := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₁.le)]
        congr 2; ring

/-- Lower Garrigós–Hernández–de Natividade Lorentz embedding in an arbitrary quasi-Banach space:
for any unconditional Markushevich basis `b` in a `K`-quasi-normed space `X` whose left democracy
function `h_l` is doubling, any `α > 0`, and any `q ∈ (0, ∞]`,
`\mathcal{A}_q^α(b, X) ↪ ℓ^q_{k^α h_l(k)}(b, X)`. -/
theorem hasClassEmbedding_classicalApprox_lorentz_leftDemocracy
    {b : MarkushevichBasis 𝕜 X} {K α : ℝ} {q : ENNReal}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hu : b.IsUnconditional)
    (hdoub : ∃ d ≥ (1 : ℝ), ∀ m : ℕ, 1 ≤ m → b.leftDemocracy (2 * m) ≤ d * b.leftDemocracy m)
    (hα : 0 < α) (hq : 0 < q) :
    HasClassEmbedding
      (fun x ↦ b.classicalApproxNorm α q x)
      (fun x ↦ b.lorentzNorm hX (fun k ↦ (k : ℝ) ^ α * b.leftDemocracy k) q x) := by
  rw [hasClassEmbedding_iff]
  obtain ⟨d, hd1, hdoub_d⟩ := hdoub
  let N : X → ℝ := WithRenorm.aokiRolewiczNorm (X := X) K
  let c₁ : ℝ := (4 : ℝ) ^ (-(1 / NormedSpace.aokiRolewiczExponent K))
  have hc₁ : 0 < c₁ := by positivity
  have hc₁_le_one : c₁ ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (neg_nonpos.mpr (one_div_nonneg.mpr (NormedSpace.aokiRolewiczExponent_pos hX.one_le).le))
  have hlo : ∀ x : X, c₁ * ‖x‖ ≤ N x := fun x ↦ hX.isQuasiNorm.le_pNormRenorm x
  have hhi : ∀ x : X, N x ≤ 1 * ‖x‖ := fun x ↦ by
    simpa only [one_mul] using hX.isQuasiNorm.pNormRenorm_le x
  let hX' := WithRenorm.isQuasiNormedSpace_aokiRolewicz (𝕜 := 𝕜) hX
  let hp' := WithRenorm.isPSubadditiveNorm_aokiRolewicz (𝕜 := 𝕜) hX
  let b' := WithRenorm.transferBasis N hX b hc₁ one_pos hlo hhi
  obtain ⟨K_u', hu'⟩ := b'.isUnconditional_iff.mp
    ((WithRenorm.isUnconditional_iff hX b hc₁ one_pos hlo hhi).mpr hu)
  have hld_cmp : ∀ m : ℕ, c₁ * b.leftDemocracy m ≤ b'.leftDemocracy m ∧
      b'.leftDemocracy m ≤ b.leftDemocracy m := fun m ↦ by
    constructor
    · rw [b'.leftDemocracy_def]
      refine le_csInf ⟨‖b'.indicatorSum (fun _ ↦ 1) (Finset.range m)‖, Finset.range m,
        fun _ ↦ 1, (Finset.card_range m).ge, isUnitSign_const_one.isUnitSignOn _, rfl⟩ ?_
      rintro _ ⟨A, ε, hAm, hε, rfl⟩
      have hnorm : c₁ * ‖b.indicatorSum ε A‖ ≤ ‖b'.indicatorSum ε A‖ :=
        (norm_cmp hlo hhi (b'.indicatorSum ε A) (b.indicatorSum ε A)
          (by rw [b'.indicatorSum_def, b.indicatorSum_def]; rfl)).1
      refine (mul_le_mul_of_nonneg_left ?_ hc₁.le).trans hnorm
      rw [b.leftDemocracy_def]
      exact csInf_le (b.bddBelow_leftDemocracy_set hX m) ⟨A, ε, hAm, hε, rfl⟩
    · rw [b.leftDemocracy_def]
      refine le_csInf ⟨‖b.indicatorSum (fun _ ↦ 1) (Finset.range m)‖, Finset.range m,
        fun _ ↦ 1, (Finset.card_range m).ge, isUnitSign_const_one.isUnitSignOn _, rfl⟩ ?_
      rintro _ ⟨A, ε, hAm, hε, rfl⟩
      have hnorm : ‖b'.indicatorSum ε A‖ ≤ ‖b.indicatorSum ε A‖ := by
        have hcmp := (norm_cmp hlo hhi (b'.indicatorSum ε A) (b.indicatorSum ε A)
          (by rw [b'.indicatorSum_def, b.indicatorSum_def]; rfl)).2
        simpa only [one_mul] using hcmp
      have hle' : b'.leftDemocracy m ≤ ‖b'.indicatorSum ε A‖ := by
        rw [b'.leftDemocracy_def]
        exact csInf_le (b'.bddBelow_leftDemocracy_set hX' m) ⟨A, ε, hAm, hε, rfl⟩
      exact hle'.trans hnorm
  have hd'_ge : 1 ≤ d / c₁ := (one_le_div hc₁).mpr (hc₁_le_one.trans hd1)
  have hdoub' : ∀ m : ℕ, 1 ≤ m → b'.leftDemocracy (2 * m) ≤ (d / c₁) * b'.leftDemocracy m :=
    fun m hm ↦ by
      calc b'.leftDemocracy (2 * m)
          ≤ b.leftDemocracy (2 * m) := (hld_cmp (2 * m)).2
        _ ≤ d * b.leftDemocracy m := hdoub_d m hm
        _ = (d / c₁) * (c₁ * b.leftDemocracy m) := by field_simp [hc₁.ne']
        _ ≤ (d / c₁) * b'.leftDemocracy m :=
            mul_le_mul_of_nonneg_left (hld_cmp m).1 (zero_le_one.trans hd'_ge)
  obtain ⟨C', hC'_pos, hC'_le⟩ := (hasClassEmbedding_iff _ _).mp
    (b'.pBanach_hasClassEmbedding_classicalApprox_lorentz_leftDemocracy hX' hp' hu' hd'_ge hdoub'
      hα hq)
  refine ⟨C' / c₁, div_pos hC'_pos hc₁, fun x ↦ ?_⟩
  let x' : WithRenorm X N := ofX N x
  have hlor_le : b.lorentzNorm hX (fun k ↦ (k : ℝ) ^ α * b.leftDemocracy k) q x ≤
      ENNReal.ofReal c₁⁻¹ *
        b'.lorentzNorm hX' (fun k ↦ (k : ℝ) ^ α * b'.leftDemocracy k) q x' := by
    refine (WithRenorm.lorentzNorm_transferBasis hX b hc₁ one_pos hlo hhi hX' _ q x).symm.trans_le
      ?_
    exact b'.lorentzNorm_mono_weight hX' hq (inv_nonneg.mpr hc₁.le)
      (fun k _ ↦ by
        have h1 : b.leftDemocracy k ≤ c₁⁻¹ * b'.leftDemocracy k := by
          rw [inv_mul_eq_div, le_div_iff₀' hc₁]; exact (hld_cmp k).1
        calc (k : ℝ) ^ α * b.leftDemocracy k
            ≤ (k : ℝ) ^ α * (c₁⁻¹ * b'.leftDemocracy k) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = c₁⁻¹ * ((k : ℝ) ^ α * b'.leftDemocracy k) := by ring) x'
  have hsigma_hi : ∀ n : ℕ, b'.sigmaError n x' ≤ 1 * b.sigmaError n x := fun n ↦ by
    rw [one_mul, b.sigmaError_def]
    refine le_csInf ⟨‖x‖, Finset.range n, fun _ ↦ 0, Finset.card_range n, by simp⟩ ?_
    rintro _ ⟨A, c, hAc, rfl⟩
    have hnorm : ‖x' - ∑ m ∈ A, c m • b' m‖ ≤ ‖x - ∑ m ∈ A, c m • b m‖ := by
      have hcmp := (norm_cmp hlo hhi (x' - ∑ m ∈ A, c m • b' m) (x - ∑ m ∈ A, c m • b m) rfl).2
      simpa only [one_mul] using hcmp
    have hle' : b'.sigmaError n x' ≤ ‖x' - ∑ m ∈ A, c m • b' m‖ := by
      rw [b'.sigmaError_def]
      exact csInf_le ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ hX'.norm_nonneg _⟩ ⟨A, c, hAc, rfl⟩
    exact hle'.trans hnorm
  have happrox_hi : b'.classicalApproxNorm α q x' ≤ b.classicalApproxNorm α q x := by
    rw [b'.classicalApproxNorm_eq, b.classicalApproxNorm_eq, b'.approxNorm_def, b.approxNorm_def,
      approxClassNorm_def, approxClassNorm_def]
    refine add_le_add ?_ ?_
    · refine ENNReal.ofReal_le_ofReal ?_
      simpa only [one_mul] using (norm_cmp hlo hhi x' x rfl).2
    · have hm := approxClassSemiNorm_mono hq zero_le_one
        (fun n hn ↦ (WeightDilation.isDoublingWeight_powerWeight hα).isWeight.nonneg hn)
        (fun n _ ↦ hsigma_hi n)
      simpa only [ENNReal.ofReal_one, one_mul] using hm
  calc b.lorentzNorm hX (fun k ↦ (k : ℝ) ^ α * b.leftDemocracy k) q x
      ≤ ENNReal.ofReal c₁⁻¹ *
          b'.lorentzNorm hX' (fun k ↦ (k : ℝ) ^ α * b'.leftDemocracy k) q x' := hlor_le
    _ ≤ ENNReal.ofReal c₁⁻¹ * (ENNReal.ofReal C' * b'.classicalApproxNorm α q x') :=
        mul_le_mul_right (hC'_le x') _
    _ ≤ ENNReal.ofReal c₁⁻¹ * (ENNReal.ofReal C' * b.classicalApproxNorm α q x) :=
        mul_le_mul_right (mul_le_mul_right happrox_hi _) _
    _ = ENNReal.ofReal (C' / c₁) * b.classicalApproxNorm α q x := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₁.le)]
        congr 2; ring

/-- Garrigós–Hernández–de Natividade Lorentz embeddings: for any unconditional Markushevich
basis `b` in a `K`-quasi-normed space `X` whose left democracy function `h_l(m)` is doubling, and
every `α > 0` and `q ∈ (0, ∞]`,
`ℓ^q_{k^α h_r(k)}(b, X) ↪ \mathcal{A}_q^α(b, X) ↪ ℓ^q_{k^α h_l(k)}(b, X)`. -/
theorem ghn_lorentz_approx_embeddings
    {b : MarkushevichBasis 𝕜 X} {K α : ℝ} {q : ENNReal}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hu : b.IsUnconditional)
    (hdoub : ∃ d ≥ (1 : ℝ), ∀ m : ℕ, 1 ≤ m → b.leftDemocracy (2 * m) ≤ d * b.leftDemocracy m)
    (hα : 0 < α) (hq : 0 < q) :
    HasClassEmbedding
        (fun x ↦ b.lorentzNorm hX (fun k ↦ (k : ℝ) ^ α * b.rightDemocracy k) q x)
        (fun x ↦ b.classicalApproxNorm α q x) ∧
      HasClassEmbedding
        (fun x ↦ b.classicalApproxNorm α q x)
        (fun x ↦ b.lorentzNorm hX (fun k ↦ (k : ℝ) ^ α * b.leftDemocracy k) q x) :=
  ⟨b.hasClassEmbedding_lorentz_rightDemocracy_classicalApprox hX hu hα hq,
   b.hasClassEmbedding_classicalApprox_lorentz_leftDemocracy hX hu hdoub hα hq⟩

end QuasiBanachEmbeddings

end MarkushevichBasis

end GreedyBasis

/-! ### Section 3: Concrete evaluation and exponent-sharpness witnesses on `C₀(ℕ, ℝ)` -/

namespace ZeroAtInftyContinuousMap

/-- On `C₀(ℕ, ℝ)`, where `h_l(m) = h_r(m) = 1` for all `m ≥ 1`, the GHN Lorentz embeddings collapse
to the exact class equivalence `\mathcal{A}_q^α(C₀) ≈ ℓ^q_{k^α}(C₀)` for all `α > 0` and
`q ∈ (0, ∞]`. -/
theorem markushevichBasis_ghn_lorentz_embeddings {α : ℝ} {q : ENNReal}
    (hα : 0 < α) (hq : 0 < q) :
    GreedyBasis.HasClassEquiv
      (fun x ↦ markushevichBasis.classicalApproxNorm α q x)
      (fun x ↦ markushevichBasis.lorentzNorm
        (NormedSpace.IsQuasiNormedSpace.ofNormedSpace ℝ C₀(ℕ, ℝ))
        (WeightDilation.powerWeight α) q x) := by
  let hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace ℝ C₀(ℕ, ℝ)
  have hu : markushevichBasis.IsUnconditional :=
    markushevichBasis.isUnconditional_iff.mpr ⟨1, markushevichBasis_isUnconditionalWith_one⟩
  have hdoub : ∃ d ≥ (1 : ℝ), ∀ m : ℕ, 1 ≤ m →
      markushevichBasis.leftDemocracy (2 * m) ≤ d * markushevichBasis.leftDemocracy m :=
    ⟨1, le_rfl, fun m hm ↦ by
      rw [markushevichBasis_leftDemocracy_eq_one (by omega : 1 ≤ 2 * m),
        markushevichBasis_leftDemocracy_eq_one hm, one_mul]⟩
  obtain ⟨hup, hlo⟩ := markushevichBasis.ghn_lorentz_approx_embeddings hX hu hdoub hα hq
  have hl_eq : ∀ x : C₀(ℕ, ℝ),
      markushevichBasis.lorentzNorm hX
          (fun k ↦ (k : ℝ) ^ α * markushevichBasis.leftDemocracy k) q x =
        markushevichBasis.lorentzNorm hX (WeightDilation.powerWeight α) q x := fun x ↦ by
    rw [markushevichBasis.lorentzNorm_def, markushevichBasis.lorentzNorm_def]
    exact GreedyBasis.approxClassSemiNorm_congr (fun _ _ ↦ rfl) fun k hk ↦ by
      rw [markushevichBasis_leftDemocracy_eq_one hk, mul_one,
        WeightDilation.powerWeight_apply]
  have hr_eq : ∀ x : C₀(ℕ, ℝ),
      markushevichBasis.lorentzNorm hX
          (fun k ↦ (k : ℝ) ^ α * markushevichBasis.rightDemocracy k) q x =
        markushevichBasis.lorentzNorm hX (WeightDilation.powerWeight α) q x := fun x ↦ by
    rw [markushevichBasis.lorentzNorm_def, markushevichBasis.lorentzNorm_def]
    exact GreedyBasis.approxClassSemiNorm_congr (fun _ _ ↦ rfl) fun k hk ↦ by
      rw [markushevichBasis_rightDemocracy_eq_one hk, mul_one,
        WeightDilation.powerWeight_apply]
  rw [GreedyBasis.hasClassEquiv_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC, hle⟩ := (GreedyBasis.hasClassEmbedding_iff _ _).mp hlo
    exact (GreedyBasis.hasClassEmbedding_iff _ _).mpr
      ⟨C, hC, fun x ↦ (hl_eq x).symm.trans_le (hle x)⟩
  · obtain ⟨C, hC, hle⟩ := (GreedyBasis.hasClassEmbedding_iff _ _).mp hup
    exact (GreedyBasis.hasClassEmbedding_iff _ _).mpr
      ⟨C, hC, fun x ↦ (hle x).trans_eq (by rw [hr_eq x])⟩

/-- Exponent-sharpness counterexample on `C₀(ℕ, ℝ)`: for any `0 < α < β` and `q ∈ (0, ∞]`, the
approximation class `\mathcal{A}_q^α(C₀)` does **not** continuously embed into the strictly smaller
Lorentz class `ℓ^q_{k^β}(C₀)`. -/
theorem markushevichBasis_not_hasClassEmbedding_classicalApprox_lorentz_gt
    {α β : ℝ} {q : ENNReal} (hα : 0 < α) (hαβ : α < β) (hq : 0 < q) :
    ¬ GreedyBasis.HasClassEmbedding
        (fun x ↦ markushevichBasis.classicalApproxNorm α q x)
        (fun x ↦ markushevichBasis.lorentzNorm
          (NormedSpace.IsQuasiNormedSpace.ofNormedSpace ℝ C₀(ℕ, ℝ))
          (WeightDilation.powerWeight β) q x) := by
  let hX := NormedSpace.IsQuasiNormedSpace.ofNormedSpace ℝ C₀(ℕ, ℝ)
  have hβ : 0 < β := hα.trans hαβ
  rw [GreedyBasis.hasClassEmbedding_iff]
  rintro ⟨C, hC_pos, hC_emb⟩
  let xVec : ℕ → C₀(ℕ, ℝ) := fun N ↦ markushevichBasis.unsignedIndicatorSum (Finset.range N)
  have hx_norm : ∀ {N : ℕ}, 1 ≤ N → ‖xVec N‖ = 1 := fun {N} hN ↦ by
    refine le_antisymm ((norm_le zero_le_one).2 fun i ↦ ?_) ?_
    · dsimp only [xVec]
      rw [GreedyBasis.MarkushevichBasis.unsignedIndicatorSum_def, coe_sum, Finset.sum_apply]
      have hterm : ∀ n ∈ Finset.range N, (markushevichBasis n) i = if n = i then 1 else 0 :=
        fun n _ ↦ by
          rw [markushevichBasis_apply, single_apply]
          by_cases h : i = n
          · subst h; simp
          · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs <;> simp
    · calc (1 : ℝ) = ‖xVec N 0‖ := by
            dsimp only [xVec]
            rw [GreedyBasis.MarkushevichBasis.unsignedIndicatorSum_def, coe_sum, Finset.sum_apply]
            have hterm : ∀ n ∈ Finset.range N, (markushevichBasis n) 0 = if n = 0 then 1 else 0 :=
              fun n _ ↦ by
                rw [markushevichBasis_apply, single_apply]
                by_cases h : n = 0
                · subst h; simp
                · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
            rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
              ite_eq_left (Finset.mem_range.mpr (by omega))]
            simp
        _ ≤ ‖xVec N‖ := norm_coe_le_norm (xVec N) 0
  have hx_dec : ∀ (N i : ℕ),
      markushevichBasis.decreasingCoord hX i (xVec N) = if i < N then 1 else 0 := fun N i ↦ by
    have hcoord : ∀ j : ℕ,
        markushevichBasis.coord j (xVec N) = if j < N then 1 else 0 := fun j ↦ by
      dsimp only [xVec]
      rw [GreedyBasis.MarkushevichBasis.unsignedIndicatorSum_def, map_sum]
      have hterm : ∀ n ∈ Finset.range N,
          markushevichBasis.coord j (markushevichBasis n) = if n = j then 1 else 0 := fun n _ ↦ by
        rw [markushevichBasis.biorthogonal]
        by_cases h : j = n
        · subst h; simp
        · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [Finset.mem_range]
    have hπ : markushevichBasis.IsGreedyOrdering (xVec N) id := by
      rw [markushevichBasis.isGreedyOrdering_iff]
      refine ⟨Function.injective_id, fun n _ ↦ ⟨n, rfl⟩, fun a b hab ↦ ?_⟩
      simp only [id_eq, hcoord]
      split_ifs with h1 h2 h2 <;> simp
      omega
    rw [markushevichBasis.decreasingCoord_eq_of_isGreedyOrdering hX hπ i, id_eq, hcoord]
    split_ifs <;> simp
  have hx_σ_zero : ∀ {N n : ℕ}, N ≤ n → markushevichBasis.sigmaError n (xVec N) = 0 :=
    fun {N n} hNn ↦ by
      have hcard : (Finset.range N).card ≤ n := (Finset.card_range N).trans_le hNn
      simpa only [xVec, GreedyBasis.MarkushevichBasis.unsignedIndicatorSum_def, one_smul] using
        markushevichBasis.sigmaError_eq_zero_of_card_le hX hcard (fun _ : ℕ ↦ (1 : ℝ))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexists_pow : ∀ B : ℝ, ∃ R : ℕ, 2 ≤ R ∧ max 2 B < (2 : ℝ) ^ ((R : ℝ) * (β - α)) :=
    fun B ↦ by
      set B₀ : ℝ := max 2 B
      have hB₀_pos : 0 < B₀ := lt_of_lt_of_le two_pos (le_max_left _ _)
      have hlogB_nn : 0 ≤ Real.log B₀ :=
        Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
      obtain ⟨R, hR⟩ := exists_nat_gt ((Real.log B₀ / Real.log 2) / (β - α) + 2)
      have hR2 : 2 ≤ R := by
        have hnn : 0 ≤ (Real.log B₀ / Real.log 2) / (β - α) :=
          div_nonneg (div_nonneg hlogB_nn hlog2_pos.le) (sub_pos.mpr hαβ).le
        have : (2 : ℝ) < (R : ℝ) := by linarith
        exact_mod_cast this.le
      refine ⟨R, hR2, ?_⟩
      have h1 : Real.log B₀ / Real.log 2 < (R : ℝ) * (β - α) := by
        have := (div_lt_iff₀ (sub_pos.mpr hαβ)).mp (by linarith :
          (Real.log B₀ / Real.log 2) / (β - α) < (R : ℝ))
        linarith
      have h2 : Real.log B₀ < Real.log ((2 : ℝ) ^ ((R : ℝ) * (β - α))) := by
        rw [Real.log_rpow two_pos, mul_comm]
        exact (div_lt_iff₀' hlog2_pos).mp h1
      exact (Real.log_lt_log_iff hB₀_pos (by positivity)).mp h2
  by_cases hqt : q = ⊤
  · subst hqt
    obtain ⟨R, _, hgt⟩ := hexists_pow (2 * C)
    let N : ℕ := 2 ^ R
    have hN1 : 1 ≤ N := Nat.one_le_pow _ _ zero_lt_two
    have happ_le : markushevichBasis.classicalApproxNorm α ⊤ (xVec N) ≤
        ENNReal.ofReal (2 * (N : ℝ) ^ α) := by
      rw [markushevichBasis.classicalApproxNorm_eq, markushevichBasis.approxNorm_def,
        GreedyBasis.approxClassNorm_def, hx_norm hN1]
      have hsemi : GreedyBasis.approxClassSemiNorm
          (fun n ↦ markushevichBasis.sigmaError n (xVec N)) (WeightDilation.powerWeight α) ⊤ ≤
          ENNReal.ofReal ((N : ℝ) ^ α) := by
        rw [GreedyBasis.approxClassSemiNorm_top_le_iff]
        intro n _
        by_cases hnN : n < N
        · refine ENNReal.ofReal_le_ofReal ?_
          rw [WeightDilation.powerWeight_apply]
          have hσ1 : markushevichBasis.sigmaError n (xVec N) ≤ 1 :=
            (markushevichBasis.sigmaError_le_norm hX n (xVec N)).trans_eq (hx_norm hN1)
          calc (n : ℝ) ^ α * markushevichBasis.sigmaError n (xVec N)
              ≤ (N : ℝ) ^ α * 1 := mul_le_mul
                  (Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnN.le) hα.le) hσ1
                  (markushevichBasis.sigmaError_nonneg hX n _) (by positivity)
            _ = (N : ℝ) ^ α := mul_one _
        · rw [hx_σ_zero (not_lt.mp hnN), mul_zero, ENNReal.ofReal_zero]
          exact bot_le
      have h1N : (1 : ℝ) ≤ (N : ℝ) ^ α :=
        Real.one_le_rpow (by exact_mod_cast hN1) hα.le
      calc ENNReal.ofReal 1 + GreedyBasis.approxClassSemiNorm
            (fun n ↦ markushevichBasis.sigmaError n (xVec N)) (WeightDilation.powerWeight α) ⊤
          ≤ ENNReal.ofReal ((N : ℝ) ^ α) + ENNReal.ofReal ((N : ℝ) ^ α) :=
            add_le_add (ENNReal.ofReal_le_ofReal h1N) hsemi
        _ = ENNReal.ofReal (2 * (N : ℝ) ^ α) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have hlor_ge : ENNReal.ofReal ((N : ℝ) ^ β) ≤
        markushevichBasis.lorentzNorm hX (WeightDilation.powerWeight β) ⊤ (xVec N) := by
      have hpt := GreedyBasis.ofReal_mul_le_approxClassSemiNorm_top
        (fun k ↦ if k = 0 then 0 else markushevichBasis.decreasingCoord hX (k - 1) (xVec N))
        (WeightDilation.powerWeight β) hN1
      rw [← markushevichBasis.lorentzNorm_def hX] at hpt
      simpa [show N ≠ 0 by omega, WeightDilation.powerWeight_apply, hx_dec N (N - 1),
        show N - 1 < N by omega] using hpt
    have hcomb := hlor_ge.trans ((hC_emb (xVec N)).trans (mul_le_mul_right happ_le _))
    rw [← ENNReal.ofReal_mul hC_pos.le] at hcomb
    have hreal : (N : ℝ) ^ β ≤ C * (2 * (N : ℝ) ^ α) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hratio : (N : ℝ) ^ (β - α) ≤ 2 * C := by
      rw [Real.rpow_sub hN_pos, div_le_iff₀ (by positivity)]
      linarith
    have hN_eq : (N : ℝ) ^ (β - α) = (2 : ℝ) ^ ((R : ℝ) * (β - α)) := by
      dsimp only [N]
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 R, ← Real.rpow_mul zero_le_two]
    linarith [le_max_right 2 (2 * C), hN_eq ▸ hratio]
  · set r₀ : ℝ := q.toReal
    have hr₀ : 0 < r₀ := ENNReal.toReal_pos hq.ne' hqt
    have hγ_α : 0 < α * r₀ := mul_pos hα hr₀
    have hγ_β : 0 < β * r₀ := mul_pos hβ hr₀
    set K_α : ℝ := (2 : ℝ) ^ (α * r₀) / ((2 : ℝ) ^ (α * r₀) - 1)
    have h2gt1 : 1 < (2 : ℝ) ^ (α * r₀) := Real.one_lt_rpow one_lt_two hγ_α
    have hKα_pos : 0 < K_α := div_pos (by positivity) (sub_pos.mpr h2gt1)
    set M_const : ℝ := (2 : ℝ) ^ (β + 1 / r₀) * C * (1 + K_α ^ (1 / r₀))
    obtain ⟨R, hR2, hgt⟩ := hexists_pow M_const
    let N : ℕ := 2 ^ R - 1
    have hN1 : 1 ≤ N := by
      have : 4 ≤ 2 ^ R := Nat.pow_le_pow_right zero_lt_two hR2
      omega
    have happ_le : markushevichBasis.classicalApproxNorm α q (xVec N) ≤
        ENNReal.ofReal ((1 + K_α ^ (1 / r₀)) * (2 : ℝ) ^ ((R : ℝ) * α)) := by
      rw [markushevichBasis.classicalApproxNorm_eq, markushevichBasis.approxNorm_def,
        GreedyBasis.approxClassNorm_def, hx_norm hN1]
      have hsemi_eq := GreedyBasis.approxClassSemiNorm_eq_finset_sum hq hqt
        (fun n hn ↦ (WeightDilation.isDoublingWeight_powerWeight hα).isWeight.nonneg hn)
        (fun n _ ↦ markushevichBasis.sigmaError_nonneg hX n (xVec N))
        (N := N) (fun n hn ↦ hx_σ_zero hn.le)
      rw [hsemi_eq]
      have hsum_le :
          ∑ n ∈ Finset.Icc (1 : ℕ) N,
            (WeightDilation.powerWeight α n * markushevichBasis.sigmaError n (xVec N)) ^ r₀ /
              (n : ℝ) ≤
            K_α * (2 : ℝ) ^ ((R : ℝ) * (α * r₀)) := by
        calc _ ≤ ∑ n ∈ Finset.Icc (1 : ℕ) N, (n : ℝ) ^ (α * r₀) / (n : ℝ) := by
              refine Finset.sum_le_sum fun n hn ↦ ?_
              have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
              have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
              have hσ1 : markushevichBasis.sigmaError n (xVec N) ≤ 1 :=
                (markushevichBasis.sigmaError_le_norm hX n (xVec N)).trans_eq (hx_norm hN1)
              rw [WeightDilation.powerWeight_apply]
              have hpow : ((n : ℝ) ^ α * markushevichBasis.sigmaError n (xVec N)) ^ r₀ ≤
                  (n : ℝ) ^ (α * r₀) := by
                calc ((n : ℝ) ^ α * markushevichBasis.sigmaError n (xVec N)) ^ r₀
                    ≤ ((n : ℝ) ^ α * 1) ^ r₀ := Real.rpow_le_rpow
                        (mul_nonneg (by positivity)
                          (markushevichBasis.sigmaError_nonneg hX n _))
                        (mul_le_mul_of_nonneg_left hσ1 (by positivity)) hr₀.le
                  _ = (n : ℝ) ^ (α * r₀) := by rw [mul_one, ← Real.rpow_mul hn_pos.le]
              exact div_le_div_of_nonneg_right hpow hn_pos.le
          _ ≤ K_α * (2 : ℝ) ^ ((R : ℝ) * (α * r₀)) :=
              GreedyBasis.dyadic_rpow_const_sum_le R hγ_α
      have hroot_le :
          (∑ n ∈ Finset.Icc (1 : ℕ) N,
            (WeightDilation.powerWeight α n * markushevichBasis.sigmaError n (xVec N)) ^ r₀ /
              (n : ℝ)) ^ (1 / r₀) ≤
            K_α ^ (1 / r₀) * (2 : ℝ) ^ ((R : ℝ) * α) := by
        have hnn : 0 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) N,
            (WeightDilation.powerWeight α n * markushevichBasis.sigmaError n (xVec N)) ^ r₀ /
              (n : ℝ) :=
          Finset.sum_nonneg fun n hn ↦ div_nonneg (Real.rpow_nonneg (mul_nonneg
            ((WeightDilation.isDoublingWeight_powerWeight hα).isWeight.nonneg
              (Finset.mem_Icc.mp hn).1)
            (markushevichBasis.sigmaError_nonneg hX n _)) r₀) (Nat.cast_nonneg n)
        have hpow := Real.rpow_le_rpow hnn hsum_le (one_div_pos.mpr hr₀).le
        refine hpow.trans_eq ?_
        rw [Real.mul_rpow hKα_pos.le (by positivity), ← Real.rpow_mul zero_le_two]
        congr 2; field_simp [hr₀.ne']
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ ((R : ℝ) * α) :=
        Real.one_le_rpow one_le_two (by positivity)
      calc ENNReal.ofReal 1 + ENNReal.ofReal
            ((∑ n ∈ Finset.Icc (1 : ℕ) N,
              (WeightDilation.powerWeight α n * markushevichBasis.sigmaError n (xVec N)) ^ r₀ /
                (n : ℝ)) ^ (1 / r₀))
          ≤ ENNReal.ofReal ((2 : ℝ) ^ ((R : ℝ) * α)) +
              ENNReal.ofReal (K_α ^ (1 / r₀) * (2 : ℝ) ^ ((R : ℝ) * α)) :=
            add_le_add (ENNReal.ofReal_le_ofReal h1_le) (ENNReal.ofReal_le_ofReal hroot_le)
        _ = ENNReal.ofReal ((1 + K_α ^ (1 / r₀)) * (2 : ℝ) ^ ((R : ℝ) * α)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have hlor_ge :
        ENNReal.ofReal ((2 : ℝ) ^ (-(β + 1 / r₀)) * (2 : ℝ) ^ ((R : ℝ) * β)) ≤
          markushevichBasis.lorentzNorm hX (WeightDilation.powerWeight β) q (xVec N) := by
      have hge := GreedyBasis.approxClassSemiNorm_ge_finset_sum hq hqt
        (fun k hk ↦ (WeightDilation.isDoublingWeight_powerWeight hβ).isWeight.nonneg hk)
        (err := fun k ↦ if k = 0 then 0 else markushevichBasis.decreasingCoord hX (k - 1) (xVec N))
        (fun k hk ↦ by simp [Nat.ne_of_gt hk, markushevichBasis.decreasingCoord_nonneg hX]) N
      rw [← markushevichBasis.lorentzNorm_def hX] at hge
      refine (ENNReal.ofReal_le_ofReal ?_).trans hge
      have hsub : Finset.Icc (2 ^ (R - 1) : ℕ) N ⊆ Finset.Icc (1 : ℕ) N := fun k hk ↦ by
        obtain ⟨hklo, hkhi⟩ := Finset.mem_Icc.mp hk
        have : 1 ≤ 2 ^ (R - 1) := Nat.one_le_pow _ _ zero_lt_two
        exact Finset.mem_Icc.mpr ⟨this.trans hklo, hkhi⟩
      have hcard : (Finset.Icc (2 ^ (R - 1) : ℕ) N).card = 2 ^ (R - 1) := by
        rw [Nat.card_Icc]
        have _h1 : 1 ≤ 2 ^ (R - 1) := Nat.one_le_pow _ _ zero_lt_two
        have h2 : 2 ^ R = 2 * 2 ^ (R - 1) := by
          conv_lhs => rw [show R = (R - 1) + 1 by omega, pow_succ']
        dsimp only [N]; omega
      have hslice_ge :
          (2 : ℝ) ^ (-1 : ℝ) * (2 : ℝ) ^ (((R - 1 : ℕ) : ℝ) * (β * r₀)) ≤
            ∑ k ∈ Finset.Icc (1 : ℕ) N,
              (WeightDilation.powerWeight β k *
                (if k = 0 then 0 else
                  markushevichBasis.decreasingCoord hX (k - 1) (xVec N))) ^ r₀ / (k : ℝ) := by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (f := fun k ↦ (WeightDilation.powerWeight β k *
            (if k = 0 then 0 else
              markushevichBasis.decreasingCoord hX (k - 1) (xVec N))) ^ r₀ / (k : ℝ))
          fun k hk _ ↦ div_nonneg (Real.rpow_nonneg (mul_nonneg
            ((WeightDilation.isDoublingWeight_powerWeight hβ).isWeight.nonneg
              (Finset.mem_Icc.mp hk).1)
            (by split_ifs <;> simp [markushevichBasis.decreasingCoord_nonneg hX])) r₀)
            (Nat.cast_nonneg k)
        refine le_trans ?_ h1
        have hpt : ∀ k ∈ Finset.Icc (2 ^ (R - 1) : ℕ) N,
            ((2 : ℝ) ^ (((R - 1 : ℕ) : ℝ) * (β * r₀))) / ((2 ^ R : ℕ) : ℝ) ≤
              (WeightDilation.powerWeight β k *
                (if k = 0 then 0 else
                  markushevichBasis.decreasingCoord hX (k - 1) (xVec N))) ^ r₀ / (k : ℝ) :=
          fun k hk ↦ by
            obtain ⟨hklo, hkhi⟩ := Finset.mem_Icc.mp hk
            have hk1 : 1 ≤ k := (Nat.one_le_pow _ _ zero_lt_two).trans hklo
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
            have hk_lt : k - 1 < N := by omega
            have hk_le_2R : (k : ℝ) ≤ ((2 ^ R : ℕ) : ℝ) := by
              have : k ≤ 2 ^ R := by dsimp only [N] at hkhi; omega
              exact_mod_cast this
            rw [WeightDilation.powerWeight_apply, ite_eq_right (by omega),
              hx_dec N (k - 1), ite_eq_left hk_lt, mul_one, ← Real.rpow_mul hk_pos.le]
            have hpow : (2 : ℝ) ^ (((R - 1 : ℕ) : ℝ) * (β * r₀)) ≤ (k : ℝ) ^ (β * r₀) := by
              have hbase : ((2 ^ (R - 1) : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hklo
              calc (2 : ℝ) ^ (((R - 1 : ℕ) : ℝ) * (β * r₀))
                  = ((2 ^ (R - 1) : ℕ) : ℝ) ^ (β * r₀) := by
                    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 (R - 1),
                      ← Real.rpow_mul zero_le_two]
                _ ≤ (k : ℝ) ^ (β * r₀) := Real.rpow_le_rpow (by positivity) hbase hγ_β.le
            exact div_le_div₀ (by positivity) hpow hk_pos hk_le_2R
        have hsum_pt := Finset.sum_le_sum hpt
        rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum_pt
        refine (le_of_eq ?_).trans hsum_pt
        have hpow_R : ((2 ^ R : ℕ) : ℝ) = 2 * ((2 ^ (R - 1) : ℕ) : ℝ) := by
          have : 2 ^ R = 2 * 2 ^ (R - 1) := by
            conv_lhs => rw [show R = (R - 1) + 1 by omega, pow_succ']
          exact_mod_cast this
        have hne : ((2 ^ (R - 1) : ℕ) : ℝ) ≠ 0 := by
          have : 1 ≤ 2 ^ (R - 1) := Nat.one_le_pow _ _ zero_lt_two
          positivity
        rw [hpow_R, show (2 : ℝ) ^ (-1 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
        field_simp [hne]
      have hroot := Real.rpow_le_rpow (by positivity) hslice_ge (one_div_pos.mpr hr₀).le
      refine (le_of_eq ?_).trans hroot
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      congr 1
      have hR_sub : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one]
      rw [hR_sub]; field_simp [hr₀.ne']; ring
    have hcomb := hlor_ge.trans ((hC_emb (xVec N)).trans (mul_le_mul_right happ_le _))
    rw [← ENNReal.ofReal_mul hC_pos.le] at hcomb
    have hreal : (2 : ℝ) ^ (-(β + 1 / r₀)) * (2 : ℝ) ^ ((R : ℝ) * β) ≤
        C * ((1 + K_α ^ (1 / r₀)) * (2 : ℝ) ^ ((R : ℝ) * α)) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
    have hratio : (2 : ℝ) ^ ((R : ℝ) * (β - α)) ≤ M_const := by
      have hsub_pow : (2 : ℝ) ^ ((R : ℝ) * (β - α)) =
          (2 : ℝ) ^ ((R : ℝ) * β) / (2 : ℝ) ^ ((R : ℝ) * α) := by
        rw [← Real.rpow_sub two_pos]; congr 1; ring
      rw [hsub_pow, div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hreal (by positivity : 0 ≤ (2 : ℝ) ^ (β + 1 / r₀))
      have hcancel :
          (2 : ℝ) ^ (β + 1 / r₀) *
              ((2 : ℝ) ^ (-(β + 1 / r₀)) * (2 : ℝ) ^ ((R : ℝ) * β)) =
            (2 : ℝ) ^ ((R : ℝ) * β) := by
        rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
      rw [hcancel] at hmul
      refine hmul.trans_eq ?_
      dsimp only [M_const]; ring
    linarith [le_max_right 2 M_const]

end ZeroAtInftyContinuousMap
