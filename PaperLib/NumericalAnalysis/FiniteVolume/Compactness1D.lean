/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteVolume.GridReconstruction

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.Lebesgue.Subsequence

/-!
# 1D Space-Time BV Sequential Compactness for Conservative Finite-Volume Schemes

Establishes global 1D space-time BV sequential compactness
(`exists_subseq_tendsto_fvTimeSpaceApprox`) directly on canonical `ℝ`, `ℤ → ℝ`,
and `ℕ → ℤ → ℝ` carriers via `PaperLib.NumericalAnalysis.FiniteVolume.GridReconstruction`,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
under uniform $L^\infty$ bounds, uniform spatial discrete total variation, uniform flux variation,
and initial $L^1_{\mathrm{loc}}$ convergence, extracts a strictly increasing subsequence
$\varphi : \mathbb{N} \to \mathbb{N}$ whose piecewise-constant reconstructions $U_{\varphi(k)}$
converge in $C([0, \infty); L^1_{\mathrm{loc}}(\mathbb{R}))$ and almost everywhere on
$(0, \infty) \times \mathbb{R}$ to a bounded measurable limit matching the initial datum $u_0$.

## Main results

- `NumericalAnalysis.FiniteVolume.exists_subseq_tendsto_fvTimeSpaceApprox`: global 1D space-time
  BV sequential compactness for piecewise-constant conservative finite-volume reconstructions.

## References

- P. D. Lax and B. Wendroff, *Systems of conservation laws*, Comm. Pure Appl. Math. **13** (1960),
  217–237.
- R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge Texts in Applied
  Mathematics, Cambridge University Press, 2002.

## Tags

finite volume, bounded variation, sequential compactness, conservation laws, Helly's theorem
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace NumericalAnalysis.FiniteVolume

section BVCompactness1D

private noncomputable def approxFloorRat (n : ℕ) (t : ℝ) : ℚ :=
  max ((Nat.floor (t * ((n : ℝ) + 1)) : ℚ) / ((n : ℚ) + 1)) 0

private lemma approxFloorRat_nonneg (n : ℕ) (t : ℝ) : 0 ≤ approxFloorRat n t :=
  le_max_right _ _

private lemma abs_sub_approxFloorRat_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |t - (approxFloorRat n t : ℝ)| ≤ 1 / ((n : ℝ) + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let k : ℕ := Nat.floor (t * ((n : ℝ) + 1))
  have heq : (approxFloorRat n t : ℝ) = (k : ℝ) / ((n : ℝ) + 1) := by
    dsimp only [approxFloorRat]
    rw [Rat.cast_max, Rat.cast_div, Rat.cast_natCast, Rat.cast_add, Rat.cast_natCast, Rat.cast_one,
      Rat.cast_zero, max_eq_left (by positivity)]
  rw [heq]
  have hlo : (k : ℝ) ≤ t * ((n : ℝ) + 1) := Nat.floor_le (mul_nonneg ht hn_pos.le)
  have hhi : t * ((n : ℝ) + 1) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : (k : ℝ) / ((n : ℝ) + 1) ≤ t := (div_le_iff₀ hn_pos).mpr hlo
  have h2 : t < ((k : ℝ) + 1) / ((n : ℝ) + 1) := (lt_div_iff₀ hn_pos).mpr hhi
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith [show ((k : ℝ) + 1) / ((n : ℝ) + 1) - (k : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) by
    field_simp [hn_pos.ne']; ring]

private lemma setLIntegral_eNorm_sub_le_add2 (K : Set ℝ) (f g h : ℝ → ℝ)
    (hm : Measurable fun x ↦ ‖g x - f x‖ₑ) :
    ∫⁻ x in K, ‖f x - h x‖ₑ ∂volume ≤
      ∫⁻ x in K, ‖g x - f x‖ₑ ∂volume + ∫⁻ x in K, ‖g x - h x‖ₑ ∂volume := by
  rw [← lintegral_add_left hm]
  refine lintegral_mono fun x ↦ ?_
  rw [← eDist_eq_eNorm_sub]
  refine (edist_triangle _ (g x) _).trans_eq ?_
  rw [edist_comm (f x) (g x), eDist_eq_eNorm_sub, eDist_eq_eNorm_sub]

private lemma setLIntegral_eNorm_sub_le_add3 (K : Set ℝ) (f g₁ g₂ h : ℝ → ℝ)
    (hm1 : Measurable fun x ↦ ‖g₁ x - f x‖ₑ)
    (hm2 : Measurable fun x ↦ ‖g₁ x - g₂ x‖ₑ) :
    ∫⁻ x in K, ‖f x - h x‖ₑ ∂volume ≤
      ∫⁻ x in K, ‖g₁ x - f x‖ₑ ∂volume +
        (∫⁻ x in K, ‖g₁ x - g₂ x‖ₑ ∂volume + ∫⁻ x in K, ‖g₂ x - h x‖ₑ ∂volume) := by
  rw [← lintegral_add_left hm2, ← lintegral_add_left hm1]
  refine lintegral_mono fun x ↦ ?_
  have h1 : ‖f x - h x‖ₑ ≤ ‖g₁ x - f x‖ₑ + ‖g₁ x - h x‖ₑ := by
    rw [← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub, edist_comm (g₁ x) (f x)]
    exact edist_triangle _ (g₁ x) _
  have h2 : ‖g₁ x - h x‖ₑ ≤ ‖g₁ x - g₂ x‖ₑ + ‖g₂ x - h x‖ₑ :=
    edist_triangle _ (g₂ x) _
  exact h1.trans (add_le_add le_rfl h2)

private lemma setLIntegral_time_lip_of_tendsto {U : ℕ → ℝ → ℝ → ℝ} {dt : ℕ → ℝ}
    (hdt_pos : ∀ j, 0 < dt j) (hdt_lim : Tendsto dt atTop (𝓝 0))
    {C_F : ℝ} (hCF : 0 ≤ C_F) (hU_meas : ∀ j t, Measurable (U j t))
    (hU_time : ∀ j s t, 0 ≤ s → 0 ≤ t → ∀ Ω : Set ℝ,
      ∫⁻ x in Ω, ‖U j t x - U j s x‖ₑ ∂volume ≤ ENNReal.ofReal (C_F * (|t - s| + dt j)))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {fs ft : ℝ → ℝ}
    (hft_meas : Measurable ft) {K : Set ℝ}
    (hfs_lim : Tendsto (fun j ↦ ∫⁻ x in K, ‖U j s x - fs x‖ₑ ∂volume) atTop (𝓝 0))
    (hft_lim : Tendsto (fun j ↦ ∫⁻ x in K, ‖U j t x - ft x‖ₑ ∂volume) atTop (𝓝 0)) :
    ∫⁻ x in K, ‖ft x - fs x‖ₑ ∂volume ≤ ENNReal.ofReal (C_F * |t - s|) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _htop ↦ ?_
  have hs_ev : ∀ᶠ j in atTop,
      ∫⁻ x in K, ‖U j s x - fs x‖ₑ ∂volume ≤ ENNReal.ofReal ((ε : ℝ) / 3) :=
    eventually_atTop.mpr (ENNReal.tendsto_atTop_zero.mp hfs_lim
      (ENNReal.ofReal ((ε : ℝ) / 3)) (ENNReal.ofReal_pos.mpr (by positivity)))
  have ht_ev : ∀ᶠ j in atTop,
      ∫⁻ x in K, ‖U j t x - ft x‖ₑ ∂volume ≤ ENNReal.ofReal ((ε : ℝ) / 3) :=
    eventually_atTop.mpr (ENNReal.tendsto_atTop_zero.mp hft_lim
      (ENNReal.ofReal ((ε : ℝ) / 3)) (ENNReal.ofReal_pos.mpr (by positivity)))
  have hdt_ev := (tendsto_order.mp hdt_lim).2 ((ε : ℝ) / (3 * (C_F + 1))) (by positivity)
  obtain ⟨j, hjt, hjs, hjdt⟩ := (ht_ev.and (hs_ev.and hdt_ev)).exists
  have hI := setLIntegral_eNorm_sub_le_add3 K ft (U j t) (U j s) fs
    (((hU_meas j t).sub hft_meas).eNorm) (((hU_meas j t).sub (hU_meas j s)).eNorm)
  have hU_bd := hU_time j s t hs ht K
  have hCF_bd : C_F * (|t - s| + dt j) ≤ C_F * |t - s| + (ε : ℝ) / 3 := by
    have hprod : C_F * dt j ≤ (ε : ℝ) / 3 := by
      calc C_F * dt j ≤ (C_F + 1) * ((ε : ℝ) / (3 * (C_F + 1))) :=
            mul_le_mul (by linarith) hjdt.le (hdt_pos j).le (by positivity)
        _ = (ε : ℝ) / 3 := by field_simp
    linarith
  calc ∫⁻ x in K, ‖ft x - fs x‖ₑ
      ≤ ENNReal.ofReal ((ε : ℝ) / 3) +
          (ENNReal.ofReal (C_F * (|t - s| + dt j)) + ENNReal.ofReal ((ε : ℝ) / 3)) :=
        hI.trans (add_le_add hjt (add_le_add hU_bd hjs))
    _ ≤ ENNReal.ofReal ((ε : ℝ) / 3) +
          (ENNReal.ofReal (C_F * |t - s| + (ε : ℝ) / 3) + ENNReal.ofReal ((ε : ℝ) / 3)) :=
        add_le_add le_rfl (add_le_add (ENNReal.ofReal_le_ofReal hCF_bd) le_rfl)
    _ = ENNReal.ofReal (C_F * |t - s|) + (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by positivity) (by positivity),
          add_comm (ENNReal.ofReal ((ε : ℝ) / 3)),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        have h3 : C_F * |t - s| + (ε : ℝ) / 3 + (ε : ℝ) / 3 + (ε : ℝ) / 3 =
            C_F * |t - s| + (ε : ℝ) := by ring
        rw [h3, ENNReal.ofReal_add (mul_nonneg hCF (abs_nonneg _)) (NNReal.coe_nonneg ε)]

private lemma measurable_dyadicFloorSeq {vQ : ℚ → ℝ → ℝ}
    (hvQ_meas : ∀ q : ℚ, 0 ≤ q → Measurable (vQ q)) (n : ℕ) :
    Measurable (Function.uncurry fun t x ↦ vQ (approxFloorRat (2 ^ n) t) x) := by
  have hsplit : (Function.uncurry fun t x ↦ vQ (approxFloorRat (2 ^ n) t) x) = fun p : ℝ × ℝ ↦
      if p.1 < 0 then vQ 0 p.2
      else ∑' k : ℕ, if Nat.floor (p.1 * (((2 ^ n : ℕ) : ℝ) + 1)) = k then
        vQ ((k : ℚ) / (((2 ^ n : ℕ) : ℚ) + 1)) p.2 else 0 := by
    ext ⟨t, x⟩
    by_cases ht : t < 0
    · simp only [Function.uncurry, ht, ↓reduceIte, approxFloorRat]
      have hneg : t * (((2 ^ n : ℕ) : ℝ) + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg ht.le (by positivity)
      rw [Nat.floor_of_nonpos hneg, Nat.cast_zero, zero_div, max_self]
    · simp only [Function.uncurry, ht, ↓reduceIte]
      let k0 : ℕ := Nat.floor (t * (((2 ^ n : ℕ) : ℝ) + 1))
      have happ : approxFloorRat (2 ^ n) t = (k0 : ℚ) / (((2 ^ n : ℕ) : ℚ) + 1) := by
        dsimp only [approxFloorRat]
        rw [max_eq_left (by positivity)]
      rw [tsum_eq_single k0]
      · rw [happ]
        split_ifs with h0
        · rfl
        · exact (h0 rfl).elim
      · intro k hk
        split_ifs with h0
        · exact (hk h0.symm).elim
        · rfl
  rw [hsplit]
  refine Measurable.ite (measurableSet_lt measurable_fst measurable_const)
    ((hvQ_meas 0 le_rfl).comp measurable_snd) ?_
  refine Measurable.tsum fun k ↦ ?_
  have hfl_m : Measurable fun t : ℝ ↦ Nat.floor (t * (((2 ^ n : ℕ) : ℝ) + 1)) :=
    (Monotone.measurable (fun _ _ h ↦ Nat.floor_mono h)).comp (measurable_id.mul_const _)
  have hset : MeasurableSet {p : ℝ × ℝ | Nat.floor (p.1 * (((2 ^ n : ℕ) : ℝ) + 1)) = k} :=
    (measurableSet_singleton k).preimage (hfl_m.comp measurable_fst)
  have hvkm : Measurable (fun p : ℝ × ℝ ↦ vQ ((k : ℚ) / (((2 ^ n : ℕ) : ℚ) + 1)) p.2) :=
    (hvQ_meas _ (by positivity)).comp measurable_snd
  exact Measurable.ite hset hvkm measurable_const

private noncomputable def truncatedLimsup (M_u : ℝ) (vQ : ℚ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  if 0 ≤ t then
    max (-M_u) (min M_u (⨅ N : ℕ, ⨆ k : ℕ,
      if N ≤ k then vQ (approxFloorRat (2 ^ k) t) x else -M_u))
  else vQ 0 x

private lemma measurable_truncatedLimsup {M_u : ℝ} {vQ : ℚ → ℝ → ℝ}
    (hvQ_meas : ∀ q : ℚ, 0 ≤ q → Measurable (vQ q)) :
    Measurable (Function.uncurry (truncatedLimsup M_u vQ)) := by
  have hlim_meas : Measurable (fun p : ℝ × ℝ ↦
      ⨅ N : ℕ, ⨆ k : ℕ, if N ≤ k then vQ (approxFloorRat (2 ^ k) p.1) p.2 else -M_u) := by
    refine Measurable.iInf fun N ↦ Measurable.iSup fun k ↦ ?_
    by_cases hk : N ≤ k
    · simp only [hk, ↓reduceIte]
      exact measurable_dyadicFloorSeq hvQ_meas k
    · simp only [hk, ↓reduceIte]
      exact measurable_const
  refine Measurable.ite (measurableSet_le measurable_const measurable_fst)
    (measurable_const.max (measurable_const.min hlim_meas))
    ((hvQ_meas 0 le_rfl).comp measurable_snd)

private lemma abs_truncatedLimsup_le {M_u : ℝ} (hMu : 0 ≤ M_u) (vQ : ℚ → ℝ → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : |truncatedLimsup M_u vQ t x| ≤ M_u := by
  simp only [truncatedLimsup, ht, ↓reduceIte]
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma dyadicFloorSeq_cauchy {C_F : ℝ} (hCF : 0 ≤ C_F) {vQ : ℚ → ℝ → ℝ}
    (hrat_lip : ∀ {q r : ℚ}, 0 ≤ q → 0 ≤ r → ∀ K : Set ℝ, IsCompact K →
      ∫⁻ x in K, ‖vQ q x - vQ r x‖ₑ ∂volume ≤ ENNReal.ofReal (C_F * |(q : ℝ) - r|))
    {t : ℝ} (ht : 0 ≤ t) {K : Set ℝ} (hK : IsCompact K) (n m : ℕ) :
    ∫⁻ x in K, ‖vQ (approxFloorRat (2 ^ n) t) x - vQ (approxFloorRat (2 ^ m) t) x‖ₑ ∂volume ≤
      ENNReal.ofReal (C_F * (1 / ((2 ^ n : ℝ) + 1) + 1 / ((2 ^ m : ℝ) + 1))) := by
  refine (hrat_lip (approxFloorRat_nonneg _ _) (approxFloorRat_nonneg _ _) K hK).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have h1 := abs_sub_approxFloorRat_le (2 ^ n) ht
  have h2 := abs_sub_approxFloorRat_le (2 ^ m) ht
  have htri : |(approxFloorRat (2 ^ n) t : ℝ) - (approxFloorRat (2 ^ m) t : ℝ)| ≤
      1 / ((2 ^ n : ℝ) + 1) + 1 / ((2 ^ m : ℝ) + 1) := by
    calc |(approxFloorRat (2 ^ n) t : ℝ) - (approxFloorRat (2 ^ m) t : ℝ)|
        = |((approxFloorRat (2 ^ n) t : ℝ) - t) + (t - (approxFloorRat (2 ^ m) t : ℝ))| := by
          ring_nf
      _ ≤ |(approxFloorRat (2 ^ n) t : ℝ) - t| + |t - (approxFloorRat (2 ^ m) t : ℝ)| :=
          abs_add_le _ _
      _ = |t - (approxFloorRat (2 ^ n) t : ℝ)| + |t - (approxFloorRat (2 ^ m) t : ℝ)| := by
          rw [abs_sub_comm _ t]
      _ ≤ 1 / (((2 ^ n : ℕ) : ℝ) + 1) + 1 / (((2 ^ m : ℕ) : ℝ) + 1) := add_le_add h1 h2
      _ = 1 / ((2 ^ n : ℝ) + 1) + 1 / ((2 ^ m : ℝ) + 1) := by push_cast; rfl
  exact mul_le_mul_of_nonneg_left htri hCF

private lemma dyadicFloorSeq_ae_tendsto_truncatedLimsup {M_u C_F : ℝ} (hMu : 0 ≤ M_u)
    (hCF : 0 ≤ C_F) {vQ : ℚ → ℝ → ℝ} (hvQ_meas : ∀ q : ℚ, 0 ≤ q → Measurable (vQ q))
    (hvQ_bdd : ∀ q : ℚ, 0 ≤ q → ∀ x, |vQ q x| ≤ M_u)
    (hrat_lip : ∀ {q r : ℚ}, 0 ≤ q → 0 ≤ r → ∀ K : Set ℝ, IsCompact K →
      ∫⁻ x in K, ‖vQ q x - vQ r x‖ₑ ∂volume ≤ ENNReal.ofReal (C_F * |(q : ℝ) - r|))
    {t : ℝ} (ht : 0 ≤ t) {K : Set ℝ} (hK : IsCompact K) :
    ∀ᵐ x ∂(volume.restrict K),
      Tendsto (fun n ↦ vQ (approxFloorRat (2 ^ n) t) x) atTop
        (𝓝 (truncatedLimsup M_u vQ t x)) ∧
        ‖truncatedLimsup M_u vQ t x‖ ≤ M_u := by
  let vSeq : ℕ → ℝ → ℝ := fun n x ↦ vQ (approxFloorRat (2 ^ n) t) x
  have hvSeq_bdd : ∀ n x, |vSeq n x| ≤ M_u := fun n x ↦
    hvQ_bdd _ (approxFloorRat_nonneg _ _) x
  have hstep_sum : ∑' n : ℕ, ∫⁻ x in K, ‖vSeq (n + 1) x - vSeq n x‖ₑ ∂volume < ⊤ := by
    have hbd : ∀ n : ℕ, ∫⁻ x in K, ‖vSeq (n + 1) x - vSeq n x‖ₑ ∂volume ≤
        ENNReal.ofReal (2 * C_F) * (1 / 2 : ℝ≥0∞) ^ n := fun n ↦ by
      refine (dyadicFloorSeq_cauchy hCF hrat_lip ht hK (n + 1) n).trans ?_
      have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have h1 : 1 / (((2 ^ (n + 1) : ℕ) : ℝ) + 1) ≤ (1 / 2 : ℝ) ^ n := by
        push_cast
        rw [div_le_iff₀ (by positivity)]
        calc (1 : ℝ) ≤ 2 + (1 / 2 : ℝ) ^ n := by
              linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]
          _ = (1 / 2 : ℝ) ^ n * (2 ^ (n + 1) + 1) := by
              rw [mul_add, pow_succ, one_div, inv_pow, ← mul_assoc,
                inv_mul_cancel₀ hpow.ne', one_mul]; ring
      have h2 : 1 / (((2 ^ n : ℕ) : ℝ) + 1) ≤ (1 / 2 : ℝ) ^ n := by
        push_cast
        rw [div_le_iff₀ (by positivity)]
        calc (1 : ℝ) ≤ 1 + (1 / 2 : ℝ) ^ n := by
              linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]
          _ = (1 / 2 : ℝ) ^ n * (2 ^ n + 1) := by
              rw [mul_add, one_div, inv_pow, inv_mul_cancel₀ hpow.ne', add_comm]; ring
      have hsum_le : C_F * (1 / ((2 ^ (n + 1) : ℝ) + 1) + 1 / ((2 ^ n : ℝ) + 1)) ≤
          2 * C_F * (1 / 2 : ℝ) ^ n := by
        calc C_F * (1 / ((2 ^ (n + 1) : ℝ) + 1) + 1 / ((2 ^ n : ℝ) + 1))
            ≤ C_F * ((1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ n) := by
              exact mul_le_mul_of_nonneg_left (add_le_add (by simpa using h1) (by simpa using h2))
                hCF
          _ = 2 * C_F * (1 / 2 : ℝ) ^ n := by ring
      calc ENNReal.ofReal (C_F * (1 / ((2 ^ (n + 1) : ℝ) + 1) + 1 / ((2 ^ n : ℝ) + 1)))
          ≤ ENNReal.ofReal (2 * C_F * (1 / 2 : ℝ) ^ n) := ENNReal.ofReal_le_ofReal hsum_le
        _ = ENNReal.ofReal (2 * C_F) * ENNReal.ofReal ((1 / 2 : ℝ) ^ n) :=
            ENNReal.ofReal_mul (by positivity)
        _ = ENNReal.ofReal (2 * C_F) * (1 / 2 : ℝ≥0∞) ^ n := by
            rw [ENNReal.ofReal_pow (by positivity)]; simp
    refine lt_of_le_of_lt (tsum_le_tsum hbd) ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)
  have hae_sum : ∀ᵐ x ∂(volume.restrict K), ∑' n : ℕ, ‖vSeq (n + 1) x - vSeq n x‖ₑ < ⊤ := by
    have hm_diff : ∀ n : ℕ, Measurable fun x : ℝ ↦ ‖vSeq (n + 1) x - vSeq n x‖ₑ := fun n ↦
      (((measurable_dyadicFloorSeq hvQ_meas (n + 1)).comp
          (measurable_const.prodMk measurable_id)).sub
        ((measurable_dyadicFloorSeq hvQ_meas n).comp
          (measurable_const.prodMk measurable_id))).eNorm
    refine ae_lt_top (Measurable.tsum hm_diff) ?_
    rw [lintegral_tsum fun n ↦ (hm_diff n).aemeasurable]
    exact hstep_sum.ne
  filter_upwards [hae_sum] with x hx
  have hnn_sum : Summable fun n : ℕ ↦ ‖vSeq (n + 1) x - vSeq n x‖₊ := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    simpa [← eNorm_eq_nnNorm] using hx.ne
  have hsum : Summable fun n : ℕ ↦ vSeq (n + 1) x - vSeq n x :=
    Summable.of_norm (NNReal.summable_coe.mpr hnn_sum)
  let L : ℝ := vSeq 0 x + ∑' n : ℕ, (vSeq (n + 1) x - vSeq n x)
  have hL : Tendsto (fun N : ℕ ↦ vSeq N x) atTop (𝓝 L) := by
    refine (hsum.hasSum.tendsto_sum_nat.const_add (vSeq 0 x)).congr fun N ↦ ?_
    rw [Finset.sum_range_sub (fun n ↦ vSeq n x) N]
    ring
  have hL_bd : |L| ≤ M_u := le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hL)
    (Eventually.of_forall fun n ↦ hvSeq_bdd n x)
  have hlimsup : (⨅ N : ℕ, ⨆ k : ℕ, if N ≤ k then vSeq k x else -M_u) = L := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL δ hδ
      have hsup_le : (⨆ k : ℕ, if N ≤ k then vSeq k x else -M_u) ≤ L + δ := by
        refine ciSup_le fun k ↦ ?_
        split_ifs with hk
        · linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hN k hk)).2]
        · linarith [abs_le.mp hL_bd]
      have hbdd_inf :
          BddBelow (Set.range fun N : ℕ ↦ ⨆ k : ℕ, if N ≤ k then vSeq k x else -M_u) :=
        ⟨-M_u, Set.forall_mem_range.mpr fun M ↦ le_ciSup_of_le
          ⟨M_u, Set.forall_mem_range.mpr fun k ↦ by
            split_ifs
            · exact (abs_le.mp (hvSeq_bdd k x)).2
            · linarith⟩ M (by simp [(abs_le.mp (hvSeq_bdd M x)).1])⟩
      exact (ciInf_le hbdd_inf N).trans hsup_le
    · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      have h1 : ∀ N : ℕ, L ≤ (⨆ k : ℕ, if N ≤ k then vSeq k x else -M_u) + δ := fun N ↦ by
        obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hL δ hδ
        let k := max N K₀
        have hbddN : BddAbove (Set.range fun j ↦ if N ≤ j then vSeq j x else -M_u) :=
          ⟨M_u, Set.forall_mem_range.mpr fun j ↦ by
            split_ifs
            · exact (abs_le.mp (hvSeq_bdd j x)).2
            · linarith⟩
        have hk_le := le_ciSup hbddN k
        have hkN : (if N ≤ k then vSeq k x else -M_u) = vSeq k x := by
          simp [k, le_max_left N K₀]
        have hK0 := abs_lt.mp (by simpa [Real.dist_eq] using hK₀ k (le_max_right N K₀))
        linarith [hk_le, hkN]
      have hsub : L - δ ≤ ⨅ N : ℕ, ⨆ k : ℕ, if N ≤ k then vSeq k x else -M_u :=
        le_ciInf fun N ↦ by linarith [h1 N]
      linarith
  have hu_eq : truncatedLimsup M_u vQ t x = L := by
    simp only [truncatedLimsup, ht, ↓reduceIte]
    change max (-M_u) (min M_u (⨅ N : ℕ, ⨆ k : ℕ, if N ≤ k then vSeq k x else -M_u)) = L
    rw [hlimsup]
    have hle := abs_le.mp hL_bd
    rw [min_eq_right hle.2, max_eq_right hle.1]
  exact ⟨hu_eq ▸ hL, by simpa [Real.norm_eq_abs, hu_eq] using hL_bd⟩

private lemma dyadicFloorSeq_tendsto_truncatedLimsup_lintegral {M_u C_F : ℝ} (hMu : 0 ≤ M_u)
    (hCF : 0 ≤ C_F) {vQ : ℚ → ℝ → ℝ} (hvQ_meas : ∀ q : ℚ, 0 ≤ q → Measurable (vQ q))
    (hvQ_bdd : ∀ q : ℚ, 0 ≤ q → ∀ x, |vQ q x| ≤ M_u)
    (hrat_lip : ∀ {q r : ℚ}, 0 ≤ q → 0 ≤ r → ∀ K : Set ℝ, IsCompact K →
      ∫⁻ x in K, ‖vQ q x - vQ r x‖ₑ ∂volume ≤ ENNReal.ofReal (C_F * |(q : ℝ) - r|))
    {t : ℝ} (ht : 0 ≤ t) {K : Set ℝ} (hK : IsCompact K) (n : ℕ) :
    ∫⁻ x in K, ‖vQ (approxFloorRat (2 ^ n) t) x - truncatedLimsup M_u vQ t x‖ₑ ∂volume ≤
      ENNReal.ofReal (C_F * (1 / ((2 ^ n : ℝ) + 1))) := by
  have hfatou :
      ∫⁻ x in K, ‖vQ (approxFloorRat (2 ^ n) t) x - truncatedLimsup M_u vQ t x‖ₑ ∂volume ≤
        Filter.liminf (fun m ↦ ∫⁻ x in K,
          ‖vQ (approxFloorRat (2 ^ n) t) x - vQ (approxFloorRat (2 ^ m) t) x‖ₑ ∂volume)
          atTop := by
    refine (lintegral_mono_ae ?_).trans (lintegral_liminf_le fun m ↦
      (((measurable_dyadicFloorSeq hvQ_meas n).comp (measurable_const.prodMk measurable_id)).sub
        ((measurable_dyadicFloorSeq hvQ_meas m).comp
          (measurable_const.prodMk measurable_id))).eNorm)
    filter_upwards [dyadicFloorSeq_ae_tendsto_truncatedLimsup hMu hCF hvQ_meas hvQ_bdd hrat_lip
        ht hK] with x ⟨hx, _⟩
    have hcont : Tendsto
        (fun m ↦ ‖vQ (approxFloorRat (2 ^ n) t) x - vQ (approxFloorRat (2 ^ m) t) x‖ₑ) atTop
        (𝓝 ‖vQ (approxFloorRat (2 ^ n) t) x - truncatedLimsup M_u vQ t x‖ₑ) :=
      (continuous_eNorm.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.comp hx
    exact hcont.liminf_eq.symm.le
  refine hfatou.trans ?_
  have hlim_rhs : Tendsto (fun m : ℕ ↦
      ENNReal.ofReal (C_F * (1 / ((2 ^ n : ℝ) + 1) + 1 / ((2 ^ m : ℝ) + 1))))
      atTop (𝓝 (ENNReal.ofReal (C_F * (1 / ((2 ^ n : ℝ) + 1))))) := by
    have h0 : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((2 ^ m : ℝ) + 1)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
      refine ⟨M, fun m hm ↦ ?_⟩
      have hpos : (0 : ℝ) < (2 ^ m : ℝ) + 1 := by positivity
      rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos one_pos hpos)]
      have hm2 : (m : ℝ) < (2 ^ m : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
      have hM2 : 1 / ε < (2 ^ m : ℝ) + 1 :=
        lt_of_lt_of_le hM (le_trans (by exact_mod_cast hm) (le_trans hm2.le (by linarith)))
      exact (div_lt_iff₀ hpos).mpr (by
        calc (1 : ℝ) = ε * (1 / ε) := (mul_div_cancel₀ 1 hε.ne').symm
          _ < ε * ((2 ^ m : ℝ) + 1) := mul_lt_mul_of_pos_left hM2 hε)
    have h1 := ((tendsto_const_nhds (x := (1 / ((2 ^ n : ℝ) + 1) : ℝ))).add h0).const_mul C_F
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
  calc Filter.liminf (fun m ↦ ∫⁻ x in K,
          ‖vQ (approxFloorRat (2 ^ n) t) x - vQ (approxFloorRat (2 ^ m) t) x‖ₑ ∂volume) atTop
      ≤ Filter.liminf (fun m : ℕ ↦
          ENNReal.ofReal (C_F * (1 / ((2 ^ n : ℝ) + 1) + 1 / ((2 ^ m : ℝ) + 1)))) atTop :=
        Filter.liminf_le_liminf (Eventually.of_forall fun m ↦
          dyadicFloorSeq_cauchy hCF hrat_lip ht hK n m)
    _ = ENNReal.ofReal (C_F * (1 / ((2 ^ n : ℝ) + 1))) := hlim_rhs.liminf_eq

private lemma slice_tendsto_truncatedLimsup {U : ℕ → ℝ → ℝ → ℝ} {dt : ℕ → ℝ}
    (hdt_lim : Tendsto dt atTop (𝓝 0)) {M_u C_F : ℝ} (hMu : 0 ≤ M_u) (hCF : 0 ≤ C_F)
    (hU_meas : ∀ j t, Measurable (U j t))
    (hU_time : ∀ j s t, 0 ≤ s → 0 ≤ t → ∀ Ω : Set ℝ,
      ∫⁻ x in Ω, ‖U j t x - U j s x‖ₑ ∂volume ≤ ENNReal.ofReal (C_F * (|t - s| + dt j)))
    {vQ : ℚ → ℝ → ℝ} (hvQ_meas : ∀ q : ℚ, 0 ≤ q → Measurable (vQ q))
    (hvQ_bdd : ∀ q : ℚ, 0 ≤ q → ∀ x, |vQ q x| ≤ M_u)
    (hvQ_lim : ∀ q : ℚ, ∀ K : Set ℝ, 0 ≤ q → IsCompact K →
      Tendsto (fun j ↦ ∫⁻ x in K, ‖U j (q : ℝ) x - vQ q x‖ₑ ∂volume) atTop (𝓝 0))
    (hrat_lip : ∀ {q r : ℚ}, 0 ≤ q → 0 ≤ r → ∀ K : Set ℝ, IsCompact K →
      ∫⁻ x in K, ‖vQ q x - vQ r x‖ₑ ∂volume ≤ ENNReal.ofReal (C_F * |(q : ℝ) - r|))
    {t : ℝ} (ht : 0 ≤ t) {K : Set ℝ} (hK : IsCompact K) :
    Tendsto (fun j ↦ ∫⁻ x in K, ‖U j t x - truncatedLimsup M_u vQ t x‖ₑ ∂volume) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  rcases eq_or_lt_of_le hCF with hCF0 | hCF_pos
  · have hbd0 :
        ∫⁻ x in K, ‖vQ (approxFloorRat (2 ^ 0) t) x - truncatedLimsup M_u vQ t x‖ₑ ∂volume ≤
          0 := by
      have h0 := dyadicFloorSeq_tendsto_truncatedLimsup_lintegral hMu hCF hvQ_meas hvQ_bdd hrat_lip
        ht hK 0
      rw [← hCF0, zero_mul, ENNReal.ofReal_zero] at h0
      exact h0
    have hq0 : 0 ≤ approxFloorRat (2 ^ 0) t := approxFloorRat_nonneg _ _
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp
      (hvQ_lim (approxFloorRat (2 ^ 0) t) K hq0 hK)) ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    have hm1 : Measurable fun x ↦
        ‖U k (approxFloorRat (2 ^ 0) t : ℝ) x - U k t x‖ₑ :=
      ((hU_meas _ _).sub (hU_meas _ _)).eNorm
    have hm2 : Measurable fun x ↦
        ‖U k (approxFloorRat (2 ^ 0) t : ℝ) x - vQ (approxFloorRat (2 ^ 0) t) x‖ₑ :=
      ((hU_meas _ _).sub (hvQ_meas _ hq0)).eNorm
    have hI := setLIntegral_eNorm_sub_le_add3 K (U k t)
      (U k (approxFloorRat (2 ^ 0) t : ℝ)) (vQ (approxFloorRat (2 ^ 0) t))
      (truncatedLimsup M_u vQ t) hm1 hm2
    have hU0 :
        ∫⁻ x in K, ‖U k (approxFloorRat (2 ^ 0) t : ℝ) x - U k t x‖ₑ ∂volume ≤ 0 := by
      have h0 := hU_time k t (approxFloorRat (2 ^ 0) t : ℝ) ht (by exact_mod_cast hq0) K
      rw [← hCF0, zero_mul, ENNReal.ofReal_zero] at h0
      exact h0
    calc ∫⁻ x in K, ‖U k t x - truncatedLimsup M_u vQ t x‖ₑ
        ≤ (∫⁻ x in K, ‖U k (approxFloorRat (2 ^ 0) t : ℝ) x - U k t x‖ₑ) +
            ((∫⁻ x in K,
                ‖U k (approxFloorRat (2 ^ 0) t : ℝ) x - vQ (approxFloorRat (2 ^ 0) t) x‖ₑ) +
              ∫⁻ x in K,
                ‖vQ (approxFloorRat (2 ^ 0) t) x - truncatedLimsup M_u vQ t x‖ₑ) := hI
      _ ≤ 0 + ((∫⁻ x in K,
              ‖U k (approxFloorRat (2 ^ 0) t : ℝ) x - vQ (approxFloorRat (2 ^ 0) t) x‖ₑ) + 0) :=
          add_le_add hU0 (add_le_add le_rfl hbd0)
      _ = ∫⁻ x in K,
            ‖U k (approxFloorRat (2 ^ 0) t : ℝ) x - vQ (approxFloorRat (2 ^ 0) t) x‖ₑ := by simp
      _ ≤ ε := hN k hk
  · let ε₁ : ℝ := if ε = ⊤ then 1 else min ε.toReal 1
    have hε₁_pos : 0 < ε₁ := by
      dsimp only [ε₁]
      split_ifs with htop
      · exact one_pos
      · exact lt_min (ENNReal.toReal_pos hε.ne' htop) one_pos
    have hε₁_le : ENNReal.ofReal ε₁ ≤ ε := by
      dsimp only [ε₁]
      split_ifs with htop
      · subst htop; exact le_top
      · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq (ENNReal.ofReal_toReal htop)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, C_F * (1 / ((2 ^ n : ℝ) + 1)) ≤ ε₁ / 4 := by
      obtain ⟨n, hn⟩ := exists_nat_gt (4 * C_F / ε₁)
      refine ⟨n, ?_⟩
      have hn2 : (n : ℝ) < (2 ^ n : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
      have hpos : (0 : ℝ) < (2 ^ n : ℝ) + 1 := by positivity
      have hlt : 4 * C_F / ε₁ < (2 ^ n : ℝ) + 1 :=
        lt_of_lt_of_le hn (le_trans hn2.le (by linarith))
      rw [mul_one_div, div_le_iff₀ hpos]
      have h1 : 4 * C_F < ((2 ^ n : ℝ) + 1) * ε₁ := (div_lt_iff₀ hε₁_pos).mp hlt
      linarith
    let q := approxFloorRat (2 ^ n) t
    have hq : 0 ≤ q := approxFloorRat_nonneg _ _
    have hbd_v : ∫⁻ x in K, ‖vQ q x - truncatedLimsup M_u vQ t x‖ₑ ∂volume ≤
        ENNReal.ofReal (ε₁ / 4) :=
      (dyadicFloorSeq_tendsto_truncatedLimsup_lintegral hMu hCF hvQ_meas hvQ_bdd hrat_lip
        ht hK n).trans (ENNReal.ofReal_le_ofReal hn)
    have hev1 : ∀ᶠ k in atTop,
        ∫⁻ x in K, ‖U k (q : ℝ) x - vQ q x‖ₑ ∂volume ≤ ENNReal.ofReal (ε₁ / 4) :=
      eventually_atTop.mpr ((ENNReal.tendsto_atTop_zero.mp (hvQ_lim q K hq hK))
        (ENNReal.ofReal (ε₁ / 4)) (ENNReal.ofReal_pos.mpr (by positivity)))
    have hev2 := (tendsto_order.mp hdt_lim).2 (ε₁ / (4 * C_F)) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev1.and hev2)
    refine ⟨N, fun k hk ↦ ?_⟩
    obtain ⟨hk1, hk2⟩ := hN k hk
    have hU_qt : ∫⁻ x in K, ‖U k (q : ℝ) x - U k t x‖ₑ ∂volume ≤ ENNReal.ofReal (ε₁ / 2) := by
      refine (hU_time k t (q : ℝ) ht (by exact_mod_cast hq) K).trans (ENNReal.ofReal_le_ofReal ?_)
      have h_diff : C_F * (|(q : ℝ) - t| + dt k) ≤
          C_F * (1 / ((2 ^ n : ℝ) + 1)) + C_F * dt k := by
        have := abs_sub_approxFloorRat_le (2 ^ n) ht
        rw [abs_sub_comm] at this
        push_cast at this
        nlinarith
      have h_dt : C_F * dt k ≤ ε₁ / 4 := by
        calc C_F * dt k ≤ C_F * (ε₁ / (4 * C_F)) := mul_le_mul_of_nonneg_left hk2.le hCF
          _ = ε₁ / 4 := by field_simp [hCF_pos.ne']
      linarith
    have hm1 : Measurable fun x ↦ ‖U k (q : ℝ) x - U k t x‖ₑ :=
      ((hU_meas _ _).sub (hU_meas _ _)).eNorm
    have hm2 : Measurable fun x ↦ ‖U k (q : ℝ) x - vQ q x‖ₑ :=
      ((hU_meas _ _).sub (hvQ_meas _ hq)).eNorm
    have hI := setLIntegral_eNorm_sub_le_add3 K (U k t) (U k (q : ℝ)) (vQ q)
      (truncatedLimsup M_u vQ t) hm1 hm2
    calc ∫⁻ x in K, ‖U k t x - truncatedLimsup M_u vQ t x‖ₑ
        ≤ ENNReal.ofReal (ε₁ / 2) + (ENNReal.ofReal (ε₁ / 4) + ENNReal.ofReal (ε₁ / 4)) :=
          hI.trans (add_le_add hU_qt (add_le_add hk1 hbd_v))
      _ = ENNReal.ofReal ε₁ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ ≤ ε := hε₁_le

private lemma truncatedLimsup_zero_ae_eq {U : ℕ → ℝ → ℝ → ℝ}
    (hU_meas : ∀ j t, Measurable (U j t))
    {u₀ u_lim0 : ℝ → ℝ} (hu_lim0_meas : Measurable u_lim0)
    (hu₀_loc : LocallyIntegrable u₀ volume)
    (hu₀_tendsto : ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun j ↦ ∫⁻ x in K, ‖U j 0 x - u₀ x‖ₑ ∂volume) atTop (𝓝 0))
    (hu_conv0 : ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun j ↦ ∫⁻ x in K, ‖U j 0 x - u_lim0 x‖ₑ ∂volume) atTop (𝓝 0)) :
    u_lim0 =ᵐ[volume] u₀ := by
  have h0_loc : ∀ K : Set ℝ, IsCompact K → ∫⁻ x in K, ‖u_lim0 x - u₀ x‖ₑ ∂volume = 0 :=
    fun K hK ↦ by
      have h0 := hu₀_tendsto K hK
      have h1 := hu_conv0 K hK
      have hle : ∀ ε : ℝ≥0∞, 0 < ε → ∫⁻ x in K, ‖u_lim0 x - u₀ x‖ₑ ∂volume ≤ ε := by
        intro ε hε
        have h0' : ∀ᶠ j in atTop, ∫⁻ x in K, ‖U j 0 x - u₀ x‖ₑ ∂volume ≤ ε / 2 :=
          eventually_atTop.mpr (ENNReal.tendsto_atTop_zero.mp h0 (ε / 2) (ENNReal.half_pos hε.ne'))
        have h1' : ∀ᶠ j in atTop, ∫⁻ x in K, ‖U j 0 x - u_lim0 x‖ₑ ∂volume ≤ ε / 2 :=
          eventually_atTop.mpr (ENNReal.tendsto_atTop_zero.mp h1 (ε / 2) (ENNReal.half_pos hε.ne'))
        obtain ⟨j, hj0, hj1⟩ := (h0'.and h1').exists
        have hm_diff : Measurable fun x ↦ ‖U j 0 x - u_lim0 x‖ₑ :=
          ((hU_meas j 0).sub hu_lim0_meas).eNorm
        exact (setLIntegral_eNorm_sub_le_add2 K u_lim0 (U j 0) u₀ hm_diff).trans
          ((add_le_add hj1 hj0).trans_eq (ENNReal.add_halves ε))
      exact nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _htop ↦ by
        simpa using hle ε (ENNReal.coe_pos.mpr hε))
  have hall :
      ∀ N : ℕ, u_lim0 =ᵐ[volume.restrict (Metric.closedBall 0 (N + 1 : ℝ))] u₀ := fun N ↦ by
    have hae0 : ∀ᵐ x ∂volume.restrict (Metric.closedBall 0 (N + 1 : ℝ)),
        ‖u_lim0 x - u₀ x‖ₑ = 0 :=
      (lintegral_eq_zero_iff' ((hu_lim0_meas.aestronglyMeasurable.sub
        (hu₀_loc.integrableOn_isCompact
          (isCompact_closedBall _ _)).aestronglyMeasurable).eNorm)).mp
        (h0_loc _ (isCompact_closedBall _ _))
    filter_upwards [hae0] with x hx
    rwa [eNorm_eq_zero, sub_eq_zero] at hx
  have hcov :
      ∀ᵐ x ∂volume, ∀ N : ℕ, x ∈ Metric.closedBall (0 : ℝ) (N + 1 : ℝ) → u_lim0 x = u₀ x :=
    ae_all_iff.mpr fun N ↦ (ae_restrict_iff' measurableSet_closedBall).mp (hall N)
  filter_upwards [hcov] with x hx
  refine hx ⌈|x|⌉₊ ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  exact (Nat.le_ceil _).trans (by linarith)

private lemma box_lintegral_tendsto_zero {U : ℕ → ℝ → ℝ → ℝ}
    (hU_meas : ∀ j, Measurable (Function.uncurry (U j)))
    {M_u : ℝ} (hMu : 0 ≤ M_u) (hU_bdd : ∀ j t x, 0 ≤ t → |U j t x| ≤ M_u)
    {u_lim : ℝ → ℝ → ℝ} (hu_lim_meas : Measurable (Function.uncurry u_lim))
    (hu_lim_bdd : ∀ t ≥ 0, ∀ x, |u_lim t x| ≤ M_u)
    (hu_conv : ∀ t ≥ 0, ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun j ↦ ∫⁻ x in K, ‖U j t x - u_lim t x‖ₑ ∂volume) atTop (𝓝 0))
    (N : ℕ) :
    Tendsto (fun j ↦ ∫⁻ p in Set.Icc (0 : ℝ) (N + 1) ×ˢ Metric.closedBall (0 : ℝ) (N + 1),
      ‖U j p.1 p.2 - u_lim p.1 p.2‖ₑ ∂((volume.restrict (Ioi (0 : ℝ))).prod volume))
      atTop (𝓝 0) := by
  let μ_prod : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod volume
  let K_N : Set ℝ := Metric.closedBall (0 : ℝ) (N + 1)
  let B : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (N + 1) ×ˢ K_N
  have hm_sub : ∀ j, Measurable (fun p : ℝ × ℝ ↦ ‖U j p.1 p.2 - u_lim p.1 p.2‖ₑ) := fun j ↦
    ((hU_meas j).sub hu_lim_meas).eNorm
  have h_eq : ∀ j, ∫⁻ p in B, ‖U j p.1 p.2 - u_lim p.1 p.2‖ₑ ∂μ_prod =
      ∫⁻ t in Set.Ioc (0 : ℝ) (N + 1), ∫⁻ x in K_N, ‖U j t x - u_lim t x‖ₑ ∂volume := fun j ↦ by
    have hres1 : (volume.restrict (Ioi (0 : ℝ))).restrict (Set.Icc (0 : ℝ) (N + 1)) =
        volume.restrict (Set.Ioc (0 : ℝ) (N + 1)) := by
      rw [Measure.restrict_restrict measurableSet_Icc]
      congr 1; ext t; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ioc]
      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, h1⟩⟩
    rw [show μ_prod.restrict B = (volume.restrict (Set.Ioc (0 : ℝ) (N + 1))).prod
        (volume.restrict K_N) by rw [← hres1, ← Measure.prod_restrict]]
    exact lintegral_prod _ (hm_sub j).aemeasurable
  rw [show (fun j ↦ ∫⁻ p in B, ‖U j p.1 p.2 - u_lim p.1 p.2‖ₑ ∂μ_prod) =
      fun j ↦ ∫⁻ t in Set.Ioc (0 : ℝ) (N + 1),
        ∫⁻ x in K_N, ‖U j t x - u_lim t x‖ₑ ∂volume from funext h_eq]
  let M_box : ℝ≥0∞ := ENNReal.ofReal (4 * (M_u + 1) * ((N : ℝ) + 1))
  have hdom : ∀ j, ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) (N + 1)),
      (∫⁻ x in K_N, ‖U j t x - u_lim t x‖ₑ ∂volume) ≤ M_box := fun j ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    calc ∫⁻ x in K_N, ‖U j t x - u_lim t x‖ₑ
        ≤ ∫⁻ _ in K_N, ENNReal.ofReal (2 * M_u) :=
          setLIntegral_mono' measurableSet_closedBall fun x _ ↦ by
            rw [Real.eNorm_eq_ofReal_abs]
            refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans ?_)
            linarith [hU_bdd j t x ht.1.le, hu_lim_bdd t ht.1.le x]
      _ = ENNReal.ofReal (2 * M_u) * volume K_N := setLIntegral_const K_N _
      _ = ENNReal.ofReal (2 * M_u) * ENNReal.ofReal (2 * ((N : ℝ) + 1)) := by
          rw [Real.volume_closedBall]
      _ = ENNReal.ofReal (4 * M_u * ((N : ℝ) + 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
      _ ≤ M_box := ENNReal.ofReal_le_ofReal (by nlinarith)
  have hbound_int : ∫⁻ _ in Set.Ioc (0 : ℝ) (N + 1), M_box ∂volume ≠ ⊤ := by
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_lt_top.ne
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  have ht_ae : ∀ᵐ t ∂volume.restrict (Set.Ioc (0 : ℝ) (N + 1)),
      Tendsto (fun j ↦ ∫⁻ x in K_N, ‖U j t x - u_lim t x‖ₑ ∂volume) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hu_conv t ht.1.le K_N (isCompact_closedBall _ _)
  simpa using tendsto_lintegral_of_dominated_convergence (fun _ ↦ M_box)
    (fun j ↦ (hm_sub j).lintegral_prod_right') hdom hbound_int ht_ae

private lemma exists_diagonal_ae_tendsto_prod {U : ℕ → ℝ → ℝ → ℝ}
    (hU_meas : ∀ j, Measurable (Function.uncurry (U j)))
    {u_lim : ℝ → ℝ → ℝ} (hu_lim_meas : Measurable (Function.uncurry u_lim))
    (hbox_lim : ∀ N : ℕ, Tendsto (fun j ↦
      ∫⁻ p in Set.Icc (0 : ℝ) (N + 1) ×ˢ Metric.closedBall (0 : ℝ) (N + 1),
        ‖U j p.1 p.2 - u_lim p.1 p.2‖ₑ ∂((volume.restrict (Ioi (0 : ℝ))).prod volume))
      atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod volume),
        Tendsto (fun k ↦ U (ψ k) p.1 p.2) atTop (𝓝 (u_lim p.1 p.2)) := by
  let μ_prod : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod volume
  have hex_box : ∀ (N : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ η : ℕ → ℕ, StrictMono η ∧
        ∀ᵐ p ∂μ_prod.restrict (Set.Icc (0 : ℝ) (N + 1) ×ˢ Metric.closedBall (0 : ℝ) (N + 1)),
          Tendsto (fun j ↦ U (ψ (η j)) p.1 p.2) atTop (𝓝 (u_lim p.1 p.2)) := by
    intro N ψ hψ
    let B : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (N + 1) ×ˢ Metric.closedBall (0 : ℝ) (N + 1)
    have hlim := (hbox_lim N).comp hψ.tendsto_atTop
    have haesm : ∀ k, AEMeasurable (fun p : ℝ × ℝ ↦ ‖U (ψ k) p.1 p.2 - u_lim p.1 p.2‖ₑ)
        (μ_prod.restrict B) := fun k ↦
      ((hU_meas (ψ k)).sub hu_lim_meas).eNorm.aemeasurable
    obtain ⟨η, hη_mono, hη_ae⟩ :=
      TauCeti.exists_strictMono_ae_tendsto_zero_of_tendsto_lintegral haesm
        (hlim.congr fun k ↦ rfl)
    refine ⟨η, hη_mono, ?_⟩
    filter_upwards [hη_ae] with p hp
    have hreal : Tendsto (fun j ↦ |U (ψ (η j)) p.1 p.2 - u_lim p.1 p.2|) atTop (𝓝 0) := by
      have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hp
      simp only [ENNReal.toReal_zero, Function.comp_def] at h0
      refine h0.congr' (Eventually.of_forall fun j ↦ ?_)
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs] using hreal
  let inc : Type := {ψ : ℕ → ℕ // StrictMono ψ}
  let chain : ℕ → inc := Nat.rec ⟨id, strictMono_id⟩ fun N prev ↦
    let hex := hex_box N prev.1 prev.2
    ⟨prev.1 ∘ Classical.choose hex, prev.2.comp (Classical.choose_spec hex).1⟩
  have hchain_sub : ∀ k j, ∃ r ≥ j, (chain (k + 1)).1 j = (chain k).1 r := fun k j ↦
    let hex := hex_box k (chain k).1 (chain k).2
    ⟨Classical.choose hex j, (Classical.choose_spec hex).1.id_le j, rfl⟩
  have hchain_mono : ∀ k m, k ≤ m → ∀ j, ∃ r ≥ j, (chain m).1 j = (chain k).1 r := by
    intro k m hkm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    induction d with
    | zero => intro j; exact ⟨j, le_rfl, rfl⟩
    | succ d ih =>
      intro j
      obtain ⟨r1, hr1, h1⟩ := hchain_sub (k + d) j
      obtain ⟨r2, hr2, h2⟩ := ih (Nat.le_add_right k d) r1
      exact ⟨r2, hr1.trans hr2, h1.trans h2⟩
  let ψ : ℕ → ℕ := fun n ↦ (chain (n + 1)).1 n
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun n ↦ by
    obtain ⟨r, hr, heq⟩ := hchain_sub (n + 1) (n + 1)
    change (chain (n + 1)).1 n < (chain (n + 2)).1 (n + 1)
    rw [heq]
    exact (chain (n + 1)).2 (lt_of_lt_of_le (Nat.lt_succ_self n) hr)
  refine ⟨ψ, hψ_mono, ?_⟩
  have hN_ae : ∀ N : ℕ, ∀ᵐ p : ℝ × ℝ ∂μ_prod.restrict
      (Set.Icc (0 : ℝ) (N + 1) ×ˢ Metric.closedBall (0 : ℝ) (N + 1)),
      Tendsto (fun k ↦ U (ψ k) p.1 p.2) atTop (𝓝 (u_lim p.1 p.2)) := fun N ↦ by
    have hexN := (Classical.choose_spec (hex_box N (chain N).1 (chain N).2)).2
    filter_upwards [hexN] with p hp
    rw [Metric.tendsto_atTop] at hp ⊢
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := hp ε hε
    refine ⟨max N K₀, fun k hk ↦ ?_⟩
    obtain ⟨r, hr, hsub⟩ := hchain_mono (N + 1) (k + 1) (by omega) k
    have hψk_eq : ψ k = (chain N).1 (Classical.choose (hex_box N (chain N).1 (chain N).2) r) := by
      change (chain (k + 1)).1 k = _
      rw [hsub]; rfl
    rw [hψk_eq]
    exact hK₀ r ((le_max_right N K₀).trans (hk.trans hr))
  have hall : ∀ᵐ p : ℝ × ℝ ∂μ_prod, ∀ N : ℕ,
      p ∈ Set.Icc (0 : ℝ) (N + 1) ×ˢ Metric.closedBall (0 : ℝ) (N + 1) →
      Tendsto (fun k ↦ U (ψ k) p.1 p.2) atTop (𝓝 (u_lim p.1 p.2)) :=
    ae_all_iff.mpr fun N ↦ (ae_restrict_iff' (measurableSet_Icc.prod measurableSet_closedBall)).mp
      (hN_ae N)
  have hpos_t : ∀ᵐ p : ℝ × ℝ ∂μ_prod, 0 < p.1 := by
    have hpre : μ_prod {p : ℝ × ℝ | ¬ 0 < p.1} = 0 := by
      have h_eq : {p : ℝ × ℝ | ¬ 0 < p.1} = (Iic (0 : ℝ)) ×ˢ (univ : Set ℝ) := by
        ext ⟨t, x⟩; simp
      rw [h_eq, show μ_prod = (volume.restrict (Ioi (0 : ℝ))).prod volume from rfl,
        Measure.prod_prod]
      have hzero : volume (Iic (0 : ℝ) ∩ Ioi (0 : ℝ)) = 0 := by
        rw [Set.Iic_inter_Ioi, Set.Ioc_self, measure_empty]
      simp [Measure.restrict_apply measurableSet_Iic, hzero]
    exact ae_iff.mpr hpre
  filter_upwards [hall, hpos_t] with p hp hp1
  let N : ℕ := max ⌈p.1⌉₊ ⌈|p.2|⌉₊
  refine hp N ⟨⟨hp1.le, ?_⟩, ?_⟩
  · have h1 : p.1 ≤ (⌈p.1⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈p.1⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left ⌈p.1⌉₊ ⌈|p.2|⌉₊
    linarith
  · rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    have h1 : |p.2| ≤ (⌈|p.2|⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈|p.2|⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right ⌈p.1⌉₊ ⌈|p.2|⌉₊
    linarith

/-- **BV Space-Time Sequential Compactness for 1D Conservative Finite-Volume Schemes**:
Let $(U_m)_{m \in \mathbb{N}}$ be piecewise-constant reconstructions
`fvTimeSpaceApprox (dt m) (dx m) (u m)` with $\Delta t_m, \Delta x_m \to 0^+$, satisfying:
1. Uniform $L^\infty$ bound $|u_m^n(j)| \le M_u$,
2. Uniform spatial total-variation bound $\mathrm{TV}(u_m^n) \le M_{\mathrm{TV}}$,
3. Uniform flux total-variation bound $\sum_j |F_m^n(j) - F_m^n(j-1)| \le C_F$ along conservative
   updates $u_m^{n+1}(j) = \mathrm{conservativeUpdate}(\Delta t_m, \Delta x_m, u_m^n, F_m^n, j)$,
4. Initial $L^1_{\mathrm{loc}}$ convergence $U_m(0, \cdot) \to u_0$ on compact sets.
Then there exist a strictly increasing subsequence $\varphi : \mathbb{N} \to \mathbb{N}$ and a limit
`u_lim : ℝ → ℝ → ℝ` satisfying joint measurability, $|u_{\mathrm{lim}}(t, x)| \le M_u$, locally
integrable time slices, initial trace `u_lim 0 =ᵐ[volume] u₀`, time continuity
$C([0, \infty); L^1_{\mathrm{loc}}(\mathbb{R}))$, local $L^1$ convergence on every time slice
$t \ge 0$, and a.e. pointwise convergence on $(0, \infty) \times \mathbb{R}$. -/
theorem exists_subseq_tendsto_fvTimeSpaceApprox
    {dt dx : ℕ → ℝ} (hdt_pos : ∀ m, 0 < dt m) (hdx_pos : ∀ m, 0 < dx m)
    (hdt_lim : Tendsto dt atTop (𝓝 0))
    {M_u M_TV C_F : ℝ} (hMu : 0 ≤ M_u) (hMTV : 0 ≤ M_TV) (hCF : 0 ≤ C_F)
    {u F : ℕ → ℕ → ℤ → ℝ}
    (hupd : ∀ m n j, u m (n + 1) j = conservativeUpdate (dt m) (dx m) (u m n) (F m n) j)
    (hu_bdd : ∀ m n j, |u m n j| ≤ M_u)
    (hu_tv : ∀ m n, HasBoundedDiscreteTV (u m n) ∧ discreteTotalVariation (u m n) ≤ M_TV)
    (hF_tv : ∀ m n, Summable (fun j : ℤ ↦ |F m n j - F m n (j - 1)|) ∧
      ∑' j : ℤ, |F m n j - F m n (j - 1)| ≤ C_F)
    {u₀ : ℝ → ℝ} (hu₀_loc : LocallyIntegrable u₀ volume)
    (hu₀_tendsto : ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun m ↦ ∫⁻ x in K, ‖fvSpaceApprox (dx m) (u m 0) x - u₀ x‖ₑ ∂volume)
        atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (u_lim : ℝ → ℝ → ℝ),
      StrictMono φ ∧
      Measurable (Function.uncurry u_lim) ∧
      (∀ t ≥ 0, ∀ x, |u_lim t x| ≤ M_u) ∧
      (∀ t ≥ 0, LocallyIntegrable (u_lim t) volume) ∧
      u_lim 0 =ᵐ[volume] u₀ ∧
      (∀ K : Set ℝ, IsCompact K → ∀ t₀ ≥ 0,
        Tendsto (fun t ↦ eLpNorm (fun x ↦ u_lim t x - u_lim t₀ x) 1 (volume.restrict K))
          (𝓝[Ici 0] t₀) (𝓝 0)) ∧
      (∀ t ≥ 0, ∀ K : Set ℝ, IsCompact K →
        Tendsto (fun k ↦ ∫⁻ x in K,
          ‖fvTimeSpaceApprox (dt (φ k)) (dx (φ k)) (u (φ k)) t x - u_lim t x‖ₑ ∂volume)
          atTop (𝓝 0)) ∧
      (∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod volume),
        Tendsto (fun k ↦ fvTimeSpaceApprox (dt (φ k)) (dx (φ k)) (u (φ k)) p.1 p.2)
          atTop (𝓝 (u_lim p.1 p.2))) := by
  -- Step 1: Rational-time BV extraction and discrete time-Lipschitz control.
  let U : ℕ → ℝ → ℝ → ℝ := fun m t x ↦ fvTimeSpaceApprox (dt m) (dx m) (u m) t x
  have hU_meas : ∀ m t, Measurable (U m t) := fun m t ↦ measurable_fvSpaceApprox (dx m) _
  have hU_bdd : ∀ m t x, 0 ≤ t → |U m t x| ≤ M_u :=
    fun m t x _ ↦ abs_fvTimeSpaceApprox_le _ (hu_bdd m) t x
  have hU_tv : ∀ m t, 0 ≤ t → TauCeti.totalVariationOn volume ⊤ (U m t) ≤ ENNReal.ofReal M_TV := by
    intro m t _
    exact (totalVariationOn_fvSpaceApprox_le (hdx_pos m) (hu_tv m _).1 ⊤).trans
      (ENNReal.ofReal_le_ofReal (hu_tv m _).2)
  obtain ⟨φ, vQ, hφ_mono, hvQ_meas, hvQ_bdd, hvQ_lim⟩ :=
    exists_subseq_tendsto_rational_l1 hMu hMTV hU_meas hU_bdd hU_tv
  have hU_time : ∀ m s t, 0 ≤ s → 0 ≤ t → ∀ Ω : Set ℝ,
      ∫⁻ x in Ω, ‖U m t x - U m s x‖ₑ ∂volume ≤ ENNReal.ofReal (C_F * (|t - s| + dt m)) :=
    fun m s t hs ht Ω ↦ setLIntegral_fvTimeSpaceApprox_time_step_le (hdt_pos m) (hdx_pos m) hCF
      (hupd m) (hF_tv m) hs ht Ω
  -- Step 2: Pass the time-Lipschitz estimate to rational-time limits `vQ`.
  have hdt_φ_pos : ∀ j, 0 < dt (φ j) := fun j ↦ hdt_pos (φ j)
  have hdt_φ_lim : Tendsto (fun j ↦ dt (φ j)) atTop (𝓝 0) := hdt_lim.comp hφ_mono.tendsto_atTop
  have hrat_lip : ∀ {q r : ℚ}, 0 ≤ q → 0 ≤ r → ∀ K : Set ℝ, IsCompact K →
      ∫⁻ x in K, ‖vQ q x - vQ r x‖ₑ ∂volume ≤ ENNReal.ofReal (C_F * |(q : ℝ) - r|) :=
    fun {q r} hq hr K hK ↦ setLIntegral_time_lip_of_tendsto hdt_φ_pos hdt_φ_lim hCF
      (fun j ↦ hU_meas (φ j)) (fun j ↦ hU_time (φ j)) (by exact_mod_cast hr)
      (by exact_mod_cast hq) (hvQ_meas q hq) (hvQ_lim r K hr hK) (hvQ_lim q K hq hK)
  -- Step 3: Define the truncated limsup `u_lim` of dyadic floor approximations and verify bounds.
  let u_lim : ℝ → ℝ → ℝ := truncatedLimsup M_u vQ
  have hu_lim_meas : Measurable (Function.uncurry u_lim) := measurable_truncatedLimsup hvQ_meas
  have hu_lim_bdd : ∀ t ≥ 0, ∀ x, |u_lim t x| ≤ M_u :=
    fun t ht x ↦ abs_truncatedLimsup_le hMu vQ ht x
  have hu_lim_loc : ∀ t ≥ 0, LocallyIntegrable (u_lim t) volume := fun t ht ↦
    (memLp_top_of_bound
      (hu_lim_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      M_u (Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using hu_lim_bdd t ht x)).locallyIntegrable le_top
  -- Step 4: Time-slice `L¹_loc` convergence of `U (φ k) t` to `u_lim t` and initial trace.
  have hu_conv : ∀ t ≥ 0, ∀ K : Set ℝ, IsCompact K →
      Tendsto (fun k ↦ ∫⁻ x in K, ‖U (φ k) t x - u_lim t x‖ₑ ∂volume) atTop (𝓝 0) :=
    fun t ht K hK ↦ slice_tendsto_truncatedLimsup hdt_φ_lim hMu hCF (fun j ↦ hU_meas (φ j))
      (fun j ↦ hU_time (φ j)) hvQ_meas hvQ_bdd hvQ_lim hrat_lip ht hK
  have hu_init : u_lim 0 =ᵐ[volume] u₀ :=
    truncatedLimsup_zero_ae_eq (fun j ↦ hU_meas (φ j))
      (hu_lim_meas.comp (measurable_const.prodMk measurable_id)) hu₀_loc
      (fun K hK ↦ ((hu₀_tendsto K hK).comp hφ_mono.tendsto_atTop).congr fun k ↦
        lintegral_congr fun x ↦ by simp [U])
      (hu_conv 0 le_rfl)
  -- Step 5: Time continuity `C([0, ∞); L¹_loc(ℝ))` from the limiting time-Lipschitz bound.
  have hu_time_lip : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → ∀ K : Set ℝ, IsCompact K →
      ∫⁻ x in K, ‖u_lim t x - u_lim s x‖ₑ ∂volume ≤ ENNReal.ofReal (C_F * |t - s|) := by
    intro s t hs ht K hK
    exact setLIntegral_time_lip_of_tendsto hdt_φ_pos hdt_φ_lim hCF
      (fun j ↦ hU_meas (φ j)) (fun j ↦ hU_time (φ j)) hs ht
      (hu_lim_meas.comp (measurable_const.prodMk measurable_id))
      (hu_conv s hs K hK) (hu_conv t ht K hK)
  have hu_cont : ∀ K : Set ℝ, IsCompact K → ∀ t₀ ≥ 0,
      Tendsto (fun t ↦ eLpNorm (fun x ↦ u_lim t x - u_lim t₀ x) 1 (volume.restrict K))
        (𝓝[Ici 0] t₀) (𝓝 0) := by
    intro K hK t₀ ht₀
    have hbd : ∀ t ≥ 0, eLpNorm (fun x ↦ u_lim t x - u_lim t₀ x) 1 (volume.restrict K) ≤
        ENNReal.ofReal (C_F * |t - t₀|) := fun t ht ↦ by
      rw [eLpNorm_one_eq_lintegral_eNorm]
      · exact hu_time_lip ht₀ ht K hK
      · exact ((hu_lim_meas.comp (measurable_const.prodMk measurable_id)).sub
          (hu_lim_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    have hlim0 : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (C_F * |t - t₀|)) (𝓝[Ici 0] t₀) (𝓝 0) := by
      have hc : Continuous fun t : ℝ ↦ ENNReal.ofReal (C_F * |t - t₀|) :=
        ENNReal.continuous_ofReal.comp
          (continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const)))
      simpa using hc.continuousWithinAt.tendsto (x := t₀) (s := Ici 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
      (Eventually.of_forall fun _ ↦ by positivity)
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht ↦ hbd t ht))
  -- Step 6: Diagonal extraction for a.e. space-time convergence on `(0, ∞) × ℝ`.
  have hU_φ_meas : ∀ j, Measurable (Function.uncurry (U (φ j))) := fun j ↦
    measurable_fvTimeSpaceApprox (dt (φ j)) (dx (φ j)) (u (φ j))
  have hbox_lim : ∀ N : ℕ, Tendsto (fun k ↦
      ∫⁻ p in Set.Icc (0 : ℝ) (N + 1) ×ˢ Metric.closedBall (0 : ℝ) (N + 1),
        ‖U (φ k) p.1 p.2 - u_lim p.1 p.2‖ₑ ∂((volume.restrict (Ioi (0 : ℝ))).prod volume))
      atTop (𝓝 0) :=
    box_lintegral_tendsto_zero hU_φ_meas hMu (fun j t x ht ↦ hU_bdd (φ j) t x ht)
      hu_lim_meas hu_lim_bdd hu_conv
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := exists_diagonal_ae_tendsto_prod hU_φ_meas hu_lim_meas hbox_lim
  exact ⟨φ ∘ ψ, u_lim, hφ_mono.comp hψ_mono, hu_lim_meas, hu_lim_bdd, hu_lim_loc, hu_init,
    hu_cont, fun t ht K hK ↦ (hu_conv t ht K hK).comp hψ_mono.tendsto_atTop, hψ_ae⟩

end BVCompactness1D

end NumericalAnalysis.FiniteVolume
