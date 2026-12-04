/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QuantitativeRectifiability.RieszCompactnessTransfer
public import PaperLib.Analysis.QuantitativeRectifiability.RieszChristCubes

import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Universal Convexity Monotonicity of Riesz Differences

This module proves **Theorem 4** (universal convexity monotonicity of `rieszDiff` without any slab
assumption), controlling the upward drift of the scale-only jump amplitude across non-flat escape
steps of bounded scale depth `1 ≤ m ≤ K_step`:

1. `exists_porous_point_of_isADRMeasureWith`: every globally `(n, A)`-ADR set is uniformly porous
   with explicit constant `adrPorosityConst n A`.
2. `abs_rieszPotential_le_of_isADRMeasureWith` and `abs_rieszPotential_sub_le_of_convexOn`:
   explicit uniform potential and Lipschitz bounds on `closedBall 0 10` / `closedBall 0 6`.
3. `exists_away_pair_of_zeroGrad`: 1D-convexity plus porosity shows that on a global ADR limit with
   vanishing off-set Riesz gradient, any pair `p₁, p₂ ∈ closedBall z (1 / 2) \ E` is dominated up
   to `δ / 2` by a well-separated pair `x₁, x₂ ∈ closedBall z (7 / 4)` with
   `convexMonoPorosityRadius n A δ ≤ infDist x_i E`.
4. `universal_scaleJump_mono_of_wideShellEnergy`: compactness transfer to finite wide-shell energy
   on any `(n, C)`-AD-regular set `E`.
-/

open MeasureTheory Filter Topology Set Metric
open PaperLib.MeasureTheory (tendsto_infDist_moving lintegral_wideShellSet_lt_top)
open scoped NNReal ENNReal RealInnerProductSpace

namespace MeasureTheory

public section

variable {n : ℕ}

section Porosity

/-- Explicit porosity constant for a globally `(n, A)`-ADR measure in `ℝ^{n+1}`. -/
noncomputable def adrPorosityConst (n : ℕ) (A : ℝ) : ℝ :=
  (1 / 2) * min (1 / 4) (1 / (2 * (4 : ℝ) ^ (2 * n + 1) * A ^ 2))

@[simp] lemma adrPorosityConst_zero (n : ℕ) : adrPorosityConst n 0 = 0 := by
  unfold adrPorosityConst; norm_num

lemma adrPorosityConst_pos {A : ℝ} (hA : 0 < A) : 0 < adrPorosityConst n A := by
  unfold adrPorosityConst
  have h1 : (0 : ℝ) < 1 / 4 := by norm_num
  have h2 : (0 : ℝ) < 1 / (2 * (4 : ℝ) ^ (2 * n + 1) * A ^ 2) := by positivity
  have hmin := lt_min h1 h2
  positivity

lemma adrPorosityConst_le (n : ℕ) (A : ℝ) : adrPorosityConst n A ≤ 1 / 8 := by
  unfold adrPorosityConst
  linarith [min_le_left (1 / 4 : ℝ) (1 / (2 * (4 : ℝ) ^ (2 * n + 1) * A ^ 2))]

/-- Every globally `(n, A)`-ADR set `E ⊆ ℝ^{n+1}` is uniformly porous: every ball `ball c R`
contains a point `x ∈ ball c (R / 2)` at distance at least `adrPorosityConst n A * R` from `E`. -/
lemma exists_porous_point_of_isADRMeasureWith {A R : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hADR : IsADRMeasureWith n A μ E) (c : EuclideanSpace ℝ (Fin (n + 1))) (hR : 0 < R) :
    ∃ x ∈ Metric.ball c (R / 2), adrPorosityConst n A * R ≤ Metric.infDist x E := by
  have hA : 0 < A := hADR.C_pos
  set ρ : ℝ := min (1 / 4) (1 / (2 * (4 : ℝ) ^ (2 * n + 1) * A ^ 2))
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ_le : ρ ≤ 1 / 4 := min_le_left _ _
  have hρ_key : (4 : ℝ) ^ (2 * n + 1) * A ^ 2 * ρ ≤ 1 / 2 := by
    have h1 : ρ ≤ 1 / (2 * (4 : ℝ) ^ (2 * n + 1) * A ^ 2) := min_le_right _ _
    have hden : 0 < (4 : ℝ) ^ (2 * n + 1) * A ^ 2 := by positivity
    have h2 := mul_le_mul_of_nonneg_left h1 hden.le
    calc (4 : ℝ) ^ (2 * n + 1) * A ^ 2 * ρ
        ≤ (4 : ℝ) ^ (2 * n + 1) * A ^ 2 * (1 / (2 * (4 : ℝ) ^ (2 * n + 1) * A ^ 2)) := h2
      _ = 1 / 2 := by field_simp [hden.ne']
  have hpor_eq : adrPorosityConst n A = ρ / 2 := by unfold adrPorosityConst; ring
  set ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hvol_ball : ∀ (x : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ}, 0 < r →
      volume (Metric.ball x r) = ENNReal.ofReal (r ^ (n + 1) * ω) := fun x {r} hr ↦ by
    rw [Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (pow_nonneg hr.le _)]
    congr 1
    exact (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  -- Cardinality bound for any `(2 * ρ * R)`-separated finite subset of `ball c (R / 2)`
  have hcard_bd : ∀ S : Finset (EuclideanSpace ℝ (Fin (n + 1))),
      (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball c (R / 2) →
      (S : Set (EuclideanSpace ℝ (Fin (n + 1)))).Pairwise (fun a b ↦ 2 * ρ * R ≤ dist a b) →
      (S.card : ℝ) ≤ ρ⁻¹ ^ (n + 1) := fun S hSsub hSsep ↦ by
    have hdisj : (S : Set (EuclideanSpace ℝ (Fin (n + 1)))).PairwiseDisjoint
        (fun a ↦ Metric.ball a (ρ * R)) := by
      intro a ha b hb hab
      refine Set.disjoint_left.mpr fun z hza hzb ↦ ?_
      have h1 : dist z a < ρ * R := Metric.mem_ball.mp hza
      have h2 : dist z b < ρ * R := Metric.mem_ball.mp hzb
      have h3 : 2 * ρ * R ≤ dist a b := hSsep ha hb hab
      linarith [dist_triangle_left a b z]
    have hsub : (⋃ a ∈ S, Metric.ball a (ρ * R)) ⊆ Metric.ball c R := by
      intro z hz
      simp only [mem_iUnion] at hz
      obtain ⟨a, haS, hza⟩ := hz
      have h1 : dist a c < R / 2 := Metric.mem_ball.mp (hSsub haS)
      have h2 : dist z a < ρ * R := Metric.mem_ball.mp hza
      exact Metric.mem_ball.mpr (by nlinarith [dist_triangle z a c])
    have hvol_le : ENNReal.ofReal ((S.card : ℝ) * ((ρ * R) ^ (n + 1) * ω)) ≤
        ENNReal.ofReal (R ^ (n + 1) * ω) := by
      calc ENNReal.ofReal ((S.card : ℝ) * ((ρ * R) ^ (n + 1) * ω))
          = ∑ a ∈ S, volume (Metric.ball a (ρ * R)) := by
            simp_rw [hvol_ball _ (mul_pos hρ_pos hR)]
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ = volume (⋃ a ∈ S, Metric.ball a (ρ * R)) :=
            (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball).symm
        _ ≤ volume (Metric.ball c R) := measure_mono hsub
        _ = ENNReal.ofReal (R ^ (n + 1) * ω) := hvol_ball c hR
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_le
    rw [mul_pow] at hreal
    have hden : 0 < ρ ^ (n + 1) * (R ^ (n + 1) * ω) := by positivity
    have hmul : (S.card : ℝ) * (ρ ^ (n + 1) * (R ^ (n + 1) * ω)) ≤
        ρ⁻¹ ^ (n + 1) * (ρ ^ (n + 1) * (R ^ (n + 1) * ω)) := by
      have hinv : ρ⁻¹ ^ (n + 1) * ρ ^ (n + 1) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hρ_pos.ne', one_pow]
      calc (S.card : ℝ) * (ρ ^ (n + 1) * (R ^ (n + 1) * ω))
          = (S.card : ℝ) * (ρ ^ (n + 1) * R ^ (n + 1) * ω) := by ring
        _ ≤ R ^ (n + 1) * ω := hreal
        _ = ρ⁻¹ ^ (n + 1) * (ρ ^ (n + 1) * (R ^ (n + 1) * ω)) := by
            rw [← mul_assoc, hinv, one_mul]
    exact le_of_mul_le_mul_right hmul hden
  -- Extract maximal `(2 * ρ * R)`-separated net `S ⊆ ball c (R / 2)`
  let P : ℕ → Prop := fun k ↦ ∃ S : Finset (EuclideanSpace ℝ (Fin (n + 1))),
    S.card = k ∧ (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ Metric.ball c (R / 2) ∧
    (S : Set (EuclideanSpace ℝ (Fin (n + 1)))).Pairwise (fun a b ↦ 2 * ρ * R ≤ dist a b)
  set Nmax := Nat.ceil (ρ⁻¹ ^ (n + 1))
  have hP_bd : ∀ k, P k → k ≤ Nmax := by
    rintro k ⟨S, hcard, hsub, hsep⟩
    exact Nat.cast_le.mp (hcard ▸ (hcard_bd S hsub hsep).trans (Nat.le_ceil _))
  have hmax_aux : ∀ m : ℕ, P 0 → ∃ k ≤ m, P k ∧ ∀ j ≤ m, P j → j ≤ k := by
    intro m hP0
    induction m with
    | zero => exact ⟨0, le_rfl, hP0, fun j hj _ ↦ by omega⟩
    | succ m ih =>
      by_cases hPm : P (m + 1)
      · exact ⟨m + 1, le_rfl, hPm, fun j hj _ ↦ hj⟩
      · obtain ⟨k, hkm, hPk, hmax⟩ := ih
        exact ⟨k, Nat.le_succ_of_le hkm, hPk, fun j hj hPj ↦ by
          rcases eq_or_lt_of_le hj with rfl | hlt
          · exact absurd hPj hPm
          · exact hmax j (Nat.lt_succ_iff.mp hlt) hPj⟩
  have hP0 : P 0 := ⟨∅, rfl, by simp, by simp⟩
  obtain ⟨kmax, _, ⟨S, hScard, hSsub, hSsep⟩, hmax⟩ := hmax_aux Nmax hP0
  have hScov : Metric.ball c (R / 2) ⊆ ⋃ a ∈ S, Metric.ball a (2 * ρ * R) := by
    intro x hx
    by_contra hnot
    simp only [mem_iUnion, Metric.mem_ball, not_exists, not_lt] at hnot
    have hxS : x ∉ S := fun hxS ↦ by
      have h1 := hnot x hxS
      rw [dist_self] at h1
      linarith [mul_pos hρ_pos hR]
    let S' : Finset (EuclideanSpace ℝ (Fin (n + 1))) := insert x S
    have hPsucc : P (kmax + 1) := by
      refine ⟨S', by rw [Finset.card_insert_of_notMem hxS, hScard], ?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact hx
        · exact hSsub hyS
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | haS <;>
          rcases Finset.mem_insert.mp hb with rfl | hbS
        · exact absurd rfl hab
        · exact hnot b hbS
        · rw [dist_comm]; exact hnot a haS
        · exact hSsep haS hbS hab
    have hle := hmax (kmax + 1) (hP_bd _ hPsucc) hPsucc
    omega
  -- Volume lower bound on `S.card`
  have hS_lo : 1 ≤ (S.card : ℝ) * (4 * ρ) ^ (n + 1) := by
    have hvol_lo : ENNReal.ofReal ((R / 2) ^ (n + 1) * ω) ≤
        ENNReal.ofReal ((S.card : ℝ) * ((2 * ρ * R) ^ (n + 1) * ω)) := by
      calc ENNReal.ofReal ((R / 2) ^ (n + 1) * ω)
          = volume (Metric.ball c (R / 2)) := (hvol_ball c (half_pos hR)).symm
        _ ≤ volume (⋃ a ∈ S, Metric.ball a (2 * ρ * R)) := measure_mono hScov
        _ ≤ ∑ a ∈ S, volume (Metric.ball a (2 * ρ * R)) := measure_biUnion_finset_le S _
        _ = ENNReal.ofReal ((S.card : ℝ) * ((2 * ρ * R) ^ (n + 1) * ω)) := by
            simp_rw [hvol_ball _ (show 0 < 2 * ρ * R by positivity)]
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_lo
    have hden : 0 < (R / 2) ^ (n + 1) * ω := by positivity
    have hmul : 1 * ((R / 2) ^ (n + 1) * ω) ≤
        ((S.card : ℝ) * (4 * ρ) ^ (n + 1)) * ((R / 2) ^ (n + 1) * ω) := by
      have h4 : (4 * ρ) ^ (n + 1) * (R / 2) ^ (n + 1) = (2 * ρ * R) ^ (n + 1) := by
        rw [← mul_pow]; congr 1; ring
      calc 1 * ((R / 2) ^ (n + 1) * ω) = (R / 2) ^ (n + 1) * ω := one_mul _
        _ ≤ (S.card : ℝ) * ((2 * ρ * R) ^ (n + 1) * ω) := hreal
        _ = ((S.card : ℝ) * (4 * ρ) ^ (n + 1)) * ((R / 2) ^ (n + 1) * ω) := by
            rw [← h4]; ring
    exact le_of_mul_le_mul_right hmul hden
  -- Contradiction if every `a ∈ S` has `infDist a E < (ρ / 2) * R`
  by_contra hno
  push Not at hno
  have hall : ∀ a ∈ S, ∃ y ∈ E, dist a y < (ρ / 2) * R := fun a haS ↦ by
    have hlt : Metric.infDist a E < (ρ / 2) * R := by
      rw [← hpor_eq]; exact hno a (hSsub haS)
    exact (Metric.infDist_lt_iff hADR.nonempty).mp hlt
  choose y hyE hdist using hall
  have hball_sub : ∀ a (ha : a ∈ S),
      Metric.ball (y a ha) ((ρ / 2) * R) ⊆ Metric.ball a (ρ * R) := fun a ha z hz ↦ by
    have h1 : dist z (y a ha) < (ρ / 2) * R := Metric.mem_ball.mp hz
    have h2 : dist a (y a ha) < (ρ / 2) * R := hdist a ha
    rw [dist_comm] at h2
    exact Metric.mem_ball.mpr (by linarith [dist_triangle z (y a ha) a])
  have hdisj_y : (S.attach : Set {a // a ∈ S}).PairwiseDisjoint
      (fun a ↦ Metric.ball (y a.1 a.2) ((ρ / 2) * R)) := by
    intro a _ b _ hab
    refine Set.disjoint_left.mpr fun z hza hzb ↦ ?_
    have h1 : dist z a.1 < ρ * R := Metric.mem_ball.mp (hball_sub a.1 a.2 hza)
    have h2 : dist z b.1 < ρ * R := Metric.mem_ball.mp (hball_sub b.1 b.2 hzb)
    have hne : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    have h3 : 2 * ρ * R ≤ dist a.1 b.1 := hSsep a.2 b.2 hne
    linarith [dist_triangle_left a.1 b.1 z]
  have hsub_c : (⋃ a ∈ S.attach, Metric.ball (y a.1 a.2) ((ρ / 2) * R)) ⊆ Metric.ball c R := by
    intro z hz
    simp only [mem_iUnion] at hz
    obtain ⟨a, _, hza⟩ := hz
    have h1 : dist z a.1 < ρ * R := Metric.mem_ball.mp (hball_sub a.1 a.2 hza)
    have h2 : dist a.1 c < R / 2 := Metric.mem_ball.mp (hSsub a.2)
    exact Metric.mem_ball.mpr (by nlinarith [dist_triangle z a.1 c])
  have hμ_le : ENNReal.ofReal ((S.card : ℝ) * (A⁻¹ * ((ρ / 2) * R) ^ n)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ n * A * R ^ n) := by
    calc ENNReal.ofReal ((S.card : ℝ) * (A⁻¹ * ((ρ / 2) * R) ^ n))
        = ∑ _a ∈ S.attach, ENNReal.ofReal (A⁻¹ * ((ρ / 2) * R) ^ n) := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ∑ a ∈ S.attach, μ (Metric.ball (y a.1 a.2) ((ρ / 2) * R)) :=
          Finset.sum_le_sum fun a _ ↦ hADR.le_ball (hyE a.1 a.2) (by positivity)
      _ = μ (⋃ a ∈ S.attach, Metric.ball (y a.1 a.2) ((ρ / 2) * R)) :=
          (measure_biUnion_finset hdisj_y fun _ _ ↦ measurableSet_ball).symm
      _ ≤ μ (Metric.ball c R) := measure_mono hsub_c
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ n * A * R ^ n) := hADR.hasUpperGrowth.2 c R hR
  have hμ_real := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hμ_le
  have hS_hi : (S.card : ℝ) * ρ ^ n ≤ (4 : ℝ) ^ n * A ^ 2 := by
    have hpow : ((ρ / 2) * R) ^ n = ρ ^ n * R ^ n / (2 : ℝ) ^ n := by
      rw [mul_pow, div_pow]; ring
    rw [hpow] at hμ_real
    have h4n : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    have hden : 0 < A⁻¹ * R ^ n / (2 : ℝ) ^ n := by positivity
    have hmul : ((S.card : ℝ) * ρ ^ n) * (A⁻¹ * R ^ n / (2 : ℝ) ^ n) ≤
        ((4 : ℝ) ^ n * A ^ 2) * (A⁻¹ * R ^ n / (2 : ℝ) ^ n) := by
      calc ((S.card : ℝ) * ρ ^ n) * (A⁻¹ * R ^ n / (2 : ℝ) ^ n)
          = (S.card : ℝ) * (A⁻¹ * (ρ ^ n * R ^ n / (2 : ℝ) ^ n)) := by ring
        _ ≤ (2 : ℝ) ^ n * A * R ^ n := hμ_real
        _ = ((4 : ℝ) ^ n * A ^ 2) * (A⁻¹ * R ^ n / (2 : ℝ) ^ n) := by
            rw [h4n]; field_simp [hA.ne']
    exact le_of_mul_le_mul_right hmul hden
  have hcontra : (1 : ℝ) ≤ 1 / 2 := by
    have hpow1 : (4 * ρ) ^ (n + 1) = (4 : ℝ) ^ (n + 1) * ρ * ρ ^ n := by
      rw [mul_pow, pow_succ]; ring
    have hpow2 : (4 : ℝ) ^ (n + 1) * (4 : ℝ) ^ n = (4 : ℝ) ^ (2 * n + 1) := by
      rw [← pow_add]; congr 1; omega
    calc (1 : ℝ) ≤ (S.card : ℝ) * (4 * ρ) ^ (n + 1) := hS_lo
      _ = (4 : ℝ) ^ (n + 1) * ρ * ((S.card : ℝ) * ρ ^ n) := by rw [hpow1]; ring
      _ ≤ (4 : ℝ) ^ (n + 1) * ρ * ((4 : ℝ) ^ n * A ^ 2) :=
          mul_le_mul_of_nonneg_left hS_hi (by positivity)
      _ = (4 : ℝ) ^ (2 * n + 1) * A ^ 2 * ρ := by rw [← hpow2]; ring
      _ ≤ 1 / 2 := hρ_key
  linarith

end Porosity

section PotentialBounds

private lemma abs_newtonKernel_le_on_annulus' (hn : 1 ≤ n)
    {z : EuclideanSpace ℝ (Fin (n + 1))} {δ R : ℝ} (hδ : 0 < δ) (_hR : δ ≤ R)
    (hlo : δ ≤ ‖z‖) (hhi : ‖z‖ ≤ R) :
    |newtonKernel n z| ≤ max (|Real.log δ| + |Real.log R|) (δ ^ (1 - (n : ℝ))) := by
  by_cases hn1 : n = 1
  · subst hn1
    rw [newtonKernel_one]
    refine le_trans ?_ (le_max_left _ _)
    have h1 : Real.log δ ≤ Real.log ‖z‖ := Real.log_le_log hδ hlo
    have h2 : Real.log ‖z‖ ≤ Real.log R := Real.log_le_log (hδ.trans_le hlo) hhi
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (Real.log δ), le_abs_self (Real.log R),
      abs_nonneg (Real.log δ), abs_nonneg (Real.log R)]
  · refine le_trans ?_ (le_max_right _ _)
    have hn2 : 2 ≤ n := by omega
    have hcoeff : |(-(((n : ℝ) - 1)⁻¹))| ≤ 1 := by
      have hge1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
      exact inv_le_one_of_one_le₀ hge1
    rw [newtonKernel_of_ne_one hn1, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
    calc |(-(((n : ℝ) - 1)⁻¹))| * ‖z‖ ^ (1 - (n : ℝ))
        ≤ 1 * ‖z‖ ^ (1 - (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (norm_nonneg z) _)
      _ = ‖z‖ ^ (1 - (n : ℝ)) := one_mul _
      _ ≤ δ ^ (1 - (n : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hδ hlo (by
            have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
            linarith)

/-- Explicit uniform upper bound on `|rieszPotential n μ z₀ x|` for `x ∈ closedBall 0 10` when
`z₀ ∈ ball 0 (1 / 2)` satisfies `adrPorosityConst n A ≤ infDist z₀ E`. -/
noncomputable def rieszPotBound (n : ℕ) (A : ℝ) : ℝ :=
  let A_ug := (2 : ℝ) ^ n * A
  let δ₀ := adrPorosityConst n A
  let C_far := ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * 121 * (2 * (2 : ℝ) ^ n * A_ug * (24 : ℝ)⁻¹)
  let C_loc := ((2 : ℝ) ^ (2 * n) + 18) * A_ug
  let M₂ := max (|Real.log 1| + |Real.log 35|) ((1 : ℝ) ^ (1 - (n : ℝ)))
  let M₁ := max (|Real.log δ₀| + |Real.log 24|) (δ₀ ^ (1 - (n : ℝ))) + δ₀ ^ (-(n : ℝ)) * 11
  C_far + C_loc + (M₂ + M₁) * (A_ug * (24 : ℝ) ^ n) + 1

lemma rieszPotBound_pos {A : ℝ} (hA : 0 < A) : 0 < rieszPotBound n A := by
  unfold rieszPotBound
  have hδ₀ : 0 < adrPorosityConst n A := adrPorosityConst_pos hA
  have hM₂ : 0 ≤ max (|Real.log 1| + |Real.log 35|) ((1 : ℝ) ^ (1 - (n : ℝ))) :=
    le_trans (by positivity) (le_max_left _ _)
  have hM₁ : 0 ≤ max (|Real.log (adrPorosityConst n A)| + |Real.log 24|)
      ((adrPorosityConst n A) ^ (1 - (n : ℝ))) + (adrPorosityConst n A) ^ (-(n : ℝ)) * 11 := by
    have h1 : 0 ≤ max (|Real.log (adrPorosityConst n A)| + |Real.log 24|)
        ((adrPorosityConst n A) ^ (1 - (n : ℝ))) := le_trans (by positivity) (le_max_left _ _)
    have h2 : 0 ≤ (adrPorosityConst n A) ^ (-(n : ℝ)) * 11 := by positivity
    linarith
  have hA_ug : 0 ≤ (2 : ℝ) ^ n * A := by positivity
  have hfar : 0 ≤ ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * 121 *
      (2 * (2 : ℝ) ^ n * ((2 : ℝ) ^ n * A) * (24 : ℝ)⁻¹) := by positivity
  have hloc : 0 ≤ ((2 : ℝ) ^ (2 * n) + 18) * ((2 : ℝ) ^ n * A) := by positivity
  have hprod : 0 ≤ (max (|Real.log 1| + |Real.log 35|) ((1 : ℝ) ^ (1 - (n : ℝ))) +
      (max (|Real.log (adrPorosityConst n A)| + |Real.log 24|)
        ((adrPorosityConst n A) ^ (1 - (n : ℝ))) +
        (adrPorosityConst n A) ^ (-(n : ℝ)) * 11)) *
      (((2 : ℝ) ^ n * A) * (24 : ℝ) ^ n) := mul_nonneg (by linarith) (by positivity)
  linarith

/-- Uniform quantitative bound on `|rieszPotential n μ z₀ x|` on `closedBall 0 10`. -/
lemma abs_rieszPotential_le_of_isADRMeasureWith {A : ℝ} (hn : 1 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hADR : IsADRMeasureWith n A μ E)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} (hz₀_ball : z₀ ∈ Metric.ball 0 (1 / 2))
    (hz₀_inf : adrPorosityConst n A ≤ Metric.infDist z₀ E)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ Metric.closedBall 0 10) :
    |rieszPotential n μ z₀ x| ≤ rieszPotBound n A := by
  have hA : 0 < A := hADR.C_pos
  have hμ : HasUpperGrowth n ((2 : ℝ) ^ n * A) μ := hADR.hasUpperGrowth
  set A_ug : ℝ := (2 : ℝ) ^ n * A
  set δ₀ : ℝ := adrPorosityConst n A
  have hδ₀_pos : 0 < δ₀ := adrPorosityConst_pos hA
  have hδ₀_le : δ₀ ≤ 1 / 8 := adrPorosityConst_le n A
  have hz₀_null : μ (Metric.ball z₀ δ₀) = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) hADR.measure_compl
    intro hyE
    have h1 : Metric.infDist z₀ E ≤ dist z₀ y := Metric.infDist_le_dist_of_mem hyE
    have h2 : dist y z₀ < δ₀ := Metric.mem_ball.mp hy
    rw [dist_comm] at h2; linarith
  have hxz₀ : ‖x - z₀‖ ≤ 11 := by
    have hx' : ‖x‖ ≤ 10 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hz' : ‖z₀‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz₀_ball
    have htri : ‖x - z₀‖ ≤ ‖x‖ + ‖z₀‖ := norm_sub_le x z₀
    linarith
  set C_far : ℝ := ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * 121 * (2 * (2 : ℝ) ^ n * A_ug * (24 : ℝ)⁻¹)
  set C_loc : ℝ := ((2 : ℝ) ^ (2 * n) + 18) * A_ug
  set M₂ : ℝ := max (|Real.log 1| + |Real.log 35|) ((1 : ℝ) ^ (1 - (n : ℝ)))
  set M₁ : ℝ := max (|Real.log δ₀| + |Real.log 24|) (δ₀ ^ (1 - (n : ℝ))) + δ₀ ^ (-(n : ℝ)) * 11
  have hM₂_nn : 0 ≤ M₂ := le_trans (by positivity) (le_max_left _ _)
  have hM₁_nn : 0 ≤ M₁ := by
    have h1 : 0 ≤ max (|Real.log δ₀| + |Real.log 24|) (δ₀ ^ (1 - (n : ℝ))) :=
      le_trans (by positivity) (le_max_left _ _)
    have h2 : 0 ≤ δ₀ ^ (-(n : ℝ)) * 11 := by positivity
    linarith
  have hfar : ∫⁻ y in (Metric.ball z₀ 24)ᶜ, ‖rieszPotentialIntegrand n z₀ x y‖ₑ ∂μ ≤
      ENNReal.ofReal C_far := by
    have hpt : ∀ y ∈ (Metric.ball z₀ 24)ᶜ,
        ‖rieszPotentialIntegrand n z₀ x y‖ₑ ≤
          ENNReal.ofReal (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * 121) *
            ENNReal.ofReal (‖z₀ - y‖ ^ (-(n : ℝ) - 1)) := fun y hy ↦ by
      have hy24 : (24 : ℝ) ≤ ‖z₀ - y‖ := by
        rw [mem_compl_iff, Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy; exact hy
      have hne : z₀ - y ≠ 0 := norm_pos_iff.mp (by linarith)
      have h2 : 2 * ‖x - z₀‖ ≤ ‖z₀ - y‖ := by linarith
      have ht := abs_newtonKernel_sub_taylor_le hn (z := z₀ - y) (h := x - z₀) hne h2
      have hadd : (z₀ - y) + (x - z₀) = x - y := by abel
      rw [hadd] at ht
      have hsq : ‖x - z₀‖ ^ 2 ≤ 121 := by nlinarith [norm_nonneg (x - z₀)]
      have ht' : |rieszPotentialIntegrand n z₀ x y| ≤
          ((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * 121 * ‖z₀ - y‖ ^ (-(n : ℝ) - 1) := by
        change |newtonKernel n (x - y) - newtonKernel n (z₀ - y) -
            ⟪rieszLayerKernel n (z₀ - y), x - z₀⟫| ≤ _
        refine ht.trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq (by positivity)) (Real.rpow_nonneg (norm_nonneg _) _)
      rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal ht'
    calc ∫⁻ y in (Metric.ball z₀ 24)ᶜ, ‖rieszPotentialIntegrand n z₀ x y‖ₑ ∂μ
        ≤ ∫⁻ y in (Metric.ball z₀ 24)ᶜ,
            ENNReal.ofReal (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * 121) *
              ENNReal.ofReal (‖z₀ - y‖ ^ (-(n : ℝ) - 1)) ∂μ :=
          setLIntegral_mono' measurableSet_ball.compl hpt
      _ = ENNReal.ofReal (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * 121) *
            ∫⁻ y in (Metric.ball z₀ 24)ᶜ, ENNReal.ofReal (‖z₀ - y‖ ^ (-(n : ℝ) - 1)) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (((n : ℝ) + 2) * (2 : ℝ) ^ (n + 1) * 121) *
            ENNReal.ofReal (2 * (2 : ℝ) ^ n * A_ug * (24 : ℝ)⁻¹) :=
          mul_le_mul_right (setLIntegral_rpow_neg_succ_le hμ z₀ (by norm_num)) _
      _ = ENNReal.ofReal C_far := by rw [← ENNReal.ofReal_mul (by positivity)]
  have hnear : ∫⁻ y in Metric.ball z₀ 24, ‖rieszPotentialIntegrand n z₀ x y‖ₑ ∂μ ≤
      ENNReal.ofReal (C_loc + (M₂ + M₁) * (A_ug * (24 : ℝ) ^ n)) := by
    have hae : Metric.ball z₀ 24 =ᵐ[μ] Metric.ball z₀ 24 \ Metric.ball z₀ δ₀ := by
      rw [ae_eq_set]
      exact ⟨measure_mono_null (fun y hy ↦ by
        have h1 : y ∈ Metric.ball z₀ 24 := hy.1
        have h2 : ¬ (y ∈ Metric.ball z₀ 24 ∧ y ∉ Metric.ball z₀ δ₀) := hy.2
        tauto) hz₀_null, by simp⟩
    rw [setLIntegral_congr hae]
    have hpt1 : ∀ y ∈ Metric.ball z₀ 24 \ Metric.ball z₀ δ₀,
        ‖rieszPotentialIntegrand n z₀ x y‖ₑ ≤
          ENNReal.ofReal |newtonKernel n (x - y)| + ENNReal.ofReal M₁ := fun y ⟨hyR, hyδ⟩ ↦ by
      have hlo : δ₀ ≤ ‖z₀ - y‖ := by
        rw [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hyδ; exact hyδ
      have hhi : ‖z₀ - y‖ ≤ 24 := by
        rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hyR; exact hyR.le
      have hG := abs_newtonKernel_le_on_annulus' hn hδ₀_pos (by linarith) hlo hhi
      have hK : |⟪rieszLayerKernel n (z₀ - y), x - z₀⟫| ≤ δ₀ ^ (-(n : ℝ)) * 11 := by
        calc |⟪rieszLayerKernel n (z₀ - y), x - z₀⟫|
            ≤ ‖rieszLayerKernel n (z₀ - y)‖ * ‖x - z₀‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖z₀ - y‖ ^ (-(n : ℝ)) * ‖x - z₀‖ :=
              mul_le_mul_of_nonneg_right (norm_rieszLayerKernel_le _) (norm_nonneg _)
          _ ≤ δ₀ ^ (-(n : ℝ)) * 11 :=
              mul_le_mul
                (Real.rpow_le_rpow_of_nonpos hδ₀_pos hlo (neg_nonpos.mpr (Nat.cast_nonneg n)))
                hxz₀ (norm_nonneg _) (by positivity)
      rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_add (abs_nonneg _) hM₁_nn]
      refine ENNReal.ofReal_le_ofReal ?_
      have htri : |rieszPotentialIntegrand n z₀ x y| ≤
          |newtonKernel n (x - y)| + |newtonKernel n (z₀ - y)| +
            |⟪rieszLayerKernel n (z₀ - y), x - z₀⟫| := by
        change |newtonKernel n (x - y) - newtonKernel n (z₀ - y) -
            ⟪rieszLayerKernel n (z₀ - y), x - z₀⟫| ≤ _
        calc |newtonKernel n (x - y) - newtonKernel n (z₀ - y) -
              ⟪rieszLayerKernel n (z₀ - y), x - z₀⟫|
            ≤ |newtonKernel n (x - y) - newtonKernel n (z₀ - y)| +
                |⟪rieszLayerKernel n (z₀ - y), x - z₀⟫| := abs_sub _ _
          _ ≤ |newtonKernel n (x - y)| + |newtonKernel n (z₀ - y)| +
                |⟪rieszLayerKernel n (z₀ - y), x - z₀⟫| := by
              linarith [abs_sub (newtonKernel n (x - y)) (newtonKernel n (z₀ - y))]
      linarith
    have hball_le : μ (Metric.ball z₀ 24) ≤ ENNReal.ofReal (A_ug * (24 : ℝ) ^ n) :=
      hμ.2 z₀ 24 (by norm_num)
    have hG_bd : ∫⁻ y in Metric.ball z₀ 24, ENNReal.ofReal |newtonKernel n (x - y)| ∂μ ≤
        ENNReal.ofReal (C_loc + M₂ * (A_ug * (24 : ℝ) ^ n)) := by
      have hsplit : Metric.ball z₀ 24 ⊆ Metric.ball x 1 ∪ (Metric.ball z₀ 24 \ Metric.ball x 1) :=
        fun y hy ↦ by
          by_cases h1 : y ∈ Metric.ball x 1 <;> [exact Or.inl h1; exact Or.inr ⟨hy, h1⟩]
      have h1 : ∫⁻ y in Metric.ball x 1, ENNReal.ofReal |newtonKernel n (x - y)| ∂μ ≤
          ENNReal.ofReal C_loc := by
        have hloc := setLIntegral_abs_newtonKernel_ball_le hn hμ x one_pos le_rfl
        simpa [C_loc] using hloc
      have h2 : ∫⁻ y in Metric.ball z₀ 24 \ Metric.ball x 1,
          ENNReal.ofReal |newtonKernel n (x - y)| ∂μ ≤
          ENNReal.ofReal (M₂ * (A_ug * (24 : ℝ) ^ n)) := by
        have hpt2 : ∀ y ∈ Metric.ball z₀ 24 \ Metric.ball x 1,
            ENNReal.ofReal |newtonKernel n (x - y)| ≤ ENNReal.ofReal M₂ := fun y ⟨hyR, hy1⟩ ↦ by
          have hlo : (1 : ℝ) ≤ ‖x - y‖ := by
            rw [Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy1; exact hy1
          have hhi : ‖x - y‖ ≤ 35 := by
            rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hyR
            have htri : ‖x - y‖ ≤ ‖x - z₀‖ + ‖z₀ - y‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (x - z₀) (z₀ - y)
            linarith
          exact ENNReal.ofReal_le_ofReal
            (abs_newtonKernel_le_on_annulus' hn one_pos (by norm_num) hlo hhi)
        calc ∫⁻ y in Metric.ball z₀ 24 \ Metric.ball x 1,
              ENNReal.ofReal |newtonKernel n (x - y)| ∂μ
            ≤ ∫⁻ _y in Metric.ball z₀ 24 \ Metric.ball x 1, ENNReal.ofReal M₂ ∂μ :=
              setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt2
          _ = ENNReal.ofReal M₂ * μ (Metric.ball z₀ 24 \ Metric.ball x 1) := by
              rw [setLIntegral_const]
          _ ≤ ENNReal.ofReal M₂ * μ (Metric.ball z₀ 24) :=
              mul_le_mul_right (measure_mono sdiff_subset) _
          _ ≤ ENNReal.ofReal M₂ * ENNReal.ofReal (A_ug * (24 : ℝ) ^ n) :=
              mul_le_mul_right hball_le _
          _ = ENNReal.ofReal (M₂ * (A_ug * (24 : ℝ) ^ n)) := by
              rw [← ENNReal.ofReal_mul hM₂_nn]
      calc ∫⁻ y in Metric.ball z₀ 24, ENNReal.ofReal |newtonKernel n (x - y)| ∂μ
          ≤ ∫⁻ y in Metric.ball x 1 ∪ (Metric.ball z₀ 24 \ Metric.ball x 1),
              ENNReal.ofReal |newtonKernel n (x - y)| ∂μ := lintegral_mono_set hsplit
        _ ≤ ∫⁻ y in Metric.ball x 1, ENNReal.ofReal |newtonKernel n (x - y)| ∂μ +
              ∫⁻ y in Metric.ball z₀ 24 \ Metric.ball x 1,
                ENNReal.ofReal |newtonKernel n (x - y)| ∂μ := lintegral_union_le _ _ _
        _ ≤ ENNReal.ofReal C_loc + ENNReal.ofReal (M₂ * (A_ug * (24 : ℝ) ^ n)) := add_le_add h1 h2
        _ = ENNReal.ofReal (C_loc + M₂ * (A_ug * (24 : ℝ) ^ n)) := by
            rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hM₂_nn (by positivity))]
    have hmeas_G : Measurable fun y ↦ ENNReal.ofReal |newtonKernel n (x - y)| :=
      ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp
          (measurable_newtonKernel.comp (measurable_const.sub measurable_id)))
    calc ∫⁻ y in Metric.ball z₀ 24 \ Metric.ball z₀ δ₀, ‖rieszPotentialIntegrand n z₀ x y‖ₑ ∂μ
        ≤ ∫⁻ y in Metric.ball z₀ 24 \ Metric.ball z₀ δ₀,
            (ENNReal.ofReal |newtonKernel n (x - y)| + ENNReal.ofReal M₁) ∂μ :=
          setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpt1
      _ = ∫⁻ y in Metric.ball z₀ 24 \ Metric.ball z₀ δ₀,
            ENNReal.ofReal |newtonKernel n (x - y)| ∂μ +
            ENNReal.ofReal M₁ * μ (Metric.ball z₀ 24 \ Metric.ball z₀ δ₀) := by
          rw [lintegral_add_left hmeas_G, setLIntegral_const]
      _ ≤ ∫⁻ y in Metric.ball z₀ 24, ENNReal.ofReal |newtonKernel n (x - y)| ∂μ +
            ENNReal.ofReal M₁ * μ (Metric.ball z₀ 24) :=
          add_le_add (lintegral_mono_set sdiff_subset)
            (mul_le_mul_right (measure_mono sdiff_subset) _)
      _ ≤ ENNReal.ofReal (C_loc + M₂ * (A_ug * (24 : ℝ) ^ n)) +
            ENNReal.ofReal M₁ * ENNReal.ofReal (A_ug * (24 : ℝ) ^ n) :=
          add_le_add hG_bd (mul_le_mul_right hball_le _)
      _ = ENNReal.ofReal (C_loc + (M₂ + M₁) * (A_ug * (24 : ℝ) ^ n)) := by
          rw [← ENNReal.ofReal_mul hM₁_nn,
            ← ENNReal.ofReal_add (add_nonneg (by positivity) (mul_nonneg hM₂_nn (by positivity)))
              (mul_nonneg hM₁_nn (by positivity))]
          congr 1; ring
  have htot : ‖rieszPotential n μ z₀ x‖ₑ ≤ ENNReal.ofReal (rieszPotBound n A) := by
    calc ‖rieszPotential n μ z₀ x‖ₑ
        ≤ ∫⁻ y, ‖rieszPotentialIntegrand n z₀ x y‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ y in Metric.ball z₀ 24 ∪ (Metric.ball z₀ 24)ᶜ,
            ‖rieszPotentialIntegrand n z₀ x y‖ₑ ∂μ := by
          rw [union_compl_self, Measure.restrict_univ]
      _ ≤ ∫⁻ y in Metric.ball z₀ 24, ‖rieszPotentialIntegrand n z₀ x y‖ₑ ∂μ +
            ∫⁻ y in (Metric.ball z₀ 24)ᶜ, ‖rieszPotentialIntegrand n z₀ x y‖ₑ ∂μ :=
          lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal (C_loc + (M₂ + M₁) * (A_ug * (24 : ℝ) ^ n)) + ENNReal.ofReal C_far :=
          add_le_add hnear hfar
      _ = ENNReal.ofReal (C_far + C_loc + (M₂ + M₁) * (A_ug * (24 : ℝ) ^ n)) := by
          rw [← ENNReal.ofReal_add
            (add_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity))) (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (rieszPotBound n A) := by
          refine ENNReal.ofReal_le_ofReal ?_
          unfold rieszPotBound; dsimp only [A_ug, δ₀, C_far, C_loc, M₂, M₁]; linarith
  rw [← ofReal_norm, Real.norm_eq_abs] at htot
  exact (ENNReal.ofReal_le_ofReal_iff (rieszPotBound_pos hA).le).mp htot

/-- Any convex function on `ℝ^{n+1}` bounded in absolute value by `M ≥ 0` on `closedBall 0 10` is
`M`-Lipschitz on `closedBall 0 6`. -/
lemma abs_sub_le_of_convexOn_closedBall {U : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hconv : ConvexOn ℝ Set.univ U)
    (hbd : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 10, |U y| ≤ M)
    {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ Metric.closedBall 0 6) (hy : y ∈ Metric.closedBall 0 6) :
    |U x - U y| ≤ M * ‖x - y‖ := by
  have honeside : ∀ u v : EuclideanSpace ℝ (Fin (n + 1)),
      u ∈ Metric.closedBall 0 6 → v ∈ Metric.closedBall 0 6 → U v - U u ≤ M * ‖v - u‖ := by
    intro u v hu hv
    by_cases huv : v = u
    · subst huv; simp
    set d : ℝ := ‖v - u‖
    have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
    set e : EuclideanSpace ℝ (Fin (n + 1)) := d⁻¹ • (v - u)
    have he : ‖e‖ = 1 := by
      dsimp only [e]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), inv_mul_cancel₀ hd.ne']
    set z : EuclideanSpace ℝ (Fin (n + 1)) := v + (2 : ℝ) • e
    have hz10 : z ∈ Metric.closedBall 0 10 := by
      rw [Metric.mem_closedBall, dist_zero_right] at hv ⊢
      calc ‖v + (2 : ℝ) • e‖ ≤ ‖v‖ + ‖(2 : ℝ) • e‖ := norm_add_le _ _
        _ = ‖v‖ + 2 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num), he, mul_one]
        _ ≤ 10 := by linarith
    have hu10 : u ∈ Metric.closedBall 0 10 :=
      Metric.closedBall_subset_closedBall (by norm_num) hu
    have hcomb : (2 / (d + 2)) • u + (d / (d + 2)) • z = v := by
      have hd2 : d + 2 ≠ 0 := by linarith
      calc (2 / (d + 2)) • u + (d / (d + 2)) • z
          = (2 / (d + 2)) • u +
              ((d / (d + 2)) • v + ((2 / (d + 2)) • v - (2 / (d + 2)) • u)) := by
            dsimp only [z, e]
            rw [smul_add, smul_smul, smul_smul,
              show d / (d + 2) * 2 * d⁻¹ = 2 / (d + 2) by field_simp [hd.ne', hd2], smul_sub]
        _ = (d / (d + 2) + 2 / (d + 2)) • v := by rw [add_smul]; abel
        _ = v := by rw [show d / (d + 2) + 2 / (d + 2) = 1 by field_simp [hd2], one_smul]
    have hcv := hconv.2 (Set.mem_univ u) (Set.mem_univ z)
      (by positivity : 0 ≤ 2 / (d + 2)) (by positivity : 0 ≤ d / (d + 2))
      (by field_simp [show d + 2 ≠ 0 by linarith]; ring)
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hcv
    have hmul := mul_le_mul_of_nonneg_left hcv (by linarith : (0 : ℝ) ≤ d + 2)
    have hsimp : (d + 2) * (2 / (d + 2) * U u + d / (d + 2) * U z) = 2 * U u + d * U z := by
      field_simp [show d + 2 ≠ 0 by linarith]
    rw [hsimp] at hmul
    have hUz : U z - U u ≤ 2 * M := by
      linarith [(abs_le.mp (hbd z hz10)).2, (abs_le.mp (hbd u hu10)).1]
    have hstep : (d + 2) * (U v - U u) ≤ 2 * M * d := by nlinarith
    by_cases hsign : 0 ≤ U v - U u
    · nlinarith
    · nlinarith [mul_nonneg hM hd.le]
  rw [abs_le]
  constructor
  · have := honeside x y hx hy
    rw [norm_sub_rev] at this; linarith
  · exact honeside y x hy hx

/-- 1D convexity slope bound at a point of differentiability: for convex `g : ℝ → ℝ` with
derivative `d` at `0`, `d ≤ g 1 - g 0`; and with derivative `d` at `t > 1`, `g 1 - g 0 ≤ d`. -/
private lemma deriv_le_diff_of_convexOn {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) {d : ℝ}
    (hd : HasDerivAt g d 0) : d ≤ g 1 - g 0 := by
  have hslope_tend : Tendsto (fun t : ℝ ↦ (g t - g 0) / t) (𝓝[>] 0) (𝓝 d) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hd
    refine (h1.mono_left (nhdsWithin_mono 0
      (show Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ from fun t ht ↦ ne_of_gt ht))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [slope_def_field, div_eq_inv_mul]
  have hslope_le : ∀ᶠ t in 𝓝[>] (0 : ℝ), (g t - g 0) / t ≤ g 1 - g 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hc := hg.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hc
    rw [div_le_iff₀ ht0]; linarith
  exact le_of_tendsto hslope_tend hslope_le

private lemma diff_le_deriv_of_convexOn {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    {t d : ℝ} (ht : 1 < t) (hd : HasDerivAt g d t) : g 1 - g 0 ≤ d := by
  have ht0 : 0 < t := by linarith
  have h1t : g 1 - g 0 ≤ (g t - g 0) / t := by
    have hc := hg.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
      (by positivity : 0 ≤ (t - 1) / t) (by positivity : 0 ≤ 1 / t)
      (by field_simp [ht0.ne']; ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at hc
    rw [one_div_mul_cancel ht0.ne'] at hc
    rw [le_div_iff₀ ht0]
    have hmul := mul_le_mul_of_nonneg_left hc ht0.le
    have hs : t * ((t - 1) / t * g 0 + 1 / t * g t) = (t - 1) * g 0 + g t := by
      field_simp [ht0.ne']
    linarith
  have hslope_tend : Tendsto (fun s : ℝ ↦ (g s - g t) / (s - t)) (𝓝[<] t) (𝓝 d) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hd
    refine (h1.mono_left (nhdsWithin_mono t
      (show Set.Iio t ⊆ {t}ᶜ from fun s hs ↦ ne_of_lt hs))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
    simp [slope_def_field, div_eq_inv_mul]
  have hslope_ge : ∀ᶠ s in 𝓝[<] t, (g t - g 0) / t ≤ (g s - g t) / (s - t) := by
    filter_upwards [Ioo_mem_nhdsLT ht0] with s ⟨hs0, hst⟩
    have hc := hg.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
      (by positivity : 0 ≤ (t - s) / t) (by positivity : 0 ≤ s / t)
      (by field_simp [ht0.ne']; ring)
    simp only [smul_eq_mul, mul_zero, zero_add] at hc
    have hst_id : s / t * t = s := div_mul_cancel₀ s ht0.ne'
    rw [hst_id] at hc
    have hmul := mul_le_mul_of_nonneg_left hc ht0.le
    have hs' : t * ((t - s) / t * g 0 + s / t * g t) = (t - s) * g 0 + s * g t := by
      field_simp [ht0.ne']
    have hts : 0 < t - s := by linarith
    have hgt : (t - s) * (g t - g 0) ≤ t * (g t - g s) := by nlinarith
    have hdiv : (g t - g 0) / t ≤ (g t - g s) / (t - s) := by
      rw [div_le_div_iff₀ ht0 hts]; linarith
    have hneg : (g t - g s) / (t - s) = (g s - g t) / (s - t) := by
      field_simp [hts.ne', (show s - t ≠ 0 by linarith)]
      ring
    linarith
  exact h1t.trans (ge_of_tendsto hslope_tend hslope_ge)

end PotentialBounds

section LimitMonotonicity

/-- Explicit uniform porosity radius for the limit monotonicity lemma. -/
noncomputable def convexMonoPorosityRadius (n : ℕ) (A δ : ℝ) : ℝ :=
  let M := rieszPotBound n A
  let L_f := 3 * M + δ
  let r' := min (1 / 4) (δ / (16 * L_f))
  let R_por := min (1 / 8) r'
  adrPorosityConst n A * R_por

lemma convexMonoPorosityRadius_pos {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    0 < convexMonoPorosityRadius n A δ := by
  unfold convexMonoPorosityRadius
  have hM : 0 < rieszPotBound n A := rieszPotBound_pos hA
  have hpor : 0 < adrPorosityConst n A := adrPorosityConst_pos hA
  have hLf : 0 < 3 * rieszPotBound n A + δ := by positivity
  have hr' : 0 < min (1 / 4) (δ / (16 * (3 * rieszPotBound n A + δ))) :=
    lt_min (by norm_num) (by positivity)
  have hR : 0 < min (1 / 8) (min (1 / 4) (δ / (16 * (3 * rieszPotBound n A + δ)))) :=
    lt_min (by norm_num) hr'
  positivity

lemma convexMonoPorosityRadius_le (n : ℕ) (A δ : ℝ) :
    convexMonoPorosityRadius n A δ ≤ 1 / 64 := by
  unfold convexMonoPorosityRadius
  have hpor := adrPorosityConst_le n A
  have hR : min (1 / 8 : ℝ) (min (1 / 4) (δ / (16 * (3 * rieszPotBound n A + δ)))) ≤ 1 / 8 :=
    min_le_left _ _
  have hpor_nn : 0 ≤ adrPorosityConst n A := by
    unfold adrPorosityConst
    exact mul_nonneg (by norm_num) (le_min (by norm_num) (by positivity))
  nlinarith

/-- One-sided directional convexity-plus-porosity support lemma: for a globally `(n, A)`-ADR limit
measure with vanishing Riesz gradient on `Eᶜ`, any `p ∈ closedBall z (1 / 2) \ E` and unit vector
`u` admit a well-separated point `x ∈ closedBall z (7 / 4)` with
`convexMonoPorosityRadius n A δ ≤ infDist x E` and
`⟪rieszDiff n μ p z₀, u⟫ - δ / 4 ≤ ⟪rieszDiff n μ x z₀, u⟫`. -/
private lemma exists_directional_support_point {A δ : ℝ} (hn : 1 ≤ n) (hδ : 0 < δ)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hADR : IsADRMeasureWith n A μ E) (hH_zero : ∀ w ∈ Eᶜ, rieszFieldGrad n μ w = 0)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} (hz₀_ball : z₀ ∈ Metric.ball 0 (1 / 2))
    (hz₀_inf : adrPorosityConst n A ≤ Metric.infDist z₀ E)
    {z p u : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ Metric.closedBall 0 2)
    (hpB : p ∈ Metric.closedBall z (1 / 2)) (hpE : p ∈ Eᶜ) (hu : ‖u‖ = 1) :
    ∃ x ∈ Metric.closedBall z (7 / 4),
      convexMonoPorosityRadius n A δ ≤ Metric.infDist x E ∧
      ⟪rieszDiff n μ p z₀, u⟫ - δ / 4 ≤ ⟪rieszDiff n μ x z₀, u⟫ := by
  have hA : 0 < A := hADR.C_pos
  have : SigmaFinite μ := hADR.sigmaFinite
  have hμ : HasUpperGrowth n ((2 : ℝ) ^ n * A) μ := hADR.hasUpperGrowth
  have hE_haus : ∀ r > 0, μH[n] (E ∩ Metric.closedBall 0 r) < ⊤ := fun r hr ↦
    (measure_mono (inter_subset_inter_right E
      (Metric.closedBall_subset_ball (by linarith : r < r + 1)))).trans_lt
      ((hADR.hausdorffMeasure_inter_ball_le 0 (by linarith)).trans_lt ENNReal.ofReal_lt_top)
  have hμ_supp : ∀ w ∈ Eᶜ, ∃ ρ > 0, μ (Metric.ball w ρ) = 0 := fun w hw ↦ by
    obtain ⟨ρ, hρ, _, h0⟩ := hADR.measure_ball_zero_of_notMem hw
    exact ⟨ρ, hρ, h0⟩
  set δ₀ : ℝ := adrPorosityConst n A
  have hδ₀_pos : 0 < δ₀ := adrPorosityConst_pos hA
  have hz₀_null : μ (Metric.ball z₀ δ₀) = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) hADR.measure_compl
    intro hyE
    have h1 : Metric.infDist z₀ E ≤ dist z₀ y := Metric.infDist_le_dist_of_mem hyE
    have h2 : dist y z₀ < δ₀ := Metric.mem_ball.mp hy
    rw [dist_comm] at h2; linarith
  set U := rieszPotential n μ z₀
  have hU_conv : ConvexOn ℝ Set.univ U :=
    convexOn_rieszPotential hn hμ hADR.isClosed hE_haus hμ_supp hδ₀_pos hz₀_null hH_zero
  set M : ℝ := rieszPotBound n A
  have hM_pos : 0 < M := rieszPotBound_pos hA
  have hU_bd : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 10, |U y| ≤ M :=
    fun _ hy ↦ abs_rieszPotential_le_of_isADRMeasureWith hn hADR hz₀_ball hz₀_inf hy
  have hU_lip : ∀ a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 6,
      ∀ b ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 6, |U a - U b| ≤ M * ‖a - b‖ :=
    fun _ ha _ hb ↦ abs_sub_le_of_convexOn_closedBall hM_pos.le hU_conv hU_bd ha hb
  -- Helper: directional derivative of `U` at any `q ∈ Eᶜ` along `u` is `⟪rieszDiff n μ q z₀, u⟫`
  have hU_dderiv : ∀ q ∈ Eᶜ, ∀ (q₀ : EuclideanSpace ℝ (Fin (n + 1))) (t₀ : ℝ),
      q₀ + t₀ • u = q → HasDerivAt (fun s : ℝ ↦ U (q₀ + s • u)) ⟪rieszDiff n μ q z₀, u⟫ t₀ := by
    intro q hq q₀ t₀ hqt
    obtain ⟨ρ, hρ, hq_null⟩ := hμ_supp q hq
    set ρm := min ρ δ₀
    have hρm : 0 < ρm := lt_min hρ hδ₀_pos
    have hfd := hasFDerivAt_rieszPotential hn hμ hρm
      (measure_mono_null (Metric.ball_subset_ball (min_le_left _ _)) hq_null)
      (measure_mono_null (Metric.ball_subset_ball (min_le_right _ _)) hz₀_null)
    have hγ : HasDerivAt (fun s : ℝ ↦ q₀ + s • u) u t₀ := by
      have h := ((hasDerivAt_id t₀).smul_const u).const_add q₀
      rwa [one_smul] at h
    have hfd' : HasFDerivAt U (innerSL ℝ (rieszDiff n μ q z₀)) (q₀ + t₀ • u) := by
      rw [hqt]; exact hfd
    have hc := hfd'.comp_hasDerivAt t₀ hγ
    simpa [Function.comp_def, innerSL_apply_apply] using hc
  -- Norm bound on `v_p = rieszDiff n μ p z₀`: `|⟪v_p, u⟫| ≤ 2 * M`
  have hp_norm : ‖p‖ ≤ 5 / 2 := by
    have hz' : ‖z‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hp' : ‖p - z‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hpB
    have htri : ‖p‖ ≤ ‖p - z‖ + ‖z‖ := by
      simpa [sub_add_cancel] using norm_add_le (p - z) z
    linarith
  have hvp_bd : |⟪rieszDiff n μ p z₀, u⟫| ≤ 2 * M := by
    have h1 : ⟪rieszDiff n μ p z₀, u⟫ ≤ U (p + u) - U p := by
      have hg_conv : ConvexOn ℝ Set.univ (fun s : ℝ ↦ U (p + s • u)) := by
        refine ⟨convex_univ, fun a _ b _ α β hα hβ hαβ ↦ ?_⟩
        have hcomb : p + (α * a + β * b) • u = α • (p + a • u) + β • (p + b • u) := by
          calc p + (α * a + β * b) • u
              = (α + β) • p + ((α * a) • u + (β * b) • u) := by rw [hαβ, one_smul, add_smul]
            _ = α • (p + a • u) + β • (p + b • u) := by
                rw [add_smul, smul_add, smul_add, smul_smul, smul_smul]; abel
        have h := hU_conv.2 (Set.mem_univ (p + a • u)) (Set.mem_univ (p + b • u)) hα hβ hαβ
        rwa [← hcomb] at h
      have hd := hU_dderiv p hpE p 0 (by simp)
      simpa using deriv_le_diff_of_convexOn hg_conv hd
    have h2 : -⟪rieszDiff n μ p z₀, u⟫ ≤ U (p + (-u)) - U p := by
      have hg_conv : ConvexOn ℝ Set.univ (fun s : ℝ ↦ U (p + s • (-u))) := by
        refine ⟨convex_univ, fun a _ b _ α β hα hβ hαβ ↦ ?_⟩
        have hcomb : p + (α * a + β * b) • (-u) = α • (p + a • (-u)) + β • (p + b • (-u)) := by
          calc p + (α * a + β * b) • (-u)
              = (α + β) • p + ((α * a) • (-u) + (β * b) • (-u)) := by
                  rw [hαβ, one_smul, add_smul]
            _ = α • (p + a • (-u)) + β • (p + b • (-u)) := by
                rw [add_smul, smul_add, smul_add, smul_smul, smul_smul]; abel
        have h := hU_conv.2 (Set.mem_univ (p + a • (-u))) (Set.mem_univ (p + b • (-u))) hα hβ hαβ
        rwa [← hcomb] at h
      obtain ⟨ρ, hρ, hp_null⟩ := hμ_supp p hpE
      have hfd := hasFDerivAt_rieszPotential hn hμ (lt_min hρ hδ₀_pos)
        (measure_mono_null (Metric.ball_subset_ball (min_le_left _ _)) hp_null)
        (measure_mono_null (Metric.ball_subset_ball (min_le_right _ _)) hz₀_null)
      have hγ : HasDerivAt (fun s : ℝ ↦ p + s • (-u)) (-u) 0 := by
        have h := ((hasDerivAt_id (0 : ℝ)).smul_const (-u)).const_add p
        rwa [one_smul] at h
      have hfd0 : HasFDerivAt U (innerSL ℝ (rieszDiff n μ p z₀)) (p + (0 : ℝ) • (-u)) := by
        simpa using hfd
      have hd := hfd0.comp_hasDerivAt 0 hγ
      have hin : (innerSL ℝ (rieszDiff n μ p z₀)) (-u) = -⟪rieszDiff n μ p z₀, u⟫ := by
        simp [innerSL_apply_apply]
      rw [hin] at hd
      simpa [Function.comp_def] using deriv_le_diff_of_convexOn hg_conv hd
    have hp10 : p ∈ Metric.closedBall 0 10 := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hpu10 : p + u ∈ Metric.closedBall 0 10 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖p + u‖ ≤ ‖p‖ + ‖u‖ := norm_add_le _ _
        _ ≤ 10 := by rw [hu]; linarith
    have hpnu10 : p + (-u) ∈ Metric.closedBall 0 10 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖p + (-u)‖ ≤ ‖p‖ + ‖-u‖ := norm_add_le _ _
        _ ≤ 10 := by rw [norm_neg, hu]; linarith
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (hU_bd p hp10)).1, (abs_le.mp (hU_bd p hp10)).2,
      (abs_le.mp (hU_bd (p + u) hpu10)).2, (abs_le.mp (hU_bd (p + (-u)) hpnu10)).2]
  -- Define tilted convex potential `f(y) := U(y) - c * ⟪y, u⟫`
  set c : ℝ := ⟪rieszDiff n μ p z₀, u⟫ - δ / 4
  let f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦ U y - c * ⟪y, u⟫
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun a _ b _ α β hα hβ hαβ ↦ ?_⟩
    have hc := hU_conv.2 (Set.mem_univ a) (Set.mem_univ b) hα hβ hαβ
    simp only [smul_eq_mul] at hc
    dsimp only [f]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, smul_eq_mul, smul_eq_mul]
    linarith
  set L_f : ℝ := 3 * M + δ
  have hLf_pos : 0 < L_f := by positivity
  have hf_lip : ∀ a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 6,
      ∀ b ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 6,
        |f a - f b| ≤ L_f * ‖a - b‖ := by
    intro a ha b hb
    have hc_bd : |c| ≤ 2 * M + δ := by
      have h1 := abs_sub ⟪rieszDiff n μ p z₀, u⟫ (δ / 4)
      rw [abs_of_pos (by positivity : 0 < δ / 4)] at h1
      linarith
    have hsp : f a - f b = (U a - U b) - c * ⟪a - b, u⟫ := by
      dsimp only [f]; rw [inner_sub_left]; ring
    rw [hsp]
    have h1 := hU_lip a ha b hb
    have h2 : |c * ⟪a - b, u⟫| ≤ (2 * M + δ) * ‖a - b‖ := by
      rw [abs_mul]
      have hin : |⟪a - b, u⟫| ≤ ‖a - b‖ := by
        simpa [hu] using abs_real_inner_le_norm (a - b) u
      exact mul_le_mul hc_bd hin (abs_nonneg _) (by positivity)
    exact (abs_sub _ _).trans (by nlinarith)
  -- Growth along `p + s • u`
  have hf_grow : δ / 4 ≤ f (p + u) - f p := by
    have hg_conv : ConvexOn ℝ Set.univ (fun s : ℝ ↦ f (p + s • u)) := by
      refine ⟨convex_univ, fun a _ b _ α β hα hβ hαβ ↦ ?_⟩
      have hcomb : p + (α * a + β * b) • u = α • (p + a • u) + β • (p + b • u) := by
        calc p + (α * a + β * b) • u
            = (α + β) • p + ((α * a) • u + (β * b) • u) := by rw [hαβ, one_smul, add_smul]
          _ = α • (p + a • u) + β • (p + b • u) := by
              rw [add_smul, smul_add, smul_add, smul_smul, smul_smul]; abel
      have h := hf_conv.2 (Set.mem_univ (p + a • u)) (Set.mem_univ (p + b • u)) hα hβ hαβ
      rwa [← hcomb] at h
    have hdU := hU_dderiv p hpE p 0 (by simp)
    have hdL : HasDerivAt (fun s : ℝ ↦ c * ⟪p + s • u, u⟫) c 0 := by
      have heq : (fun s : ℝ ↦ c * ⟪p + s • u, u⟫) = fun s ↦ c * ⟪p, u⟫ + c * s := by
        ext s
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]; ring
      rw [heq]
      have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add (c * ⟪p, u⟫)
      simpa using h1
    have hdf : HasDerivAt (fun s : ℝ ↦ f (p + s • u)) (δ / 4) 0 := by
      have hsub := hdU.sub hdL
      have hval : ⟪rieszDiff n μ p z₀, u⟫ - c = δ / 4 := by dsimp only [c]; ring
      rwa [hval] at hsub
    simpa using deriv_le_diff_of_convexOn hg_conv hdf
  -- Apply porosity inside `ball (p + (9/8) • u) R_por`
  set r' : ℝ := min (1 / 4) (δ / (16 * L_f))
  set R_por : ℝ := min (1 / 8) r'
  have hr'_pos : 0 < r' := lt_min (by norm_num) (by positivity)
  have hRpor_pos : 0 < R_por := lt_min (by norm_num) hr'_pos
  obtain ⟨x, hxB, hx_inf⟩ :=
    exists_porous_point_of_isADRMeasureWith hADR (p + (9 / 8 : ℝ) • u) hRpor_pos
  have hx_rad : ‖x - (p + (9 / 8 : ℝ) • u)‖ < R_por / 2 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hxB
  have hRpor_le18 : R_por ≤ 1 / 8 := min_le_left _ _
  have hRpor_ler' : R_por ≤ r' := min_le_right _ _
  have hx_cb : x ∈ Metric.closedBall z (7 / 4) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hpz : ‖p - z‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hpB
    have htri1 : ‖x - z‖ ≤ ‖x - (p + (9 / 8 : ℝ) • u)‖ + ‖p + (9 / 8 : ℝ) • u - z‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - (p + (9 / 8 : ℝ) • u))
        (p + (9 / 8 : ℝ) • u - z)
    have htri2 : ‖p + (9 / 8 : ℝ) • u - z‖ ≤ ‖p - z‖ + 9 / 8 := by
      have heq : p + (9 / 8 : ℝ) • u - z = (p - z) + (9 / 8 : ℝ) • u := by abel
      rw [heq]
      calc ‖(p - z) + (9 / 8 : ℝ) • u‖ ≤ ‖p - z‖ + ‖(9 / 8 : ℝ) • u‖ := norm_add_le _ _
        _ = ‖p - z‖ + 9 / 8 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu, mul_one]
    linarith
  have hx_inf' : convexMonoPorosityRadius n A δ ≤ Metric.infDist x E := by
    simpa [convexMonoPorosityRadius, M, L_f, r', R_por] using hx_inf
  have hx_Ec : x ∈ Eᶜ := by
    intro hxE
    have h0 : Metric.infDist x E = 0 := Metric.infDist_zero_of_mem hxE
    linarith [convexMonoPorosityRadius_pos (n := n) hA hδ]
  -- Orthogonal decomposition `x - p = w + t • u`
  set t : ℝ := ⟪x - p, u⟫
  set w : EuclideanSpace ℝ (Fin (n + 1)) := (x - p) - t • u
  have hwu : ⟪w, u⟫ = 0 := by
    dsimp only [w, t]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]; ring
  have hdecomp : x - (p + (9 / 8 : ℝ) • u) = w + (t - 9 / 8) • u := by
    dsimp only [w]; rw [sub_smul]; abel
  have hpyth : ‖w‖ ^ 2 + (t - 9 / 8) ^ 2 = ‖x - (p + (9 / 8 : ℝ) • u)‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real, real_inner_smul_right, hwu, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]
  have hx_rad_sq : ‖x - (p + (9 / 8 : ℝ) • u)‖ ^ 2 ≤ (R_por / 2) ^ 2 := by
    nlinarith [hx_rad, norm_nonneg (x - (p + (9 / 8 : ℝ) • u)), hRpor_pos]
  have hw_le : ‖w‖ ≤ r' := by
    have h1 : ‖w‖ ^ 2 ≤ (R_por / 2) ^ 2 := by nlinarith [hpyth, sq_nonneg (t - 9 / 8), hx_rad_sq]
    have h2 : ‖w‖ ≤ R_por / 2 := by nlinarith [norm_nonneg w, hRpor_pos]
    linarith
  have ht_gt1 : 1 < t := by
    have h1 : (t - 9 / 8) ^ 2 ≤ (R_por / 2) ^ 2 := by nlinarith [hpyth, sq_nonneg ‖w‖, hx_rad_sq]
    nlinarith [hRpor_le18, hRpor_pos]
  -- Shift `f(p + u) - f(p)` by `w` via Lipschitzness of `f` on `closedBall 0 6`
  have hw_le14 : ‖w‖ ≤ 1 / 4 := hw_le.trans (min_le_left _ _)
  have h_mem6 : ∀ (q : EuclideanSpace ℝ (Fin (n + 1))), ‖q‖ ≤ 6 → q ∈ Metric.closedBall 0 6 :=
    fun _ hq ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hq
  have hp6 : p ∈ Metric.closedBall 0 6 := h_mem6 p (by linarith)
  have hpu6 : p + u ∈ Metric.closedBall 0 6 := h_mem6 (p + u) (by
    calc ‖p + u‖ ≤ ‖p‖ + ‖u‖ := norm_add_le _ _
      _ ≤ 6 := by rw [hu]; linarith)
  have hpw6 : p + w ∈ Metric.closedBall 0 6 := h_mem6 (p + w) (by
    calc ‖p + w‖ ≤ ‖p‖ + ‖w‖ := norm_add_le _ _
      _ ≤ 6 := by linarith)
  have hpwu6 : p + w + u ∈ Metric.closedBall 0 6 := h_mem6 (p + w + u) (by
    calc ‖p + w + u‖ ≤ ‖p + w‖ + ‖u‖ := norm_add_le _ _
      _ ≤ ‖p‖ + ‖w‖ + ‖u‖ := by linarith [norm_add_le p w]
      _ ≤ 6 := by rw [hu]; linarith)
  have hlip1 : |f (p + w) - f p| ≤ L_f * ‖w‖ := by
    simpa [add_sub_cancel_left] using hf_lip (p + w) hpw6 p hp6
  have hlip2 : |f (p + w + u) - f (p + u)| ≤ L_f * ‖w‖ := by
    have hsub : (p + w + u) - (p + u) = w := by abel
    simpa [hsub] using hf_lip (p + w + u) hpwu6 (p + u) hpu6
  have hLfw : L_f * ‖w‖ ≤ δ / 16 := by
    have h1 : ‖w‖ ≤ δ / (16 * L_f) := hw_le.trans (min_le_right _ _)
    calc L_f * ‖w‖ ≤ L_f * (δ / (16 * L_f)) := mul_le_mul_of_nonneg_left h1 hLf_pos.le
      _ = δ / 16 := by field_simp [hLf_pos.ne']
  have hfw_grow : 0 ≤ f (p + w + u) - f (p + w) := by
    linarith [hf_grow, (abs_le.mp hlip1).2, (abs_le.mp hlip2).1, hLfw]
  -- 1D convexity along `s ↦ f (p + w + s • u)` evaluated at `t > 1`
  have hx_eq : p + w + t • u = x := by dsimp only [w]; abel
  have hg_conv : ConvexOn ℝ Set.univ (fun s : ℝ ↦ f (p + w + s • u)) := by
    refine ⟨convex_univ, fun a _ b _ α β hα hβ hαβ ↦ ?_⟩
    have hcomb : p + w + (α * a + β * b) • u =
        α • (p + w + a • u) + β • (p + w + b • u) := by
      calc p + w + (α * a + β * b) • u
          = (α + β) • (p + w) + ((α * a) • u + (β * b) • u) := by rw [hαβ, one_smul, add_smul]
        _ = α • (p + w + a • u) + β • (p + w + b • u) := by
            rw [add_smul]; simp only [smul_add, smul_smul]; abel
    have h := hf_conv.2 (Set.mem_univ (p + w + a • u)) (Set.mem_univ (p + w + b • u)) hα hβ hαβ
    rwa [← hcomb] at h
  have hdU_x := hU_dderiv x hx_Ec (p + w) t hx_eq
  have hdL_x : HasDerivAt (fun s : ℝ ↦ c * ⟪p + w + s • u, u⟫) c t := by
    have heq : (fun s : ℝ ↦ c * ⟪p + w + s • u, u⟫) = fun s ↦ c * ⟪p + w, u⟫ + c * s := by
      ext s
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]; ring
    rw [heq]
    have h1 := ((hasDerivAt_id t).const_mul c).const_add (c * ⟪p + w, u⟫)
    simpa using h1
  have hdf_x : HasDerivAt (fun s : ℝ ↦ f (p + w + s • u)) (⟪rieszDiff n μ x z₀, u⟫ - c) t :=
    hdU_x.sub hdL_x
  have hderiv_ge := diff_le_deriv_of_convexOn hg_conv ht_gt1 hdf_x
  simp only [zero_smul, add_zero, one_smul] at hderiv_ge
  exact ⟨x, hx_cb, hx_inf', by linarith⟩

/-- **Limit convexity-monotonicity lemma**: on a globally `(n, A)`-ADR measure with vanishing
off-set Riesz field gradient, any pair `p₁, p₂ ∈ closedBall z (1 / 2) \ E` (`z ∈ closedBall 0 2`)
is dominated up to `δ / 2` by a well-separated pair `x₁, x₂ ∈ closedBall z (7 / 4)` at distance
at least `convexMonoPorosityRadius n A δ` from `E`. -/
lemma exists_away_pair_of_zeroGrad {A δ : ℝ} (hn : 1 ≤ n) (hδ : 0 < δ)
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hADR : IsADRMeasureWith n A μ E) (hH_zero : ∀ w ∈ Eᶜ, rieszFieldGrad n μ w = 0)
    {z p₁ p₂ : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ Metric.closedBall 0 2)
    (hp₁B : p₁ ∈ Metric.closedBall z (1 / 2)) (hp₁E : p₁ ∈ Eᶜ)
    (hp₂B : p₂ ∈ Metric.closedBall z (1 / 2)) (hp₂E : p₂ ∈ Eᶜ) :
    ∃ x₁ ∈ Metric.closedBall z (7 / 4), convexMonoPorosityRadius n A δ ≤ Metric.infDist x₁ E ∧
    ∃ x₂ ∈ Metric.closedBall z (7 / 4), convexMonoPorosityRadius n A δ ≤ Metric.infDist x₂ E ∧
      ‖rieszDiff n μ p₁ p₂‖ ≤ ‖rieszDiff n μ x₁ x₂‖ + δ / 2 := by
  have hA : 0 < A := hADR.C_pos
  set v := rieszDiff n μ p₁ p₂
  by_cases hv : v = 0
  · obtain ⟨x₁, hx₁B, hx₁_inf⟩ :=
      exists_porous_point_of_isADRMeasureWith hADR z (by norm_num : (0 : ℝ) < 1 / 2)
    have hx₁_cb : x₁ ∈ Metric.closedBall z (7 / 4) :=
      Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)) hx₁B
    have hrad : convexMonoPorosityRadius n A δ ≤ adrPorosityConst n A * (1 / 2) := by
      unfold convexMonoPorosityRadius
      have h1 : min (1 / 8 : ℝ) (min (1 / 4) (δ / (16 * (3 * rieszPotBound n A + δ)))) ≤ 1 / 2 :=
        (min_le_left _ _).trans (by norm_num)
      exact mul_le_mul_of_nonneg_left h1 (adrPorosityConst_pos hA).le
    refine ⟨x₁, hx₁_cb, hrad.trans hx₁_inf, x₁, hx₁_cb, hrad.trans hx₁_inf, ?_⟩
    rw [hv, norm_zero]
    linarith [norm_nonneg (rieszDiff n μ x₁ x₁)]
  obtain ⟨z₀, hz₀_ball, hz₀_inf⟩ :=
    exists_porous_point_of_isADRMeasureWith hADR 0 one_pos
  have hz₀_inf' : adrPorosityConst n A ≤ Metric.infDist z₀ E := by simpa using hz₀_inf
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set e : EuclideanSpace ℝ (Fin (n + 1)) := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  obtain ⟨x₁, hx₁B, hx₁_inf, hge₁⟩ :=
    exists_directional_support_point hn hδ hADR hH_zero hz₀_ball hz₀_inf' hz hp₁B hp₁E he
  obtain ⟨x₂, hx₂B, hx₂_inf, hge₂⟩ :=
    exists_directional_support_point hn hδ hADR hH_zero hz₀_ball hz₀_inf' hz hp₂B hp₂E
      (by rwa [norm_neg])
  have hμ_ug := hADR.hasUpperGrowth
  have hadd_diff : ∀ q₁ q₂ : EuclideanSpace ℝ (Fin (n + 1)),
      q₁ ∈ Eᶜ → q₂ ∈ Eᶜ →
      rieszDiff n μ q₁ q₂ = rieszDiff n μ q₁ z₀ - rieszDiff n μ q₂ z₀ := fun q₁ q₂ hq₁ hq₂ ↦ by
    obtain ⟨ρ₁, hρ₁, _, hnull₁⟩ := hADR.measure_ball_zero_of_notMem hq₁
    obtain ⟨ρ₂, hρ₂, _, hnull₂⟩ := hADR.measure_ball_zero_of_notMem hq₂
    have hz₀E : z₀ ∈ Eᶜ := fun hz₀E ↦ by
      have h0 := Metric.infDist_zero_of_mem hz₀E
      linarith [adrPorosityConst_pos (n := n) hA]
    obtain ⟨ρ₃, hρ₃, _, hnull₃⟩ := hADR.measure_ball_zero_of_notMem hz₀E
    set ρm := min ρ₁ (min ρ₂ ρ₃)
    have hρm : 0 < ρm := lt_min hρ₁ (lt_min hρ₂ hρ₃)
    have h1 := rieszDiff_add_rieszDiff hμ_ug hρm
      (measure_mono_null (Metric.ball_subset_ball (min_le_left _ _)) hnull₁)
      (measure_mono_null (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))
        hnull₂)
      (measure_mono_null (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)))
        hnull₃)
    exact eq_sub_of_add_eq h1
  have hx₁E : x₁ ∈ Eᶜ := fun hxE ↦ by
    linarith [Metric.infDist_zero_of_mem hxE, convexMonoPorosityRadius_pos (n := n) hA hδ]
  have hx₂E : x₂ ∈ Eᶜ := fun hxE ↦ by
    linarith [Metric.infDist_zero_of_mem hxE, convexMonoPorosityRadius_pos (n := n) hA hδ]
  have hv_eq : ‖v‖ = ⟪rieszDiff n μ p₁ z₀, e⟫ - ⟪rieszDiff n μ p₂ z₀, e⟫ := by
    have h1 : ‖v‖ = ⟪v, e⟫ := by
      dsimp only [e]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hv_pos.ne']
    rw [h1, show v = rieszDiff n μ p₁ z₀ - rieszDiff n μ p₂ z₀ from hadd_diff p₁ p₂ hp₁E hp₂E,
      inner_sub_left]
  have hle₂ : ⟪rieszDiff n μ x₂ z₀, e⟫ ≤ ⟪rieszDiff n μ p₂ z₀, e⟫ + δ / 4 := by
    rw [inner_neg_right, inner_neg_right] at hge₂; linarith
  have hcomb : ‖v‖ ≤ ⟪rieszDiff n μ x₁ x₂, e⟫ + δ / 2 := by
    rw [hadd_diff x₁ x₂ hx₁E hx₂E, inner_sub_left]
    linarith
  have hcs : ⟪rieszDiff n μ x₁ x₂, e⟫ ≤ ‖rieszDiff n μ x₁ x₂‖ := by
    simpa [he] using (le_abs_self _).trans (abs_real_inner_le_norm (rieszDiff n μ x₁ x₂) e)
  exact ⟨x₁, hx₁B, hx₁_inf, x₂, hx₂B, hx₂_inf, by linarith⟩

end LimitMonotonicity

section CompactnessTransfer

/-- Private rescaling of `Metric.infDist` around `x₀ ∈ E`. -/
private lemma infDist_rescale' {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} (hx₀ : x₀ ∈ E) {r : ℝ} (hr : 0 < r)
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    Metric.infDist p E =
      r * Metric.infDist (r⁻¹ • (p - x₀)) ((fun y ↦ r⁻¹ • (y - x₀)) '' E) := by
  set E' := (fun y ↦ r⁻¹ • (y - x₀)) '' E
  have hEne : E.Nonempty := ⟨x₀, hx₀⟩
  have hE'ne : E'.Nonempty := ⟨0, ⟨x₀, hx₀, by simp⟩⟩
  have hdist : ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      dist p y = r * dist (r⁻¹ • (p - x₀)) (r⁻¹ • (y - x₀)) := fun y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, show (p - x₀) - (y - x₀) = p - y by abel,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← mul_assoc,
      mul_inv_cancel₀ hr.ne', one_mul]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
    obtain ⟨u, ⟨y, hyE, rfl⟩, hu⟩ := (Metric.infDist_lt_iff hE'ne).mp
      (lt_add_of_pos_right (Metric.infDist (r⁻¹ • (p - x₀)) E') (div_pos hτ hr))
    calc Metric.infDist p E ≤ dist p y := Metric.infDist_le_dist_of_mem hyE
      _ = r * dist (r⁻¹ • (p - x₀)) (r⁻¹ • (y - x₀)) := hdist y
      _ ≤ r * (Metric.infDist (r⁻¹ • (p - x₀)) E' + τ / r) :=
          mul_le_mul_of_nonneg_left hu.le hr.le
      _ = r * Metric.infDist (r⁻¹ • (p - x₀)) E' + τ := by field_simp [hr.ne']
  · rw [← le_div_iff₀' hr]
    refine le_of_forall_pos_le_add fun τ hτ ↦ ?_
    obtain ⟨y, hyE, hy⟩ := (Metric.infDist_lt_iff hEne).mp
      (lt_add_of_pos_right (Metric.infDist p E) (mul_pos hr hτ))
    calc Metric.infDist (r⁻¹ • (p - x₀)) E'
        ≤ dist (r⁻¹ • (p - x₀)) (r⁻¹ • (y - x₀)) := Metric.infDist_le_dist_of_mem ⟨y, hyE, rfl⟩
      _ = dist p y / r := by rw [hdist y]; field_simp [hr.ne']
      _ ≤ (Metric.infDist p E + r * τ) / r := div_le_div_of_nonneg_right hy.le hr.le
      _ = Metric.infDist p E / r + τ := by field_simp [hr.ne']

/-- **Quantitative compactness transfer (Theorem 4 — universal convexity monotonicity)**:
for every `C > 0`, `δ > 0`, and `K_step : ℕ`, there exist `ρ₁ ∈ (0, 1 / 2]` and wide-shell
parameters `(L, M, R_max, η)` such that on any locally `(n, 5^(n+1) * 2^n * C)`-ADR measure with
wide-shell energy `≤ η`, any pair `p₁, p₂ ∈ closedBall z (2 * tenScale m)`
(`z ∈ E ∩ closedBall 0 2`, `1 ≤ m ≤ K_step`, `ρ₁ * tenScale m ≤ infDist p_i E`) is dominated
up to `δ` by a pair `x₁, x₂ ∈ closedBall z 2` with `ρ₁ ≤ infDist x_i E`. -/
theorem compactness_universal_scaleJump_mono {C δ : ℝ} (hn : 1 ≤ n) (hC : 0 < C) (hδ : 0 < δ)
    (K_step : ℕ) :
    ∃ (ρ₁ : ℝ) (L M : ℕ) (R_max η : ℝ),
      0 < ρ₁ ∧ ρ₁ ≤ 1 / 2 ∧ 0 < R_max ∧ 0 < η ∧
      ∀ ⦃μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))⦄
        ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄,
        IsLocalADRMeasureWith n ((5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C) R_max μ E →
        (∫⁻ w in wideShellSet E 0 1 L M,
          ENNReal.ofReal (Metric.infDist w E * ‖rieszFieldGrad n μ w‖ ^ 2) ∂volume) ≤
            ENNReal.ofReal η →
        ∀ ⦃z : EuclideanSpace ℝ (Fin (n + 1))⦄, z ∈ E ∩ Metric.closedBall 0 2 →
        ∀ m ∈ Finset.Icc 1 K_step,
        ∀ ⦃p₁ p₂ : EuclideanSpace ℝ (Fin (n + 1))⦄,
          p₁ ∈ Metric.closedBall z (2 * tenScale m) →
          ρ₁ * tenScale m ≤ Metric.infDist p₁ E →
          p₂ ∈ Metric.closedBall z (2 * tenScale m) →
          ρ₁ * tenScale m ≤ Metric.infDist p₂ E →
          ∃ x₁ ∈ Metric.closedBall z 2, ρ₁ ≤ Metric.infDist x₁ E ∧
          ∃ x₂ ∈ Metric.closedBall z 2, ρ₁ ≤ Metric.infDist x₂ E ∧
            ‖rieszDiff n μ p₁ p₂‖ ≤ ‖rieszDiff n μ x₁ x₂‖ + δ := by
  set A_loc : ℝ := (5 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n * C
  set A_lim : ℝ := (4 : ℝ) ^ n * A_loc
  have hClim : 0 < A_lim := by dsimp only [A_lim, A_loc]; positivity
  set ρ₁ : ℝ := min (1 / 2) (convexMonoPorosityRadius n A_lim δ / 2)
  have hρ₁_pos : 0 < ρ₁ :=
    lt_min (by norm_num) (half_pos (convexMonoPorosityRadius_pos hClim hδ))
  have hρ₁_le : ρ₁ ≤ 1 / 2 := min_le_left _ _
  have h2ρ₁_le : 2 * ρ₁ ≤ convexMonoPorosityRadius n A_lim δ := by
    linarith [min_le_right (1 / 2 : ℝ) (convexMonoPorosityRadius n A_lim δ / 2)]
  refine ⟨ρ₁, ?_⟩
  by_contra hno
  have hex : ∀ j : ℕ, ∃ (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
      (E : Set (EuclideanSpace ℝ (Fin (n + 1))))
      (z p₁ p₂ : EuclideanSpace ℝ (Fin (n + 1))) (m : ℕ),
      IsLocalADRMeasureWith n A_loc ((j : ℝ) + 1) μ E ∧
      (∫⁻ w in wideShellSet E 0 1 j j,
        ENNReal.ofReal (Metric.infDist w E * ‖rieszFieldGrad n μ w‖ ^ 2) ∂volume) ≤
          ENNReal.ofReal (1 / ((j : ℝ) + 1)) ∧
      z ∈ E ∩ Metric.closedBall 0 2 ∧
      m ∈ Finset.Icc 1 K_step ∧
      p₁ ∈ Metric.closedBall z (2 * tenScale m) ∧
      ρ₁ * tenScale m ≤ Metric.infDist p₁ E ∧
      p₂ ∈ Metric.closedBall z (2 * tenScale m) ∧
      ρ₁ * tenScale m ≤ Metric.infDist p₂ E ∧
      ∀ x₁ ∈ Metric.closedBall z 2, ρ₁ ≤ Metric.infDist x₁ E →
      ∀ x₂ ∈ Metric.closedBall z 2, ρ₁ ≤ Metric.infDist x₂ E →
        ‖rieszDiff n μ x₁ x₂‖ + δ < ‖rieszDiff n μ p₁ p₂‖ := by
    intro j
    by_contra hall
    refine hno ⟨j, j, (j : ℝ) + 1, 1 / ((j : ℝ) + 1), hρ₁_pos, hρ₁_le,
      by positivity, by positivity,
      fun μ E hloc hen z hz m hm p₁ p₂ hp₁B hp₁_inf hp₂B hp₂_inf ↦ ?_⟩
    by_contra hbad
    push Not at hbad
    exact hall ⟨μ, E, z, p₁, p₂, m, hloc, hen, hz, hm, hp₁B, hp₁_inf, hp₂B, hp₂_inf, hbad⟩
  choose μ E z p₁ p₂ m hloc hen hz hm hp₁B hp₁_inf hp₂B hp₂_inf hfail using hex
  -- Extract weakly convergent zero-gradient global ADR limit
  have hR1 : ∀ j : ℕ, (1 : ℝ) ≤ (j : ℝ) + 1 := fun j ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hR_top : Tendsto (fun j : ℕ ↦ (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  obtain ⟨φ, μ_inf, E_inf, hφ_mono, h0_inf, hADR_inf, hweak, hhaus, hinf⟩ :=
    exists_subseq_weak_adr_limit hR1 hR_top hloc
  have hADR_inf' : IsADRMeasureWith n A_lim μ_inf E_inf := hADR_inf
  have hμ_ug : ∀ j, HasUpperGrowth n ((2 : ℝ) ^ n * A_lim) (μ (φ j)) := fun j ↦ by
    have h1 := (hloc (φ j)).hasUpperGrowth
    refine ⟨by positivity, fun x r hr ↦ (h1.2 x r hr).trans (ENNReal.ofReal_le_ofReal ?_)⟩
    have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hA : 0 < A_loc := by dsimp only [A_loc]; positivity
    have hmul : (2 : ℝ) ^ n * A_loc ≤ (2 : ℝ) ^ n * A_lim :=
      mul_le_mul_of_nonneg_left (by dsimp only [A_lim]; nlinarith) (by positivity)
    exact mul_le_mul_of_nonneg_right hmul (pow_nonneg hr.le n)
  have hzero_en : Tendsto (fun j ↦
      ∫⁻ w in wideShellSet (E (φ j)) 0 1 (φ j) (φ j),
        ENNReal.ofReal (Metric.infDist w (E (φ j)) *
          ‖rieszFieldGrad n (μ (φ j)) w‖ ^ 2) ∂volume) atTop (𝓝 0) := by
    have htop0 : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (1 / (((φ j : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (h1.comp hφ_mono.tendsto_atTop)
      rw [ENNReal.ofReal_zero] at h2; exact h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop0
      (fun _ ↦ bot_le) (fun j ↦ hen (φ j))
  have hH_zero : ∀ w ∈ E_infᶜ, rieszFieldGrad n μ_inf w = 0 :=
    rieszFieldGrad_eq_zero_of_tendsto_wideShell hμ_ug
      (fun j ↦ (hloc (φ j)).measure_compl) (fun j ↦ (hloc (φ j)).isClosed)
      hADR_inf'.hasUpperGrowth hADR_inf'.isClosed h0_inf hADR_inf'.measure_compl
      hweak hhaus hinf hφ_mono.tendsto_atTop hφ_mono.tendsto_atTop hzero_en
  -- Extract convergent subsequence of `(z (φ j), p₁ (φ j), p₂ (φ j))` in compact product
  have hcomp_prod : IsCompact
      ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2) ×ˢ
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 3) ×ˢ
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 3))) :=
    (isCompact_closedBall 0 2).prod ((isCompact_closedBall 0 3).prod (isCompact_closedBall 0 3))
  have hmem_prod : ∀ j, (z (φ j), (p₁ (φ j), p₂ (φ j))) ∈
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 2) ×ˢ
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 3) ×ˢ
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 3)) := fun j ↦ by
    have hm1 : 1 ≤ m (φ j) := (Finset.mem_Icc.mp (hm (φ j))).1
    have hdm : tenScale (m (φ j)) ≤ 1 / 10 := by
      calc tenScale (m (φ j)) ≤ tenScale 1 := dyadicScale_antitone hm1
        _ = 1 / 10 := by rw [dyadicScale_eq_pow]; norm_num
    have hz2 : ‖z (φ j)‖ ≤ 2 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using (hz (φ j)).2
    have hp1_3 : p₁ (φ j) ∈ Metric.closedBall 0 3 := by
      have h1 : ‖p₁ (φ j) - z (φ j)‖ ≤ 2 * tenScale (m (φ j)) := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hp₁B (φ j)
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri : ‖p₁ (φ j)‖ ≤ ‖p₁ (φ j) - z (φ j)‖ + ‖z (φ j)‖ := by
        simpa [sub_add_cancel] using norm_add_le (p₁ (φ j) - z (φ j)) (z (φ j))
      linarith
    have hp2_3 : p₂ (φ j) ∈ Metric.closedBall 0 3 := by
      have h1 : ‖p₂ (φ j) - z (φ j)‖ ≤ 2 * tenScale (m (φ j)) := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hp₂B (φ j)
      rw [Metric.mem_closedBall, dist_zero_right]
      have htri : ‖p₂ (φ j)‖ ≤ ‖p₂ (φ j) - z (φ j)‖ + ‖z (φ j)‖ := by
        simpa [sub_add_cancel] using norm_add_le (p₂ (φ j) - z (φ j)) (z (φ j))
      linarith
    exact ⟨(hz (φ j)).2, hp1_3, hp2_3⟩
  obtain ⟨⟨z_inf, p₁_inf, p₂_inf⟩, ⟨hz_inf_cb, _, _⟩, ψ, hψ_mono, htriple_lim⟩ :=
    hcomp_prod.tendsto_subseq hmem_prod
  have hz_lim : Tendsto (fun j ↦ z (φ (ψ j))) atTop (𝓝 z_inf) :=
    (continuous_fst.tendsto _).comp htriple_lim
  have hp₁_lim : Tendsto (fun j ↦ p₁ (φ (ψ j))) atTop (𝓝 p₁_inf) :=
    (continuous_fst.comp continuous_snd |>.tendsto _).comp htriple_lim
  have hp₂_lim : Tendsto (fun j ↦ p₂ (φ (ψ j))) atTop (𝓝 p₂_inf) :=
    (continuous_snd.comp continuous_snd |>.tendsto _).comp htriple_lim
  have hinf_sub : ∀ w, Tendsto (fun j ↦ Metric.infDist w (E (φ (ψ j)))) atTop
      (𝓝 (Metric.infDist w E_inf)) := fun w ↦ (hinf w).comp hψ_mono.tendsto_atTop
  have hweak_sub : ∀ f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j ↦ ∫ x, f x ∂μ (φ (ψ j))) atTop (𝓝 (∫ x, f x ∂μ_inf)) :=
    fun f hf hcs ↦ (hweak f hf hcs).comp hψ_mono.tendsto_atTop
  have hhaus_sub : ∀ ρ > 0, ∀ δ' > 0, ∀ᶠ j in atTop,
      E_inf ∩ Metric.closedBall 0 ρ ⊆ Metric.thickening δ' (E (φ (ψ j))) ∧
      E (φ (ψ j)) ∩ Metric.closedBall 0 ρ ⊆ Metric.thickening δ' E_inf :=
    fun ρ hρ δ' hδ' ↦ hψ_mono.tendsto_atTop.eventually (hhaus ρ hρ δ' hδ')
  -- Verify `p₁_inf, p₂_inf ∈ closedBall z_inf (1 / 2) \ E_inf`
  have hp₁_inf_cb : p₁_inf ∈ Metric.closedBall z_inf (1 / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_of_tendsto (hp₁_lim.sub hz_lim).norm (Eventually.of_forall fun j ↦ by
      have hm1 : 1 ≤ m (φ (ψ j)) := (Finset.mem_Icc.mp (hm (φ (ψ j)))).1
      have hdm : tenScale (m (φ (ψ j))) ≤ 1 / 10 := by
        calc tenScale (m (φ (ψ j))) ≤ tenScale 1 := dyadicScale_antitone hm1
          _ = 1 / 10 := by rw [dyadicScale_eq_pow]; norm_num
      have h1 : ‖p₁ (φ (ψ j)) - z (φ (ψ j))‖ ≤ 2 * tenScale (m (φ (ψ j))) := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hp₁B (φ (ψ j))
      linarith)
  have hp₂_inf_cb : p₂_inf ∈ Metric.closedBall z_inf (1 / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_of_tendsto (hp₂_lim.sub hz_lim).norm (Eventually.of_forall fun j ↦ by
      have hm1 : 1 ≤ m (φ (ψ j)) := (Finset.mem_Icc.mp (hm (φ (ψ j)))).1
      have hdm : tenScale (m (φ (ψ j))) ≤ 1 / 10 := by
        calc tenScale (m (φ (ψ j))) ≤ tenScale 1 := dyadicScale_antitone hm1
          _ = 1 / 10 := by rw [dyadicScale_eq_pow]; norm_num
      have h1 : ‖p₂ (φ (ψ j)) - z (φ (ψ j))‖ ≤ 2 * tenScale (m (φ (ψ j))) := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hp₂B (φ (ψ j))
      linarith)
  have hp₁_inf_Ec : p₁_inf ∈ E_infᶜ := by
    have hlim := tendsto_infDist_moving hinf_sub hp₁_lim
    have hge : ρ₁ * tenScale K_step ≤ Metric.infDist p₁_inf E_inf :=
      ge_of_tendsto hlim (Eventually.of_forall fun j ↦ by
        have hmK : m (φ (ψ j)) ≤ K_step := (Finset.mem_Icc.mp (hm (φ (ψ j)))).2
        have hdK : tenScale K_step ≤ tenScale (m (φ (ψ j))) := dyadicScale_antitone hmK
        exact (mul_le_mul_of_nonneg_left hdK hρ₁_pos.le).trans (hp₁_inf (φ (ψ j))))
    intro hmem
    linarith [Metric.infDist_zero_of_mem hmem, mul_pos hρ₁_pos (tenScale_pos K_step)]
  have hp₂_inf_Ec : p₂_inf ∈ E_infᶜ := by
    have hlim := tendsto_infDist_moving hinf_sub hp₂_lim
    have hge : ρ₁ * tenScale K_step ≤ Metric.infDist p₂_inf E_inf :=
      ge_of_tendsto hlim (Eventually.of_forall fun j ↦ by
        have hmK : m (φ (ψ j)) ≤ K_step := (Finset.mem_Icc.mp (hm (φ (ψ j)))).2
        have hdK : tenScale K_step ≤ tenScale (m (φ (ψ j))) := dyadicScale_antitone hmK
        exact (mul_le_mul_of_nonneg_left hdK hρ₁_pos.le).trans (hp₂_inf (φ (ψ j))))
    intro hmem
    linarith [Metric.infDist_zero_of_mem hmem, mul_pos hρ₁_pos (tenScale_pos K_step)]
  -- Apply limit monotonicity lemma
  obtain ⟨x₁, hx₁_cb, hx₁_inf, x₂, hx₂_cb, hx₂_inf, hdom⟩ :=
    exists_away_pair_of_zeroGrad hn hδ hADR_inf' hH_zero hz_inf_cb
      hp₁_inf_cb hp₁_inf_Ec hp₂_inf_cb hp₂_inf_Ec
  have hx₁_Ec : x₁ ∈ E_infᶜ := fun hxE ↦ by
    linarith [Metric.infDist_zero_of_mem hxE, convexMonoPorosityRadius_pos (n := n) hClim hδ]
  have hx₂_Ec : x₂ ∈ E_infᶜ := fun hxE ↦ by
    linarith [Metric.infDist_zero_of_mem hxE, convexMonoPorosityRadius_pos (n := n) hClim hδ]
  have hdiff_p : Tendsto (fun j ↦ rieszDiff n (μ (φ (ψ j))) (p₁ (φ (ψ j))) (p₂ (φ (ψ j))))
      atTop (𝓝 (rieszDiff n μ_inf p₁_inf p₂_inf)) :=
    tendsto_rieszDiff_of_weak_adr_limit (fun j ↦ hμ_ug (ψ j))
      (fun j ↦ (hloc (φ (ψ j))).measure_compl)
      hADR_inf'.hasUpperGrowth hADR_inf'.isClosed hADR_inf'.measure_compl
      hweak_sub hhaus_sub hp₁_inf_Ec hp₂_inf_Ec hp₁_lim hp₂_lim
  have hdiff_x : Tendsto (fun j ↦ rieszDiff n (μ (φ (ψ j))) x₁ x₂)
      atTop (𝓝 (rieszDiff n μ_inf x₁ x₂)) :=
    tendsto_rieszDiff_of_weak_adr_limit (fun j ↦ hμ_ug (ψ j))
      (fun j ↦ (hloc (φ (ψ j))).measure_compl)
      hADR_inf'.hasUpperGrowth hADR_inf'.isClosed hADR_inf'.measure_compl
      hweak_sub hhaus_sub hx₁_Ec hx₂_Ec tendsto_const_nhds tendsto_const_nhds
  -- Eventually `x₁, x₂ ∈ closedBall (z_j) 2`, `ρ₁ ≤ infDist x_i E_j`, and inequality holds
  have hev_z : ∀ᶠ j in atTop, dist (z (φ (ψ j))) z_inf < 1 / 4 :=
    hz_lim.eventually (Metric.ball_mem_nhds z_inf (by norm_num))
  have hev_inf₁ : ∀ᶠ j in atTop, ρ₁ < Metric.infDist x₁ (E (φ (ψ j))) :=
    (hinf_sub x₁).eventually (Ioi_mem_nhds (by linarith))
  have hev_inf₂ : ∀ᶠ j in atTop, ρ₁ < Metric.infDist x₂ (E (φ (ψ j))) :=
    (hinf_sub x₂).eventually (Ioi_mem_nhds (by linarith))
  have hev_ineq : ∀ᶠ j in atTop,
      ‖rieszDiff n (μ (φ (ψ j))) (p₁ (φ (ψ j))) (p₂ (φ (ψ j)))‖ -
        ‖rieszDiff n (μ (φ (ψ j))) x₁ x₂‖ < δ :=
    (hdiff_p.norm.sub hdiff_x.norm).eventually (Iio_mem_nhds (by linarith))
  obtain ⟨j, hzj, hi1, hi2, hineq⟩ :=
    (hev_z.and (hev_inf₁.and (hev_inf₂.and hev_ineq))).exists
  have hx₁_zj : x₁ ∈ Metric.closedBall (z (φ (ψ j))) 2 := by
    rw [Metric.mem_closedBall] at hx₁_cb ⊢
    rw [dist_comm] at hzj
    linarith [dist_triangle x₁ z_inf (z (φ (ψ j)))]
  have hx₂_zj : x₂ ∈ Metric.closedBall (z (φ (ψ j))) 2 := by
    rw [Metric.mem_closedBall] at hx₂_cb ⊢
    rw [dist_comm] at hzj
    linarith [dist_triangle x₂ z_inf (z (φ (ψ j)))]
  have hgt := hfail (φ (ψ j)) x₁ hx₁_zj hi1.le x₂ hx₂_zj hi2.le
  linarith

/-- Original-scale wrapper for **Theorem 4 (universal convexity monotonicity)** on an `(n, C)`-ADR
set `E`. -/
theorem universal_scaleJump_mono_of_wideShellEnergy {C δ : ℝ} (hn : 1 ≤ n) (hC : 0 < C)
    (hδ : 0 < δ) (K_step : ℕ) :
    ∃ (ρ₁ : ℝ) (L M : ℕ) (R_max η : ℝ),
      0 < ρ₁ ∧ ρ₁ ≤ 1 / 2 ∧ 0 < R_max ∧ 0 < η ∧
      ∀ ⦃E : Set (EuclideanSpace ℝ (Fin (n + 1)))⦄, IsADRegularSetWith n C E →
        ∀ ⦃x₀ : EuclideanSpace ℝ (Fin (n + 1))⦄, x₀ ∈ E →
        ∀ ⦃r : ℝ⦄, 0 < r → ENNReal.ofReal (R_max * r) ≤ Metric.ediam E →
        wideShellEnergy n E x₀ r L M ≤ η →
        ∀ ⦃z : EuclideanSpace ℝ (Fin (n + 1))⦄, z ∈ E ∩ Metric.closedBall x₀ (2 * r) →
        ∀ m ∈ Finset.Icc 1 K_step,
        ∀ ⦃p₁ p₂ : EuclideanSpace ℝ (Fin (n + 1))⦄,
          p₁ ∈ Metric.closedBall z (2 * tenScale m * r) →
          ρ₁ * tenScale m * r ≤ Metric.infDist p₁ E →
          p₂ ∈ Metric.closedBall z (2 * tenScale m * r) →
          ρ₁ * tenScale m * r ≤ Metric.infDist p₂ E →
          ∃ x₁ ∈ Metric.closedBall z (2 * r), ρ₁ * r ≤ Metric.infDist x₁ E ∧
          ∃ x₂ ∈ Metric.closedBall z (2 * r), ρ₁ * r ≤ Metric.infDist x₂ E ∧
            ‖rieszDiff n (μH[n].restrict E) p₁ p₂‖ ≤
              ‖rieszDiff n (μH[n].restrict E) x₁ x₂‖ + δ := by
  obtain ⟨ρ₁, L, M, R_max, η, hρ₁_pos, hρ₁_le, hR_max, hη, hcomp⟩ :=
    compactness_universal_scaleJump_mono hn hC hδ K_step
  refine ⟨ρ₁, L, M, R_max, η, hρ₁_pos, hρ₁_le, hR_max, hη,
    fun E hE x₀ hx₀ r hr hdiam hen z hz m hm p₁ p₂ hp₁B hp₁_inf hp₂B hp₂_inf ↦ ?_⟩
  set E' := (fun y ↦ r⁻¹ • (y - x₀)) '' E
  set μ' := rescaleMeasure n x₀ r (μH[n].restrict E)
  have hloc := isLocalADRMeasureWith_rescale hn hR_max hE hx₀ hr hdiam
  have hlt := lintegral_wideShellSet_lt_top hloc.hasUpperGrowth hloc.measure_compl 0 one_pos L M
  have hen' : ∫⁻ w in wideShellSet E' 0 1 L M,
      ENNReal.ofReal (Metric.infDist w E' * ‖rieszFieldGrad n μ' w‖ ^ 2) ∂volume ≤
      ENNReal.ofReal η := by
    have heq := wideShellEnergy_rescale E x₀ hr L M
    rw [← ENNReal.ofReal_toReal hlt.ne]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  set z' := r⁻¹ • (z - x₀)
  set p₁' := r⁻¹ • (p₁ - x₀)
  set p₂' := r⁻¹ • (p₂ - x₀)
  have hz' : z' ∈ E' ∩ Metric.closedBall 0 2 := by
    refine ⟨⟨z, hz.1, rfl⟩, ?_⟩
    have hz2 : ‖z - x₀‖ ≤ 2 * r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz.2
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [z']
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (inv_mul_le_iff₀ hr).mpr (by linarith)
  have hcb_sc : ∀ {c : ℝ} {p : EuclideanSpace ℝ (Fin (n + 1))},
      p ∈ Metric.closedBall z (c * r) → r⁻¹ • (p - x₀) ∈ Metric.closedBall z' c :=
    fun {c} {p} hp ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hp ⊢
    dsimp only [z']
    rw [← smul_sub, show (p - x₀) - (z - x₀) = p - z by abel, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact (inv_mul_le_iff₀ hr).mpr (by linarith)
  have hp₁B' : p₁' ∈ Metric.closedBall z' (2 * tenScale m) := hcb_sc hp₁B
  have hp₂B' : p₂' ∈ Metric.closedBall z' (2 * tenScale m) := hcb_sc hp₂B
  have hp₁_inf' : ρ₁ * tenScale m ≤ Metric.infDist p₁' E' := by
    rw [infDist_rescale' hx₀ hr p₁] at hp₁_inf; nlinarith
  have hp₂_inf' : ρ₁ * tenScale m ≤ Metric.infDist p₂' E' := by
    rw [infDist_rescale' hx₀ hr p₂] at hp₂_inf; nlinarith
  obtain ⟨x₁', hx₁'B, hx₁'_inf, x₂', hx₂'B, hx₂'_inf, hdom'⟩ :=
    hcomp hloc hen' hz' m hm hp₁B' hp₁_inf' hp₂B' hp₂_inf'
  set x₁ := x₀ + r • x₁'
  set x₂ := x₀ + r • x₂'
  have hx₁_sc : r⁻¹ • (x₁ - x₀) = x₁' := by
    dsimp only [x₁]; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hx₂_sc : r⁻¹ • (x₂ - x₀) = x₂' := by
    dsimp only [x₂]; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hcb_un : ∀ {x x' : EuclideanSpace ℝ (Fin (n + 1))},
      x' ∈ Metric.closedBall z' 2 → r⁻¹ • (x - x₀) = x' → x ∈ Metric.closedBall z (2 * r) := by
    intro x x' hx' hsc
    rw [Metric.mem_closedBall, dist_eq_norm] at hx' ⊢
    rw [← hsc] at hx'
    dsimp only [z'] at hx'
    rw [← smul_sub, show (x - x₀) - (z - x₀) = x - z by abel, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at hx'
    have := mul_le_mul_of_nonneg_left hx' hr.le
    rwa [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, mul_comm] at this
  have hdiff_id : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin (n + 1)),
      rieszDiff n (μH[n].restrict E) w₁ w₂ =
        rieszDiff n μ' (r⁻¹ • (w₁ - x₀)) (r⁻¹ • (w₂ - x₀)) := fun w₁ w₂ ↦ by
    dsimp only [μ']; rw [rieszDiff_rescaleMeasure x₀ hr]; simp [smul_smul, mul_inv_cancel₀ hr.ne']
  refine ⟨x₁, hcb_un hx₁'B hx₁_sc, ?_, x₂, hcb_un hx₂'B hx₂_sc, ?_, ?_⟩
  · rw [infDist_rescale' hx₀ hr x₁, hx₁_sc]; nlinarith
  · rw [infDist_rescale' hx₀ hr x₂, hx₂_sc]; nlinarith
  · rw [hdiff_id p₁ p₂, hdiff_id x₁ x₂, hx₁_sc, hx₂_sc]
    exact hdom'

end CompactnessTransfer

end
end MeasureTheory
