/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.AscendingPrincipalAngle

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.InnerProductSpace.HoffmanWielandt.Singular

/-!
# Grassmann Distance Across Arbitrary Dimensions

This module develops the canonical geodesic Grassmann distance between subspaces of arbitrary
(possibly distinct) finite dimensions of a real or complex inner product space, its exact and
two-sided comparisons with the Frobenius norm of orthogonal-projector differences, the metric axioms
including the triangle inequality across arbitrary dimensions, and quantitative intersection and
relative orthogonal-complement stability bounds, following Ye and Lim, *SIAM J. Matrix Anal. Appl.*
37(1) (2016), 281–312, and Björck and Golub, *Math. Comp.* 27 (1973), 579–594. All theorems are
proved under standard Lean axioms.

## Main declarations

* Grassmann distance and Frobenius projector comparison: `Submodule.grassmannDist`,
  `Submodule.grassmannDist_def`, `Submodule.grassmannDist_nonneg`,
  `Submodule.sq_grassmannDist_eq_add`, `Submodule.grassmannDist_eq_sqrt_sum_range_max`,
  `Submodule.sq_grassmannDist`, `Submodule.grassmannDist_comm`, `Submodule.grassmannDist_self`,
  `Submodule.grassmannDist_eq_zero_iff`, `Submodule.grassmannDist_of_le`,
  `Submodule.grassmannDist_map_starProjection_le_of_le`,
  `Submodule.sq_frobenius_starProjection_sub`,
  `Submodule.grassmannDist_le_pi_div_two_mul_frobenius`,
  `Submodule.frobenius_starProjection_sub_le`, `Submodule.grassmannDist_equidimLift`,
  `Submodule.grassmannDist_triangle`.
* Intersection, relative orthogonal complements, and concrete witnesses:
  `Submodule.grassmannDist_le_pi_div_two_mul_sqrt_sub_inf`,
  `Submodule.starProjection_inf_orthogonal_of_le`, `Submodule.finrank_inf_orthogonal_of_le`,
  `Submodule.grassmannDist_inf_orthogonal_le`,
  `Submodule.grassmannDist_inf_orthogonal_le_pi_sq_div_four`,
  `Submodule.ascendingPrincipalAngle_inf_orthogonal_codim_one_sq_le`,
  `Submodule.grassmannDist_inf_orthogonal_codim_one_sq_le`,
  `Submodule.grassmannDist_finThree_plane_line_witness`,
  `Submodule.grassmannDist_finThree_two_planes_pi_div_four_witness`.
-/

@[expose] public section

noncomputable section

open Module
open scoped InnerProductSpace

namespace Submodule

/-! ### Elementary trigonometric helpers -/

section TrigHelpers

private lemma sq_le_pi_sq_div_four_mul_sin_sq {θ : ℝ} (h0 : 0 ≤ θ) (hle : θ ≤ Real.pi / 2) :
    θ ^ 2 ≤ (Real.pi ^ 2 / 4) * Real.sin θ ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hjord := mul_le_mul_of_nonneg_left (Real.mul_le_sin h0 hle)
    (by positivity : 0 ≤ Real.pi / 2)
  have hmul : θ ≤ (Real.pi / 2) * Real.sin θ := by
    linarith [show (Real.pi / 2) * (2 / Real.pi * θ) = θ by field_simp [hpi.ne']]
  linarith [pow_le_pow_left₀ h0 hmul 2,
    show ((Real.pi / 2) * Real.sin θ) ^ 2 = (Real.pi ^ 2 / 4) * Real.sin θ ^ 2 by ring]

private lemma cos_sub_sq_add_sin_sub_sq (a b : ℝ) :
    (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
      4 * Real.sin ((a - b) / 2) ^ 2 := by
  have hsub : a - b = 2 * ((a - b) / 2) := by ring
  have h3 := Real.cos_sub a b
  rw [hsub, Real.cos_two_mul' ((a - b) / 2)] at h3
  linarith [Real.cos_sq_add_sin_sq a, Real.cos_sq_add_sin_sq b,
    Real.cos_sq_add_sin_sq ((a - b) / 2)]

private lemma chord_arc_bounds {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ Real.pi / 2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ Real.pi / 2) :
    (a - b) ^ 2 ≤ (Real.pi ^ 2 / 4) * (4 * Real.sin ((a - b) / 2) ^ 2) ∧
      (a - b) ^ 2 ≤ 4 * Real.sin ((a - b) / 2) ^ 2 + (a - b) ^ 4 / 4 := by
  set u := |a - b| / 2
  have hu0 : 0 ≤ u := by positivity
  have habs : |a - b| ≤ Real.pi / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hu_pi : u ≤ Real.pi / 4 := by dsimp [u]; linarith
  have hu1 : u ≤ 1 := hu_pi.trans (by linarith [Real.pi_lt_four])
  have hsin_sq : Real.sin u ^ 2 = Real.sin ((a - b) / 2) ^ 2 := by
    dsimp [u]
    rcases abs_cases (a - b) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, neg_div, Real.sin_neg, neg_sq]
  have hu_sq : 4 * u ^ 2 = (a - b) ^ 2 := by
    calc 4 * u ^ 2 = |a - b| ^ 2 := by dsimp [u]; ring
      _ = (a - b) ^ 2 := sq_abs _
  have h1 : (a - b) ^ 2 ≤ (Real.pi ^ 2 / 4) * (4 * Real.sin ((a - b) / 2) ^ 2) := by
    have hj := sq_le_pi_sq_div_four_mul_sin_sq hu0 (hu_pi.trans (by linarith [Real.pi_pos]))
    rw [hsin_sq] at hj; linarith
  have h2 : (a - b) ^ 2 ≤ 4 * Real.sin ((a - b) / 2) ^ 2 + (a - b) ^ 4 / 4 := by
    have hcub : u - u ^ 3 / 6 ≤ Real.sin u := by
      rcases hu0.eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · exact (Real.sin_gt_sub_cube hpos).le
    have hu_cub_nonneg : 0 ≤ u - u ^ 3 / 6 := by nlinarith [hu0, hu1, sq_nonneg u]
    have hcub_sq := pow_le_pow_left₀ hu_cub_nonneg hcub 2
    have hpoly : u ^ 2 - u ^ 4 ≤ (u - u ^ 3 / 6) ^ 2 := by
      nlinarith [sq_nonneg (u ^ 2), sq_nonneg (u ^ 3)]
    have hu_pow4 : 4 * u ^ 4 = (a - b) ^ 4 / 4 := by
      calc 4 * u ^ 4 = (4 * u ^ 2) ^ 2 / 4 := by ring
        _ = (a - b) ^ 4 / 4 := by rw [hu_sq]; ring
    rw [← hsin_sq]; linarith
  exact ⟨h1, h2⟩

private lemma euclidean_norm_sub_le_of_sin_half_sq_le {m : ℕ} {φ : ℝ → Fin m → ℝ} {D : ℝ}
    (hD : 0 ≤ D) (h0 : ∀ t i, 0 ≤ φ t i) (hpi : ∀ t i, φ t i ≤ Real.pi / 2)
    (hhw : ∀ s t, ∑ i : Fin m, 4 * Real.sin ((φ s i - φ t i) / 2) ^ 2 ≤ (s - t) ^ 2 * D ^ 2) :
    ‖WithLp.toLp 2 (φ 1) - WithLp.toLp 2 (φ 0)‖ ≤ D := by
  let Φ : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ WithLp.toLp 2 (φ t)
  have hΦ_step : ∀ {s t : ℝ}, t ≤ s →
      ‖Φ s - Φ t‖ ≤ (s - t) * D + (Real.pi ^ 4 / 128) * (s - t) ^ 3 * D ^ 3 :=
    fun {s t} hts ↦ by
      have hnorm_sq : ‖Φ s - Φ t‖ ^ 2 = ∑ i : Fin m, (φ s i - φ t i) ^ 2 := by
        simp [Φ, PiLp.norm_sq_eq_of_L2]
      have hbnds := fun i : Fin m ↦ chord_arc_bounds (h0 s i) (hpi s i) (h0 t i) (hpi t i)
      have hS_coarse : ∑ i : Fin m, (φ s i - φ t i) ^ 2 ≤
          (Real.pi ^ 2 / 4) * (s - t) ^ 2 * D ^ 2 := by
        have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hbnds i).1
        rw [← Finset.mul_sum] at h1; nlinarith [hhw s t, Real.pi_pos]
      have hpow4 : ∑ i : Fin m, (φ s i - φ t i) ^ 4 ≤
          (Real.pi ^ 4 / 16) * (s - t) ^ 4 * D ^ 4 := by
        set S := ∑ i : Fin m, (φ s i - φ t i) ^ 2
        have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hle_S : ∀ i : Fin m, (φ s i - φ t i) ^ 4 ≤ S * (φ s i - φ t i) ^ 2 := fun i ↦ by
          have hi : (φ s i - φ t i) ^ 2 ≤ S :=
            Finset.single_le_sum (f := fun j : Fin m ↦ (φ s j - φ t j) ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
          linarith [mul_le_mul_of_nonneg_right hi (sq_nonneg (φ s i - φ t i)),
            show (φ s i - φ t i) ^ 2 * (φ s i - φ t i) ^ 2 = (φ s i - φ t i) ^ 4 by ring]
        calc ∑ i : Fin m, (φ s i - φ t i) ^ 4
            ≤ ∑ i : Fin m, S * (φ s i - φ t i) ^ 2 := Finset.sum_le_sum fun i _ ↦ hle_S i
          _ = S ^ 2 := by rw [← Finset.mul_sum, sq]
          _ ≤ ((Real.pi ^ 2 / 4) * (s - t) ^ 2 * D ^ 2) ^ 2 :=
              pow_le_pow_left₀ hS_nonneg hS_coarse 2
          _ = (Real.pi ^ 4 / 16) * (s - t) ^ 4 * D ^ 4 := by ring
      have hfine : ∑ i : Fin m, (φ s i - φ t i) ^ 2 ≤
          (s - t) ^ 2 * D ^ 2 + (Real.pi ^ 4 / 64) * (s - t) ^ 4 * D ^ 4 := by
        have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hbnds i).2
        rw [Finset.sum_add_distrib, ← Finset.sum_div] at h2; linarith [hhw s t]
      have hst_nonneg : 0 ≤ s - t := sub_nonneg.2 hts
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      rw [hnorm_sq]; nlinarith [sq_nonneg ((Real.pi ^ 4 / 128) * (s - t) ^ 3 * D ^ 3)]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let C := (Real.pi ^ 4 / 128) * D ^ 3; have hC_nonneg : 0 ≤ C := by positivity
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (C / ε); let M := N + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_ge_one : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_pos N
  have htel : ∀ k : ℕ, ‖Φ ((k : ℝ) / M) - Φ 0‖ ≤
      ∑ j ∈ Finset.range k, ‖Φ (((j + 1 : ℕ) : ℝ) / M) - Φ ((j : ℝ) / M)‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, show Φ (((k + 1 : ℕ) : ℝ) / M) - Φ 0 =
        (Φ ((k : ℝ) / M) - Φ 0) + (Φ (((k + 1 : ℕ) : ℝ) / M) - Φ ((k : ℝ) / M)) by abel]
      exact (norm_add_le _ _).trans (add_le_add_left ih _)
  have h1 := htel M; rw [div_self hM_pos.ne'] at h1
  have hstep_M : ∀ j ∈ Finset.range M, ‖Φ (((j + 1 : ℕ) : ℝ) / M) - Φ ((j : ℝ) / M)‖ ≤
      (1 / (M : ℝ)) * D + C * (1 / (M : ℝ)) ^ 3 := fun j _ ↦ by
    have hle : (j : ℝ) / M ≤ ((j + 1 : ℕ) : ℝ) / M := by gcongr; exact_mod_cast Nat.le_succ j
    have hsub : ((j + 1 : ℕ) : ℝ) / M - (j : ℝ) / M = 1 / (M : ℝ) := by
      push_cast; field_simp [hM_pos.ne']; ring
    have h := hΦ_step hle; rw [hsub] at h; exact h.trans_eq (by dsimp [C]; ring)
  have hsum_M : ‖Φ 1 - Φ 0‖ ≤ D + C / (M : ℝ) ^ 2 := by
    calc ‖Φ 1 - Φ 0‖ ≤ _ := h1
      _ ≤ ∑ _j ∈ Finset.range M, ((1 / (M : ℝ)) * D + C * (1 / (M : ℝ)) ^ 3) :=
          Finset.sum_le_sum hstep_M
      _ = (M : ℝ) * ((1 / (M : ℝ)) * D + C * (1 / (M : ℝ)) ^ 3) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = D + C / (M : ℝ) ^ 2 := by field_simp [hM_pos.ne']
  have herr : C / (M : ℝ) ^ 2 ≤ ε := by
    have h1_le : C / (M : ℝ) ^ 2 ≤ C / (M : ℝ) :=
      div_le_div_of_nonneg_left hC_nonneg hM_pos (by nlinarith)
    have h2_lt : C / (M : ℝ) < ε := by
      rw [div_lt_iff₀ hM_pos]
      have hNM : (N : ℝ) < (M : ℝ) := by dsimp [M]; push_cast; linarith
      nlinarith [(div_lt_iff₀ hε).1 hN_gt]
    exact h1_le.trans h2_lt.le
  linarith

end TrigHelpers

/-! ### Section 1: Grassmann distance across arbitrary dimensions and Frobenius comparison -/

section GrassmannDistBasic

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- The **Ye–Lim Grassmann distance** between subspaces `U, V ≤ E` of arbitrary finite dimensions:
`√(|dim U - dim V| * (π² / 4) + ∑_{i < min(dim U, dim V)} θᵢ(U, V)²)`. -/
def grassmannDist (U V : Submodule 𝕜 E) : ℝ :=
  √(|(finrank 𝕜 U : ℝ) - (finrank 𝕜 V : ℝ)| * (Real.pi ^ 2 / 4) +
    ∑ i ∈ Finset.range (min (finrank 𝕜 U) (finrank 𝕜 V)), U.ascendingPrincipalAngle V i ^ 2)

/-- Definitional expansion of `Submodule.grassmannDist`. -/
theorem grassmannDist_def (U V : Submodule 𝕜 E) :
    U.grassmannDist V = √(|(finrank 𝕜 U : ℝ) - (finrank 𝕜 V : ℝ)| * (Real.pi ^ 2 / 4) +
      ∑ i ∈ Finset.range (min (finrank 𝕜 U) (finrank 𝕜 V)),
        U.ascendingPrincipalAngle V i ^ 2) := rfl

/-- The Grassmann distance is nonnegative. -/
theorem grassmannDist_nonneg (U V : Submodule 𝕜 E) : 0 ≤ U.grassmannDist V := Real.sqrt_nonneg _

/-- Squared Grassmann distance in dimension-penalty plus min-range form. -/
theorem sq_grassmannDist_eq_add (U V : Submodule 𝕜 E) :
    U.grassmannDist V ^ 2 = |(finrank 𝕜 U : ℝ) - (finrank 𝕜 V : ℝ)| * (Real.pi ^ 2 / 4) +
      ∑ i ∈ Finset.range (min (finrank 𝕜 U) (finrank 𝕜 V)), U.ascendingPrincipalAngle V i ^ 2 :=
  Real.sq_sqrt (add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- **Unified max-range representation of Grassmann distance**: padding with `π / 2` from
`min (dim U) (dim V)` to `max (dim U) (dim V)` absorbs the dimension-difference penalty. -/
theorem grassmannDist_eq_sqrt_sum_range_max (U V : Submodule 𝕜 E) :
    U.grassmannDist V =
      √(∑ i ∈ Finset.range (max (finrank 𝕜 U) (finrank 𝕜 V)),
        U.ascendingPrincipalAngle V i ^ 2) := by
  rw [grassmannDist_def]; congr 1
  let p := min (finrank 𝕜 U) (finrank 𝕜 V); let q := max (finrank 𝕜 U) (finrank 𝕜 V)
  have hpq : p ≤ q := min_le_max
  change |(finrank 𝕜 U : ℝ) - (finrank 𝕜 V : ℝ)| * (Real.pi ^ 2 / 4) +
    ∑ i ∈ Finset.range p, U.ascendingPrincipalAngle V i ^ 2 =
    ∑ i ∈ Finset.range q, U.ascendingPrincipalAngle V i ^ 2
  rw [← Nat.add_sub_of_le hpq, Finset.sum_range_add]
  have htail : ∑ x ∈ Finset.range (q - p), U.ascendingPrincipalAngle V (p + x) ^ 2 =
      |(finrank 𝕜 U : ℝ) - (finrank 𝕜 V : ℝ)| * (Real.pi ^ 2 / 4) := by
    have hconst : ∀ x ∈ Finset.range (q - p),
        U.ascendingPrincipalAngle V (p + x) ^ 2 = Real.pi ^ 2 / 4 := fun x _ ↦ by
      rw [U.ascendingPrincipalAngle_of_min_le V (Nat.le_add_right p x)]; ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; congr 1
    rcases le_total (finrank 𝕜 U) (finrank 𝕜 V) with h | h
    · rw [show p = finrank 𝕜 U from min_eq_left h, show q = finrank 𝕜 V from max_eq_right h,
        Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))]
    · rw [show p = finrank 𝕜 V from min_eq_right h, show q = finrank 𝕜 U from max_eq_left h,
        Nat.cast_sub h, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))]
  linarith

/-- Squared Grassmann distance in max-range form. -/
theorem sq_grassmannDist (U V : Submodule 𝕜 E) :
    U.grassmannDist V ^ 2 =
      ∑ i ∈ Finset.range (max (finrank 𝕜 U) (finrank 𝕜 V)), U.ascendingPrincipalAngle V i ^ 2 := by
  rw [grassmannDist_eq_sqrt_sum_range_max, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Symmetry of the Grassmann distance across arbitrary dimensions. -/
theorem grassmannDist_comm (U V : Submodule 𝕜 E) : U.grassmannDist V = V.grassmannDist U := by
  rw [grassmannDist_eq_sqrt_sum_range_max, grassmannDist_eq_sqrt_sum_range_max, max_comm,
    U.ascendingPrincipalAngle_comm V]

/-- The Grassmann distance of a subspace from itself is zero. -/
@[simp, grind =]
theorem grassmannDist_self (U : Submodule 𝕜 E) : U.grassmannDist U = 0 := by
  rw [grassmannDist_eq_sqrt_sum_range_max, max_self, Finset.sum_eq_zero fun i hi ↦ by
    rw [U.ascendingPrincipalAngle_self_of_lt (Finset.mem_range.1 hi), sq, mul_zero], Real.sqrt_zero]

/-- The Grassmann distance vanishes if and only if the two subspaces coincide. -/
@[simp, grind =]
theorem grassmannDist_eq_zero_iff (U V : Submodule 𝕜 E) : U.grassmannDist V = 0 ↔ U = V := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ grassmannDist_self U⟩
  have hsq : U.grassmannDist V ^ 2 = 0 := by rw [h, sq, mul_zero]
  rw [sq_grassmannDist_eq_add] at hsq
  have hpi : 0 < Real.pi ^ 2 / 4 := by positivity
  have h2_nonneg : 0 ≤ ∑ i ∈ Finset.range (min (finrank 𝕜 U) (finrank 𝕜 V)),
      U.ascendingPrincipalAngle V i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdim_real : |(finrank 𝕜 U : ℝ) - (finrank 𝕜 V : ℝ)| = 0 := by
    nlinarith [abs_nonneg ((finrank 𝕜 U : ℝ) - (finrank 𝕜 V : ℝ))]
  have hdim : finrank 𝕜 U = finrank 𝕜 V :=
    by exact_mod_cast sub_eq_zero.1 (abs_eq_zero.1 hdim_real)
  rw [hdim_real, zero_mul, zero_add, hdim, min_self] at hsq
  have hang : ∀ i < finrank 𝕜 V, U.ascendingPrincipalAngle V i = 0 := fun i hi ↦
    sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hsq i
      (Finset.mem_range.2 hi))
  have hpang : U.principalAngles V = 0 := by
    ext j; rw [Finsupp.coe_zero, Pi.zero_apply]
    rcases lt_or_ge j (finrank 𝕜 U) with hj | hj
    · have hsub : finrank 𝕜 U - 1 - j < finrank 𝕜 U := by omega
      have hrev := U.ascendingPrincipalAngle_eq_principalAngles_sub V hsub
      rw [show finrank 𝕜 U - 1 - (finrank 𝕜 U - 1 - j) = j by omega] at hrev
      rw [← hrev, hang _ (hdim ▸ hsub)]
    · exact U.principalAngles_of_finrank_le V hj
  exact Submodule.eq_of_le_of_finrank_eq ((U.principalAngles_eq_zero_iff V).1 hpang) hdim

/-- When `U ≤ V`, all `dim U` non-padded principal angles vanish, so
`U.grassmannDist V = (π / 2) * √(dim V - dim U)`. -/
theorem grassmannDist_of_le {U V : Submodule 𝕜 E} (h : U ≤ V) :
    U.grassmannDist V = (Real.pi / 2) * √((finrank 𝕜 V : ℝ) - (finrank 𝕜 U : ℝ)) := by
  have hle : finrank 𝕜 U ≤ finrank 𝕜 V := Submodule.finrank_mono h
  have hinf : finrank 𝕜 ↥(U ⊓ V) = finrank 𝕜 U := by rw [inf_eq_left.2 h]
  rw [grassmannDist_def, min_eq_left hle,
    Finset.sum_eq_zero fun i hi ↦ by
      rw [U.ascendingPrincipalAngle_eq_zero_of_lt_finrank_inf V
        (hinf ▸ Finset.mem_range.1 hi), sq, mul_zero],
    add_zero, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hle)),
    show Real.pi ^ 2 / 4 = (Real.pi / 2) ^ 2 by ring, mul_comm,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

private lemma sup_inf_orthogonal_of_le {U W : Submodule 𝕜 E} (h : U ≤ W) :
    U ⊔ (W ⊓ Uᗮ) = W := by
  refine le_antisymm (sup_le h inf_le_left) fun w hw ↦ ?_
  have hpU : U.starProjection w ∈ U := U.starProjection_apply_mem w
  have hp_orth : w - U.starProjection w ∈ W ⊓ Uᗮ :=
    Submodule.mem_inf.2 ⟨W.sub_mem hw (h hpU), U.sub_starProjection_mem_orthogonal w⟩
  simpa only [add_sub_cancel] using Submodule.add_mem_sup hpU hp_orth

/-- When `U ≤ W`, the relative orthogonal complement `W ⊓ Uᗮ` has dimension `dim W - dim U`. -/
theorem finrank_inf_orthogonal_of_le {U W : Submodule 𝕜 E} (h : U ≤ W) :
    finrank 𝕜 ↥(W ⊓ Uᗮ) = finrank 𝕜 W - finrank 𝕜 U := by
  have hdisj : Disjoint U (W ⊓ Uᗮ) :=
    disjoint_def.2 fun _ hxU hxWU ↦ (Submodule.inf_orthogonal_eq_bot U).le ⟨hxU, hxWU.2⟩
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U (W ⊓ Uᗮ)
  rw [sup_inf_orthogonal_of_le h, hdisj.eq_bot, finrank_bot, add_zero] at hdim
  omega

/-- Orthogonal projection onto any subspace `W` contracts the Grassmann distance of nested pairs
`U ≤ V`. -/
theorem grassmannDist_map_starProjection_le_of_le (W : Submodule 𝕜 E) {U V : Submodule 𝕜 E}
    (h : U ≤ V) :
    (V.map (W.starProjection : E →ₗ[𝕜] E)).grassmannDist
        (U.map (W.starProjection : E →ₗ[𝕜] E)) ≤
      V.grassmannDist U := by
  let f : E →ₗ[𝕜] E := (W.starProjection : E →ₗ[𝕜] E)
  rw [grassmannDist_comm, grassmannDist_of_le (Submodule.map_mono h),
    V.grassmannDist_comm U, grassmannDist_of_le h]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (U.map f) ((V ⊓ Uᗮ).map f)
  have h2 := Submodule.finrank_map_le f (V ⊓ Uᗮ)
  rw [← Submodule.map_sup, sup_inf_orthogonal_of_le h] at h1
  rw [finrank_inf_orthogonal_of_le h] at h2
  have hle : finrank 𝕜 U ≤ finrank 𝕜 V := Submodule.finrank_mono h
  have hnat : finrank 𝕜 (V.map f) + finrank 𝕜 U ≤ finrank 𝕜 V + finrank 𝕜 (U.map f) := by omega
  have hreal : (finrank 𝕜 (V.map f) : ℝ) + (finrank 𝕜 U : ℝ) ≤
      (finrank 𝕜 V : ℝ) + (finrank 𝕜 (U.map f) : ℝ) := by exact_mod_cast hnat
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity)

/-- **Exact squared Frobenius identity for orthogonal projector differences**:
`‖P_U - P_V‖_F² = |dim U - dim V| + 2 * ∑_{i < min(dim U, dim V)} sin² θᵢ(U, V)`. -/
theorem sq_frobenius_starProjection_sub (U V : Submodule 𝕜 E) :
    TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E
        ((U.starProjection - V.starProjection : E →L[𝕜] E) : E →ₗ[𝕜] E) ^ 2 =
      |(finrank 𝕜 U : ℝ) - (finrank 𝕜 V : ℝ)| +
        2 * ∑ i ∈ Finset.range (min (finrank 𝕜 U) (finrank 𝕜 V)),
          Real.sin (U.ascendingPrincipalAngle V i) ^ 2 := by
  let b := stdOrthonormalBasis 𝕜 E
  have hsplit_norm : ∀ x : E, ‖(U.starProjection - V.starProjection) x‖ ^ 2 =
      ‖U.sinThetaMap V x‖ ^ 2 + ‖(V.starProjection ∘L Uᗮ.starProjection) x‖ ^ 2 := fun x ↦ by
    set s := Vᗮ.starProjection (U.starProjection x)
    set t := V.starProjection (Uᗮ.starProjection x)
    have hst : (U.starProjection - V.starProjection) x = s - t := by
      simp only [s, t, sub_apply, starProjection_orthogonal_val, map_sub]; abel
    have horth : ⟪s, t⟫_𝕜 = 0 :=
      inner_left_of_mem_orthogonal (V.starProjection_apply_mem _) (Vᗮ.starProjection_apply_mem _)
    rw [hst, norm_sub_eq_norm_add (inner_eq_zero_symm.1 horth), sq, sq, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
    simp only [s, t, sinThetaMap_apply, ContinuousLinearMap.comp_apply]
  have hadj_frob : TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E
        ((V.starProjection ∘L Uᗮ.starProjection : E →L[𝕜] E) : E →ₗ[𝕜] E) ^ 2 =
      V.sinThetaFrobenius U ^ 2 := by
    have hadj : LinearMap.adjoint
        ((V.starProjection ∘L Uᗮ.starProjection : E →L[𝕜] E) : E →ₗ[𝕜] E) =
        (V.sinThetaMap U : E →ₗ[𝕜] E) := by
      rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.adjoint_comp,
        Uᗮ.starProjection_isSymmetric.adjoint_eq, V.starProjection_isSymmetric.adjoint_eq,
        sinThetaMap_def, ContinuousLinearMap.toLinearMap_comp]
    rw [V.sinThetaFrobenius_def, ← hadj,
      ← TauCeti.UnitarilyInvariantSeminorm.schatten_two (𝕜 := 𝕜) (E := E) (F := E),
      TauCeti.UnitarilyInvariantSeminorm.schatten_apply_adjoint]
  have hfrob_sum : TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E
        ((U.starProjection - V.starProjection : E →L[𝕜] E) : E →ₗ[𝕜] E) ^ 2 =
      U.sinThetaFrobenius V ^ 2 + V.sinThetaFrobenius U ^ 2 := by
    rw [TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b, ← hadj_frob,
      TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b, U.sinThetaFrobenius_def,
      TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hsplit_norm (b i)
  have hsin_eq : ∀ (A B : Submodule 𝕜 E), A.sinThetaFrobenius B ^ 2 =
      (finrank 𝕜 A : ℝ) - ∑ i ∈ Finset.range (min (finrank 𝕜 A) (finrank 𝕜 B)),
        A.principalCosines B i ^ 2 := fun A B ↦ by
    rw [A.sq_sinThetaFrobenius B,
      Finsupp.sum_of_support_subset _ (fun i hi ↦ Finset.mem_range.2 (by
        by_contra h
        exact Finsupp.mem_support_iff.1 hi (A.principalSines_of_finrank_le B (not_lt.1 h))))
        (fun _ s ↦ s ^ 2) (by simp)]
    have h1 : ∑ i ∈ Finset.range (finrank 𝕜 A), A.principalSines B i ^ 2 =
        ∑ i ∈ Finset.range (finrank 𝕜 A),
          (1 - A.principalCosines B (finrank 𝕜 A - 1 - i) ^ 2) :=
      Finset.sum_congr rfl fun i hi ↦ by
        linarith [A.principalSines_sq_add_principalCosines_sub_sq B (Finset.mem_range.1 hi)]
    rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    congr 1
    rw [Finset.sum_range_reflect (fun k ↦ A.principalCosines B k ^ 2) (finrank 𝕜 A)]
    exact (Finset.sum_subset (Finset.range_mono (min_le_left _ _)) fun k _ hk ↦ by
      rw [A.principalCosines_of_min_le B (not_lt.1 (Finset.mem_range.not.1 hk)),
        sq, mul_zero]).symm
  rw [hfrob_sum, hsin_eq U V, hsin_eq V U, min_comm (finrank 𝕜 V) (finrank 𝕜 U),
    V.principalCosines_comm U]
  set p := min (finrank 𝕜 U) (finrank 𝕜 V)
  have hsin_sum : ∑ i ∈ Finset.range p, Real.sin (U.ascendingPrincipalAngle V i) ^ 2 =
      (p : ℝ) - ∑ i ∈ Finset.range p, U.principalCosines V i ^ 2 := by
    have hterm : ∀ i ∈ Finset.range p,
        Real.sin (U.ascendingPrincipalAngle V i) ^ 2 = 1 - U.principalCosines V i ^ 2 :=
      fun i _ ↦ by
        rw [← U.cos_ascendingPrincipalAngle V i]
        linarith [Real.sin_sq_add_cos_sq (U.ascendingPrincipalAngle V i)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  have habs : (finrank 𝕜 U : ℝ) + (finrank 𝕜 V : ℝ) - 2 * (p : ℝ) =
      |(finrank 𝕜 U : ℝ) - (finrank 𝕜 V : ℝ)| := by
    rcases le_total (finrank 𝕜 U) (finrank 𝕜 V) with h | h
    · rw [show p = finrank 𝕜 U from min_eq_left h, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))]; ring
    · rw [show p = finrank 𝕜 V from min_eq_right h,
        abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 h))]; ring
  linarith

/-- **Upper bound on Grassmann distance by Frobenius projector distance**:
`U.grassmannDist V ≤ (π / 2) * ‖P_U - P_V‖_F`. -/
theorem grassmannDist_le_pi_div_two_mul_frobenius (U V : Submodule 𝕜 E) :
    U.grassmannDist V ≤
      (Real.pi / 2) * TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E
        ((U.starProjection - V.starProjection : E →L[𝕜] E) : E →ₗ[𝕜] E) := by
  have hfrob_nonneg : 0 ≤ TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E
      ((U.starProjection - V.starProjection : E →L[𝕜] E) : E →ₗ[𝕜] E) := apply_nonneg _ _
  refine (pow_le_pow_iff_left₀ (U.grassmannDist_nonneg V) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, U.sq_grassmannDist_eq_add V, U.sq_frobenius_starProjection_sub V]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range (min (finrank 𝕜 U) (finrank 𝕜 V))) ↦
    sq_le_pi_sq_div_four_mul_sin_sq (U.ascendingPrincipalAngle_nonneg V i)
      (U.ascendingPrincipalAngle_le_pi_div_two V i)
  rw [← Finset.mul_sum] at hsum
  have hsin_nonneg : 0 ≤ ∑ i ∈ Finset.range (min (finrank 𝕜 U) (finrank 𝕜 V)),
      Real.sin (U.ascendingPrincipalAngle V i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith [show (Real.pi / 2) ^ 2 = Real.pi ^ 2 / 4 by ring, sq_nonneg Real.pi]

/-- **Upper bound on Frobenius projector distance by Grassmann distance**:
`‖P_U - P_V‖_F ≤ √2 * U.grassmannDist V`. -/
theorem frobenius_starProjection_sub_le (U V : Submodule 𝕜 E) :
    TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E
        ((U.starProjection - V.starProjection : E →L[𝕜] E) : E →ₗ[𝕜] E) ≤
      √2 * U.grassmannDist V := by
  have hfrob_nonneg : 0 ≤ TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E
      ((U.starProjection - V.starProjection : E →L[𝕜] E) : E →ₗ[𝕜] E) := apply_nonneg _ _
  have hrhs_nonneg : 0 ≤ √2 * U.grassmannDist V :=
      mul_nonneg (Real.sqrt_nonneg _) (U.grassmannDist_nonneg V)
  refine (pow_le_pow_iff_left₀ hfrob_nonneg hrhs_nonneg two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), U.sq_frobenius_starProjection_sub V,
    U.sq_grassmannDist_eq_add V]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range (min (finrank 𝕜 U) (finrank 𝕜 V))) ↦
    pow_le_pow_left₀ (U.sin_ascendingPrincipalAngle_nonneg V i)
      (Real.sin_le (U.ascendingPrincipalAngle_nonneg V i)) 2
  have hpi2 : 1 ≤ 2 * (Real.pi ^ 2 / 4) := by nlinarith [Real.pi_gt_three]
  have hd := mul_le_mul_of_nonneg_left hpi2 (abs_nonneg ((finrank 𝕜 U : ℝ) - (finrank 𝕜 V : ℝ)))
  linarith

end GrassmannDistBasic

/-! ### Section 2: Triangle inequality across arbitrary dimensions -/

section GrassmannDistTriangle

section GeodesicHelpers

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [FiniteDimensional 𝕜 H]

private lemma exists_geodesic_orthonormal_span {V W : Submodule 𝕜 H} {m : ℕ}
    (hV : finrank 𝕜 V = m) (hW : finrank 𝕜 W = m) :
    ∃ e : ℝ → Fin m → H,
      (∀ t, Orthonormal 𝕜 (e t)) ∧
      Submodule.span 𝕜 (Set.range (e 0)) = V ∧
      Submodule.span 𝕜 (Set.range (e 1)) = W ∧
      ∀ s t : ℝ, ∑ j : Fin m, ‖e s j - e t j‖ ^ 2 ≤ (s - t) ^ 2 * V.grassmannDist W ^ 2 := by
  obtain ⟨v0, w0, hv0, hV_span0, hw0, hW_span0, hinner0⟩ :=
    exists_orthonormal_span_inner_eq_principalCosines V W
  let v : Fin m → H := v0 ∘ finCongr hV.symm
  let w' : Fin m → H := w0 ∘ finCongr hW.symm
  have hv : Orthonormal 𝕜 v := hv0.comp _ (finCongr hV.symm).injective
  have hw' : Orthonormal 𝕜 w' := hw0.comp _ (finCongr hW.symm).injective
  have hV_span : Submodule.span 𝕜 (Set.range v) = V := by
    rw [Set.range_comp, (finCongr hV.symm).range_eq_univ, Set.image_univ, hV_span0]
  have hW_span : Submodule.span 𝕜 (Set.range w') = W := by
    rw [Set.range_comp, (finCongr hW.symm).range_eq_univ, Set.image_univ, hW_span0]
  have hvw_inner : ∀ i j : Fin m,
      ⟪v i, w' j⟫_𝕜 = if i = j then (V.principalCosines W i : 𝕜) else 0 := fun i j ↦ by
    simpa [v, w', Fin.ext_iff] using hinner0 (finCongr hV.symm i) (finCongr hW.symm j)
  let β : Fin m → ℝ := fun j ↦ V.ascendingPrincipalAngle W j
  let r : Fin m → H := fun j ↦ w' j - (Real.cos (β j) : 𝕜) • v j
  have hr_orth : ∀ i j : Fin m, ⟪v i, r j⟫_𝕜 = 0 := fun i j ↦ by
    dsimp [r, β]
    rw [inner_sub_right, inner_smul_right, hvw_inner i j, orthonormal_iff_ite.1 hv i j,
      V.cos_ascendingPrincipalAngle W j]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  have hrr_inner : ∀ i j : Fin m,
      ⟪r i, r j⟫_𝕜 = if i = j then ((Real.sin (β i) ^ 2 : ℝ) : 𝕜) else 0 := fun i j ↦ by
    have hw_eq : ∀ k : Fin m, w' k = (Real.cos (β k) : 𝕜) • v k + r k := fun k ↦ by simp [r]
    have h := orthonormal_iff_ite.1 hw' i j
    rw [hw_eq i, hw_eq j, inner_add_left, inner_add_right, inner_add_right,
      show ⟪(Real.cos (β i) : 𝕜) • v i, r j⟫_𝕜 = 0 by rw [inner_smul_left, hr_orth, mul_zero],
      show ⟪r i, (Real.cos (β j) : 𝕜) • v j⟫_𝕜 = 0 by
        rw [inner_smul_right, ← inner_conj_symm, hr_orth, map_zero, mul_zero],
      add_zero, zero_add, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
      orthonormal_iff_ite.1 hv i j] at h
    rcases eq_or_ne i j with rfl | hij
    · simp only [↓reduceIte, mul_one] at h ⊢
      have hcs : ((Real.cos (β i) ^ 2 : ℝ) : 𝕜) + ((Real.sin (β i) ^ 2 : ℝ) : 𝕜) = 1 := by
        exact_mod_cast Real.cos_sq_add_sin_sq (β i)
      rw [← hcs, sq] at h; push_cast at h ⊢; exact add_left_cancel h
    · simpa [hij] using h
  let n_vec : Fin m → H := fun j ↦ (Real.sin (β j) : 𝕜)⁻¹ • r j
  have hvn_orth : ∀ i j : Fin m, ⟪v i, n_vec j⟫_𝕜 = 0 := fun i j ↦ by
    dsimp [n_vec]; rw [inner_smul_right, hr_orth, mul_zero]
  have hnn_ne : ∀ {i j : Fin m}, i ≠ j → ⟪n_vec i, n_vec j⟫_𝕜 = 0 := fun {i j} hij ↦ by
    dsimp [n_vec]; simp [inner_smul_left, inner_smul_right, hrr_inner i j, hij]
  have hβ_sin_zero : ∀ {j : Fin m}, Real.sin (β j) = 0 → β j = 0 := fun {j} hs ↦ by
    by_contra hne
    exact (Real.sin_pos_of_pos_of_lt_pi
      (lt_of_le_of_ne (V.ascendingPrincipalAngle_nonneg W j) (Ne.symm hne))
      (by linarith [V.ascendingPrincipalAngle_le_pi_div_two W j, Real.pi_pos])).ne' hs
  have hn_norm_sq : ∀ {j : Fin m}, Real.sin (β j) ≠ 0 → ‖n_vec j‖ ^ 2 = 1 := fun {j} hs ↦ by
    have h := hrr_inner j j
    simp only [↓reduceIte, inner_self_eq_norm_sq_to_K] at h
    have hr_sq : ‖r j‖ ^ 2 = Real.sin (β j) ^ 2 := by exact_mod_cast h
    dsimp [n_vec]
    rw [norm_smul, mul_pow, norm_inv, RCLike.norm_ofReal, hr_sq, inv_pow, sq_abs,
      inv_mul_cancel₀ (pow_ne_zero 2 hs)]
  let e : ℝ → Fin m → H := fun t j ↦
    (Real.cos (t * β j) : 𝕜) • v j + (Real.sin (t * β j) : 𝕜) • n_vec j
  have he0 : e 0 = v := by ext j; simp [e]
  have he1 : e 1 = w' := by
    funext j; simp only [e, one_mul]
    by_cases hs : Real.sin (β j) = 0
    · have hβ0 := hβ_sin_zero hs
      have h := hrr_inner j j
      simp only [↓reduceIte, hs, zero_pow two_ne_zero, RCLike.ofReal_zero,
        inner_self_eq_zero] at h
      have hwj : w' j = v j := by simpa [r, hβ0] using sub_eq_zero.1 h
      simp [hβ0, hwj]
    · dsimp [n_vec, r]; rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hs), one_smul]; abel
  have he_ortho : ∀ t : ℝ, Orthonormal 𝕜 (e t) := fun t ↦
    orthonormal_iff_ite.2 fun i j ↦ by
      dsimp only [e]
      rw [inner_add_left, inner_add_right, inner_add_right,
        show ⟪(Real.cos (t * β i) : 𝕜) • v i, (Real.cos (t * β j) : 𝕜) • v j⟫_𝕜 =
          (Real.cos (t * β i) : 𝕜) * ((Real.cos (t * β j) : 𝕜) * ⟪v i, v j⟫_𝕜) by
          rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal],
        show ⟪(Real.cos (t * β i) : 𝕜) • v i, (Real.sin (t * β j) : 𝕜) • n_vec j⟫_𝕜 = 0 by
          rw [inner_smul_left, inner_smul_right, hvn_orth i j, mul_zero, mul_zero],
        show ⟪(Real.sin (t * β i) : 𝕜) • n_vec i, (Real.cos (t * β j) : 𝕜) • v j⟫_𝕜 = 0 by
          rw [inner_smul_left, inner_smul_right, ← inner_conj_symm, hvn_orth j i, map_zero,
            mul_zero, mul_zero],
        show ⟪(Real.sin (t * β i) : 𝕜) • n_vec i, (Real.sin (t * β j) : 𝕜) • n_vec j⟫_𝕜 =
          (Real.sin (t * β i) : 𝕜) * ((Real.sin (t * β j) : 𝕜) * ⟪n_vec i, n_vec j⟫_𝕜) by
          rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal],
        add_zero, zero_add]
      rcases eq_or_ne i j with rfl | hij
      · simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, hv.1 i, one_pow,
          RCLike.ofReal_one, mul_one]
        by_cases hs : Real.sin (β i) = 0
        · simp [hβ_sin_zero hs]
        · have hn1 : ‖n_vec i‖ = 1 := by nlinarith [hn_norm_sq hs, norm_nonneg (n_vec i)]
          rw [hn1, RCLike.ofReal_one, one_pow, mul_one, ← sq, ← sq]
          exact_mod_cast Real.cos_sq_add_sin_sq (t * β i)
      · simp [hij, hv.2 hij, hnn_ne hij]
  have he_diff_sq : ∀ (s t : ℝ) (j : Fin m), ‖e s j - e t j‖ ^ 2 ≤ ((s - t) * β j) ^ 2 :=
    fun s t j ↦ by
      by_cases hs0 : Real.sin (β j) = 0
      · simp [e, hβ_sin_zero hs0]
      · have hdiff : e s j - e t j =
            ((Real.cos (s * β j) - Real.cos (t * β j) : ℝ) : 𝕜) • v j +
              ((Real.sin (s * β j) - Real.sin (t * β j) : ℝ) : 𝕜) • n_vec j := by
          simp only [e]; push_cast; module
        have horth : ⟪((Real.cos (s * β j) - Real.cos (t * β j) : ℝ) : 𝕜) • v j,
            ((Real.sin (s * β j) - Real.sin (t * β j) : ℝ) : 𝕜) • n_vec j⟫_𝕜 = 0 := by
          rw [inner_smul_left, inner_smul_right, hvn_orth j j, mul_zero, mul_zero]
        rw [hdiff, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq,
          norm_smul, norm_smul, mul_pow, mul_pow, hv.1 j, one_pow, hn_norm_sq hs0, mul_one,
          mul_one, RCLike.norm_ofReal, RCLike.norm_ofReal, sq_abs, sq_abs,
          show (Real.cos (s * β j) - Real.cos (t * β j)) ^ 2 +
            (Real.sin (s * β j) - Real.sin (t * β j)) ^ 2 =
            4 * Real.sin ((s - t) * β j / 2) ^ 2 by
              simpa [sub_mul] using cos_sub_sq_add_sin_sub_sq (s * β j) (t * β j)]
        have hsin_sq : Real.sin ((s - t) * β j / 2) ^ 2 ≤ ((s - t) * β j / 2) ^ 2 := by
          simpa only [sq_abs] using
            pow_le_pow_left₀ (abs_nonneg _) (@Real.abs_sin_le_abs ((s - t) * β j / 2)) 2
        linarith [show 4 * ((s - t) * β j / 2) ^ 2 = ((s - t) * β j) ^ 2 by ring]
  refine ⟨e, he_ortho, by rw [he0, hV_span], by rw [he1, hW_span], fun s t ↦ ?_⟩
  calc ∑ j : Fin m, ‖e s j - e t j‖ ^ 2
      ≤ ∑ j : Fin m, ((s - t) * β j) ^ 2 := Finset.sum_le_sum fun j _ ↦ he_diff_sq s t j
    _ = (s - t) ^ 2 * ∑ j : Fin m, β j ^ 2 := by simp_rw [mul_pow]; rw [← Finset.mul_sum]
    _ = (s - t) ^ 2 * V.grassmannDist W ^ 2 := by
        rw [V.sq_grassmannDist W, hV, hW, max_self, ← Fin.sum_univ_eq_sum_range]

private lemma grassmannDist_triangle_of_finrank_eq {U V W : Submodule 𝕜 H} {m : ℕ}
    (hU : finrank 𝕜 U = m) (hV : finrank 𝕜 V = m) (hW : finrank 𝕜 W = m) :
    U.grassmannDist W ≤ U.grassmannDist V + V.grassmannDist W := by
  obtain ⟨e, he_ortho, hY0, hY1, he_sum⟩ := exists_geodesic_orthonormal_span hV hW
  let Y : ℝ → Submodule 𝕜 H := fun t ↦ Submodule.span 𝕜 (Set.range (e t))
  have hY_dim : ∀ t : ℝ, finrank 𝕜 (Y t) = m := fun t ↦ by
    rw [finrank_span_eq_card (he_ortho t).linearIndependent, Fintype.card_fin]
  let F := EuclideanSpace 𝕜 (Fin m)
  let S_map : ℝ → (F →ₗ[𝕜] H) := fun t ↦ (he_ortho t).synthesisMapIsometry.toLinearMap
  let A_cos : ℝ → (F →ₗ[𝕜] H) := fun t ↦ U.starProjection.toLinearMap ∘ₗ S_map t
  let A_sin : ℝ → (F →ₗ[𝕜] H) := fun t ↦ Uᗮ.starProjection.toLinearMap ∘ₗ S_map t
  let φ : ℝ → Fin m → ℝ := fun t i ↦ U.ascendingPrincipalAngle (Y t) i
  have hrng : ∀ t : ℝ, (he_ortho t).synthesisMapIsometry.toContinuousLinearMap.range = Y t :=
    fun t ↦ (he_ortho t).range_synthesisMapIsometry
  have hA_cos_sv : ∀ (t : ℝ) (i : Fin m), (A_cos t).singularValues i = Real.cos (φ t i) :=
    fun t i ↦ by
      have hsv : (Y t).principalCosines U = (A_cos t).singularValues := by
        rw [← hrng t, U.principalCosines_range_eq_singularValues
          (he_ortho t).synthesisMapIsometry.isometry]; rfl
      rw [← hsv, (Y t).principalCosines_comm U, ← U.cos_ascendingPrincipalAngle (Y t) i]
  have hA_sin_sv : ∀ (t : ℝ) (k : Fin m),
      (A_sin t).singularValues k = Real.sin (φ t (Fin.rev k)) := fun t k ↦ by
    have hsv : (Y t).principalSines U = (A_sin t).singularValues := by
      rw [← hrng t, U.principalSines_range_eq_singularValues
        (he_ortho t).synthesisMapIsometry.isometry]; rfl
    have hk_lt : (Fin.rev k : ℕ) < finrank 𝕜 (Y t) := by rw [hY_dim t]; exact (Fin.rev k).2
    have hang := (Y t).ascendingPrincipalAngle_eq_principalAngles_sub U hk_lt
    rw [show finrank 𝕜 (Y t) - 1 - (Fin.rev k : ℕ) = (k : ℕ) by
      rw [hY_dim t, Fin.val_rev]; omega] at hang
    rw [← hsv, ← (Y t).sin_principalAngles U k, ← hang, (Y t).ascendingPrincipalAngle_comm_apply U]
  have hhw : ∀ s t : ℝ, ∑ i : Fin m, 4 * Real.sin ((φ s i - φ t i) / 2) ^ 2 ≤
      (s - t) ^ 2 * V.grassmannDist W ^ 2 := fun s t ↦ by
    have hc := (A_cos s).sum_sq_singularValues_sub_le_sq_frobenius_apply_sub (A_cos t) (k := m)
    have hs := (A_sin s).sum_sq_singularValues_sub_le_sq_frobenius_apply_sub (A_sin t) (k := m)
    simp_rw [hA_cos_sv] at hc; simp_rw [hA_sin_sv] at hs
    have hrev_sum : (∑ k : Fin m, (Real.sin (φ s k.rev) - Real.sin (φ t k.rev)) ^ 2) =
        ∑ i : Fin m, (Real.sin (φ s i) - Real.sin (φ t i)) ^ 2 := by
      simpa only [Fin.revPerm_apply] using
        Equiv.sum_comp Fin.revPerm (fun i ↦ (Real.sin (φ s i) - Real.sin (φ t i)) ^ 2)
    rw [hrev_sum] at hs; let bF := EuclideanSpace.basisFun (Fin m) 𝕜
    have hfrob_sum : TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 F H (A_cos s - A_cos t) ^ 2 +
        TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 F H (A_sin s - A_sin t) ^ 2 =
        ∑ j : Fin m, ‖e s j - e t j‖ ^ 2 := by
      rw [TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply bF,
        TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply bF, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hS_apply : ∀ τ : ℝ, S_map τ (bF j) = e τ j := fun τ ↦ by
        rw [EuclideanSpace.basisFun_apply]; dsimp [S_map]
        convert ((he_ortho τ).synthesisMapIsometry_single j 1).trans (one_smul 𝕜 (e τ j))
      have hcos_j : (A_cos s - A_cos t) (bF j) = U.starProjection (e s j - e t j) := by
        simp [A_cos, hS_apply, map_sub]
      have hsin_j : (A_sin s - A_sin t) (bF j) = Uᗮ.starProjection (e s j - e t j) := by
        simp [A_sin, hS_apply, map_sub]
      rw [hcos_j, hsin_j, ← U.norm_sq_eq_add_norm_sq_starProjection (e s j - e t j)]
    have htrig_sum : ∑ i : Fin m, 4 * Real.sin ((φ s i - φ t i) / 2) ^ 2 =
        ∑ i : Fin m, ((Real.cos (φ s i) - Real.cos (φ t i)) ^ 2 +
          (Real.sin (φ s i) - Real.sin (φ t i)) ^ 2) :=
      Finset.sum_congr rfl fun i _ ↦ (cos_sub_sq_add_sin_sub_sq (φ s i) (φ t i)).symm
    rw [htrig_sum, Finset.sum_add_distrib]; linarith [he_sum s t]
  have hΦ_01 := euclidean_norm_sub_le_of_sin_half_sq_le (V.grassmannDist_nonneg W)
    (fun t i ↦ U.ascendingPrincipalAngle_nonneg (Y t) i)
    (fun t i ↦ U.ascendingPrincipalAngle_le_pi_div_two (Y t) i) hhw
  have hΦ_norm : ∀ (t : ℝ) (Z : Submodule 𝕜 H), Y t = Z → finrank 𝕜 Z = m →
      ‖WithLp.toLp 2 (φ t)‖ = U.grassmannDist Z := fun t Z htZ hZ ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (U.grassmannDist_nonneg Z)).1 ?_
    simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    rw [U.sq_grassmannDist Z, hU, hZ, max_self, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [φ]; rw [htZ]
  have htri : ‖WithLp.toLp 2 (φ 1)‖ ≤
      ‖WithLp.toLp 2 (φ 0)‖ + ‖WithLp.toLp 2 (φ 1) - WithLp.toLp 2 (φ 0)‖ := by
    simpa only [add_sub_cancel] using
      norm_add_le (WithLp.toLp 2 (φ 0)) (WithLp.toLp 2 (φ 1) - WithLp.toLp 2 (φ 0))
  linarith [hΦ_norm 1 W hY1 hW, hΦ_norm 0 V hY0 hV]

end GeodesicHelpers

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- **Isometric preservation of Grassmann distance under equidimensional lifting**: embedding
subspaces `U, V ≤ E` into `finrank 𝕜 E`-dimensional subspaces of `E ⊕₂ 𝕜^(finrank 𝕜 E)` preserves
`grassmannDist` exactly. -/
@[simp, grind =]
theorem grassmannDist_equidimLift (U V : Submodule 𝕜 E) :
    U.equidimLift.grassmannDist V.equidimLift = U.grassmannDist V := by
  have hisom_le : ∀ {X Y : Submodule 𝕜 E}, finrank 𝕜 X ≤ finrank 𝕜 Y →
      X.equidimLift.grassmannDist Y.equidimLift = X.grassmannDist Y := fun {X Y} hXY ↦ by
    let n := finrank 𝕜 E; let k := finrank 𝕜 X; let ℓ := finrank 𝕜 Y
    have hXY' : k ≤ ℓ := hXY; have hℓ_le : ℓ ≤ n := Submodule.finrank_le Y
    refine (sq_eq_sq₀ (X.equidimLift.grassmannDist_nonneg Y.equidimLift)
      (X.grassmannDist_nonneg Y)).1 ?_
    rw [X.equidimLift.sq_grassmannDist Y.equidimLift, X.finrank_equidimLift,
      Y.finrank_equidimLift, max_self]
    let g : ℕ → ℝ := fun x ↦
      if x < n - ℓ then 0 else if x < n - ℓ + k then X.ascendingPrincipalAngle Y (x - (n - ℓ)) ^ 2
      else Real.pi ^ 2 / 4
    have hsum_g : ∑ x ∈ Finset.range n,
        X.equidimLift.ascendingPrincipalAngle Y.equidimLift x ^ 2 = ∑ x ∈ Finset.range n, g x :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [ascendingPrincipalAngle_equidimLift_of_finrank_le hXY (Finset.mem_range.1 hx)]
        dsimp [g, n, k, ℓ]; split_ifs <;> ring
    change ∑ x ∈ Finset.range n,
        X.equidimLift.ascendingPrincipalAngle Y.equidimLift x ^ 2 = X.grassmannDist Y ^ 2
    rw [hsum_g, show n = (n - ℓ + k) + (ℓ - k) by omega, Finset.sum_range_add,
      Finset.sum_range_add]
    have hs1 : ∑ x ∈ Finset.range (n - ℓ), g x = 0 :=
      Finset.sum_eq_zero fun _ hx ↦ by simp [g, Finset.mem_range.1 hx]
    have hs2 : ∑ x ∈ Finset.range k, g (n - ℓ + x) =
        ∑ x ∈ Finset.range (min k ℓ), X.ascendingPrincipalAngle Y x ^ 2 := by
      rw [min_eq_left hXY']; refine Finset.sum_congr rfl fun x hx ↦ ?_
      have := Finset.mem_range.1 hx
      dsimp [g]; split_ifs <;> first | omega | rw [Nat.add_sub_cancel_left]
    have hs3 : ∑ x ∈ Finset.range (ℓ - k), g (n - ℓ + k + x) =
        |(k : ℝ) - (ℓ : ℝ)| * (Real.pi ^ 2 / 4) := by
      have hc : ∀ x ∈ Finset.range (ℓ - k), g (n - ℓ + k + x) = Real.pi ^ 2 / 4 := fun x _ ↦ by
        dsimp [g]; split_ifs <;> first | rfl | omega
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_sub hXY', abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hXY'))]
    rw [hs1, hs2, hs3, X.sq_grassmannDist_eq_add Y]; dsimp [k, ℓ]; ring
  rcases le_total (finrank 𝕜 U) (finrank 𝕜 V) with h | h
  · exact hisom_le h
  · rw [U.equidimLift.grassmannDist_comm V.equidimLift, U.grassmannDist_comm V]; exact hisom_le h

/-- **Triangle inequality for the Grassmann distance across subspaces of arbitrary dimensions**:
for all `U, V, W : Submodule 𝕜 E`, `U.grassmannDist W ≤ U.grassmannDist V + V.grassmannDist W`. -/
theorem grassmannDist_triangle (U V W : Submodule 𝕜 E) :
    U.grassmannDist W ≤ U.grassmannDist V + V.grassmannDist W := by
  rw [← grassmannDist_equidimLift U W, ← grassmannDist_equidimLift U V,
    ← grassmannDist_equidimLift V W]
  exact grassmannDist_triangle_of_finrank_eq U.finrank_equidimLift V.finrank_equidimLift
    W.finrank_equidimLift

end GrassmannDistTriangle

/-! ### Section 3: Intersection and relative orthogonal-complement stability bounds -/

section BoundsAndOrthogonalComplements

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- **Intersection dimension bound**:
`W₁.grassmannDist W₂ ≤ (π / 2) * √(max (dim W₁) (dim W₂) - dim (W₁ ⊓ W₂))`. -/
theorem grassmannDist_le_pi_div_two_mul_sqrt_sub_inf (W₁ W₂ : Submodule 𝕜 E) :
    W₁.grassmannDist W₂ ≤
      (Real.pi / 2) * √((max (finrank 𝕜 W₁) (finrank 𝕜 W₂) : ℝ) -
        (finrank 𝕜 ↥(W₁ ⊓ W₂) : ℝ)) := by
  let q := max (finrank 𝕜 W₁) (finrank 𝕜 W₂); let r := finrank 𝕜 ↥(W₁ ⊓ W₂)
  have hrq : r ≤ q := (Submodule.finrank_mono inf_le_left).trans (le_max_left _ _)
  have hq_cast : (q : ℝ) = max (finrank 𝕜 W₁ : ℝ) (finrank 𝕜 W₂ : ℝ) := Nat.cast_max _ _
  rw [← hq_cast]
  refine (pow_le_pow_iff_left₀ (W₁.grassmannDist_nonneg W₂) (by positivity) two_ne_zero).1 ?_
  rw [W₁.sq_grassmannDist W₂, mul_pow, Real.sq_sqrt (sub_nonneg.2 (Nat.cast_le.2 hrq))]
  conv_lhs =>
    change ∑ i ∈ Finset.range q, W₁.ascendingPrincipalAngle W₂ i ^ 2
    rw [← Nat.add_sub_of_le hrq, Finset.sum_range_add]
  have h0 : ∑ i ∈ Finset.range r, W₁.ascendingPrincipalAngle W₂ i ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [W₁.ascendingPrincipalAngle_eq_zero_of_lt_finrank_inf W₂ (Finset.mem_range.1 hi),
        sq, mul_zero]
  have hle : ∑ x ∈ Finset.range (q - r), W₁.ascendingPrincipalAngle W₂ (r + x) ^ 2 ≤
      ((q : ℝ) - (r : ℝ)) * (Real.pi / 2) ^ 2 := by
    calc ∑ x ∈ Finset.range (q - r), W₁.ascendingPrincipalAngle W₂ (r + x) ^ 2
        ≤ ∑ _x ∈ Finset.range (q - r), (Real.pi / 2) ^ 2 := Finset.sum_le_sum fun _ _ ↦
            pow_le_pow_left₀ (W₁.ascendingPrincipalAngle_nonneg W₂ _)
              (W₁.ascendingPrincipalAngle_le_pi_div_two W₂ _) 2
      _ = ((q : ℝ) - (r : ℝ)) * (Real.pi / 2) ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub hrq]
  change _ ≤ (Real.pi / 2) ^ 2 * ((q : ℝ) - (r : ℝ))
  linarith

/-- When `U ≤ W`, the orthogonal projection onto the relative orthogonal complement `W ⊓ Uᗮ` is
`W.starProjection - U.starProjection`. -/
theorem starProjection_inf_orthogonal_of_le {U W : Submodule 𝕜 E} (h : U ≤ W) :
    (W ⊓ Uᗮ).starProjection = W.starProjection - U.starProjection := by
  ext x; rw [sub_apply]
  have hmem : W.starProjection x - U.starProjection x ∈ W ⊓ Uᗮ := by
    refine ⟨W.sub_mem (W.starProjection_apply_mem x) (h (U.starProjection_apply_mem x)),
      (U.mem_orthogonal _).2 fun u hu ↦ ?_⟩
    rw [inner_sub_right, ← W.inner_starProjection_left_eq_right,
      ← U.inner_starProjection_left_eq_right,
      W.starProjection_eq_self_iff.2 (h hu), U.starProjection_eq_self_iff.2 hu, sub_self]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun y hy ↦ ?_
  have hsplit : x - (W.starProjection x - U.starProjection x) =
      (x - W.starProjection x) + U.starProjection x := by abel
  rw [hsplit, inner_add_left,
    inner_left_of_mem_orthogonal hy.1 (W.sub_starProjection_mem_orthogonal x),
    (U.mem_orthogonal y).1 hy.2 _ (U.starProjection_apply_mem x), zero_add]

/-- **General relative orthogonal-complement Grassmann stability** across arbitrary dimensions:
for `U ≤ W` and `U' ≤ W'`,
`(W ⊓ Uᗮ).grassmannDist (W' ⊓ U'ᗮ) ≤ (π * √2 / 2) * (W.grassmannDist W' + U.grassmannDist U')`. -/
theorem grassmannDist_inf_orthogonal_le {U W U' W' : Submodule 𝕜 E}
    (hUW : U ≤ W) (hU'W' : U' ≤ W') :
    (W ⊓ Uᗮ).grassmannDist (W' ⊓ U'ᗮ) ≤
      (Real.pi * √2 / 2) * (W.grassmannDist W' + U.grassmannDist U') := by
  let P := W ⊓ Uᗮ; let P' := W' ⊓ U'ᗮ
  let frob := TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜 E E
  let dP : E →ₗ[𝕜] E := (P.starProjection - P'.starProjection : E →L[𝕜] E)
  let dW : E →ₗ[𝕜] E := (W.starProjection - W'.starProjection : E →L[𝕜] E)
  let dU : E →ₗ[𝕜] E := (U.starProjection - U'.starProjection : E →L[𝕜] E)
  have hproj : dP = dW - dU := by
    ext x; simp only [dP, dW, dU, P, P', starProjection_inf_orthogonal_of_le hUW,
      starProjection_inf_orthogonal_of_le hU'W', LinearMap.sub_apply, ContinuousLinearMap.coe_coe,
      sub_apply]; abel
  have hfrob_tri : frob dP ≤ frob dW + frob dU := hproj ▸ map_sub_le_add frob dW dU
  calc P.grassmannDist P'
      ≤ (Real.pi / 2) * frob dP := P.grassmannDist_le_pi_div_two_mul_frobenius P'
    _ ≤ (Real.pi / 2) * (frob dW + frob dU) := mul_le_mul_of_nonneg_left hfrob_tri (by positivity)
    _ ≤ (Real.pi / 2) * (√2 * W.grassmannDist W' + √2 * U.grassmannDist U') := by
        gcongr; exacts [W.frobenius_starProjection_sub_le W', U.frobenius_starProjection_sub_le U']
    _ = (Real.pi * √2 / 2) * (W.grassmannDist W' + U.grassmannDist U') := by ring

/-- Outer-constant form of `grassmannDist_inf_orthogonal_le` with constant `π ^ 2 / 4`. -/
theorem grassmannDist_inf_orthogonal_le_pi_sq_div_four {U W U' W' : Submodule 𝕜 E}
    (hUW : U ≤ W) (hU'W' : U' ≤ W') :
    (W ⊓ Uᗮ).grassmannDist (W' ⊓ U'ᗮ) ≤
      (Real.pi ^ 2 / 4) * (W.grassmannDist W' + U.grassmannDist U') := by
  have hsqrt_le : √2 / 2 ≤ Real.pi / 4 := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [div_pow, Real.sq_sqrt (by positivity)]; nlinarith [Real.pi_gt_three]
  have hconst : Real.pi * √2 / 2 ≤ Real.pi ^ 2 / 4 := by
    linarith [mul_le_mul_of_nonneg_left hsqrt_le Real.pi_pos.le,
      show Real.pi * (√2 / 2) = Real.pi * √2 / 2 by ring,
      show Real.pi * (Real.pi / 4) = Real.pi ^ 2 / 4 by ring]
  exact (grassmannDist_inf_orthogonal_le hUW hU'W').trans (mul_le_mul_of_nonneg_right hconst
    (add_nonneg (W.grassmannDist_nonneg W') (U.grassmannDist_nonneg U')))

/-- **Codimension-one relative orthogonal-complement principal-angle bound**: for subspaces
`U ≤ W` and `U' ≤ W'` with `dim W = dim W'`, `dim U + 1 = dim W`, and `dim U' + 1 = dim W'`, the
one-dimensional relative orthogonal complements `P = W ⊓ Uᗮ` and `P' = W' ⊓ U'ᗮ` satisfy
`P.ascendingPrincipalAngle P' 0 ^ 2 ≤`
`(π ^ 2 / 4) * (W.maxPrincipalAngle W' ^ 2 + ∑_{i < dim U} θᵢ(U, U')²)`. -/
theorem ascendingPrincipalAngle_inf_orthogonal_codim_one_sq_le {U W U' W' : Submodule 𝕜 E}
    (hWW' : finrank 𝕜 W = finrank 𝕜 W') (hUW : U ≤ W) (hU'W' : U' ≤ W')
    (hU : finrank 𝕜 U + 1 = finrank 𝕜 W) (hU' : finrank 𝕜 U' + 1 = finrank 𝕜 W') :
    (W ⊓ Uᗮ).ascendingPrincipalAngle (W' ⊓ U'ᗮ) 0 ^ 2 ≤
      (Real.pi ^ 2 / 4) * (W.maxPrincipalAngle W' ^ 2 +
        ∑ i ∈ Finset.range (finrank 𝕜 U), U.ascendingPrincipalAngle U' i ^ 2) := by
  let P := W ⊓ Uᗮ; let P' := W' ⊓ U'ᗮ
  have hUU' : finrank 𝕜 U = finrank 𝕜 U' := by omega
  have hP_dim : finrank 𝕜 P = 1 := by rw [finrank_inf_orthogonal_of_le hUW]; omega
  have hP'_dim : finrank 𝕜 P' = 1 := by rw [finrank_inf_orthogonal_of_le hU'W']; omega
  let p0 : P := stdOrthonormalBasis 𝕜 P ⟨0, by omega⟩
  let p'0 : P' := stdOrthonormalBasis 𝕜 P' ⟨0, by omega⟩
  let p : E := p0; let p' : E := p'0
  have hp_norm : ‖p‖ = 1 := (stdOrthonormalBasis 𝕜 P).norm_eq_one _
  have hp'_norm : ‖p'‖ = 1 := (stdOrthonormalBasis 𝕜 P').norm_eq_one _
  have hp_ne : p ≠ 0 := norm_ne_zero_iff.1 (by simp [hp_norm])
  have hp'_ne : p' ≠ 0 := norm_ne_zero_iff.1 (by simp [hp'_norm])
  have hP_span : (𝕜 ∙ p) = P := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem p P).2 p0.2)
    (by rw [finrank_span_singleton hp_ne, hP_dim])
  have hP'_span : (𝕜 ∙ p') = P' := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem p' P').2 p'0.2)
    (by rw [finrank_span_singleton hp'_ne, hP'_dim])
  have hcos_PP' : P.principalCosines P' 0 = ‖⟪p, p'⟫_𝕜‖ := by
    rw [← hP_span, ← hP'_span, Submodule.principalCosines_span_singleton hp_norm hp'_norm,
      Finsupp.single_eq_same]
  obtain ⟨hu'_ortho, hu'_span⟩ :=
    orthonormal_and_span_of_orthonormalBasis U' (stdOrthonormalBasis 𝕜 U')
  let u' : Fin (finrank 𝕜 U') → E := fun j ↦ (stdOrthonormalBasis 𝕜 U' j : E)
  let w' : Option (Fin (finrank 𝕜 U')) → E := fun o ↦ Option.elim o p' u'
  have hup' : ∀ j : Fin (finrank 𝕜 U'), ⟪u' j, p'⟫_𝕜 = 0 := fun j ↦
    (U'.mem_orthogonal p').1 p'0.2.2 (u' j) (stdOrthonormalBasis 𝕜 U' j).2
  have hw'_ortho : Orthonormal 𝕜 w' := orthonormal_iff_ite.2 fun a b ↦ by
    cases a <;> cases b
    · simp [w', hp'_norm, inner_self_eq_norm_sq_to_K]
    · simp only [w', Option.elim_none, Option.elim_some, reduceCtorEq, ↓reduceIte]
      rw [← inner_conj_symm, hup', map_zero]
    · simp only [w', Option.elim_some, Option.elim_none, reduceCtorEq, ↓reduceIte]
      exact hup' _
    · simp [w', u', orthonormal_iff_ite.1 hu'_ortho _ _]
  have hw'_span : Submodule.span 𝕜 (Set.range w') = W' := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨o, rfl⟩; cases o
      · exact p'0.2.1
      · exact hU'W' (stdOrthonormalBasis 𝕜 U' _).2
    · rw [finrank_span_eq_card hw'_ortho.linearIndependent, Fintype.card_option, Fintype.card_fin]
      omega
  have hparseval : ‖W'.starProjection p‖ ^ 2 =
      ‖⟪p, p'⟫_𝕜‖ ^ 2 + ∑ j : Fin (finrank 𝕜 U'), ‖⟪u' j, p⟫_𝕜‖ ^ 2 := by
    rw [hw'_ortho.norm_starProjection_sq_eq_sum hw'_span p, Fintype.sum_option]
    dsimp [w']; rw [norm_inner_symm p' p]
  have hpyth_W' : 1 - ‖⟪p, p'⟫_𝕜‖ ^ 2 =
      ‖W'ᗮ.starProjection p‖ ^ 2 + ∑ j : Fin (finrank 𝕜 U'), ‖⟪u' j, p⟫_𝕜‖ ^ 2 := by
    have hp1 : ‖p‖ ^ 2 = 1 := by rw [hp_norm, one_pow]
    linarith [W'.norm_sq_eq_add_norm_sq_starProjection p]
  have hterm1 : ‖W'ᗮ.starProjection p‖ ^ 2 ≤ W.maxPrincipalAngle W' ^ 2 := by
    have hgap := (W.directedProjectionGap_le_iff W' (W.directedProjectionGap_nonneg W')).1
      le_rfl p p0.2.1
    rw [hp_norm, mul_one, ← W.projectionGap_eq_directedProjectionGap_of_finrank_eq W' hWW',
      ← W.sin_maxPrincipalAngle W'] at hgap
    exact pow_le_pow_left₀ (norm_nonneg _)
      (hgap.trans (W.sin_maxPrincipalAngle_le_maxPrincipalAngle W')) 2
  have hterm2 : ∑ j : Fin (finrank 𝕜 U'), ‖⟪u' j, p⟫_𝕜‖ ^ 2 ≤
      ∑ i ∈ Finset.range (finrank 𝕜 U), U.ascendingPrincipalAngle U' i ^ 2 := by
    have hproj_le : ∀ j : Fin (finrank 𝕜 U'),
        ‖⟪u' j, p⟫_𝕜‖ ^ 2 ≤ ‖Uᗮ.starProjection (u' j)‖ ^ 2 := fun j ↦ by
      have hp_proj : Uᗮ.starProjection p = p := Uᗮ.starProjection_eq_self_iff.2 p0.2.2
      have hin : ⟪u' j, p⟫_𝕜 = ⟪Uᗮ.starProjection (u' j), p⟫_𝕜 := by
        rw [Uᗮ.inner_starProjection_left_eq_right, hp_proj]
      have hcs := norm_inner_le_norm (𝕜 := 𝕜) (Uᗮ.starProjection (u' j)) p
      rw [← hin, hp_norm, mul_one] at hcs
      exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
    have hsum_U' : ∑ j : Fin (finrank 𝕜 U'), ‖Uᗮ.starProjection (u' j)‖ ^ 2 =
        ∑ i ∈ Finset.range (finrank 𝕜 U), Real.sin (U.ascendingPrincipalAngle U' i) ^ 2 := by
      rw [← U'.sq_sinThetaFrobenius_eq_sum_projection_of_orthonormal U hu'_ortho hu'_span,
        ← U.sinThetaFrobenius_comm U' hUU', U.sq_sinThetaFrobenius U',
        Finsupp.sum_of_support_subset _ (fun i hi ↦ Finset.mem_range.2 (by
          by_contra h
          exact Finsupp.mem_support_iff.1 hi (U.principalSines_of_finrank_le U' (not_lt.1 h))))
          (fun _ s ↦ s ^ 2) (by simp)]
      have h1 : ∑ i ∈ Finset.range (finrank 𝕜 U), U.principalSines U' i ^ 2 =
          ∑ i ∈ Finset.range (finrank 𝕜 U),
            Real.sin (U.ascendingPrincipalAngle U' (finrank 𝕜 U - 1 - i)) ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hpyth := U.principalSines_sq_add_principalCosines_sub_sq U' (Finset.mem_range.1 hi)
          have hcs := Real.sin_sq_add_cos_sq (U.ascendingPrincipalAngle U' (finrank 𝕜 U - 1 - i))
          rw [U.cos_ascendingPrincipalAngle U'] at hcs; linarith
      rw [h1, Finset.sum_range_reflect
        (fun k ↦ Real.sin (U.ascendingPrincipalAngle U' k) ^ 2) (finrank 𝕜 U)]
    exact (Finset.sum_le_sum fun j _ ↦ hproj_le j).trans_eq hsum_U' |>.trans
      (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (U.sin_ascendingPrincipalAngle_nonneg U' i)
        (Real.sin_le (U.ascendingPrincipalAngle_nonneg U' i)) 2)
  have hsin_PP' : Real.sin (P.ascendingPrincipalAngle P' 0) ^ 2 = 1 - ‖⟪p, p'⟫_𝕜‖ ^ 2 := by
    have hcs := Real.sin_sq_add_cos_sq (P.ascendingPrincipalAngle P' 0)
    rw [P.cos_ascendingPrincipalAngle P' 0, hcos_PP'] at hcs; linarith
  have hang_sq := sq_le_pi_sq_div_four_mul_sin_sq (P.ascendingPrincipalAngle_nonneg P' 0)
    (P.ascendingPrincipalAngle_le_pi_div_two P' 0)
  rw [hsin_PP', hpyth_W'] at hang_sq; nlinarith [Real.pi_pos]

/-- **Codimension-one relative orthogonal-complement Grassmann bound**: under the hypotheses of
`ascendingPrincipalAngle_inf_orthogonal_codim_one_sq_le`, `(W ⊓ Uᗮ).grassmannDist (W' ⊓ U'ᗮ) ^ 2`
is at most `(π ^ 2 / 4) * (W.maxPrincipalAngle W' ^ 2 + U.grassmannDist U' ^ 2)`. -/
theorem grassmannDist_inf_orthogonal_codim_one_sq_le {U W U' W' : Submodule 𝕜 E}
    (hWW' : finrank 𝕜 W = finrank 𝕜 W') (hUW : U ≤ W) (hU'W' : U' ≤ W')
    (hU : finrank 𝕜 U + 1 = finrank 𝕜 W) (hU' : finrank 𝕜 U' + 1 = finrank 𝕜 W') :
    (W ⊓ Uᗮ).grassmannDist (W' ⊓ U'ᗮ) ^ 2 ≤
      (Real.pi ^ 2 / 4) * (W.maxPrincipalAngle W' ^ 2 + U.grassmannDist U' ^ 2) := by
  have hUU' : finrank 𝕜 U = finrank 𝕜 U' := by omega
  have hP_dim : finrank 𝕜 ↥(W ⊓ Uᗮ) = 1 := by rw [finrank_inf_orthogonal_of_le hUW]; omega
  have hP'_dim : finrank 𝕜 ↥(W' ⊓ U'ᗮ) = 1 := by rw [finrank_inf_orthogonal_of_le hU'W']; omega
  rw [(W ⊓ Uᗮ).sq_grassmannDist (W' ⊓ U'ᗮ), hP_dim, hP'_dim, max_self, Finset.sum_range_one,
    U.sq_grassmannDist U', ← hUU', max_self]
  exact ascendingPrincipalAngle_inf_orthogonal_codim_one_sq_le hWW' hUW hU'W' hU hU'

end BoundsAndOrthogonalComplements

/-! ### Section 4: Concrete three-dimensional witnesses -/

section Witnesses

variable (𝕜 : Type*) [RCLike 𝕜]

/-- **Three-dimensional line-in-plane witness**: in `EuclideanSpace 𝕜 (Fin 3)`, the coordinate line
`L = span {e₀}` inside the coordinate plane `P = span {e₀, e₁}` satisfies
`θ₀(L, P) = 0`, `θ₁(L, P) = π / 2`, and `L.grassmannDist P = π / 2`. -/
theorem grassmannDist_finThree_plane_line_witness :
    let e₀ : EuclideanSpace 𝕜 (Fin 3) := EuclideanSpace.single 0 (1 : 𝕜)
    let e₁ : EuclideanSpace 𝕜 (Fin 3) := EuclideanSpace.single 1 (1 : 𝕜)
    let L := Submodule.span 𝕜 {e₀}
    let P := Submodule.span 𝕜 {e₀, e₁}
    L.ascendingPrincipalAngle P 0 = 0 ∧
      L.ascendingPrincipalAngle P 1 = Real.pi / 2 ∧
      L.grassmannDist P = Real.pi / 2 := by
  intro e₀ e₁ L P
  have hLP : L ≤ P := Submodule.span_mono (Set.singleton_subset_iff.2 (by simp))
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have hn : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
    rw [h0, norm_zero] at hn; exact zero_ne_one hn
  have hdimL : finrank 𝕜 L = 1 := finrank_span_singleton he₀_ne
  let uP : Fin 2 → EuclideanSpace 𝕜 (Fin 3) := ![e₀, e₁]
  have huP_ortho : Orthonormal 𝕜 uP := orthonormal_iff_ite.2 fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [uP, e₀, e₁, EuclideanSpace.inner_single_left]
  have huP_span : Submodule.span 𝕜 (Set.range uP) = P := by
    dsimp [uP, P]; congr 1; ext x; simp [or_comm]
  have hdimP : finrank 𝕜 P = 2 := by
    rw [← huP_span, finrank_span_eq_card huP_ortho.linearIndependent, Fintype.card_fin]
  have hinf : finrank 𝕜 ↥(L ⊓ P) = 1 := by rw [inf_eq_left.2 hLP, hdimL]
  refine ⟨L.ascendingPrincipalAngle_eq_zero_of_lt_finrank_inf P (by omega),
    L.ascendingPrincipalAngle_of_min_le P (by omega), ?_⟩
  rw [L.grassmannDist_of_le hLP, hdimP, hdimL]; norm_num

/-- **Three-dimensional two-planes witness**: in `EuclideanSpace 𝕜 (Fin 3)`, the planes
`P₁ = span {e₀, e₁}` and `P₂ = span {e₀, e₁ + e₂}` meet along `𝕜 ∙ e₀` at dihedral angle `π / 4`,
with `θ₀(P₁, P₂) = 0`, `θ₁(P₁, P₂) = π / 4`, and `P₁.grassmannDist P₂ = π / 4`. -/
theorem grassmannDist_finThree_two_planes_pi_div_four_witness :
    let e₀ : EuclideanSpace 𝕜 (Fin 3) := EuclideanSpace.single 0 (1 : 𝕜)
    let e₁ : EuclideanSpace 𝕜 (Fin 3) := EuclideanSpace.single 1 (1 : 𝕜)
    let e₂ : EuclideanSpace 𝕜 (Fin 3) := EuclideanSpace.single 2 (1 : 𝕜)
    let P₁ := Submodule.span 𝕜 {e₀, e₁}
    let P₂ := Submodule.span 𝕜 {e₀, e₁ + e₂}
    P₁.ascendingPrincipalAngle P₂ 0 = 0 ∧
      P₁.ascendingPrincipalAngle P₂ 1 = Real.pi / 4 ∧
      P₁.grassmannDist P₂ = Real.pi / 4 := by
  intro e₀ e₁ e₂ P₁ P₂
  let c : ℝ := (√2)⁻¹
  let u₁ : Fin 2 → EuclideanSpace 𝕜 (Fin 3) := ![e₀, e₁]
  let u₂ : Fin 2 → EuclideanSpace 𝕜 (Fin 3) := ![e₀, (c : 𝕜) • (e₁ + e₂)]
  have hc_sq : c ^ 2 = 1 / 2 := by dsimp [c]; rw [inv_pow, Real.sq_sqrt (by positivity)]; ring
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_ne : (c : 𝕜) ≠ 0 := by exact_mod_cast hc_pos.ne'
  have hu₁_ortho : Orthonormal 𝕜 u₁ := orthonormal_iff_ite.2 fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [u₁, e₀, e₁, EuclideanSpace.inner_single_left]
  have hu₂_ortho : Orthonormal 𝕜 u₂ := orthonormal_iff_ite.2 fun i j ↦ by
    fin_cases i <;> fin_cases j
    · simp [u₂, e₀]
    · simp [u₂, e₀, e₁, e₂, inner_add_right, EuclideanSpace.inner_single_left]
    · simp [u₂, e₀, e₁, e₂, inner_add_left, EuclideanSpace.inner_single_right]
    · change ⟪(c : 𝕜) • (e₁ + e₂), (c : 𝕜) • (e₁ + e₂)⟫_𝕜 = 1
      rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal]
      have h12 : ⟪e₁ + e₂, e₁ + e₂⟫_𝕜 = (2 : 𝕜) := by
        rw [inner_add_left, inner_add_right, inner_add_right]
        simp [e₁, e₂, EuclideanSpace.inner_single_left, one_add_one_eq_two]
      rw [h12]
      have hcalc : (c : ℝ) * ((c : ℝ) * 2) = 1 := by nlinarith [hc_sq]
      exact_mod_cast hcalc
  have hu₁_span : Submodule.span 𝕜 (Set.range u₁) = P₁ := by
    dsimp [u₁, P₁]; congr 1; ext x; simp [or_comm]
  have hu₂_span : Submodule.span 𝕜 (Set.range u₂) = P₂ := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨i, rfl⟩; fin_cases i
      · exact Submodule.subset_span (by simp [u₂])
      · exact P₂.smul_mem _ (Submodule.subset_span (by simp))
    · rintro x (rfl | rfl)
      · exact Submodule.subset_span ⟨0, rfl⟩
      · have hmem : (c : 𝕜) • (e₁ + e₂) ∈ Submodule.span 𝕜 (Set.range u₂) :=
          Submodule.subset_span ⟨1, rfl⟩
        have hinv : (c : 𝕜)⁻¹ • ((c : 𝕜) • (e₁ + e₂)) = e₁ + e₂ := by
          rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
        exact hinv ▸ (Submodule.span 𝕜 (Set.range u₂)).smul_mem (c : 𝕜)⁻¹ hmem
  let d : Fin 2 → ℝ := ![1, c]
  have hd_nonneg : ∀ i : Fin 2, 0 ≤ d i := fun i ↦ by fin_cases i <;> simp [d, hc_pos.le]
  have hd_anti : Antitone d := fun i j hij ↦ by
    have hc_le : c ≤ 1 := by nlinarith [hc_sq, hc_pos]
    fin_cases i <;> fin_cases j <;> simp [d, hc_le] at hij ⊢
  have hinner : ∀ i j : Fin 2, ⟪u₁ i, u₂ j⟫_𝕜 = if i = j then (d i : 𝕜) else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [u₁, u₂, d, e₀, e₁, e₂, inner_add_right, EuclideanSpace.inner_single_left,
        RCLike.real_smul_eq_coe_mul]
  have hang0 : P₁.ascendingPrincipalAngle P₂ 0 = 0 := by
    simpa [d, Real.arccos_one] using
      ascendingPrincipalAngle_eq_arccos_of_biorthogonal hu₁_ortho hu₁_span hu₂_ortho hu₂_span
        hd_nonneg hd_anti hinner 0
  have hc_eq_cos : c = Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]; dsimp [c]
    have h2 : (√2 : ℝ) ≠ 0 := by positivity
    field_simp [h2]; exact (Real.sq_sqrt (by positivity)).symm
  have hang1 : P₁.ascendingPrincipalAngle P₂ 1 = Real.pi / 4 := by
    have h1 := ascendingPrincipalAngle_eq_arccos_of_biorthogonal hu₁_ortho hu₁_span hu₂_ortho
      hu₂_span hd_nonneg hd_anti hinner 1
    change P₁.ascendingPrincipalAngle P₂ 1 = Real.arccos (d 1) at h1
    rw [h1, show d 1 = Real.cos (Real.pi / 4) from hc_eq_cos,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hdim1 : finrank 𝕜 P₁ = 2 := by
    rw [← hu₁_span, finrank_span_eq_card hu₁_ortho.linearIndependent, Fintype.card_fin]
  have hdim2 : finrank 𝕜 P₂ = 2 := by
    rw [← hu₂_span, finrank_span_eq_card hu₂_ortho.linearIndependent, Fintype.card_fin]
  refine ⟨hang0, hang1, ?_⟩
  rw [P₁.grassmannDist_eq_sqrt_sum_range_max P₂, hdim1, hdim2, max_self,
    Finset.sum_range_succ, Finset.sum_range_one, hang0, hang1]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  exact Real.sqrt_sq (by positivity)

end Witnesses

end Submodule
