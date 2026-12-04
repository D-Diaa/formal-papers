module

public import PaperLib.Geometry.Discrete.PolynomialPartitionCore.RuledSurfaceLines

import PaperLib.Geometry.Discrete.PolynomialPartitionCore.SurfaceLineBezout
import PaperLib.Geometry.Discrete.PolynomialPartitionCore.SurfaceIncidenceDecomposition
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Large-k and Small-k Polynomial-Partitioning Regimes for 3D Line Incidences

Proves the two inductive polynomial-partitioning steps used in the Guth–Katz 3D line-incidence
bound under standard Lean axioms:
1. `regime_large_k_incidence_step`: point polynomial partitioning for large `k`.
2. `regime_small_k_incidence_step`: line polynomial partitioning for bounded `k < K₀`.
-/

public section

namespace PaperLib.PlanarIncidence.PolynomialPartitionCore

open Finset Filter Set
open _root_.MvPolynomial (eval totalDegree pderiv)

private abbrev STHyp (C_ST : ℝ) : Prop :=
  ∀ (H : AffineSubspace ℝ (Fin 3 → ℝ)), Module.finrank ℝ H.direction = 2 →
    ∀ (L_H : Finset (AffineSubspace ℝ (Fin 3 → ℝ))),
      (∀ ℓ ∈ L_H, Module.finrank ℝ ℓ.direction = 1 ∧ ℓ ≤ H) →
      ∀ k : ℕ, 2 ≤ k →
        (richPointCount L_H k : ℝ) ≤
          C_ST * ((L_H.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + (L_H.card : ℝ) / (k : ℝ))

private abbrev DRHyp (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))) (M : ℕ) : Prop :=
  ∀ (Q : MvPolynomial (Fin 3) ℝ), Irreducible Q → Q.totalDegree = 2 →
    (¬ ∃ v : Fin 3 → ℝ, v ≠ 0 ∧
      ∀ ℓ ∈ linesInZeroLocus Q, ℓ.direction = Submodule.span ℝ {v}) →
    (∃ ℱ₁ ℱ₂ : Set (AffineSubspace ℝ (Fin 3 → ℝ)),
      (∀ ℓ ∈ linesInZeroLocus Q, ℓ ∈ ℱ₁ ∨ ℓ ∈ ℱ₂) ∧
      (∀ ℓ ∈ ℱ₁, Module.finrank ℝ ℓ.direction = 1) ∧
      (∀ ℓ ∈ ℱ₂, Module.finrank ℝ ℓ.direction = 1) ∧
      (∀ ℓ₁ ∈ ℱ₁, ∀ ℓ₂ ∈ ℱ₁, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂) ∧
      (∀ ℓ₁ ∈ ℱ₂, ∀ ℓ₂ ∈ ℱ₂, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂)) →
    ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
      (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | eval y Q = 0}],
    (L.filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
      (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | eval y Q = 0}).card ≤ M

/-! ### 1. Large-`k` Regime via Point Partitioning -/

private lemma large_k_bad_sub_bound {C_main : ℝ} (hC_pos : 0 < C_main)
    {L L_bad : Finset (AffineSubspace ℝ (Fin 3 → ℝ))} (hsub : L_bad ⊆ L)
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1)
    {M k k₁ : ℕ} (hk_pos : (0 : ℝ) < (k : ℝ)) (hk₁ : 2 ≤ k₁) (hk_3 : k ≤ 3 * k₁)
    (hbad_r : (L_bad.card : ℝ) ≤ (1 / 64 : ℝ) * (L.card : ℝ))
    {S_bad : Finset (Fin 3 → ℝ)} (hS_bad : ∀ x ∈ S_bad, k₁ ≤ lineDegree L_bad x)
    (hih : (richPointCount L_bad k₁ : ℝ) ≤
      C_main * ((L_bad.card : ℝ) * Real.sqrt (L_bad.card : ℝ) / (k₁ : ℝ) ^ 2 +
        (M : ℝ) * (L_bad.card : ℝ) / (k₁ : ℝ) ^ 2 + (L_bad.card : ℝ) / (k₁ : ℝ))) :
    (S_bad.card : ℝ) ≤
      (1 / 6 : ℝ) * C_main * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2 +
        (M : ℝ) * (L.card : ℝ) / (k : ℝ) ^ 2 + (L.card : ℝ) / (k : ℝ)) := by
  classical
  have hsub_rich : S_bad.card ≤ richPointCount L_bad k₁ := by
    rw [richPointCount_def]
    exact Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr
      ⟨(mem_intersectionPoints_iff fun ℓ hℓ ↦ hL ℓ (hsub hℓ)).mpr
        (hk₁.trans (hS_bad x hx)), hk₁, hS_bad x hx⟩
  have hsqrt_bad : Real.sqrt (L_bad.card : ℝ) ≤ (1 / 8 : ℝ) * Real.sqrt (L.card : ℝ) := by
    calc Real.sqrt (L_bad.card : ℝ) ≤ Real.sqrt ((1 / 64 : ℝ) * (L.card : ℝ)) :=
          Real.sqrt_le_sqrt hbad_r
      _ = Real.sqrt ((1 / 8 : ℝ) ^ 2 * (L.card : ℝ)) := by norm_num
      _ = (1 / 8 : ℝ) * Real.sqrt (L.card : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast (by omega : 0 < k₁)
  have hk₁_r : (k : ℝ) ≤ 3 * (k₁ : ℝ) := by exact_mod_cast hk_3
  have hk₁_inv : 1 / (k₁ : ℝ) ≤ 3 / (k : ℝ) := (div_le_div_iff₀ hk₁_pos hk_pos).mpr (by linarith)
  have hk₁_sq : 1 / (k₁ : ℝ) ^ 2 ≤ 9 / (k : ℝ) ^ 2 := by
    calc 1 / (k₁ : ℝ) ^ 2 = (1 / (k₁ : ℝ)) ^ 2 := by ring
      _ ≤ (3 / (k : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hk₁_inv 2
      _ = 9 / (k : ℝ) ^ 2 := by ring
  have hterm1 : (L_bad.card : ℝ) * Real.sqrt (L_bad.card : ℝ) / (k₁ : ℝ) ^ 2 ≤
      (1 / 6 : ℝ) * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2) := by
    have hnn : 0 ≤ (L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2 := by positivity
    calc (L_bad.card : ℝ) * Real.sqrt (L_bad.card : ℝ) / (k₁ : ℝ) ^ 2
        = (L_bad.card : ℝ) * Real.sqrt (L_bad.card : ℝ) * (1 / (k₁ : ℝ) ^ 2) := by ring
      _ ≤ ((1 / 64 : ℝ) * (L.card : ℝ)) * ((1 / 8 : ℝ) * Real.sqrt (L.card : ℝ)) *
            (9 / (k : ℝ) ^ 2) := by gcongr
      _ = (9 / 512 : ℝ) * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2) := by ring
      _ ≤ (1 / 6 : ℝ) * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2) := by linarith
  have hterm2 : (M : ℝ) * (L_bad.card : ℝ) / (k₁ : ℝ) ^ 2 ≤
      (1 / 6 : ℝ) * ((M : ℝ) * (L.card : ℝ) / (k : ℝ) ^ 2) := by
    have hnn : 0 ≤ (M : ℝ) * (L.card : ℝ) / (k : ℝ) ^ 2 := by positivity
    calc (M : ℝ) * (L_bad.card : ℝ) / (k₁ : ℝ) ^ 2
        = (M : ℝ) * (L_bad.card : ℝ) * (1 / (k₁ : ℝ) ^ 2) := by ring
      _ ≤ (M : ℝ) * ((1 / 64 : ℝ) * (L.card : ℝ)) * (9 / (k : ℝ) ^ 2) := by gcongr
      _ = (9 / 64 : ℝ) * ((M : ℝ) * (L.card : ℝ) / (k : ℝ) ^ 2) := by ring
      _ ≤ (1 / 6 : ℝ) * ((M : ℝ) * (L.card : ℝ) / (k : ℝ) ^ 2) := by linarith
  have hterm3 : (L_bad.card : ℝ) / (k₁ : ℝ) ≤ (1 / 6 : ℝ) * ((L.card : ℝ) / (k : ℝ)) := by
    have hnn : 0 ≤ (L.card : ℝ) / (k : ℝ) := by positivity
    calc (L_bad.card : ℝ) / (k₁ : ℝ) = (L_bad.card : ℝ) * (1 / (k₁ : ℝ)) := by ring
      _ ≤ ((1 / 64 : ℝ) * (L.card : ℝ)) * (3 / (k : ℝ)) := by gcongr
      _ = (3 / 64 : ℝ) * ((L.card : ℝ) / (k : ℝ)) := by ring
      _ ≤ (1 / 6 : ℝ) * ((L.card : ℝ) / (k : ℝ)) := by linarith
  calc (S_bad.card : ℝ) ≤ (richPointCount L_bad k₁ : ℝ) := by exact_mod_cast hsub_rich
    _ ≤ C_main * ((L_bad.card : ℝ) * Real.sqrt (L_bad.card : ℝ) / (k₁ : ℝ) ^ 2 +
          (M : ℝ) * (L_bad.card : ℝ) / (k₁ : ℝ) ^ 2 + (L_bad.card : ℝ) / (k₁ : ℝ)) := hih
    _ ≤ C_main * ((1 / 6 : ℝ) * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2 +
          (M : ℝ) * (L.card : ℝ) / (k : ℝ) ^ 2 + (L.card : ℝ) / (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) hC_pos.le
    _ = (1 / 6 : ℝ) * C_main * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2 +
          (M : ℝ) * (L.card : ℝ) / (k : ℝ) ^ 2 + (L.card : ℝ) / (k : ℝ)) := by ring

private lemma large_k_line_trans_bound {C₁_pt : ℝ}
    {L L' : Finset (AffineSubspace ℝ (Fin 3 → ℝ))} (hL'_sub : L' ⊆ L)
    {D t k c : ℕ} (ht : 1 ≤ t) (hk_pos : (0 : ℝ) < (k : ℝ)) (hk_c : k ≤ c * t)
    (hD_ub : (D : ℝ) ≤ 6 * Real.sqrt C₁_pt * Real.sqrt (L.card : ℝ) / (k : ℝ))
    {S' : Finset (Fin 3 → ℝ)} (hdeg : ∀ x ∈ S', t ≤ lineDegree L' x)
    (hline : ∀ ℓ ∈ L', ∀ [DecidablePred fun x : Fin 3 → ℝ ↦ x ∈ ℓ],
      (S'.filter fun x ↦ x ∈ ℓ).card ≤ D) :
    (S'.card : ℝ) ≤
      6 * (c : ℝ) * Real.sqrt C₁_pt * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2) := by
  have hpt := card_pts_le_of_line_inter_le S' L' ht hdeg hline
  have hsub_L : (L'.card : ℝ) ≤ (L.card : ℝ) := by exact_mod_cast Finset.card_le_card hL'_sub
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hkc_r : (k : ℝ) ≤ (c : ℝ) * (t : ℝ) := by exact_mod_cast hk_c
  have ht_inv : 1 / (t : ℝ) ≤ (c : ℝ) / (k : ℝ) := (div_le_div_iff₀ ht_pos hk_pos).mpr (by linarith)
  have h1 : (S'.card : ℝ) ≤ (L'.card : ℝ) * (D : ℝ) * (1 / (t : ℝ)) := by
    calc (S'.card : ℝ) ≤ (L'.card : ℝ) * (D : ℝ) / (t : ℝ) := hpt
      _ = (L'.card : ℝ) * (D : ℝ) * (1 / (t : ℝ)) := by ring
  have hsqrt_nn : 0 ≤ Real.sqrt C₁_pt := Real.sqrt_nonneg _
  calc (S'.card : ℝ) ≤ (L'.card : ℝ) * (D : ℝ) * (1 / (t : ℝ)) := h1
    _ ≤ (L.card : ℝ) * (6 * Real.sqrt C₁_pt * Real.sqrt (L.card : ℝ) / (k : ℝ)) *
          ((c : ℝ) / (k : ℝ)) := by gcongr
    _ = 6 * (c : ℝ) * Real.sqrt C₁_pt *
          ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2) := by ring

private lemma large_k_good_alg_bound {C_ST C₁_pt : ℝ} (hC_ST_pos : 0 < C_ST)
    {L_card M D k k₂ : ℕ}
    (hk₂ : 3 ≤ k₂) (hk_pos : (0 : ℝ) < (k : ℝ)) (hk_k₂ : k ≤ 6 * k₂) (hL1 : 1 ≤ L_card)
    (hD_ub : (D : ℝ) ≤ 6 * Real.sqrt C₁_pt * Real.sqrt (L_card : ℝ) / (k : ℝ))
    {s : ℝ} (hs_bd : s ≤ C_ST * ((M : ℝ) * (L_card : ℝ) / (k₂ : ℝ) ^ 3 + (L_card : ℝ) / (k₂ : ℝ)) +
      (D : ℝ) + (if 3 ≤ k₂ then 0 else (M : ℝ) * (L_card : ℝ)) +
      10 * (L_card : ℝ) * (D : ℝ) / (k₂ : ℝ)) :
    s ≤ (36 * C_ST) * ((M : ℝ) * (L_card : ℝ) / (k : ℝ) ^ 2 + (L_card : ℝ) / (k : ℝ)) +
      360 * Real.sqrt C₁_pt * ((L_card : ℝ) * Real.sqrt (L_card : ℝ) / (k : ℝ) ^ 2) +
      6 * Real.sqrt C₁_pt * ((L_card : ℝ) / (k : ℝ)) := by
  simp only [hk₂, ↓reduceIte, add_zero] at hs_bd
  have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast (by omega : 0 < k₂)
  have hk₂_r : (k : ℝ) ≤ 6 * (k₂ : ℝ) := by exact_mod_cast hk_k₂
  have hk₂_inv : 1 / (k₂ : ℝ) ≤ 6 / (k : ℝ) := (div_le_div_iff₀ hk₂_pos hk_pos).mpr (by linarith)
  have hk₂_cube : 1 / (k₂ : ℝ) ^ 3 ≤ 36 / (k : ℝ) ^ 2 := by
    have hk₂_2 : (2 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast (by omega : 2 ≤ k₂)
    have hsq : 1 / (k₂ : ℝ) ^ 2 ≤ 36 / (k : ℝ) ^ 2 := by
      calc 1 / (k₂ : ℝ) ^ 2 = (1 / (k₂ : ℝ)) ^ 2 := by ring
        _ ≤ (6 / (k : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hk₂_inv 2
        _ = 36 / (k : ℝ) ^ 2 := by ring
    calc 1 / (k₂ : ℝ) ^ 3 ≤ 1 / (k₂ : ℝ) ^ 2 := by
          rw [one_div, one_div]; exact inv_anti₀ (by positivity) (by nlinarith)
      _ ≤ 36 / (k : ℝ) ^ 2 := hsq
  have h1 : (M : ℝ) * (L_card : ℝ) / (k₂ : ℝ) ^ 3 ≤
      36 * ((M : ℝ) * (L_card : ℝ) / (k : ℝ) ^ 2) := by
    rw [div_eq_mul_one_div]
    calc (M : ℝ) * (L_card : ℝ) * (1 / (k₂ : ℝ) ^ 3)
        ≤ (M : ℝ) * (L_card : ℝ) * (36 / (k : ℝ) ^ 2) := by gcongr
      _ = 36 * ((M : ℝ) * (L_card : ℝ) / (k : ℝ) ^ 2) := by ring
  have h2 : (L_card : ℝ) / (k₂ : ℝ) ≤ 36 * ((L_card : ℝ) / (k : ℝ)) := by
    have hnn : 0 ≤ (L_card : ℝ) / (k : ℝ) := by positivity
    calc (L_card : ℝ) / (k₂ : ℝ) = (L_card : ℝ) * (1 / (k₂ : ℝ)) := by ring
      _ ≤ (L_card : ℝ) * (6 / (k : ℝ)) := by gcongr
      _ = 6 * ((L_card : ℝ) / (k : ℝ)) := by ring
      _ ≤ 36 * ((L_card : ℝ) / (k : ℝ)) := by linarith
  have hplane_t : C_ST * ((M : ℝ) * (L_card : ℝ) / (k₂ : ℝ) ^ 3 + (L_card : ℝ) / (k₂ : ℝ)) ≤
      36 * C_ST * ((M : ℝ) * (L_card : ℝ) / (k : ℝ) ^ 2 + (L_card : ℝ) / (k : ℝ)) := by
    calc C_ST * ((M : ℝ) * (L_card : ℝ) / (k₂ : ℝ) ^ 3 + (L_card : ℝ) / (k₂ : ℝ))
        ≤ C_ST * (36 * ((M : ℝ) * (L_card : ℝ) / (k : ℝ) ^ 2) +
            36 * ((L_card : ℝ) / (k : ℝ))) := by gcongr
      _ = 36 * C_ST * ((M : ℝ) * (L_card : ℝ) / (k : ℝ) ^ 2 + (L_card : ℝ) / (k : ℝ)) := by ring
  have hD_t : (D : ℝ) ≤ 6 * Real.sqrt C₁_pt * ((L_card : ℝ) / (k : ℝ)) := by
    have hL_nn : (0 : ℝ) ≤ (L_card : ℝ) := Nat.cast_nonneg _
    have hL1_r : (1 : ℝ) ≤ (L_card : ℝ) := by exact_mod_cast hL1
    have hsqrt_le : Real.sqrt (L_card : ℝ) ≤ (L_card : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨hL_nn, by nlinarith⟩
    calc (D : ℝ) ≤ 6 * Real.sqrt C₁_pt * Real.sqrt (L_card : ℝ) / (k : ℝ) := hD_ub
      _ ≤ 6 * Real.sqrt C₁_pt * (L_card : ℝ) / (k : ℝ) := by gcongr
      _ = 6 * Real.sqrt C₁_pt * ((L_card : ℝ) / (k : ℝ)) := by ring
  have hhi_t : 10 * (L_card : ℝ) * (D : ℝ) / (k₂ : ℝ) ≤
      360 * Real.sqrt C₁_pt * ((L_card : ℝ) * Real.sqrt (L_card : ℝ) / (k : ℝ) ^ 2) := by
    rw [div_eq_mul_one_div]
    calc 10 * (L_card : ℝ) * (D : ℝ) * (1 / (k₂ : ℝ))
        ≤ 10 * (L_card : ℝ) * (6 * Real.sqrt C₁_pt * Real.sqrt (L_card : ℝ) / (k : ℝ)) *
            (6 / (k : ℝ)) := by gcongr
      _ = 360 * Real.sqrt C₁_pt * ((L_card : ℝ) * Real.sqrt (L_card : ℝ) / (k : ℝ) ^ 2) := by ring
  linarith

private lemma large_k_final_arith {C_ST C₁_pt C_main : ℝ}
    (hC_ST_nn : 0 ≤ C_ST) (hC_pos : 0 < C_main)
    (hC_base : 950 * Real.sqrt C₁_pt + 80 * C_ST ≤ (1 / 2 : ℝ) * C_main)
    {L_card M k : ℝ} (hL_nn : 0 ≤ L_card) (hM_nn : 0 ≤ M) (hk_pos : 0 < k)
    {s s_cells s_bad s_sing s_non s_good : ℝ}
    (hS_cov : s ≤ s_cells + s_bad + s_sing + s_non + s_good)
    (hs_cells : s_cells ≤ 24 * Real.sqrt C₁_pt * (L_card * Real.sqrt L_card / k ^ 2) +
      (1 / 2 : ℝ) * s)
    (hs_bad : s_bad ≤ (1 / 6 : ℝ) * C_main *
      (L_card * Real.sqrt L_card / k ^ 2 + M * L_card / k ^ 2 + L_card / k))
    (hs_sing : s_sing ≤ 18 * Real.sqrt C₁_pt * (L_card * Real.sqrt L_card / k ^ 2))
    (hs_non : s_non ≤ 54 * Real.sqrt C₁_pt * (L_card * Real.sqrt L_card / k ^ 2))
    (hs_good : s_good ≤ (36 * C_ST) * (M * L_card / k ^ 2 + L_card / k) +
      360 * Real.sqrt C₁_pt * (L_card * Real.sqrt L_card / k ^ 2) +
      6 * Real.sqrt C₁_pt * (L_card / k)) :
    s ≤ C_main * (L_card * Real.sqrt L_card / k ^ 2 + M * L_card / k ^ 2 + L_card / k) := by
  have hsqrt_nn : 0 ≤ Real.sqrt C₁_pt := Real.sqrt_nonneg _
  have hL_rt_nn : 0 ≤ Real.sqrt L_card := Real.sqrt_nonneg _
  have htermA_nn : 0 ≤ L_card * Real.sqrt L_card / k ^ 2 := by positivity
  have htermB_nn : 0 ≤ M * L_card / k ^ 2 + L_card / k := by positivity
  have htermC_nn : 0 ≤ M * L_card / k ^ 2 := by positivity
  have htermD_nn : 0 ≤ L_card / k := by positivity
  have hhalf_S : s ≤ 2 * s_bad +
      912 * Real.sqrt C₁_pt * (L_card * Real.sqrt L_card / k ^ 2) +
      ((72 * C_ST) * (M * L_card / k ^ 2 + L_card / k) +
        12 * Real.sqrt C₁_pt * (L_card / k)) := by
    linarith only [hS_cov, hs_cells, hs_sing, hs_non, hs_good]
  have hcoeff1 : 912 * Real.sqrt C₁_pt ≤ (1 / 2 : ℝ) * C_main := by
    linarith only [hC_base, hC_ST_nn, hsqrt_nn]
  have hcoeff2 : 72 * C_ST + 12 * Real.sqrt C₁_pt ≤ (1 / 2 : ℝ) * C_main := by
    linarith only [hC_base, hC_ST_nn, hsqrt_nn]
  have h1 : 912 * Real.sqrt C₁_pt * (L_card * Real.sqrt L_card / k ^ 2) ≤
      (1 / 2 : ℝ) * C_main * (L_card * Real.sqrt L_card / k ^ 2) :=
    mul_le_mul_of_nonneg_right hcoeff1 htermA_nn
  have hle : 12 * Real.sqrt C₁_pt * (L_card / k) ≤
      12 * Real.sqrt C₁_pt * (M * L_card / k ^ 2 + L_card / k) :=
    mul_le_mul_of_nonneg_left (by linarith only [htermC_nn]) (by positivity)
  have h3 := mul_le_mul_of_nonneg_right hcoeff2 htermB_nn
  have h2 : (72 * C_ST) * (M * L_card / k ^ 2 + L_card / k) +
      12 * Real.sqrt C₁_pt * (L_card / k) ≤
      (1 / 2 : ℝ) * C_main * (M * L_card / k ^ 2 + L_card / k) := by linarith only [hle, h3]
  have hB : 2 * s_bad ≤ (1 / 3 : ℝ) * C_main *
      (L_card * Real.sqrt L_card / k ^ 2 + M * L_card / k ^ 2 + L_card / k) := by
    linarith only [hs_bad]
  have hT_nn : 0 ≤ C_main *
      (L_card * Real.sqrt L_card / k ^ 2 + M * L_card / k ^ 2 + L_card / k) := by positivity
  have hC : (1 / 2 : ℝ) * C_main * (L_card * Real.sqrt L_card / k ^ 2) +
      (1 / 2 : ℝ) * C_main * (M * L_card / k ^ 2 + L_card / k) =
      (1 / 2 : ℝ) * C_main *
        (L_card * Real.sqrt L_card / k ^ 2 + M * L_card / k ^ 2 + L_card / k) := by ring
  linarith only [hhalf_S, h1, h2, hB, hT_nn, hC]

private lemma large_k_good_lines_step {C_ST C₁_pt : ℝ} (hC_ST_pos : 0 < C_ST)
    (hST : STHyp C_ST) {L L_good : Finset (AffineSubspace ℝ (Fin 3 → ℝ))}
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1)
    (hL_good_sub : L_good ⊆ L)
    {M D k k₁ : ℕ} (hk_180 : 180 ≤ k) (hk₁ : k₁ = k / 2) (hL1 : 1 ≤ L.card)
    (hD_ub : (D : ℝ) ≤ 6 * Real.sqrt C₁_pt * Real.sqrt (L.card : ℝ) / (k : ℝ))
    (hplane : ∀ (H : AffineSubspace ℝ (Fin 3 → ℝ)), Module.finrank ℝ H.direction = 2 →
      ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦ ℓ ≤ H],
        (L.filter fun ℓ ↦ ℓ ≤ H).card ≤ M)
    (hDR : DRHyp L M)
    {Fs : Finset (MvPolynomial (Fin 3) ℝ)}
    (hFs_irr : ∀ P ∈ Fs, Irreducible P ∧ 1 ≤ P.totalDegree)
    (hdeg_sum : (∑ P ∈ Fs, P.totalDegree) ≤ D)
    {Q_sf : MvPolynomial (Fin 3) ℝ} (hQ_prod : Q_sf = ∏ P ∈ Fs, P)
    (hL_good_alg : ∀ ℓ ∈ L_good, (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y Q_sf = 0})
    (hL_good_nsing : ∀ ℓ ∈ L_good,
      ¬ ((ℓ : Set (Fin 3 → ℝ)) ⊆
        {y | eval y Q_sf = 0 ∧ ∀ i : Fin 3, eval y (pderiv i Q_sf) = 0}))
    (R_of : MvPolynomial (Fin 3) ℝ → MvPolynomial (Fin 3) ℝ)
    (hR_two : ∀ P ∈ Fs, 3 ≤ P.totalDegree →
      ∀ x : Fin 3 → ℝ, eval x P = 0 → (∃ i : Fin 3, eval x (pderiv i P) ≠ 0) →
      (∃ ℓ₁ ∈ linesInZeroLocus P, ∃ ℓ₂ ∈ linesInZeroLocus P,
        ℓ₁ ≠ ℓ₂ ∧ x ∈ ℓ₁ ∧ x ∈ ℓ₂) →
      eval x (R_of P) = 0)
    (hR_out : ∀ P ∈ Fs, 3 ≤ P.totalDegree →
      (R_of P).totalDegree ≤ 10 * D ∧
      ∀ ℓ ∈ L_good, (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y P = 0} →
      ¬ ((ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y (R_of P) = 0}))
    {S_sm_good : Finset (Fin 3 → ℝ)}
    (hS_prop : ∀ x ∈ S_sm_good, eval x Q_sf = 0 ∧
      (∃ i : Fin 3, eval x (pderiv i Q_sf) ≠ 0) ∧ (k₁ - k₁ / 2) ≤ lineDegree L_good x) :
    (S_sm_good.card : ℝ) ≤
      (36 * C_ST) * ((M : ℝ) * (L.card : ℝ) / (k : ℝ) ^ 2 + (L.card : ℝ) / (k : ℝ)) +
      360 * Real.sqrt C₁_pt * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2) +
      6 * Real.sqrt C₁_pt * ((L.card : ℝ) / (k : ℝ)) := by
  let k₂ : ℕ := k₁ - k₁ / 2
  have hsm_bd := card_smooth_nonbad_richPoints_le hC_ST_pos hST (by omega : 2 ≤ k₂) hL
    hL_good_sub hplane hDR hFs_irr hdeg_sum hQ_prod
    hL_good_alg hL_good_nsing R_of hR_two hR_out hS_prop
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  exact large_k_good_alg_bound hC_ST_pos (by omega : 3 ≤ k₂) hk_pos
    (by omega : k ≤ 6 * k₂) hL1 hD_ub hsm_bd

private lemma regime_large_k_incidence_core
    {C_ST C₁_pt C_main : ℝ} (hC_ST_pos : 0 < C_ST) (hC₁_pt_ge : 1 ≤ C₁_pt) (hC_pos : 0 < C_main)
    (hC_base : 950 * Real.sqrt C₁_pt + 80 * C_ST ≤ (1 / 2 : ℝ) * C_main) (hST : STHyp C_ST)
    {L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))} (hn_gt : 1600 < L.card)
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1)
    {M D k : ℕ} (hk_180 : 180 ≤ k) (hD_pos : 1 ≤ D)
    (hD_lb : 4 * Real.sqrt (C₁_pt * (L.card : ℝ)) / (k : ℝ) ≤ (D : ℝ))
    (hD_ub : (D : ℝ) ≤ 6 * Real.sqrt C₁_pt * Real.sqrt (L.card : ℝ) / (k : ℝ))
    (h11D2_le : ((11 * D ^ 2 : ℕ) : ℝ) ≤ (1 / 64 : ℝ) * (L.card : ℝ))
    (hplane : ∀ (H : AffineSubspace ℝ (Fin 3 → ℝ)), Module.finrank ℝ H.direction = 2 →
      ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦ ℓ ≤ H],
        (L.filter fun ℓ ↦ ℓ ≤ H).card ≤ M)
    (hDR : DRHyp L M)
    {S : Finset (Fin 3 → ℝ)} (hS_deg : ∀ x ∈ S, k ≤ lineDegree L x)
    {Q : MvPolynomial (Fin 3) ℝ} (hQ_ne : Q ≠ 0) (hQ_deg : Q.totalDegree ≤ D)
    (hcell_pt : ∀ c : ConnectedComponents {y : Fin 3 → ℝ | eval y Q ≠ 0},
      let _ := Classical.decPred fun p : Fin 3 → ℝ ↦
        ∃ hp : eval p Q ≠ 0, ConnectedComponents.mk ⟨p, hp⟩ = c
      ((S.filter fun p ↦ ∃ hp : eval p Q ≠ 0,
        ConnectedComponents.mk ⟨p, hp⟩ = c).card : ℝ) ≤ C₁_pt * (S.card : ℝ) / (D : ℝ) ^ 3)
    (hih : ∀ (L' : Finset (AffineSubspace ℝ (Fin 3 → ℝ))), L'.card < L.card →
      (∀ ℓ ∈ L', Module.finrank ℝ ℓ.direction = 1) →
      (∀ (H : AffineSubspace ℝ (Fin 3 → ℝ)), Module.finrank ℝ H.direction = 2 →
        ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦ ℓ ≤ H],
          (L'.filter fun ℓ ↦ ℓ ≤ H).card ≤ M) →
      DRHyp L' M → ∀ k' : ℕ, 2 ≤ k' →
        (richPointCount L' k' : ℝ) ≤
          C_main * ((L'.card : ℝ) * Real.sqrt (L'.card : ℝ) / (k' : ℝ) ^ 2 +
            (M : ℝ) * (L'.card : ℝ) / (k' : ℝ) ^ 2 + (L'.card : ℝ) / (k' : ℝ))) :
    (S.card : ℝ) ≤
      C_main * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2 +
        (M : ℝ) * (L.card : ℝ) / (k : ℝ) ^ 2 + (L.card : ℝ) / (k : ℝ)) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨Fs, hFs_irr, _, _, hQsf_deg, hdeg_sum, hzero_eq, _, _, _,
      hL_sing_card⟩ := squarefree_decomposition_and_singular_lines_le hQ_ne hQ_deg L hL
  let Q_sf := ∏ P ∈ Fs, P
  let L_alg := L.filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
    (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y Q_sf = 0}
  let L_non := L \ L_alg
  let L_sing := L.filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
    (ℓ : Set (Fin 3 → ℝ)) ⊆
      {y | eval y Q_sf = 0 ∧ ∀ i : Fin 3, eval y (pderiv i Q_sf) = 0}
  let L_sm := L_alg \ L_sing
  let L_P : MvPolynomial (Fin 3) ℝ → Finset (AffineSubspace ℝ (Fin 3 → ℝ)) := fun P ↦
    L_sm.filter fun ℓ ↦ (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y P = 0}
  obtain ⟨L_two, R_of, hL_two_sub, hL_two_card, _, hR_props⟩ :=
    exists_smooth_high_deg_decomposition hFs_irr hdeg_sum
      (fun ℓ hℓ ↦ hL ℓ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hℓ).1).1)
      L_P (fun _ _ ↦ Finset.filter_subset _ _) (fun _ _ _ hℓ ↦ (Finset.mem_filter.mp hℓ).2)
  let L_bad := L_sing ∪ L_two
  have hL_bad_sub : L_bad ⊆ L := Finset.union_subset (Finset.filter_subset _ _)
    (hL_two_sub.trans ((Finset.sdiff_subset).trans (Finset.filter_subset _ _)))
  have hL_bad_card : L_bad.card ≤ 11 * D ^ 2 := by
    calc L_bad.card ≤ L_sing.card + L_two.card := Finset.card_union_le _ _
      _ ≤ D ^ 2 + 10 * D ^ 2 := Nat.add_le_add hL_sing_card hL_two_card
      _ = 11 * D ^ 2 := by ring
  have hbad_r : (L_bad.card : ℝ) ≤ (1 / 64 : ℝ) * (L.card : ℝ) :=
    (Nat.cast_le.mpr hL_bad_card).trans h11D2_le
  have hL_bad_lt : L_bad.card < L.card := by
    have hL_pos_r : (0 : ℝ) < (L.card : ℝ) := by exact_mod_cast (by omega : 0 < L.card)
    have hlt_r : (L_bad.card : ℝ) < (L.card : ℝ) := by linarith only [hbad_r, hL_pos_r]
    exact_mod_cast hlt_r
  let k₁ : ℕ := k / 2
  let S_cells := S.filter fun x ↦ eval x Q ≠ 0
  let S_Z := S \ S_cells
  let S_bad := S_Z.filter fun x ↦ k₁ ≤ lineDegree L_bad x
  let S_rem := S_Z \ S_bad
  let S_sing_rem := S_rem.filter fun x ↦ ∀ i : Fin 3, eval x (pderiv i Q_sf) = 0
  let S_sm_rem := S_rem \ S_sing_rem
  let S_sm_non := S_sm_rem.filter fun x ↦ k₁ / 2 ≤ lineDegree L_non x
  let S_sm_good := S_sm_rem \ S_sm_non
  have hS_cov : S.card ≤ S_cells.card + S_bad.card + S_sing_rem.card +
      S_sm_non.card + S_sm_good.card := by
    have h1 : S.card ≤ S_cells.card + S_Z.card := card_le_add_sdiff S S_cells
    have h2 : S_Z.card ≤ S_bad.card + S_rem.card := card_le_add_sdiff S_Z S_bad
    have h3 : S_rem.card ≤ S_sing_rem.card + S_sm_rem.card := card_le_add_sdiff S_rem S_sing_rem
    have h4 : S_sm_rem.card ≤ S_sm_non.card + S_sm_good.card := card_le_add_sdiff S_sm_rem S_sm_non
    omega
  have hS_cells_bd : (S_cells.card : ℝ) ≤
      24 * Real.sqrt C₁_pt * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2) +
        (1 / 2 : ℝ) * (S.card : ℝ) := by
    have h1 := regime_large_k_cells_le_total hC₁_pt_ge hL (by omega : 2 ≤ k)
      (Finset.filter_subset _ _) (fun x hx ↦ hS_deg x (Finset.mem_filter.mp hx).1)
      hD_pos hD_lb hQ_deg (fun x hx ↦ (Finset.mem_filter.mp hx).2) hcell_pt
    have hmul : 4 * (D : ℝ) * (L.card : ℝ) / (k : ℝ) ≤
        4 * (6 * Real.sqrt C₁_pt * Real.sqrt (L.card : ℝ) / (k : ℝ)) * (L.card : ℝ) / (k : ℝ) := by
      have h1' : 4 * (D : ℝ) * (L.card : ℝ) ≤
          4 * (6 * Real.sqrt C₁_pt * Real.sqrt (L.card : ℝ) / (k : ℝ)) * (L.card : ℝ) := by
        gcongr
      exact div_le_div_of_nonneg_right h1' hk_pos.le
    calc (S_cells.card : ℝ) ≤ 4 * (D : ℝ) * (L.card : ℝ) / (k : ℝ) + (1 / 2 : ℝ) * (S.card : ℝ) :=
      h1
      _ ≤ 4 * (6 * Real.sqrt C₁_pt * Real.sqrt (L.card : ℝ) / (k : ℝ)) * (L.card : ℝ) / (k : ℝ) +
            (1 / 2 : ℝ) * (S.card : ℝ) := by linarith only [hmul]
      _ = 24 * Real.sqrt C₁_pt * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2) +
            (1 / 2 : ℝ) * (S.card : ℝ) := by ring
  have hih_app := hih L_bad hL_bad_lt (fun ℓ hℓ ↦ hL ℓ (hL_bad_sub hℓ))
    (fun H hH _ ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hL_bad_sub)).trans
      (hplane H hH))
    (fun Q' hQ' hdQ' hnp hF _ ↦
      (Finset.card_le_card (Finset.filter_subset_filter _ hL_bad_sub)).trans
        (hDR Q' hQ' hdQ' hnp hF)) k₁ (by omega)
  have hS_bad_bd := large_k_bad_sub_bound hC_pos hL_bad_sub hL hk_pos (by omega : 2 ≤ k₁)
    (by omega : k ≤ 3 * k₁) hbad_r (fun x (hx : x ∈ S_bad) ↦ (Finset.mem_filter.mp hx).2) hih_app
  have hrem_deg : ∀ x ∈ S_rem, k₁ ≤ lineDegree (L \ L_bad) x := by
    intro x hx
    obtain ⟨hxZ, hxnb⟩ := Finset.mem_sdiff.mp hx
    have hdeg := hS_deg x (Finset.mem_sdiff.mp hxZ).1
    have hnot : lineDegree L_bad x < k₁ := by
      by_contra hle; exact hxnb (Finset.mem_filter.mpr ⟨hxZ, le_of_not_gt hle⟩)
    have hpart : lineDegree L x ≤ lineDegree L_bad x + lineDegree (L \ L_bad) x := by
      simp only [lineDegree_def]
      calc (L.filter fun ℓ ↦ x ∈ ℓ).card
          ≤ ((L_bad.filter fun ℓ ↦ x ∈ ℓ) ∪ ((L \ L_bad).filter fun ℓ ↦ x ∈ ℓ)).card :=
            Finset.card_le_card fun ℓ hℓ ↦ by
              obtain ⟨hℓL, hxℓ⟩ := Finset.mem_filter.mp hℓ
              by_cases hb : ℓ ∈ L_bad
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hxℓ⟩)
              · exact Finset.mem_union_right _
                  (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hℓL, hb⟩, hxℓ⟩)
        _ ≤ _ := Finset.card_union_le _ _
    omega
  have hS_sing_prop : ∀ x ∈ S_sing_rem,
      eval x Q_sf = 0 ∧ ∀ i : Fin 3, eval x (pderiv i Q_sf) = 0 := fun x hx ↦
    ⟨(hzero_eq x).mp (not_not.mp fun hne ↦
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1).2
          (Finset.mem_filter.mpr
            ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1).1, hne⟩)),
     (Finset.mem_filter.mp hx).2⟩
  have hS_sing_bd : (S_sing_rem.card : ℝ) ≤
      18 * Real.sqrt C₁_pt * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2) := by
    have h1 := large_k_line_trans_bound Finset.sdiff_subset
      (by omega : 1 ≤ k₁) hk_pos (by omega : k ≤ 3 * k₁) hD_ub
      (fun x hx ↦ hrem_deg x (Finset.mem_filter.mp hx).1)
      (fun ℓ hℓ _ ↦ card_singular_pts_inter_line_le hQsf_deg hS_sing_prop
        (hL ℓ (Finset.mem_sdiff.mp hℓ).1) fun hsub ↦
        (Finset.mem_sdiff.mp hℓ).2 (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hℓ).1, hsub⟩)))
    exact h1.trans (le_of_eq (by ring))
  have hS_sm_non_bd : (S_sm_non.card : ℝ) ≤
      54 * Real.sqrt C₁_pt * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2) := by
    have hS_ev : ∀ x ∈ S_sm_non, eval x Q_sf = 0 := fun x hx ↦ by
      have hxZ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1).1
      exact (hzero_eq x).mp (not_not.mp fun hne ↦ hxZ.2 (Finset.mem_filter.mpr ⟨hxZ.1, hne⟩))
    have h1 := large_k_line_trans_bound Finset.sdiff_subset
      (by omega : 1 ≤ k₁ / 2) hk_pos (by omega : k ≤ 9 * (k₁ / 2)) hD_ub
      (fun x hx ↦ (Finset.mem_filter.mp hx).2)
      (fun ℓ hℓ _ ↦ (card_line_inter_finset_le (hL ℓ (Finset.mem_sdiff.mp hℓ).1)
        (fun hsub ↦ (Finset.mem_sdiff.mp hℓ).2 (Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp hℓ).1, hsub⟩)) S_sm_non hS_ev).trans hQsf_deg)
    exact h1.trans (le_of_eq (by ring))
  let L_good := L_sm \ L_two
  have hL_good_sub : L_good ⊆ L :=
    Finset.sdiff_subset.trans (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
  have hS_good_prop : ∀ x ∈ S_sm_good, eval x Q_sf = 0 ∧
      (∃ i : Fin 3, eval x (pderiv i Q_sf) ≠ 0) ∧ (k₁ - k₁ / 2) ≤ lineDegree L_good x := by
    intro x hx
    obtain ⟨hxsm, hxnon⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxrem, hxsing⟩ := Finset.mem_sdiff.mp hxsm
    obtain ⟨hxZ, _⟩ := Finset.mem_sdiff.mp hxrem
    have hnon_lt : lineDegree L_non x < k₁ / 2 := by
      by_contra hle; exact hxnon (Finset.mem_filter.mpr ⟨hxsm, le_of_not_gt hle⟩)
    have hrem_x := hrem_deg x hxrem
    have hsub_deg : lineDegree (L \ L_bad) x ≤ lineDegree L_non x + lineDegree L_good x := by
      simp only [lineDegree_def]
      calc ((L \ L_bad).filter fun ℓ ↦ x ∈ ℓ).card
          ≤ ((L_non.filter fun ℓ ↦ x ∈ ℓ) ∪ (L_good.filter fun ℓ ↦ x ∈ ℓ)).card :=
            Finset.card_le_card fun ℓ hℓ ↦ by
              obtain ⟨hℓ1, hxℓ⟩ := Finset.mem_filter.mp hℓ
              obtain ⟨hℓL, hℓnb⟩ := Finset.mem_sdiff.mp hℓ1
              by_cases halg : ℓ ∈ L_alg
              · have hnsing : ℓ ∉ L_sing := fun hs ↦ hℓnb (Finset.mem_union_left _ hs)
                have hntwo : ℓ ∉ L_two := fun ht ↦ hℓnb (Finset.mem_union_right _ ht)
                exact Finset.mem_union_right _ (Finset.mem_filter.mpr
                  ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨halg, hnsing⟩, hntwo⟩, hxℓ⟩)
              · exact Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hℓL, halg⟩, hxℓ⟩)
        _ ≤ _ := Finset.card_union_le _ _
    exact ⟨(hzero_eq x).mp (not_not.mp fun hne ↦
        (Finset.mem_sdiff.mp hxZ).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxZ).1, hne⟩)),
      by by_contra! hall; exact hxsing (Finset.mem_filter.mpr ⟨hxrem, hall⟩),
      by omega⟩
  have hS_sm_good_bd := large_k_good_lines_step hC_ST_pos hST hL hL_good_sub hk_180 rfl
    (by omega : 1 ≤ L.card) hD_ub hplane hDR hFs_irr hdeg_sum rfl
    (fun ℓ hℓ ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hℓ).1).1).2)
    (fun ℓ hℓ hsub ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hℓ).1).2
      (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hℓ).1).1).1, hsub⟩))
    R_of (fun P hP h3 ↦ (hR_props P hP h3).2.1)
    (fun P hP h3 ↦ ⟨(hR_props P hP h3).1, fun ℓ hℓ hℓZ ↦ (hR_props P hP h3).2.2 ℓ
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hℓ).1, hℓZ⟩) (Finset.mem_sdiff.mp hℓ).2⟩)
    hS_good_prop
  have hS_cast : (S.card : ℝ) ≤ (S_cells.card : ℝ) + (S_bad.card : ℝ) +
      (S_sing_rem.card : ℝ) + (S_sm_non.card : ℝ) + (S_sm_good.card : ℝ) := by
    exact_mod_cast hS_cov
  exact large_k_final_arith hC_ST_pos.le hC_pos hC_base
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hk_pos hS_cast hS_cells_bd hS_bad_bd hS_sing_bd
    hS_sm_non_bd hS_sm_good_bd

/-- Inductive step in the large-`k` regime (`k ≥ ⌈160 √C₁⌉ + 20`) for 3D line incidences via point
polynomial partitioning. -/
theorem regime_large_k_incidence_step
    {C_ST C₁_pt C_main : ℝ} (hC_ST_pos : 0 < C_ST) (hC₁_pt_ge : 1 ≤ C₁_pt) (hC_pos : 0 < C_main)
    (hC_base : 950 * Real.sqrt C₁_pt + 80 * C_ST ≤ (1 / 2 : ℝ) * C_main)
    (hST : ∀ (H : AffineSubspace ℝ (Fin 3 → ℝ)), Module.finrank ℝ H.direction = 2 →
      ∀ (L_H : Finset (AffineSubspace ℝ (Fin 3 → ℝ))),
        (∀ ℓ ∈ L_H, Module.finrank ℝ ℓ.direction = 1 ∧ ℓ ≤ H) →
        ∀ k : ℕ, 2 ≤ k →
          (richPointCount L_H k : ℝ) ≤
            C_ST * ((L_H.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + (L_H.card : ℝ) / (k : ℝ)))
    (hPart_pt : ∀ (P₀ : Finset (Fin 3 → ℝ)) (D : ℕ), 1 ≤ D →
      ∃ Q : MvPolynomial (Fin 3) ℝ, Q ≠ 0 ∧ Q.totalDegree ≤ D ∧
        Nat.card (ConnectedComponents {y : Fin 3 → ℝ | eval y Q ≠ 0}) ≤ 2 * 3 ^ 3 * D ^ 3 ∧
        ∀ c : ConnectedComponents {y : Fin 3 → ℝ | eval y Q ≠ 0},
          let _ := Classical.decPred fun p : Fin 3 → ℝ ↦
            ∃ hp : eval p Q ≠ 0, ConnectedComponents.mk ⟨p, hp⟩ = c
          ((P₀.filter fun p ↦ ∃ hp : eval p Q ≠ 0,
            ConnectedComponents.mk ⟨p, hp⟩ = c).card : ℝ) ≤ C₁_pt * (P₀.card : ℝ) / (D : ℝ) ^ 3)
    {L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))} (hn_gt : 1600 < L.card)
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1)
    {M : ℕ}
    (hplane : ∀ (H : AffineSubspace ℝ (Fin 3 → ℝ)), Module.finrank ℝ H.direction = 2 →
      ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦ ℓ ≤ H],
        (L.filter fun ℓ ↦ ℓ ≤ H).card ≤ M)
    (hDR : ∀ (Q : MvPolynomial (Fin 3) ℝ), Irreducible Q → Q.totalDegree = 2 →
      (¬ ∃ v : Fin 3 → ℝ, v ≠ 0 ∧
        ∀ ℓ ∈ linesInZeroLocus Q, ℓ.direction = Submodule.span ℝ {v}) →
      (∃ ℱ₁ ℱ₂ : Set (AffineSubspace ℝ (Fin 3 → ℝ)),
        (∀ ℓ ∈ linesInZeroLocus Q, ℓ ∈ ℱ₁ ∨ ℓ ∈ ℱ₂) ∧
        (∀ ℓ ∈ ℱ₁, Module.finrank ℝ ℓ.direction = 1) ∧
        (∀ ℓ ∈ ℱ₂, Module.finrank ℝ ℓ.direction = 1) ∧
        (∀ ℓ₁ ∈ ℱ₁, ∀ ℓ₂ ∈ ℱ₁, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂) ∧
        (∀ ℓ₁ ∈ ℱ₂, ∀ ℓ₂ ∈ ℱ₂, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂)) →
      ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
        (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | eval y Q = 0}],
      (L.filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
        (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | eval y Q = 0}).card ≤ M)
    {k : ℕ} (hk_lt_sqrt : (k : ℝ) < 2 * Real.sqrt (L.card : ℝ))
    (hk_K₀ : Nat.ceil (160 * Real.sqrt C₁_pt) + 20 ≤ k)
    (hih : ∀ (L' : Finset (AffineSubspace ℝ (Fin 3 → ℝ))), L'.card < L.card →
      (∀ ℓ ∈ L', Module.finrank ℝ ℓ.direction = 1) →
      (∀ (H : AffineSubspace ℝ (Fin 3 → ℝ)), Module.finrank ℝ H.direction = 2 →
        ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦ ℓ ≤ H],
          (L'.filter fun ℓ ↦ ℓ ≤ H).card ≤ M) →
      (∀ (Q : MvPolynomial (Fin 3) ℝ), Irreducible Q → Q.totalDegree = 2 →
        (¬ ∃ v : Fin 3 → ℝ, v ≠ 0 ∧
          ∀ ℓ ∈ linesInZeroLocus Q, ℓ.direction = Submodule.span ℝ {v}) →
        (∃ ℱ₁ ℱ₂ : Set (AffineSubspace ℝ (Fin 3 → ℝ)),
          (∀ ℓ ∈ linesInZeroLocus Q, ℓ ∈ ℱ₁ ∨ ℓ ∈ ℱ₂) ∧
          (∀ ℓ ∈ ℱ₁, Module.finrank ℝ ℓ.direction = 1) ∧
          (∀ ℓ ∈ ℱ₂, Module.finrank ℝ ℓ.direction = 1) ∧
          (∀ ℓ₁ ∈ ℱ₁, ∀ ℓ₂ ∈ ℱ₁, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂) ∧
          (∀ ℓ₁ ∈ ℱ₂, ∀ ℓ₂ ∈ ℱ₂, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂)) →
        ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
          (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | eval y Q = 0}],
        (L'.filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
          (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | eval y Q = 0}).card ≤ M) →
      ∀ k' : ℕ, 2 ≤ k' →
        (richPointCount L' k' : ℝ) ≤
          C_main * ((L'.card : ℝ) * Real.sqrt (L'.card : ℝ) / (k' : ℝ) ^ 2 +
            (M : ℝ) * (L'.card : ℝ) / (k' : ℝ) ^ 2 + (L'.card : ℝ) / (k' : ℝ))) :
    (richPointCount L k : ℝ) ≤
      C_main * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2 +
        (M : ℝ) * (L.card : ℝ) / (k : ℝ) ^ 2 + (L.card : ℝ) / (k : ℝ)) := by
  classical
  have hk_180 : 180 ≤ k := by
    have h160_r : (160 : ℝ) ≤ (Nat.ceil (160 * Real.sqrt C₁_pt) : ℝ) := by
      have := Real.one_le_sqrt.mpr hC₁_pt_ge; have := Nat.le_ceil (160 * Real.sqrt C₁_pt); nlinarith
    have : 160 ≤ Nat.ceil (160 * Real.sqrt C₁_pt) := by exact_mod_cast h160_r
    omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let S := (intersectionPoints L).filter fun x ↦ 2 ≤ k ∧ k ≤ lineDegree L x
  let D : ℕ := Nat.ceil (4 * Real.sqrt (C₁_pt * (L.card : ℝ)) / (k : ℝ))
  have hD_pos_r : 0 < 4 * Real.sqrt (C₁_pt * (L.card : ℝ)) / (k : ℝ) := by positivity
  have hD_ub : (D : ℝ) ≤ 6 * Real.sqrt C₁_pt * Real.sqrt (L.card : ℝ) / (k : ℝ) := by
    have hceil_lt : (D : ℝ) < 4 * Real.sqrt (C₁_pt * (L.card : ℝ)) / (k : ℝ) + 1 :=
      Nat.ceil_lt_add_one hD_pos_r.le
    have h1_le : 1 ≤ 2 * Real.sqrt C₁_pt * Real.sqrt (L.card : ℝ) / (k : ℝ) := by
      have := Real.one_le_sqrt.mpr hC₁_pt_ge
      rw [le_div_iff₀ hk_pos, one_mul]; nlinarith [Real.sqrt_nonneg (L.card : ℝ), hk_lt_sqrt]
    rw [Real.sqrt_mul (by linarith only [hC₁_pt_ge])] at hceil_lt
    linarith [show 4 * (Real.sqrt C₁_pt * Real.sqrt (L.card : ℝ)) / (k : ℝ) +
      2 * Real.sqrt C₁_pt * Real.sqrt (L.card : ℝ) / (k : ℝ) =
      6 * Real.sqrt C₁_pt * Real.sqrt (L.card : ℝ) / (k : ℝ) by ring]
  have hD_sqrt_n : (D : ℝ) ≤ (6 / 160 : ℝ) * Real.sqrt (L.card : ℝ) := by
    have h1 : (Nat.ceil (160 * Real.sqrt C₁_pt) + 20 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_K₀
    have h2 : 160 * Real.sqrt C₁_pt ≤ (Nat.ceil (160 * Real.sqrt C₁_pt) : ℝ) := Nat.le_ceil _
    have : 0 ≤ Real.sqrt (L.card : ℝ) := Real.sqrt_nonneg _
    exact hD_ub.trans ((div_le_iff₀ hk_pos).mpr (by nlinarith))
  have h11D2_le : ((11 * D ^ 2 : ℕ) : ℝ) ≤ (1 / 64 : ℝ) * (L.card : ℝ) := by
    have hD_sq := pow_le_pow_left₀ (Nat.cast_nonneg _) hD_sqrt_n 2
    have hrt := Real.sq_sqrt (Nat.cast_nonneg L.card)
    push_cast; nlinarith
  obtain ⟨Q, hQ_ne, hQ_deg, _, hcell_pt⟩ := hPart_pt S D (Nat.ceil_pos.mpr hD_pos_r)
  rw [richPointCount_def]
  exact regime_large_k_incidence_core hC_ST_pos hC₁_pt_ge hC_pos hC_base hST hn_gt hL
    hk_180 (Nat.ceil_pos.mpr hD_pos_r) (Nat.le_ceil _) hD_ub h11D2_le hplane hDR
    (fun x hx ↦ (Finset.mem_filter.mp hx).2.2) hQ_ne hQ_deg hcell_pt hih

/-! ### 2. Small-`k` Regime via Line Partitioning -/

private lemma small_k_ih_sub_bound {C_main frac : ℝ} (hC_pos : 0 < C_main) (hfrac : 0 ≤ frac)
    {L L' : Finset (AffineSubspace ℝ (Fin 3 → ℝ))} (hsub : L' ⊆ L)
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1)
    {M k : ℕ} (hk : 2 ≤ k) (hL'_r : (L'.card : ℝ) ≤ frac * (L.card : ℝ))
    {S' : Finset (Fin 3 → ℝ)} (hS' : ∀ x ∈ S', k ≤ lineDegree L' x)
    (hih : (richPointCount L' k : ℝ) ≤
      C_main * ((L'.card : ℝ) * Real.sqrt (L'.card : ℝ) / (k : ℝ) ^ 2 +
        (M : ℝ) * (L'.card : ℝ) / (k : ℝ) ^ 2 + (L'.card : ℝ) / (k : ℝ))) :
    (S'.card : ℝ) ≤
      frac * C_main * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2 +
        (M : ℝ) * (L.card : ℝ) / (k : ℝ) ^ 2 + (L.card : ℝ) / (k : ℝ)) := by
  classical
  have hsub_rich : S'.card ≤ richPointCount L' k := by
    rw [richPointCount_def]
    exact Finset.card_le_card fun x hx ↦ Finset.mem_filter.mpr
      ⟨(mem_intersectionPoints_iff fun ℓ hℓ ↦ hL ℓ (hsub hℓ)).mpr (hk.trans (hS' x hx)),
       hk, hS' x hx⟩
  have hsqrt : Real.sqrt (L'.card : ℝ) ≤ Real.sqrt (L.card : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Finset.card_le_card hsub)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  calc (S'.card : ℝ) ≤ (richPointCount L' k : ℝ) := by exact_mod_cast hsub_rich
    _ ≤ C_main * ((L'.card : ℝ) * Real.sqrt (L'.card : ℝ) / (k : ℝ) ^ 2 +
          (M : ℝ) * (L'.card : ℝ) / (k : ℝ) ^ 2 + (L'.card : ℝ) / (k : ℝ)) := hih
    _ ≤ C_main * ((frac * (L.card : ℝ)) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2 +
          (M : ℝ) * (frac * (L.card : ℝ)) / (k : ℝ) ^ 2 + (frac * (L.card : ℝ)) / (k : ℝ)) := by
        gcongr
    _ = frac * C_main * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2 +
          (M : ℝ) * (L.card : ℝ) / (k : ℝ) ^ 2 + (L.card : ℝ) / (k : ℝ)) := by ring

private lemma small_k_mixed_bound {D : ℕ}
    {L L_sm L_two L_good : Finset (AffineSubspace ℝ (Fin 3 → ℝ))}
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1)
    {Fs : Finset (MvPolynomial (Fin 3) ℝ)} {Q_sf : MvPolynomial (Fin 3) ℝ}
    (hQ_prod : Q_sf = ∏ P ∈ Fs, P)
    (hsmooth_Qsf : ∀ x : Fin 3 → ℝ, eval x Q_sf = 0 →
      (∃ i : Fin 3, eval x (pderiv i Q_sf) ≠ 0) →
      ∃! P ∈ Fs, eval x P = 0 ∧ (∃ i : Fin 3, eval x (pderiv i P) ≠ 0))
    (hfactor : ∀ ℓ : AffineSubspace ℝ (Fin 3 → ℝ), Module.finrank ℝ ℓ.direction = 1 →
      (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y Q_sf = 0} →
      ∃ P ∈ Fs, (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y P = 0})
    (hL_sm_alg : ∀ ℓ ∈ L_sm, ℓ ∈ L ∧ (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y Q_sf = 0})
    (hL_good_sub : L_good ⊆ L)
    (hL_good_mem : ∀ ℓ ∈ L_sm, ℓ ∉ L_two → ℓ ∈ L_good)
    (hL_good_ntwo : ∀ ℓ ∈ L_good, ℓ ∉ L_two)
    (L_P : MvPolynomial (Fin 3) ℝ → Finset (AffineSubspace ℝ (Fin 3 → ℝ)))
    (hL_P_zero : ∀ P ℓ, ℓ ∈ L_P P → (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y P = 0})
    (hL_P_mem : ∀ P ∈ Fs, ∀ ℓ ∈ L_sm,
      (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y P = 0} → ℓ ∈ L_P P)
    (hL_P_disj : (Fs : Set (MvPolynomial (Fin 3) ℝ)).PairwiseDisjoint L_P)
    (hL_two_sub : L_two ⊆ L_sm)
    (hL_two_ex : ∀ ℓ ∈ L_two, ∃ P ∈ Fs, 3 ≤ P.totalDegree ∧ ℓ ∈ L_P P)
    (R_of : MvPolynomial (Fin 3) ℝ → MvPolynomial (Fin 3) ℝ)
    (hR_props : ∀ P ∈ Fs, 3 ≤ P.totalDegree →
      (R_of P).totalDegree ≤ 10 * D ∧
      (∀ x : Fin 3 → ℝ, eval x P = 0 → (∃ i : Fin 3, eval x (pderiv i P) ≠ 0) →
        (∃ ℓ₁ ∈ linesInZeroLocus P, ∃ ℓ₂ ∈ linesInZeroLocus P, ℓ₁ ≠ ℓ₂ ∧ x ∈ ℓ₁ ∧ x ∈ ℓ₂) →
        eval x (R_of P) = 0) ∧
      (∀ ℓ ∈ L_P P, ℓ ∉ L_two → ¬ ((ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y (R_of P) = 0})))
    {S_sm_mixed : Finset (Fin 3 → ℝ)}
    (hS_mixed : ∀ x ∈ S_sm_mixed, eval x Q_sf = 0 ∧
      (∃ i : Fin 3, eval x (pderiv i Q_sf) ≠ 0) ∧
      (∃ ℓ₁ ∈ L_two, x ∈ ℓ₁) ∧
      (∃ ℓ₂ ∈ L_sm, x ∈ ℓ₂ ∧ ℓ₂ ∉ L_two)) :
    (S_sm_mixed.card : ℝ) ≤ 10 * (L.card : ℝ) * (D : ℝ) := by
  classical
  let Fs_hi := Fs.filter fun P ↦ 3 ≤ P.totalDegree
  let S_P : MvPolynomial (Fin 3) ℝ → Finset (Fin 3 → ℝ) := fun P ↦
    S_sm_mixed.filter fun x ↦ eval x P = 0
  have hS_mixed_cov : S_sm_mixed ⊆ Fs_hi.biUnion S_P := by
    intro x hx
    obtain ⟨hxQsf, hxgrad, ⟨ℓ₁, hℓ₁_two, hxℓ₁⟩, _⟩ := hS_mixed x hx
    obtain ⟨P, ⟨hP_mem, hxP, _⟩, _⟩ := hsmooth_Qsf x hxQsf hxgrad
    obtain ⟨P₁, hP₁, hP₁_deg3, hℓ₁_in⟩ := hL_two_ex ℓ₁ hℓ₁_two
    have hℓ₁Z : eval x P₁ = 0 := hL_P_zero P₁ ℓ₁ hℓ₁_in hxℓ₁
    have hxgrad' : ∃ i : Fin 3, eval x (pderiv i (∏ Q ∈ Fs, Q)) ≠ 0 := hQ_prod ▸ hxgrad
    have heq_P : P₁ = P := eq_of_eval_zero_of_smooth x hxgrad' hP₁ hP_mem hℓ₁Z hxP
    exact Finset.mem_biUnion.mpr ⟨P, Finset.mem_filter.mpr ⟨hP_mem, heq_P ▸ hP₁_deg3⟩,
      Finset.mem_filter.mpr ⟨hx, hxP⟩⟩
  have hterm_mixed : ∀ P ∈ Fs_hi, ((S_P P).card : ℝ) ≤
      10 * ((L_good ∩ L_P P).card : ℝ) * (D : ℝ) := by
    intro P hPhi
    obtain ⟨hP, hP3⟩ := Finset.mem_filter.mp hPhi
    have hSP_R : ∀ x ∈ S_P P, eval x (R_of P) = 0 := by
      intro x hx
      obtain ⟨hx_mix, hxP⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxQsf, hxgrad, ⟨ℓ₁, hℓ₁_two, hxℓ₁⟩, ⟨ℓ₂, hℓ₂_sm, hxℓ₂, hℓ₂_ntwo⟩⟩ :=
        hS_mixed x hx_mix
      have hxgrad' : ∃ i : Fin 3, eval x (pderiv i (∏ Q ∈ Fs, Q)) ≠ 0 := hQ_prod ▸ hxgrad
      obtain ⟨P₀, ⟨hP₀, hxP₀, hxgradP₀⟩, _⟩ := hsmooth_Qsf x hxQsf hxgrad
      have heq₀ : P₀ = P := eq_of_eval_zero_of_smooth x hxgrad' hP₀ hP hxP₀ hxP
      have hxgradP : ∃ i : Fin 3, eval x (pderiv i P) ≠ 0 := heq₀ ▸ hxgradP₀
      obtain ⟨P₁, hP₁, _, hℓ₁_in⟩ := hL_two_ex ℓ₁ hℓ₁_two
      have hℓ₁_sub := hL_P_zero P₁ ℓ₁ hℓ₁_in
      have heq₁ : P₁ = P := eq_of_eval_zero_of_smooth x hxgrad' hP₁ hP (hℓ₁_sub hxℓ₁) hxP
      have hℓ₁_lines : ℓ₁ ∈ linesInZeroLocus P := (mem_linesInZeroLocus_iff P ℓ₁).mpr
        ⟨hL ℓ₁ (hL_sm_alg ℓ₁ (hL_two_sub hℓ₁_two)).1, heq₁ ▸ hℓ₁_sub⟩
      have hℓ₂_alg := hL_sm_alg ℓ₂ hℓ₂_sm
      obtain ⟨P₂, hP₂, hℓ₂Z⟩ := hfactor ℓ₂ (hL ℓ₂ hℓ₂_alg.1) hℓ₂_alg.2
      have heq₂ : P₂ = P := eq_of_eval_zero_of_smooth x hxgrad' hP₂ hP (hℓ₂Z hxℓ₂) hxP
      have hℓ₂_lines : ℓ₂ ∈ linesInZeroLocus P := (mem_linesInZeroLocus_iff P ℓ₂).mpr
        ⟨hL ℓ₂ hℓ₂_alg.1, heq₂ ▸ hℓ₂Z⟩
      exact (hR_props P hP hP3).2.1 x hxP hxgradP
        ⟨ℓ₁, hℓ₁_lines, ℓ₂, hℓ₂_lines, fun h ↦ hℓ₂_ntwo (h ▸ hℓ₁_two), hxℓ₁, hxℓ₂⟩
    have hSP_deg : ∀ x ∈ S_P P, 1 ≤ lineDegree (L_good ∩ L_P P) x := by
      intro x hx
      obtain ⟨hx_mix, hxP⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, hxgrad, _, ⟨ℓ₂, hℓ₂_sm, hxℓ₂, hℓ₂_ntwo⟩⟩ := hS_mixed x hx_mix
      have hxgrad' : ∃ i : Fin 3, eval x (pderiv i (∏ Q ∈ Fs, Q)) ≠ 0 := hQ_prod ▸ hxgrad
      have hℓ₂_alg := hL_sm_alg ℓ₂ hℓ₂_sm
      obtain ⟨P₂, hP₂, hℓ₂Z⟩ := hfactor ℓ₂ (hL ℓ₂ hℓ₂_alg.1) hℓ₂_alg.2
      have heq₂ : P₂ = P := eq_of_eval_zero_of_smooth x hxgrad' hP₂ hP (hℓ₂Z hxℓ₂) hxP
      have hℓ₂_LP : ℓ₂ ∈ L_P P := hL_P_mem P hP ℓ₂ hℓ₂_sm (heq₂ ▸ hℓ₂Z)
      have hℓ₂_mem : ℓ₂ ∈ L_good ∩ L_P P :=
        Finset.mem_inter.mpr ⟨hL_good_mem ℓ₂ hℓ₂_sm hℓ₂_ntwo, hℓ₂_LP⟩
      rw [lineDegree_def]
      exact Finset.card_pos.mpr ⟨ℓ₂, Finset.mem_filter.mpr ⟨hℓ₂_mem, hxℓ₂⟩⟩
    have hline_le : ∀ ℓ ∈ L_good ∩ L_P P,
        ∀ [DecidablePred fun x : Fin 3 → ℝ ↦ x ∈ ℓ],
          ((S_P P).filter fun x ↦ x ∈ ℓ).card ≤ 10 * D := by
      intro ℓ hℓ _
      obtain ⟨hℓg, hℓP⟩ := Finset.mem_inter.mp hℓ
      obtain ⟨hRdeg, _, hRnot⟩ := hR_props P hP hP3
      exact (card_line_inter_finset_le (hL ℓ (hL_good_sub hℓg)) (hRnot ℓ hℓP (hL_good_ntwo ℓ hℓg))
        (S_P P) hSP_R).trans hRdeg
    have hpt := card_pts_le_of_line_inter_le (S_P P) (L_good ∩ L_P P) le_rfl hSP_deg hline_le
    have hpt' : ((S_P P).card : ℝ) ≤ ((L_good ∩ L_P P).card : ℝ) * ((10 * D : ℕ) : ℝ) := by
      simpa [div_one, Nat.cast_one] using hpt
    calc ((S_P P).card : ℝ) ≤ ((L_good ∩ L_P P).card : ℝ) * ((10 * D : ℕ) : ℝ) := hpt'
      _ = 10 * ((L_good ∩ L_P P).card : ℝ) * (D : ℝ) := by push_cast; ring
  have hsum_L : ∑ P ∈ Fs_hi, ((L_good ∩ L_P P).card : ℝ) ≤ (L.card : ℝ) := by
    have hdisj : (Fs_hi : Set (MvPolynomial (Fin 3) ℝ)).PairwiseDisjoint
        fun P ↦ L_good ∩ L_P P := fun P₁ hP₁ P₂ hP₂ hne ↦
      (hL_P_disj (Finset.mem_filter.mp hP₁).1 (Finset.mem_filter.mp hP₂).1 hne).mono
        Finset.inter_subset_right Finset.inter_subset_right
    have hnat : ∑ P ∈ Fs_hi, (L_good ∩ L_P P).card ≤ L.card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ ↦
        Finset.inter_subset_left.trans hL_good_sub)
    exact_mod_cast hnat
  calc (S_sm_mixed.card : ℝ)
      ≤ ((Fs_hi.biUnion S_P).card : ℝ) := by exact_mod_cast Finset.card_le_card hS_mixed_cov
    _ ≤ ∑ P ∈ Fs_hi, ((S_P P).card : ℝ) := by
        have h1 : (Fs_hi.biUnion S_P).card ≤ ∑ P ∈ Fs_hi, (S_P P).card :=
          Finset.card_biUnion_le
        exact_mod_cast h1
    _ ≤ ∑ P ∈ Fs_hi, 10 * ((L_good ∩ L_P P).card : ℝ) * (D : ℝ) :=
        Finset.sum_le_sum hterm_mixed
    _ = 10 * (∑ P ∈ Fs_hi, ((L_good ∩ L_P P).card : ℝ)) * (D : ℝ) := by
        simp only [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ 10 * (L.card : ℝ) * (D : ℝ) := by gcongr

private lemma small_k_final_arith {C_ST C₁_ln C_main : ℝ}
    (hC_ST_pos : 0 < C_ST) (hC₁_ln_ge : 1 ≤ C₁_ln) (hC_pos : 0 < C_main)
    {K₀ L_card M D k : ℝ} (hL1 : 1 ≤ L_card) (hM_nn : 0 ≤ M) (hD_pos : 0 < D)
    (hk1 : 1 ≤ k) (hk_lt : k ≤ K₀)
    (hC_small : 4350 * C₁_ln ^ 2 * K₀ ^ 2 + C_ST + K₀ ^ 2 ≤ (1 / 2 : ℝ) * C_main)
    (hD_ub : D ≤ Real.sqrt L_card / 40) (hD_lb : Real.sqrt L_card / 80 < D)
    {s s_cells s_sing_tr s_sing_p s_sm_non s_sm_two s_sm_good s_sm_mix : ℝ}
    (hS_cov : s ≤ s_cells + s_sing_tr + s_sing_p + s_sm_non + s_sm_two + s_sm_good + s_sm_mix)
    (hs_cells : s_cells ≤ 54 * C₁_ln ^ 2 * L_card ^ 2 / D)
    (hs_sing_tr : s_sing_tr ≤ L_card * D)
    (hs_sing_p : s_sing_p ≤ (1 / 1600 : ℝ) * C_main *
      (L_card * Real.sqrt L_card / k ^ 2 + M * L_card / k ^ 2 + L_card / k))
    (hs_sm_non : s_sm_non ≤ L_card * D)
    (hs_sm_two : s_sm_two ≤ (1 / 160 : ℝ) * C_main *
      (L_card * Real.sqrt L_card / k ^ 2 + M * L_card / k ^ 2 + L_card / k))
    (hs_sm_good : s_sm_good ≤ C_ST * (M * L_card / k ^ 3 + L_card / k) + D +
      M * L_card + 10 * L_card * D / k)
    (hs_sm_mix : s_sm_mix ≤ 10 * L_card * D) :
    s ≤ C_main * (L_card * Real.sqrt L_card / k ^ 2 + M * L_card / k ^ 2 + L_card / k) := by
  have hk_pos : 0 < k := by linarith only [hk1]
  have hL_nn : 0 ≤ L_card := by linarith only [hL1]
  have hsqrt_pos : 0 < Real.sqrt L_card := Real.sqrt_pos.mpr (by linarith only [hL1])
  have h1_le_K₀ : 1 ≤ K₀ / k := (one_le_div hk_pos).mpr hk_lt
  have h1_le_K₀_sq : 1 ≤ K₀ ^ 2 / k ^ 2 := by
    calc 1 = (1 : ℝ) ^ 2 := by norm_num
      _ ≤ (K₀ / k) ^ 2 := pow_le_pow_left₀ zero_le_one h1_le_K₀ 2
      _ = K₀ ^ 2 / k ^ 2 := by ring
  let T : ℝ := L_card * Real.sqrt L_card / k ^ 2 + M * L_card / k ^ 2 + L_card / k
  have hT_nn : 0 ≤ T := by positivity
  have hnD_bd : L_card * D ≤
      (1 / 40 : ℝ) * K₀ ^ 2 * (L_card * Real.sqrt L_card / k ^ 2) := by
    have h1 : L_card * D ≤ (1 / 40 : ℝ) * (L_card * Real.sqrt L_card) := by
      calc L_card * D ≤ L_card * (Real.sqrt L_card / 40) := by gcongr
        _ = (1 / 40 : ℝ) * (L_card * Real.sqrt L_card) := by ring
    calc L_card * D ≤ (1 / 40 : ℝ) * (L_card * Real.sqrt L_card) * 1 := by linarith only [h1]
      _ ≤ (1 / 40 : ℝ) * (L_card * Real.sqrt L_card) * (K₀ ^ 2 / k ^ 2) :=
          mul_le_mul_of_nonneg_left h1_le_K₀_sq (by positivity)
      _ = (1 / 40 : ℝ) * K₀ ^ 2 * (L_card * Real.sqrt L_card / k ^ 2) := by ring
  have hs_cells_bd : s_cells ≤
      4320 * C₁_ln ^ 2 * K₀ ^ 2 * (L_card * Real.sqrt L_card / k ^ 2) := by
    have hinv_D : 1 / D ≤ 80 / Real.sqrt L_card :=
      (div_le_div_iff₀ hD_pos hsqrt_pos).mpr (by linarith only [hD_lb])
    have hsq_rt : L_card ^ 2 / Real.sqrt L_card = L_card * Real.sqrt L_card := by
      rw [div_eq_iff hsqrt_pos.ne', mul_assoc, Real.mul_self_sqrt hL_nn, sq]
    calc s_cells ≤ 54 * C₁_ln ^ 2 * L_card ^ 2 * (1 / D) := by
          calc s_cells ≤ 54 * C₁_ln ^ 2 * L_card ^ 2 / D := hs_cells
            _ = 54 * C₁_ln ^ 2 * L_card ^ 2 * (1 / D) := by ring
      _ ≤ 54 * C₁_ln ^ 2 * L_card ^ 2 * (80 / Real.sqrt L_card) := by gcongr
      _ = 4320 * C₁_ln ^ 2 * (L_card ^ 2 / Real.sqrt L_card) := by ring
      _ = 4320 * C₁_ln ^ 2 * (L_card * Real.sqrt L_card) := by rw [hsq_rt]
      _ ≤ 4320 * C₁_ln ^ 2 * (L_card * Real.sqrt L_card) * (K₀ ^ 2 / k ^ 2) := by
          calc _ = _ * 1 := (mul_one _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_left h1_le_K₀_sq (by positivity)
      _ = 4320 * C₁_ln ^ 2 * K₀ ^ 2 * (L_card * Real.sqrt L_card / k ^ 2) := by ring
  have hk_sq_cube : 1 / k ^ 3 ≤ 1 / k ^ 2 := by
    rw [one_div, one_div]; exact inv_anti₀ (by positivity) (by nlinarith only [hk1])
  have hD_le_nD : D ≤ L_card * D := by nlinarith only [hL1, hD_pos]
  have hnD_k_le : 10 * L_card * D / k ≤ 10 * (L_card * D) := by
    rw [div_le_iff₀ hk_pos]; nlinarith only [hk1, mul_nonneg hL_nn hD_pos.le]
  have hMn_le : M * L_card ≤ K₀ ^ 2 * (M * L_card / k ^ 2) := by
    calc M * L_card = M * L_card * 1 := (mul_one _).symm
      _ ≤ (M * L_card) * (K₀ ^ 2 / k ^ 2) := mul_le_mul_of_nonneg_left h1_le_K₀_sq (by positivity)
      _ = K₀ ^ 2 * (M * L_card / k ^ 2) := by ring
  have hCST_le : C_ST * (M * L_card / k ^ 3 + L_card / k) ≤
      C_ST * (M * L_card / k ^ 2) + C_ST * (L_card / k) := by
    have h1 : M * L_card / k ^ 3 ≤ M * L_card / k ^ 2 := by
      calc M * L_card / k ^ 3 = (M * L_card) * (1 / k ^ 3) := by ring
        _ ≤ (M * L_card) * (1 / k ^ 2) :=
            mul_le_mul_of_nonneg_left hk_sq_cube (mul_nonneg hM_nn hL_nn)
        _ = M * L_card / k ^ 2 := by ring
    rw [mul_add]; gcongr
  have hsum1 : s_cells + s_sing_tr + s_sm_non + s_sm_good + s_sm_mix ≤
      (4320 * C₁_ln ^ 2 * K₀ ^ 2 + (23 / 40 : ℝ) * K₀ ^ 2) *
        (L_card * Real.sqrt L_card / k ^ 2) +
      (C_ST + K₀ ^ 2) * (M * L_card / k ^ 2) + C_ST * (L_card / k) := by
    linarith only [hs_cells_bd, hs_sing_tr, hs_sm_non, hs_sm_good, hs_sm_mix,
      hCST_le, hD_le_nD, hMn_le, hnD_k_le, hnD_bd]
  have hsum2 : (C_ST + K₀ ^ 2) * (M * L_card / k ^ 2) + C_ST * (L_card / k) ≤
      (C_ST + K₀ ^ 2) * (M * L_card / k ^ 2 + L_card / k) := by
    have hLk : 0 ≤ L_card / k := by positivity
    nlinarith only [hLk, sq_nonneg K₀]
  have hT1 : L_card * Real.sqrt L_card / k ^ 2 ≤ T := by
    have hnn : 0 ≤ M * L_card / k ^ 2 + L_card / k := by positivity
    linarith only [hnn]
  have hT2 : M * L_card / k ^ 2 + L_card / k ≤ T := by
    have hnn : 0 ≤ L_card * Real.sqrt L_card / k ^ 2 := by positivity
    linarith only [hnn]
  have h1_le_C₁ : 1 ≤ C₁_ln ^ 2 := by nlinarith only [hC₁_ln_ge]
  have hK₀_nn : 0 ≤ K₀ ^ 2 := sq_nonneg _
  have hnon_C : s_cells + s_sing_tr + s_sm_non + s_sm_good + s_sm_mix ≤
      (1 / 2 : ℝ) * C_main * T := by
    calc s_cells + s_sing_tr + s_sm_non + s_sm_good + s_sm_mix
        ≤ (4320 * C₁_ln ^ 2 * K₀ ^ 2 + (23 / 40 : ℝ) * K₀ ^ 2) *
            (L_card * Real.sqrt L_card / k ^ 2) +
          (C_ST + K₀ ^ 2) * (M * L_card / k ^ 2 + L_card / k) := by linarith only [hsum1, hsum2]
      _ ≤ (4320 * C₁_ln ^ 2 * K₀ ^ 2 + 1 * K₀ ^ 2) * T + (C_ST + K₀ ^ 2) * T := by
          gcongr; nlinarith only [hT_nn, hK₀_nn]
      _ = (4320 * C₁_ln ^ 2 * K₀ ^ 2 + 2 * K₀ ^ 2 + C_ST) * T := by ring
      _ ≤ (4350 * C₁_ln ^ 2 * K₀ ^ 2 + C_ST + K₀ ^ 2) * T :=
          mul_le_mul_of_nonneg_right (by nlinarith only [h1_le_C₁, hK₀_nn]) hT_nn
      _ ≤ (1 / 2 : ℝ) * C_main * T := mul_le_mul_of_nonneg_right hC_small hT_nn
  have hmain_nn : 0 ≤ C_main * T := mul_nonneg hC_pos.le hT_nn
  linarith only [hS_cov, hnon_C, hs_sing_p, hs_sm_two, hmain_nn]

private lemma small_k_smooth_alg_bounds {C_ST : ℝ} (hC_ST_pos : 0 < C_ST) (hST : STHyp C_ST)
    {L L_sm L_two L_good : Finset (AffineSubspace ℝ (Fin 3 → ℝ))}
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1)
    {M D k : ℕ} (hk : 2 ≤ k)
    (hplane : ∀ (H : AffineSubspace ℝ (Fin 3 → ℝ)), Module.finrank ℝ H.direction = 2 →
      ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦ ℓ ≤ H],
        (L.filter fun ℓ ↦ ℓ ≤ H).card ≤ M)
    (hDR : DRHyp L M)
    {Fs : Finset (MvPolynomial (Fin 3) ℝ)}
    (hFs_irr : ∀ P ∈ Fs, Irreducible P ∧ 1 ≤ P.totalDegree)
    (hdeg_sum : (∑ P ∈ Fs, P.totalDegree) ≤ D)
    {Q_sf : MvPolynomial (Fin 3) ℝ} (hQ_prod : Q_sf = ∏ P ∈ Fs, P)
    (hsmooth_Qsf : ∀ x : Fin 3 → ℝ, eval x Q_sf = 0 →
      (∃ i : Fin 3, eval x (pderiv i Q_sf) ≠ 0) →
      ∃! P ∈ Fs, eval x P = 0 ∧ (∃ i : Fin 3, eval x (pderiv i P) ≠ 0))
    (hfactor : ∀ ℓ : AffineSubspace ℝ (Fin 3 → ℝ), Module.finrank ℝ ℓ.direction = 1 →
      (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y Q_sf = 0} →
      ∃ P ∈ Fs, (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y P = 0})
    (hL_sm_alg : ∀ ℓ ∈ L_sm, ℓ ∈ L ∧ (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y Q_sf = 0})
    (hL_sm_nsing : ∀ ℓ ∈ L_sm,
      ¬ ((ℓ : Set (Fin 3 → ℝ)) ⊆
        {y | eval y Q_sf = 0 ∧ ∀ i : Fin 3, eval y (pderiv i Q_sf) = 0}))
    (hL_good_sub : L_good ⊆ L) (hL_good_sub_sm : L_good ⊆ L_sm)
    (hL_good_mem : ∀ ℓ ∈ L_sm, ℓ ∉ L_two → ℓ ∈ L_good)
    (hL_good_ntwo : ∀ ℓ ∈ L_good, ℓ ∉ L_two)
    (L_P : MvPolynomial (Fin 3) ℝ → Finset (AffineSubspace ℝ (Fin 3 → ℝ)))
    (hL_P_zero : ∀ P ℓ, ℓ ∈ L_P P → (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y P = 0})
    (hL_P_mem : ∀ P ∈ Fs, ∀ ℓ ∈ L_sm,
      (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y P = 0} → ℓ ∈ L_P P)
    (hL_P_disj : (Fs : Set (MvPolynomial (Fin 3) ℝ)).PairwiseDisjoint L_P)
    (hL_two_sub : L_two ⊆ L_sm)
    (hL_two_ex : ∀ ℓ ∈ L_two, ∃ P ∈ Fs, 3 ≤ P.totalDegree ∧ ℓ ∈ L_P P)
    (R_of : MvPolynomial (Fin 3) ℝ → MvPolynomial (Fin 3) ℝ)
    (hR_props : ∀ P ∈ Fs, 3 ≤ P.totalDegree →
      (R_of P).totalDegree ≤ 10 * D ∧
      (∀ x : Fin 3 → ℝ, eval x P = 0 → (∃ i : Fin 3, eval x (pderiv i P) ≠ 0) →
        (∃ ℓ₁ ∈ linesInZeroLocus P, ∃ ℓ₂ ∈ linesInZeroLocus P, ℓ₁ ≠ ℓ₂ ∧ x ∈ ℓ₁ ∧ x ∈ ℓ₂) →
        eval x (R_of P) = 0) ∧
      (∀ ℓ ∈ L_P P, ℓ ∉ L_two → ¬ ((ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y (R_of P) = 0})))
    {S_sm_good S_sm_mixed : Finset (Fin 3 → ℝ)}
    (hS_good : ∀ x ∈ S_sm_good, eval x Q_sf = 0 ∧
      (∃ i : Fin 3, eval x (pderiv i Q_sf) ≠ 0) ∧ k ≤ lineDegree L_good x)
    (hS_mixed : ∀ x ∈ S_sm_mixed, eval x Q_sf = 0 ∧
      (∃ i : Fin 3, eval x (pderiv i Q_sf) ≠ 0) ∧
      (∃ ℓ₁ ∈ L_two, x ∈ ℓ₁) ∧
      (∃ ℓ₂ ∈ L_sm, x ∈ ℓ₂ ∧ ℓ₂ ∉ L_two)) :
    (S_sm_good.card : ℝ) ≤
        C_ST * ((M : ℝ) * (L.card : ℝ) / (k : ℝ) ^ 3 + (L.card : ℝ) / (k : ℝ)) +
        (D : ℝ) + (M : ℝ) * (L.card : ℝ) + 10 * (L.card : ℝ) * (D : ℝ) / (k : ℝ) ∧
      (S_sm_mixed.card : ℝ) ≤ 10 * (L.card : ℝ) * (D : ℝ) := by
  have hsm_bd := card_smooth_nonbad_richPoints_le hC_ST_pos hST hk hL hL_good_sub hplane
    hDR hFs_irr hdeg_sum hQ_prod
    (fun ℓ hℓ ↦ (hL_sm_alg ℓ (hL_good_sub_sm hℓ)).2)
    (fun ℓ hℓ ↦ hL_sm_nsing ℓ (hL_good_sub_sm hℓ))
    R_of (fun P hP h3 ↦ (hR_props P hP h3).2.1)
    (fun P hP h3 ↦ ⟨(hR_props P hP h3).1, fun ℓ hℓ hℓZ ↦ (hR_props P hP h3).2.2 ℓ
      (hL_P_mem P hP ℓ (hL_good_sub_sm hℓ) hℓZ) (hL_good_ntwo ℓ hℓ)⟩)
    hS_good
  have hgood_bd : (S_sm_good.card : ℝ) ≤
      C_ST * ((M : ℝ) * (L.card : ℝ) / (k : ℝ) ^ 3 + (L.card : ℝ) / (k : ℝ)) +
      (D : ℝ) + (M : ℝ) * (L.card : ℝ) + 10 * (L.card : ℝ) * (D : ℝ) / (k : ℝ) := by
    refine hsm_bd.trans ?_
    split_ifs
    · have hML : 0 ≤ (M : ℝ) * (L.card : ℝ) :=
        mul_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg L.card)
      linarith only [hML]
    · exact le_rfl
  have hmixed_bd := small_k_mixed_bound hL hQ_prod hsmooth_Qsf hfactor hL_sm_alg hL_good_sub
    hL_good_mem hL_good_ntwo L_P hL_P_zero hL_P_mem hL_P_disj hL_two_sub hL_two_ex R_of hR_props
    hS_mixed
  exact ⟨hgood_bd, hmixed_bd⟩

private lemma regime_small_k_incidence_core
    {C_ST C₁_ln C_main : ℝ} (hC_ST_pos : 0 < C_ST) (hC₁_ln_ge : 1 ≤ C₁_ln) (hC_pos : 0 < C_main)
    {K₀ : ℕ}
    (hC_small : 4350 * C₁_ln ^ 2 * (K₀ : ℝ) ^ 2 + C_ST + (K₀ : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * C_main)
    (hST : STHyp C_ST)
    {L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))} (hn_gt : 1600 < L.card)
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1)
    {M D k : ℕ} (hk : 2 ≤ k) (hk_lt : k < K₀) (hD_pos : 1 ≤ D)
    (hD_ub : (D : ℝ) ≤ Real.sqrt (L.card : ℝ) / 40)
    (hD_lb : Real.sqrt (L.card : ℝ) / 80 < (D : ℝ))
    (hD2_le : ((D ^ 2 : ℕ) : ℝ) ≤ (1 / 1600 : ℝ) * (L.card : ℝ))
    (h10D2_le : ((10 * D ^ 2 : ℕ) : ℝ) ≤ (1 / 160 : ℝ) * (L.card : ℝ))
    (hplane : ∀ (H : AffineSubspace ℝ (Fin 3 → ℝ)), Module.finrank ℝ H.direction = 2 →
      ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦ ℓ ≤ H],
        (L.filter fun ℓ ↦ ℓ ≤ H).card ≤ M)
    (hDR : DRHyp L M)
    {S : Finset (Fin 3 → ℝ)} (hS_deg : ∀ x ∈ S, k ≤ lineDegree L x)
    {Q : MvPolynomial (Fin 3) ℝ} (hQ_ne : Q ≠ 0) (hQ_deg : Q.totalDegree ≤ D)
    (hQ_comp : Nat.card (ConnectedComponents {y : Fin 3 → ℝ | eval y Q ≠ 0}) ≤ 54 * D ^ 3)
    (hcell_ln : ∀ c : ConnectedComponents {y : Fin 3 → ℝ | eval y Q ≠ 0},
      let _ := Classical.decPred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
        ∃ y ∈ ℓ, ∃ hy : eval y Q ≠ 0, ConnectedComponents.mk ⟨y, hy⟩ = c
      ((L.filter fun ℓ ↦ ∃ y ∈ ℓ, ∃ hy : eval y Q ≠ 0,
        ConnectedComponents.mk ⟨y, hy⟩ = c).card : ℝ) ≤ C₁_ln * (L.card : ℝ) / (D : ℝ) ^ 2)
    (hih : ∀ (L' : Finset (AffineSubspace ℝ (Fin 3 → ℝ))), L'.card < L.card →
      (∀ ℓ ∈ L', Module.finrank ℝ ℓ.direction = 1) →
      (∀ (H : AffineSubspace ℝ (Fin 3 → ℝ)), Module.finrank ℝ H.direction = 2 →
        ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦ ℓ ≤ H],
          (L'.filter fun ℓ ↦ ℓ ≤ H).card ≤ M) →
      DRHyp L' M → ∀ k' : ℕ, 2 ≤ k' →
        (richPointCount L' k' : ℝ) ≤
          C_main * ((L'.card : ℝ) * Real.sqrt (L'.card : ℝ) / (k' : ℝ) ^ 2 +
            (M : ℝ) * (L'.card : ℝ) / (k' : ℝ) ^ 2 + (L'.card : ℝ) / (k' : ℝ))) :
    (S.card : ℝ) ≤
      C_main * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2 +
        (M : ℝ) * (L.card : ℝ) / (k : ℝ) ^ 2 + (L.card : ℝ) / (k : ℝ)) := by
  classical
  obtain ⟨Fs, hFs_irr, _, _, hQsf_deg, hdeg_sum, hzero_eq, _, hsmooth_Qsf, hfactor,
      hL_sing_card⟩ := squarefree_decomposition_and_singular_lines_le hQ_ne hQ_deg L hL
  let Q_sf := ∏ P ∈ Fs, P
  let L_alg := L.filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
    (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y Q_sf = 0}
  let L_non := L \ L_alg
  let L_sing := L.filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
    (ℓ : Set (Fin 3 → ℝ)) ⊆
      {y | eval y Q_sf = 0 ∧ ∀ i : Fin 3, eval y (pderiv i Q_sf) = 0}
  let L_sm := L_alg \ L_sing
  let L_P : MvPolynomial (Fin 3) ℝ → Finset (AffineSubspace ℝ (Fin 3 → ℝ)) := fun P ↦
    L_sm.filter fun ℓ ↦ (ℓ : Set (Fin 3 → ℝ)) ⊆ {y | eval y P = 0}
  have hL_P_disj : (Fs : Set (MvPolynomial (Fin 3) ℝ)).PairwiseDisjoint L_P := by
    intro P₁ hP₁ P₂ hP₂ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro ℓ hℓ₁ hℓ₂
    obtain ⟨hℓsm, hℓZ₁⟩ := Finset.mem_filter.mp hℓ₁
    have hℓZ₂ := (Finset.mem_filter.mp hℓ₂).2
    obtain ⟨hℓalg, hℓns⟩ := Finset.mem_sdiff.mp hℓsm
    have hns : ¬ ((ℓ : Set (Fin 3 → ℝ)) ⊆
        {y | eval y Q_sf = 0 ∧ ∀ i : Fin 3, eval y (pderiv i Q_sf) = 0}) := fun hsub ↦
      hℓns (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hℓalg).1, hsub⟩)
    simp only [Set.subset_def, Set.mem_ofPred_eq, not_forall] at hns
    obtain ⟨y, hyℓ, hnot⟩ := hns
    have hysmooth : ∃ i : Fin 3, eval y (pderiv i (∏ P ∈ Fs, P)) ≠ 0 := by
      by_contra! hall; exact hnot ⟨(Finset.mem_filter.mp hℓalg).2 hyℓ, hall⟩
    exact hne (eq_of_eval_zero_of_smooth y hysmooth hP₁ hP₂ (hℓZ₁ hyℓ) (hℓZ₂ hyℓ))
  obtain ⟨L_two, R_of, hL_two_sub, hL_two_card, hL_two_ex, hR_props⟩ :=
    exists_smooth_high_deg_decomposition hFs_irr hdeg_sum
      (fun ℓ hℓ ↦ hL ℓ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hℓ).1).1)
      L_P (fun _ _ ↦ Finset.filter_subset _ _) (fun _ _ _ hℓ ↦ (Finset.mem_filter.mp hℓ).2)
  have hL_sing_sub : L_sing ⊆ L := Finset.filter_subset _ _
  have hL_two_sub_L : L_two ⊆ L :=
    hL_two_sub.trans (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
  have hL_pos_r : (0 : ℝ) < (L.card : ℝ) := by
    exact_mod_cast Nat.lt_trans (by decide : 0 < 1600) hn_gt
  have hsing_r : (L_sing.card : ℝ) ≤ (1 / 1600 : ℝ) * (L.card : ℝ) :=
    (Nat.cast_le.mpr hL_sing_card).trans hD2_le
  have htwo_r : (L_two.card : ℝ) ≤ (1 / 160 : ℝ) * (L.card : ℝ) :=
    (Nat.cast_le.mpr hL_two_card).trans h10D2_le
  have hL_sing_lt : L_sing.card < L.card := by
    have hlt_r : (L_sing.card : ℝ) < (L.card : ℝ) := by linarith only [hsing_r, hL_pos_r]
    exact_mod_cast hlt_r
  have hL_two_lt : L_two.card < L.card := by
    have hlt_r : (L_two.card : ℝ) < (L.card : ℝ) := by linarith only [htwo_r, hL_pos_r]
    exact_mod_cast hlt_r
  let L_good := L_sm \ L_two
  let S_cells := S.filter fun x ↦ eval x Q ≠ 0
  let S_Z := S \ S_cells
  let S_sing := S_Z.filter fun x ↦ ∀ i : Fin 3, eval x (pderiv i Q_sf) = 0
  let S_sm := S_Z \ S_sing
  let S_sing_trans := S_sing.filter fun x ↦ ∃ ℓ ∈ L \ L_sing, x ∈ ℓ
  let S_sing_pure := S_sing \ S_sing_trans
  let S_sm_non := S_sm.filter fun x ↦ ∃ ℓ ∈ L_non, x ∈ ℓ
  let S_sm_alg := S_sm \ S_sm_non
  let S_sm_two_pure := S_sm_alg.filter fun x ↦ ∀ ℓ ∈ L_sm, x ∈ ℓ → ℓ ∈ L_two
  let S_sm_good := (S_sm_alg \ S_sm_two_pure).filter fun x ↦ ¬ ∃ ℓ ∈ L_two, x ∈ ℓ
  let S_sm_mixed := (S_sm_alg \ S_sm_two_pure) \ S_sm_good
  have hS_cov : S.card ≤ S_cells.card + S_sing_trans.card + S_sing_pure.card +
      S_sm_non.card + S_sm_two_pure.card + S_sm_good.card + S_sm_mixed.card := by
    have h1 : S.card ≤ S_cells.card + S_Z.card := card_le_add_sdiff S S_cells
    have h2 : S_Z.card ≤ S_sing.card + S_sm.card := card_le_add_sdiff S_Z S_sing
    have h3 : S_sing.card ≤ S_sing_trans.card + S_sing_pure.card :=
      card_le_add_sdiff S_sing S_sing_trans
    have h4 : S_sm.card ≤ S_sm_non.card + S_sm_alg.card := card_le_add_sdiff S_sm S_sm_non
    have h5 : S_sm_alg.card ≤ S_sm_two_pure.card + (S_sm_alg \ S_sm_two_pure).card :=
      card_le_add_sdiff S_sm_alg S_sm_two_pure
    have h6 : (S_sm_alg \ S_sm_two_pure).card ≤ S_sm_good.card + S_sm_mixed.card :=
      card_le_add_sdiff (S_sm_alg \ S_sm_two_pure) S_sm_good
    omega
  have hS_cells_bd := regime_small_k_cells_le hL hk
    (fun x hx ↦ hS_deg x (Finset.mem_filter.mp hx).1) hD_pos
    (fun x hx ↦ (Finset.mem_filter.mp hx).2) hQ_comp hcell_ln
  have hS_sing_prop : ∀ x ∈ S_sing_trans,
      eval x Q_sf = 0 ∧ ∀ i : Fin 3, eval x (pderiv i Q_sf) = 0 := fun x hx ↦
    ⟨(hzero_eq x).mp (not_not.mp fun hne ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).2
          (Finset.mem_filter.mpr
            ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1, hne⟩)),
     (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2⟩
  have hS_sing_trans_bd : (S_sing_trans.card : ℝ) ≤ (L.card : ℝ) * (D : ℝ) := by
    have hpt := card_pts_le_of_line_inter_le S_sing_trans (L \ L_sing) le_rfl
      (fun x hx ↦ by
        obtain ⟨ℓ, hℓ, hxℓ⟩ := (Finset.mem_filter.mp hx).2
        rw [lineDegree_def]; exact Finset.card_pos.mpr ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ, hxℓ⟩⟩)
      (fun ℓ hℓ _ ↦ card_singular_pts_inter_line_le hQsf_deg hS_sing_prop
        (hL ℓ (Finset.mem_sdiff.mp hℓ).1) fun hsub ↦
        (Finset.mem_sdiff.mp hℓ).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hℓ).1, hsub⟩))
    have hpt' : (S_sing_trans.card : ℝ) ≤ ((L \ L_sing).card : ℝ) * (D : ℝ) := by
      simpa [div_one, Nat.cast_one] using hpt
    have hsub_L : ((L \ L_sing).card : ℝ) ≤ (L.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    exact hpt'.trans (mul_le_mul_of_nonneg_right hsub_L (Nat.cast_nonneg D))
  have hih_sing := hih L_sing hL_sing_lt (fun ℓ hℓ ↦ hL ℓ (hL_sing_sub hℓ))
    (fun H hH _ ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hL_sing_sub)).trans
      (hplane H hH))
    (fun Q' hQ' hdQ' hnp hF _ ↦
      (Finset.card_le_card (Finset.filter_subset_filter _ hL_sing_sub)).trans
        (hDR Q' hQ' hdQ' hnp hF)) k hk
  have hS_sing_pure_bd := small_k_ih_sub_bound hC_pos (by norm_num : (0 : ℝ) ≤ 1 / 1600)
    hL_sing_sub hL hk hsing_r
    (fun x (hx : x ∈ S_sing_pure) ↦ by
      obtain ⟨hxs, hxnt⟩ := Finset.mem_sdiff.mp hx
      have hdeg := hS_deg x (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxs).1).1
      rw [lineDegree_def] at hdeg ⊢
      exact hdeg.trans (Finset.card_le_card fun ℓ hℓ ↦ by
        obtain ⟨hℓL, hxℓ⟩ := Finset.mem_filter.mp hℓ
        have hℓs : ℓ ∈ L_sing := by
          by_contra hns
          exact hxnt (Finset.mem_filter.mpr ⟨hxs, ℓ, Finset.mem_sdiff.mpr ⟨hℓL, hns⟩, hxℓ⟩)
        exact Finset.mem_filter.mpr ⟨hℓs, hxℓ⟩))
    hih_sing
  have hS_sm_non_bd : (S_sm_non.card : ℝ) ≤ (L.card : ℝ) * (D : ℝ) := by
    have hS_ev : ∀ x ∈ S_sm_non, eval x Q_sf = 0 := fun x hx ↦ by
      have hxZ := Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1
      exact (hzero_eq x).mp (not_not.mp fun hne ↦ hxZ.2 (Finset.mem_filter.mpr ⟨hxZ.1, hne⟩))
    have hpt := card_pts_le_of_line_inter_le S_sm_non L_non le_rfl
      (fun x hx ↦ by
        obtain ⟨ℓ, hℓ, hxℓ⟩ := (Finset.mem_filter.mp hx).2
        rw [lineDegree_def]; exact Finset.card_pos.mpr ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ, hxℓ⟩⟩)
      (fun ℓ hℓ _ ↦ (card_line_inter_finset_le (hL ℓ (Finset.mem_sdiff.mp hℓ).1)
        (fun hsub ↦ (Finset.mem_sdiff.mp hℓ).2 (Finset.mem_filter.mpr
          ⟨(Finset.mem_sdiff.mp hℓ).1, hsub⟩)) S_sm_non hS_ev).trans hQsf_deg)
    have hpt' : (S_sm_non.card : ℝ) ≤ (L_non.card : ℝ) * (D : ℝ) := by
      simpa [div_one, Nat.cast_one] using hpt
    have hnon_sub : (L_non.card : ℝ) ≤ (L.card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    exact hpt'.trans (mul_le_mul_of_nonneg_right hnon_sub (Nat.cast_nonneg D))
  have hS_sm_alg_prop : ∀ x ∈ S_sm_alg, eval x Q_sf = 0 ∧
      (∃ i : Fin 3, eval x (pderiv i Q_sf) ≠ 0) ∧
      (∀ ℓ ∈ L, x ∈ ℓ → ℓ ∈ L_sm) ∧ k ≤ lineDegree L_sm x := by
    intro x hx
    obtain ⟨hxsm, hxnon⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxZ, hxsing⟩ := Finset.mem_sdiff.mp hxsm
    have hxQsf : eval x Q_sf = 0 := (hzero_eq x).mp (not_not.mp fun hne ↦
      (Finset.mem_sdiff.mp hxZ).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxZ).1, hne⟩))
    have hxgrad : ∃ i : Fin 3, eval x (pderiv i Q_sf) ≠ 0 := by
      by_contra! hall; exact hxsing (Finset.mem_filter.mpr ⟨hxZ, hall⟩)
    have hlines_sm : ∀ ℓ ∈ L, x ∈ ℓ → ℓ ∈ L_sm := fun ℓ hℓL hxℓ ↦ by
      have halg : ℓ ∈ L_alg := by
        by_contra hna
        exact hxnon (Finset.mem_filter.mpr ⟨hxsm, ℓ, Finset.mem_sdiff.mpr ⟨hℓL, hna⟩, hxℓ⟩)
      have hnsing : ℓ ∉ L_sing := fun hs ↦ by
        obtain ⟨i₀, hi₀⟩ := hxgrad
        exact hi₀ (((Finset.mem_filter.mp hs).2 hxℓ).2 i₀)
      exact Finset.mem_sdiff.mpr ⟨halg, hnsing⟩
    have hdeg_sm : k ≤ lineDegree L_sm x := by
      have hdeg := hS_deg x (Finset.mem_sdiff.mp hxZ).1
      rw [lineDegree_def] at hdeg ⊢
      exact hdeg.trans (Finset.card_le_card fun ℓ hℓ ↦
        Finset.mem_filter.mpr ⟨hlines_sm ℓ (Finset.mem_filter.mp hℓ).1 (Finset.mem_filter.mp hℓ).2,
          (Finset.mem_filter.mp hℓ).2⟩)
    exact ⟨hxQsf, hxgrad, hlines_sm, hdeg_sm⟩
  have hih_two := hih L_two hL_two_lt (fun ℓ hℓ ↦ hL ℓ (hL_two_sub_L hℓ))
    (fun H hH _ ↦ (Finset.card_le_card (Finset.filter_subset_filter _ hL_two_sub_L)).trans
      (hplane H hH))
    (fun Q' hQ' hdQ' hnp hF _ ↦
      (Finset.card_le_card (Finset.filter_subset_filter _ hL_two_sub_L)).trans
        (hDR Q' hQ' hdQ' hnp hF)) k hk
  have hS_sm_two_bd := small_k_ih_sub_bound hC_pos (by norm_num : (0 : ℝ) ≤ 1 / 160)
    hL_two_sub_L hL hk htwo_r
    (fun x (hx : x ∈ S_sm_two_pure) ↦ by
      obtain ⟨hxalg, htwo⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, _, _, hdeg_sm⟩ := hS_sm_alg_prop x hxalg
      rw [lineDegree_def] at hdeg_sm ⊢
      exact hdeg_sm.trans (Finset.card_le_card fun ℓ hℓ ↦
        Finset.mem_filter.mpr ⟨htwo ℓ (Finset.mem_filter.mp hℓ).1 (Finset.mem_filter.mp hℓ).2,
          (Finset.mem_filter.mp hℓ).2⟩))
    hih_two
  have hL_good_sub : L_good ⊆ L :=
    Finset.sdiff_subset.trans (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
  obtain ⟨hS_sm_good_bd, hS_sm_mixed_bd⟩ := small_k_smooth_alg_bounds hC_ST_pos hST hL hk hplane
    hDR hFs_irr hdeg_sum rfl hsmooth_Qsf hfactor
    (fun ℓ hℓ ↦ Finset.mem_filter.mp (Finset.mem_sdiff.mp hℓ).1)
    (fun ℓ hℓ hsub ↦ (Finset.mem_sdiff.mp hℓ).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hℓ).1).1, hsub⟩))
    hL_good_sub Finset.sdiff_subset (fun ℓ hℓ hntwo ↦ Finset.mem_sdiff.mpr ⟨hℓ, hntwo⟩)
    (fun ℓ hℓ ↦ (Finset.mem_sdiff.mp hℓ).2)
    L_P (fun _ _ hℓ ↦ (Finset.mem_filter.mp hℓ).2)
    (fun _ _ _ hℓ hsub ↦ Finset.mem_filter.mpr ⟨hℓ, hsub⟩)
    hL_P_disj hL_two_sub hL_two_ex R_of hR_props
    (S_sm_good := S_sm_good) (S_sm_mixed := S_sm_mixed)
    (fun x hx ↦ by
      obtain ⟨hx_diff, hxntwo⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxQsf, hxgrad, _, hdeg_sm⟩ := hS_sm_alg_prop x (Finset.mem_sdiff.mp hx_diff).1
      refine ⟨hxQsf, hxgrad, ?_⟩
      rw [lineDegree_def] at hdeg_sm ⊢
      exact hdeg_sm.trans (Finset.card_le_card fun ℓ hℓ ↦ by
        obtain ⟨hℓsm, hxℓ⟩ := Finset.mem_filter.mp hℓ
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hℓsm, fun ht ↦ hxntwo ⟨ℓ, ht, hxℓ⟩⟩, hxℓ⟩))
    (fun x hx ↦ by
      obtain ⟨hx_diff, hx_not_good⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hxalg, hx_not_pure⟩ := Finset.mem_sdiff.mp hx_diff
      obtain ⟨hxQsf, hxgrad, _, _⟩ := hS_sm_alg_prop x hxalg
      refine ⟨hxQsf, hxgrad, ?_, ?_⟩
      · by_contra hnot; exact hx_not_good (Finset.mem_filter.mpr ⟨hx_diff, hnot⟩)
      · by_contra! hall; exact hx_not_pure (Finset.mem_filter.mpr ⟨hxalg, hall⟩))
  have hS_cast : (S.card : ℝ) ≤ (S_cells.card : ℝ) + (S_sing_trans.card : ℝ) +
      (S_sing_pure.card : ℝ) + (S_sm_non.card : ℝ) + (S_sm_two_pure.card : ℝ) +
      (S_sm_good.card : ℝ) + (S_sm_mixed.card : ℝ) := by exact_mod_cast hS_cov
  exact small_k_final_arith hC_ST_pos hC₁_ln_ge hC_pos (by exact_mod_cast (by omega : 1 ≤ L.card))
    (Nat.cast_nonneg _) (by exact_mod_cast hD_pos) (by exact_mod_cast (by omega : 1 ≤ k))
    (by exact_mod_cast hk_lt.le) hC_small hD_ub hD_lb hS_cast hS_cells_bd hS_sing_trans_bd
    hS_sing_pure_bd hS_sm_non_bd hS_sm_two_bd hS_sm_good_bd hS_sm_mixed_bd

/-- Inductive step in the small-`k` regime (`2 ≤ k < K₀`) for 3D line incidences via line
polynomial partitioning at degree `D = ⌊√|L| / 40⌋`. -/
theorem regime_small_k_incidence_step
    {C_ST C₁_ln C_main : ℝ} (hC_ST_pos : 0 < C_ST) (hC₁_ln_ge : 1 ≤ C₁_ln) (hC_pos : 0 < C_main)
    {K₀ : ℕ}
    (hC_small : 4350 * C₁_ln ^ 2 * (K₀ : ℝ) ^ 2 + C_ST + (K₀ : ℝ) ^ 2 ≤ (1 / 2 : ℝ) * C_main)
    (hST : ∀ (H : AffineSubspace ℝ (Fin 3 → ℝ)), Module.finrank ℝ H.direction = 2 →
      ∀ (L_H : Finset (AffineSubspace ℝ (Fin 3 → ℝ))),
        (∀ ℓ ∈ L_H, Module.finrank ℝ ℓ.direction = 1 ∧ ℓ ≤ H) →
        ∀ k : ℕ, 2 ≤ k →
          (richPointCount L_H k : ℝ) ≤
            C_ST * ((L_H.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + (L_H.card : ℝ) / (k : ℝ)))
    (hPart_ln : ∀ (L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))),
      (∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1) →
      ∀ (D : ℕ), 1 ≤ D →
        ∃ Q : MvPolynomial (Fin 3) ℝ, Q ≠ 0 ∧ Q.totalDegree ≤ D ∧
          Nat.card (ConnectedComponents {y : Fin 3 → ℝ | eval y Q ≠ 0}) ≤ 54 * D ^ 3 ∧
          ∀ c : ConnectedComponents {y : Fin 3 → ℝ | eval y Q ≠ 0},
            let _ := Classical.decPred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
              ∃ y ∈ ℓ, ∃ hy : eval y Q ≠ 0, ConnectedComponents.mk ⟨y, hy⟩ = c
            ((L.filter fun ℓ ↦ ∃ y ∈ ℓ, ∃ hy : eval y Q ≠ 0,
              ConnectedComponents.mk ⟨y, hy⟩ = c).card : ℝ) ≤
              C₁_ln * (L.card : ℝ) / (D : ℝ) ^ 2)
    {L : Finset (AffineSubspace ℝ (Fin 3 → ℝ))} (hn_gt : 1600 < L.card)
    (hL : ∀ ℓ ∈ L, Module.finrank ℝ ℓ.direction = 1)
    {M : ℕ}
    (hplane : ∀ (H : AffineSubspace ℝ (Fin 3 → ℝ)), Module.finrank ℝ H.direction = 2 →
      ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦ ℓ ≤ H],
        (L.filter fun ℓ ↦ ℓ ≤ H).card ≤ M)
    (hDR : ∀ (Q : MvPolynomial (Fin 3) ℝ), Irreducible Q → Q.totalDegree = 2 →
      (¬ ∃ v : Fin 3 → ℝ, v ≠ 0 ∧
        ∀ ℓ ∈ linesInZeroLocus Q, ℓ.direction = Submodule.span ℝ {v}) →
      (∃ ℱ₁ ℱ₂ : Set (AffineSubspace ℝ (Fin 3 → ℝ)),
        (∀ ℓ ∈ linesInZeroLocus Q, ℓ ∈ ℱ₁ ∨ ℓ ∈ ℱ₂) ∧
        (∀ ℓ ∈ ℱ₁, Module.finrank ℝ ℓ.direction = 1) ∧
        (∀ ℓ ∈ ℱ₂, Module.finrank ℝ ℓ.direction = 1) ∧
        (∀ ℓ₁ ∈ ℱ₁, ∀ ℓ₂ ∈ ℱ₁, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂) ∧
        (∀ ℓ₁ ∈ ℱ₂, ∀ ℓ₂ ∈ ℱ₂, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂)) →
      ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
        (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | eval y Q = 0}],
      (L.filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
        (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | eval y Q = 0}).card ≤ M)
    {k : ℕ} (hk : 2 ≤ k) (hk_lt : k < K₀)
    (hih : ∀ (L' : Finset (AffineSubspace ℝ (Fin 3 → ℝ))), L'.card < L.card →
      (∀ ℓ ∈ L', Module.finrank ℝ ℓ.direction = 1) →
      (∀ (H : AffineSubspace ℝ (Fin 3 → ℝ)), Module.finrank ℝ H.direction = 2 →
        ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦ ℓ ≤ H],
          (L'.filter fun ℓ ↦ ℓ ≤ H).card ≤ M) →
      (∀ (Q : MvPolynomial (Fin 3) ℝ), Irreducible Q → Q.totalDegree = 2 →
        (¬ ∃ v : Fin 3 → ℝ, v ≠ 0 ∧
          ∀ ℓ ∈ linesInZeroLocus Q, ℓ.direction = Submodule.span ℝ {v}) →
        (∃ ℱ₁ ℱ₂ : Set (AffineSubspace ℝ (Fin 3 → ℝ)),
          (∀ ℓ ∈ linesInZeroLocus Q, ℓ ∈ ℱ₁ ∨ ℓ ∈ ℱ₂) ∧
          (∀ ℓ ∈ ℱ₁, Module.finrank ℝ ℓ.direction = 1) ∧
          (∀ ℓ ∈ ℱ₂, Module.finrank ℝ ℓ.direction = 1) ∧
          (∀ ℓ₁ ∈ ℱ₁, ∀ ℓ₂ ∈ ℱ₁, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂) ∧
          (∀ ℓ₁ ∈ ℱ₂, ∀ ℓ₂ ∈ ℱ₂, ℓ₁ ≠ ℓ₂ → Disjoint (ℓ₁ : Set (Fin 3 → ℝ)) ℓ₂)) →
        ∀ [DecidablePred fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
          (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | eval y Q = 0}],
        (L'.filter fun ℓ : AffineSubspace ℝ (Fin 3 → ℝ) ↦
          (ℓ : Set (Fin 3 → ℝ)) ⊆ {y : Fin 3 → ℝ | eval y Q = 0}).card ≤ M) →
      ∀ k' : ℕ, 2 ≤ k' →
        (richPointCount L' k' : ℝ) ≤
          C_main * ((L'.card : ℝ) * Real.sqrt (L'.card : ℝ) / (k' : ℝ) ^ 2 +
            (M : ℝ) * (L'.card : ℝ) / (k' : ℝ) ^ 2 + (L'.card : ℝ) / (k' : ℝ))) :
    (richPointCount L k : ℝ) ≤
      C_main * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2 +
        (M : ℝ) * (L.card : ℝ) / (k : ℝ) ^ 2 + (L.card : ℝ) / (k : ℝ)) := by
  classical
  have hL_nn : (0 : ℝ) ≤ (L.card : ℝ) := Nat.cast_nonneg _
  have hsqrt_gt : (40 : ℝ) < Real.sqrt (L.card : ℝ) := by
    have h1600 : (40 : ℝ) ^ 2 < (L.card : ℝ) := by exact_mod_cast (by omega : 1600 < L.card)
    calc (40 : ℝ) = Real.sqrt ((40 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt (L.card : ℝ) := Real.sqrt_lt_sqrt (by positivity) h1600
  let S := (intersectionPoints L).filter fun x ↦ 2 ≤ k ∧ k ≤ lineDegree L x
  let D : ℕ := Nat.floor (Real.sqrt (L.card : ℝ) / 40)
  have hD_pos_r : 1 < Real.sqrt (L.card : ℝ) / 40 := by linarith
  have hD_pos : 1 ≤ D := Nat.floor_pos.mpr hD_pos_r.le
  have hD_ub : (D : ℝ) ≤ Real.sqrt (L.card : ℝ) / 40 := Nat.floor_le (by positivity)
  have hD_lb : Real.sqrt (L.card : ℝ) / 80 < (D : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.sqrt (L.card : ℝ) / 40)
    change Real.sqrt (L.card : ℝ) / 40 < (D : ℝ) + 1 at hlt
    have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
    linarith
  have hD2_le : ((D ^ 2 : ℕ) : ℝ) ≤ (1 / 1600 : ℝ) * (L.card : ℝ) := by
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD_ub 2
    have hrt : (Real.sqrt (L.card : ℝ)) ^ 2 = (L.card : ℝ) := Real.sq_sqrt hL_nn
    push_cast; nlinarith
  have h10D2_le : ((10 * D ^ 2 : ℕ) : ℝ) ≤ (1 / 160 : ℝ) * (L.card : ℝ) := by
    push_cast at hD2_le ⊢; linarith
  obtain ⟨Q, hQ_ne, hQ_deg, hQ_comp, hcell_ln⟩ := hPart_ln L hL D hD_pos
  rw [richPointCount_def]
  exact regime_small_k_incidence_core hC_ST_pos hC₁_ln_ge hC_pos hC_small hST hn_gt hL hk hk_lt
    hD_pos hD_ub hD_lb hD2_le h10D2_le hplane hDR
    (fun x hx ↦ (Finset.mem_filter.mp hx).2.2) hQ_ne hQ_deg hQ_comp hcell_ln hih

end PaperLib.PlanarIncidence.PolynomialPartitionCore
