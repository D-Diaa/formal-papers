module

public import PaperLib.Analysis.DyadicTurbulence.CheskidovFunctional

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Cheskidov's Supercritical Finite-Time Blowup Theorem and Scaling-Critical Sharpness

This module proves Cheskidov's supercritical finite-time blowup theorem for the Katz–Pavlović /
Obukhov dyadic shell cascade, together with the unconditional mode-$1$ blowup corollary and the
scaling-critical sharpness theorem at and above $\varepsilon = 1 - \frac{2}{\beta}$.

## Main declarations

* `DyadicModel.cheskidov_blowup_of_large_weighted_data`: Cheskidov's subcritical large-data blowup
  theorem for $\lambda > 1$, $\beta > 3$, and $0 < \varepsilon < 1 - \frac{2}{\beta}$.
* `DyadicModel.cheskidov_mode_one_blowup`: unconditional mode-$1$ blowup corollary valid for all
  $\varepsilon > 0$.
* `DyadicModel.cheskidov_critical_sharpness`: scaling-critical sharpness for every
  $\varepsilon \ge 1 - \frac{2}{\beta}$ and $M \in \mathbb{R}$, exhibiting finitely supported
  initial data with arbitrarily large $H^{\beta \varepsilon}$ norm whose solutions have finite
  $\mathcal{I}_{\lambda, (\varepsilon + 1/3)\beta, T}(u) < \infty$ on every horizon $T \ge 0$.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace DyadicModel

/-! ### Private auxiliary lemmas for Cheskidov's finite-time blowup theorem -/

private lemma summable_initial_linear_of_besov_lt_top {lam beta α σ : ℝ} {a : ℕ → ℝ}
    {u : ℕ → ℝ → ℝ} (hlam : 1 < lam) (hα_lo : -beta / 3 < α) (hα2_lt_σ : α + 2 < σ)
    (hαb_lt_2σ : α + beta < 2 * σ) (hα_lt_σ : α < σ) (hα4b_neg : α + 4 - beta < 0)
    (ha_nonneg : ∀ n : ℕ, 0 ≤ a (n + 1))
    (hu : IsDyadicSolution lam beta 1 a (fun _ _ ↦ 0) u)
    (hunonneg : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ u k t)
    (hfin : spaceTimeBesovIntegral lam σ 1 u < ⊤)
    (hsum_int : Summable
      (fun n : ℕ ↦ lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) * ∫ t in (0 : ℝ)..1, u (n + 1) t ^ 2)) :
    Summable (fun m : ℕ ↦ lam ^ (α * ((m + 1 : ℕ) : ℝ)) * a (m + 1)) := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have hcont : ∀ n : ℕ, ContinuousOn (u (n + 1)) (Icc 0 1) := fun n ↦ (hu.2.1 n).continuousOn
  set c₁ : ℝ := lam ^ (α + beta) - lam ^ ((beta - α) / 2)
  have hc₁_pos : 0 < c₁ := sub_pos.2 (Real.rpow_lt_rpow_of_exponent_lt hlam (by linarith))
  rcases exists_time_summable_sobolev_of_spaceTimeBesov_lt_top hlam0 zero_lt_one hfin
    with ⟨t₁, ht₁, hsum_t₁⟩
  have hsum_lin_t₁ : Summable (fun m : ℕ ↦ lam ^ (α * ((m + 1 : ℕ) : ℝ)) * u (m + 1) t₁) :=
    summable_linear_of_summable_sobolev hlam hα_lt_σ
      (fun m ↦ hunonneg (m + 1) t₁ ⟨le_of_lt ht₁.1, ht₁.2⟩) hsum_t₁
  have hbnd_t₁ := tendsto_boundary_terms_zero hlam hα2_lt_σ hαb_lt_2σ hunonneg hcont hsum_int
    le_rfl (le_of_lt ht₁.1) ht₁.2
  rcases (hbnd_t₁.eventually (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop with ⟨N₀, hN₀⟩
  set S_geom : ℝ := ∑' m : ℕ, lam ^ ((α + 4 - beta) * ((m + 1 : ℕ) : ℝ))
  have hgeom_sum := summable_geom_neg hlam hα4b_neg
  set B_a : ℝ := (∑' m : ℕ, lam ^ (α * ((m + 1 : ℕ) : ℝ)) * u (m + 1) t₁) +
    (t₁ / (2 * c₁)) * S_geom + 1 +
    ∑ m ∈ Finset.range (N₀ + 1), lam ^ (α * ((m + 1 : ℕ) : ℝ)) * a (m + 1)
  have h1 : 0 ≤ ∑' m : ℕ, lam ^ (α * ((m + 1 : ℕ) : ℝ)) * u (m + 1) t₁ :=
    tsum_nonneg fun m ↦ mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _)
      (hunonneg (m + 1) t₁ ⟨le_of_lt ht₁.1, ht₁.2⟩)
  have h2 : 0 ≤ (t₁ / (2 * c₁)) * S_geom :=
    mul_nonneg (div_nonneg (le_of_lt ht₁.1) (by positivity))
      (tsum_nonneg fun _ ↦ Real.rpow_nonneg (le_of_lt hlam0) _)
  have hpref_nn : 0 ≤ ∑ m ∈ Finset.range (N₀ + 1), lam ^ (α * ((m + 1 : ℕ) : ℝ)) * a (m + 1) :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _) (ha_nonneg m)
  refine summable_of_sum_range_le (c := B_a)
    (fun m ↦ mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _) (ha_nonneg m)) fun K ↦ ?_
  cases K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    dsimp only [B_a]; linarith
  | succ N =>
    by_cases hN : N < N₀
    · have hsub : Finset.range (N + 1) ⊆ Finset.range (N₀ + 1) := Finset.range_mono (by omega)
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun m ↦ lam ^ (α * ((m + 1 : ℕ) : ℝ)) * a (m + 1)) fun m _ _ ↦
        mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _) (ha_nonneg m)
      dsimp only [B_a]; linarith
    · have hN_ge : N₀ ≤ N := le_of_not_gt hN
      have hineq := cheskidov_truncated_functional_ineq (α := α) hlam hα_lo hu 0 N
        (Nat.zero_le N) le_rfl (le_of_lt ht₁.1) ht₁.2
      dsimp only at hineq
      have hrhs_split :
          ∑ m ∈ Finset.Ico 0 (N + 1),
            lam ^ (α * ((m + 1 : ℕ) : ℝ)) * (u (m + 1) t₁ - u (m + 1) 0) =
          (∑ m ∈ Finset.range (N + 1), lam ^ (α * ((m + 1 : ℕ) : ℝ)) * u (m + 1) t₁) -
            (∑ m ∈ Finset.range (N + 1), lam ^ (α * ((m + 1 : ℕ) : ℝ)) * a (m + 1)) := by
        rw [Nat.Ico_zero_eq_range]
        simp_rw [mul_sub, hu.2.2.1, Finset.sum_sub_distrib]
      rw [hrhs_split, sub_zero] at hineq
      have hquad_nonneg :
          0 ≤ (c₁ / 2) * ∑ m ∈ Finset.Ico 0 N,
            lam ^ ((α + beta) * ((m + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..t₁, u (m + 1) τ ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦
          mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _)
            (intervalIntegral.integral_nonneg (le_of_lt ht₁.1) fun _ _ ↦ sq_nonneg _))
      have hgeom_mul_le :
          (t₁ / (2 * c₁)) *
            (∑ m ∈ Finset.Ico 0 N, lam ^ ((α + 4 - beta) * ((m + 1 : ℕ) : ℝ))) ≤
            (t₁ / (2 * c₁)) * S_geom := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (le_of_lt ht₁.1) (by positivity))
        rw [Nat.Ico_zero_eq_range]
        exact hgeom_sum.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (le_of_lt hlam0) _
      have hut₁_le :
          ∑ m ∈ Finset.range (N + 1), lam ^ (α * ((m + 1 : ℕ) : ℝ)) * u (m + 1) t₁ ≤
            ∑' m : ℕ, lam ^ (α * ((m + 1 : ℕ) : ℝ)) * u (m + 1) t₁ :=
        hsum_lin_t₁.sum_le_tsum _ fun m _ ↦
          mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _)
            (hunonneg (m + 1) t₁ ⟨le_of_lt ht₁.1, ht₁.2⟩)
      have hbnd_lt := hN₀ N hN_ge
      dsimp only [B_a, c₁] at hineq hquad_nonneg hgeom_mul_le ⊢
      linarith

private lemma cheskidov_majorant_summable_and_bound {lam beta α σ : ℝ} {a : ℕ → ℝ}
    {u : ℕ → ℝ → ℝ} (hlam : 1 < lam) (hαb_lt_2σ : α + beta < 2 * σ)
    (hu : IsDyadicSolution lam beta 1 a (fun _ _ ↦ 0) u)
    (hunonneg : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ u k t)
    (hsum_a_lin : Summable (fun m : ℕ ↦ lam ^ (α * ((m + 1 : ℕ) : ℝ)) * a (m + 1)))
    (hsum_int : Summable
      (fun n : ℕ ↦ lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) * ∫ t in (0 : ℝ)..1, u (n + 1) t ^ 2)) :
    let U_maj : ℕ → ℝ := fun m ↦
      lam ^ (α * ((m + 1 : ℕ) : ℝ)) * a (m + 1) +
      lam ^ ((α + beta) * ((m + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..1, u m τ ^ 2
    Summable U_maj ∧
      ∀ m : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
        lam ^ (α * ((m + 1 : ℕ) : ℝ)) * u (m + 1) t ≤ U_maj m := by
  intro U_maj
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  refine ⟨?_, ?_⟩
  · refine hsum_a_lin.add ?_
    rw [← summable_nat_add_iff 1]
    have hmaj_shift : ∀ r : ℕ,
        lam ^ ((α + beta) * ((r + 2 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..1, u (r + 1) τ ^ 2) ≤
          lam ^ (α + beta) *
            (lam ^ (2 * σ * ((r + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..1, u (r + 1) τ ^ 2) := by
      intro r
      have hexp : lam ^ ((α + beta) * ((r + 2 : ℕ) : ℝ)) ≤
          lam ^ (α + beta) * lam ^ (2 * σ * ((r + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hlam0]
        refine Real.rpow_le_rpow_of_exponent_le (le_of_lt hlam) ?_
        have hr1 : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        have hcast : ((r + 2 : ℕ) : ℝ) = ((r + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]; nlinarith
      calc lam ^ ((α + beta) * ((r + 2 : ℕ) : ℝ)) * (∫ τ in (0 : ℝ)..1, u (r + 1) τ ^ 2)
          ≤ (lam ^ (α + beta) * lam ^ (2 * σ * ((r + 1 : ℕ) : ℝ))) *
              ∫ τ in (0 : ℝ)..1, u (r + 1) τ ^ 2 :=
            mul_le_mul_of_nonneg_right hexp
              (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
        _ = _ := by ring
    exact Summable.of_nonneg_of_le
      (fun r ↦ mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _)
        (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _))
      hmaj_shift (hsum_int.mul_left (lam ^ (α + beta)))
  · intro m t ht
    have heq := hu.2.2.2 m t ht
    have hrhs_le : ∀ τ ∈ Icc (0 : ℝ) t,
        dyadicRhs lam beta (fun _ _ ↦ 0) u m τ ≤
          lam ^ (beta * ((m + 1 : ℕ) : ℝ)) * u m τ ^ 2 := by
      intro τ hτ
      have hτ1 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, le_trans hτ.2 ht.2⟩
      rw [dyadicRhs_def]
      have h1 : 0 ≤ lam ^ (2 * ((m + 1 : ℕ) : ℝ)) * u (m + 1) τ :=
        mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _) (hunonneg (m + 1) τ hτ1)
      have h2 : 0 ≤ lam ^ (beta * ((m + 2 : ℕ) : ℝ)) * u (m + 1) τ * u (m + 2) τ :=
        mul_nonneg
          (mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _) (hunonneg (m + 1) τ hτ1))
          (hunonneg (m + 2) τ hτ1)
      linarith
    have hi_rhs : IntervalIntegrable (dyadicRhs lam beta (fun _ _ ↦ 0) u m) volume 0 t :=
      ((hu.continuousOn_dyadicRhs_zero m).mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hi_up : IntervalIntegrable
        (fun τ ↦ lam ^ (beta * ((m + 1 : ℕ) : ℝ)) * u m τ ^ 2) volume 0 t :=
      (continuousOn_const.mul
        (((hu.continuousOn m).mono (Icc_subset_Icc_right ht.2)).pow 2)).intervalIntegrable_of_Icc
        ht.1
    have hint_le := intervalIntegral.integral_mono_on ht.1 hi_rhs hi_up hrhs_le
    rw [intervalIntegral.integral_const_mul] at hint_le
    have hsub_t1 : ∫ τ in (0 : ℝ)..t, u m τ ^ 2 ≤ ∫ τ in (0 : ℝ)..1, u m τ ^ 2 := by
      have hc2 : ContinuousOn (fun τ ↦ u m τ ^ 2) (Icc 0 1) := (hu.continuousOn m).pow 2
      have h0t : IntervalIntegrable (fun τ ↦ u m τ ^ 2) volume 0 t :=
        (hc2.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have ht1' : IntervalIntegrable (fun τ ↦ u m τ ^ 2) volume t 1 :=
        (hc2.mono (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc ht.2
      have hsp := intervalIntegral.integral_add_adjacent_intervals h0t ht1'
      have h_rem : 0 ≤ ∫ τ in t..1, u m τ ^ 2 :=
        intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ sq_nonneg _
      linarith
    have hut_le : u (m + 1) t ≤
        a (m + 1) + lam ^ (beta * ((m + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..1, u m τ ^ 2 := by
      have hm_le := mul_le_mul_of_nonneg_left hsub_t1
        (Real.rpow_nonneg (le_of_lt hlam0) (beta * ((m + 1 : ℕ) : ℝ)))
      linarith
    calc lam ^ (α * ((m + 1 : ℕ) : ℝ)) * u (m + 1) t
        ≤ lam ^ (α * ((m + 1 : ℕ) : ℝ)) *
            (a (m + 1) + lam ^ (beta * ((m + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..1, u m τ ^ 2) :=
          mul_le_mul_of_nonneg_left hut_le (Real.rpow_nonneg (le_of_lt hlam0) _)
      _ = lam ^ (α * ((m + 1 : ℕ) : ℝ)) * a (m + 1) +
            (lam ^ (α * ((m + 1 : ℕ) : ℝ)) * lam ^ (beta * ((m + 1 : ℕ) : ℝ))) *
              ∫ τ in (0 : ℝ)..1, u m τ ^ 2 := by ring
      _ = U_maj m := by
          dsimp only [U_maj]
          rw [← Real.rpow_add hlam0]; congr 1; congr 1; congr 1; ring

private lemma exists_large_initial_shell {lam s δ M : ℝ} {a : ℕ → ℝ}
    (hlam : 1 < lam) (hδ_pos : 0 < δ) (hM_pos : 0 < M)
    (ha_nonneg : ∀ n : ℕ, 0 ≤ a (n + 1))
    (hE_gt : ENNReal.ofReal M < weightedInitialEnergy lam s a) :
    let C_δ : ℝ := ∑' n : ℕ, lam ^ (-2 * δ * ((n + 1 : ℕ) : ℝ))
    ∃ k₀ : ℕ, Real.sqrt (M / C_δ) * lam ^ (-(s + δ) * ((k₀ + 1 : ℕ) : ℝ)) < a (k₀ + 1) := by
  intro C_δ
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have hsum_δ : Summable (fun n : ℕ ↦ lam ^ (-2 * δ * ((n + 1 : ℕ) : ℝ))) :=
    summable_geom_neg hlam (by linarith)
  have hC_δ_pos : 0 < C_δ := by
    dsimp only [C_δ]
    rw [tsum_geom_neg_eq hlam (by linarith)]
    exact div_pos (Real.rpow_pos_of_pos hlam0 _)
      (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hlam (by linarith)))
  by_contra! hall_le
  have hterm_le : ∀ n : ℕ,
      ENNReal.ofReal (lam ^ (2 * s * ((n + 1 : ℕ) : ℝ)) * a (n + 1) ^ 2) ≤
        ENNReal.ofReal ((M / C_δ) * lam ^ (-2 * δ * ((n + 1 : ℕ) : ℝ))) := by
    intro n
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : a (n + 1) ^ 2 ≤
        (Real.sqrt (M / C_δ) * lam ^ (-(s + δ) * ((n + 1 : ℕ) : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (ha_nonneg n) (hall_le n) 2
    have hrhs_eq :
        lam ^ (2 * s * ((n + 1 : ℕ) : ℝ)) *
          (Real.sqrt (M / C_δ) * lam ^ (-(s + δ) * ((n + 1 : ℕ) : ℝ))) ^ 2 =
          (M / C_δ) * lam ^ (-2 * δ * ((n + 1 : ℕ) : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (le_of_lt hM_pos) (le_of_lt hC_δ_pos)),
        ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul (le_of_lt hlam0)]
      calc lam ^ (2 * s * ((n + 1 : ℕ) : ℝ)) *
              (M / C_δ * lam ^ (-(s + δ) * ((n + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)))
          = (M / C_δ) * (lam ^ (2 * s * ((n + 1 : ℕ) : ℝ)) *
              lam ^ (-(s + δ) * ((n + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))) := by ring
        _ = (M / C_δ) * lam ^ (-2 * δ * ((n + 1 : ℕ) : ℝ)) := by
            congr 1; rw [← Real.rpow_add hlam0]; congr 1; push_cast; ring
    calc lam ^ (2 * s * ((n + 1 : ℕ) : ℝ)) * a (n + 1) ^ 2
        ≤ lam ^ (2 * s * ((n + 1 : ℕ) : ℝ)) *
            (Real.sqrt (M / C_δ) * lam ^ (-(s + δ) * ((n + 1 : ℕ) : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (le_of_lt hlam0) _)
      _ = (M / C_δ) * lam ^ (-2 * δ * ((n + 1 : ℕ) : ℝ)) := hrhs_eq
  have hE_le : weightedInitialEnergy lam s a ≤ ENNReal.ofReal M := by
    rw [weightedInitialEnergy_def]
    calc ∑' n : ℕ, ENNReal.ofReal (lam ^ (2 * s * ((n + 1 : ℕ) : ℝ)) * a (n + 1) ^ 2)
        ≤ ∑' n : ℕ, ENNReal.ofReal ((M / C_δ) * lam ^ (-2 * δ * ((n + 1 : ℕ) : ℝ))) :=
          tsum_le_tsum hterm_le
      _ = ENNReal.ofReal (∑' n : ℕ, (M / C_δ) * lam ^ (-2 * δ * ((n + 1 : ℕ) : ℝ))) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg
            (fun n ↦ mul_nonneg (div_nonneg (le_of_lt hM_pos) (le_of_lt hC_δ_pos))
              (Real.rpow_nonneg (le_of_lt hlam0) _))
            (hsum_δ.mul_left (M / C_δ))]
      _ = ENNReal.ofReal M := by
          rw [tsum_mul_left]
          have hcancel : M / C_δ * C_δ = M := div_mul_cancel₀ M (ne_of_gt hC_δ_pos)
          dsimp only [C_δ] at hcancel
          rw [hcancel]
  exact not_lt_of_ge hE_le hE_gt

private lemma cheskidov_tail_part_ineq {lam beta α : ℝ} {u : ℕ → ℝ → ℝ}
    (hlam : 1 < lam) (hα_lo : -beta / 3 < α) (hαmb_neg : α - beta < 0)
    (hcont : ∀ n : ℕ, ContinuousOn (u (n + 1)) (Icc 0 1))
    (k₀ L : ℕ) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1)
    (hsum_quad : Summable (fun m : ℕ ↦
      lam ^ ((α + beta) * ((m + 1 : ℕ) : ℝ)) * ∫ τ in s₁..s₂, u (m + 1) τ ^ 2)) :
    let c₁ : ℝ := lam ^ (α + beta) - lam ^ ((beta - α) / 2)
    let μ : ℝ := (c₁ / 2) * (1 - lam ^ (α - beta)) * lam ^ ((beta - α) * ((k₀ + 1 : ℕ) : ℝ))
    (∫ τ in s₁..s₂, μ *
      (∑ j ∈ Finset.range L, lam ^ (α * ((k₀ + j + 1 : ℕ) : ℝ)) * u (k₀ + j + 1) τ) ^ 2) ≤
      (c₁ / 2) *
        ∑' j : ℕ,
          lam ^ ((α + beta) * ((k₀ + j + 1 : ℕ) : ℝ)) *
            ∫ τ in s₁..s₂, u (k₀ + j + 1) τ ^ 2 := by
  intro c₁ μ
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have hc₁_pos : 0 < c₁ := sub_pos.2 (Real.rpow_lt_rpow_of_exponent_lt hlam (by linarith))
  have hμ_pos : 0 < μ := mul_pos
    (mul_pos (half_pos hc₁_pos) (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hlam hαmb_neg)))
    (Real.rpow_pos_of_pos hlam0 _)
  set J_part : ℝ → ℝ := fun τ ↦
    ∑ j ∈ Finset.range L, lam ^ (α * ((k₀ + j + 1 : ℕ) : ℝ)) * u (k₀ + j + 1) τ
  have hpt_cs : ∀ τ ∈ Icc s₁ s₂,
      μ * J_part τ ^ 2 ≤
        (c₁ / 2) *
          ∑ j ∈ Finset.range L,
            lam ^ ((α + beta) * ((k₀ + j + 1 : ℕ) : ℝ)) * u (k₀ + j + 1) τ ^ 2 := by
    intro τ _
    have hrewrite : J_part τ =
        ∑ j ∈ Finset.range L,
          lam ^ (((α - beta) / 2) * ((k₀ + j + 1 : ℕ) : ℝ)) *
            (lam ^ (((α + beta) / 2) * ((k₀ + j + 1 : ℕ) : ℝ)) * u (k₀ + j + 1) τ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, ← Real.rpow_add hlam0]; congr 1; congr 1; ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range L)
      (fun j ↦ lam ^ (((α - beta) / 2) * ((k₀ + j + 1 : ℕ) : ℝ)))
      (fun j ↦ lam ^ (((α + beta) / 2) * ((k₀ + j + 1 : ℕ) : ℝ)) * u (k₀ + j + 1) τ)
    rw [← hrewrite] at hcs
    have h1_eq :
        (∑ j ∈ Finset.range L,
          (lam ^ (((α - beta) / 2) * ((k₀ + j + 1 : ℕ) : ℝ))) ^ 2) =
          ∑ j ∈ Finset.range L, lam ^ ((α - beta) * ((k₀ + j + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul (le_of_lt hlam0)]
      congr 1; push_cast; ring
    have h2_eq :
        (∑ j ∈ Finset.range L,
          (lam ^ (((α + beta) / 2) * ((k₀ + j + 1 : ℕ) : ℝ)) * u (k₀ + j + 1) τ) ^ 2) =
          ∑ j ∈ Finset.range L,
            lam ^ ((α + beta) * ((k₀ + j + 1 : ℕ) : ℝ)) * u (k₀ + j + 1) τ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul (le_of_lt hlam0)]
      congr 1; congr 1; push_cast; ring
    rw [h1_eq, h2_eq] at hcs
    have hgeom_part :
        ∑ j ∈ Finset.range L, lam ^ ((α - beta) * ((k₀ + j + 1 : ℕ) : ℝ)) ≤
          lam ^ ((α - beta) * ((k₀ + 1 : ℕ) : ℝ)) / (1 - lam ^ (α - beta)) := by
      rw [← tsum_geom_shift_eq hlam hαmb_neg k₀]
      exact ((summable_geom_neg hlam hαmb_neg).comp_injective
        (add_right_injective k₀)).sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (le_of_lt hlam0) _
    have hμ_cancel :
        μ * (lam ^ ((α - beta) * ((k₀ + 1 : ℕ) : ℝ)) / (1 - lam ^ (α - beta))) = c₁ / 2 := by
      dsimp only [μ]
      have hprod1 :
          lam ^ ((beta - α) * ((k₀ + 1 : ℕ) : ℝ)) *
            lam ^ ((α - beta) * ((k₀ + 1 : ℕ) : ℝ)) = 1 := by
        rw [← Real.rpow_add hlam0]
        have hz : (beta - α) * ((k₀ + 1 : ℕ) : ℝ) +
            (α - beta) * ((k₀ + 1 : ℕ) : ℝ) = 0 := by ring
        rw [hz, Real.rpow_zero]
      have hne : 1 - lam ^ (α - beta) ≠ 0 :=
        ne_of_gt (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hlam hαmb_neg))
      calc (c₁ / 2 * (1 - lam ^ (α - beta)) * lam ^ ((beta - α) * ((k₀ + 1 : ℕ) : ℝ))) *
              (lam ^ ((α - beta) * ((k₀ + 1 : ℕ) : ℝ)) / (1 - lam ^ (α - beta)))
          = (c₁ / 2) *
              (lam ^ ((beta - α) * ((k₀ + 1 : ℕ) : ℝ)) *
                lam ^ ((α - beta) * ((k₀ + 1 : ℕ) : ℝ))) *
              ((1 - lam ^ (α - beta)) / (1 - lam ^ (α - beta))) := by ring
        _ = c₁ / 2 := by rw [hprod1, div_self hne]; ring
    have hq_sum_nonneg :
        0 ≤ ∑ j ∈ Finset.range L,
          lam ^ ((α + beta) * ((k₀ + j + 1 : ℕ) : ℝ)) * u (k₀ + j + 1) τ ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _) (sq_nonneg _)
    calc μ * J_part τ ^ 2
        ≤ μ * ((lam ^ ((α - beta) * ((k₀ + 1 : ℕ) : ℝ)) / (1 - lam ^ (α - beta))) *
            ∑ j ∈ Finset.range L,
              lam ^ ((α + beta) * ((k₀ + j + 1 : ℕ) : ℝ)) * u (k₀ + j + 1) τ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (le_trans hcs (mul_le_mul_of_nonneg_right hgeom_part hq_sum_nonneg)) (le_of_lt hμ_pos)
      _ = (μ * (lam ^ ((α - beta) * ((k₀ + 1 : ℕ) : ℝ)) / (1 - lam ^ (α - beta)))) *
            ∑ j ∈ Finset.range L,
              lam ^ ((α + beta) * ((k₀ + j + 1 : ℕ) : ℝ)) * u (k₀ + j + 1) τ ^ 2 := by ring
      _ = _ := by rw [hμ_cancel]
  have hc_part : ContinuousOn (fun τ ↦ μ * J_part τ ^ 2) (Icc s₁ s₂) :=
    continuousOn_const.mul
      ((continuousOn_finsetSum _ fun j _ ↦
        continuousOn_const.mul ((hcont (k₀ + j)).mono (Icc_subset_Icc hs₁ hs₂))).pow 2)
  have hc_qsum : ContinuousOn
      (fun τ ↦ (c₁ / 2) *
        ∑ j ∈ Finset.range L,
          lam ^ ((α + beta) * ((k₀ + j + 1 : ℕ) : ℝ)) * u (k₀ + j + 1) τ ^ 2) (Icc s₁ s₂) :=
    continuousOn_const.mul
      (continuousOn_finsetSum _ fun j _ ↦
        continuousOn_const.mul (((hcont (k₀ + j)).mono (Icc_subset_Icc hs₁ hs₂)).pow 2))
  have hint_L := intervalIntegral.integral_mono_on hs₁₂
    (hc_part.intervalIntegrable_of_Icc (μ := volume) hs₁₂)
    (hc_qsum.intervalIntegrable_of_Icc (μ := volume) hs₁₂) hpt_cs
  have hrhs_eq :
      (∫ τ in s₁..s₂, (c₁ / 2) *
        ∑ j ∈ Finset.range L,
          lam ^ ((α + beta) * ((k₀ + j + 1 : ℕ) : ℝ)) * u (k₀ + j + 1) τ ^ 2) =
        (c₁ / 2) * ∑ j ∈ Finset.range L,
          lam ^ ((α + beta) * ((k₀ + j + 1 : ℕ) : ℝ)) *
            ∫ τ in s₁..s₂, u (k₀ + j + 1) τ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul]
    · intro j _
      exact (continuousOn_const.mul
        (((hcont (k₀ + j)).mono (Icc_subset_Icc hs₁ hs₂)).pow 2)).intervalIntegrable_of_Icc
        (μ := volume) hs₁₂
  rw [hrhs_eq] at hint_L
  have hle_tsum :
      ∑ j ∈ Finset.range L,
        lam ^ ((α + beta) * ((k₀ + j + 1 : ℕ) : ℝ)) *
          (∫ τ in s₁..s₂, u (k₀ + j + 1) τ ^ 2) ≤
        ∑' j : ℕ,
          lam ^ ((α + beta) * ((k₀ + j + 1 : ℕ) : ℝ)) *
            ∫ τ in s₁..s₂, u (k₀ + j + 1) τ ^ 2 :=
    (hsum_quad.comp_injective (add_right_injective k₀)).sum_le_tsum _ fun j _ ↦
      mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _)
        (intervalIntegral.integral_nonneg hs₁₂ fun _ _ ↦ sq_nonneg _)
  exact le_trans hint_L (mul_le_mul_of_nonneg_left hle_tsum (by positivity))

private lemma cheskidov_tail_quad_ge_sq {lam beta α : ℝ} {U_maj : ℕ → ℝ} {u : ℕ → ℝ → ℝ}
    (hlam : 1 < lam) (hα_lo : -beta / 3 < α) (hαmb_neg : α - beta < 0)
    (hunonneg : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ u k t)
    (hcont : ∀ n : ℕ, ContinuousOn (u (n + 1)) (Icc 0 1))
    (hU_nn : ∀ m : ℕ, 0 ≤ U_maj m)
    (hU_sum : Summable U_maj)
    (hu_le_maj : ∀ m : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
      lam ^ (α * ((m + 1 : ℕ) : ℝ)) * u (m + 1) t ≤ U_maj m)
    (k₀ : ℕ) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1)
    (hsum_quad : Summable (fun m : ℕ ↦
      lam ^ ((α + beta) * ((m + 1 : ℕ) : ℝ)) * ∫ τ in s₁..s₂, u (m + 1) τ ^ 2)) :
    let c₁ : ℝ := lam ^ (α + beta) - lam ^ ((beta - α) / 2)
    let μ : ℝ := (c₁ / 2) * (1 - lam ^ (α - beta)) * lam ^ ((beta - α) * ((k₀ + 1 : ℕ) : ℝ))
    let J : ℝ → ℝ := fun t ↦ ∑' j : ℕ, lam ^ (α * ((k₀ + j + 1 : ℕ) : ℝ)) * u (k₀ + j + 1) t
    (∫ τ in s₁..s₂, μ * J τ ^ 2) ≤
      (c₁ / 2) *
        ∑' j : ℕ,
          lam ^ ((α + beta) * ((k₀ + j + 1 : ℕ) : ℝ)) *
            ∫ τ in s₁..s₂, u (k₀ + j + 1) τ ^ 2 := by
  intro c₁ μ J
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have hc₁_pos : 0 < c₁ := sub_pos.2 (Real.rpow_lt_rpow_of_exponent_lt hlam (by linarith))
  have hμ_pos : 0 < μ := mul_pos
    (mul_pos (half_pos hc₁_pos) (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hlam hαmb_neg)))
    (Real.rpow_pos_of_pos hlam0 _)
  have hU_shift : Summable (fun j : ℕ ↦ U_maj (k₀ + j)) :=
    hU_sum.comp_injective (add_right_injective k₀)
  have hsum_J : ∀ t ∈ Icc (0 : ℝ) 1,
      Summable (fun j : ℕ ↦ lam ^ (α * ((k₀ + j + 1 : ℕ) : ℝ)) * u (k₀ + j + 1) t) := fun t ht ↦
    Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _) (hunonneg (k₀ + j + 1) t ht))
      (fun j ↦ hu_le_maj (k₀ + j) t ht) hU_shift
  have hJ_cont : ContinuousOn J (Icc 0 1) := by
    refine continuousOn_tsum (fun j ↦ continuousOn_const.mul (hcont (k₀ + j))) hU_shift
      fun j t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _) (hunonneg (k₀ + j + 1) t ht))]
    exact hu_le_maj (k₀ + j) t ht
  set J_part : ℕ → ℝ → ℝ := fun L τ ↦
    ∑ j ∈ Finset.range L, lam ^ (α * ((k₀ + j + 1 : ℕ) : ℝ)) * u (k₀ + j + 1) τ
  have hunif_J : TendstoUniformlyOn J_part J atTop (Icc 0 1) := by
    refine tendstoUniformlyOn_tsum_nat hU_shift fun j t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _) (hunonneg (k₀ + j + 1) t ht))]
    exact hu_le_maj (k₀ + j) t ht
  have htend_int : Tendsto (fun L : ℕ ↦ ∫ τ in s₁..s₂, μ * J_part L τ ^ 2)
      atTop (𝓝 (∫ τ in s₁..s₂, μ * J τ ^ 2)) :=
    Metric.tendsto_nhds.2 fun ε hε ↦ by
      set B_J : ℝ := ∑' j : ℕ, U_maj (k₀ + j)
      have hBJ_nn : 0 ≤ B_J := tsum_nonneg fun j ↦ hU_nn (k₀ + j)
      set D : ℝ := μ * (2 * B_J + 1) + 1
      have hD_pos : 0 < D := by positivity
      set η : ℝ := min 1 (ε / (2 * D))
      have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif_J η hη_pos] with L hL
      have hcL : ContinuousOn (fun τ ↦ μ * J_part L τ ^ 2) (Icc s₁ s₂) :=
        continuousOn_const.mul ((continuousOn_finsetSum _ fun j _ ↦
          continuousOn_const.mul ((hcont (k₀ + j)).mono (Icc_subset_Icc hs₁ hs₂))).pow 2)
      have hcJ : ContinuousOn (fun τ ↦ μ * J τ ^ 2) (Icc s₁ s₂) :=
        continuousOn_const.mul ((hJ_cont.mono (Icc_subset_Icc hs₁ hs₂)).pow 2)
      rw [Real.dist_eq, ← intervalIntegral.integral_sub
        (hcL.intervalIntegrable_of_Icc (μ := volume) hs₁₂)
        (hcJ.intervalIntegrable_of_Icc (μ := volume) hs₁₂)]
      have hpt : ∀ τ ∈ Icc s₁ s₂, |μ * J_part L τ ^ 2 - μ * J τ ^ 2| ≤ D * η := fun τ hτ ↦ by
        have hτ01 : τ ∈ Icc (0 : ℝ) 1 := ⟨le_trans hs₁ hτ.1, le_trans hτ.2 hs₂⟩
        have hd : |J_part L τ - J τ| < η := by
          simpa [Real.dist_eq, abs_sub_comm] using hL τ hτ01
        have hJL0 : 0 ≤ J_part L τ := Finset.sum_nonneg fun j _ ↦
          mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _) (hunonneg (k₀ + j + 1) τ hτ01)
        have hJ0 : 0 ≤ J τ := tsum_nonneg fun j ↦
          mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _) (hunonneg (k₀ + j + 1) τ hτ01)
        have hJB : J τ ≤ B_J :=
          (hsum_J τ hτ01).tsum_le_tsum (fun j ↦ hu_le_maj (k₀ + j) τ hτ01) hU_shift
        have hsum_le : |J_part L τ + J τ| ≤ 2 * B_J + 1 := by
          rw [abs_of_nonneg (by linarith)]
          linarith [(abs_sub_lt_iff.1 hd).1, min_le_left 1 (ε / (2 * D))]
        rw [show μ * J_part L τ ^ 2 - μ * J τ ^ 2 =
            μ * ((J_part L τ + J τ) * (J_part L τ - J τ)) by ring,
          abs_mul, abs_of_pos hμ_pos, abs_mul]
        have hmul1 : |J_part L τ + J τ| * |J_part L τ - J τ| ≤ (2 * B_J + 1) * η :=
          mul_le_mul hsum_le (le_of_lt hd) (abs_nonneg _) (by positivity)
        have hmul2 : μ * (|J_part L τ + J τ| * |J_part L τ - J τ|) ≤ μ * ((2 * B_J + 1) * η) :=
          mul_le_mul_of_nonneg_left hmul1 (le_of_lt hμ_pos)
        have hmul3 : μ * ((2 * B_J + 1) * η) ≤ D * η := by
          dsimp only [D]; nlinarith
        exact le_trans hmul2 hmul3
      calc |∫ τ in s₁..s₂, (μ * J_part L τ ^ 2 - μ * J τ ^ 2)|
          ≤ ∫ _ in s₁..s₂, D * η ∂volume := le_trans
            (intervalIntegral.abs_integral_le_integral_abs hs₁₂)
            (intervalIntegral.integral_mono_on hs₁₂
              ((hcL.sub hcJ).abs.intervalIntegrable_of_Icc (μ := volume) hs₁₂)
              (intervalIntegrable_const (μ := volume)) hpt)
        _ = (s₂ - s₁) * (D * η) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ 1 * (D * (ε / (2 * D))) := mul_le_mul (by linarith)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hD_pos))
            (by positivity) zero_le_one
        _ = ε / 2 := by field_simp [ne_of_gt hD_pos]
        _ < ε := half_lt_self hε
  exact le_of_tendsto htend_int (Eventually.of_forall fun L ↦
    cheskidov_tail_part_ineq hlam hα_lo hαmb_neg hcont k₀ L hs₁ hs₁₂ hs₂ hsum_quad)

private lemma cheskidov_tail_riccati_ineq {lam beta α σ : ℝ} {a U_maj : ℕ → ℝ} {u : ℕ → ℝ → ℝ}
    (hlam : 1 < lam) (hα_lo : -beta / 3 < α) (hα2_lt_σ : α + 2 < σ)
    (hαb_lt_2σ : α + beta < 2 * σ) (hα4b_neg : α + 4 - beta < 0) (hαmb_neg : α - beta < 0)
    (hu : IsDyadicSolution lam beta 1 a (fun _ _ ↦ 0) u)
    (hunonneg : ∀ k : ℕ, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ u k t)
    (hsum_int : Summable
      (fun n : ℕ ↦ lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) * ∫ t in (0 : ℝ)..1, u (n + 1) t ^ 2))
    (hU_nn : ∀ m : ℕ, 0 ≤ U_maj m)
    (hU_sum : Summable U_maj)
    (hu_le_maj : ∀ m : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
      lam ^ (α * ((m + 1 : ℕ) : ℝ)) * u (m + 1) t ≤ U_maj m)
    (k₀ : ℕ) :
    let c₁ : ℝ := lam ^ (α + beta) - lam ^ ((beta - α) / 2)
    let μ : ℝ := (c₁ / 2) * (1 - lam ^ (α - beta)) * lam ^ ((beta - α) * ((k₀ + 1 : ℕ) : ℝ))
    let K : ℝ := (1 / (2 * c₁ * (1 - lam ^ (α + 4 - beta)))) *
      lam ^ ((α + 4 - beta) * ((k₀ + 1 : ℕ) : ℝ))
    let J : ℝ → ℝ := fun t ↦ ∑' j : ℕ, lam ^ (α * ((k₀ + j + 1 : ℕ) : ℝ)) * u (k₀ + j + 1) t
    ContinuousOn J (Icc 0 1) ∧
      ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ 1 →
        (∫ τ in s₁..s₂, (μ * J τ ^ 2 - K)) ≤ J s₂ - J s₁ := by
  intro c₁ μ K J
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have hc₁_pos : 0 < c₁ := sub_pos.2 (Real.rpow_lt_rpow_of_exponent_lt hlam (by linarith))
  have hcont : ∀ n : ℕ, ContinuousOn (u (n + 1)) (Icc 0 1) := fun n ↦ (hu.2.1 n).continuousOn
  have hU_shift : Summable (fun j : ℕ ↦ U_maj (k₀ + j)) :=
    hU_sum.comp_injective (add_right_injective k₀)
  have hsum_J : ∀ t ∈ Icc (0 : ℝ) 1,
      Summable (fun j : ℕ ↦ lam ^ (α * ((k₀ + j + 1 : ℕ) : ℝ)) * u (k₀ + j + 1) t) := fun t ht ↦
    Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _) (hunonneg (k₀ + j + 1) t ht))
      (fun j ↦ hu_le_maj (k₀ + j) t ht) hU_shift
  have hJ_cont : ContinuousOn J (Icc 0 1) := by
    refine continuousOn_tsum (fun j ↦ continuousOn_const.mul (hcont (k₀ + j))) hU_shift
      fun j t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _) (hunonneg (k₀ + j + 1) t ht))]
    exact hu_le_maj (k₀ + j) t ht
  refine ⟨hJ_cont, fun s₁ s₂ hs₁ hs₁₂ hs₂ ↦ ?_⟩
  have hsum_quad : Summable (fun m : ℕ ↦
      lam ^ ((α + beta) * ((m + 1 : ℕ) : ℝ)) * ∫ τ in s₁..s₂, u (m + 1) τ ^ 2) := by
    refine Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _)
        (intervalIntegral.integral_nonneg hs₁₂ fun _ _ ↦ sq_nonneg _))
      (fun m ↦ ?_) hsum_int
    have hexp : lam ^ ((α + beta) * ((m + 1 : ℕ) : ℝ)) ≤ lam ^ (2 * σ * ((m + 1 : ℕ) : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le (le_of_lt hlam) ?_
      have hm1 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsub_sq : ∫ τ in s₁..s₂, u (m + 1) τ ^ 2 ≤ ∫ τ in (0 : ℝ)..1, u (m + 1) τ ^ 2 := by
      have hc : ContinuousOn (fun τ ↦ u (m + 1) τ ^ 2) (Icc 0 1) := (hcont m).pow 2
      have h01 : IntervalIntegrable (fun τ ↦ u (m + 1) τ ^ 2) volume 0 s₁ :=
        (hc.mono (Icc_subset_Icc_right (le_trans hs₁₂ hs₂))).intervalIntegrable_of_Icc hs₁
      have h12 : IntervalIntegrable (fun τ ↦ u (m + 1) τ ^ 2) volume s₁ s₂ :=
        (hc.mono (Icc_subset_Icc hs₁ hs₂)).intervalIntegrable_of_Icc hs₁₂
      have h21 : IntervalIntegrable (fun τ ↦ u (m + 1) τ ^ 2) volume s₂ 1 :=
        (hc.mono (Icc_subset_Icc_left (le_trans hs₁ hs₁₂))).intervalIntegrable_of_Icc hs₂
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals h01 h12
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals (h01.trans h12) h21
      have hl : 0 ≤ ∫ τ in (0 : ℝ)..s₁, u (m + 1) τ ^ 2 :=
        intervalIntegral.integral_nonneg hs₁ fun _ _ ↦ sq_nonneg _
      have hr : 0 ≤ ∫ τ in s₂..1, u (m + 1) τ ^ 2 :=
        intervalIntegral.integral_nonneg hs₂ fun _ _ ↦ sq_nonneg _
      linarith
    exact mul_le_mul hexp hsub_sq
      (intervalIntegral.integral_nonneg hs₁₂ fun _ _ ↦ sq_nonneg _)
      (Real.rpow_nonneg (le_of_lt hlam0) _)
  have ht_quad := (tendsto_sum_Ico_tsum hsum_quad k₀).const_mul (c₁ / 2)
  have ht_geom := (tendsto_sum_Ico_tsum (summable_geom_neg hlam hα4b_neg) k₀).const_mul
    ((s₂ - s₁) / (2 * c₁))
  have ht_bnd := tendsto_boundary_terms_zero hlam hα2_lt_σ hαb_lt_2σ hunonneg hcont hsum_int
    hs₁ hs₁₂ hs₂
  have ht_lhs := (ht_quad.sub ht_geom).sub ht_bnd
  have hdiff_sum : Summable (fun m : ℕ ↦
      lam ^ (α * ((m + 1 : ℕ) : ℝ)) * (u (m + 1) s₂ - u (m + 1) s₁)) := by
    have hs₂_sum : Summable (fun m : ℕ ↦ lam ^ (α * ((m + 1 : ℕ) : ℝ)) * u (m + 1) s₂) :=
      Summable.of_nonneg_of_le
        (fun m ↦ mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _)
          (hunonneg (m + 1) s₂ ⟨le_trans hs₁ hs₁₂, hs₂⟩))
        (fun m ↦ hu_le_maj m s₂ ⟨le_trans hs₁ hs₁₂, hs₂⟩) hU_sum
    have hs₁_sum : Summable (fun m : ℕ ↦ lam ^ (α * ((m + 1 : ℕ) : ℝ)) * u (m + 1) s₁) :=
      Summable.of_nonneg_of_le
        (fun m ↦ mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _)
          (hunonneg (m + 1) s₁ ⟨hs₁, le_trans hs₁₂ hs₂⟩))
        (fun m ↦ hu_le_maj m s₁ ⟨hs₁, le_trans hs₁₂ hs₂⟩) hU_sum
    exact (hs₂_sum.sub hs₁_sum).congr fun m ↦ (mul_sub _ _ _).symm
  have ht_rhs : Tendsto (fun N : ℕ ↦
      ∑ m ∈ Finset.Ico k₀ (N + 1),
        lam ^ (α * ((m + 1 : ℕ) : ℝ)) * (u (m + 1) s₂ - u (m + 1) s₁))
      atTop (𝓝 (J s₂ - J s₁)) := by
    have ht := (tendsto_sum_Ico_tsum hdiff_sum k₀).comp (tendsto_add_atTop_nat 1)
    have htsum_eq :
        (∑' j : ℕ,
          lam ^ (α * ((k₀ + j + 1 : ℕ) : ℝ)) * (u (k₀ + j + 1) s₂ - u (k₀ + j + 1) s₁)) =
          J s₂ - J s₁ := by
      simp_rw [mul_sub]
      exact Summable.tsum_sub (hsum_J s₂ ⟨le_trans hs₁ hs₁₂, hs₂⟩)
        (hsum_J s₁ ⟨hs₁, le_trans hs₁₂ hs₂⟩)
    rwa [htsum_eq] at ht
  have hlim_ineq :
      (c₁ / 2) *
          (∑' j : ℕ,
            lam ^ ((α + beta) * ((k₀ + j + 1 : ℕ) : ℝ)) *
              ∫ τ in s₁..s₂, u (k₀ + j + 1) τ ^ 2) -
        ((s₂ - s₁) / (2 * c₁)) *
          (∑' j : ℕ, lam ^ ((α + 4 - beta) * ((k₀ + j + 1 : ℕ) : ℝ))) - 0 ≤
        J s₂ - J s₁ := by
    refine le_of_tendsto_of_tendsto ht_lhs ht_rhs ?_
    filter_upwards [eventually_ge_atTop k₀] with N hN
    have hineq := cheskidov_truncated_functional_ineq (α := α) hlam hα_lo hu k₀ N hN hs₁ hs₁₂ hs₂
    dsimp only [c₁] at hineq ⊢
    linarith
  have hK_term :
      ((s₂ - s₁) / (2 * c₁)) *
        (∑' j : ℕ, lam ^ ((α + 4 - beta) * ((k₀ + j + 1 : ℕ) : ℝ))) = (s₂ - s₁) * K := by
    rw [tsum_geom_shift_eq hlam hα4b_neg k₀]
    dsimp only [K]
    field_simp [ne_of_gt hc₁_pos,
      ne_of_gt (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hlam hα4b_neg))]
  have hquad_ge := cheskidov_tail_quad_ge_sq hlam hα_lo hαmb_neg hunonneg hcont hU_nn hU_sum
    hu_le_maj k₀ hs₁ hs₁₂ hs₂ hsum_quad
  dsimp only [c₁, μ, J] at hquad_ge ⊢
  have hint_split :
      (∫ τ in s₁..s₂, (μ * J τ ^ 2 - K)) =
        (∫ τ in s₁..s₂, μ * J τ ^ 2) - (s₂ - s₁) * K := by
    have hcJ : ContinuousOn (fun τ ↦ μ * J τ ^ 2) (Icc s₁ s₂) :=
      continuousOn_const.mul ((hJ_cont.mono (Icc_subset_Icc hs₁ hs₂)).pow 2)
    rw [intervalIntegral.integral_sub (hcJ.intervalIntegrable_of_Icc (μ := volume) hs₁₂)
      (intervalIntegrable_const (μ := volume)), intervalIntegral.integral_const, smul_eq_mul]
  dsimp only [c₁, μ, K, J] at hint_split hK_term hlim_ineq ⊢
  linarith

private lemma cheskidov_riccati_thresholds {lam beta α s c₂ K_α C_δ M : ℝ}
    {a : ℕ → ℝ} {u : ℕ → ℝ → ℝ} (hlam : 1 < lam) (hs_lt : s < beta - 2)
    (hc₂_pos : 0 < c₂) (hK_α_pos : 0 < K_α) (hC_δ_pos : 0 < C_δ) (hM_pos : 0 < M)
    (hM_ge1 : 8 * C_δ * K_α / c₂ ≤ M) (hM_ge2 : 16 * C_δ / c₂ ^ 2 ≤ M)
    (hu0 : ∀ n : ℕ, u (n + 1) 0 = a (n + 1))
    (hunonneg0 : ∀ k : ℕ, 0 ≤ u k 0)
    (k₀ : ℕ)
    (hsum_J0 : Summable (fun j : ℕ ↦ lam ^ (α * ((k₀ + j + 1 : ℕ) : ℝ)) * u (k₀ + j + 1) 0))
    (hk₀ : Real.sqrt (M / C_δ) *
      lam ^ (-(s + (beta - 2 - s) / 2) * ((k₀ + 1 : ℕ) : ℝ)) < a (k₀ + 1)) :
    let μ : ℝ := c₂ * lam ^ ((beta - α) * ((k₀ + 1 : ℕ) : ℝ))
    let K : ℝ := K_α * lam ^ ((α + 4 - beta) * ((k₀ + 1 : ℕ) : ℝ))
    let J0 : ℝ := ∑' j : ℕ, lam ^ (α * ((k₀ + j + 1 : ℕ) : ℝ)) * u (k₀ + j + 1) 0
    2 * K ≤ μ * (J0 / 2) ^ 2 ∧ 1 ≤ μ * (J0 / 2) / 2 := by
  intro μ K J0
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  set δ : ℝ := (beta - 2 - s) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hμ_pos : 0 < μ := mul_pos hc₂_pos (Real.rpow_pos_of_pos hlam0 _)
  have hK_pos : 0 < K := mul_pos hK_α_pos (Real.rpow_pos_of_pos hlam0 _)
  have hhalf_J0_gt :
      (1 / 2) * Real.sqrt (M / C_δ) * lam ^ ((α - s - δ) * ((k₀ + 1 : ℕ) : ℝ)) < J0 / 2 := by
    have hle_single : lam ^ (α * ((k₀ + 1 : ℕ) : ℝ)) * a (k₀ + 1) ≤ J0 := by
      have hterm0 : lam ^ (α * ((k₀ + 0 + 1 : ℕ) : ℝ)) * u (k₀ + 0 + 1) 0 =
          lam ^ (α * ((k₀ + 1 : ℕ) : ℝ)) * a (k₀ + 1) := by simp [hu0]
      rw [← hterm0]
      exact hsum_J0.le_tsum 0 fun j _ ↦
        mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _) (hunonneg0 (k₀ + j + 1))
    have hlt_a := mul_lt_mul_of_pos_left hk₀ (Real.rpow_pos_of_pos hlam0 (α * ((k₀ + 1 : ℕ) : ℝ)))
    have hJ0_gt := lt_of_lt_of_le hlt_a hle_single
    have hcomb :
        lam ^ (α * ((k₀ + 1 : ℕ) : ℝ)) *
          (Real.sqrt (M / C_δ) * lam ^ (-(s + δ) * ((k₀ + 1 : ℕ) : ℝ))) =
          Real.sqrt (M / C_δ) * lam ^ ((α - s - δ) * ((k₀ + 1 : ℕ) : ℝ)) := by
      calc lam ^ (α * ((k₀ + 1 : ℕ) : ℝ)) *
              (Real.sqrt (M / C_δ) * lam ^ (-(s + δ) * ((k₀ + 1 : ℕ) : ℝ)))
          = Real.sqrt (M / C_δ) *
              (lam ^ (α * ((k₀ + 1 : ℕ) : ℝ)) *
                lam ^ (-(s + δ) * ((k₀ + 1 : ℕ) : ℝ))) := by ring
        _ = _ := by rw [← Real.rpow_add hlam0]; congr 1; congr 1; ring
    dsimp only [δ] at hcomb ⊢
    rw [hcomb] at hJ0_gt
    linarith
  refine ⟨?_, ?_⟩
  · have hsq_gt :
        ((1 / 2) * Real.sqrt (M / C_δ) * lam ^ ((α - s - δ) * ((k₀ + 1 : ℕ) : ℝ))) ^ 2 <
          (J0 / 2) ^ 2 :=
      pow_lt_pow_left₀ hhalf_J0_gt (by positivity) (by omega)
    have hprod_eq :
        μ * ((1 / 2) * Real.sqrt (M / C_δ) * lam ^ ((α - s - δ) * ((k₀ + 1 : ℕ) : ℝ))) ^ 2 =
          (c₂ * M / (4 * C_δ * K_α) * lam ^ (2 * δ * ((k₀ + 1 : ℕ) : ℝ))) * K := by
      dsimp only [μ, K, δ]
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (le_of_lt hM_pos) (le_of_lt hC_δ_pos)),
        ← Real.rpow_natCast (lam ^ _), ← Real.rpow_mul (le_of_lt hlam0)]
      have hexp :
          lam ^ ((beta - α) * ((k₀ + 1 : ℕ) : ℝ)) *
            lam ^ ((α - s - (beta - 2 - s) / 2) * ((k₀ + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) =
            lam ^ (2 * ((beta - 2 - s) / 2) * ((k₀ + 1 : ℕ) : ℝ)) *
              lam ^ ((α + 4 - beta) * ((k₀ + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hlam0, ← Real.rpow_add hlam0]
        congr 1; push_cast; ring
      calc c₂ * lam ^ ((beta - α) * ((k₀ + 1 : ℕ) : ℝ)) *
              ((1 / 2) ^ 2 * (M / C_δ) *
                lam ^ ((α - s - (beta - 2 - s) / 2) * ((k₀ + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)))
          = (c₂ * (1 / 2) ^ 2 * (M / C_δ)) *
              (lam ^ ((beta - α) * ((k₀ + 1 : ℕ) : ℝ)) *
                lam ^ ((α - s - (beta - 2 - s) / 2) * ((k₀ + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))) := by
            ring
        _ = (c₂ * (1 / 2) ^ 2 * (M / C_δ)) *
              (lam ^ (2 * ((beta - 2 - s) / 2) * ((k₀ + 1 : ℕ) : ℝ)) *
                lam ^ ((α + 4 - beta) * ((k₀ + 1 : ℕ) : ℝ))) := by rw [hexp]
        _ = _ := by
            field_simp [ne_of_gt hC_δ_pos, ne_of_gt hK_α_pos]
            ring
    have hcoef_ge2 : 2 ≤ c₂ * M / (4 * C_δ * K_α) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : 8 * C_δ * K_α ≤ c₂ * M := by
        have := (div_le_iff₀ hc₂_pos).1 hM_ge1
        linarith
      linarith
    have hpow_ge1 : 1 ≤ lam ^ (2 * δ * ((k₀ + 1 : ℕ) : ℝ)) :=
      Real.one_le_rpow (le_of_lt hlam)
        (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hδ_pos)) (Nat.cast_nonneg _))
    have hfac_ge2 : 2 ≤ c₂ * M / (4 * C_δ * K_α) * lam ^ (2 * δ * ((k₀ + 1 : ℕ) : ℝ)) :=
      le_trans hcoef_ge2 (le_mul_of_one_le_right (le_trans (by norm_num) hcoef_ge2) hpow_ge1)
    have hlt_μJ :
        (c₂ * M / (4 * C_δ * K_α) * lam ^ (2 * δ * ((k₀ + 1 : ℕ) : ℝ))) * K <
          μ * (J0 / 2) ^ 2 := by
      rw [← hprod_eq]
      exact mul_lt_mul_of_pos_left hsq_gt hμ_pos
    exact le_of_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hfac_ge2 (le_of_lt hK_pos)) hlt_μJ)
  · have hdiv_ge : 16 / c₂ ^ 2 ≤ M / C_δ := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hc₂_pos) hC_δ_pos]
      have := (div_le_iff₀ (sq_pos_of_pos hc₂_pos)).1 hM_ge2
      linarith
    have hsqrt_ge : 4 / c₂ ≤ Real.sqrt (M / C_δ) := by
      have h4_eq : 4 / c₂ = Real.sqrt (16 / c₂ ^ 2) := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_sq (le_of_lt hc₂_pos),
          show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4_eq]
      exact Real.sqrt_le_sqrt hdiv_ge
    have hprod_ge :
        1 ≤ μ * ((1 / 2) * Real.sqrt (M / C_δ) * lam ^ ((α - s - δ) * ((k₀ + 1 : ℕ) : ℝ))) / 2 := by
      dsimp only [μ]
      have hexp_comb :
          lam ^ ((beta - α) * ((k₀ + 1 : ℕ) : ℝ)) *
            lam ^ ((α - s - δ) * ((k₀ + 1 : ℕ) : ℝ)) =
            lam ^ ((beta - s - δ) * ((k₀ + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hlam0]; congr 1; ring
      have hbs : 0 < beta - s - δ := by dsimp only [δ]; linarith
      have hexp_ge1 : 1 ≤ lam ^ ((beta - s - δ) * ((k₀ + 1 : ℕ) : ℝ)) :=
        Real.one_le_rpow (le_of_lt hlam) (mul_nonneg (le_of_lt hbs) (Nat.cast_nonneg _))
      have hc2_sqrt : 1 ≤ c₂ * Real.sqrt (M / C_δ) / 4 := by
        have hm := mul_le_mul_of_nonneg_left hsqrt_ge (le_of_lt hc₂_pos)
        have hc_eq : c₂ * (4 / c₂) = 4 := mul_div_cancel₀ 4 (ne_of_gt hc₂_pos)
        linarith
      calc (1 : ℝ)
          ≤ (c₂ * Real.sqrt (M / C_δ) / 4) *
              lam ^ ((beta - s - δ) * ((k₀ + 1 : ℕ) : ℝ)) :=
            one_le_mul_of_one_le_of_one_le hc2_sqrt hexp_ge1
        _ = (c₂ * Real.sqrt (M / C_δ) / 4) *
              (lam ^ ((beta - α) * ((k₀ + 1 : ℕ) : ℝ)) *
                lam ^ ((α - s - δ) * ((k₀ + 1 : ℕ) : ℝ))) := by rw [hexp_comb]
        _ = c₂ * lam ^ ((beta - α) * ((k₀ + 1 : ℕ) : ℝ)) *
              ((1 / 2) * Real.sqrt (M / C_δ) * lam ^ ((α - s - δ) * ((k₀ + 1 : ℕ) : ℝ))) / 2 := by
            ring
    have hlt_blow :
        μ * ((1 / 2) * Real.sqrt (M / C_δ) * lam ^ ((α - s - δ) * ((k₀ + 1 : ℕ) : ℝ))) / 2 <
          μ * (J0 / 2) / 2 := by
      have := mul_lt_mul_of_pos_left hhalf_J0_gt hμ_pos
      linarith
    exact le_of_lt (lt_of_le_of_lt hprod_ge hlt_blow)

/-! ### Main theorems -/

/-- **Cheskidov's Subcritical Large-Data Blowup Theorem**: for $\lambda > 1$, $\beta > 3$, and
$0 < \varepsilon < 1 - \frac{2}{\beta}$, there exists a threshold $M > 0$ such that for every
nonnegative initial sequence $a_{n+1} \ge 0$ with $\mathcal{E}_{\lambda, \beta \varepsilon}(a) > M$,
there exists $T > 0$ (specifically $T = 1$) for which every unforced dyadic solution $u$ on $[0, T]$
satisfies $\mathcal{I}_{\lambda, (\varepsilon + 1/3)\beta, T}(u) = \top$. -/
theorem cheskidov_blowup_of_large_weighted_data {lam beta ε : ℝ}
    (hlam : 1 < lam) (hbeta : 3 < beta) (hε_pos : 0 < ε) (hε_lt : ε < 1 - 2 / beta) :
    ∃ M : ℝ, 0 < M ∧
      ∀ a : ℕ → ℝ, (∀ n : ℕ, 0 ≤ a (n + 1)) →
        ENNReal.ofReal M < weightedInitialEnergy lam (beta * ε) a →
        ∃ T : ℝ, 0 < T ∧
          ∀ u : ℕ → ℝ → ℝ, IsDyadicSolution lam beta T a (fun _ _ ↦ 0) u →
            spaceTimeBesovIntegral lam ((ε + 1 / 3) * beta) T u = ⊤ := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  set s : ℝ := beta * ε
  have hs_pos : 0 < s := mul_pos (by linarith) hε_pos
  have hs_lt : s < beta - 2 := by
    have hb_pos : 0 < beta := by linarith
    have hmul := mul_lt_mul_of_pos_left hε_lt hb_pos
    have hdiv : beta * (1 - 2 / beta) = beta - 2 := by field_simp [ne_of_gt hb_pos]
    dsimp only [s]; linarith
  set δ : ℝ := (beta - 2 - s) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  set σ : ℝ := (ε + 1 / 3) * beta
  have hσ_eq : σ = s + beta / 3 := by dsimp only [σ, s]; ring
  set U_α : ℝ := min (beta - 4) (min ((2 * ε - 1 / 3) * beta) 0)
  have hU_gt : -beta / 3 < U_α :=
    lt_min (by linarith) (lt_min (by nlinarith) (by linarith))
  set α : ℝ := (-beta / 3 + U_α) / 2
  have hα_lo : -beta / 3 < α := by dsimp only [α]; linarith
  have hα_lt_U : α < U_α := by dsimp only [α]; linarith
  have hα_lt_b4 : α < beta - 4 := lt_of_lt_of_le hα_lt_U (min_le_left _ _)
  have hα_lt_2e : α < (2 * ε - 1 / 3) * beta :=
    lt_of_lt_of_le hα_lt_U (le_trans (min_le_right _ _) (min_le_left _ _))
  have hα_neg : α < 0 :=
    lt_of_lt_of_le hα_lt_U (le_trans (min_le_right _ _) (min_le_right _ _))
  have hαb_lt_2σ : α + beta < 2 * σ := by dsimp only [σ]; linarith
  have hα2_lt_σ : α + 2 < σ := by linarith
  have hα_lt_σ : α < σ := by linarith
  have hα4b_neg : α + 4 - beta < 0 := by linarith
  have hαmb_neg : α - beta < 0 := by linarith
  set c₁ : ℝ := lam ^ (α + beta) - lam ^ ((beta - α) / 2)
  have hc₁_pos : 0 < c₁ := sub_pos.2 (Real.rpow_lt_rpow_of_exponent_lt hlam (by linarith))
  set C_δ : ℝ := ∑' n : ℕ, lam ^ (-2 * δ * ((n + 1 : ℕ) : ℝ))
  have hC_δ_pos : 0 < C_δ := by
    dsimp only [C_δ]
    rw [tsum_geom_neg_eq hlam (by linarith)]
    exact div_pos (Real.rpow_pos_of_pos hlam0 _)
      (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hlam (by linarith)))
  set c₂ : ℝ := (c₁ / 2) * (1 - lam ^ (α - beta))
  have hc₂_pos : 0 < c₂ :=
    mul_pos (half_pos hc₁_pos) (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hlam hαmb_neg))
  set K_α : ℝ := 1 / (2 * c₁ * (1 - lam ^ (α + 4 - beta)))
  have hK_α_pos : 0 < K_α :=
    div_pos zero_lt_one (mul_pos (by positivity)
      (sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hlam hα4b_neg)))
  set M : ℝ := max 1 (max (8 * C_δ * K_α / c₂) (16 * C_δ / c₂ ^ 2))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨M, hM_pos, fun a ha_nonneg hE_gt ↦ ⟨1, zero_lt_one, fun u hu ↦ ?_⟩⟩
  by_contra h_ne_top
  have hfin : spaceTimeBesovIntegral lam σ 1 u < ⊤ := lt_top_iff_ne_top.2 h_ne_top
  have hunonneg := dyadic_nonneg_all hu (le_of_lt hlam0) ha_nonneg
  have hsum_int : Summable
      (fun n : ℕ ↦ lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) * ∫ t in (0 : ℝ)..1, u (n + 1) t ^ 2) :=
    summable_l2_sobolev_of_spaceTimeBesov_lt_top hlam0 zero_le_one
      (fun n ↦ (hu.2.1 n).continuousOn) hfin
  have hsum_a_lin := summable_initial_linear_of_besov_lt_top hlam hα_lo hα2_lt_σ hαb_lt_2σ
    hα_lt_σ hα4b_neg ha_nonneg hu hunonneg hfin hsum_int
  obtain ⟨hU_sum, hu_le_maj⟩ :=
    cheskidov_majorant_summable_and_bound hlam hαb_lt_2σ hu hunonneg hsum_a_lin hsum_int
  have hU_nn : ∀ m : ℕ, 0 ≤
      lam ^ (α * ((m + 1 : ℕ) : ℝ)) * a (m + 1) +
        lam ^ ((α + beta) * ((m + 1 : ℕ) : ℝ)) * ∫ τ in (0 : ℝ)..1, u m τ ^ 2 := fun m ↦
    add_nonneg (mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _) (ha_nonneg m))
      (mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _)
        (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _))
  obtain ⟨k₀, hk₀⟩ := exists_large_initial_shell hlam hδ_pos hM_pos ha_nonneg hE_gt
  obtain ⟨hJ_cont, hriccati⟩ := cheskidov_tail_riccati_ineq hlam hα_lo hα2_lt_σ hαb_lt_2σ
    hα4b_neg hαmb_neg hu hunonneg hsum_int hU_nn hU_sum hu_le_maj k₀
  have hsum_J0 : Summable (fun j : ℕ ↦ lam ^ (α * ((k₀ + j + 1 : ℕ) : ℝ)) * u (k₀ + j + 1) 0) :=
    Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _)
        (hunonneg (k₀ + j + 1) 0 ⟨le_rfl, zero_le_one⟩))
      (fun j ↦ hu_le_maj (k₀ + j) 0 ⟨le_rfl, zero_le_one⟩)
      (hU_sum.comp_injective (add_right_injective k₀))
  obtain ⟨h_absorb, h_blowup⟩ := cheskidov_riccati_thresholds hlam hs_lt hc₂_pos hK_α_pos
    hC_δ_pos hM_pos (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_right _ _) (le_max_right _ _))
    hu.2.2.1 (fun k ↦ hunonneg k 0 ⟨le_rfl, zero_le_one⟩) k₀ hsum_J0 hk₀
  exact riccati_integral_contradiction hJ_cont
    (mul_pos hc₂_pos (Real.rpow_pos_of_pos hlam0 _))
    (mul_pos hK_α_pos (Real.rpow_pos_of_pos hlam0 _))
    hriccati h_absorb h_blowup

/-- **Unconditional mode-$1$ blowup for every $\varepsilon > 0$**: for $\lambda > 1$, $\beta > 3$,
and *every* $\varepsilon > 0$ (without upper bound on $\varepsilon$), there exists $A_0 > 0$ such
that whenever $a_{n+1} \ge 0$ for all $n$ and $a_1 > A_0$ (in particular when $a_{n+1} = 0$ for all
$n \ge 1$ and $a_1 > A_0$), there exists $T > 0$ such that every unforced dyadic solution $u$ on
$[0, T]$ satisfies $\mathcal{I}_{\lambda, (\varepsilon + 1/3)\beta, T}(u) = \top$. -/
theorem cheskidov_mode_one_blowup {lam beta ε : ℝ}
    (hlam : 1 < lam) (hbeta : 3 < beta) (hε : 0 < ε) :
    ∃ A₀ : ℝ, 0 < A₀ ∧
      ∀ a : ℕ → ℝ, (∀ n : ℕ, 0 ≤ a (n + 1)) → A₀ < a 1 →
        ∃ T : ℝ, 0 < T ∧
          ∀ u : ℕ → ℝ → ℝ, IsDyadicSolution lam beta T a (fun _ _ ↦ 0) u →
            spaceTimeBesovIntegral lam ((ε + 1 / 3) * beta) T u = ⊤ := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have hcrit_pos : 0 < 1 - 2 / beta := by
    have hb_pos : 0 < beta := by linarith
    rw [sub_pos, div_lt_one hb_pos]; linarith
  set ε₀ : ℝ := min ε (1 - 2 / beta) / 2
  have hε₀_pos : 0 < ε₀ := half_pos (lt_min hε hcrit_pos)
  have hε₀_lt : ε₀ < 1 - 2 / beta :=
    lt_of_lt_of_le (half_lt_self (lt_min hε hcrit_pos)) (min_le_right _ _)
  have hε₀_le_ε : ε₀ ≤ ε :=
    le_trans (half_le_self (le_of_lt (lt_min hε hcrit_pos))) (min_le_left _ _)
  rcases cheskidov_blowup_of_large_weighted_data hlam hbeta hε₀_pos hε₀_lt with ⟨M, hM_pos, hM⟩
  set A₀ : ℝ := Real.sqrt M * lam ^ (-(beta * ε₀))
  have hA₀_pos : 0 < A₀ := mul_pos (Real.sqrt_pos.2 hM_pos) (Real.rpow_pos_of_pos hlam0 _)
  refine ⟨A₀, hA₀_pos, fun a ha_nonneg ha1 ↦ ?_⟩
  have hE_gt : ENNReal.ofReal M < weightedInitialEnergy lam (beta * ε₀) a := by
    have hM_lt_term0 : M < lam ^ (2 * (beta * ε₀) * ((0 + 1 : ℕ) : ℝ)) * a 1 ^ 2 := by
      have hsq : A₀ ^ 2 < a 1 ^ 2 := pow_lt_pow_left₀ ha1 (le_of_lt hA₀_pos) (by omega)
      have hA₀_sq : lam ^ (2 * (beta * ε₀) * ((0 + 1 : ℕ) : ℝ)) * A₀ ^ 2 = M := by
        dsimp only [A₀]
        rw [mul_pow, Real.sq_sqrt (le_of_lt hM_pos), ← Real.rpow_natCast (lam ^ _),
          ← Real.rpow_mul (le_of_lt hlam0)]
        calc lam ^ (2 * (beta * ε₀) * ((0 + 1 : ℕ) : ℝ)) *
                (M * lam ^ (-(beta * ε₀) * ((2 : ℕ) : ℝ)))
            = M * (lam ^ (2 * (beta * ε₀) * ((0 + 1 : ℕ) : ℝ)) *
                lam ^ (-(beta * ε₀) * ((2 : ℕ) : ℝ))) := by ring
          _ = M := by
              rw [← Real.rpow_add hlam0]
              have hz : 2 * (beta * ε₀) * ((0 + 1 : ℕ) : ℝ) +
                  -(beta * ε₀) * ((2 : ℕ) : ℝ) = 0 := by push_cast; ring
              rw [hz, Real.rpow_zero, mul_one]
      calc M = lam ^ (2 * (beta * ε₀) * ((0 + 1 : ℕ) : ℝ)) * A₀ ^ 2 := hA₀_sq.symm
        _ < lam ^ (2 * (beta * ε₀) * ((0 + 1 : ℕ) : ℝ)) * a 1 ^ 2 :=
            mul_lt_mul_of_pos_left hsq (Real.rpow_pos_of_pos hlam0 _)
    have hofReal_lt :
        ENNReal.ofReal M <
          ENNReal.ofReal (lam ^ (2 * (beta * ε₀) * ((0 + 1 : ℕ) : ℝ)) * a (0 + 1) ^ 2) :=
      ENNReal.ofReal_lt_ofReal_iff (lt_trans hM_pos hM_lt_term0) |>.2 hM_lt_term0
    rw [weightedInitialEnergy_def]
    exact lt_of_lt_of_le hofReal_lt
      (le_tsum (fun n : ℕ ↦ ENNReal.ofReal
        (lam ^ (2 * (beta * ε₀) * ((n + 1 : ℕ) : ℝ)) * a (n + 1) ^ 2)) 0)
  rcases hM a ha_nonneg hE_gt with ⟨T, hT_pos, hT_blow⟩
  refine ⟨T, hT_pos, fun u hu ↦ ?_⟩
  have hmono := spaceTimeBesovIntegral_mono_exponent (T := T) (u := u) (le_of_lt hlam)
    (show (ε₀ + 1 / 3) * beta ≤ (ε + 1 / 3) * beta by nlinarith)
  rw [hT_blow u hu] at hmono
  exact top_unique hmono

private lemma besov_lt_top_of_barrier {lam σ R C_R T : ℝ} {u : ℕ → ℝ → ℝ}
    (hlam : 1 < lam) (hσ_lt_R : σ < R)
    (hbar : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) T,
      0 ≤ u (n + 1) t ∧ u (n + 1) t ≤ C_R * lam ^ (-R * ((n + 1 : ℕ) : ℝ))) :
    spaceTimeBesovIntegral lam σ T u < ⊤ := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have hsum_diff : Summable (fun n : ℕ ↦ C_R ^ 2 * lam ^ (2 * (σ - R) * ((n + 1 : ℕ) : ℝ))) :=
    (summable_geom_neg hlam (by linarith)).mul_left (C_R ^ 2)
  set B_S : ℝ := ∑' n : ℕ, C_R ^ 2 * lam ^ (2 * (σ - R) * ((n + 1 : ℕ) : ℝ))
  have hpt_besov : ∀ t ∈ Ioc 0 T,
      (∑' n : ℕ, ENNReal.ofReal (lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) * u (n + 1) t ^ 2)) ^
        (3 / 2 : ℝ) ≤
        ENNReal.ofReal B_S ^ (3 / 2 : ℝ) := by
    intro t ht
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    have htsum_ofReal : ENNReal.ofReal B_S =
        ∑' n : ℕ, ENNReal.ofReal (C_R ^ 2 * lam ^ (2 * (σ - R) * ((n + 1 : ℕ) : ℝ))) :=
      ENNReal.ofReal_tsum_of_nonneg
        (fun _ ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (le_of_lt hlam0) _)) hsum_diff
    rw [htsum_ofReal]
    refine tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal ?_
    rcases hbar n t ⟨le_of_lt ht.1, ht.2⟩ with ⟨hu0, hule⟩
    have hsq : u (n + 1) t ^ 2 ≤ (C_R * lam ^ (-R * ((n + 1 : ℕ) : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hu0 hule 2
    calc lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) * u (n + 1) t ^ 2
        ≤ lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) *
            (C_R * lam ^ (-R * ((n + 1 : ℕ) : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg (le_of_lt hlam0) _)
      _ = C_R ^ 2 * (lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) *
            lam ^ (-R * ((n + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))) := by
          rw [mul_pow, ← Real.rpow_natCast (lam ^ (-R * ((n + 1 : ℕ) : ℝ))),
            ← Real.rpow_mul (le_of_lt hlam0)]
          ring
      _ = C_R ^ 2 * lam ^ (2 * (σ - R) * ((n + 1 : ℕ) : ℝ)) := by
          congr 1; rw [← Real.rpow_add hlam0]; congr 1; push_cast; ring
  rw [spaceTimeBesovIntegral_def]
  calc (∫⁻ t in Ioc 0 T,
          (∑' n : ℕ, ENNReal.ofReal (lam ^ (2 * σ * ((n + 1 : ℕ) : ℝ)) * u (n + 1) t ^ 2)) ^
            (3 / 2 : ℝ))
      ≤ ∫⁻ _ in Ioc 0 T, ENNReal.ofReal B_S ^ (3 / 2 : ℝ) :=
        setLIntegral_mono' measurableSet_Ioc hpt_besov
    _ = ENNReal.ofReal B_S ^ (3 / 2 : ℝ) * volume (Ioc 0 T) := by
        rw [lintegral_const, Measure.restrict_apply_univ]
    _ < ⊤ := by
        refine ENNReal.mul_lt_top ?_ ?_
        · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
        · simp [Real.volume_Ioc]

/-- **Scaling-critical sharpness of $0 < \varepsilon < 1 - \frac{2}{\beta}$**: for $\lambda > 1$,
$\beta > 3$, every supercritical or scaling-critical $\varepsilon \ge 1 - \frac{2}{\beta}$, and
every threshold $M \in \mathbb{R}$, there exists a finitely supported nonnegative initial sequence
$a \in \ell_2$ with $\sum_{n=0}^\infty \lambda^{2\beta\varepsilon(n + 1)} a_{n+1}^2 > M$ such that
for every horizon $T \ge 0$ and every unforced dyadic solution $u$ on $[0, T]$ with initial data
$a$, the space-time Besov–Sobolev integral $\mathcal{I}_{\lambda, (\varepsilon + 1/3)\beta, T}(u)$
is finite ($< \top$). -/
theorem cheskidov_critical_sharpness {lam beta ε : ℝ}
    (hlam : 1 < lam) (hbeta : 3 < beta) (hε_ge : 1 - 2 / beta ≤ ε) (M : ℝ) :
    ∃ a : ℕ → ℝ,
      (∀ n : ℕ, 0 ≤ a (n + 1)) ∧
      Summable (fun n : ℕ ↦ a (n + 1) ^ 2) ∧
      Summable (fun n : ℕ ↦ lam ^ (2 * beta * ε * ((n + 1 : ℕ) : ℝ)) * a (n + 1) ^ 2) ∧
      M < (∑' n : ℕ, lam ^ (2 * beta * ε * ((n + 1 : ℕ) : ℝ)) * a (n + 1) ^ 2) ∧
      ENNReal.ofReal M < weightedInitialEnergy lam (beta * ε) a ∧
      (∀ T : ℝ, 0 ≤ T → ∀ u : ℕ → ℝ → ℝ, IsDyadicSolution lam beta T a (fun _ _ ↦ 0) u →
        spaceTimeBesovIntegral lam ((ε + 1 / 3) * beta) T u < ⊤) := by
  have hlam0 : 0 < lam := lt_trans zero_lt_one hlam
  have hb_pos : 0 < beta := by linarith
  have hbe_ge : beta - 2 ≤ beta * ε := by
    have hmul := mul_le_mul_of_nonneg_left hε_ge (le_of_lt hb_pos)
    have hdiv : beta * (1 - 2 / beta) = beta - 2 := by field_simp [ne_of_gt hb_pos]
    linarith
  set σ : ℝ := (ε + 1 / 3) * beta
  set R : ℝ := (ε + 1) * beta
  have hR_ge_b2 : beta - 2 ≤ R := by dsimp only [R]; linarith
  have hσ_lt_R : σ < R := by dsimp only [σ, R]; nlinarith
  set η : ℝ := (1 / 4) * lam ^ (-(2 * (beta - 2) + R))
  have hη_pos : 0 < η := mul_pos (by norm_num) (Real.rpow_pos_of_pos hlam0 _)
  have hη1 : 4 * η * lam ^ (2 * (beta - 2)) ≤ 1 := by
    dsimp only [η]
    calc 4 * ((1 / 4) * lam ^ (-(2 * (beta - 2) + R))) * lam ^ (2 * (beta - 2))
        = lam ^ (-(2 * (beta - 2) + R)) * lam ^ (2 * (beta - 2)) := by ring
      _ = lam ^ (-R) := by rw [← Real.rpow_add hlam0]; congr 1; ring
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hlam) (by linarith)
  have hη2 : 2 * η * lam ^ (beta - 2 + R) ≤ 1 := by
    dsimp only [η]
    calc 2 * ((1 / 4) * lam ^ (-(2 * (beta - 2) + R))) * lam ^ (beta - 2 + R)
        = (1 / 2) * (lam ^ (-(2 * (beta - 2) + R)) * lam ^ (beta - 2 + R)) := by ring
      _ = (1 / 2) * lam ^ (-(beta - 2)) := by rw [← Real.rpow_add hlam0]; congr 1; congr 1; ring
      _ ≤ (1 / 2) * 1 := mul_le_mul_of_nonneg_left
          (Real.rpow_le_one_of_one_le_of_nonpos (le_of_lt hlam) (by linarith)) (by norm_num)
      _ ≤ 1 := by norm_num
  obtain ⟨J, hJ⟩ := exists_nat_gt ((max M 0 + 1) / η ^ 2)
  have hJ_eta : max M 0 + 1 < (J : ℝ) * η ^ 2 :=
    (div_lt_iff₀ (sq_pos_of_pos hη_pos)).1 hJ
  set a : ℕ → ℝ := fun k ↦
    if k = 0 then 0
    else if k - 1 < J then η * lam ^ (-(beta - 2) * (k : ℝ)) else 0
  have ha_low : ∀ n < J, a (n + 1) = η * lam ^ (-(beta - 2) * ((n + 1 : ℕ) : ℝ)) :=
    fun n hn ↦ by simp [a, hn]
  have ha_high : ∀ n ≥ J, a (n + 1) = 0 := fun n hn ↦ by
    have hnot : ¬ (n < J) := not_lt.2 hn
    simp [a, hnot]
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a (n + 1) := fun n ↦ by
    by_cases hn : n < J
    · rw [ha_low n hn]
      exact mul_nonneg (le_of_lt hη_pos) (Real.rpow_nonneg (le_of_lt hlam0) _)
    · rw [ha_high n (le_of_not_gt hn)]
  have ha_l2 : Summable (fun n : ℕ ↦ a (n + 1) ^ 2) := by
    refine summable_of_ne_finset_zero (s := Finset.range J) fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn; simp [ha_high n hn]
  have ha_we_sum :
      Summable (fun n : ℕ ↦ lam ^ (2 * beta * ε * ((n + 1 : ℕ) : ℝ)) * a (n + 1) ^ 2) := by
    refine summable_of_ne_finset_zero (s := Finset.range J) fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn; simp [ha_high n hn]
  have ha_we_gt_max :
      max M 0 + 1 < ∑' n : ℕ, lam ^ (2 * beta * ε * ((n + 1 : ℕ) : ℝ)) * a (n + 1) ^ 2 := by
    have hpart_le := ha_we_sum.sum_le_tsum (Finset.range J) fun _ _ ↦
      mul_nonneg (Real.rpow_nonneg (le_of_lt hlam0) _) (sq_nonneg _)
    have hterm_ge : ∀ n ∈ Finset.range J,
        η ^ 2 ≤ lam ^ (2 * beta * ε * ((n + 1 : ℕ) : ℝ)) * a (n + 1) ^ 2 := by
      intro n hn
      rw [Finset.mem_range] at hn
      have ha_sq : a (n + 1) ^ 2 =
          η ^ 2 * lam ^ (-(beta - 2) * ((n + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) := by
        rw [ha_low n hn, mul_pow, ← Real.rpow_natCast (lam ^ (-(beta - 2) * ((n + 1 : ℕ) : ℝ))),
          ← Real.rpow_mul (le_of_lt hlam0)]
      have hexp_ge1 :
          1 ≤ lam ^ (2 * beta * ε * ((n + 1 : ℕ) : ℝ)) *
            lam ^ (-(beta - 2) * ((n + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hlam0]
        refine Real.one_le_rpow (le_of_lt hlam) ?_
        have hrew : 2 * beta * ε * ((n + 1 : ℕ) : ℝ) +
            -(beta - 2) * ((n + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) =
            2 * (beta * ε - (beta - 2)) * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hrew]
        exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
      rw [ha_sq]
      calc η ^ 2 = η ^ 2 * 1 := (mul_one _).symm
        _ ≤ η ^ 2 * (lam ^ (2 * beta * ε * ((n + 1 : ℕ) : ℝ)) *
              lam ^ (-(beta - 2) * ((n + 1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_ge1 (sq_nonneg η)
        _ = _ := by ring
    have hsum_ge : (J : ℝ) * η ^ 2 ≤
        ∑ n ∈ Finset.range J, lam ^ (2 * beta * ε * ((n + 1 : ℕ) : ℝ)) * a (n + 1) ^ 2 := by
      simpa using Finset.sum_le_sum hterm_ge
    linarith
  have ha_we_gt : M < ∑' n : ℕ, lam ^ (2 * beta * ε * ((n + 1 : ℕ) : ℝ)) * a (n + 1) ^ 2 :=
    lt_trans (by linarith [le_max_left M 0]) ha_we_gt_max
  have hENN_gt : ENNReal.ofReal M < weightedInitialEnergy lam (beta * ε) a := by
    have heq_w : weightedInitialEnergy lam (beta * ε) a =
        ENNReal.ofReal (∑' n : ℕ, lam ^ (2 * beta * ε * ((n + 1 : ℕ) : ℝ)) * a (n + 1) ^ 2) := by
      have hexp : (fun n : ℕ ↦ lam ^ (2 * (beta * ε) * ((n + 1 : ℕ) : ℝ)) * a (n + 1) ^ 2) =
          fun n : ℕ ↦ lam ^ (2 * beta * ε * ((n + 1 : ℕ) : ℝ)) * a (n + 1) ^ 2 := by
        ext n; ring_nf
      rw [weightedInitialEnergy_eq_ofReal_tsum (le_of_lt hlam0) (hexp ▸ ha_we_sum), hexp]
    rw [heq_w]
    exact ENNReal.ofReal_lt_ofReal_iff (by linarith [le_max_right M 0]) |>.2 ha_we_gt
  refine ⟨a, ha_nonneg, ha_l2, ha_we_sum, ha_we_gt, hENN_gt, fun T _ u hu ↦ ?_⟩
  have hbar := dyadic_invariant_barrier (R := R) (γ := R) hlam hR_ge_b2 le_rfl (le_of_lt hη_pos)
    hη1 hη2 (fun n hn ↦ ⟨ha_nonneg n, le_of_eq (ha_low n hn)⟩) ha_high hu
  exact besov_lt_top_of_barrier hlam hσ_lt_R hbar

end DyadicModel

end
