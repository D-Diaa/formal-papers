module

public import PaperLib.Topology.MetricSpace.NaorNeimanAssouad.ScaleCoordinate
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Scale Lovász Local Lemma Assembly on Finite Doubling Spaces

This module combines the discrete single-scale separation failure bound (`ScaleCoordinate`), the
binomial block tail bound, and the symmetric Lovász Local Lemma (`WeightedLocalLemma`) to prove the
quantitative Naor–Neiman `(1 - ε)`-snowflaking Euclidean embedding on arbitrary finite nontrivial
doubling metric spaces.

## Main declarations

- `Metric.NaorNeiman.exists_finite_naorNeiman_embedding`: quantitative Naor–Neiman embedding on
  finite nontrivial `K`-doubling metric spaces into `EuclideanSpace ℝ (Fin (2 * D₀))` with
  `D₀ = ⌈480 * log K / δ⌉₊` (`2 * D₀ ≤ 964 * log K / δ`) and distortion at most
  `12582912000 * (log K / ε) ^ (1 + δ)`.
-/

@[expose] public section

open scoped BigOperators

namespace Metric.NaorNeiman

section Helpers

private lemma log_two_gt_two_thirds : (2 : ℝ) / 3 < Real.log 2 := by
  have h := Real.lt_log_one_add_of_pos (by norm_num : (0 : ℝ) < 1)
  norm_num at h
  exact h

private lemma log_K_gt_two_thirds {K : ℕ} (hK : 2 ≤ K) : (2 : ℝ) / 3 < Real.log (K : ℝ) :=
  log_two_gt_two_thirds.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hK))

private lemma rpow_one_sub_le_two_mul {x ε : ℝ} (hx : 2 / 3 < x) (_hε0 : 0 < ε) (hε1 : ε ≤ 2⁻¹) :
    x ^ (1 - ε) ≤ 2 * x := by
  have hx0 : 0 < x := by linarith
  have hε_half : ε ≤ 1 / 2 := by norm_num at hε1; exact hε1
  by_cases hx1 : x ≤ 1
  · have h1 : x ^ (1 - ε) ≤ 1 := Real.rpow_le_one hx0.le hx1 (by linarith)
    linarith
  · push Not at hx1
    have h1 : x ^ (1 - ε) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
    rw [Real.rpow_one] at h1
    linarith

private lemma geom_sum_range_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (B : ℕ) :
    (∑ k ∈ Finset.range B, r ^ k) ≤ 1 / (1 - r) := by
  have hmul : (1 - r) * ∑ k ∈ Finset.range B, r ^ k = 1 - r ^ B := by
    induction B with
    | zero => simp
    | succ B ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hrB : 0 ≤ r ^ B := pow_nonneg hr0 B
  rw [le_div_iff₀' (by linarith)]
  linarith

private lemma sum_zpow_tail_le {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1 / 2) (i_min i₀ : ℤ) (N : ℕ) :
    (∑ t ∈ (Finset.range N).filter (fun t : ℕ ↦ i₀ ≤ i_min + (t : ℤ)),
      τ ^ (i_min + (t : ℤ))) ≤ 2 * τ ^ i₀ := by
  let T : Finset ℕ := (Finset.range N).filter fun t : ℕ ↦ i₀ ≤ i_min + (t : ℤ)
  let B : ℕ := (i_min + (N : ℤ) - i₀).toNat + 1
  let m : ℕ → ℕ := fun t ↦ (i_min + (t : ℤ) - i₀).toNat
  have hterm : ∀ t ∈ T, τ ^ (i_min + (t : ℤ)) = τ ^ i₀ * τ ^ (m t) := by
    intro t ht
    have hlo : i₀ ≤ i_min + (t : ℤ) := (Finset.mem_filter.mp ht).2
    have heq : i_min + (t : ℤ) = i₀ + (m t : ℤ) := by dsimp [m]; omega
    rw [heq, zpow_add₀ hτ0.ne', zpow_natCast]
  have hinj : Set.InjOn m ↑T := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 : i₀ ≤ i_min + (t₁ : ℤ) := (Finset.mem_filter.mp ht₁).2
    have h2 : i₀ ≤ i_min + (t₂ : ℤ) := (Finset.mem_filter.mp ht₂).2
    dsimp [m] at heq
    omega
  have hsub : T.image m ⊆ Finset.range B := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
    obtain ⟨htN, hlo⟩ := Finset.mem_filter.mp ht
    have hltN := Finset.mem_range.mp htN
    exact Finset.mem_range.mpr (by dsimp [m, B]; omega)
  have hgeom : (∑ k ∈ Finset.range B, τ ^ k) ≤ 2 := by
    refine (geom_sum_range_le_inv_one_sub hτ0.le (by linarith) B).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  calc (∑ t ∈ T, τ ^ (i_min + (t : ℤ)))
      = ∑ t ∈ T, τ ^ i₀ * τ ^ (m t) := Finset.sum_congr rfl hterm
    _ = τ ^ i₀ * ∑ t ∈ T, τ ^ (m t) := (Finset.mul_sum _ _ _).symm
    _ = τ ^ i₀ * ∑ k ∈ T.image m, τ ^ k := by rw [Finset.sum_image hinj]
    _ ≤ τ ^ i₀ * ∑ k ∈ Finset.range B, τ ^ k :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hτ0.le _)
          (zpow_pos hτ0 i₀).le
    _ ≤ τ ^ i₀ * 2 := mul_le_mul_of_nonneg_left hgeom (zpow_pos hτ0 i₀).le
    _ = 2 * τ ^ i₀ := mul_comm _ _

private lemma tau_eps_geom_bound {τ ε : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 64)
    (hε0 : 0 < ε) (hε1 : ε ≤ 2⁻¹) :
    0 < τ ^ (ε / (1 - ε)) ∧ τ ^ (ε / (1 - ε)) < 1 ∧ 1 / (1 - τ ^ (ε / (1 - ε))) ≤ 1 / ε := by
  have hε_half : ε ≤ 1 / 2 := by norm_num at hε1; exact hε1
  let r := τ ^ (ε / (1 - ε))
  have hr0 : 0 < r := Real.rpow_pos_of_pos hτ0 _
  have hexp_ge : ε ≤ ε / (1 - ε) := le_div_self hε0.le (by linarith) (by linarith)
  have hr_le_tau : r ≤ τ ^ ε := Real.rpow_le_rpow_of_exponent_ge hτ0 (by linarith) hexp_ge
  have htau_le_64 : τ ^ ε ≤ (1 / 64 : ℝ) ^ ε := Real.rpow_le_rpow hτ0.le hτ1.le hε0.le
  have hlog64 : Real.log (1 / 64 : ℝ) < -4 := by
    have h64 : (1 / 64 : ℝ) = ((2 : ℝ) ^ 6)⁻¹ := by norm_num
    rw [h64, Real.log_inv, Real.log_pow]
    have h2 := log_two_gt_two_thirds
    push_cast
    linarith
  have h64_le_exp : (1 / 64 : ℝ) ^ ε ≤ Real.exp (-4 * ε) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hexp_le_inv : Real.exp (-4 * ε) ≤ 1 / (1 + 4 * ε) := by
    have h1 : 1 + 4 * ε ≤ Real.exp (4 * ε) := by linarith [Real.add_one_le_exp (4 * ε)]
    have hneg : Real.exp (-4 * ε) = (Real.exp (4 * ε))⁻¹ := by
      rw [show -4 * ε = -(4 * ε) by ring, Real.exp_neg]
    rw [hneg, one_div]
    exact inv_anti₀ (by positivity) h1
  have hr_le : r ≤ 1 / (1 + 4 * ε) :=
    hr_le_tau.trans (htau_le_64.trans (h64_le_exp.trans hexp_le_inv))
  have h1_lt : 1 < 1 + 4 * ε := by linarith
  have hr1 : r < 1 := hr_le.trans_lt (div_lt_one (by positivity) |>.mpr h1_lt)
  have h1mr_ge : ε ≤ 1 - r := by
    have hstep : ε ≤ 1 - 1 / (1 + 4 * ε) := by
      have hpos : 0 < 1 + 4 * ε := by positivity
      rw [le_sub_comm, div_le_iff₀ hpos]
      nlinarith
    linarith
  exact ⟨hr0, hr1, one_div_le_one_div_of_le hε0 h1mr_ge⟩

private lemma sum_lipschitz_head_le {τ ε β d : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 64)
    (hε0 : 0 < ε) (hε1 : ε ≤ 2⁻¹) (hβ0 : 0 < β) (hd0 : 0 < d)
    (i_min i_star : ℤ) (N : ℕ) (hstar : (d / β) ^ (1 - ε) < τ ^ (i_star - 1)) :
    (∑ t ∈ (Finset.range N).filter (fun t : ℕ ↦ ¬ i_star ≤ i_min + (t : ℤ)),
      (τ ^ (i_min + (t : ℤ)) / (β * (τ ^ (i_min + (t : ℤ))) ^ ((1 - ε)⁻¹))) * d) ≤
      (1 / ε) * β ^ (-(1 - ε)) * d ^ (1 - ε) := by
  classical
  obtain ⟨hr0, hr1, hrinv⟩ := tau_eps_geom_bound hτ0 hτ1 hε0 hε1
  let r := τ ^ (ε / (1 - ε))
  have h1mε_pos : 0 < 1 - ε := by norm_num at hε1; linarith
  let T : Finset ℕ := (Finset.range N).filter fun t : ℕ ↦ ¬ i_star ≤ i_min + (t : ℤ)
  let B : ℕ := (i_star - 1 - i_min).toNat + 1
  let m : ℕ → ℕ := fun t ↦ (i_star - 1 - (i_min + (t : ℤ))).toNat
  have hbase_bound : (d / β) * (τ ^ (i_star - 1)) ^ (-ε / (1 - ε)) ≤
      β ^ (-(1 - ε)) * d ^ (1 - ε) := by
    have hdb_pos : 0 < d / β := div_pos hd0 hβ0
    have hexp_np : -ε / (1 - ε) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h1mε_pos.le
    have hrpow_le : (τ ^ (i_star - 1)) ^ (-ε / (1 - ε)) ≤
        ((d / β) ^ (1 - ε)) ^ (-ε / (1 - ε)) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hdb_pos _) hstar.le hexp_np
    have hsimp_exp : ((d / β) ^ (1 - ε)) ^ (-ε / (1 - ε)) = (d / β) ^ (-ε) := by
      rw [← Real.rpow_mul hdb_pos.le]
      congr 1
      have hne : 1 - ε ≠ 0 := h1mε_pos.ne'
      field_simp
    rw [hsimp_exp] at hrpow_le
    calc (d / β) * (τ ^ (i_star - 1)) ^ (-ε / (1 - ε))
        ≤ (d / β) * (d / β) ^ (-ε) := mul_le_mul_of_nonneg_left hrpow_le hdb_pos.le
      _ = (d / β) ^ (1 : ℝ) * (d / β) ^ (-ε) := by rw [Real.rpow_one]
      _ = (d / β) ^ (1 - ε) := by rw [← Real.rpow_add hdb_pos, sub_eq_add_neg]
      _ = β ^ (-(1 - ε)) * d ^ (1 - ε) := by
          rw [Real.div_rpow hd0.le hβ0.le, Real.rpow_neg hβ0.le, div_eq_inv_mul]
  have hterm_le : ∀ t ∈ T,
      (τ ^ (i_min + (t : ℤ)) / (β * (τ ^ (i_min + (t : ℤ))) ^ ((1 - ε)⁻¹))) * d ≤
        β ^ (-(1 - ε)) * d ^ (1 - ε) * r ^ (m t) := by
    intro t ht
    have hlt : i_min + (t : ℤ) ≤ i_star - 1 := by
      have h := (Finset.mem_filter.mp ht).2
      omega
    let j := i_min + (t : ℤ)
    have hj_pos : 0 < τ ^ j := zpow_pos hτ0 j
    have hquot : τ ^ j / (τ ^ j) ^ ((1 - ε)⁻¹) = (τ ^ j) ^ (-ε / (1 - ε)) := by
      have h1 : (τ ^ j) ^ (1 - (1 - ε)⁻¹) = τ ^ j / (τ ^ j) ^ ((1 - ε)⁻¹) := by
        rw [Real.rpow_sub hj_pos, Real.rpow_one]
      rw [← h1]
      congr 1
      have hne : 1 - ε ≠ 0 := h1mε_pos.ne'
      field_simp
      ring
    have hj_eq : j = (i_star - 1) - (m t : ℤ) := by dsimp [j, m]; omega
    have hzpow_split : τ ^ j = τ ^ (i_star - 1) * (τ⁻¹) ^ (m t) := by
      rw [hj_eq, sub_eq_add_neg, zpow_add₀ hτ0.ne', zpow_neg, ← inv_zpow, zpow_natCast]
    have hrpow_split : (τ ^ j) ^ (-ε / (1 - ε)) =
        (τ ^ (i_star - 1)) ^ (-ε / (1 - ε)) * r ^ (m t) := by
      rw [hzpow_split, Real.mul_rpow (zpow_pos hτ0 _).le (by positivity)]
      congr 1
      rw [← Real.rpow_natCast r (m t), ← Real.rpow_natCast (τ⁻¹) (m t),
        ← Real.rpow_mul (by positivity), mul_comm (m t : ℝ), Real.rpow_mul (by positivity)]
      congr 1
      rw [Real.inv_rpow hτ0.le, ← Real.rpow_neg hτ0.le]
      dsimp [r]
      congr 1
      ring
    have halg : (τ ^ j / (β * (τ ^ j) ^ ((1 - ε)⁻¹))) * d =
        (d / β) * (τ ^ j) ^ (-ε / (1 - ε)) := by
      rw [← hquot]
      ring
    rw [halg, hrpow_split, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbase_bound (pow_nonneg hr0.le _)
  have hinj : Set.InjOn m ↑T := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 : ¬ i_star ≤ i_min + (t₁ : ℤ) := (Finset.mem_filter.mp ht₁).2
    have h2 : ¬ i_star ≤ i_min + (t₂ : ℤ) := (Finset.mem_filter.mp ht₂).2
    dsimp [m] at heq
    omega
  have hsub : T.image m ⊆ Finset.range B := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
    obtain ⟨_, hnot⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_range.mpr (by dsimp [m, B]; omega)
  calc (∑ t ∈ T, (τ ^ (i_min + (t : ℤ)) / (β * (τ ^ (i_min + (t : ℤ))) ^ ((1 - ε)⁻¹))) * d)
      ≤ ∑ t ∈ T, β ^ (-(1 - ε)) * d ^ (1 - ε) * r ^ (m t) := Finset.sum_le_sum hterm_le
    _ = β ^ (-(1 - ε)) * d ^ (1 - ε) * ∑ t ∈ T, r ^ (m t) := (Finset.mul_sum _ _ _).symm
    _ = β ^ (-(1 - ε)) * d ^ (1 - ε) * ∑ k ∈ T.image m, r ^ k := by rw [Finset.sum_image hinj]
    _ ≤ β ^ (-(1 - ε)) * d ^ (1 - ε) * ∑ k ∈ Finset.range B, r ^ k :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hr0.le _)
          (by positivity)
    _ ≤ β ^ (-(1 - ε)) * d ^ (1 - ε) * (1 / (1 - r)) :=
        mul_le_mul_of_nonneg_left (geom_sum_range_le_inv_one_sub hr0.le hr1 B) (by positivity)
    _ ≤ β ^ (-(1 - ε)) * d ^ (1 - ε) * (1 / ε) :=
        mul_le_mul_of_nonneg_left hrinv (by positivity)
    _ = (1 / ε) * β ^ (-(1 - ε)) * d ^ (1 - ε) := by ring

private lemma weightedPiProb_block_marginal {γ : Type*} [Fintype γ] {D : ℕ}
    {β : γ → Type*} [∀ y, Fintype (β y)] {w₀ : ∀ y : γ, β y → ℝ} (hw₀ : IsProbWeight w₀)
    (k₀ : Fin D) (Q : (∀ y : γ, β y) → Prop) :
    weightedPiProb (β := fun a : Fin D × γ ↦ β a.2) (fun a b ↦ w₀ a.2 b)
      (fun Ω ↦ Q (fun y ↦ Ω (k₀, y))) = weightedPiProb w₀ Q := by
  classical
  let Rest := {p : Fin D × γ // p.1 ≠ k₀}
  let e : (∀ a : Fin D × γ, β a.2) ≃ (∀ y : γ, β y) × (∀ a : Rest, β a.1.2) :=
    { toFun := fun Ω ↦ (fun y ↦ Ω (k₀, y), fun a ↦ Ω a.1)
      invFun := fun p a ↦ if h : a.1 = k₀ then p.1 a.2 else p.2 ⟨a, h⟩
      left_inv := fun Ω ↦ by
        funext ⟨k, y⟩
        by_cases hk : k = k₀
        · subst hk; simp
        · simp [hk]
      right_inv := fun ⟨p₁, p₂⟩ ↦ by
        apply Prod.ext
        · funext y; simp
        · funext ⟨⟨k, y⟩, hk⟩; simp [hk] }
  let A : Finset (Fin D × γ) := ({k₀} : Finset (Fin D)) ×ˢ (Finset.univ : Finset γ)
  have hmem_A : ∀ p : Fin D × γ, p ∈ A ↔ p.1 = k₀ := by
    rintro ⟨k, y⟩
    simp [A, eq_comm]
  have hcw : ∀ (p₁ : ∀ y : γ, β y) (p₂ : ∀ a : Rest, β a.1.2),
      configWeight (β := fun a : Fin D × γ ↦ β a.2) (fun a b ↦ w₀ a.2 b) (e.symm (p₁, p₂)) =
        configWeight w₀ p₁ * ∏ a : Rest, w₀ a.1.2 (p₂ a) := by
    intro p₁ p₂
    rw [configWeight_apply, configWeight_apply, ← Finset.prod_sdiff (Finset.subset_univ A),
      mul_comm]
    congr 1
    · dsimp [A]
      rw [Finset.prod_product, Finset.prod_singleton]
      refine Finset.prod_congr rfl fun y _ ↦ ?_
      simp [e]
    · rw [Finset.prod_subtype (Finset.univ \ A) (p := fun a : Fin D × γ ↦ a.1 ≠ k₀)
        (fun a ↦ by simp [hmem_A]) (fun a ↦ w₀ a.2 (e.symm (p₁, p₂) a))]
      refine Finset.prod_congr rfl fun ⟨⟨k, y⟩, hk⟩ _ ↦ ?_
      simp [e, hk]
  have hrest_sum : ∑ p₂ : (∀ a : Rest, β a.1.2), ∏ a : Rest, w₀ a.1.2 (p₂ a) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun a _ ↦ hw₀.2 a.1.2
  rw [weightedPiProb_eq, weightedPiProb_eq]
  rw [Fintype.sum_equiv e _ (fun p ↦ if Q (fun y ↦ e.symm p (k₀, y)) then
    configWeight (fun a b ↦ w₀ a.2 b) (e.symm p) else 0) (fun _ ↦ by simp),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
  have hinner : (∑ p₂ : (∀ a : Rest, β a.1.2),
      if Q (fun y ↦ e.symm (p₁, p₂) (k₀, y)) then
        configWeight (fun a b ↦ w₀ a.2 b) (e.symm (p₁, p₂)) else 0) =
      (if Q p₁ then configWeight w₀ p₁ else 0) *
        ∑ p₂ : (∀ a : Rest, β a.1.2), ∏ a : Rest, w₀ a.1.2 (p₂ a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    have hp₁_eq : (fun y ↦ e.symm (p₁, p₂) (k₀, y)) = p₁ := by funext y; simp [e]
    rw [hp₁_eq, hcw p₁ p₂]
    by_cases hq : Q p₁ <;> simp [hq]
  rw [hinner, hrest_sum, mul_one]

private lemma distortion_and_packing_bounds {K : ℕ} (hK : 2 ≤ K) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 2⁻¹) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let Λ := Real.log (K : ℝ) / ε
    let τ := (1 / 64 : ℝ) * Λ ^ (-δ / 3)
    let β := τ / (2000 * Real.log (K : ℝ))
    let M_up := (3 / ε) * β ^ (-(1 - ε))
    let m_Λ := Nat.ceil (6 * Real.log Λ)
    let k_pack := 71 + m_Λ
    let D₀ := Nat.ceil (480 * Real.log (K : ℝ) / δ)
    let d := K ^ (2 * (k_pack + 1))
    let p := (40 * τ) ^ D₀
    (4 / τ ^ 2) * M_up ≤ 12582912000 * Λ ^ (1 + δ) ∧
      8 * (4 * M_up / τ ^ 2) ^ ((1 - ε)⁻¹) ≤ (2 : ℝ) ^ k_pack ∧
      4 * p * ((d : ℝ) + 1) ≤ 1 := by
  intro Λ τ β M_up m_Λ k_pack D₀ d p
  have hlogK : 2 / 3 < Real.log (K : ℝ) := log_K_gt_two_thirds hK
  have hlogK_pos : 0 < Real.log (K : ℝ) := by linarith
  have hε_half : ε ≤ 1 / 2 := by norm_num at hε1; exact hε1
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hΛ_gt : 4 / 3 < Λ := by
    have hle : (2 : ℝ) / 3 / (1 / 2) < Real.log (K : ℝ) / (1 / 2) :=
      div_lt_div_of_pos_right hlogK (by norm_num)
    have h2 : Real.log (K : ℝ) / (1 / 2) ≤ Λ := div_le_div_of_nonneg_left hlogK_pos.le hε0 hε_half
    linarith
  have hΛ1 : 1 < Λ := by linarith
  have hΛ_pos : 0 < Λ := by linarith
  have hlogΛ_pos : 0 < Real.log Λ := Real.log_pos hΛ1
  have hτ0 : 0 < τ := by dsimp [τ]; positivity
  have hβ0 : 0 < β := by dsimp [β]; positivity
  have hneg_d3 : -δ / 3 = -(δ / 3) := by ring
  have hβ_inv : β⁻¹ = 128000 * Real.log (K : ℝ) * Λ ^ (δ / 3) := by
    dsimp [β, τ]
    rw [inv_div, div_eq_mul_inv, mul_inv, hneg_d3, Real.rpow_neg hΛ_pos.le, inv_inv]
    norm_num
    ring
  have hM_up_le : M_up ≤ 768000 * Λ ^ (1 + δ / 3) := by
    have hβ_pow : β ^ (-(1 - ε)) = (β⁻¹) ^ (1 - ε) := by
      rw [Real.rpow_neg hβ0.le, Real.inv_rpow hβ0.le]
    have hc1 : (128000 : ℝ) ^ (1 - ε) ≤ 128000 := by
      calc (128000 : ℝ) ^ (1 - ε) ≤ (128000 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 128000 := Real.rpow_one _
    have hc2 : Real.log (K : ℝ) ^ (1 - ε) ≤ 2 * Real.log (K : ℝ) :=
      rpow_one_sub_le_two_mul hlogK hε0 hε1
    have hc3 : (Λ ^ (δ / 3)) ^ (1 - ε) ≤ Λ ^ (δ / 3) := by
      rw [← Real.rpow_mul hΛ_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hΛ1.le (by nlinarith)
    have hprod_pow : (β⁻¹) ^ (1 - ε) ≤ 256000 * Real.log (K : ℝ) * Λ ^ (δ / 3) := by
      rw [hβ_inv, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by norm_num) hlogK_pos.le]
      calc (128000 : ℝ) ^ (1 - ε) * Real.log (K : ℝ) ^ (1 - ε) * (Λ ^ (δ / 3)) ^ (1 - ε)
          ≤ 128000 * (2 * Real.log (K : ℝ)) * Λ ^ (δ / 3) :=
            mul_le_mul (mul_le_mul hc1 hc2 (by positivity) (by norm_num)) hc3
              (by positivity) (by positivity)
        _ = 256000 * Real.log (K : ℝ) * Λ ^ (δ / 3) := by ring
    dsimp [M_up]
    rw [hβ_pow]
    calc (3 / ε) * (β⁻¹) ^ (1 - ε)
        ≤ (3 / ε) * (256000 * Real.log (K : ℝ) * Λ ^ (δ / 3)) :=
          mul_le_mul_of_nonneg_left hprod_pow (by positivity)
      _ = 768000 * (Λ ^ (1 : ℝ) * Λ ^ (δ / 3)) := by
          rw [Real.rpow_one]
          dsimp [Λ]
          ring
      _ = 768000 * Λ ^ (1 + δ / 3) := by rw [← Real.rpow_add hΛ_pos]
  have h4_tau2 : 4 / τ ^ 2 = 16384 * Λ ^ (2 * δ / 3) := by
    have hτ_inv : τ⁻¹ = 64 * Λ ^ (δ / 3) := by
      dsimp [τ]
      rw [mul_inv, hneg_d3, Real.rpow_neg hΛ_pos.le, inv_inv]
      norm_num
    rw [div_eq_mul_inv, ← inv_pow, hτ_inv, mul_pow, ← Real.rpow_natCast (Λ ^ _),
      ← Real.rpow_mul hΛ_pos.le]
    norm_num
    ring_nf
  have hdist_bound : (4 / τ ^ 2) * M_up ≤ 12582912000 * Λ ^ (1 + δ) := by
    calc (4 / τ ^ 2) * M_up
        ≤ (16384 * Λ ^ (2 * δ / 3)) * (768000 * Λ ^ (1 + δ / 3)) := by
          rw [h4_tau2]
          exact mul_le_mul_of_nonneg_left hM_up_le (by positivity)
      _ = 12582912000 * (Λ ^ (2 * δ / 3) * Λ ^ (1 + δ / 3)) := by ring
      _ = 12582912000 * Λ ^ (1 + δ) := by
          rw [← Real.rpow_add hΛ_pos]
          congr 2
          ring
  have hpack_bound : 8 * (4 * M_up / τ ^ 2) ^ ((1 - ε)⁻¹) ≤ (2 : ℝ) ^ k_pack := by
    have h1 : 4 * M_up / τ ^ 2 ≤ (2 : ℝ) ^ 34 * Λ ^ (2 : ℝ) := by
      have heq : 4 * M_up / τ ^ 2 = (4 / τ ^ 2) * M_up := by ring
      have hΛ_pow2 : Λ ^ (1 + δ) ≤ Λ ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hΛ1.le (by linarith)
      have hc : (12582912000 : ℝ) ≤ (2 : ℝ) ^ 34 := by norm_num
      rw [heq]
      exact hdist_bound.trans (mul_le_mul hc hΛ_pow2 (by positivity) (by norm_num))
    have hbase_ge1 : 1 ≤ (2 : ℝ) ^ 34 * Λ ^ (2 : ℝ) := by
      have : 1 ≤ Λ ^ (2 : ℝ) := Real.one_le_rpow hΛ1.le (by norm_num)
      nlinarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 34 by norm_num]
    have hexp_le2 : (1 - ε)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ h1mε_pos (by norm_num)]
      linarith
    have hpow2 : (4 * M_up / τ ^ 2) ^ ((1 - ε)⁻¹) ≤ (2 : ℝ) ^ 68 * Λ ^ (4 : ℝ) := by
      calc (4 * M_up / τ ^ 2) ^ ((1 - ε)⁻¹)
          ≤ ((2 : ℝ) ^ 34 * Λ ^ (2 : ℝ)) ^ ((1 - ε)⁻¹) :=
            Real.rpow_le_rpow (by positivity) h1 (by positivity)
        _ ≤ ((2 : ℝ) ^ 34 * Λ ^ (2 : ℝ)) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le2
        _ = ((2 : ℝ) ^ 34) ^ (2 : ℝ) * (Λ ^ (2 : ℝ)) ^ (2 : ℝ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (2 : ℝ) ^ 68 * Λ ^ (4 : ℝ) := by
            rw [← Real.rpow_mul hΛ_pos.le]
            norm_num
    have hΛ4_le : Λ ^ (4 : ℝ) ≤ (2 : ℝ) ^ m_Λ := by
      have hm_ge : 6 * Real.log Λ ≤ (m_Λ : ℝ) := Nat.le_ceil _
      have hlog2 := log_two_gt_two_thirds
      have hexp_le : Real.log Λ * 4 ≤ Real.log 2 * (m_Λ : ℝ) := by nlinarith
      rw [Real.rpow_def_of_pos hΛ_pos, ← Real.rpow_natCast 2 m_Λ,
        Real.rpow_def_of_pos (by norm_num)]
      exact Real.exp_le_exp.mpr hexp_le
    calc 8 * (4 * M_up / τ ^ 2) ^ ((1 - ε)⁻¹)
        ≤ 8 * ((2 : ℝ) ^ 68 * Λ ^ (4 : ℝ)) := mul_le_mul_of_nonneg_left hpow2 (by norm_num)
      _ ≤ 8 * ((2 : ℝ) ^ 68 * (2 : ℝ) ^ m_Λ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΛ4_le (by positivity)) (by norm_num)
      _ = (2 : ℝ) ^ 71 * (2 : ℝ) ^ m_Λ := by ring
      _ = (2 : ℝ) ^ k_pack := by rw [← pow_add]
  refine ⟨hdist_bound, hpack_bound, ?_⟩
  have hK_real : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < K := by linarith
  have hd_ge1 : 1 ≤ d := Nat.one_le_pow _ K (by omega)
  have hd1_le : (d : ℝ) + 1 ≤ (K : ℝ) ^ (145 + 2 * m_Λ) := by
    have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd_ge1
    have hexp_eq : 145 + 2 * m_Λ = 1 + 2 * (k_pack + 1) := by dsimp [k_pack]; omega
    rw [hexp_eq, pow_add, pow_one]
    have hd_cast : (d : ℝ) = (K : ℝ) ^ (2 * (k_pack + 1)) := by dsimp [d]; push_cast; rfl
    rw [← hd_cast]
    nlinarith
  have h4_le_K2 : (4 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have h4d_exp : 4 * ((d : ℝ) + 1) ≤ Real.exp ((149 + 12 * Real.log Λ) * Real.log (K : ℝ)) := by
    have hm_lt : (m_Λ : ℝ) < 6 * Real.log Λ + 1 := Nat.ceil_lt_add_one (by positivity)
    calc 4 * ((d : ℝ) + 1)
        ≤ (K : ℝ) ^ 2 * (K : ℝ) ^ (145 + 2 * m_Λ) :=
          mul_le_mul h4_le_K2 hd1_le (by positivity) (by positivity)
      _ = (K : ℝ) ^ (147 + 2 * m_Λ) := by rw [← pow_add]; congr 1; omega
      _ = Real.exp (Real.log (K : ℝ) * ((147 + 2 * m_Λ : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hK_pos]
      _ ≤ Real.exp ((149 + 12 * Real.log Λ) * Real.log (K : ℝ)) := by
          apply Real.exp_le_exp.mpr
          push_cast
          nlinarith
  have hp_exp : p ≤ Real.exp ((-180 - 160 * Real.log Λ) * Real.log (K : ℝ)) := by
    have h40τ : 40 * τ = (5 / 8 : ℝ) * Λ ^ (-δ / 3) := by dsimp [τ]; ring
    have h58 : (5 / 8 : ℝ) ≤ Real.exp (-3 / 8) := by
      linarith [Real.add_one_le_exp (-3 / 8 : ℝ)]
    have hΛ_exp : Λ ^ (-δ / 3) = Real.exp (-(δ / 3 * Real.log Λ)) := by
      rw [Real.rpow_def_of_pos hΛ_pos]
      congr 1
      ring
    have hsingle : 40 * τ ≤ Real.exp (-3 / 8 + -(δ / 3 * Real.log Λ)) := by
      rw [h40τ, hΛ_exp, Real.exp_add]
      exact mul_le_mul_of_nonneg_right h58 (Real.exp_pos _).le
    have hD₀_ge : 480 * Real.log (K : ℝ) / δ ≤ (D₀ : ℝ) := Nat.le_ceil _
    have hD₀_logK : 480 * Real.log (K : ℝ) ≤ (D₀ : ℝ) :=
      (le_div_self (by positivity) hδ0 hδ1).trans hD₀_ge
    have hD₀_δ : 480 * Real.log (K : ℝ) ≤ (D₀ : ℝ) * δ := (div_le_iff₀ hδ0).mp hD₀_ge
    calc p = (40 * τ) ^ D₀ := rfl
      _ ≤ (Real.exp (-3 / 8 + -(δ / 3 * Real.log Λ))) ^ D₀ :=
          pow_le_pow_left₀ (by positivity) hsingle D₀
      _ = Real.exp ((D₀ : ℝ) * (-3 / 8 + -(δ / 3 * Real.log Λ))) :=
          (Real.exp_nat_mul _ D₀).symm
      _ ≤ Real.exp ((-180 - 160 * Real.log Λ) * Real.log (K : ℝ)) := by
          apply Real.exp_le_exp.mpr
          nlinarith
  calc 4 * p * ((d : ℝ) + 1)
      = p * (4 * ((d : ℝ) + 1)) := by ring
    _ ≤ Real.exp ((-180 - 160 * Real.log Λ) * Real.log (K : ℝ)) *
          Real.exp ((149 + 12 * Real.log Λ) * Real.log (K : ℝ)) :=
        mul_le_mul hp_exp h4d_exp (by positivity) (Real.exp_pos _).le
    _ = Real.exp (((-31 - 148 * Real.log Λ) * Real.log (K : ℝ))) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)

private lemma abs_sum_coord_diff_le {X : Type*} [MetricSpace X]
    {τ ε β : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 64) (hε0 : 0 < ε) (hε1 : ε ≤ 2⁻¹) (hβ0 : 0 < β)
    (i_min : ℤ) (N_scales : ℕ) (coord : ℕ → X → ℝ)
    (hbdd : ∀ t : ℕ, ∀ x y : X, |coord t x - coord t y| ≤ τ ^ (i_min + (t : ℤ)))
    (hlip : ∀ t : ℕ, ∀ x y : X,
      |coord t x - coord t y| ≤
        (τ ^ (i_min + (t : ℤ)) / (β * (τ ^ (i_min + (t : ℤ))) ^ ((1 - ε)⁻¹))) * dist x y)
    (x y : X) :
    |∑ t ∈ Finset.range N_scales, (coord t x - coord t y)| ≤
      ((3 / ε) * β ^ (-(1 - ε))) * dist x y ^ (1 - ε) := by
  classical
  have hε_half : ε ≤ 1 / 2 := by norm_num at hε1; exact hε1
  have h1mε_pos : 0 < 1 - ε := by linarith
  by_cases hxy : x = y
  · subst hxy
    rw [dist_self, Real.zero_rpow h1mε_pos.ne', mul_zero]
    simp
  · have hd : 0 < dist x y := dist_pos.mpr hxy
    let a_tau := -Real.log τ
    have ha_tau : 0 < a_tau := by
      dsimp [a_tau]
      linarith [Real.log_neg hτ0 (by linarith : τ < 1)]
    let y_star := (dist x y / β) ^ (1 - ε)
    have hystar_pos : 0 < y_star := Real.rpow_pos_of_pos (div_pos hd hβ0) _
    let v_star := -Real.log y_star / a_tau
    let i_star : ℤ := Int.ceil v_star
    have hv_le : v_star ≤ (i_star : ℝ) := Int.le_ceil v_star
    have hv_gt : (i_star : ℝ) - 1 < v_star := Int.le_ceil_iff.mp le_rfl
    have htau_istar : τ ^ i_star ≤ y_star := by
      have h1 : -Real.log y_star ≤ (i_star : ℝ) * a_tau := (div_le_iff₀ ha_tau).mp hv_le
      have h2 : Real.log τ * (i_star : ℝ) ≤ Real.log y_star := by dsimp [a_tau] at h1; linarith
      rw [← Real.rpow_intCast τ i_star, Real.rpow_def_of_pos hτ0, ← Real.exp_log hystar_pos]
      exact Real.exp_le_exp.mpr h2
    have htau_istar_m1 : y_star < τ ^ (i_star - 1) := by
      have h1 : ((i_star : ℝ) - 1) * a_tau < -Real.log y_star := (lt_div_iff₀ ha_tau).mp hv_gt
      have h2 : Real.log y_star < Real.log τ * ((i_star - 1 : ℤ) : ℝ) := by
        push_cast; dsimp [a_tau] at h1; linarith
      rw [← Real.rpow_intCast τ (i_star - 1), Real.rpow_def_of_pos hτ0,
        ← Real.exp_log hystar_pos]
      exact Real.exp_lt_exp.mpr h2
    have hystar_eq : y_star = β ^ (-(1 - ε)) * dist x y ^ (1 - ε) := by
      dsimp [y_star]
      rw [Real.div_rpow hd.le hβ0.le, Real.rpow_neg hβ0.le, div_eq_inv_mul]
    have htri : |∑ t ∈ Finset.range N_scales, (coord t x - coord t y)| ≤
        ∑ t ∈ Finset.range N_scales, |coord t x - coord t y| := Finset.abs_sum_le_sum_abs _ _
    have hsplit_abs := (Finset.sum_filter_add_sum_filter_not (Finset.range N_scales)
      (fun t : ℕ ↦ i_star ≤ i_min + (t : ℤ)) (fun t ↦ |coord t x - coord t y|)).symm
    rw [hsplit_abs] at htri
    have hhi_sum : (∑ t ∈ (Finset.range N_scales).filter (fun t : ℕ ↦ i_star ≤ i_min + (t : ℤ)),
        |coord t x - coord t y|) ≤ 2 * (β ^ (-(1 - ε)) * dist x y ^ (1 - ε)) := by
      have h1 : (∑ t ∈ (Finset.range N_scales).filter (fun t : ℕ ↦ i_star ≤ i_min + (t : ℤ)),
          |coord t x - coord t y|) ≤
          ∑ t ∈ (Finset.range N_scales).filter (fun t : ℕ ↦ i_star ≤ i_min + (t : ℤ)),
            τ ^ (i_min + (t : ℤ)) :=
        Finset.sum_le_sum fun t _ ↦ hbdd t x y
      have h2 := sum_zpow_tail_le hτ0 (by linarith) i_min i_star N_scales
      have h3 : 2 * τ ^ i_star ≤ 2 * (β ^ (-(1 - ε)) * dist x y ^ (1 - ε)) := by
        rw [← hystar_eq]
        linarith
      exact h1.trans (h2.trans h3)
    have hlo_sum : (∑ t ∈ (Finset.range N_scales).filter (fun t : ℕ ↦ ¬ i_star ≤ i_min + (t : ℤ)),
        |coord t x - coord t y|) ≤ (1 / ε) * (β ^ (-(1 - ε)) * dist x y ^ (1 - ε)) := by
      have h1 : (∑ t ∈ (Finset.range N_scales).filter (fun t : ℕ ↦ ¬ i_star ≤ i_min + (t : ℤ)),
          |coord t x - coord t y|) ≤
          ∑ t ∈ (Finset.range N_scales).filter (fun t : ℕ ↦ ¬ i_star ≤ i_min + (t : ℤ)),
            (τ ^ (i_min + (t : ℤ)) / (β * (τ ^ (i_min + (t : ℤ))) ^ ((1 - ε)⁻¹))) * dist x y :=
        Finset.sum_le_sum fun t _ ↦ hlip t x y
      have h2 := sum_lipschitz_head_le hτ0 hτ1 hε0 hε1 hβ0 hd i_min i_star N_scales htau_istar_m1
      rw [mul_assoc] at h2
      exact h1.trans h2
    have h2_le_div : 2 + 1 / ε ≤ 3 / ε := by
      have h2 : 2 ≤ 2 / ε := by rw [le_div_iff₀ hε0]; linarith
      have hsum : 2 / ε + 1 / ε = 3 / ε := by ring
      linarith
    have hcomb : |∑ t ∈ Finset.range N_scales, (coord t x - coord t y)| ≤
        (2 + 1 / ε) * (β ^ (-(1 - ε)) * dist x y ^ (1 - ε)) := by
      have hring : (2 + 1 / ε) * (β ^ (-(1 - ε)) * dist x y ^ (1 - ε)) =
          2 * (β ^ (-(1 - ε)) * dist x y ^ (1 - ε)) +
            (1 / ε) * (β ^ (-(1 - ε)) * dist x y ^ (1 - ε)) := by ring
      linarith
    calc |∑ t ∈ Finset.range N_scales, (coord t x - coord t y)|
        ≤ (2 + 1 / ε) * (β ^ (-(1 - ε)) * dist x y ^ (1 - ε)) := hcomb
      _ ≤ (3 / ε) * (β ^ (-(1 - ε)) * dist x y ^ (1 - ε)) :=
          mul_le_mul_of_nonneg_right h2_le_div (by positivity)
      _ = ((3 / ε) * β ^ (-(1 - ε))) * dist x y ^ (1 - ε) := by ring

private lemma exists_good_scale_config {X : Type*} [MetricSpace X] [Fintype X]
    {K D₀ M L n_part n_net k_pack : ℕ} (hK2 : 2 ≤ K) (hM1 : 1 ≤ M) (hL1 : 1 ≤ L)
    {τ s_cur s_prev τ_cur β δ_cur : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1 / 64) (hs_cur : 0 < s_cur) (hs_prev : 0 < s_prev)
    (hs_lt : s_cur < s_prev) (hτ_cur : 0 < τ_cur) (hβ1 : β ≤ 1 / 2)
    (hβ_eq : β = τ / (2000 * Real.log (K : ℝ)))
    (hM_eq : M = Nat.floor (1 / (17 * β)))
    (hL_eq : L = Nat.ceil (16 / τ))
    (hR_pack : 8 * s_prev ≤ (2 : ℝ) ^ k_pack * δ_cur)
    (hlll_crit : 4 * (40 * τ) ^ D₀ * ((K ^ (2 * (k_pack + 1)) : ℕ) + 1 : ℝ) ≤ 1)
    (centers_part : Fin n_part → X)
    (hcov_part : ∀ z : X, ∃ j : Fin n_part, dist z (centers_part j) ≤ s_cur / 4)
    (hpack_part : ∀ z : X,
      (Finset.univ.filter fun j : Fin n_part ↦ dist z (centers_part j) ≤ s_cur).card ≤ K ^ 3)
    (netPts : Fin n_net → X)
    (hnet_pack : ∀ (z : X) {R : ℝ}, 0 ≤ R → R ≤ (2 : ℝ) ^ k_pack * δ_cur →
      (Finset.univ.filter fun a : Fin n_net ↦ dist z (netPts a) ≤ R).card ≤ K ^ (k_pack + 1))
    (S_prev : Fin (2 * D₀) → X → X → ℝ) :
    ∃ ω : ∀ a : Fin (2 * D₀) × (Fin n_part ⊕ Fin n_part), ScaleFiber M L n_part a.2,
      ∀ (au av : Fin n_net),
        s_cur < dist (netPts au) (netPts av) →
        dist (netPts au) (netPts av) ≤ 3 * s_prev →
        (Finset.univ.filter fun k : Fin (2 * D₀) ↦
          |scaleCoord hs_cur hM1 τ_cur β centers_part hcov_part (fun y ↦ ω (k, y)) (netPts au) -
            scaleCoord hs_cur hM1 τ_cur β centers_part hcov_part (fun y ↦ ω (k, y)) (netPts av) +
            S_prev k (netPts au) (netPts av)| < 4 * τ * τ_cur).card < D₀ := by
  classical
  subst hβ_eq hM_eq hL_eq
  let w₀ := scaleFiberWeight K (Nat.floor (1 / (17 * (τ / (2000 * Real.log (K : ℝ))))))
    (Nat.ceil (16 / τ)) n_part
  have hw₀ : IsProbWeight w₀ := isProbWeight_scaleFiberWeight hK2 hM1 hL1 n_part
  let Cfg := ∀ a : Fin (2 * D₀) × (Fin n_part ⊕ Fin n_part),
    ScaleFiber (Nat.floor (1 / (17 * (τ / (2000 * Real.log (K : ℝ))))))
      (Nat.ceil (16 / τ)) n_part a.2
  let w_m : ∀ a : Fin (2 * D₀) × (Fin n_part ⊕ Fin n_part),
      ScaleFiber (Nat.floor (1 / (17 * (τ / (2000 * Real.log (K : ℝ))))))
        (Nat.ceil (16 / τ)) n_part a.2 → ℝ := fun a b ↦ w₀ a.2 b
  have hw_m : IsProbWeight w_m := ⟨fun a b ↦ hw₀.1 a.2 b, fun a ↦ hw₀.2 a.2⟩
  let ActivePair := {p : Fin n_net × Fin n_net //
    s_cur < dist (netPts p.1) (netPts p.2) ∧ dist (netPts p.1) (netPts p.2) ≤ 3 * s_prev}
  let β := τ / (2000 * Real.log (K : ℝ))
  let supp : ActivePair → Finset (Fin (2 * D₀) × (Fin n_part ⊕ Fin n_part)) := fun p ↦
    let nearCtr : Finset (Fin n_part) :=
      Finset.univ.filter fun j ↦
        dist (netPts p.1.1) (centers_part j) ≤ s_cur ∨
          dist (netPts p.1.2) (centers_part j) ≤ s_cur
    (Finset.univ : Finset (Fin (2 * D₀))) ×ˢ
      (nearCtr.map Function.Embedding.inl ∪ nearCtr.map Function.Embedding.inr)
  let failBlock : ActivePair → Fin (2 * D₀) → Cfg → Prop := fun p k ω ↦
    |scaleCoord hs_cur hM1 τ_cur β centers_part hcov_part (fun y ↦ ω (k, y)) (netPts p.1.1) -
      scaleCoord hs_cur hM1 τ_cur β centers_part hcov_part (fun y ↦ ω (k, y)) (netPts p.1.2) +
      S_prev k (netPts p.1.1) (netPts p.1.2)| < 4 * τ * τ_cur
  let bad : ActivePair → Cfg → Prop := fun p ω ↦
    D₀ ≤ (Finset.univ.filter fun k : Fin (2 * D₀) ↦ failBlock p k ω).card
  have hloc_bad : ∀ p ω₁ ω₂, (∀ a ∈ supp p, ω₁ a = ω₂ a) → (bad p ω₁ ↔ bad p ω₂) := by
    intro p ω₁ ω₂ heq
    have hcoord_eq : ∀ k : Fin (2 * D₀), failBlock p k ω₁ ↔ failBlock p k ω₂ := by
      intro k
      have hu : scaleCoord hs_cur hM1 τ_cur β centers_part hcov_part
          (fun y ↦ ω₁ (k, y)) (netPts p.1.1) =
          scaleCoord hs_cur hM1 τ_cur β centers_part hcov_part
            (fun y ↦ ω₂ (k, y)) (netPts p.1.1) := by
        refine scaleCoord_congr_of_dist_le hs_cur hβ1 hM1 centers_part hcov_part _ fun j hj ↦
          ⟨?_, ?_⟩
        · exact heq (k, Sum.inl j) (by simp [supp, hj])
        · exact heq (k, Sum.inr j) (by simp [supp, hj])
      have hv : scaleCoord hs_cur hM1 τ_cur β centers_part hcov_part
          (fun y ↦ ω₁ (k, y)) (netPts p.1.2) =
          scaleCoord hs_cur hM1 τ_cur β centers_part hcov_part
            (fun y ↦ ω₂ (k, y)) (netPts p.1.2) := by
        refine scaleCoord_congr_of_dist_le hs_cur hβ1 hM1 centers_part hcov_part _ fun j hj ↦
          ⟨?_, ?_⟩
        · exact heq (k, Sum.inl j) (by simp [supp, hj])
        · exact heq (k, Sum.inr j) (by simp [supp, hj])
      dsimp [failBlock]
      rw [hu, hv]
    have hfilt : (Finset.univ.filter fun k : Fin (2 * D₀) ↦ failBlock p k ω₁) =
        Finset.univ.filter fun k : Fin (2 * D₀) ↦ failBlock p k ω₂ := by
      ext k
      simp [hcoord_eq k]
    dsimp [bad]
    rw [hfilt]
  have hdeg_bad : ∀ p : ActivePair,
      (Finset.univ.filter fun q : ActivePair ↦
        q ≠ p ∧ ¬ Disjoint (supp p) (supp q)).card ≤ K ^ (2 * (k_pack + 1)) := by
    intro p
    let u := netPts p.1.1
    let B_near : Finset (Fin n_net) :=
      Finset.univ.filter fun a ↦ dist u (netPts a) ≤ 8 * s_prev
    have hB_card : B_near.card ≤ K ^ (k_pack + 1) :=
      hnet_pack u (by positivity) hR_pack
    let Nbr := Finset.univ.filter fun q : ActivePair ↦
      q ≠ p ∧ ¬ Disjoint (supp p) (supp q)
    have himg_sub : Nbr.image Subtype.val ⊆ B_near ×ˢ B_near := by
      intro pair hpair
      rcases Finset.mem_image.mp hpair with ⟨q, hq, rfl⟩
      obtain ⟨_, _, hnd⟩ := Finset.mem_filter.mp hq
      obtain ⟨⟨_, s_item⟩, hmem_p, hmem_q⟩ := Finset.not_disjoint_iff.mp hnd
      have hj_ex : ∃ j : Fin n_part,
          (dist u (centers_part j) ≤ s_cur ∨ dist (netPts p.1.2) (centers_part j) ≤ s_cur) ∧
          (dist (netPts q.1.1) (centers_part j) ≤ s_cur ∨
            dist (netPts q.1.2) (centers_part j) ≤ s_cur) := by
        rcases s_item with j | j <;>
        · refine ⟨j, ?_, ?_⟩
          · simpa [supp] using hmem_p
          · simpa [supp] using hmem_q
      obtain ⟨j, hjp, hjq⟩ := hj_ex
      have hdu_j : dist u (centers_part j) ≤ 4 * s_prev := by
        rcases hjp with h1 | h2
        · linarith
        · have hp_hi := p.2.2
          linarith [dist_triangle u (netPts p.1.2) (centers_part j)]
      have hdq1_j : dist (netPts q.1.1) (centers_part j) ≤ 4 * s_prev := by
        rcases hjq with h1 | h2
        · linarith
        · have hq_hi := q.2.2
          linarith [dist_triangle (netPts q.1.1) (netPts q.1.2) (centers_part j)]
      have hdq2_j : dist (netPts q.1.2) (centers_part j) ≤ 4 * s_prev := by
        rcases hjq with h1 | h2
        · have hq_hi := q.2.2
          linarith [dist_triangle (netPts q.1.2) (netPts q.1.1) (centers_part j),
            dist_comm (netPts q.1.2) (netPts q.1.1)]
        · linarith
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      · linarith [dist_triangle_right u (netPts q.1.1) (centers_part j)]
      · linarith [dist_triangle_right u (netPts q.1.2) (centers_part j)]
    have hcard_eq : (Nbr.image Subtype.val).card = Nbr.card :=
      Finset.card_image_of_injective Nbr Subtype.val_injective
    calc Nbr.card = (Nbr.image Subtype.val).card := hcard_eq.symm
      _ ≤ (B_near ×ˢ B_near).card := Finset.card_le_card himg_sub
      _ = B_near.card * B_near.card := Finset.card_product _ _
      _ ≤ K ^ (k_pack + 1) * K ^ (k_pack + 1) := Nat.mul_le_mul hB_card hB_card
      _ = K ^ (2 * (k_pack + 1)) := by rw [← pow_add, two_mul]
  have hprob_bad : ∀ p : ActivePair, weightedPiProb w_m (bad p) ≤ (40 * τ) ^ D₀ := by
    intro p
    have hsingle : ∀ k : Fin (2 * D₀), weightedPiProb w_m (failBlock p k) ≤ 10 * τ := by
      intro k
      have hm := weightedPiProb_block_marginal hw₀ k
        (fun ω₀ ↦ |scaleCoord hs_cur hM1 τ_cur β centers_part hcov_part ω₀ (netPts p.1.1) -
          scaleCoord hs_cur hM1 τ_cur β centers_part hcov_part ω₀ (netPts p.1.2) +
          S_prev k (netPts p.1.1) (netPts p.1.2)| < 4 * τ * τ_cur)
      dsimp only [w_m, failBlock] at hm ⊢
      rw [hm]
      exact weightedPiProb_scaleCoord_bad_le hK2 hτ0 hτ1 hs_cur hτ_cur
        centers_part hcov_part hpack_part p.2.1 (S_prev k (netPts p.1.1) (netPts p.1.2))
    have hcard := weightedPiProb_card_filter_ge_le hw_m (failBlock p)
      (fun k f g hfg ↦ by
        have hfn : (fun y ↦ f (k, y)) = (fun y ↦ g (k, y)) := funext hfg
        dsimp [failBlock]
        rw [hfn])
      (by positivity) hsingle
    have heq_p : (4 * (10 * τ)) ^ D₀ = (40 * τ) ^ D₀ := by ring
    rwa [heq_p] at hcard
  obtain ⟨ω, hω⟩ := exists_forall_not_of_weightedPiProb_localLemma hw_m supp bad
    hloc_bad hdeg_bad (by positivity) hlll_crit hprob_bad
  refine ⟨ω, fun au av hlo hhi ↦ ?_⟩
  have hnot := hω ⟨(au, av), ⟨hlo, hhi⟩⟩
  dsimp only [bad, failBlock, β] at hnot
  exact not_le.mp hnot

private lemma exists_euclidean_from_good_coords {X : Type*} [MetricSpace X]
    {D₀ N_scales : ℕ} (hD₀_pos : 1 ≤ D₀)
    {τ ε M_up B_hi : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1 / 64)
    (hε0 : 0 < ε) (hε1 : ε ≤ 2⁻¹) (hM_up_pos : 0 < M_up) (hM_gt1 : 1 < M_up)
    (hdist_const : (4 / τ ^ 2) * M_up ≤ B_hi)
    (i_min : ℤ)
    (s_scale : ℤ → ℝ) (hs_pos : ∀ i : ℤ, 0 < s_scale i)
    (hs_snow : ∀ i : ℤ, (s_scale i) ^ (1 - ε) = τ ^ i)
    (hs_ratio : ∀ i : ℤ, s_scale i < s_scale (i - 1) / 64)
    (n_net : ℕ → ℕ) (netPts : ∀ t : ℕ, Fin (n_net t) → X)
    (hnet_cov : ∀ (t : ℕ) (z : X),
      ∃ a : Fin (n_net t), dist z (netPts t a) ≤ s_scale (i_min + (t : ℤ)) *
        (τ / (4 * M_up)) ^ ((1 - ε)⁻¹))
    (coord : ℕ → Fin (2 * D₀) → X → ℝ)
    (hbdd : ∀ (t : ℕ) (k : Fin (2 * D₀)) (x y : X),
      |coord t k x - coord t k y| ≤ τ ^ (i_min + (t : ℤ)))
    (hdet_upper : ∀ (k : Fin (2 * D₀)) (x y : X),
      |∑ t ∈ Finset.range N_scales, (coord t k x - coord t k y)| ≤ M_up * dist x y ^ (1 - ε))
    (hgood : ∀ t < N_scales, ∀ (au av : Fin (n_net t)),
      s_scale (i_min + (t : ℤ)) < dist (netPts t au) (netPts t av) →
      dist (netPts t au) (netPts t av) ≤ 3 * s_scale (i_min + (t : ℤ) - 1) →
      (Finset.univ.filter fun k : Fin (2 * D₀) ↦
        |∑ q ∈ Finset.range (t + 1),
          (coord q k (netPts t au) - coord q k (netPts t av))| <
          4 * τ * τ ^ (i_min + (t : ℤ))).card < D₀)
    (hcrit : ∀ x y : X, x ≠ y → ∃ t₀ < N_scales,
      (dist x y / 2) ^ (1 - ε) ≤ τ ^ (i_min + (t₀ : ℤ) - 1) ∧
      2 * s_scale (i_min + (t₀ : ℤ)) < dist x y ∧
      dist x y ≤ 2 * s_scale (i_min + (t₀ : ℤ) - 1)) :
    ∃ f : X → EuclideanSpace ℝ (Fin (2 * D₀)),
      ∀ x y : X,
        dist x y ^ (1 - ε) ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ B_hi * dist x y ^ (1 - ε) := by
  classical
  have hε_half : ε ≤ 1 / 2 := by norm_num at hε1; exact hε1
  have h1mε_pos : 0 < 1 - ε := by linarith only [hε_half]
  let F₀ : X → EuclideanSpace ℝ (Fin (2 * D₀)) := fun x ↦
    WithLp.toLp 2 fun k : Fin (2 * D₀) ↦
      (∑ t ∈ Finset.range N_scales, coord t k x) / √((2 * D₀ : ℕ) : ℝ)
  have h2D₀_pos : (0 : ℝ) < (2 * D₀ : ℕ) := by exact_mod_cast (show 0 < 2 * D₀ by omega)
  have hF₀_upper : ∀ x y : X, dist (F₀ x) (F₀ y) ≤ M_up * dist x y ^ (1 - ε) := by
    intro x y
    have hsq : dist (F₀ x) (F₀ y) ^ 2 ≤ (M_up * dist x y ^ (1 - ε)) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]
      have hcoord_sq : ∀ k : Fin (2 * D₀),
          dist ((F₀ x) k) ((F₀ y) k) ^ 2 ≤
            (M_up * dist x y ^ (1 - ε)) ^ 2 / ((2 * D₀ : ℕ) : ℝ) := by
        intro k
        have hdiff : dist ((F₀ x) k) ((F₀ y) k) =
            |∑ t ∈ Finset.range N_scales,
              (coord t k x - coord t k y)| / √((2 * D₀ : ℕ) : ℝ) := by
          change |_ / √((2 * D₀ : ℕ) : ℝ) - _ / √((2 * D₀ : ℕ) : ℝ)| = _
          rw [← sub_div, ← Finset.sum_sub_distrib, abs_div,
            abs_of_pos (Real.sqrt_pos.mpr h2D₀_pos)]
        rw [hdiff, div_pow, Real.sq_sqrt h2D₀_pos.le]
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (hdet_upper k x y) 2) h2D₀_pos.le
      calc ∑ k : Fin (2 * D₀), dist ((F₀ x) k) ((F₀ y) k) ^ 2
          ≤ ∑ _k : Fin (2 * D₀), (M_up * dist x y ^ (1 - ε)) ^ 2 / ((2 * D₀ : ℕ) : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ hcoord_sq k
        _ = ((2 * D₀ : ℕ) : ℝ) * ((M_up * dist x y ^ (1 - ε)) ^ 2 / ((2 * D₀ : ℕ) : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (M_up * dist x y ^ (1 - ε)) ^ 2 := mul_div_cancel₀ _ h2D₀_pos.ne'
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
  have hF₀_lower : ∀ x y : X, (τ ^ 2 / 4) * dist x y ^ (1 - ε) ≤ dist (F₀ x) (F₀ y) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      rw [dist_self, Real.zero_rpow h1mε_pos.ne', mul_zero]
      exact dist_nonneg
    · obtain ⟨t₀, ht₀_lt, hcrit_tau_hi, hcrit_d_lo, hcrit_d_hi⟩ := hcrit x y hxy
      let δ₀ := s_scale (i_min + (t₀ : ℤ)) * (τ / (4 * M_up)) ^ ((1 - ε)⁻¹)
      obtain ⟨au, hau⟩ := hnet_cov t₀ x
      obtain ⟨av, hav⟩ := hnet_cov t₀ y
      let u := netPts t₀ au
      let v := netPts t₀ av
      change dist x u ≤ δ₀ at hau
      change dist y v ≤ δ₀ at hav
      have hδ_snow : M_up * δ₀ ^ (1 - ε) = (τ / 4) * τ ^ (i_min + (t₀ : ℤ)) := by
        dsimp [δ₀]
        rw [Real.mul_rpow (hs_pos _).le (by positivity), hs_snow _,
          ← Real.rpow_mul (by positivity), inv_mul_cancel₀ h1mε_pos.ne', Real.rpow_one]
        have hMne : M_up ≠ 0 := hM_up_pos.ne'
        field_simp
      have hδ_lt_quarter : δ₀ < s_scale (i_min + (t₀ : ℤ)) / 4 := by
        have hfrac_lt : τ / (4 * M_up) < 1 / 4 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith only [hτ1, hM_gt1]
        have hpow_le : (τ / (4 * M_up)) ^ ((1 - ε)⁻¹) ≤ τ / (4 * M_up) := by
          calc (τ / (4 * M_up)) ^ ((1 - ε)⁻¹) ≤ (τ / (4 * M_up)) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith only [hfrac_lt])
                  (one_le_inv₀ h1mε_pos |>.mpr (by linarith only [hε0]))
            _ = τ / (4 * M_up) := Real.rpow_one _
        calc δ₀ = s_scale (i_min + (t₀ : ℤ)) * (τ / (4 * M_up)) ^ ((1 - ε)⁻¹) := rfl
          _ < s_scale (i_min + (t₀ : ℤ)) * (1 / 4) :=
              mul_lt_mul_of_pos_left (hpow_le.trans_lt hfrac_lt) (hs_pos _)
          _ = s_scale (i_min + (t₀ : ℤ)) / 4 := by ring
      have huv_lo : s_scale (i_min + (t₀ : ℤ)) < dist u v := by
        have htri : dist x y ≤ dist x u + dist u v + dist v y := dist_triangle4 x u v y
        have hvy : dist v y = dist y v := dist_comm v y
        have hsi_pos := hs_pos (i_min + (t₀ : ℤ))
        linarith only [hcrit_d_lo, htri, hvy, hau, hav, hδ_lt_quarter, hsi_pos]
      have huv_hi : dist u v ≤ 3 * s_scale (i_min + (t₀ : ℤ) - 1) := by
        have htri : dist u v ≤ dist u x + dist x y + dist y v := dist_triangle4 u x y v
        have hux : dist u x = dist x u := dist_comm u x
        have hsi_lt := hs_ratio (i_min + (t₀ : ℤ))
        have hsm1_pos := hs_pos (i_min + (t₀ : ℤ) - 1)
        linarith only [hcrit_d_hi, htri, hux, hau, hav, hδ_lt_quarter, hsi_lt, hsm1_pos]
      have hgood_p₀ := hgood t₀ ht₀_lt au av huv_lo huv_hi
      let badSet := Finset.univ.filter fun k : Fin (2 * D₀) ↦
        |∑ q ∈ Finset.range (t₀ + 1),
          (coord q k u - coord q k v)| < 4 * τ * τ ^ (i_min + (t₀ : ℤ))
      let goodSet := Finset.univ \ badSet
      have hgood_card : D₀ ≤ goodSet.card := by
        have h1 : goodSet.card + badSet.card = 2 * D₀ := by
          have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ badSet)
          rw [Finset.card_univ, Fintype.card_fin] at hs
          exact hs
        change badSet.card < D₀ at hgood_p₀
        omega
      have hgood_coord_lb : ∀ k ∈ goodSet,
          2 * τ * τ ^ (i_min + (t₀ : ℤ)) ≤
            |∑ t ∈ Finset.range N_scales, (coord t k u - coord t k v)| := by
        intro k hk
        have hnot_bad : 4 * τ * τ ^ (i_min + (t₀ : ℤ)) ≤
            |∑ q ∈ Finset.range (t₀ + 1), (coord q k u - coord q k v)| := by
          have hk' : k ∉ badSet := (Finset.mem_sdiff.mp hk).2
          rw [Finset.mem_filter] at hk'
          push Not at hk'
          exact hk' (Finset.mem_univ k)
        let tailRange : Finset ℕ :=
          (Finset.range N_scales).filter fun q : ℕ ↦ (i_min + (t₀ : ℤ)) + 1 ≤ i_min + (q : ℤ)
        have hsplit_sum : (∑ t ∈ Finset.range N_scales, (coord t k u - coord t k v)) =
            (∑ q ∈ Finset.range (t₀ + 1), (coord q k u - coord q k v)) +
            ∑ q ∈ tailRange, (coord q k u - coord q k v) := by
          have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range N_scales)
            (fun q : ℕ ↦ ¬ (i_min + (t₀ : ℤ)) + 1 ≤ i_min + (q : ℤ))
            (fun q ↦ coord q k u - coord q k v)).symm
          rw [hpart]
          congr 1
          · congr 1
            ext q
            simp only [Finset.mem_filter, Finset.mem_range]
            omega
          · congr 1
            ext q
            simp only [tailRange, Finset.mem_filter, not_not]
        have htail_le : |∑ q ∈ tailRange, (coord q k u - coord q k v)| ≤
            2 * τ * τ ^ (i_min + (t₀ : ℤ)) := by
          calc |∑ q ∈ tailRange, (coord q k u - coord q k v)|
              ≤ ∑ q ∈ tailRange, |coord q k u - coord q k v| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ q ∈ tailRange, τ ^ (i_min + (q : ℤ)) :=
                Finset.sum_le_sum fun q _ ↦ hbdd q k u v
            _ ≤ 2 * τ ^ ((i_min + (t₀ : ℤ)) + 1) :=
                sum_zpow_tail_le hτ0 (by linarith only [hτ1]) i_min ((i_min + (t₀ : ℤ)) + 1)
                  N_scales
            _ = 2 * τ * τ ^ (i_min + (t₀ : ℤ)) := by rw [zpow_add_one₀ hτ0.ne']; ring
        rw [hsplit_sum]
        let A_sum := ∑ q ∈ Finset.range (t₀ + 1), (coord q k u - coord q k v)
        let B_sum := ∑ q ∈ tailRange, (coord q k u - coord q k v)
        have hrev : |A_sum| ≤ |A_sum + B_sum| + |B_sum| := by
          simpa [abs_neg] using abs_add_le (A_sum + B_sum) (-B_sum)
        change 4 * τ * τ ^ (i_min + (t₀ : ℤ)) ≤ |A_sum| at hnot_bad
        change |B_sum| ≤ 2 * τ * τ ^ (i_min + (t₀ : ℤ)) at htail_le
        change 2 * τ * τ ^ (i_min + (t₀ : ℤ)) ≤ |A_sum + B_sum|
        linarith only [hnot_bad, htail_le, hrev]
      have hF₀_uv : τ * τ ^ (i_min + (t₀ : ℤ)) ≤ dist (F₀ u) (F₀ v) := by
        have hsq : (τ * τ ^ (i_min + (t₀ : ℤ))) ^ 2 ≤ dist (F₀ u) (F₀ v) ^ 2 := by
          rw [EuclideanSpace.dist_sq_eq]
          have hsub_sum : ∑ k ∈ goodSet, dist ((F₀ u) k) ((F₀ v) k) ^ 2 ≤
              ∑ k : Fin (2 * D₀), dist ((F₀ u) k) ((F₀ v) k) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
          have hterm_ge : ∀ k ∈ goodSet,
              (2 * τ * τ ^ (i_min + (t₀ : ℤ))) ^ 2 / ((2 * D₀ : ℕ) : ℝ) ≤
                dist ((F₀ u) k) ((F₀ v) k) ^ 2 := by
            intro k hk
            have hdiff : dist ((F₀ u) k) ((F₀ v) k) =
                |∑ t ∈ Finset.range N_scales,
                  (coord t k u - coord t k v)| / √((2 * D₀ : ℕ) : ℝ) := by
              change |_ / √((2 * D₀ : ℕ) : ℝ) - _ / √((2 * D₀ : ℕ) : ℝ)| = _
              rw [← sub_div, ← Finset.sum_sub_distrib, abs_div,
                abs_of_pos (Real.sqrt_pos.mpr h2D₀_pos)]
            rw [hdiff, div_pow, Real.sq_sqrt h2D₀_pos.le]
            exact div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (hgood_coord_lb k hk) 2) h2D₀_pos.le
          have hgood_real : (D₀ : ℝ) ≤ goodSet.card := by exact_mod_cast hgood_card
          have hD₀_pos_r : (0 : ℝ) < D₀ := by exact_mod_cast hD₀_pos
          calc (τ * τ ^ (i_min + (t₀ : ℤ))) ^ 2
              ≤ 2 * (τ * τ ^ (i_min + (t₀ : ℤ))) ^ 2 := by
                have hnn := sq_nonneg (τ * τ ^ (i_min + (t₀ : ℤ)))
                linarith only [hnn]
            _ = (D₀ : ℝ) * ((2 * τ * τ ^ (i_min + (t₀ : ℤ))) ^ 2 / ((2 * D₀ : ℕ) : ℝ)) := by
                have hD0ne : (D₀ : ℝ) ≠ 0 := hD₀_pos_r.ne'
                push_cast
                field_simp
            _ ≤ (goodSet.card : ℝ) *
                  ((2 * τ * τ ^ (i_min + (t₀ : ℤ))) ^ 2 / ((2 * D₀ : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right hgood_real (by positivity)
            _ = ∑ _k ∈ goodSet, (2 * τ * τ ^ (i_min + (t₀ : ℤ))) ^ 2 / ((2 * D₀ : ℕ) : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ k ∈ goodSet, dist ((F₀ u) k) ((F₀ v) k) ^ 2 := Finset.sum_le_sum hterm_ge
            _ ≤ ∑ k : Fin (2 * D₀), dist ((F₀ u) k) ((F₀ v) k) ^ 2 := hsub_sum
        exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) dist_nonneg hsq
      have hF₀_xu : dist (F₀ x) (F₀ u) ≤ (τ / 4) * τ ^ (i_min + (t₀ : ℤ)) := by
        calc dist (F₀ x) (F₀ u)
            ≤ M_up * dist x u ^ (1 - ε) := hF₀_upper x u
          _ ≤ M_up * δ₀ ^ (1 - ε) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hau h1mε_pos.le)
                hM_up_pos.le
          _ = (τ / 4) * τ ^ (i_min + (t₀ : ℤ)) := hδ_snow
      have hF₀_vy : dist (F₀ v) (F₀ y) ≤ (τ / 4) * τ ^ (i_min + (t₀ : ℤ)) := by
        rw [dist_comm]
        calc dist (F₀ y) (F₀ v)
            ≤ M_up * dist y v ^ (1 - ε) := hF₀_upper y v
          _ ≤ M_up * δ₀ ^ (1 - ε) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hav h1mε_pos.le)
                hM_up_pos.le
          _ = (τ / 4) * τ ^ (i_min + (t₀ : ℤ)) := hδ_snow
      have hF₀_xy : (τ / 2) * τ ^ (i_min + (t₀ : ℤ)) ≤ dist (F₀ x) (F₀ y) := by
        have htri : dist (F₀ u) (F₀ v) ≤
            dist (F₀ u) (F₀ x) + dist (F₀ x) (F₀ y) + dist (F₀ y) (F₀ v) :=
          dist_triangle4 (F₀ u) (F₀ x) (F₀ y) (F₀ v)
        have hux : dist (F₀ u) (F₀ x) = dist (F₀ x) (F₀ u) := dist_comm _ _
        have hyv : dist (F₀ y) (F₀ v) = dist (F₀ v) (F₀ y) := dist_comm _ _
        linarith only [hF₀_uv, hF₀_xu, hF₀_vy, htri, hux, hyv]
      have hd_snow_le : dist x y ^ (1 - ε) ≤ (2 / τ) * τ ^ (i_min + (t₀ : ℤ)) := by
        have h2pow : (2 : ℝ) ^ (1 - ε) ≤ 2 := by
          calc (2 : ℝ) ^ (1 - ε) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hε0])
            _ = 2 := Real.rpow_one 2
        have hd2 : dist x y ^ (1 - ε) = 2 ^ (1 - ε) * (dist x y / 2) ^ (1 - ε) := by
          rw [← Real.mul_rpow (by norm_num) (by positivity)]
          congr 1
          ring
        have hzm1 : τ ^ (i_min + (t₀ : ℤ) - 1) = τ⁻¹ * τ ^ (i_min + (t₀ : ℤ)) := by
          rw [zpow_sub_one₀ hτ0.ne', mul_comm]
        rw [hd2]
        calc 2 ^ (1 - ε) * (dist x y / 2) ^ (1 - ε)
            ≤ 2 * τ ^ (i_min + (t₀ : ℤ) - 1) :=
              mul_le_mul h2pow hcrit_tau_hi (by positivity) (by norm_num)
          _ = (2 / τ) * τ ^ (i_min + (t₀ : ℤ)) := by rw [hzm1]; ring
      calc (τ ^ 2 / 4) * dist x y ^ (1 - ε)
          ≤ (τ ^ 2 / 4) * ((2 / τ) * τ ^ (i_min + (t₀ : ℤ))) :=
            mul_le_mul_of_nonneg_left hd_snow_le (by positivity)
        _ = (τ / 2) * τ ^ (i_min + (t₀ : ℤ)) := by
            have hτne : τ ≠ 0 := hτ0.ne'
            field_simp
            ring
        _ ≤ dist (F₀ x) (F₀ y) := hF₀_xy
  let f : X → EuclideanSpace ℝ (Fin (2 * D₀)) := fun x ↦ (4 / τ ^ 2) • F₀ x
  refine ⟨f, fun x y ↦ ?_⟩
  have hf_dist : dist (f x) (f y) = (4 / τ ^ 2) * dist (F₀ x) (F₀ y) := by
    dsimp [f]
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hf_dist]
  refine ⟨?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (hF₀_lower x y) (by positivity : 0 ≤ 4 / τ ^ 2)
    have h2 : (4 / τ ^ 2) * ((τ ^ 2 / 4) * dist x y ^ (1 - ε)) = dist x y ^ (1 - ε) := by
      have hτne : τ ≠ 0 := hτ0.ne'
      field_simp
    rwa [h2] at h1
  · calc (4 / τ ^ 2) * dist (F₀ x) (F₀ y)
        ≤ (4 / τ ^ 2) * (M_up * dist x y ^ (1 - ε)) :=
          mul_le_mul_of_nonneg_left (hF₀_upper x y) (by positivity)
      _ = ((4 / τ ^ 2) * M_up) * dist x y ^ (1 - ε) := by ring
      _ ≤ B_hi * dist x y ^ (1 - ε) :=
          mul_le_mul_of_nonneg_right hdist_const (by positivity)

end Helpers

/-- **Finite Quantitative Naor–Neiman Snowflaking Embedding**:
every finite metric space `X` with `[Nontrivial X]` and doubling constant `K ≥ 2` admits, for all
`0 < ε ≤ 1 / 2` and `0 < δ ≤ 1`, an embedding into `EuclideanSpace ℝ (Fin (2 * D₀))` (with
`D₀ = ⌈480 * log K / δ⌉₊`, satisfying `2 * D₀ ≤ 964 * log K / δ`) of `(1 - ε)`-snowflaked distortion
at most `12582912000 * (log K / ε) ^ (1 + δ)`. -/
theorem exists_finite_naorNeiman_embedding {X : Type*} [MetricSpace X] [Finite X] [Nontrivial X]
    {K : ℕ} (hK : IsDoublingWith K X) (hK2 : 2 ≤ K)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 2⁻¹) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let D₀ := Nat.ceil (480 * Real.log (K : ℝ) / δ)
    ∃ f : X → EuclideanSpace ℝ (Fin (2 * D₀)),
      ((2 * D₀ : ℕ) : ℝ) ≤ 964 * (Real.log (K : ℝ) / δ) ∧
      ∀ x y : X,
        dist x y ^ (1 - ε) ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤
          12582912000 * (Real.log (K : ℝ) / ε) ^ (1 + δ) * dist x y ^ (1 - ε) := by
  classical
  cases nonempty_fintype X
  intro D₀
  have hlogK : 2 / 3 < Real.log (K : ℝ) := log_K_gt_two_thirds hK2
  have hlogK_pos : 0 < Real.log (K : ℝ) := by linarith
  have hε_half : ε ≤ 1 / 2 := by norm_num at hε1; exact hε1
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hD₀_pos : 1 ≤ D₀ := Nat.ceil_pos.mpr (by positivity)
  have hdim_bound : ((2 * D₀ : ℕ) : ℝ) ≤ 964 * (Real.log (K : ℝ) / δ) := by
    have hlt1 : (D₀ : ℝ) < 480 * (Real.log (K : ℝ) / δ) + 1 := by
      rw [← mul_div_assoc]
      exact Nat.ceil_lt_add_one (by positivity)
    have hgt : 2 / 3 < Real.log (K : ℝ) / δ :=
      hlogK.trans_le (le_div_self hlogK_pos.le hδ0 hδ1)
    push_cast
    linarith
  let Λ := Real.log (K : ℝ) / ε
  have hΛ_gt : 4 / 3 < Λ := by
    have hle : (2 : ℝ) / 3 / (1 / 2) < Real.log (K : ℝ) / (1 / 2) :=
      div_lt_div_of_pos_right hlogK (by norm_num)
    have h2 : Real.log (K : ℝ) / (1 / 2) ≤ Λ := div_le_div_of_nonneg_left hlogK_pos.le hε0 hε_half
    linarith
  have hΛ1 : 1 < Λ := by linarith
  let τ := (1 / 64 : ℝ) * Λ ^ (-δ / 3)
  have hτ0 : 0 < τ := by dsimp [τ]; positivity
  have hτ1 : τ < 1 / 64 := by
    dsimp [τ]
    have hlt : Λ ^ (-δ / 3) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hΛ1 (by linarith)
    linarith
  let a_tau := -Real.log τ
  have ha_tau : 0 < a_tau := by
    dsimp [a_tau]
    linarith [Real.log_neg hτ0 (by linarith : τ < 1)]
  let β := τ / (2000 * Real.log (K : ℝ))
  have hβ0 : 0 < β := by dsimp [β]; positivity
  have hβ1 : β ≤ 1 / 90 := by
    dsimp [β]
    rw [div_le_iff₀ (by positivity)]
    linarith
  let M := Nat.floor (1 / (17 * β))
  have hM1 : 1 ≤ M := by
    have h5 : (5 : ℝ) ≤ 1 / (17 * β) := by rw [le_div_iff₀ (by positivity)]; linarith
    exact le_trans (by decide : 1 ≤ 5) (Nat.le_floor h5)
  let L := Nat.ceil (16 / τ)
  have hL1 : 1 ≤ L := Nat.ceil_pos.mpr (by positivity)
  let M_up := (3 / ε) * β ^ (-(1 - ε))
  have hM_up_pos : 0 < M_up := by dsimp [M_up]; positivity
  obtain ⟨hdist_const, hpack_const, hlll_crit⟩ :=
    distortion_and_packing_bounds hK2 hε0 hε1 hδ0 hδ1
  let s_scale : ℤ → ℝ := fun i ↦ (τ ^ i) ^ ((1 - ε)⁻¹)
  have hs_pos : ∀ i : ℤ, 0 < s_scale i := fun i ↦ Real.rpow_pos_of_pos (zpow_pos hτ0 i) _
  have hs_snow : ∀ i : ℤ, (s_scale i) ^ (1 - ε) = τ ^ i := fun i ↦ by
    dsimp [s_scale]
    rw [← Real.rpow_mul (zpow_pos hτ0 i).le, inv_mul_cancel₀ h1mε_pos.ne', Real.rpow_one]
  have hs_ratio : ∀ i : ℤ, s_scale i < s_scale (i - 1) / 64 := by
    intro i
    have hsplit : s_scale i = s_scale (i - 1) * τ ^ ((1 - ε)⁻¹) := by
      dsimp [s_scale]
      have hz : τ ^ i = τ ^ (i - 1) * τ := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega, zpow_add_one₀ hτ0.ne']
      rw [hz, Real.mul_rpow (zpow_pos hτ0 _).le hτ0.le]
    have hpow_le : τ ^ ((1 - ε)⁻¹) ≤ τ := by
      calc τ ^ ((1 - ε)⁻¹) ≤ τ ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hτ0 (by linarith)
              (one_le_inv₀ h1mε_pos |>.mpr (by linarith))
        _ = τ := Real.rpow_one τ
    have hsm1_pos : 0 < s_scale (i - 1) := hs_pos (i - 1)
    have h1 : s_scale i ≤ s_scale (i - 1) * τ := by rw [hsplit]; nlinarith
    nlinarith
  let critScale : X × X → ℤ := fun p ↦
    Int.floor (-Real.log ((dist p.1 p.2 / 2) ^ (1 - ε)) / a_tau) + 1
  have hcrit_bounds : ∀ x y : X, x ≠ y →
      (dist x y / 2) ^ (1 - ε) ≤ τ ^ (critScale (x, y) - 1) ∧
      2 * s_scale (critScale (x, y)) < dist x y ∧
      dist x y ≤ 2 * s_scale (critScale (x, y) - 1) := by
    intro x y hxy
    have hd : 0 < dist x y := dist_pos.mpr hxy
    let y_val := (dist x y / 2) ^ (1 - ε)
    have hy_pos : 0 < y_val := Real.rpow_pos_of_pos (by positivity) _
    let v := -Real.log y_val / a_tau
    let i := critScale (x, y)
    have hv_lt : v < (i : ℝ) := by
      dsimp [i, critScale, v, y_val]
      push_cast
      exact Int.floor_le_iff.mp le_rfl
    have hv_ge : (i : ℝ) - 1 ≤ v := by
      dsimp [i, critScale, v, y_val]
      push_cast
      linarith [Int.floor_le (-Real.log ((dist x y / 2) ^ (1 - ε)) / a_tau)]
    have hlo_tau : τ ^ i < y_val := by
      have h1 : -Real.log y_val < (i : ℝ) * a_tau := (div_lt_iff₀ ha_tau).mp hv_lt
      have h2 : Real.log τ * (i : ℝ) < Real.log y_val := by dsimp [a_tau] at h1; linarith
      rw [← Real.rpow_intCast τ i, Real.rpow_def_of_pos hτ0, ← Real.exp_log hy_pos]
      exact Real.exp_lt_exp.mpr h2
    have hhi_tau : y_val ≤ τ ^ (i - 1) := by
      have h1 : ((i : ℝ) - 1) * a_tau ≤ -Real.log y_val := (le_div_iff₀ ha_tau).mp hv_ge
      have h2 : Real.log y_val ≤ Real.log τ * ((i - 1 : ℤ) : ℝ) := by
        push_cast
        dsimp [a_tau] at h1
        linarith
      rw [← Real.rpow_intCast τ (i - 1), Real.rpow_def_of_pos hτ0, ← Real.exp_log hy_pos]
      exact Real.exp_le_exp.mpr h2
    have hy_inv : y_val ^ ((1 - ε)⁻¹) = dist x y / 2 := by
      dsimp [y_val]
      rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ h1mε_pos.ne', Real.rpow_one]
    have hlo_d : 2 * s_scale i < dist x y := by
      have h1 : s_scale i < y_val ^ ((1 - ε)⁻¹) :=
        Real.rpow_lt_rpow (zpow_pos hτ0 i).le hlo_tau (by positivity)
      rw [hy_inv] at h1
      linarith
    have hhi_d : dist x y ≤ 2 * s_scale (i - 1) := by
      have h1 : y_val ^ ((1 - ε)⁻¹) ≤ s_scale (i - 1) :=
        Real.rpow_le_rpow hy_pos.le hhi_tau (by positivity)
      rw [hy_inv] at h1
      linarith
    exact ⟨hhi_tau, hlo_d, hhi_d⟩
  let nePairs : Finset (X × X) := (Finset.univ : Finset (X × X)).filter fun p ↦ p.1 ≠ p.2
  have hnePairs : nePairs.Nonempty := by
    obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
    exact ⟨(x₀, x₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  let scaleSet : Finset ℤ := nePairs.image critScale
  have hscaleSet : scaleSet.Nonempty := hnePairs.image critScale
  let i_min : ℤ := scaleSet.min' hscaleSet
  let i_max : ℤ := scaleSet.max' hscaleSet
  let N_scales : ℕ := (i_max - i_min).toNat + 1
  have hnet_part : ∀ t : ℕ, ∃ (n : ℕ) (centers : Fin n → X),
      (∀ z : X, ∃ j : Fin n, dist z (centers j) ≤ s_scale (i_min + (t : ℤ)) / 4) ∧
      (∀ z : X, (Finset.univ.filter fun j : Fin n ↦
        dist z (centers j) ≤ s_scale (i_min + (t : ℤ))).card ≤ K ^ 3) := by
    intro t
    have hr : 0 < s_scale (i_min + (t : ℤ)) / 4 := div_pos (hs_pos _) (by norm_num)
    obtain ⟨n, centers, -, -, hcov, hpack⟩ := exists_indexed_separated_net (X := X) hr
    refine ⟨n, centers, hcov, fun z ↦ ?_⟩
    have hpow := hpack (k := 2) hK z (hs_pos _).le (by ring_nf; exact le_rfl)
    simpa using hpow
  choose n_part centers_part hcov_part hpack_part using hnet_part
  let Cfg : ℕ → Type := fun t ↦
    ∀ a : Fin (2 * D₀) × (Fin (n_part t) ⊕ Fin (n_part t)), ScaleFiber M L (n_part t) a.2
  let defaultCfg : ∀ t : ℕ, Cfg t := fun _ a ↦
    match a.2 with
    | Sum.inl _ => ⟨0, by omega⟩
    | Sum.inr _ => ⟨0, by omega⟩
  let singleCoord : ∀ (t : ℕ), Cfg t → Fin (2 * D₀) → X → ℝ := fun t ω k x ↦
    scaleCoord (hs_pos (i_min + (t : ℤ))) hM1 (τ ^ (i_min + (t : ℤ))) β
      (centers_part t) (hcov_part t) (fun y ↦ ω (k, y)) x
  let δ_net : ℕ → ℝ := fun t ↦ s_scale (i_min + (t : ℤ)) * (τ / (4 * M_up)) ^ ((1 - ε)⁻¹)
  have hδ_net_pos : ∀ t : ℕ, 0 < δ_net t := fun t ↦
    mul_pos (hs_pos _) (Real.rpow_pos_of_pos (by positivity) _)
  let k_pack : ℕ := 71 + Nat.ceil (6 * Real.log Λ)
  have hnet_sep : ∀ t : ℕ, ∃ (n : ℕ) (pts : Fin n → X),
      (∀ z : X, ∃ a : Fin n, dist z (pts a) ≤ δ_net t) ∧
      (∀ (z : X) {R : ℝ}, 0 ≤ R → R ≤ (2 : ℝ) ^ k_pack * δ_net t →
        (Finset.univ.filter fun a : Fin n ↦ dist z (pts a) ≤ R).card ≤ K ^ (k_pack + 1)) := by
    intro t
    obtain ⟨n, pts, -, -, hcov, hpack⟩ := exists_indexed_separated_net (X := X) (hδ_net_pos t)
    exact ⟨n, pts, hcov, fun z {R} hR hRk ↦ hpack hK z hR hRk⟩
  choose n_net netPts hnet_cov hnet_pack using hnet_sep
  have hR_pack_all : ∀ t : ℕ, 8 * s_scale (i_min + (t : ℤ) - 1) ≤ (2 : ℝ) ^ k_pack * δ_net t := by
    intro t
    have hratio : (4 * M_up / τ ^ 2) ^ ((1 - ε)⁻¹) * δ_net t = s_scale (i_min + (t : ℤ) - 1) := by
      dsimp [δ_net, s_scale]
      rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
        ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      have hMne : M_up ≠ 0 := hM_up_pos.ne'
      have hτne : τ ≠ 0 := hτ0.ne'
      rw [zpow_sub_one₀ hτne]
      field_simp
    rw [← hratio, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpack_const (hδ_net_pos t).le
  have hexists_Ω : ∀ m : ℕ, ∃ Ω : ∀ t : ℕ, Cfg t,
      ∀ t < m, ∀ (au av : Fin (n_net t)),
        s_scale (i_min + (t : ℤ)) < dist (netPts t au) (netPts t av) →
        dist (netPts t au) (netPts t av) ≤ 3 * s_scale (i_min + (t : ℤ) - 1) →
        (Finset.univ.filter fun k : Fin (2 * D₀) ↦
          |∑ q ∈ Finset.range (t + 1),
            (singleCoord q (Ω q) k (netPts t au) - singleCoord q (Ω q) k (netPts t av))| <
            4 * τ * τ ^ (i_min + (t : ℤ))).card < D₀ := by
    intro m
    induction m with
    | zero => exact ⟨defaultCfg, fun _ ht ↦ absurd ht (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨Ω_prev, hprev⟩ := ih
      let S_prev : Fin (2 * D₀) → X → X → ℝ := fun k u v ↦
        ∑ q ∈ Finset.range m, (singleCoord q (Ω_prev q) k u - singleCoord q (Ω_prev q) k v)
      have hs_lt_m : s_scale (i_min + (m : ℤ)) < s_scale (i_min + (m : ℤ) - 1) := by
        have h1 := hs_ratio (i_min + (m : ℤ))
        have h2 := hs_pos (i_min + (m : ℤ) - 1)
        linarith
      obtain ⟨ω_m, hω_m⟩ := exists_good_scale_config hK2 hM1 hL1 hτ0 hτ1
        (hs_pos (i_min + (m : ℤ))) (hs_pos (i_min + (m : ℤ) - 1)) hs_lt_m
        (zpow_pos hτ0 (i_min + (m : ℤ))) (by linarith) rfl rfl rfl
        (hR_pack_all m) hlll_crit (centers_part m) (hcov_part m) (hpack_part m)
        (netPts m) (hnet_pack m) S_prev
      let Ω_next : ∀ t : ℕ, Cfg t := Function.update Ω_prev m ω_m
      refine ⟨Ω_next, fun t ht au av hlo hhi ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt_m | ht_eq
      · have hfilt_eq : (Finset.univ.filter fun k : Fin (2 * D₀) ↦
            |∑ q ∈ Finset.range (t + 1),
              (singleCoord q (Ω_next q) k (netPts t au) -
                singleCoord q (Ω_next q) k (netPts t av))| <
              4 * τ * τ ^ (i_min + (t : ℤ))) =
            Finset.univ.filter fun k : Fin (2 * D₀) ↦
              |∑ q ∈ Finset.range (t + 1),
                (singleCoord q (Ω_prev q) k (netPts t au) -
                  singleCoord q (Ω_prev q) k (netPts t av))| <
                4 * τ * τ ^ (i_min + (t : ℤ)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hsum_eq : (∑ q ∈ Finset.range (t + 1),
              (singleCoord q (Ω_next q) k (netPts t au) -
                singleCoord q (Ω_next q) k (netPts t av))) =
              ∑ q ∈ Finset.range (t + 1),
                (singleCoord q (Ω_prev q) k (netPts t au) -
                  singleCoord q (Ω_prev q) k (netPts t av)) := by
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            have hqm : q ≠ m := by have := Finset.mem_range.mp hq; omega
            dsimp only [Ω_next]
            rw [Function.update_of_ne hqm]
          rw [hsum_eq]
        rw [hfilt_eq]
        exact hprev t hlt_m au av hlo hhi
      · subst ht_eq
        have hnot_bad := hω_m au av hlo hhi
        have hfilt_eq : (Finset.univ.filter fun k : Fin (2 * D₀) ↦
            |∑ q ∈ Finset.range (t + 1),
              (singleCoord q (Ω_next q) k (netPts t au) -
                singleCoord q (Ω_next q) k (netPts t av))| <
              4 * τ * τ ^ (i_min + (t : ℤ))) =
            Finset.univ.filter fun k : Fin (2 * D₀) ↦
              |singleCoord t ω_m k (netPts t au) - singleCoord t ω_m k (netPts t av) +
                S_prev k (netPts t au) (netPts t av)| <
                4 * τ * τ ^ (i_min + (t : ℤ)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hsum_eq : (∑ q ∈ Finset.range (t + 1),
              (singleCoord q (Ω_next q) k (netPts t au) -
                singleCoord q (Ω_next q) k (netPts t av))) =
              singleCoord t ω_m k (netPts t au) - singleCoord t ω_m k (netPts t av) +
                S_prev k (netPts t au) (netPts t av) := by
            rw [Finset.sum_range_succ, add_comm]
            congr 1
            · dsimp only [Ω_next]
              rw [Function.update_self]
            · refine Finset.sum_congr rfl fun q hq ↦ ?_
              have hqm : q ≠ t := (Finset.mem_range.mp hq).ne
              dsimp only [Ω_next]
              rw [Function.update_of_ne hqm]
          rw [hsum_eq]
        rw [hfilt_eq]
        exact hnot_bad
  obtain ⟨Ω, hΩ_good⟩ := hexists_Ω N_scales
  have hdet_coord_upper : ∀ (k : Fin (2 * D₀)) (x y : X),
      |∑ t ∈ Finset.range N_scales, (singleCoord t (Ω t) k x - singleCoord t (Ω t) k y)| ≤
        M_up * dist x y ^ (1 - ε) := fun k x y ↦
    abs_sum_coord_diff_le hτ0 hτ1 hε0 hε1 hβ0 i_min N_scales (fun t z ↦ singleCoord t (Ω t) k z)
      (fun t a b ↦ (scaleCoord_bounds_and_abs_sub_le (hs_pos _) (zpow_pos hτ0 _) hβ0 hM1 hL1
        (centers_part t) (hcov_part t) _ a b).2)
      (fun t a b ↦ abs_scaleCoord_sub_le_mul_dist (hs_pos _) (zpow_pos hτ0 _) hβ0 hM1 hL1
        (centers_part t) (hcov_part t) _ a b) x y
  have hM_gt1 : 1 < M_up := by
    have h1 : 6 ≤ 3 / ε := by rw [le_div_iff₀ hε0]; linarith only [hε_half]
    have h2 : 1 ≤ β ^ (-(1 - ε)) := by
      rw [Real.rpow_neg hβ0.le, one_le_inv₀ (Real.rpow_pos_of_pos hβ0 _)]
      exact Real.rpow_le_one hβ0.le (by linarith only [hβ1]) h1mε_pos.le
    calc (1 : ℝ) < 6 * 1 := by norm_num
      _ ≤ (3 / ε) * β ^ (-(1 - ε)) := mul_le_mul h1 h2 zero_le_one (by positivity)
  obtain ⟨f, hf⟩ := exists_euclidean_from_good_coords hD₀_pos hτ0 hτ1 hε0 hε1 hM_up_pos hM_gt1
    hdist_const i_min s_scale hs_pos hs_snow hs_ratio n_net netPts hnet_cov
    (fun t k z ↦ singleCoord t (Ω t) k z)
    (fun t k a b ↦ (scaleCoord_bounds_and_abs_sub_le (hs_pos _) (zpow_pos hτ0 _) hβ0 hM1 hL1
      (centers_part t) (hcov_part t) _ a b).2)
    hdet_coord_upper hΩ_good
    (fun x y hxy ↦ by
      have himem : critScale (x, y) ∈ scaleSet :=
        Finset.mem_image_of_mem critScale (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
      have hi_lo : i_min ≤ critScale (x, y) := Finset.min'_le scaleSet _ himem
      have hi_hi : critScale (x, y) ≤ i_max := Finset.le_max' scaleSet _ himem
      let t₀ : ℕ := (critScale (x, y) - i_min).toNat
      have ht₀_lt : t₀ < N_scales := by dsimp [t₀, N_scales]; omega
      have hscale_t₀ : i_min + (t₀ : ℤ) = critScale (x, y) := by dsimp [t₀]; omega
      obtain ⟨h1, h2, h3⟩ := hcrit_bounds x y hxy
      rw [← hscale_t₀] at h1 h2 h3
      exact ⟨t₀, ht₀_lt, h1, h2, h3⟩)
  exact ⟨f, hdim_bound, hf⟩

end Metric.NaorNeiman
