module

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.Analysis.InnerProductSpace.NormDet

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact

/-!
# The Sharp Besson–Courtois–Gallot Eigenvalue and Determinant Inequality

This module establishes the sharp algebraic-analytic core of the Besson–Courtois–Gallot (1995)
barycenter method in real dimension `n ≥ 3`:

1. **BCG eigenvalue product inequality** (`TauCeti.bcg_eigenvalue_prod_le`,
   `TauCeti.bcg_eigenvalue_prod_eq_iff`): for `n ≥ 3` and any `λ : Fin n → ℝ` with `0 ≤ λ i < 1`
   and `∑ i, λ i = 1`,
   `∏ i, λ i / (1 - λ i) ^ 2 ≤ (n / (n - 1) ^ 2) ^ n`,
   with equality if and only if `λ i = n⁻¹` for every `i`.
2. **Symmetric operator determinant monotonicity with sharp equality**
   (`TauCeti.linearMap_det_le_of_inner_le`): if `0 ≤ P ≤ c • K` with `K > 0` and `c > 0` on a
   finite-dimensional real inner product space `W`, then `det P ≤ c ^ (finrank ℝ W) * det K`, with
   equality if and only if `P = c • K`.
3. **Sharp BCG Jacobian inequality** (`TauCeti.bcg_normDet_le_one`,
   `TauCeti.bcg_normDet_eq_one_iff`): for equal-dimensional real inner product spaces `W₁, W₂` of
   dimension `n ≥ 3`, symmetric `0 ≤ K < I` with `tr K = 1`, and `D : W₁ →ₗ[ℝ] W₂` satisfying
   `‖((I - K) ∘ D)^* w‖ ^ 2 ≤ ((n - 1) ^ 2 / n) * ⟪K w, w⟫` for all `w`, one has `D.normDet ≤ 1`,
   with equality if and only if `D` preserves the inner product (`∀ u v, ⟪D u, D v⟫ = ⟪u, v⟫`).

## Main declarations

- `TauCeti.bcg_eigenvalue_prod_le`, `TauCeti.bcg_eigenvalue_prod_eq_iff`
- `TauCeti.trace_eq_sum_inner_orthonormalBasis`
- `TauCeti.linearMap_det_le_of_inner_le`
- `TauCeti.bcg_normDet_le_one`, `TauCeti.bcg_normDet_eq_one_iff`
-/

@[expose] public section

noncomputable section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace TauCeti

/-! ### 1. Sharp BCG eigenvalue product inequality (`n ≥ 3`) -/

section EigenvalueInequality

private theorem bcg_eigProd_amgm_bound {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1) (hsum : ∑ i, x i = 1)
    (i₀ : Fin n) (hi₀ : 0 < x i₀) :
    ∏ i, x i / (1 - x i) ^ 2 ≤
      (1 - x i₀) ^ (n - 3) /
        (((n : ℝ) - 1) ^ (n - 1) * (x i₀) ^ (2 * n - 3)) := by
  set S : Finset (Fin n) := Finset.univ.erase i₀
  set δ : ℝ := 1 - x i₀
  have hδ_pos : 0 < δ := sub_pos.mpr (hx1 i₀)
  have hcard : S.card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < n - 1)
  have hm_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := hm_cast ▸ hm_pos
  have hS_sum : ∑ j ∈ S, x j = δ := by
    have h := Finset.add_sum_erase Finset.univ x (Finset.mem_univ i₀)
    dsimp only [S, δ]
    linarith
  have hprod_num : ∏ j ∈ S, x j ≤ (δ / ((n : ℝ) - 1)) ^ (n - 1) := by
    have hamgm := Real.geom_mean_le_arith_mean_weighted S
      (fun _ ↦ (((n - 1 : ℕ) : ℝ))⁻¹) x
      (fun _ _ ↦ inv_nonneg.mpr hm_pos.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ hm_pos.ne'])
      (fun j _ ↦ hx0 j)
    have hrhs : ∑ j ∈ S, (((n - 1 : ℕ) : ℝ))⁻¹ * x j = δ / ((n : ℝ) - 1) := by
      rw [← Finset.mul_sum, hS_sum, hm_cast, inv_mul_eq_div]
    rw [hrhs] at hamgm
    have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hx0 j) _)
      hamgm (n - 1)
    have hlhs : (∏ j ∈ S, x j ^ (((n - 1 : ℕ) : ℝ))⁻¹) ^ (n - 1) = ∏ j ∈ S, x j := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (hx0 j), inv_mul_cancel₀ hm_pos.ne', Real.rpow_one]
    rwa [hlhs] at hpow
  have hprod_den : (x i₀) ^ (2 * (n - 1)) ≤ ∏ j ∈ S, (1 - x j) ^ 2 := by
    have h1 : ∀ j ∈ S, (x i₀) ^ 2 ≤ (1 - x j) ^ 2 := fun j hj ↦ by
      have hxj : x j ≤ δ := by
        rw [← hS_sum]
        exact Finset.single_le_sum (fun k _ ↦ hx0 k) hj
      have hle : x i₀ ≤ 1 - x j := by dsimp only [δ] at hxj; linarith
      exact pow_le_pow_left₀ hi₀.le hle 2
    calc (x i₀) ^ (2 * (n - 1))
        = ((x i₀) ^ 2) ^ (n - 1) := by rw [pow_mul]
      _ = ∏ _j ∈ S, (x i₀) ^ 2 := by rw [Finset.prod_const, hcard]
      _ ≤ ∏ j ∈ S, (1 - x j) ^ 2 :=
          Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) h1
  have hsplit : ∏ i, x i / (1 - x i) ^ 2 =
      (x i₀ / δ ^ 2) * ((∏ j ∈ S, x j) / (∏ j ∈ S, (1 - x j) ^ 2)) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ x i / (1 - x i) ^ 2) (Finset.mem_univ i₀),
      Finset.prod_div_distrib]
  rw [hsplit]
  have hfrac : (∏ j ∈ S, x j) / (∏ j ∈ S, (1 - x j) ^ 2) ≤
      (δ / ((n : ℝ) - 1)) ^ (n - 1) / (x i₀) ^ (2 * (n - 1)) :=
    div_le_div₀ (by positivity) hprod_num (pow_pos hi₀ _) hprod_den
  have hstep : (x i₀ / δ ^ 2) * ((∏ j ∈ S, x j) / (∏ j ∈ S, (1 - x j) ^ 2)) ≤
      (x i₀ / δ ^ 2) * ((δ / ((n : ℝ) - 1)) ^ (n - 1) / (x i₀) ^ (2 * (n - 1))) :=
    mul_le_mul_of_nonneg_left hfrac (by positivity)
  refine hstep.trans_eq ?_
  have hpow_δ : δ ^ (n - 1) = δ ^ (n - 3) * δ ^ 2 := by
    rw [← pow_add, show n - 3 + 2 = n - 1 by omega]
  have hpow_x : (x i₀) ^ (2 * (n - 1)) = (x i₀) ^ (2 * n - 3) * x i₀ := by
    rw [← pow_succ, show 2 * n - 3 + 1 = 2 * (n - 1) by omega]
  rw [div_pow, hpow_δ, hpow_x]
  have hm_ne : ((n : ℝ) - 1) ^ (n - 1) ≠ 0 := pow_ne_zero _ hn1_pos.ne'
  field_simp [hδ_pos.ne', hi₀.ne', hm_ne]

private theorem bcg_boundary_bound_lt {n : ℕ} (hn : 3 ≤ n) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < (n : ℝ)⁻¹ ∧
      ∀ δ ∈ Set.Ioc (0 : ℝ) ε₀,
        δ ^ (n - 3) / (((n : ℝ) - 1) ^ (n - 1) * (1 - δ) ^ (2 * n - 3)) <
          ((n : ℝ) / ((n : ℝ) - 1) ^ 2) ^ n := by
  let B : ℝ → ℝ := fun δ ↦ δ ^ (n - 3) / (((n : ℝ) - 1) ^ (n - 1) * (1 - δ) ^ (2 * n - 3))
  let C : ℝ := ((n : ℝ) / ((n : ℝ) - 1) ^ 2) ^ n
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hC_pos : 0 < C := by positivity
  have hB0 : B 0 < C := by
    by_cases h3 : n = 3
    · subst h3
      dsimp only [B, C]
      norm_num
    · have hne : n - 3 ≠ 0 := by omega
      have hzero : B 0 = 0 := by
        dsimp only [B]
        rw [zero_pow hne, zero_div]
      rwa [hzero]
  have hcont : ContinuousAt B 0 := by
    refine (continuousAt_id.pow (n - 3)).div ?_ ?_
    · exact continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).pow (2 * n - 3))
    · simp only [sub_zero, one_pow, mul_one]
      exact pow_ne_zero _ hn1.ne'
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), B δ < C := hcont.eventually (gt_mem_nhds hB0)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨r, hr, hBr⟩ := hev
  refine ⟨min (r / 2) ((2 * (n : ℝ))⁻¹), by positivity, ?_, ?_⟩
  · refine (min_le_right _ _).trans_lt ?_
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [inv_lt_inv₀ (by positivity) hn_pos]
    linarith
  · intro δ hδ
    apply hBr
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ.1]
    exact hδ.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr))

private theorem bcg_crit_point_const {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx0 : ∀ i, 0 < x i) (hx1 : ∀ i, x i < 1) (hsum : ∑ i, x i = 1)
    (hcrit : ∀ i j : Fin n, (1 + x i) / (x i * (1 - x i)) = (1 + x j) / (x j * (1 - x j))) :
    ∀ i, x i = (n : ℝ)⁻¹ := by
  have hpair : ∀ u v : ℝ, 0 < u → u < 1 → 0 < v → v < 1 →
      (1 + u) / (u * (1 - u)) = (1 + v) / (v * (1 - v)) →
      u = v ∨ u + v + u * v = 1 := by
    intro u v hu0 hu1 hv0 hv1 h
    have hu_den : u * (1 - u) ≠ 0 := mul_ne_zero hu0.ne' (sub_pos.mpr hu1).ne'
    have hv_den : v * (1 - v) ≠ 0 := mul_ne_zero hv0.ne' (sub_pos.mpr hv1).ne'
    have hcross : (1 + u) * (v * (1 - v)) = (1 + v) * (u * (1 - u)) := by
      rwa [div_eq_div_iff hu_den hv_den] at h
    have hfac : (v - u) * (1 - (u + v + u * v)) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith
  have hconst : ∀ i j : Fin n, x i = x j := by
    intro i j
    by_contra hij
    wlog hlt : x i < x j generalizing i j
    · exact this j i (Ne.symm hij) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij))
    set a := x i
    set b := x j
    have ha0 : 0 < a := hx0 i
    have hb0 : 0 < b := hx0 j
    have hab : a + b + a * b = 1 :=
      (hpair a b ha0 (hx1 i) hb0 (hx1 j) (hcrit i j)).resolve_left hlt.ne
    have htwo : ∀ k : Fin n, x k = a ∨ x k = b := fun k ↦ by
      rcases hpair a (x k) ha0 (hx1 i) (hx0 k) (hx1 k) (hcrit i k) with hka | hkab
      · exact Or.inl hka.symm
      · right
        have hdiff : (1 + a) * (x k - b) = 0 := by linarith
        rcases mul_eq_zero.mp hdiff with h1 | h2
        · linarith
        · linarith
    let Sa : Finset (Fin n) := Finset.univ.filter fun k ↦ x k = a
    let Sb : Finset (Fin n) := Finset.univ.filter fun k ↦ x k = b
    have hdisj : Disjoint Sa Sb := by
      rw [Finset.disjoint_left]
      intro k hka hkb
      rw [Finset.mem_filter] at hka hkb
      exact hlt.ne (hka.2.symm.trans hkb.2)
    have hunion : Sa ∪ Sb = Finset.univ := by
      ext k
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, Sa, Sb, Finset.mem_filter, true_and]
      exact htwo k
    have hcards : Sa.card + Sb.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hSa_pos : 1 ≤ Sa.card := Finset.card_pos.mpr ⟨i, by simp [Sa, a]⟩
    have hSb_pos : 1 ≤ Sb.card := Finset.card_pos.mpr ⟨j, by simp [Sb, b]⟩
    have hsum_ab : (Sa.card : ℝ) * a + (Sb.card : ℝ) * b = 1 := by
      rw [← hsum, ← hunion, Finset.sum_union hdisj]
      congr 1
      · rw [Finset.sum_congr rfl fun k hk ↦ (Finset.mem_filter.mp hk).2, Finset.sum_const,
          nsmul_eq_mul]
      · rw [Finset.sum_congr rfl fun k hk ↦ (Finset.mem_filter.mp hk).2, Finset.sum_const,
          nsmul_eq_mul]
    by_cases hq2 : 2 ≤ Sb.card
    · have hSb2 : (2 : ℝ) ≤ Sb.card := by exact_mod_cast hq2
      have hSa1 : (1 : ℝ) ≤ Sa.card := by exact_mod_cast hSa_pos
      have hb_lt : b < 1 / 2 := by nlinarith
      have ha_gt : 1 / 3 < a := by nlinarith
      have hb_gt : 1 / 3 < b := by linarith
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have hcards_r : (Sa.card : ℝ) + (Sb.card : ℝ) = n := by exact_mod_cast hcards
      nlinarith
    · have hSb1 : Sb.card = 1 := by omega
      have hSa_eq : (Sa.card : ℝ) = (n : ℝ) - 1 := by
        have h1 : (Sa.card : ℝ) + 1 = n := by
          have : Sa.card + 1 = n := by omega
          exact_mod_cast this
        linarith
      have hSb_eq : (Sb.card : ℝ) = 1 := by exact_mod_cast hSb1
      rw [hSa_eq, hSb_eq, one_mul] at hsum_ab
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have hb_eq : b = 1 - ((n : ℝ) - 1) * a := by linarith
      rw [hb_eq] at hab
      have hquad : a * ((n : ℝ) - 3) + ((n : ℝ) - 1) * a ^ 2 = 0 := by linarith
      have hterm1 : 0 ≤ a * ((n : ℝ) - 3) := mul_nonneg ha0.le (by linarith)
      have hterm2 : 0 < ((n : ℝ) - 1) * a ^ 2 := mul_pos (by linarith) (sq_pos_of_pos ha0)
      linarith
  intro i
  have h1 : (n : ℝ) * x i = 1 := by
    calc (n : ℝ) * x i = ∑ _j : Fin n, x i := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ j : Fin n, x j := Finset.sum_congr rfl fun j _ ↦ hconst i j
      _ = 1 := hsum
  exact eq_inv_of_mul_eq_one_right h1

private theorem bcg_localMax_implies_crit {n : ℕ} {x : Fin n → ℝ}
    (hx0 : ∀ i, 0 < x i) (hx1 : ∀ i, x i < 1) (hsum : ∑ i, x i = 1)
    {r : ℝ} (hr : 0 < r)
    (hmax : ∀ y : Fin n → ℝ, (∀ i, 0 < y i) → (∀ i, y i < 1) → (∑ i, y i = 1) →
      (∀ i, |y i - x i| < r) →
      ∏ i, y i / (1 - y i) ^ 2 ≤ ∏ i, x i / (1 - x i) ^ 2) :
    ∀ i j : Fin n, (1 + x i) / (x i * (1 - x i)) = (1 + x j) / (x j * (1 - x j)) := by
  intro i j
  by_cases hij : i = j
  · subst hij; rfl
  let γ : ℝ → Fin n → ℝ := fun t ↦
    Function.update (Function.update x i (x i + t)) j (x j - t)
  let δ : ℝ := min (min r (min (x i) (x j))) (min (1 - x i) (1 - x j))
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact lt_min (lt_min hr (lt_min (hx0 i) (hx0 j)))
      (lt_min (sub_pos.mpr (hx1 i)) (sub_pos.mpr (hx1 j)))
  have hγ_mem : ∀ t : ℝ, |t| < δ →
      (∀ k, 0 < γ t k) ∧ (∀ k, γ t k < 1) ∧ (∑ k, γ t k = 1) ∧ (∀ k, |γ t k - x k| < r) := by
    intro t ht
    have htr : |t| < r := ht.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hti : |t| < x i :=
      ht.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have htj : |t| < x j :=
      ht.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hti1 : |t| < 1 - x i := ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have htj1 : |t| < 1 - x j := ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have ht_lo : -|t| ≤ t := neg_abs_le t
    have ht_hi : t ≤ |t| := le_abs_self t
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, ?_, fun k ↦ ?_⟩
    · by_cases hkj : k = j
      · subst hkj; simp only [γ, Function.update_self]; linarith
      · by_cases hki : k = i
        · subst hki; simp only [γ, Function.update_of_ne hkj, Function.update_self]; linarith
        · simp only [γ, Function.update_of_ne hkj, Function.update_of_ne hki]; exact hx0 k
    · by_cases hkj : k = j
      · subst hkj; simp only [γ, Function.update_self]; linarith
      · by_cases hki : k = i
        · subst hki; simp only [γ, Function.update_of_ne hkj, Function.update_self]; linarith
        · simp only [γ, Function.update_of_ne hkj, Function.update_of_ne hki]; exact hx1 k
    · have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
      have h1 : ∑ k, γ t k = γ t j + ∑ k ∈ Finset.univ.erase j, γ t k :=
        (Finset.add_sum_erase Finset.univ (γ t) (Finset.mem_univ j)).symm
      have h2 : ∑ k ∈ Finset.univ.erase j, γ t k =
          γ t i + ∑ k ∈ (Finset.univ.erase j).erase i, γ t k :=
        (Finset.add_sum_erase (Finset.univ.erase j) (γ t) hi_mem).symm
      have h3 : ∑ k ∈ (Finset.univ.erase j).erase i, γ t k =
          ∑ k ∈ (Finset.univ.erase j).erase i, x k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp only [γ, Function.update_of_ne hkj, Function.update_of_ne hki]
      have hxsum : x j + (x i + ∑ k ∈ (Finset.univ.erase j).erase i, x k) = 1 := by
        rw [Finset.add_sum_erase (Finset.univ.erase j) x hi_mem,
          Finset.add_sum_erase Finset.univ x (Finset.mem_univ j), hsum]
      rw [h1, h2, h3]
      simp only [γ, Function.update_self, Function.update_of_ne hij]
      linarith
    · by_cases hkj : k = j
      · subst hkj
        simp only [γ, Function.update_self, sub_sub_cancel_left, abs_neg]
        exact htr
      · by_cases hki : k = i
        · subst hki
          simp only [γ, Function.update_of_ne hkj, Function.update_self, add_sub_cancel_left]
          exact htr
        · simp only [γ, Function.update_of_ne hkj, Function.update_of_ne hki, sub_self, abs_zero]
          exact hr
  let φ : ℝ → ℝ := fun t ↦ Real.log (∏ k, γ t k / (1 - γ t k) ^ 2)
  have hγ0 : γ 0 = x := by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp [γ]
    · by_cases hki : k = i
      · subst hki; simp [γ, hkj]
      · simp [γ, hkj, hki]
  have hlocalMax : IsLocalMax φ 0 := by
    rw [IsLocalMax, IsMaxFilter]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    obtain ⟨h0, h1, hs, hbd⟩ := hγ_mem t ht
    have hprod_pos : 0 < ∏ k, γ t k / (1 - γ t k) ^ 2 :=
      Finset.prod_pos fun k _ ↦ div_pos (h0 k) (sq_pos_of_pos (sub_pos.mpr (h1 k)))
    dsimp only [φ]
    rw [hγ0]
    exact Real.log_le_log hprod_pos (hmax (γ t) h0 h1 hs hbd)
  let ψ : ℝ → ℝ := fun t ↦
    (Real.log (x i + t) - 2 * Real.log (1 - x i - t)) +
      (Real.log (x j - t) - 2 * Real.log (1 - x j + t)) +
      ∑ k ∈ (Finset.univ.erase j).erase i, Real.log (x k / (1 - x k) ^ 2)
  have hev_eq : φ =ᶠ[𝓝 (0 : ℝ)] ψ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    obtain ⟨h0, h1, _, _⟩ := hγ_mem t ht
    dsimp only [φ, ψ]
    rw [Real.log_prod fun k _ ↦ (div_pos (h0 k) (sq_pos_of_pos (sub_pos.mpr (h1 k)))).ne']
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase j) _ hi_mem]
    have hlog_div : ∀ a : ℝ, 0 < a → a < 1 →
        Real.log (a / (1 - a) ^ 2) = Real.log a - 2 * Real.log (1 - a) := fun a ha0 ha1 ↦ by
      rw [Real.log_div ha0.ne' (pow_ne_zero 2 (sub_pos.mpr ha1).ne'), Real.log_pow]
      ring
    have hxj : γ t j = x j - t := by simp [γ]
    have hxi : γ t i = x i + t := by simp [γ, hij]
    have hsum_rest :
        ∑ k ∈ (Finset.univ.erase j).erase i, Real.log (γ t k / (1 - γ t k) ^ 2) =
          ∑ k ∈ (Finset.univ.erase j).erase i, Real.log (x k / (1 - x k) ^ 2) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp only [γ, Function.update_of_ne hkj, Function.update_of_ne hki]
    rw [hsum_rest, hlog_div (γ t j) (h0 j) (h1 j), hlog_div (γ t i) (h0 i) (h1 i), hxj, hxi]
    have hsub1 : 1 - (x i + t) = 1 - x i - t := by ring
    have hsub2 : 1 - (x j - t) = 1 - x j + t := by ring
    rw [hsub1, hsub2]
    ring
  have hderiv_ψ : HasDerivAt ψ
      ((1 + x i) / (x i * (1 - x i)) - (1 + x j) / (x j * (1 - x j))) 0 := by
    have h1 : HasDerivAt (fun t ↦ Real.log (x i + t)) ((x i)⁻¹) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_add (x i)).log (by simpa using (hx0 i).ne')
      simpa using h
    have h2 : HasDerivAt (fun t ↦ Real.log (1 - x i - t)) (-(1 - x i)⁻¹) 0 := by
      have h := ((hasDerivAt_const (0 : ℝ) (1 - x i)).sub (hasDerivAt_id 0)).log
        (by simpa using (sub_pos.mpr (hx1 i)).ne')
      simpa [div_eq_mul_inv] using h
    have h3 : HasDerivAt (fun t ↦ Real.log (x j - t)) (-(x j)⁻¹) 0 := by
      have h := ((hasDerivAt_const (0 : ℝ) (x j)).sub (hasDerivAt_id 0)).log
        (by simpa using (hx0 j).ne')
      simpa [div_eq_mul_inv] using h
    have h4 : HasDerivAt (fun t ↦ Real.log (1 - x j + t)) ((1 - x j)⁻¹) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_add (1 - x j)).log
        (by simpa using (sub_pos.mpr (hx1 j)).ne')
      simpa using h
    have hall := ((h1.sub (h2.const_mul 2)).add (h3.sub (h4.const_mul 2))).add_const
      (∑ k ∈ (Finset.univ.erase j).erase i, Real.log (x k / (1 - x k) ^ 2))
    refine hall.congr_deriv ?_
    have hi0 : x i ≠ 0 := (hx0 i).ne'
    have hi1 : 1 - x i ≠ 0 := (sub_pos.mpr (hx1 i)).ne'
    have hj0 : x j ≠ 0 := (hx0 j).ne'
    have hj1 : 1 - x j ≠ 0 := (sub_pos.mpr (hx1 j)).ne'
    field_simp [hi0, hi1, hj0, hj1]
    ring
  have hderiv_φ : HasDerivAt φ
      ((1 + x i) / (x i * (1 - x i)) - (1 + x j) / (x j * (1 - x j))) 0 :=
    hderiv_ψ.congr_of_eventuallyEq hev_eq
  have hzero := hlocalMax.hasDerivAt_eq_zero hderiv_φ
  linarith

/-- **Sharp BCG eigenvalue product inequality** (Besson–Courtois–Gallot 1995, Appendix B):
for `n ≥ 3` and nonnegative `λ : Fin n → ℝ` with `λ i < 1` and `∑ i, λ i = 1`,
`∏ i, λ i / (1 - λ i) ^ 2 ≤ (n / (n - 1) ^ 2) ^ n`. -/
theorem bcg_eigenvalue_prod_le {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1) (hsum : ∑ i, x i = 1) :
    ∏ i, x i / (1 - x i) ^ 2 ≤ ((n : ℝ) / ((n : ℝ) - 1) ^ 2) ^ n := by
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  let C : ℝ := ((n : ℝ) / ((n : ℝ) - 1) ^ 2) ^ n
  have hC_pos : 0 < C := by positivity
  by_cases hzero : ∃ i, x i = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hprod0 : ∏ i, x i / (1 - x i) ^ 2 = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [hprod0]
    exact hC_pos.le
  · push Not at hzero
    have hx_pos : ∀ i, 0 < x i := fun i ↦ lt_of_le_of_ne (hx0 i) (Ne.symm (hzero i))
    obtain ⟨ε₀, hε₀_pos, hε₀_lt, hB_lt⟩ := bcg_boundary_bound_lt hn
    have hmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ 1 - x i) := by
      rw [Finset.lt_inf'_iff]
      exact fun i _ ↦ sub_pos.mpr (hx1 i)
    set ε : ℝ := min ε₀ (Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ 1 - x i))
    have hε_pos : 0 < ε := lt_min hε₀_pos hmin_pos
    have hε_le0 : ε ≤ ε₀ := min_le_left _ _
    have hε_lt_inv : ε < (n : ℝ)⁻¹ := hε_le0.trans_lt hε₀_lt
    have hx_le : ∀ i, x i ≤ 1 - ε := fun i ↦ by
      have h1 : ε ≤ 1 - x i := (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
      linarith
    let K : Set (Fin n → ℝ) :=
      {y | (∀ i, 0 ≤ y i ∧ y i ≤ 1 - ε) ∧ ∑ i, y i = 1}
    have hK_compact : IsCompact K := by
      have hbox : IsCompact (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) (1 - ε)) :=
        isCompact_univ_pi fun _ ↦ isCompact_Icc
      have hclosed : IsClosed {y : Fin n → ℝ | ∑ i, y i = 1} :=
        isClosed_eq (by fun_prop) continuous_const
      have hK_eq : K = (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) (1 - ε)) ∩
          {y : Fin n → ℝ | ∑ i, y i = 1} := by
        ext y
        simp only [K, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Icc]
      rw [hK_eq]
      exact hbox.inter_right hclosed
    have hxK : x ∈ K := ⟨fun i ↦ ⟨hx0 i, hx_le i⟩, hsum⟩
    let u₀ : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
    have hu₀K : u₀ ∈ K := by
      refine ⟨fun _ ↦ ⟨by positivity, ?_⟩, ?_⟩
      · have h2 : (n : ℝ)⁻¹ ≤ 1 - (n : ℝ)⁻¹ := by
          have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
          have hinv : (n : ℝ)⁻¹ ≤ 1 / 2 := by
            rw [one_div]
            exact inv_anti₀ two_pos this
          linarith
        linarith
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_inv_cancel₀ hn_pos.ne']
    let F : (Fin n → ℝ) → ℝ := fun y ↦ ∏ i, y i / (1 - y i) ^ 2
    have hF_cont : ContinuousOn F K := by
      have hterm : ∀ i : Fin n, ContinuousOn (fun y : Fin n → ℝ ↦ y i / (1 - y i) ^ 2) K :=
        fun i ↦ (continuous_apply i).continuousOn.div
          ((continuous_const.sub (continuous_apply i)).pow 2).continuousOn fun y hy ↦
            pow_ne_zero 2 (by linarith [(hy.1 i).2])
      have hprod : ∀ s : Finset (Fin n),
          ContinuousOn (fun y : Fin n → ℝ ↦ ∏ i ∈ s, y i / (1 - y i) ^ 2) K := fun s ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simpa using continuousOn_const
        | insert a s ha ih =>
          exact ((hterm a).mul ih).congr fun y _ ↦ Finset.prod_insert ha
      exact hprod Finset.univ
    obtain ⟨y, hyK, hy_max⟩ := hK_compact.exists_isMaxOn ⟨x, hxK⟩ hF_cont
    have hFu₀ : F u₀ = C := by
      dsimp only [F, u₀, C]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      field_simp [hn_pos.ne', hn1.ne']
    have hFy_ge : C ≤ F y := hFu₀ ▸ hy_max hu₀K
    have hy_pos : ∀ i, 0 < y i := fun i ↦ by
      by_contra h
      have h0 : y i = 0 := le_antisymm (not_lt.mp h) (hyK.1 i).1
      have : F y = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
      linarith
    have hy_lt : ∀ i, y i < 1 - ε := fun i ↦ by
      by_contra h
      have hEq : y i = 1 - ε := le_antisymm (hyK.1 i).2 (not_lt.mp h)
      have hlt1 : ∀ k, y k < 1 := fun k ↦ lt_of_le_of_lt (hyK.1 k).2 (by linarith)
      have hbd := bcg_eigProd_amgm_bound hn (fun k ↦ (hyK.1 k).1) hlt1 hyK.2 i (hy_pos i)
      have h1y : 1 - y i = ε := by linarith
      rw [h1y, hEq] at hbd
      have hltC := hB_lt ε ⟨hε_pos, hε_le0⟩
      have hFy_lt : F y < C := hbd.trans_lt hltC
      linarith
    set rad : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ (1 - ε) - y i)
    have hrad_pos : 0 < rad := by
      rw [Finset.lt_inf'_iff]
      exact fun i _ ↦ sub_pos.mpr (hy_lt i)
    have hcrit := bcg_localMax_implies_crit hy_pos
      (fun i ↦ (hy_lt i).trans (by linarith)) hyK.2 hrad_pos fun z hz0 _ hzsum hdist ↦ by
      refine hy_max ⟨fun i ↦ ⟨(hz0 i).le, ?_⟩, hzsum⟩
      have h1 : |z i - y i| < (1 - ε) - y i :=
        (hdist i).trans_le (Finset.inf'_le (f := fun i : Fin n ↦ (1 - ε) - y i) (Finset.mem_univ i))
      have h2 : z i - y i ≤ |z i - y i| := le_abs_self _
      linarith
    have hy_eq : y = u₀ := funext (bcg_crit_point_const hn hy_pos
      (fun i ↦ (hy_lt i).trans (by linarith)) hyK.2 hcrit)
    calc F x ≤ F y := hy_max hxK
      _ = F u₀ := by rw [hy_eq]
      _ = C := hFu₀

/-- **Equality characterization in the BCG eigenvalue product inequality**: equality holds if and
only if all coordinates equal `n⁻¹`. -/
theorem bcg_eigenvalue_prod_eq_iff {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1) (hsum : ∑ i, x i = 1) :
    ∏ i, x i / (1 - x i) ^ 2 = ((n : ℝ) / ((n : ℝ) - 1) ^ 2) ^ n ↔
      ∀ i, x i = (n : ℝ)⁻¹ := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn_pos : (0 : ℝ) < n := by positivity
  constructor
  · intro heq
    have hx_pos : ∀ i, 0 < x i := fun i ↦ by
      by_contra h
      have h0 : x i = 0 := le_antisymm (not_lt.mp h) (hx0 i)
      have hprod0 : ∏ k, x k / (1 - x k) ^ 2 = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
      have hC_pos : 0 < ((n : ℝ) / ((n : ℝ) - 1) ^ 2) ^ n := by positivity
      linarith
    have hcrit := bcg_localMax_implies_crit hx_pos hx1 hsum zero_lt_one
      fun y hy0 hy1 hysum _ ↦ heq.symm ▸ bcg_eigenvalue_prod_le hn (fun i ↦ (hy0 i).le) hy1 hysum
    exact bcg_crit_point_const hn hx_pos hx1 hsum hcrit
  · intro hconst
    calc ∏ i : Fin n, x i / (1 - x i) ^ 2
        = ∏ _i : Fin n, (n : ℝ)⁻¹ / (1 - (n : ℝ)⁻¹) ^ 2 :=
          Finset.prod_congr rfl fun i _ ↦ by rw [hconst i]
      _ = ((n : ℝ)⁻¹ / (1 - (n : ℝ)⁻¹) ^ 2) ^ n := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ((n : ℝ) / ((n : ℝ) - 1) ^ 2) ^ n := by
          congr 1
          field_simp [hn_pos.ne', hn1.ne']

end EigenvalueInequality

/-! ### 2. Symmetric operator determinant monotonicity and BCG Jacobian inequality -/

section OperatorInequality

variable {W W₁ W₂ : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [FiniteDimensional ℝ W₁]
  [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [FiniteDimensional ℝ W₂]

omit [FiniteDimensional ℝ W] in
/-- Trace of a linear endomorphism computed in an orthonormal basis. -/
theorem trace_eq_sum_inner_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) (T : W →ₗ[ℝ] W) :
    LinearMap.trace ℝ W T = ∑ i, ⟪b i, T (b i)⟫_ℝ := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis T, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
    b.repr_apply_apply]

/-- For symmetric operators `0 ≤ P ≤ c • K` with `K > 0` and `c > 0` on a finite-dimensional real
inner product space `W`, `det P ≤ c ^ dim W * det K`, with equality iff `P = c • K`. -/
theorem linearMap_det_le_of_inner_le {K P : W →ₗ[ℝ] W}
    (hK_symm : K.IsSymmetric) (hP_symm : P.IsSymmetric)
    (hK_pos : ∀ w : W, w ≠ 0 → 0 < ⟪K w, w⟫_ℝ)
    (hP_nonneg : ∀ w : W, 0 ≤ ⟪P w, w⟫_ℝ)
    {c : ℝ} (hc : 0 < c) (hbound : ∀ w : W, ⟪P w, w⟫_ℝ ≤ c * ⟪K w, w⟫_ℝ) :
    P.det ≤ c ^ Module.finrank ℝ W * K.det ∧
      (P.det = c ^ Module.finrank ℝ W * K.det ↔ P = c • K) := by
  set n := Module.finrank ℝ W
  let b := hK_symm.eigenvectorBasis (rfl : Module.finrank ℝ W = n)
  let lam : Fin n → ℝ := fun i ↦ hK_symm.eigenvalues (rfl : Module.finrank ℝ W = n) i
  have hKb : ∀ i, K (b i) = lam i • b i := fun i ↦ by
    simpa only [b, lam, RCLike.ofReal_real_eq_id, id_eq] using
      hK_symm.apply_eigenvectorBasis (rfl : Module.finrank ℝ W = n) i
  have hKdet : K.det = ∏ i, lam i := by
    simpa only [lam, RCLike.ofReal_real_eq_id, id_eq] using
      hK_symm.det_eq_prod_eigenvalues (rfl : Module.finrank ℝ W = n)
  have hb_inner : ∀ i, ⟪b i, b i⟫_ℝ = 1 := fun i ↦ by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i ↦ by
    have h1 := hK_pos (b i) (b.toBasis.ne_zero i)
    rwa [hKb i, inner_smul_left, RCLike.conj_to_real, hb_inner i, mul_one] at h1
  let S : W →ₗ[ℝ] W := b.toBasis.constr ℝ fun i ↦ (Real.sqrt (lam i))⁻¹ • b i
  have hSb : ∀ i, S (b i) = (Real.sqrt (lam i))⁻¹ • b i := fun i ↦ by
    simp [S]
  have hS_symm : S.IsSymmetric := by
    intro u v
    rw [← b.sum_repr' u, ← b.sum_repr' v]
    simp only [map_sum, map_smul, hSb, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, smul_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · rw [hb_inner i]; ring
    · intro j _ hji
      rw [orthonormal_iff_ite.mp b.orthonormal j i, ite_eq_right_iff.mpr fun h ↦ absurd h hji,
        mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro j _ hji
      rw [orthonormal_iff_ite.mp b.orthonormal j i, ite_eq_right_iff.mpr fun h ↦ absurd h hji,
        mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hSKS : S ∘ₗ K ∘ₗ S = LinearMap.id := by
    refine b.toBasis.ext fun i ↦ ?_
    simp only [b.coe_toBasis, LinearMap.comp_apply, LinearMap.id_apply, hSb, map_smul, hKb,
      smul_smul]
    have hs : 0 < Real.sqrt (lam i) := Real.sqrt_pos.mpr (hlam_pos i)
    have hmul : Real.sqrt (lam i) * Real.sqrt (lam i) = lam i :=
      Real.mul_self_sqrt (hlam_pos i).le
    have hsq : (Real.sqrt (lam i))⁻¹ * lam i * (Real.sqrt (lam i))⁻¹ = 1 := by
      field_simp [hs.ne']
      linarith
    rw [hsq, one_smul]
  have hS_det_sq : S.det ^ 2 = (K.det)⁻¹ := by
    have hM : LinearMap.toMatrix b.toBasis b.toBasis S =
        Matrix.diagonal fun i ↦ (Real.sqrt (lam i))⁻¹ := by
      ext i j
      rw [LinearMap.toMatrix_apply, b.coe_toBasis, hSb, b.coe_toBasis_repr_apply,
        b.repr_apply_apply, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i j,
        Matrix.diagonal_apply]
      split_ifs with hij
      · subst hij; simp
      · simp
    have hSdet : S.det = ∏ i, (Real.sqrt (lam i))⁻¹ := by
      rw [← LinearMap.det_toMatrix b.toBasis, hM, Matrix.det_diagonal]
    rw [hSdet, ← Finset.prod_pow, hKdet, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [inv_pow, Real.sq_sqrt (hlam_pos i).le]
  have hKdet_pos : 0 < K.det := by
    rw [hKdet]
    exact Finset.prod_pos fun i _ ↦ hlam_pos i
  let M : W →ₗ[ℝ] W := S ∘ₗ P ∘ₗ S
  have hM_symm : M.IsSymmetric := fun u v ↦ by
    dsimp only [M, LinearMap.comp_apply]
    rw [hS_symm, hP_symm, ← hS_symm]
  have hM_nonneg : ∀ v : W, 0 ≤ ⟪M v, v⟫_ℝ := fun v ↦ by
    dsimp only [M, LinearMap.comp_apply]
    rw [hS_symm]
    exact hP_nonneg (S v)
  have hM_le : ∀ v : W, ⟪M v, v⟫_ℝ ≤ c * ⟪v, v⟫_ℝ := fun v ↦ by
    dsimp only [M, LinearMap.comp_apply]
    rw [hS_symm]
    have h1 := hbound (S v)
    have h2 : ⟪K (S v), S v⟫_ℝ = ⟪v, v⟫_ℝ := by
      rw [← hS_symm (K (S v)) v]
      change ⟪(S ∘ₗ K ∘ₗ S) v, v⟫_ℝ = ⟪v, v⟫_ℝ
      rw [hSKS, LinearMap.id_apply]
    rwa [h2] at h1
  let e := hM_symm.eigenvectorBasis (rfl : Module.finrank ℝ W = n)
  let mu : Fin n → ℝ := fun i ↦ hM_symm.eigenvalues (rfl : Module.finrank ℝ W = n) i
  have hMe : ∀ i, M (e i) = mu i • e i := fun i ↦ by
    simpa only [e, mu, RCLike.ofReal_real_eq_id, id_eq] using
      hM_symm.apply_eigenvectorBasis (rfl : Module.finrank ℝ W = n) i
  have hMdet : M.det = ∏ i, mu i := by
    simpa only [mu, RCLike.ofReal_real_eq_id, id_eq] using
      hM_symm.det_eq_prod_eigenvalues (rfl : Module.finrank ℝ W = n)
  have he_inner : ∀ i, ⟪e i, e i⟫_ℝ = 1 := fun i ↦ by
    rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow]
  have hmu_nonneg : ∀ i, 0 ≤ mu i := fun i ↦ by
    have h := hM_nonneg (e i)
    rwa [hMe i, inner_smul_left, RCLike.conj_to_real, he_inner i, mul_one] at h
  have hmu_le : ∀ i, mu i ≤ c := fun i ↦ by
    have h := hM_le (e i)
    rwa [hMe i, inner_smul_left, RCLike.conj_to_real, he_inner i, mul_one, mul_one] at h
  have hM_det_le : M.det ≤ c ^ n := by
    rw [hMdet]
    calc ∏ i : Fin n, mu i ≤ ∏ _i : Fin n, c :=
          Finset.prod_le_prod₀ (fun i _ ↦ hmu_nonneg i) (fun i _ ↦ hmu_le i)
      _ = c ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hM_det_eq : M.det = P.det * (K.det)⁻¹ := by
    dsimp only [M]
    rw [LinearMap.det_comp, LinearMap.det_comp]
    have : S.det * (P.det * S.det) = P.det * S.det ^ 2 := by ring
    rw [this, hS_det_sq]
  have hle : P.det ≤ c ^ n * K.det := by
    have := mul_le_mul_of_nonneg_right hM_det_le hKdet_pos.le
    rw [hM_det_eq, mul_assoc, inv_mul_cancel₀ hKdet_pos.ne', mul_one] at this
    exact this
  refine ⟨hle, ⟨fun hEq ↦ ?_, fun hEq ↦ by rw [hEq, LinearMap.det_smul]⟩⟩
  have hMdet_eq_cn : M.det = c ^ n := by
    rw [hM_det_eq, hEq, mul_assoc, mul_inv_cancel₀ hKdet_pos.ne', mul_one]
  have hmu_eq : ∀ i : Fin n, mu i = c := fun i ↦ by
    by_contra hne
    have hlt : mu i < c := lt_of_le_of_ne (hmu_le i) hne
    have hprod_lt : ∏ k : Fin n, mu k < ∏ _k : Fin n, c := by
      rw [← Finset.mul_prod_erase Finset.univ mu (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun _ ↦ c) (Finset.mem_univ i)]
      have hrest : ∏ k ∈ Finset.univ.erase i, mu k ≤ ∏ _k ∈ Finset.univ.erase i, c :=
        Finset.prod_le_prod₀ (fun k _ ↦ hmu_nonneg k) (fun k _ ↦ hmu_le k)
      have hrest_pos : 0 < ∏ _k ∈ Finset.univ.erase i, c :=
        Finset.prod_pos fun _ _ ↦ hc
      calc mu i * ∏ k ∈ Finset.univ.erase i, mu k
          ≤ mu i * ∏ _k ∈ Finset.univ.erase i, c :=
            mul_le_mul_of_nonneg_left hrest (hmu_nonneg i)
        _ < c * ∏ _k ∈ Finset.univ.erase i, c :=
            mul_lt_mul_of_pos_right hlt hrest_pos
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod_lt
    rw [hMdet] at hMdet_eq_cn
    linarith
  have hM_eq : M = c • LinearMap.id := by
    refine e.toBasis.ext fun i ↦ ?_
    simp only [e.coe_toBasis, LinearMap.smul_apply, LinearMap.id_apply]
    rw [hMe i, hmu_eq i]
  let Sinv : W →ₗ[ℝ] W := b.toBasis.constr ℝ fun i ↦ Real.sqrt (lam i) • b i
  have hSinvb : ∀ i, Sinv (b i) = Real.sqrt (lam i) • b i := fun i ↦ by
    simp [Sinv]
  have hSinv_S : Sinv ∘ₗ S = LinearMap.id := by
    refine b.toBasis.ext fun i ↦ ?_
    simp only [b.coe_toBasis, LinearMap.comp_apply, LinearMap.id_apply, hSb, map_smul, hSinvb,
      smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hlam_pos i)).ne', one_smul]
  have hS_Sinv : S ∘ₗ Sinv = LinearMap.id := by
    refine b.toBasis.ext fun i ↦ ?_
    simp only [b.coe_toBasis, LinearMap.comp_apply, LinearMap.id_apply, hSinvb, map_smul, hSb,
      smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlam_pos i)).ne', one_smul]
  have hP_eq : P = Sinv ∘ₗ M ∘ₗ Sinv := by
    dsimp only [M]
    rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hSinv_S, LinearMap.id_comp,
      LinearMap.comp_assoc, hS_Sinv, LinearMap.comp_id]
  have hK_eq : K = Sinv ∘ₗ Sinv := by
    calc K = (Sinv ∘ₗ S) ∘ₗ K ∘ₗ (S ∘ₗ Sinv) := by
          rw [hSinv_S, hS_Sinv, LinearMap.id_comp, LinearMap.comp_id]
      _ = Sinv ∘ₗ (S ∘ₗ K ∘ₗ S) ∘ₗ Sinv := by
          simp only [LinearMap.comp_assoc]
      _ = Sinv ∘ₗ Sinv := by rw [hSKS, LinearMap.id_comp]
  rw [hP_eq, hM_eq, hK_eq]
  ext v
  simp

private theorem bcg_normDet_core (hn : 3 ≤ Module.finrank ℝ W₁)
    (hdim : Module.finrank ℝ W₁ = Module.finrank ℝ W₂)
    {K : W₂ →ₗ[ℝ] W₂} (hK_symm : K.IsSymmetric)
    (hK_nonneg : ∀ w : W₂, 0 ≤ ⟪K w, w⟫_ℝ)
    (hK_tr : LinearMap.trace ℝ W₂ K = 1)
    (hIK_pos : ∀ w : W₂, w ≠ 0 → 0 < ⟪w - K w, w⟫_ℝ)
    {D : W₁ →ₗ[ℝ] W₂}
    (hbound : ∀ w : W₂, ‖(((LinearMap.id - K) ∘ₗ D).adjoint w)‖ ^ 2 ≤
      (((Module.finrank ℝ W₁ : ℝ) - 1) ^ 2 / (Module.finrank ℝ W₁ : ℝ)) * ⟪K w, w⟫_ℝ) :
    D.normDet ≤ 1 ∧ (D.normDet = 1 ↔ ∀ u v : W₁, ⟪D u, D v⟫_ℝ = ⟪u, v⟫_ℝ) := by
  set n := Module.finrank ℝ W₁
  set c : ℝ := (((n : ℝ) - 1) ^ 2) / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hc_pos : 0 < c := by positivity
  have hdim' : Module.finrank ℝ W₂ = n := hdim.symm
  let b := hK_symm.eigenvectorBasis hdim'
  let lam : Fin n → ℝ := fun i ↦ hK_symm.eigenvalues hdim' i
  have hKb : ∀ i, K (b i) = lam i • b i := fun i ↦ by
    simpa only [b, lam, RCLike.ofReal_real_eq_id, id_eq] using
      hK_symm.apply_eigenvectorBasis hdim' i
  have hKdet : K.det = ∏ i, lam i := by
    simpa only [lam, RCLike.ofReal_real_eq_id, id_eq] using
      hK_symm.det_eq_prod_eigenvalues hdim'
  have hb_inner : ∀ i, ⟪b i, b i⟫_ℝ = 1 := fun i ↦ by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  have hlam0 : ∀ i, 0 ≤ lam i := fun i ↦ by
    have h := hK_nonneg (b i)
    rwa [hKb i, inner_smul_left, RCLike.conj_to_real, hb_inner i, mul_one] at h
  have hlam1 : ∀ i, lam i < 1 := fun i ↦ by
    have h := hIK_pos (b i) (b.toBasis.ne_zero i)
    rw [hKb i, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hb_inner i, mul_one] at h
    linarith
  have hlam_sum : ∑ i, lam i = 1 := by
    rw [← hK_tr, trace_eq_sum_inner_orthonormalBasis b K]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hKb i, inner_smul_right, hb_inner i, mul_one]
  let A : W₁ →ₗ[ℝ] W₂ := (LinearMap.id - K) ∘ₗ D
  let P : W₂ →ₗ[ℝ] W₂ := A ∘ₗ A.adjoint
  have hP_symm : P.IsSymmetric := fun u v ↦ by
    dsimp only [P, LinearMap.comp_apply]
    rw [← LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_left]
  have hP_inner : ∀ w : W₂, ⟪P w, w⟫_ℝ = ‖A.adjoint w‖ ^ 2 := fun w ↦ by
    dsimp only [P, LinearMap.comp_apply]
    rw [← LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  have hIK_det : (LinearMap.id - K).det = ∏ i, (1 - lam i) := by
    have hM : LinearMap.toMatrix b.toBasis b.toBasis (LinearMap.id - K) =
        Matrix.diagonal fun i ↦ 1 - lam i := by
      ext i j
      rw [LinearMap.toMatrix_apply, b.coe_toBasis, LinearMap.sub_apply, LinearMap.id_apply,
        hKb j, b.coe_toBasis_repr_apply, b.repr_apply_apply,
        inner_sub_right, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i j,
        Matrix.diagonal_apply]
      split_ifs with hij
      · subst hij; ring
      · ring
    rw [← LinearMap.det_toMatrix b.toBasis, hM, Matrix.det_diagonal]
  have hIK_det_pos : 0 < (LinearMap.id - K).det := by
    rw [hIK_det]
    exact Finset.prod_pos fun i _ ↦ sub_pos.mpr (hlam1 i)
  have hA_normDet : A.normDet = (LinearMap.id - K).det * D.normDet := by
    dsimp only [A]
    rw [LinearMap.normDet_comp_of_finrank_eq D (LinearMap.id - K) hdim,
      LinearMap.normDet_eq_abs_det, abs_of_pos hIK_det_pos]
  have hA_sq : A.normDet ^ 2 = P.det := by
    have h1 := LinearMap.normDet_sq A.adjoint
    rw [LinearMap.normDet_adjoint A hdim, LinearMap.adjoint_adjoint,
      RCLike.ofReal_real_eq_id, id_eq] at h1
    exact h1
  have hhisom_imp : (∀ u v : W₁, ⟪D u, D v⟫_ℝ = ⟪u, v⟫_ℝ) → D.normDet = 1 := fun hisom ↦ by
    have hDadjD : D.adjoint ∘ₗ D = LinearMap.id := by
      ext u
      apply ext_inner_right ℝ
      intro v
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.id_apply, hisom u v]
    have hsq := LinearMap.normDet_sq D
    rw [hDadjD, LinearMap.det_id, RCLike.ofReal_real_eq_id, id_eq] at hsq
    nlinarith [D.normDet_nonneg]
  by_cases hzero : ∃ i, lam i = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    have hAadj0 : A.adjoint (b i₀) = 0 := by
      have h1 := hbound (b i₀)
      rw [hKb i₀, hi₀, zero_smul, inner_zero_left, mul_zero] at h1
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _)))
    have hP_ker : LinearMap.ker P ≠ ⊥ := by
      intro hbot
      have hmem : b i₀ ∈ LinearMap.ker P := by simp [P, hAadj0]
      rw [hbot, Submodule.mem_bot] at hmem
      exact b.toBasis.ne_zero i₀ hmem
    have hP_det0 : P.det = 0 := by
      have hnd : P.normDet = 0 := LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr hP_ker
      rw [LinearMap.normDet_eq_abs_det, abs_eq_zero] at hnd
      exact hnd
    have hA0 : A.normDet = 0 := sq_eq_zero_iff.mp (hA_sq.trans hP_det0)
    rw [hA_normDet] at hA0
    have hD0 : D.normDet = 0 := (mul_eq_zero.mp hA0).resolve_left hIK_det_pos.ne'
    refine ⟨by linarith,
      ⟨fun h1 ↦ by linarith, fun hisom ↦ by linarith [hhisom_imp hisom]⟩⟩
  · push Not at hzero
    have hlam_pos : ∀ i, 0 < lam i := fun i ↦ lt_of_le_of_ne (hlam0 i) (Ne.symm (hzero i))
    have hK_pos : ∀ w : W₂, w ≠ 0 → 0 < ⟪K w, w⟫_ℝ := fun w hw ↦ by
      rw [← b.sum_repr' w]
      simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      have hsum_eq :
          ∑ x, ⟪b x, w⟫_ℝ * ∑ x₁, ⟪b x₁, w⟫_ℝ * ⟪K (b x₁), b x⟫_ℝ =
            ∑ x, lam x * ⟪b x, w⟫_ℝ ^ 2 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single x]
        · rw [hKb x, inner_smul_left, RCLike.conj_to_real, hb_inner x]; ring
        · intro y _ hyx
          rw [hKb y, inner_smul_left, RCLike.conj_to_real,
            orthonormal_iff_ite.mp b.orthonormal y x, ite_eq_right_iff.mpr fun h ↦ absurd h hyx,
            mul_zero, mul_zero]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      rw [hsum_eq]
      have hex : ∃ i, ⟪b i, w⟫_ℝ ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hw
        rw [← b.sum_repr' w]
        simp [hall]
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hlam_pos i).le (sq_nonneg _))
        ⟨i₀, Finset.mem_univ i₀, mul_pos (hlam_pos i₀) (sq_pos_of_ne_zero hi₀)⟩
    obtain ⟨hdet_le, hdet_eq_iff⟩ := linearMap_det_le_of_inner_le hK_symm hP_symm hK_pos
      (fun w ↦ by rw [hP_inner]; exact sq_nonneg _) hc_pos
      (fun w ↦ by rw [hP_inner]; exact hbound w)
    rw [hdim'] at hdet_le hdet_eq_iff
    have heig := bcg_eigenvalue_prod_le hn hlam0 hlam1 hlam_sum
    have hprod_eq : ∏ i, lam i / (1 - lam i) ^ 2 = K.det / (LinearMap.id - K).det ^ 2 := by
      rw [Finset.prod_div_distrib, Finset.prod_pow, hKdet, hIK_det]
    have hc_inv : c ^ n * ((n : ℝ) / ((n : ℝ) - 1) ^ 2) ^ n = 1 := by
      rw [← mul_pow]
      dsimp only [c]
      have : (((n : ℝ) - 1) ^ 2 / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) - 1) ^ 2) = 1 := by
        field_simp [hn_pos.ne', hn1_pos.ne']
      rw [this, one_pow]
    have hle_one : D.normDet ≤ 1 := by
      have h1 : (LinearMap.id - K).det ^ 2 * D.normDet ^ 2 ≤ c ^ n * K.det := by
        rw [← mul_pow, ← hA_normDet, hA_sq]
        exact hdet_le
      have h2 : D.normDet ^ 2 ≤ c ^ n * (K.det / (LinearMap.id - K).det ^ 2) := by
        rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hIK_det_pos)]
        linarith
      have h3 : c ^ n * (K.det / (LinearMap.id - K).det ^ 2) ≤
          c ^ n * ((n : ℝ) / ((n : ℝ) - 1) ^ 2) ^ n :=
        mul_le_mul_of_nonneg_left (hprod_eq ▸ heig) (pow_nonneg hc_pos.le n)
      have hDsq : D.normDet ^ 2 ≤ 1 := by linarith
      nlinarith [D.normDet_nonneg]
    refine ⟨hle_one, ⟨fun hDeq ↦ ?_, hhisom_imp⟩⟩
    have hP_det : P.det = (LinearMap.id - K).det ^ 2 := by
      rw [← hA_sq, hA_normDet, hDeq, mul_one]
    have h1 : 1 ≤ c ^ n * (K.det / (LinearMap.id - K).det ^ 2) := by
      rw [← mul_div_assoc, one_le_div (sq_pos_of_pos hIK_det_pos), ← hP_det]
      exact hdet_le
    have hprod_ge : ((n : ℝ) / ((n : ℝ) - 1) ^ 2) ^ n ≤ K.det / (LinearMap.id - K).det ^ 2 := by
      have hmul : c ^ n * ((n : ℝ) / ((n : ℝ) - 1) ^ 2) ^ n ≤
          c ^ n * (K.det / (LinearMap.id - K).det ^ 2) := by linarith
      exact le_of_mul_le_mul_left hmul (pow_pos hc_pos n)
    have hprod_eq_max : ∏ i, lam i / (1 - lam i) ^ 2 = ((n : ℝ) / ((n : ℝ) - 1) ^ 2) ^ n :=
      le_antisymm heig (hprod_eq ▸ hprod_ge)
    have hlam_const : ∀ i, lam i = (n : ℝ)⁻¹ :=
      (bcg_eigenvalue_prod_eq_iff hn hlam0 hlam1 hlam_sum).mp hprod_eq_max
    have hPdet_eq : P.det = c ^ n * K.det := by
      apply le_antisymm hdet_le
      have hK_eq : K.det / (LinearMap.id - K).det ^ 2 = ((n : ℝ) / ((n : ℝ) - 1) ^ 2) ^ n :=
        hprod_eq.symm.trans hprod_eq_max
      have hmul1 : c ^ n * (K.det / (LinearMap.id - K).det ^ 2) = 1 := by rw [hK_eq, hc_inv]
      rw [← mul_div_assoc, div_eq_one_iff_eq (sq_pos_of_pos hIK_det_pos).ne'] at hmul1
      linarith
    have hP_eq : P = c • K := hdet_eq_iff.mp hPdet_eq
    have hK_scalar : K = (n : ℝ)⁻¹ • LinearMap.id := by
      refine b.toBasis.ext fun i ↦ ?_
      simp only [b.coe_toBasis, LinearMap.smul_apply, LinearMap.id_apply]
      rw [hKb i, hlam_const i]
    have hIK_scalar : LinearMap.id - K = (((n : ℝ) - 1) / (n : ℝ)) • LinearMap.id := by
      rw [hK_scalar]
      ext w
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
      have hcoeff : (1 : ℝ) - (n : ℝ)⁻¹ = ((n : ℝ) - 1) / (n : ℝ) := by
        field_simp [hn_pos.ne']
      rw [← hcoeff, sub_smul, one_smul]
    have hA_scalar : A = (((n : ℝ) - 1) / (n : ℝ)) • D := by
      dsimp only [A]
      rw [hIK_scalar]
      ext u
      simp
    have hDDadj : D ∘ₗ D.adjoint = LinearMap.id := by
      have h1 : P = ((((n : ℝ) - 1) / (n : ℝ)) ^ 2) • (D ∘ₗ D.adjoint) := by
        dsimp only [P]
        rw [hA_scalar]
        ext w
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_smul]
        ring_nf
      have h2 : c • K = ((((n : ℝ) - 1) / (n : ℝ)) ^ 2) • LinearMap.id := by
        rw [hK_scalar, smul_smul]
        congr 1
        dsimp only [c]
        field_simp [hn_pos.ne']
      rw [h1, h2] at hP_eq
      have hne : ((((n : ℝ) - 1) / (n : ℝ)) ^ 2 : ℝ) ≠ 0 :=
        pow_ne_zero 2 (div_pos hn1_pos hn_pos).ne'
      exact smul_right_injective (W₂ →ₗ[ℝ] W₂) hne hP_eq
    have hD_surj : Function.Surjective D := fun w ↦ ⟨D.adjoint w, by
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun hDDadj w⟩
    have hD_inj : Function.Injective D :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hD_surj
    have hDadjD : D.adjoint ∘ₗ D = LinearMap.id := by
      ext u
      apply hD_inj
      simpa [LinearMap.comp_apply] using LinearMap.congr_fun hDDadj (D u)
    intro u v
    rw [← LinearMap.adjoint_inner_right]
    simpa [LinearMap.comp_apply] using congrArg (fun x ↦ ⟪u, x⟫_ℝ) (LinearMap.congr_fun hDadjD v)

/-- **Sharp Besson–Courtois–Gallot Jacobian inequality** (`n ≥ 3`):
given equal-dimensional real inner product spaces `W₁, W₂` of dimension `n ≥ 3`, a symmetric
operator `K : W₂ →ₗ[ℝ] W₂` with `0 ≤ K < I` and `tr K = 1`, and `D : W₁ →ₗ[ℝ] W₂` whose composed
operator `A := (I - K) ∘ D` satisfies `‖A^* w‖² ≤ ((n - 1)² / n) * ⟪K w, w⟫` for all `w`,
the geometric Jacobian satisfies `D.normDet ≤ 1`. -/
theorem bcg_normDet_le_one (hn : 3 ≤ Module.finrank ℝ W₁)
    (hdim : Module.finrank ℝ W₁ = Module.finrank ℝ W₂)
    {K : W₂ →ₗ[ℝ] W₂} (hK_symm : K.IsSymmetric)
    (hK_nonneg : ∀ w : W₂, 0 ≤ ⟪K w, w⟫_ℝ)
    (hK_tr : LinearMap.trace ℝ W₂ K = 1)
    (hIK_pos : ∀ w : W₂, w ≠ 0 → 0 < ⟪w - K w, w⟫_ℝ)
    {D : W₁ →ₗ[ℝ] W₂}
    (hbound : ∀ w : W₂, ‖(((LinearMap.id - K) ∘ₗ D).adjoint w)‖ ^ 2 ≤
      (((Module.finrank ℝ W₁ : ℝ) - 1) ^ 2 / (Module.finrank ℝ W₁ : ℝ)) * ⟪K w, w⟫_ℝ) :
    D.normDet ≤ 1 :=
  (bcg_normDet_core hn hdim hK_symm hK_nonneg hK_tr hIK_pos hbound).1

/-- **Sharp equality case of the BCG Jacobian inequality**: under the hypotheses of
`bcg_normDet_le_one`, equality `D.normDet = 1` holds if and only if `D` preserves the inner
product (`∀ u v, ⟪D u, D v⟫ = ⟪u, v⟫`). -/
theorem bcg_normDet_eq_one_iff (hn : 3 ≤ Module.finrank ℝ W₁)
    (hdim : Module.finrank ℝ W₁ = Module.finrank ℝ W₂)
    {K : W₂ →ₗ[ℝ] W₂} (hK_symm : K.IsSymmetric)
    (hK_nonneg : ∀ w : W₂, 0 ≤ ⟪K w, w⟫_ℝ)
    (hK_tr : LinearMap.trace ℝ W₂ K = 1)
    (hIK_pos : ∀ w : W₂, w ≠ 0 → 0 < ⟪w - K w, w⟫_ℝ)
    {D : W₁ →ₗ[ℝ] W₂}
    (hbound : ∀ w : W₂, ‖(((LinearMap.id - K) ∘ₗ D).adjoint w)‖ ^ 2 ≤
      (((Module.finrank ℝ W₁ : ℝ) - 1) ^ 2 / (Module.finrank ℝ W₁ : ℝ)) * ⟪K w, w⟫_ℝ) :
    D.normDet = 1 ↔ ∀ u v : W₁, ⟪D u, D v⟫_ℝ = ⟪u, v⟫_ℝ :=
  (bcg_normDet_core hn hdim hK_symm hK_nonneg hK_tr hIK_pos hbound).2

end OperatorInequality

end TauCeti
end
