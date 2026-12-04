module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Product-Grid Sumset Power Inequality

For integers `2 ≤ M` and `r : ℕ`, let `gridBox M r = {0, …, M - 1} ^ r ⊆ (Fin r → ℤ)` be the
discrete `r`-dimensional cube of side length `M`, and let `τ_M = gridSumsetExp M ∈ (1 / 2, 1)` be
the unique real solution of
`(1 / M) ^ (2 * τ) + ((M - 1) / M) ^ τ = 1`.
This module proves that every pair of finite subsets `A, B ⊆ gridBox M r` satisfies the sharp
sumset power inequality `(#A * #B) ^ τ_M ≤ #(A + B)`, together with the quantitative lower bound
`4 / 5 ≤ (2 * τ_M - 1) * (log (2 * M) / log 2)` for `2 ^ 15 ≤ M`.

The proof proceeds in three stages:
1. Existence, uniqueness, and logarithmic lower bound for the root `gridSumsetExp M`, plus the
   convexity/Rolle inequality `1 ≤ x ^ (2 * τ_M) + (1 - x) ^ τ_M` on `[1 / M, 1]`.
2. Induction over rectangular grids showing that nonincreasing nonnegative weights admit an
   up-right lattice path `IsURPath` capturing `((∑ u_i) * (∑ v_j)) ^ τ_M` (`ur_path_power_ineq`).
3. Rearrangement and greedy anti-diagonal injection yielding the `τ_M`-power max-convolution
   inequalities (`max_conv_upper_power_ineq`, `max_conv_power_ineq`) and tensorization by dimension
   induction (`card_add_gridBox_ge`).

## Main declarations

* `FlatExponentialSum.gridBox`, `FlatExponentialSum.gridBox_def`,
  `FlatExponentialSum.card_gridBox`: the integer product grid `{0, …, M - 1} ^ r` and its size.
* `FlatExponentialSum.gridSumsetExp`, `FlatExponentialSum.gridSumsetExp_def`,
  `FlatExponentialSum.gridSumsetExp_mem_Ioo`, `FlatExponentialSum.gridSumsetExp_eq_spec`,
  `FlatExponentialSum.gridSumsetExp_unique`,
  `FlatExponentialSum.two_mul_gridSumsetExp_sub_one_ge`: the product-grid sumset exponent `τ_M`
  and its asymptotic lower bound.
* `FlatExponentialSum.IsURPath`, `FlatExponentialSum.isURPath_def`,
  `FlatExponentialSum.ur_path_power_ineq`, `FlatExponentialSum.max_conv_upper_power_ineq`,
  `FlatExponentialSum.max_conv_power_ineq`: ordered UR-path and unordered max-convolution power
  inequalities.
* `FlatExponentialSum.card_add_gridBox_ge`: the product-grid sumset power inequality
  `(#A * #B) ^ gridSumsetExp M ≤ #(A + B)`.
* `FlatExponentialSum.gridPowerIneq_witness`: concrete non-vacuity witness on `Fin 2 → ℤ`.
-/

@[expose] public section

open scoped Pointwise

namespace FlatExponentialSum

section GridExponent

/-- The integer product grid `{0, …, M - 1} ^ r` inside `Fin r → ℤ`. -/
def gridBox (M r : ℕ) : Finset (Fin r → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Ico (0 : ℤ) (M : ℤ)

/-- Definitional unfolding of `gridBox`. -/
lemma gridBox_def (M r : ℕ) :
    gridBox M r = Fintype.piFinset fun _ ↦ Finset.Ico (0 : ℤ) (M : ℤ) :=
  rfl

/-- Membership characterization for `gridBox M r`. -/
@[simp]
lemma mem_gridBox {M r : ℕ} {x : Fin r → ℤ} :
    x ∈ gridBox M r ↔ ∀ i : Fin r, 0 ≤ x i ∧ x i < (M : ℤ) := by
  simp [gridBox_def]

/-- The cardinality of the integer product grid `gridBox M r` is `M ^ r`. -/
@[simp]
lemma card_gridBox (M r : ℕ) : (gridBox M r).card = M ^ r := by
  rw [gridBox_def, Fintype.card_piFinset]
  simp [Int.card_Ico]

/-- The product-grid sumset exponent `τ_M`, defined for `2 ≤ M` as the unique root in `(1 / 2, 1)`
of `(1 / M) ^ (2 * τ) + ((M - 1) / M) ^ τ = 1`. -/
noncomputable def gridSumsetExp (M : ℕ) : ℝ :=
  sInf {τ : ℝ | 1 / 2 ≤ τ ∧
    (1 / (M : ℝ)) ^ (2 * τ) + (((M : ℝ) - 1) / (M : ℝ)) ^ τ ≤ 1}

/-- Definitional unfolding of `gridSumsetExp`. -/
lemma gridSumsetExp_def (M : ℕ) :
    gridSumsetExp M =
      sInf {τ : ℝ | 1 / 2 ≤ τ ∧
        (1 / (M : ℝ)) ^ (2 * τ) + (((M : ℝ) - 1) / (M : ℝ)) ^ τ ≤ 1} :=
  rfl

private noncomputable def gridExpLHS (M : ℕ) (tau : ℝ) : ℝ :=
  (1 / (M : ℝ)) ^ (2 * tau) + (((M : ℝ) - 1) / (M : ℝ)) ^ tau

private lemma strictAnti_gridExpLHS {M : ℕ} (hM : 2 ≤ M) : StrictAnti (gridExpLHS M) := by
  intro a b hab
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (show 1 < M by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hu_pos : 0 < 1 / (M : ℝ) := div_pos one_pos hM_pos
  have hu_lt1 : 1 / (M : ℝ) < 1 := (div_lt_one hM_pos).2 hM_gt1
  have hv_pos : 0 < ((M : ℝ) - 1) / (M : ℝ) := div_pos (by linarith) hM_pos
  have hv_lt1 : ((M : ℝ) - 1) / (M : ℝ) < 1 := (div_lt_one hM_pos).2 (by linarith)
  exact add_lt_add
    (Real.rpow_lt_rpow_of_exponent_gt hu_pos hu_lt1 (by linarith))
    (Real.rpow_lt_rpow_of_exponent_gt hv_pos hv_lt1 hab)

private lemma exists_root_gridExpLHS {M : ℕ} (hM : 2 ≤ M) :
    ∃ t0 ∈ Set.Ioo (1 / 2 : ℝ) 1, gridExpLHS M t0 = 1 := by
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (show 1 < M by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hu_pos : 0 < 1 / (M : ℝ) := div_pos one_pos hM_pos
  have hv_pos : 0 < ((M : ℝ) - 1) / (M : ℝ) := div_pos (by linarith) hM_pos
  have hv_lt1 : ((M : ℝ) - 1) / (M : ℝ) < 1 := (div_lt_one hM_pos).2 (by linarith)
  have hcont : Continuous (gridExpLHS M) := by
    unfold gridExpLHS
    exact (continuous_const.rpow (continuous_const.mul continuous_id)
      (fun _ ↦ Or.inl hu_pos.ne')).add
      (continuous_const.rpow continuous_id (fun _ ↦ Or.inl hv_pos.ne'))
  have hhalf : 1 < gridExpLHS M (1 / 2) := by
    unfold gridExpLHS
    have h1 : (1 / (M : ℝ)) ^ (2 * (1 / 2 : ℝ)) = 1 / (M : ℝ) := by norm_num
    have h2 : ((M : ℝ) - 1) / (M : ℝ) < (((M : ℝ) - 1) / (M : ℝ)) ^ (1 / 2 : ℝ) := by
      have := Real.rpow_lt_rpow_of_exponent_gt hv_pos hv_lt1 (show (1 / 2 : ℝ) < 1 by norm_num)
      simpa using this
    have hsum : 1 / (M : ℝ) + ((M : ℝ) - 1) / (M : ℝ) = 1 := by field_simp; ring
    rw [h1]
    linarith
  have hone : gridExpLHS M 1 < 1 := by
    unfold gridExpLHS
    have h1 : (1 / (M : ℝ)) ^ (2 * (1 : ℝ)) = 1 / (M : ℝ) ^ 2 := by
      rw [show (2 : ℝ) * 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]; ring
    rw [h1, Real.rpow_one]
    rw [show 1 / (M : ℝ) ^ 2 + ((M : ℝ) - 1) / (M : ℝ) =
      ((M : ℝ) ^ 2 - (M : ℝ) + 1) / (M : ℝ) ^ 2 by field_simp; ring]
    rw [div_lt_one (by positivity)]
    linarith
  have hmem : (1 : ℝ) ∈ Set.Icc (gridExpLHS M 1) (gridExpLHS M (1 / 2)) := ⟨hone.le, hhalf.le⟩
  obtain ⟨t0, ht0_Icc, ht0_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 1) hcont.continuousOn hmem
  refine ⟨t0, ⟨lt_of_le_of_ne ht0_Icc.1 ?_, lt_of_le_of_ne ht0_Icc.2 ?_⟩, ht0_eq⟩
  · intro heq; subst heq; linarith
  · intro heq; subst heq; linarith

private lemma gridSumsetExp_eq_root {M : ℕ} (hM : 2 ≤ M) :
    gridSumsetExp M ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧ gridExpLHS M (gridSumsetExp M) = 1 := by
  obtain ⟨t0, ht0_Ioo, ht0_eq⟩ := exists_root_gridExpLHS hM
  have hanti := strictAnti_gridExpLHS hM
  have hset : {τ : ℝ | 1 / 2 ≤ τ ∧ gridExpLHS M τ ≤ 1} = Set.Ici t0 := by
    ext t
    change (1 / 2 ≤ t ∧ gridExpLHS M t ≤ 1) ↔ t0 ≤ t
    constructor
    · rintro ⟨_, hle⟩
      exact hanti.le_iff_ge.1 (hle.trans_eq ht0_eq.symm)
    · intro hge
      exact ⟨ht0_Ioo.1.le.trans hge, (hanti.le_iff_ge.2 hge).trans_eq ht0_eq⟩
  have heq : gridSumsetExp M = t0 := by
    rw [gridSumsetExp_def]
    change sInf {τ : ℝ | 1 / 2 ≤ τ ∧ gridExpLHS M τ ≤ 1} = t0
    rw [hset, csInf_Ici]
  exact ⟨heq ▸ ht0_Ioo, heq ▸ ht0_eq⟩

/-- For every `2 ≤ M`, the grid sumset exponent satisfies `1 / 2 < gridSumsetExp M < 1`. -/
theorem gridSumsetExp_mem_Ioo {M : ℕ} (hM : 2 ≤ M) :
    gridSumsetExp M ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
  (gridSumsetExp_eq_root hM).1

/-- Defining equation `(1 / M) ^ (2 * τ) + ((M - 1) / M) ^ τ = 1` for `τ = gridSumsetExp M`
when `2 ≤ M`. -/
theorem gridSumsetExp_eq_spec {M : ℕ} (hM : 2 ≤ M) :
    (1 / (M : ℝ)) ^ (2 * gridSumsetExp M) + (((M : ℝ) - 1) / (M : ℝ)) ^ gridSumsetExp M = 1 :=
  (gridSumsetExp_eq_root hM).2

/-- Uniqueness of the root `gridSumsetExp M` of `(1 / M) ^ (2 * τ) + ((M - 1) / M) ^ τ = 1`
for `2 ≤ M`. -/
theorem gridSumsetExp_unique {M : ℕ} (hM : 2 ≤ M) {τ : ℝ}
    (heq : (1 / (M : ℝ)) ^ (2 * τ) + (((M : ℝ) - 1) / (M : ℝ)) ^ τ = 1) :
    τ = gridSumsetExp M :=
  (strictAnti_gridExpLHS hM).injective (heq.trans (gridSumsetExp_eq_spec hM).symm)

private lemma hasDerivAt_one_sub (t : ℝ) : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
  convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
  · ext x; rfl
  · ring

private lemma one_sub_rpow_21_div_40_ge {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 16) :
    1 - 4 / 7 * u ≤ (1 - u) ^ (21 / 40 : ℝ) := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · norm_num
  let g : ℝ → ℝ := fun t ↦ (1 - t) ^ (21 / 40 : ℝ) - (1 - 4 / 7 * t)
  let slope_g : ℝ := g u / u
  let h : ℝ → ℝ := fun t ↦ g t - slope_g * t
  let g' : ℝ → ℝ := fun t ↦ -(21 / 40 : ℝ) * (1 - t) ^ (-19 / 40 : ℝ) + 4 / 7
  have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt h (g' t - slope_g) t := by
    intro t ht
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2, hu1]
    have hd1 := (Real.hasDerivAt_rpow_const (x := 1 - t) (p := (21 / 40 : ℝ))
      (Or.inl ht1)).comp t (hasDerivAt_one_sub t)
    have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - 4 / 7 * x) (-(4 / 7 : ℝ)) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul (4 / 7 : ℝ)) using 1
      · ext x; rfl
      · ring
    have hdg : HasDerivAt g (g' t) t := by
      convert hd1.sub hd2 using 1
      · ext x; rfl
      · dsimp [g']
        rw [show (21 / 40 : ℝ) - 1 = -19 / 40 by norm_num]
        ring
    have hds : HasDerivAt (fun x : ℝ ↦ slope_g * x) slope_g t := by
      simpa using (hasDerivAt_id t).const_mul slope_g
    convert hdg.sub hds using 1
  have hcont : ContinuousOn h (Set.Icc 0 u) :=
    fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt
  have hh0 : h 0 = 0 := by simp [h, g]
  have hhu : h u = 0 := by
    dsimp [h, slope_g]
    rw [div_mul_cancel₀ _ hu_pos.ne', sub_self]
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_zero hu_pos hcont (hh0.trans hhu.symm)
  rw [(hh_deriv c ⟨hc_mem.1.le, hc_mem.2.le⟩).deriv] at hc_eq
  have h1c_pos : 0 < 1 - c := by linarith [hc_mem.2, hu1]
  have h1c_le1 : 1 - c ≤ 1 := by linarith [hc_mem.1]
  have hrpow_le : (1 - c) ^ (-19 / 40 : ℝ) ≤ (1 - c) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge h1c_pos h1c_le1 (by norm_num)
  have hinv_le : (1 - c) ^ (-1 : ℝ) ≤ 16 / 15 := by
    rw [Real.rpow_neg_one, inv_le_comm₀ h1c_pos (by positivity)]
    linarith [hc_mem.2, hu1]
  have hg'c_nn : 0 ≤ g' c := by dsimp [g']; linarith [hrpow_le.trans hinv_le]
  have hslope_nn : 0 ≤ slope_g := by linarith
  have hgu_nn : 0 ≤ g u := by
    have : g u = slope_g * u := by dsimp [slope_g]; exact (div_mul_cancel₀ _ hu_pos.ne').symm
    rw [this]
    exact mul_nonneg hslope_nn hu_pos.le
  dsimp [g] at hgu_nn
  linarith

/-- Quantitative lower bound `(2 * τ_M - 1) * log_2(2 * M) ≥ 4 / 5` for `2 ^ 15 ≤ M`. -/
theorem two_mul_gridSumsetExp_sub_one_ge {M : ℕ} (hM : 2 ^ 15 ≤ M) :
    4 / (5 : ℝ) ≤ (2 * gridSumsetExp M - 1) * (Real.log (2 * (M : ℝ)) / Real.log 2) := by
  have hM2 : 2 ≤ M := by omega
  have hM_real : (32768 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 32768 ≤ M by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2M_ge : (2 : ℝ) ^ (16 : ℕ) ≤ 2 * (M : ℝ) := by
    have : (2 : ℝ) ^ (16 : ℕ) = 65536 := by norm_num
    linarith
  have hlog2M_ge : 16 * Real.log 2 ≤ Real.log (2 * (M : ℝ)) := by
    have := Real.log_le_log (by positivity) h2M_ge
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hlog2M_pos : 0 < Real.log (2 * (M : ℝ)) := by linarith
  set r : ℝ := Real.log 2 / Real.log (2 * (M : ℝ))
  have hr_pos : 0 < r := div_pos hlog2_pos hlog2M_pos
  have hr_le : r ≤ 1 / 16 := by
    dsimp [r]
    rw [div_le_iff₀ hlog2M_pos]
    linarith
  set t1 : ℝ := 1 / 2 + 2 / 5 * r
  have ht1_le : t1 ≤ 21 / 40 := by dsimp [t1]; linarith
  set u : ℝ := 1 / (M : ℝ)
  have hu_pos : 0 < u := div_pos one_pos hM_pos
  have hu_le16 : u ≤ 1 / 16 := by
    dsimp [u]
    rw [div_le_iff₀ hM_pos]
    linarith
  have hterm1 : 4 / 7 * u ≤ u ^ (2 * t1) := by
    have hpow : 2 * t1 = 1 + 4 / 5 * r := by dsimp [t1]; ring
    rw [hpow, Real.rpow_add hu_pos, Real.rpow_one]
    have hbase : 1 / (2 * (M : ℝ)) ≤ u := by
      dsimp [u]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hrpow_ge : (1 / (2 * (M : ℝ))) ^ (4 / 5 * r) ≤ u ^ (4 / 5 * r) :=
      Real.rpow_le_rpow (by positivity) hbase (by positivity)
    have hexact : (1 / (2 * (M : ℝ))) ^ (4 / 5 * r) = (1 / 2 : ℝ) ^ (4 / 5 : ℝ) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity)]
      congr 1
      rw [one_div, Real.log_inv, one_div, Real.log_inv]
      dsimp [r]
      field_simp [hlog2M_pos.ne']
    have h47 : (4 / 7 : ℝ) ≤ (1 / 2 : ℝ) ^ (4 / 5 : ℝ) := by
      have h5 : ((4 / 7 : ℝ) ^ (5 : ℕ)) ≤ (((1 / 2 : ℝ) ^ (4 / 5 : ℝ)) ^ (5 : ℕ)) := by
        rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ (4 / 5 : ℝ)) 5, ← Real.rpow_mul (by norm_num)]
        norm_num
      by_contra! hlt
      have := pow_lt_pow_left₀ hlt (by positivity) (by decide : 5 ≠ 0)
      linarith
    calc 4 / 7 * u = u * (4 / 7) := by ring
      _ ≤ u * (1 / 2 : ℝ) ^ (4 / 5 : ℝ) := mul_le_mul_of_nonneg_left h47 hu_pos.le
      _ = u * (1 / (2 * (M : ℝ))) ^ (4 / 5 * r) := by rw [hexact]
      _ ≤ u * u ^ (4 / 5 * r) := mul_le_mul_of_nonneg_left hrpow_ge hu_pos.le
  have hterm2 : 1 - 4 / 7 * u ≤ (((M : ℝ) - 1) / (M : ℝ)) ^ t1 := by
    have h1u : ((M : ℝ) - 1) / (M : ℝ) = 1 - u := by dsimp [u]; field_simp
    rw [h1u]
    have h1u_pos : 0 < 1 - u := by linarith
    have h1u_le1 : 1 - u ≤ 1 := by linarith
    exact (one_sub_rpow_21_div_40_ge hu_pos.le hu_le16).trans
      (Real.rpow_le_rpow_of_exponent_ge h1u_pos h1u_le1 ht1_le)
  have hLHS_ge : gridExpLHS M (gridSumsetExp M) ≤ gridExpLHS M t1 := by
    have hspec : gridExpLHS M (gridSumsetExp M) = 1 := gridSumsetExp_eq_spec hM2
    rw [hspec]
    unfold gridExpLHS
    change 1 ≤ u ^ (2 * t1) + (((M : ℝ) - 1) / (M : ℝ)) ^ t1
    linarith
  have ht1_le_exp : t1 ≤ gridSumsetExp M := (strictAnti_gridExpLHS hM2).le_iff_ge.1 hLHS_ge
  have hsub : 4 / 5 * r ≤ 2 * gridSumsetExp M - 1 := by dsimp [t1] at ht1_le_exp; linarith
  have hmul := mul_le_mul_of_nonneg_right hsub (div_nonneg hlog2M_pos.le hlog2_pos.le)
  have hcancel : (4 / 5 * r) * (Real.log (2 * (M : ℝ)) / Real.log 2) = 4 / 5 := by
    dsimp [r]
    field_simp [hlog2_pos.ne', hlog2M_pos.ne']
  linarith

end GridExponent

section GridPowerInequality

private lemma rolle_three_zeros {g g' : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hg : ∀ t ∈ Set.Icc a c, HasDerivAt g (g' t) t) (hga : g a = 0) (hgb : g b = 0)
    (hgc : g c = 0) :
    ∃ d₁ d₂ : ℝ, a < d₁ ∧ d₁ < b ∧ b < d₂ ∧ d₂ < c ∧ g' d₁ = 0 ∧ g' d₂ = 0 := by
  have hcont : ContinuousOn g (Set.Icc a c) :=
    fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt
  obtain ⟨d₁, hd₁_mem, hd₁_eq⟩ := exists_deriv_eq_zero hab
    (hcont.mono (Set.Icc_subset_Icc_right hbc.le)) (hga.trans hgb.symm)
  obtain ⟨d₂, hd₂_mem, hd₂_eq⟩ := exists_deriv_eq_zero hbc
    (hcont.mono (Set.Icc_subset_Icc_left hab.le)) (hgb.trans hgc.symm)
  have hd₁_in : d₁ ∈ Set.Icc a c := ⟨hd₁_mem.1.le, hd₁_mem.2.le.trans hbc.le⟩
  have hd₂_in : d₂ ∈ Set.Icc a c := ⟨hab.le.trans hd₂_mem.1.le, hd₂_mem.2.le⟩
  rw [(hg d₁ hd₁_in).deriv] at hd₁_eq
  rw [(hg d₂ hd₂_in).deriv] at hd₂_eq
  exact ⟨d₁, d₂, hd₁_mem.1, hd₁_mem.2, hd₂_mem.1, hd₂_mem.2, hd₁_eq, hd₂_eq⟩

private lemma no_interior_root_gridAux {M : ℕ} (hM : 2 ≤ M) {z : ℝ}
    (hz : z ∈ Set.Ioo (1 / (M : ℝ)) 1) :
    z ^ (2 * gridSumsetExp M) + (1 - z) ^ gridSumsetExp M - 1 ≠ 0 := by
  intro hfz
  set tau : ℝ := gridSumsetExp M
  have htau : tau ∈ Set.Ioo (1 / 2 : ℝ) 1 := gridSumsetExp_mem_Ioo hM
  have hspec : (1 / (M : ℝ)) ^ (2 * tau) + (((M : ℝ) - 1) / (M : ℝ)) ^ tau = 1 :=
    gridSumsetExp_eq_spec hM
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (show 1 < M by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have huM_pos : 0 < 1 / (M : ℝ) := div_pos one_pos hM_pos
  have huM_lt1 : 1 / (M : ℝ) < 1 := (div_lt_one hM_pos).2 hM_gt1
  have htau_pos : 0 < tau := by linarith [htau.1]
  have h2tau_pos : 0 < 2 * tau := by linarith [htau.1]
  let f : ℝ → ℝ := fun t ↦ t ^ (2 * tau) + (1 - t) ^ tau - 1
  let f1 : ℝ → ℝ := fun t ↦ 2 * tau * t ^ (2 * tau - 1) - tau * (1 - t) ^ (tau - 1)
  let f2 : ℝ → ℝ := fun t ↦
    2 * tau * (2 * tau - 1) * t ^ (2 * tau - 2) + tau * (tau - 1) * (1 - t) ^ (tau - 2)
  let f3 : ℝ → ℝ := fun t ↦
    2 * tau * (2 * tau - 1) * (2 * tau - 2) * t ^ (2 * tau - 3) -
      tau * (tau - 1) * (tau - 2) * (1 - t) ^ (tau - 3)
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    have hc1 : ContinuousOn (fun t : ℝ ↦ t ^ (2 * tau)) (Set.Icc 0 1) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr h2tau_pos.le
    have hc2 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ tau) (Set.Icc 0 1) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr htau_pos.le
    exact (hc1.add hc2).sub continuousOn_const
  have hf0 : f 0 = 0 := by simp [f, Real.zero_rpow h2tau_pos.ne']
  have hfM : f (1 / (M : ℝ)) = 0 := by
    dsimp [f]
    have h1 : 1 - 1 / (M : ℝ) = ((M : ℝ) - 1) / (M : ℝ) := by field_simp
    rw [h1, hspec, sub_self]
  have hf1 : f 1 = 0 := by simp [f, Real.zero_rpow htau_pos.ne']
  have hdf : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f1 t) t := by
    intro t ht
    have hd1 := Real.hasDerivAt_rpow_const (x := t) (p := 2 * tau) (Or.inl ht.1.ne')
    have hd2 := (Real.hasDerivAt_rpow_const (x := 1 - t) (p := tau)
      (Or.inl (by linarith [ht.2]))).comp t (hasDerivAt_one_sub t)
    convert (hd1.add hd2).sub (hasDerivAt_const t (1 : ℝ)) using 1
    · ext s; rfl
    · dsimp [f1]; ring
  have hdf1 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f1 (f2 t) t := by
    intro t ht
    have hd1 := (Real.hasDerivAt_rpow_const (x := t) (p := 2 * tau - 1)
      (Or.inl ht.1.ne')).const_mul (2 * tau)
    have hd2 := ((Real.hasDerivAt_rpow_const (x := 1 - t) (p := tau - 1)
      (Or.inl (by linarith [ht.2]))).comp t (hasDerivAt_one_sub t)).const_mul tau
    convert hd1.sub hd2 using 1
    · ext s; rfl
    · dsimp [f2]
      rw [show 2 * tau - 1 - 1 = 2 * tau - 2 by ring, show tau - 1 - 1 = tau - 2 by ring]
      ring
  have hdf2 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f2 (f3 t) t := by
    intro t ht
    have hd1 := (Real.hasDerivAt_rpow_const (x := t) (p := 2 * tau - 2)
      (Or.inl ht.1.ne')).const_mul (2 * tau * (2 * tau - 1))
    have hd2 := ((Real.hasDerivAt_rpow_const (x := 1 - t) (p := tau - 2)
      (Or.inl (by linarith [ht.2]))).comp t (hasDerivAt_one_sub t)).const_mul (tau * (tau - 1))
    convert hd1.add hd2 using 1
    · ext s; rfl
    · dsimp [f3]
      rw [show 2 * tau - 2 - 1 = 2 * tau - 3 by ring, show tau - 2 - 1 = tau - 3 by ring]
      ring
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_deriv_eq_zero huM_pos
    (hf_cont.mono (Set.Icc_subset_Icc_right huM_lt1.le)) (hf0.trans hfM.symm)
  obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_deriv_eq_zero hz.1
    (hf_cont.mono (Set.Icc_subset_Icc huM_pos.le hz.2.le)) (hfM.trans hfz.symm)
  obtain ⟨c₃, hc₃_mem, hc₃_eq⟩ := exists_deriv_eq_zero hz.2
    (hf_cont.mono (Set.Icc_subset_Icc_left (huM_pos.trans hz.1).le)) (hfz.trans hf1.symm)
  rw [(hdf c₁ ⟨hc₁_mem.1, hc₁_mem.2.trans huM_lt1⟩).deriv] at hc₁_eq
  rw [(hdf c₂ ⟨huM_pos.trans hc₂_mem.1, hc₂_mem.2.trans hz.2⟩).deriv] at hc₂_eq
  rw [(hdf c₃ ⟨(huM_pos.trans hz.1).trans hc₃_mem.1, hc₃_mem.2⟩).deriv] at hc₃_eq
  obtain ⟨d₁, d₂, hd1_gt, hd1_lt, hd2_gt, hd2_lt, hd₁_eq, hd₂_eq⟩ :=
    rolle_three_zeros (hc₁_mem.2.trans hc₂_mem.1) (hc₂_mem.2.trans hc₃_mem.1)
      (fun t ht ↦ hdf1 t ⟨hc₁_mem.1.trans_le ht.1, ht.2.trans_lt hc₃_mem.2⟩)
      hc₁_eq hc₂_eq hc₃_eq
  have hd_sub : Set.Icc d₁ d₂ ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun t ht ↦ ⟨(hc₁_mem.1.trans hd1_gt).trans_le ht.1, ht.2.trans_lt (hd2_lt.trans hc₃_mem.2)⟩
  obtain ⟨e, he_mem, he_eq⟩ := exists_deriv_eq_zero (hd1_lt.trans hd2_gt)
    (fun t ht ↦ (hdf2 t (hd_sub ht)).continuousAt.continuousWithinAt) (hd₁_eq.trans hd₂_eq.symm)
  have he_Ioo : e ∈ Set.Ioo (0 : ℝ) 1 := hd_sub ⟨he_mem.1.le, he_mem.2.le⟩
  rw [(hdf2 e he_Ioo).deriv] at he_eq
  have ht1_neg : 2 * tau * (2 * tau - 1) * (2 * tau - 2) * e ^ (2 * tau - 3) < 0 := by
    have hp1 : 0 < 2 * tau * (2 * tau - 1) := mul_pos h2tau_pos (by linarith [htau.1])
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp1 (by linarith [htau.2]))
      (Real.rpow_pos_of_pos he_Ioo.1 _)
  have ht2_pos : 0 < tau * (tau - 1) * (tau - 2) * (1 - e) ^ (tau - 3) := by
    have hp2 : 0 < tau * (tau - 1) * (tau - 2) :=
      mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg htau_pos (by linarith [htau.2]))
        (by linarith [htau.2])
    exact mul_pos hp2 (Real.rpow_pos_of_pos (by linarith [he_Ioo.2]) _)
  dsimp [f3] at he_eq
  linarith

private lemma one_le_rpow_two_mul_add_one_sub {M : ℕ} (hM : 2 ≤ M) {x : ℝ}
    (hx : x ∈ Set.Icc (1 / (M : ℝ)) 1) :
    1 ≤ x ^ (2 * gridSumsetExp M) + (1 - x) ^ gridSumsetExp M := by
  set tau : ℝ := gridSumsetExp M
  have htau : tau ∈ Set.Ioo (1 / 2 : ℝ) 1 := gridSumsetExp_mem_Ioo hM
  have hspec : (1 / (M : ℝ)) ^ (2 * tau) + (((M : ℝ) - 1) / (M : ℝ)) ^ tau = 1 :=
    gridSumsetExp_eq_spec hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have huM_pos : 0 < 1 / (M : ℝ) := div_pos one_pos hM_pos
  have htau_pos : 0 < tau := by linarith [htau.1]
  have h2tau_pos : 0 < 2 * tau := by linarith [htau.1]
  let f : ℝ → ℝ := fun t ↦ t ^ (2 * tau) + (1 - t) ^ tau - 1
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    have hc1 : ContinuousOn (fun t : ℝ ↦ t ^ (2 * tau)) (Set.Icc 0 1) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr h2tau_pos.le
    have hc2 : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ tau) (Set.Icc 0 1) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr htau_pos.le
    exact (hc1.add hc2).sub continuousOn_const
  rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
  · have h1 : 1 - 1 / (M : ℝ) = ((M : ℝ) - 1) / (M : ℝ) := by field_simp
    rw [h1, hspec]
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · simp [Real.zero_rpow htau_pos.ne']
  by_contra! hlt
  have hfx_neg : f x < 0 := by dsimp [f]; linarith
  set delta : ℝ := (1 / 4 : ℝ) ^ (1 / (1 - tau))
  have h1tau_pos : 0 < 1 - tau := by linarith [htau.2]
  have hexp_gt1 : 1 < 1 / (1 - tau) := (one_lt_div h1tau_pos).2 (by linarith [htau.1])
  have hdelta_pos : 0 < delta := Real.rpow_pos_of_pos (by norm_num) _
  have hdelta_lt : delta < 1 / 4 := by
    have := Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1) hexp_gt1
    simpa [delta] using this
  set u0 : ℝ := 1 - delta
  have hu0_Ioo : u0 ∈ Set.Ioo (1 / (M : ℝ)) 1 := by
    have hM_half : 1 / (M : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by exact_mod_cast hM)
    exact ⟨by dsimp [u0]; linarith, by dsimp [u0]; linarith⟩
  have hfu0_pos : 0 < f u0 := by
    have hu0_pos : 0 < u0 := lt_trans huM_pos hu0_Ioo.1
    have hu0_pow : 1 - 2 * delta < u0 ^ (2 * tau) := by
      have hlt2 : u0 ^ (2 : ℝ) < u0 ^ (2 * tau) :=
        Real.rpow_lt_rpow_of_exponent_gt hu0_pos hu0_Ioo.2 (by linarith [htau.2])
      rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at hlt2
      have hsq : 1 - 2 * delta < u0 ^ 2 := by dsimp [u0]; nlinarith
      exact hsq.trans hlt2
    have hdelta_tau : delta ^ tau = 4 * delta := by
      have hprod : delta ^ (1 - tau) = 1 / 4 := by
        dsimp [delta]
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel h1tau_pos.ne', Real.rpow_one]
      have hsplit : delta = delta ^ (1 - tau) * delta ^ tau := by
        rw [← Real.rpow_add hdelta_pos, show 1 - tau + tau = 1 by ring, Real.rpow_one]
      rw [hprod] at hsplit
      linarith
    dsimp [f]
    have h1u0 : 1 - u0 = delta := by dsimp [u0]; ring
    rw [h1u0, hdelta_tau]
    linarith
  rcases lt_trichotomy x u0 with hxu | rfl | hux
  · obtain ⟨z, hz_Icc, hfz⟩ := intermediate_value_Icc hxu.le
      (hf_cont.mono (Set.Icc_subset_Icc (huM_pos.trans hx_gt).le hu0_Ioo.2.le))
      ⟨hfx_neg.le, hfu0_pos.le⟩
    exact no_interior_root_gridAux hM ⟨hx_gt.trans_le hz_Icc.1, hz_Icc.2.trans_lt hu0_Ioo.2⟩ hfz
  · linarith
  · obtain ⟨z, hz_Icc, hfz⟩ := intermediate_value_Icc' hux.le
      (hf_cont.mono (Set.Icc_subset_Icc (huM_pos.trans hu0_Ioo.1).le hx_lt.le))
      ⟨hfx_neg.le, hfu0_pos.le⟩
    exact no_interior_root_gridAux hM ⟨hu0_Ioo.1.trans_le hz_Icc.1, hz_Icc.2.trans_lt hx_lt⟩ hfz

private lemma add_rpow_le_of_le_one {a b tau : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (htau0 : 0 < tau) (htau1 : tau ≤ 1) : (a + b) ^ tau ≤ a ^ tau + b ^ tau := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0
    simp [Real.zero_rpow htau0.ne']
  · have hunit : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ≤ t ^ tau := by
      intro t ht0 ht1
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · simp [Real.zero_rpow htau0.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 htau1
    have hu : a / (a + b) ≤ (a / (a + b)) ^ tau :=
      hunit _ (div_nonneg ha hab_pos.le) ((div_le_one hab_pos).2 (by linarith))
    have hv : b / (a + b) ≤ (b / (a + b)) ^ tau :=
      hunit _ (div_nonneg hb hab_pos.le) ((div_le_one hab_pos).2 (by linarith))
    have hsum : 1 ≤ (a ^ tau + b ^ tau) / (a + b) ^ tau := by
      rw [Real.div_rpow ha hab_pos.le] at hu
      rw [Real.div_rpow hb hab_pos.le] at hv
      have h1 : a / (a + b) + b / (a + b) = 1 := by field_simp
      rw [add_div]
      linarith
    exact (one_le_div (Real.rpow_pos_of_pos hab_pos tau)).1 hsum

private lemma sum_rpow_le_of_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ) {tau : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (htau0 : 0 < tau) (htau1 : tau ≤ 1) :
    (∑ i ∈ s, f i) ^ tau ≤ ∑ i ∈ s, f i ^ tau := by
  induction s using Finset.cons_induction with
  | empty => simp [Real.zero_rpow htau0.ne']
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_cons_self a s)
    have hs_nn : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_cons.2 (Or.inr hi))
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hs_nn
    have hstep := add_rpow_le_of_le_one ha_nn hsum_nn htau0 htau1
    have hih := ih hs_nn
    linarith

/-- An up-right lattice path of length `K = 2 * M - 1` across `Fin M × Fin M`, starting at `(0, 0)`
and advancing one coordinate by `1` at each step. -/
def IsURPath {M K : ℕ} (p : Fin K → Fin M × Fin M) : Prop :=
  0 < M ∧ K = 2 * M - 1 ∧
    (∀ n : Fin K, n.val = 0 → (p n).1.val = 0 ∧ (p n).2.val = 0) ∧
    ∀ n₁ n₂ : Fin K, n₂.val = n₁.val + 1 →
      ((p n₂).1.val = (p n₁).1.val + 1 ∧ (p n₂).2 = (p n₁).2) ∨
        ((p n₂).1 = (p n₁).1 ∧ (p n₂).2.val = (p n₁).2.val + 1)

/-- Definitional unfolding of `IsURPath`. -/
lemma isURPath_def {M K : ℕ} (p : Fin K → Fin M × Fin M) :
    IsURPath p =
      (0 < M ∧ K = 2 * M - 1 ∧
        (∀ n : Fin K, n.val = 0 → (p n).1.val = 0 ∧ (p n).2.val = 0) ∧
        ∀ n₁ n₂ : Fin K, n₂.val = n₁.val + 1 →
          ((p n₂).1.val = (p n₁).1.val + 1 ∧ (p n₂).2 = (p n₁).2) ∨
            ((p n₂).1 = (p n₁).1 ∧ (p n₂).2.val = (p n₁).2.val + 1)) :=
  rfl

private def IsRectPath (A B : ℕ) (p : ℕ → ℕ × ℕ) : Prop :=
  p 0 = (0, 0) ∧
    (∀ n < A + B - 2,
      p (n + 1) = ((p n).1 + 1, (p n).2) ∨ p (n + 1) = ((p n).1, (p n).2 + 1)) ∧
    ∀ n < A + B - 1, (p n).1 < A ∧ (p n).2 < B

private def prependRightStep (q : ℕ → ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => ((q n).1 + 1, (q n).2)

private def prependUpStep (q : ℕ → ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => ((q n).1, (q n).2 + 1)

private lemma isRectPath_prependRightStep {A B : ℕ} (hA : 2 ≤ A) (hB : 1 ≤ B) {q : ℕ → ℕ × ℕ}
    (hq : IsRectPath (A - 1) B q) : IsRectPath A B (prependRightStep q) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro n hn
    cases n with
    | zero => left; simp [prependRightStep, hq.1]
    | succ m =>
      rcases hq.2.1 m (by omega) with hstep | hstep
      · left; simp [prependRightStep, hstep]
      · right; simp [prependRightStep, hstep]
  · intro n hn
    cases n with
    | zero => simp [prependRightStep]; omega
    | succ m =>
      have hm := hq.2.2 m (by omega)
      simp only [prependRightStep]
      exact ⟨by omega, hm.2⟩

private lemma isRectPath_prependUpStep {A B : ℕ} (hA : 1 ≤ A) (hB : 2 ≤ B) {q : ℕ → ℕ × ℕ}
    (hq : IsRectPath A (B - 1) q) : IsRectPath A B (prependUpStep q) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro n hn
    cases n with
    | zero => right; simp [prependUpStep, hq.1]
    | succ m =>
      rcases hq.2.1 m (by omega) with hstep | hstep
      · left; simp [prependUpStep, hstep]
      · right; simp [prependUpStep, hstep]
  · intro n hn
    cases n with
    | zero => simp [prependUpStep]; omega
    | succ m =>
      have hm := hq.2.2 m (by omega)
      simp only [prependUpStep]
      exact ⟨hm.1, by omega⟩

private lemma rect_ur_path_unit_step {M A B : ℕ} (hM : 2 ≤ M) (hA2 : 2 ≤ A) (hB2 : 2 ≤ B)
    (hAB : A * B ≤ M ^ 2) {u' v' : ℕ → ℝ} (hu'_nn : ∀ i < A, 0 ≤ u' i)
    (hv'_nn : ∀ j < B, 0 ≤ v' j) (hu'_anti : ∀ i₁ i₂, i₁ ≤ i₂ → i₂ < A → u' i₂ ≤ u' i₁)
    (hv'_anti : ∀ j₁ j₂, j₁ ≤ j₂ → j₂ < B → v' j₂ ≤ v' j₁)
    (hsum_u' : ∑ i ∈ Finset.range A, u' i = 1) (hsum_v' : ∑ j ∈ Finset.range B, v' j = 1)
    (ih_right : ∃ q : ℕ → ℕ × ℕ, IsRectPath (A - 1) B q ∧
      ((∑ i ∈ Finset.range (A - 1), u' (i + 1)) * (∑ j ∈ Finset.range B, v' j)) ^
        gridSumsetExp M ≤
        ∑ n ∈ Finset.range (A - 1 + B - 1), (u' ((q n).1 + 1) * v' (q n).2) ^ gridSumsetExp M)
    (ih_up : ∃ q : ℕ → ℕ × ℕ, IsRectPath A (B - 1) q ∧
      ((∑ i ∈ Finset.range A, u' i) * (∑ j ∈ Finset.range (B - 1), v' (j + 1))) ^
        gridSumsetExp M ≤
        ∑ n ∈ Finset.range (A + (B - 1) - 1), (u' (q n).1 * v' ((q n).2 + 1)) ^ gridSumsetExp M) :
    ∃ p : ℕ → ℕ × ℕ, IsRectPath A B p ∧
      1 ≤ ∑ n ∈ Finset.range (A + B - 1), (u' (p n).1 * v' (p n).2) ^ gridSumsetExp M := by
  set tau : ℝ := gridSumsetExp M
  have htau_pos : 0 < tau := by linarith [(gridSumsetExp_mem_Ioo hM).1]
  have hu'0_lb : 1 / (A : ℝ) ≤ u' 0 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < A), mul_comm]
    calc (1 : ℝ) = ∑ i ∈ Finset.range A, u' i := hsum_u'.symm
      _ ≤ ∑ _i ∈ Finset.range A, u' 0 :=
          Finset.sum_le_sum fun i hi ↦ hu'_anti 0 i (Nat.zero_le i) (Finset.mem_range.1 hi)
      _ = (A : ℝ) * u' 0 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hv'0_lb : 1 / (B : ℝ) ≤ v' 0 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < B), mul_comm]
    calc (1 : ℝ) = ∑ j ∈ Finset.range B, v' j := hsum_v'.symm
      _ ≤ ∑ _j ∈ Finset.range B, v' 0 :=
          Finset.sum_le_sum fun j hj ↦ hv'_anti 0 j (Nat.zero_le j) (Finset.mem_range.1 hj)
      _ = (B : ℝ) * v' 0 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hu'0_ub : u' 0 ≤ 1 := hsum_u' ▸ Finset.single_le_sum
    (fun i hi ↦ hu'_nn i (Finset.mem_range.1 hi)) (Finset.mem_range.2 (by omega))
  have hv'0_ub : v' 0 ≤ 1 := hsum_v' ▸ Finset.single_le_sum
    (fun j hj ↦ hv'_nn j (Finset.mem_range.1 hj)) (Finset.mem_range.2 (by omega))
  set w : ℝ := Real.sqrt (u' 0 * v' 0)
  have hw_nn : 0 ≤ w := Real.sqrt_nonneg _
  have hw_sq : w ^ 2 = u' 0 * v' 0 :=
    Real.sq_sqrt (mul_nonneg (hu'_nn 0 (by omega)) (hv'_nn 0 (by omega)))
  have hw_Icc : w ∈ Set.Icc (1 / (M : ℝ)) 1 := by
    refine ⟨?_, ?_⟩
    · have hAB_real : (A : ℝ) * (B : ℝ) ≤ (M : ℝ) ^ 2 := by exact_mod_cast hAB
      have hprod_lb : (1 / (M : ℝ)) ^ 2 ≤ w ^ 2 := by
        rw [hw_sq, one_div_pow]
        calc 1 / (M : ℝ) ^ 2 ≤ 1 / ((A : ℝ) * (B : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) hAB_real
          _ = (1 / (A : ℝ)) * (1 / (B : ℝ)) := by ring
          _ ≤ u' 0 * v' 0 := mul_le_mul hu'0_lb hv'0_lb (by positivity) (hu'_nn 0 (by omega))
      by_contra! hlt
      have : w ^ 2 < (1 / (M : ℝ)) ^ 2 := by nlinarith
      linarith
    · have hprod_ub : w ^ 2 ≤ 1 := by
        rw [hw_sq]; nlinarith [hu'_nn 0 (by omega), hv'_nn 0 (by omega)]
      nlinarith
  have hfw : 1 ≤ w ^ (2 * tau) + (1 - w) ^ tau := one_le_rpow_two_mul_add_one_sub hM hw_Icc
  have hw_2tau : w ^ (2 * tau) = (u' 0 * v' 0) ^ tau := by
    rw [show 2 * tau = (2 : ℕ) * tau by norm_num, Real.rpow_mul hw_nn, Real.rpow_natCast, hw_sq]
  have hmin_le : u' 0 ≤ w ∨ v' 0 ≤ w := by
    by_contra! hgt
    have : w ^ 2 < u' 0 * v' 0 := by nlinarith
    linarith
  rcases hmin_le with hu0w | hv0w
  · obtain ⟨q, hq_path, hq_sum⟩ := ih_right
    refine ⟨prependRightStep q, isRectPath_prependRightStep hA2 (by omega) hq_path, ?_⟩
    have htail : ∑ i ∈ Finset.range (A - 1), u' (i + 1) = 1 - u' 0 := by
      have := Finset.sum_range_succ' u' (A - 1)
      rw [show A - 1 + 1 = A by omega, hsum_u'] at this
      linarith
    rw [htail, hsum_v', mul_one] at hq_sum
    rw [show A + B - 1 = (A - 1 + B - 1) + 1 by omega, Finset.sum_range_succ']
    simp only [prependRightStep]
    have hmon : (1 - w) ^ tau ≤ (1 - u' 0) ^ tau :=
      Real.rpow_le_rpow (by linarith [hw_Icc.2]) (by linarith) htau_pos.le
    linarith
  · obtain ⟨q, hq_path, hq_sum⟩ := ih_up
    refine ⟨prependUpStep q, isRectPath_prependUpStep (by omega) hB2 hq_path, ?_⟩
    have htail : ∑ j ∈ Finset.range (B - 1), v' (j + 1) = 1 - v' 0 := by
      have := Finset.sum_range_succ' v' (B - 1)
      rw [show B - 1 + 1 = B by omega, hsum_v'] at this
      linarith
    rw [hsum_u', htail, one_mul] at hq_sum
    rw [show A + B - 1 = (A + (B - 1) - 1) + 1 by omega, Finset.sum_range_succ']
    simp only [prependUpStep]
    have hmon : (1 - w) ^ tau ≤ (1 - v' 0) ^ tau :=
      Real.rpow_le_rpow (by linarith [hw_Icc.2]) (by linarith) htau_pos.le
    linarith

private lemma rect_ur_path_power_ineq {M : ℕ} (hM : 2 ≤ M) :
    ∀ s A B : ℕ, A + B = s → 1 ≤ A → 1 ≤ B → A * B ≤ M ^ 2 →
      ∀ u v : ℕ → ℝ,
        (∀ i < A, 0 ≤ u i) → (∀ j < B, 0 ≤ v j) →
        (∀ i₁ i₂, i₁ ≤ i₂ → i₂ < A → u i₂ ≤ u i₁) →
        (∀ j₁ j₂, j₁ ≤ j₂ → j₂ < B → v j₂ ≤ v j₁) →
        ∃ p : ℕ → ℕ × ℕ, IsRectPath A B p ∧
          ((∑ i ∈ Finset.range A, u i) * (∑ j ∈ Finset.range B, v j)) ^ gridSumsetExp M ≤
            ∑ n ∈ Finset.range (A + B - 1), (u (p n).1 * v (p n).2) ^ gridSumsetExp M := by
  set tau : ℝ := gridSumsetExp M
  have htau : tau ∈ Set.Ioo (1 / 2 : ℝ) 1 := gridSumsetExp_mem_Ioo hM
  have htau_pos : 0 < tau := by linarith [htau.1]
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro A B hs hA hB hAB u v hu_nn hv_nn hu_anti hv_anti
    by_cases hA1 : A = 1
    · subst hA1
      refine ⟨fun n ↦ (0, n),
        ⟨rfl, fun n _ ↦ Or.inr rfl, fun n hn ↦ ⟨by dsimp; omega, by dsimp; omega⟩⟩, ?_⟩
      have hlen : 1 + B - 1 = B := by omega
      rw [hlen, Finset.sum_range_one, Real.mul_rpow (hu_nn 0 (by omega))
        (Finset.sum_nonneg fun j hj ↦ hv_nn j (Finset.mem_range.1 hj))]
      calc u 0 ^ tau * (∑ j ∈ Finset.range B, v j) ^ tau
          ≤ u 0 ^ tau * ∑ j ∈ Finset.range B, v j ^ tau :=
            mul_le_mul_of_nonneg_left
              (sum_rpow_le_of_le_one _ _ (fun j hj ↦ hv_nn j (Finset.mem_range.1 hj))
                htau_pos htau.2.le)
              (Real.rpow_nonneg (hu_nn 0 (by omega)) _)
        _ = ∑ n ∈ Finset.range B, (u 0 * v n) ^ tau := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun n hn ↦
              (Real.mul_rpow (hu_nn 0 (by omega)) (hv_nn n (Finset.mem_range.1 hn))).symm
    by_cases hB1 : B = 1
    · subst hB1
      refine ⟨fun n ↦ (n, 0),
        ⟨rfl, fun n _ ↦ Or.inl rfl, fun n hn ↦ ⟨by dsimp; omega, by dsimp; omega⟩⟩, ?_⟩
      have hlen : A + 1 - 1 = A := by omega
      rw [hlen, Finset.sum_range_one, Real.mul_rpow
        (Finset.sum_nonneg fun i hi ↦ hu_nn i (Finset.mem_range.1 hi)) (hv_nn 0 (by omega))]
      calc (∑ i ∈ Finset.range A, u i) ^ tau * v 0 ^ tau
          ≤ (∑ i ∈ Finset.range A, u i ^ tau) * v 0 ^ tau :=
            mul_le_mul_of_nonneg_right
              (sum_rpow_le_of_le_one _ _ (fun i hi ↦ hu_nn i (Finset.mem_range.1 hi))
                htau_pos htau.2.le)
              (Real.rpow_nonneg (hv_nn 0 (by omega)) _)
        _ = ∑ n ∈ Finset.range A, (u n * v 0) ^ tau := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun n hn ↦
              (Real.mul_rpow (hu_nn n (Finset.mem_range.1 hn)) (hv_nn 0 (by omega))).symm
    have hA2 : 2 ≤ A := by omega
    have hB2 : 2 ≤ B := by omega
    set U : ℝ := ∑ i ∈ Finset.range A, u i
    set V : ℝ := ∑ j ∈ Finset.range B, v j
    have hU_nn : 0 ≤ U := Finset.sum_nonneg fun i hi ↦ hu_nn i (Finset.mem_range.1 hi)
    have hV_nn : 0 ≤ V := Finset.sum_nonneg fun j hj ↦ hv_nn j (Finset.mem_range.1 hj)
    rcases eq_or_lt_of_le (mul_nonneg hU_nn hV_nn) with hUV0 | hUV_pos
    · obtain ⟨q, hq_path, _⟩ := ih (A - 1 + B) (by omega) (A - 1) B rfl (by omega) hB
        (le_trans (Nat.mul_le_mul_right B (by omega)) hAB) (fun i ↦ u (i + 1)) v
        (fun i hi ↦ hu_nn (i + 1) (by omega)) hv_nn
        (fun i₁ i₂ h12 hi₂ ↦ hu_anti _ _ (by omega) (by omega)) hv_anti
      let p := prependRightStep q
      have hp : IsRectPath A B p := isRectPath_prependRightStep hA2 hB hq_path
      refine ⟨p, hp, ?_⟩
      rw [← hUV0, Real.zero_rpow htau_pos.ne']
      exact Finset.sum_nonneg fun n hn ↦ Real.rpow_nonneg (mul_nonneg
        (hu_nn _ (hp.2.2 n (Finset.mem_range.1 hn)).1)
        (hv_nn _ (hp.2.2 n (Finset.mem_range.1 hn)).2)) _
    · have hU_pos : 0 < U := by nlinarith
      have hV_pos : 0 < V := by nlinarith
      let u' : ℕ → ℝ := fun i ↦ u i / U
      let v' : ℕ → ℝ := fun j ↦ v j / V
      have hu'_nn : ∀ i < A, 0 ≤ u' i := fun i hi ↦ div_nonneg (hu_nn i hi) hU_pos.le
      have hv'_nn : ∀ j < B, 0 ≤ v' j := fun j hj ↦ div_nonneg (hv_nn j hj) hV_pos.le
      have hu'_anti : ∀ i₁ i₂, i₁ ≤ i₂ → i₂ < A → u' i₂ ≤ u' i₁ :=
        fun i₁ i₂ h12 hi₂ ↦ div_le_div_of_nonneg_right (hu_anti i₁ i₂ h12 hi₂) hU_pos.le
      have hv'_anti : ∀ j₁ j₂, j₁ ≤ j₂ → j₂ < B → v' j₂ ≤ v' j₁ :=
        fun j₁ j₂ h12 hj₂ ↦ div_le_div_of_nonneg_right (hv_anti j₁ j₂ h12 hj₂) hV_pos.le
      have hsum_u' : ∑ i ∈ Finset.range A, u' i = 1 := by
        simp only [u', div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ hU_pos.ne'
      have hsum_v' : ∑ j ∈ Finset.range B, v' j = 1 := by
        simp only [v', div_eq_mul_inv, ← Finset.sum_mul]
        exact mul_inv_cancel₀ hV_pos.ne'
      obtain ⟨p, hp, hp_sum⟩ := rect_ur_path_unit_step hM hA2 hB2 hAB hu'_nn hv'_nn
        hu'_anti hv'_anti hsum_u' hsum_v'
        (ih (A - 1 + B) (by omega) (A - 1) B rfl (by omega) hB
          (le_trans (Nat.mul_le_mul_right B (by omega)) hAB) (fun i ↦ u' (i + 1)) v'
          (fun i hi ↦ hu'_nn (i + 1) (by omega)) hv'_nn
          (fun i₁ i₂ h12 hi₂ ↦ hu'_anti _ _ (by omega) (by omega)) hv'_anti)
        (ih (A + (B - 1)) (by omega) A (B - 1) rfl hA (by omega)
          (le_trans (Nat.mul_le_mul_left A (by omega)) hAB) u' (fun j ↦ v' (j + 1))
          hu'_nn (fun j hj ↦ hv'_nn (j + 1) (by omega))
          hu'_anti (fun j₁ j₂ h12 hj₂ ↦ hv'_anti _ _ (by omega) (by omega)))
      refine ⟨p, hp, ?_⟩
      have hmul := mul_le_mul_of_nonneg_right hp_sum (Real.rpow_nonneg hUV_pos.le tau)
      rw [one_mul, Finset.sum_mul (s := Finset.range (A + B - 1))] at hmul
      refine hmul.trans_eq (Finset.sum_congr rfl fun n hn ↦ ?_)
      have hpn := hp.2.2 n (Finset.mem_range.1 hn)
      rw [← Real.mul_rpow (mul_nonneg (hu'_nn _ hpn.1) (hv'_nn _ hpn.2)) hUV_pos.le]
      congr 1
      dsimp [u', v']
      field_simp [hU_pos.ne', hV_pos.ne']

/-- Rectangular up-right lattice path of length `S = K + L - 1` across `Fin K × Fin L`, starting
at `(0, 0)` and advancing one coordinate by `1` at each step. -/
def IsRectURPath {K L S : ℕ} (p : Fin S → Fin K × Fin L) : Prop :=
  0 < K ∧ 0 < L ∧ S = K + L - 1 ∧
    (∀ n : Fin S, n.val = 0 → (p n).1.val = 0 ∧ (p n).2.val = 0) ∧
    ∀ n₁ n₂ : Fin S, n₂.val = n₁.val + 1 →
      ((p n₂).1.val = (p n₁).1.val + 1 ∧ (p n₂).2 = (p n₁).2) ∨
        ((p n₂).1 = (p n₁).1 ∧ (p n₂).2.val = (p n₁).2.val + 1)

/-- Definitional unfolding of `IsRectURPath`. -/
lemma isRectURPath_def {K L S : ℕ} (p : Fin S → Fin K × Fin L) :
    IsRectURPath p =
      (0 < K ∧ 0 < L ∧ S = K + L - 1 ∧
        (∀ n : Fin S, n.val = 0 → (p n).1.val = 0 ∧ (p n).2.val = 0) ∧
        ∀ n₁ n₂ : Fin S, n₂.val = n₁.val + 1 →
          ((p n₂).1.val = (p n₁).1.val + 1 ∧ (p n₂).2 = (p n₁).2) ∨
            ((p n₂).1 = (p n₁).1 ∧ (p n₂).2.val = (p n₁).2.val + 1)) :=
  rfl

/-- Rectangular ordered UR-path power inequality: for `2 ≤ M`, `1 ≤ K`, `1 ≤ L` with
`K * L ≤ M ^ 2`, and nonincreasing nonnegative sequences `u : Fin K → ℝ`, `v : Fin L → ℝ`, some
rectangular UR-path `p` across `Fin K × Fin L` satisfies
`((∑ u_i) * (∑ v_j)) ^ τ_M ≤ ∑_n (u_{i_n} * v_{j_n}) ^ τ_M`. -/
theorem rect_ur_path_power_ineq_fin {M K L : ℕ} (hM : 2 ≤ M) (hK : 1 ≤ K) (hL : 1 ≤ L)
    (hKL : K * L ≤ M ^ 2) {u : Fin K → ℝ} {v : Fin L → ℝ}
    (hu_nn : ∀ i, 0 ≤ u i) (hv_nn : ∀ j, 0 ≤ v j)
    (hu_anti : Antitone u) (hv_anti : Antitone v) :
    ∃ p : Fin (K + L - 1) → Fin K × Fin L,
      IsRectURPath p ∧
      ((∑ i : Fin K, u i) * (∑ j : Fin L, v j)) ^ gridSumsetExp M ≤
        ∑ n : Fin (K + L - 1), (u (p n).1 * v (p n).2) ^ gridSumsetExp M := by
  let uN : ℕ → ℝ := fun i ↦ if hi : i < K then u ⟨i, hi⟩ else 0
  let vN : ℕ → ℝ := fun j ↦ if hj : j < L then v ⟨j, hj⟩ else 0
  obtain ⟨q, hq_path, hq_sum⟩ := rect_ur_path_power_ineq hM (K + L) K L rfl hK hL hKL uN vN
    (fun i hi ↦ by simp only [uN, hi, ↓reduceDIte]; exact hu_nn _)
    (fun j hj ↦ by simp only [vN, hj, ↓reduceDIte]; exact hv_nn _)
    (fun i₁ i₂ h12 hi₂ ↦ by
      have hi₁ : i₁ < K := lt_of_le_of_lt h12 hi₂
      simp only [uN, hi₁, hi₂, ↓reduceDIte]; exact hu_anti h12)
    (fun j₁ j₂ h12 hj₂ ↦ by
      have hj₁ : j₁ < L := lt_of_le_of_lt h12 hj₂
      simp only [vN, hj₁, hj₂, ↓reduceDIte]; exact hv_anti h12)
  let p : Fin (K + L - 1) → Fin K × Fin L := fun n ↦
    have hn := hq_path.2.2 n.val n.isLt
    (⟨(q n.val).1, hn.1⟩, ⟨(q n.val).2, hn.2⟩)
  refine ⟨p, ⟨by omega, by omega, rfl, fun n hn0 ↦ by simp [p, hn0, hq_path.1], ?_⟩, ?_⟩
  · intro n₁ n₂ hn12
    rcases hq_path.2.1 n₁.val (by omega) with hstep | hstep
    · left; exact ⟨by simp [p, hn12, hstep], by ext; simp [p, hn12, hstep]⟩
    · right; exact ⟨by ext; simp [p, hn12, hstep], by simp [p, hn12, hstep]⟩
  · have hsumU : ∑ i ∈ Finset.range K, uN i = ∑ i : Fin K, u i := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [uN, i.isLt]
    have hsumV : ∑ j ∈ Finset.range L, vN j = ∑ j : Fin L, v j := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [vN, j.isLt]
    rw [hsumU, hsumV, ← Fin.sum_univ_eq_sum_range] at hq_sum
    refine hq_sum.trans_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
    have hn := hq_path.2.2 n.val n.isLt
    simp [p, uN, vN, hn.1, hn.2]

/-- Ordered UR-path power inequality: for `2 ≤ M` and nonincreasing nonnegative sequences
`u, v : Fin M → ℝ`, some UR-path `p` across `Fin M × Fin M` satisfies
`((∑ u_i) * (∑ v_j)) ^ τ_M ≤ ∑_n (u_{i_n} * v_{j_n}) ^ τ_M`. -/
theorem ur_path_power_ineq {M : ℕ} (hM : 2 ≤ M) {u v : Fin M → ℝ}
    (hu_nn : ∀ i, 0 ≤ u i) (hv_nn : ∀ j, 0 ≤ v j)
    (hu_anti : Antitone u) (hv_anti : Antitone v) :
    ∃ p : Fin (2 * M - 1) → Fin M × Fin M,
      IsURPath p ∧
      ((∑ i : Fin M, u i) * (∑ j : Fin M, v j)) ^ gridSumsetExp M ≤
        ∑ n : Fin (2 * M - 1), (u (p n).1 * v (p n).2) ^ gridSumsetExp M := by
  let uN : ℕ → ℝ := fun i ↦ if hi : i < M then u ⟨i, hi⟩ else 0
  let vN : ℕ → ℝ := fun j ↦ if hj : j < M then v ⟨j, hj⟩ else 0
  obtain ⟨q, hq_path, hq_sum⟩ := rect_ur_path_power_ineq hM (M + M) M M rfl (by omega) (by omega)
    (by ring_nf; exact le_rfl) uN vN
    (fun i hi ↦ by simp only [uN, hi, ↓reduceDIte]; exact hu_nn _)
    (fun j hj ↦ by simp only [vN, hj, ↓reduceDIte]; exact hv_nn _)
    (fun i₁ i₂ h12 hi₂ ↦ by
      have hi₁ : i₁ < M := lt_of_le_of_lt h12 hi₂
      simp only [uN, hi₁, hi₂, ↓reduceDIte]
      exact hu_anti h12)
    (fun j₁ j₂ h12 hj₂ ↦ by
      have hj₁ : j₁ < M := lt_of_le_of_lt h12 hj₂
      simp only [vN, hj₁, hj₂, ↓reduceDIte]
      exact hv_anti h12)
  have hlen : M + M - 1 = 2 * M - 1 := by omega
  let p : Fin (2 * M - 1) → Fin M × Fin M := fun n ↦
    have hn := hq_path.2.2 n.val (by omega)
    (⟨(q n.val).1, hn.1⟩, ⟨(q n.val).2, hn.2⟩)
  refine ⟨p, ⟨by omega, rfl, ?_, ?_⟩, ?_⟩
  · intro n hn0
    simp only [p, hn0, hq_path.1, and_self]
  · intro n₁ n₂ hn12
    rcases hq_path.2.1 n₁.val (by omega) with hstep | hstep
    · left
      refine ⟨?_, ?_⟩
      · simp only [p, hn12, hstep]
      · ext; simp only [p, hn12, hstep]
    · right
      refine ⟨?_, ?_⟩
      · ext; simp only [p, hn12, hstep]
      · simp only [p, hn12, hstep]
  · have hsumU : ∑ i ∈ Finset.range M, uN i = ∑ i : Fin M, u i := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [uN, i.isLt]
    have hsumV : ∑ j ∈ Finset.range M, vN j = ∑ j : Fin M, v j := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [vN, j.isLt]
    rw [hsumU, hsumV, hlen, ← Fin.sum_univ_eq_sum_range] at hq_sum
    refine hq_sum.trans_eq (Finset.sum_congr rfl fun n _ ↦ ?_)
    have hn := hq_path.2.2 n.val (by omega)
    simp [p, uN, vN, hn.1, hn.2]

private lemma card_add_nat_ge {A B : Finset ℕ} (hA : A.Nonempty) (hB : B.Nonempty) :
    A.card + B.card - 1 ≤ (A + B).card := by
  let a_max := A.max' hA
  let b_min := B.min' hB
  let S₁ : Finset ℕ := A.image (· + b_min)
  let S₂ : Finset ℕ := (B.erase b_min).image (a_max + ·)
  have hS₁_sub : S₁ ⊆ A + B := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨a, ha, rfl⟩
    exact Finset.add_mem_add ha (Finset.min'_mem B hB)
  have hS₂_sub : S₂ ⊆ A + B := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨b, hb, rfl⟩
    exact Finset.add_mem_add (Finset.max'_mem A hA) (Finset.mem_of_mem_erase hb)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.1 hx₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.1 hx₂ with ⟨b, hb, heq⟩
    have ha_le : a ≤ a_max := Finset.le_max' A a ha
    have hb_gt : b_min < b := lt_of_le_of_ne (Finset.min'_le B b (Finset.mem_of_mem_erase hb))
      (Finset.ne_of_mem_erase hb).symm
    omega
  have hS₁_card : S₁.card = A.card :=
    Finset.card_image_of_injective _ (add_left_injective b_min)
  have hS₂_card : S₂.card = B.card - 1 := by
    rw [Finset.card_image_of_injective _ (add_right_injective a_max),
      Finset.card_erase_of_mem (Finset.min'_mem B hB)]
  have hunion : (S₁ ∪ S₂).card ≤ (A + B).card :=
    Finset.card_le_card (Finset.union_subset hS₁_sub hS₂_sub)
  rw [Finset.card_union_of_disjoint hdisj, hS₁_card, hS₂_card] at hunion
  have hB_pos : 1 ≤ B.card := hB.card_pos
  omega

private lemma exists_inj_of_card_ge :
    ∀ {N : ℕ} {α : Type*} (S : Fin N → Finset α),
      (∀ k : Fin N, k.val + 1 ≤ (S k).card) →
      ∃ psi : Fin N → α, Function.Injective psi ∧ ∀ k : Fin N, psi k ∈ S k
  | 0, _, _, _ => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | N + 1, α, S, hS => by
      classical
      obtain ⟨psi0, hpsi0_inj, hpsi0_mem⟩ :=
        exists_inj_of_card_ge (fun k : Fin N ↦ S k.castSucc) (fun k ↦ hS k.castSucc)
      have hcard_img : (Finset.univ.image psi0).card = N := by
        rw [Finset.card_image_of_injective _ hpsi0_inj, Finset.card_fin]
      have hcard_last : N + 1 ≤ (S (Fin.last N)).card := hS (Fin.last N)
      have hsdiff_pos : 0 < (S (Fin.last N) \ Finset.univ.image psi0).card := by
        have hle := Finset.card_sdiff_add_card_inter (S (Fin.last N)) (Finset.univ.image psi0)
        have hinter : (S (Fin.last N) ∩ Finset.univ.image psi0).card ≤
            (Finset.univ.image psi0).card := Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨y, hy⟩ := Finset.card_pos.1 hsdiff_pos
      rcases Finset.mem_sdiff.1 hy with ⟨hy_S, hy_not_img⟩
      refine ⟨Fin.snoc psi0 y, ?_, ?_⟩
      · intro i j hij
        rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
        · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
          · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
            exact congr_arg Fin.castSucc (hpsi0_inj hij)
          · exfalso
            rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
            exact hy_not_img (Finset.mem_image.2 ⟨i', Finset.mem_univ _, hij⟩)
        · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
          · exfalso
            rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
            exact hy_not_img (Finset.mem_image.2 ⟨j', Finset.mem_univ _, hij.symm⟩)
          · rfl
      · intro k
        rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
        · simpa using hpsi0_mem k'
        · simpa using hy_S

private lemma urPath_props {M K : ℕ} {p : Fin K → Fin M × Fin M} (hp : IsURPath p) :
    (∀ m : Fin K, (p m).1.val + (p m).2.val = m.val) ∧
    (∀ r m : Fin K, r ≤ m → (p r).1 ≤ (p m).1 ∧ (p r).2 ≤ (p m).2) ∧
    (∀ m : Fin K,
      ((Finset.univ.filter fun r : Fin K ↦ r ≤ m).image fun r ↦ (p r).1) =
        Finset.univ.filter fun i : Fin M ↦ i ≤ (p m).1) ∧
    (∀ m : Fin K,
      ((Finset.univ.filter fun r : Fin K ↦ r ≤ m).image fun r ↦ (p r).2) =
        Finset.univ.filter fun j : Fin M ↦ j ≤ (p m).2) := by
  rcases hp with ⟨hM_pos, hK_eq, hp0, hstep⟩
  have hsum_step : ∀ k (hk : k < K),
      (p ⟨k, hk⟩).1.val + (p ⟨k, hk⟩).2.val = k := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0 := hp0 ⟨0, hk⟩ rfl
      omega
    | succ k ih =>
      intro hk
      have hk0 : k < K := by omega
      have ihk := ih hk0
      rcases hstep ⟨k, hk0⟩ ⟨k + 1, hk⟩ rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h2v : (p ⟨k + 1, hk⟩).2.val = (p ⟨k, hk0⟩).2.val := congr_arg Fin.val h2
        omega
      · have h1v : (p ⟨k + 1, hk⟩).1.val = (p ⟨k, hk0⟩).1.val := congr_arg Fin.val h1
        omega
  have hmono_nat : ∀ a b (hb : b < K) (hab : a ≤ b),
      (p ⟨a, lt_of_le_of_lt hab hb⟩).1 ≤ (p ⟨b, hb⟩).1 ∧
      (p ⟨a, lt_of_le_of_lt hab hb⟩).2 ≤ (p ⟨b, hb⟩).2 := by
    intro a b hb hab
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0
      exact ⟨le_rfl, le_rfl⟩
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact ⟨le_rfl, le_rfl⟩
      · have hb0 : b < K := by omega
        have hab' : a ≤ b := by omega
        obtain ⟨ih1, ih2⟩ := ih hb0 hab'
        rcases hstep ⟨b, hb0⟩ ⟨b + 1, hb⟩ rfl with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
        · exact ⟨ih1.trans (Fin.le_def.2 (by omega)), ih2.trans (hs2 ▸ le_rfl)⟩
        · exact ⟨ih1.trans (hs1 ▸ le_rfl), ih2.trans (Fin.le_def.2 (by omega))⟩
  have hmono : ∀ r m : Fin K, r ≤ m → (p r).1 ≤ (p m).1 ∧ (p r).2 ≤ (p m).2 :=
    fun r m hrm ↦ hmono_nat r.val m.val m.isLt hrm
  have hcov1 : ∀ k (hk : k < K) (i : Fin M), i ≤ (p ⟨k, hk⟩).1 →
      ∃ r : Fin K, r ≤ ⟨k, hk⟩ ∧ (p r).1 = i := by
    intro k
    induction k with
    | zero =>
      intro hk i hi
      have h0 := (hp0 ⟨0, hk⟩ rfl).1
      refine ⟨⟨0, hk⟩, le_rfl, Fin.ext ?_⟩
      have : i.val ≤ (p ⟨0, hk⟩).1.val := hi
      omega
    | succ k ih =>
      intro hk i hi
      have hk0 : k < K := by omega
      rcases hstep ⟨k, hk0⟩ ⟨k + 1, hk⟩ rfl with ⟨hs1, _⟩ | ⟨hs1, _⟩
      · rcases eq_or_lt_of_le (show i.val ≤ (p ⟨k + 1, hk⟩).1.val from hi) with heq | hlt
        · exact ⟨⟨k + 1, hk⟩, le_rfl, Fin.ext heq.symm⟩
        · obtain ⟨r, hr_le, hr_eq⟩ := ih hk0 i (Fin.le_def.2 (by omega))
          exact ⟨r, hr_le.trans (Fin.le_def.2 (Nat.le_succ k)), hr_eq⟩
      · obtain ⟨r, hr_le, hr_eq⟩ := ih hk0 i (hs1 ▸ hi)
        exact ⟨r, hr_le.trans (Fin.le_def.2 (Nat.le_succ k)), hr_eq⟩
  have hcov2 : ∀ k (hk : k < K) (j : Fin M), j ≤ (p ⟨k, hk⟩).2 →
      ∃ r : Fin K, r ≤ ⟨k, hk⟩ ∧ (p r).2 = j := by
    intro k
    induction k with
    | zero =>
      intro hk j hj
      have h0 := (hp0 ⟨0, hk⟩ rfl).2
      refine ⟨⟨0, hk⟩, le_rfl, Fin.ext ?_⟩
      have : j.val ≤ (p ⟨0, hk⟩).2.val := hj
      omega
    | succ k ih =>
      intro hk j hj
      have hk0 : k < K := by omega
      rcases hstep ⟨k, hk0⟩ ⟨k + 1, hk⟩ rfl with ⟨_, hs2⟩ | ⟨_, hs2⟩
      · obtain ⟨r, hr_le, hr_eq⟩ := ih hk0 j (hs2 ▸ hj)
        exact ⟨r, hr_le.trans (Fin.le_def.2 (Nat.le_succ k)), hr_eq⟩
      · rcases eq_or_lt_of_le (show j.val ≤ (p ⟨k + 1, hk⟩).2.val from hj) with heq | hlt
        · exact ⟨⟨k + 1, hk⟩, le_rfl, Fin.ext heq.symm⟩
        · obtain ⟨r, hr_le, hr_eq⟩ := ih hk0 j (Fin.le_def.2 (by omega))
          exact ⟨r, hr_le.trans (Fin.le_def.2 (Nat.le_succ k)), hr_eq⟩
  refine ⟨fun m ↦ hsum_step m.val m.isLt, hmono, fun m ↦ ?_, fun m ↦ ?_⟩
  · ext i
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨r, hrm, hri⟩ ↦ hri ▸ (hmono r m hrm).1, hcov1 m.val m.isLt i⟩
  · ext j
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨r, hrm, hrj⟩ ↦ hrj ▸ (hmono r m hrm).2, hcov2 m.val m.isLt j⟩

/-- Upper-envelope max-convolution power inequality: if `2 ≤ M`, `U, V : Fin M → ℝ` are
nonnegative, and `W : Fin (2 * M - 1) → ℝ` majorizes `(U i * V j) ^ τ_M` along every diagonal
`i + j = μ`, then `((∑ U_i) * (∑ V_j)) ^ τ_M ≤ ∑ W_μ`. -/
theorem max_conv_upper_power_ineq {M : ℕ} (hM : 2 ≤ M) {U V : Fin M → ℝ}
    (hU : ∀ i, 0 ≤ U i) (hV : ∀ j, 0 ≤ V j) {W : Fin (2 * M - 1) → ℝ}
    (hW : ∀ (i j : Fin M) (μ : Fin (2 * M - 1)),
      i.val + j.val = μ.val → (U i * V j) ^ gridSumsetExp M ≤ W μ) :
    ((∑ i : Fin M, U i) * (∑ j : Fin M, V j)) ^ gridSumsetExp M ≤
      ∑ μ : Fin (2 * M - 1), W μ := by
  set tau : ℝ := gridSumsetExp M
  have htau_pos : 0 < tau := by linarith [(gridSumsetExp_mem_Ioo hM).1]
  let pi : Equiv.Perm (Fin M) := Fin.revPerm.trans (Tuple.sort U)
  let sigma : Equiv.Perm (Fin M) := Fin.revPerm.trans (Tuple.sort V)
  let u : Fin M → ℝ := U ∘ pi
  let v : Fin M → ℝ := V ∘ sigma
  have hu_anti : Antitone u :=
    (Tuple.monotone_sort U).comp_antitone fun a b hab ↦ Fin.rev_le_rev.2 hab
  have hv_anti : Antitone v :=
    (Tuple.monotone_sort V).comp_antitone fun a b hab ↦ Fin.rev_le_rev.2 hab
  obtain ⟨p, hp, hp_sum⟩ := ur_path_power_ineq hM (fun i ↦ hU (pi i)) (fun j ↦ hV (sigma j))
    hu_anti hv_anti
  obtain ⟨hp_val_sum, hp_mono, hp_img1, hp_img2⟩ := urPath_props hp
  let A_set : Fin (2 * M - 1) → Finset ℕ := fun m ↦
    ((Finset.univ.filter fun r : Fin (2 * M - 1) ↦ r ≤ m).image fun r ↦ (p r).1).image
      (Fin.val ∘ pi)
  let B_set : Fin (2 * M - 1) → Finset ℕ := fun m ↦
    ((Finset.univ.filter fun r : Fin (2 * M - 1) ↦ r ≤ m).image fun r ↦ (p r).2).image
      (Fin.val ∘ sigma)
  let S_chain : Fin (2 * M - 1) → Finset (Fin (2 * M - 1)) := fun m ↦
    Finset.univ.filter fun μ : Fin (2 * M - 1) ↦ μ.val ∈ A_set m + B_set m
  have hcard_Iic : ∀ x : Fin M, (Finset.univ.filter fun y : Fin M ↦ y ≤ x).card = x.val + 1 := by
    intro x
    have hbij : ((Finset.univ.filter fun y : Fin M ↦ y ≤ x).image Fin.val) =
        Finset.range (x.val + 1) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      refine ⟨fun ⟨y, hy, hyk⟩ ↦ by subst hyk; exact Nat.lt_succ_of_le hy, fun hk ↦ ?_⟩
      have hx_lt : x.val < M := x.isLt
      exact ⟨⟨k, by omega⟩, Fin.le_def.2 (Nat.le_of_lt_succ hk), rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
  have hS_card : ∀ m : Fin (2 * M - 1), m.val + 1 ≤ (S_chain m).card := by
    intro m
    have hA_card : (A_set m).card = (p m).1.val + 1 := by
      dsimp [A_set]
      rw [Finset.card_image_of_injective _ (Fin.val_injective.comp pi.injective), hp_img1 m,
        hcard_Iic]
    have hB_card : (B_set m).card = (p m).2.val + 1 := by
      dsimp [B_set]
      rw [Finset.card_image_of_injective _ (Fin.val_injective.comp sigma.injective), hp_img2 m,
        hcard_Iic]
    have hA_ne : (A_set m).Nonempty := Finset.card_pos.1 (by omega)
    have hB_ne : (B_set m).Nonempty := Finset.card_pos.1 (by omega)
    have hAB_card : m.val + 1 ≤ (A_set m + B_set m).card := by
      have := card_add_nat_ge hA_ne hB_ne
      have hpm := hp_val_sum m
      omega
    have himg_eq : (S_chain m).image Fin.val = A_set m + B_set m := by
      ext k
      simp only [S_chain, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨μ, hμ, hμk⟩ ↦ hμk ▸ hμ, fun hk ↦ ?_⟩
      rcases Finset.mem_add.1 hk with ⟨a, ha, b, hb, rfl⟩
      rcases Finset.mem_image.1 ha with ⟨i, _, rfl⟩
      rcases Finset.mem_image.1 hb with ⟨j, _, rfl⟩
      have hi_lt : (pi i).val < M := (pi i).isLt
      have hj_lt : (sigma j).val < M := (sigma j).isLt
      exact ⟨⟨(pi i).val + (sigma j).val, by omega⟩, hk, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg_eq]
    exact hAB_card
  obtain ⟨psi, hpsi_inj, hpsi_mem⟩ := exists_inj_of_card_ge S_chain hS_card
  have hterm_le : ∀ m : Fin (2 * M - 1), (u (p m).1 * v (p m).2) ^ tau ≤ W (psi m) := by
    intro m
    have hm_in : (psi m).val ∈ A_set m + B_set m := (Finset.mem_filter.1 (hpsi_mem m)).2
    rcases Finset.mem_add.1 hm_in with ⟨a, ha, b, hb, hab⟩
    rcases Finset.mem_image.1 ha with ⟨i0, hi0, rfl⟩
    rcases Finset.mem_image.1 hi0 with ⟨r1, hr1, rfl⟩
    rcases Finset.mem_image.1 hb with ⟨j0, hj0, rfl⟩
    rcases Finset.mem_image.1 hj0 with ⟨r2, hr2, rfl⟩
    have hr1_le : r1 ≤ m := (Finset.mem_filter.1 hr1).2
    have hr2_le : r2 ≤ m := (Finset.mem_filter.1 hr2).2
    have hu_le : u (p m).1 ≤ U (pi (p r1).1) := hu_anti (hp_mono r1 m hr1_le).1
    have hv_le : v (p m).2 ≤ V (sigma (p r2).2) := hv_anti (hp_mono r2 m hr2_le).2
    have hmul_le : u (p m).1 * v (p m).2 ≤ U (pi (p r1).1) * V (sigma (p r2).2) :=
      mul_le_mul hu_le hv_le (hV _) (hU _)
    exact (Real.rpow_le_rpow (mul_nonneg (hU _) (hV _)) hmul_le htau_pos.le).trans
      (hW (pi (p r1).1) (sigma (p r2).2) (psi m) hab)
  have hpsi_bij : Function.Bijective psi := Finite.injective_iff_bijective.1 hpsi_inj
  calc ((∑ i : Fin M, U i) * (∑ j : Fin M, V j)) ^ tau
      = ((∑ i : Fin M, u i) * (∑ j : Fin M, v j)) ^ tau := by
          dsimp [u, v]
          rw [Equiv.sum_comp pi U, Equiv.sum_comp sigma V]
    _ ≤ ∑ m : Fin (2 * M - 1), (u (p m).1 * v (p m).2) ^ tau := hp_sum
    _ ≤ ∑ m : Fin (2 * M - 1), W (psi m) := Finset.sum_le_sum fun m _ ↦ hterm_le m
    _ = ∑ μ : Fin (2 * M - 1), W μ := Equiv.sum_comp (Equiv.ofBijective psi hpsi_bij) W

/-- Every anti-diagonal slice `{(i, j) ∈ Fin M × Fin M | i + j = μ}` is nonempty when `1 ≤ M`. -/
lemma diagSlice_nonempty {M : ℕ} (hM : 1 ≤ M) (μ : Fin (2 * M - 1)) :
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin M × Fin M ↦
      p.1.val + p.2.val = μ.val).Nonempty := by
  by_cases hlt : μ.val < M
  · refine ⟨(⟨μ.val, hlt⟩, ⟨0, hM⟩), Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨Finset.mem_univ _, Finset.mem_univ _⟩, by simp⟩⟩
  · refine ⟨(⟨M - 1, by omega⟩, ⟨μ.val - (M - 1), by omega⟩),
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩⟩
    dsimp
    omega

/-- Unordered diagonal-slice `sup'` max-convolution power inequality: for `2 ≤ M` and nonnegative
`U, V : Fin M → ℝ`, the sum over `μ : Fin (2 * M - 1)` of the diagonal maxima
`max_{i + j = μ} (U_i * V_j) ^ τ_M` is at least `((∑ U_i) * (∑ V_j)) ^ τ_M`. -/
theorem max_conv_power_ineq {M : ℕ} (hM : 2 ≤ M) {U V : Fin M → ℝ}
    (hU : ∀ i, 0 ≤ U i) (hV : ∀ j, 0 ≤ V j) :
    ((∑ i : Fin M, U i) * (∑ j : Fin M, V j)) ^ gridSumsetExp M ≤
      ∑ μ : Fin (2 * M - 1),
        ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin M × Fin M ↦
          p.1.val + p.2.val = μ.val).sup' (diagSlice_nonempty (by omega) μ)
          (fun p ↦ (U p.1 * V p.2) ^ gridSumsetExp M) := by
  refine max_conv_upper_power_ineq hM hU hV fun i j μ hij ↦ ?_
  have hp_mem : (i, j) ∈ (Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin M × Fin M ↦ p.1.val + p.2.val = μ.val) :=
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩
  exact Finset.le_sup' (f := fun p : Fin M × Fin M ↦ (U p.1 * V p.2) ^ gridSumsetExp M) hp_mem

private def consInt {r : ℕ} (c : ℤ) (y : Fin r → ℤ) : Fin (r + 1) → ℤ :=
  Fin.cons c y

private lemma consInt_injective {r : ℕ} (c : ℤ) : Function.Injective (consInt (r := r) c) := by
  intro y₁ y₂ h
  simpa [consInt] using congr_arg Fin.tail h

private noncomputable def gridHeadSlice {r : ℕ} (S : Finset (Fin (r + 1) → ℤ)) (c : ℤ) :
    Finset (Fin r → ℤ) :=
  S.preimage (consInt c) fun _ _ _ _ h ↦ consInt_injective c h

private lemma mem_gridHeadSlice {r : ℕ} {S : Finset (Fin (r + 1) → ℤ)} {c : ℤ}
    {y : Fin r → ℤ} : y ∈ gridHeadSlice S c ↔ consInt c y ∈ S :=
  Finset.mem_preimage

/-- Product-grid sumset power inequality: for `2 ≤ M` and any subsets `A, B ⊆ gridBox M r`,
`(#A * #B) ^ gridSumsetExp M ≤ #(A + B)`. -/
theorem card_add_gridBox_ge {M r : ℕ} (hM : 2 ≤ M) {A B : Finset (Fin r → ℤ)}
    (hA : A ⊆ gridBox M r) (hB : B ⊆ gridBox M r) :
    ((A.card : ℝ) * (B.card : ℝ)) ^ gridSumsetExp M ≤ ((A + B).card : ℝ) := by
  have htau_pos : 0 < gridSumsetExp M := by linarith [(gridSumsetExp_mem_Ioo hM).1]
  induction r with
  | zero =>
    by_cases hAne : A.Nonempty
    · by_cases hBne : B.Nonempty
      · have hcardA : A.card = 1 :=
          Nat.le_antisymm (Finset.card_le_one.2 fun x _ y _ ↦ Subsingleton.elim x y) hAne.card_pos
        have hcardB : B.card = 1 :=
          Nat.le_antisymm (Finset.card_le_one.2 fun x _ y _ ↦ Subsingleton.elim x y) hBne.card_pos
        have hcardAB : (A + B).card = 1 :=
          Nat.le_antisymm (Finset.card_le_one.2 fun x _ y _ ↦ Subsingleton.elim x y)
            (hAne.add hBne).card_pos
        rw [hcardA, hcardB, hcardAB]
        norm_num
      · rw [Finset.not_nonempty_iff_eq_empty.1 hBne]
        simp [Real.zero_rpow htau_pos.ne']
    · rw [Finset.not_nonempty_iff_eq_empty.1 hAne]
      simp [Real.zero_rpow htau_pos.ne']
  | succ r ih =>
    have hslice_sub : ∀ {S : Finset (Fin (r + 1) → ℤ)}, S ⊆ gridBox M (r + 1) →
        ∀ c : ℤ, gridHeadSlice S c ⊆ gridBox M r := by
      intro S hS c y hy
      have hx := hS (mem_gridHeadSlice.1 hy)
      rw [gridBox_def, Fintype.mem_piFinset] at hx ⊢
      intro k
      simpa [consInt] using hx k.succ
    have hcard_sum : ∀ {S : Finset (Fin (r + 1) → ℤ)}, S ⊆ gridBox M (r + 1) →
        S.card = ∑ i : Fin M, (gridHeadSlice S (i.val : ℤ)).card := by
      intro S hS
      let part : Fin M → Finset (Fin (r + 1) → ℤ) :=
        fun i ↦ (gridHeadSlice S (i.val : ℤ)).image (consInt (i.val : ℤ))
      have hdisj : ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint part := by
        intro i _ j _ hij
        simp only [part, Function.onFun, Finset.disjoint_left, Finset.mem_image]
        rintro x ⟨y₁, _, rfl⟩ ⟨y₂, _, heq⟩
        have h0 : (j.val : ℤ) = (i.val : ℤ) := by simpa [consInt] using congr_fun heq 0
        exact hij (Fin.ext (Int.ofNat.inj h0.symm))
      have hunion : Finset.univ.biUnion part = S := by
        ext x
        simp only [part, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          mem_gridHeadSlice]
        refine ⟨fun ⟨i, y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ?_⟩
        have hx0 := (Fintype.mem_piFinset.1 (gridBox_def M (r + 1) ▸ hS hx)) 0
        rw [Finset.mem_Ico] at hx0
        lift x 0 to ℕ using hx0.1 with k hk
        have hk_lt : k < M := by omega
        refine ⟨⟨k, hk_lt⟩, Fin.tail x, ?_, ?_⟩
        · dsimp [consInt]
          rwa [hk, Fin.cons_self_tail]
        · dsimp [consInt]
          rw [hk, Fin.cons_self_tail]
      have hsum_part : ∑ i : Fin M, (part i).card =
          ∑ i : Fin M, (gridHeadSlice S (i.val : ℤ)).card :=
        Finset.sum_congr rfl fun i _ ↦ Finset.card_image_of_injective _ (consInt_injective _)
      calc S.card = (Finset.univ.biUnion part).card := congr_arg Finset.card hunion.symm
        _ = ∑ i : Fin M, (part i).card := Finset.card_biUnion hdisj
        _ = ∑ i : Fin M, (gridHeadSlice S (i.val : ℤ)).card := hsum_part
    let U : Fin M → ℝ := fun i ↦ ((gridHeadSlice A (i.val : ℤ)).card : ℝ)
    let V : Fin M → ℝ := fun j ↦ ((gridHeadSlice B (j.val : ℤ)).card : ℝ)
    let W : Fin (2 * M - 1) → ℝ := fun μ ↦ ((gridHeadSlice (A + B) (μ.val : ℤ)).card : ℝ)
    have hW_bound : ∀ (i j : Fin M) (μ : Fin (2 * M - 1)),
        i.val + j.val = μ.val → (U i * V j) ^ gridSumsetExp M ≤ W μ := by
      intro i j μ hij
      have hih := ih (hslice_sub hA i.val) (hslice_sub hB j.val)
      have hadd_sub : gridHeadSlice A i.val + gridHeadSlice B j.val ⊆
          gridHeadSlice (A + B) μ.val := by
        intro z hz
        rcases Finset.mem_add.1 hz with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
        rw [mem_gridHeadSlice] at hy₁ hy₂ ⊢
        have hcons_add : consInt (μ.val : ℤ) (y₁ + y₂) =
            consInt (i.val : ℤ) y₁ + consInt (j.val : ℤ) y₂ := by
          ext k
          refine Fin.cases ?_ (fun k' ↦ ?_) k
          · simp [consInt, ← hij]
          · simp [consInt]
        rw [hcons_add]
        exact Finset.add_mem_add hy₁ hy₂
      have hcard_le : ((gridHeadSlice A i.val + gridHeadSlice B j.val).card : ℝ) ≤ W μ := by
        dsimp [W]
        exact_mod_cast Finset.card_le_card hadd_sub
      exact hih.trans hcard_le
    have hsum_W : ∑ μ : Fin (2 * M - 1), W μ ≤ ((A + B).card : ℝ) := by
      let partD : Fin (2 * M - 1) → Finset (Fin (r + 1) → ℤ) :=
        fun μ ↦ (gridHeadSlice (A + B) (μ.val : ℤ)).image (consInt (μ.val : ℤ))
      have hdisjD :
          ((Finset.univ : Finset (Fin (2 * M - 1))) : Set (Fin (2 * M - 1))).PairwiseDisjoint
            partD := by
        intro μ₁ _ μ₂ _ hne
        simp only [partD, Function.onFun, Finset.disjoint_left, Finset.mem_image]
        rintro x ⟨y₁, _, rfl⟩ ⟨y₂, _, heq⟩
        have h0 : (μ₂.val : ℤ) = (μ₁.val : ℤ) := by simpa [consInt] using congr_fun heq 0
        exact hne (Fin.ext (Int.ofNat.inj h0.symm))
      have hsubD : Finset.univ.biUnion partD ⊆ A + B := by
        intro x hx
        rcases Finset.mem_biUnion.1 hx with ⟨μ, _, hxμ⟩
        rcases Finset.mem_image.1 hxμ with ⟨y, hy, rfl⟩
        exact mem_gridHeadSlice.1 hy
      have hcardD : ∑ μ : Fin (2 * M - 1), (gridHeadSlice (A + B) (μ.val : ℤ)).card ≤
          (A + B).card := by
        calc ∑ μ : Fin (2 * M - 1), (gridHeadSlice (A + B) (μ.val : ℤ)).card
            = ∑ μ : Fin (2 * M - 1), (partD μ).card :=
                Finset.sum_congr rfl fun μ _ ↦
                  (Finset.card_image_of_injective _ (consInt_injective _)).symm
          _ = (Finset.univ.biUnion partD).card := (Finset.card_biUnion hdisjD).symm
          _ ≤ (A + B).card := Finset.card_le_card hsubD
      dsimp [W]
      exact_mod_cast hcardD
    have hcardA_eq : (A.card : ℝ) = ∑ i : Fin M, U i := by
      rw [hcard_sum hA, Nat.cast_sum]
    have hcardB_eq : (B.card : ℝ) = ∑ j : Fin M, V j := by
      rw [hcard_sum hB, Nat.cast_sum]
    rw [hcardA_eq, hcardB_eq]
    exact (max_conv_upper_power_ineq hM (fun _ ↦ Nat.cast_nonneg _)
      (fun _ ↦ Nat.cast_nonneg _) hW_bound).trans hsum_W

/-- Concrete non-vacuity witness for `gridBox`, `gridSumsetExp`, and `card_add_gridBox_ge` on the
nontrivial carrier `Fin 2 → ℤ` with `M = 2`. -/
theorem gridPowerIneq_witness :
    Nontrivial (Fin 2 → ℤ) ∧
      (gridBox 2 2).card = 4 ∧
      gridSumsetExp 2 ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
      ((16 : ℝ) ^ gridSumsetExp 2 ≤ ((gridBox 2 2 + gridBox 2 2).card : ℝ)) := by
  refine ⟨inferInstance, ?_, gridSumsetExp_mem_Ioo (by decide), ?_⟩
  · rw [card_gridBox]; norm_num
  · have h := card_add_gridBox_ge (by decide : 2 ≤ 2) Finset.Subset.rfl
      (B := gridBox 2 2) Finset.Subset.rfl
    rw [card_gridBox] at h
    norm_num at h
    exact h

end GridPowerInequality

end FlatExponentialSum
