module

public import PaperLib.Analysis.Vilenkin.FejerKernel
public import PaperLib.Analysis.Fourier.Vilenkin.System
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Vilenkin Group Norm, Moduli of Continuity, Lipschitz Classes, and Shift-Integral Estimates

This module develops the Vilenkin group norm `groupNorm` on `Vilenkin.Group m`, $L^p$ and uniform
moduli of continuity `modContLp` and `modContC`, the corresponding Lipschitz classes `IsLipLp` and
`IsLipC`, finite-order Vilenkin polynomials `IsVilenkinPoly`, and the Blahota--Nagy shift-integral
estimate for `∫ u, r_n(u)^q * g(u) * (f(x - u) - f(x)) dμ(u)` when `g` is a Vilenkin polynomial
of order `radix m n`.

## Main declarations

- `Vilenkin.groupNorm`: the Vilenkin ultrametric group norm
  `∑' k, (x k).val / radix m (k + 1)` on `Vilenkin.Group m`, together with summability,
  nonnegativity, cylinder characterizations, and the a.e. strict bound inside `zeroCylinder m n`
  via `Vilenkin.haarMeasure_singleton_eq_zero`.
- `Vilenkin.lpNorm`: the real-valued $L^p$ norm `(eLpNorm f (ENNReal.ofReal p) μ).toReal` on
  `Vilenkin.Group m`, with the Bochner--Minkowski integral inequality `Vilenkin.lpNorm_integral_le`
  proved from `TauCeti.lintegral_Lp_lintegral_le`.
- `Vilenkin.modContLp`, `Vilenkin.modContC`, `Vilenkin.IsLipLp`, `Vilenkin.IsLipC`: $L^p$ and
  continuous moduli of continuity and Lipschitz classes.
- `Vilenkin.IsVilenkinPoly`, `Vilenkin.isVilenkinPoly_dirichletKernel`,
  `Vilenkin.isVilenkinPoly_fejerKernel`: finite-order Vilenkin polynomials and membership of
  Dirichlet and Fej\'er kernels.
- `Vilenkin.lpNorm_integral_rademacher_mul_poly_le`,
  `Vilenkin.norm_integral_rademacher_mul_poly_le`: Blahota--Nagy $L^p$ and uniform shift-integral
  estimates against moduli of continuity.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Vilenkin

open PaperLib.Vilenkin

/-! ### Section 1: Vilenkin group norm and singleton null sets -/

/-- The Vilenkin ultrametric group norm `‖x‖ = ∑' k, (x k).val / M_{k + 1}` on
`Vilenkin.Group m`. -/
noncomputable def groupNorm (m : ℕ → ℕ) (x : Group m) : ℝ :=
  ∑' k : ℕ, ((x k).val : ℝ) / (radix m (k + 1) : ℝ)

/-- Definitional unfolding of `Vilenkin.groupNorm`. -/
theorem groupNorm_def (m : ℕ → ℕ) (x : Group m) :
    groupNorm m x = ∑' k : ℕ, ((x k).val : ℝ) / (radix m (k + 1) : ℝ) := by
  rw [groupNorm]

private lemma term_le_inv_radix_sub {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (x : Group m) (k : ℕ) :
    ((x k).val : ℝ) / (radix m (k + 1) : ℝ) ≤
      (radix m k : ℝ)⁻¹ - (radix m (k + 1) : ℝ)⁻¹ := by
  have hmpos : ∀ j, 0 < m j := fun j ↦ lt_of_lt_of_le (by omega) (hm j)
  have hmk_pos : (0 : ℝ) < m k := Nat.cast_pos.2 (hmpos k)
  have hk1_pos : (0 : ℝ) < radix m (k + 1) := Nat.cast_pos.2 (radix_pos hmpos (k + 1))
  have hval : ((x k).val : ℝ) ≤ (m k : ℝ) - 1 := by
    have : NeZero (m k) := ⟨(hmpos k).ne'⟩
    have hlt : (x k).val + 1 ≤ m k := ZMod.val_lt (x k)
    have : ((x k).val : ℝ) + 1 ≤ (m k : ℝ) := by exact_mod_cast hlt
    linarith
  calc
    ((x k).val : ℝ) / (radix m (k + 1) : ℝ)
        ≤ ((m k : ℝ) - 1) / (radix m (k + 1) : ℝ) :=
      div_le_div_of_nonneg_right hval hk1_pos.le
    _ = (m k : ℝ) / ((m k : ℝ) * (radix m k : ℝ)) - 1 / (radix m (k + 1) : ℝ) := by
      rw [radix_succ, Nat.cast_mul, sub_div]
    _ = (radix m k : ℝ)⁻¹ - (radix m (k + 1) : ℝ)⁻¹ := by
      rw [div_mul_cancel_left₀ hmk_pos.ne', one_div]

/-- Summability of the defining series of `Vilenkin.groupNorm` when `∀ k, 2 ≤ m k`. -/
theorem summable_groupNorm {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (x : Group m) :
    Summable (fun k : ℕ ↦ ((x k).val : ℝ) / (radix m (k + 1) : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    summable_geometric_two
  calc
    ((x k).val : ℝ) / (radix m (k + 1) : ℝ)
        ≤ (radix m k : ℝ)⁻¹ - (radix m (k + 1) : ℝ)⁻¹ := term_le_inv_radix_sub hm x k
    _ ≤ (radix m k : ℝ)⁻¹ := sub_le_self _ (by positivity)
    _ ≤ ((2 : ℝ) ^ k)⁻¹ := by
      gcongr
      exact_mod_cast two_pow_le_radix hm k
    _ = (1 / 2 : ℝ) ^ k := by rw [one_div, inv_pow]

/-- Nonnegativity of `Vilenkin.groupNorm`. -/
theorem groupNorm_nonneg (m : ℕ → ℕ) (x : Group m) : 0 ≤ groupNorm m x := by
  rw [groupNorm_def]
  exact tsum_nonneg fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The group norm of `0 : Group m` is `0`. -/
@[simp]
theorem groupNorm_zero (m : ℕ → ℕ) : groupNorm m 0 = 0 := by
  simp [groupNorm_def]

private lemma sum_Ico_inv_radix_sub {m : ℕ → ℕ} (n N : ℕ) (hn : n ≤ N) :
    ∑ k ∈ Finset.Ico n N, ((radix m k : ℝ)⁻¹ - (radix m (k + 1) : ℝ)⁻¹) =
      (radix m n : ℝ)⁻¹ - (radix m N : ℝ)⁻¹ := by
  induction N, hn using Nat.le_induction with
  | base => simp
  | succ N hle ih =>
    rw [Finset.sum_Ico_succ_top hle, ih]
    ring

/-- If `x ∈ zeroCylinder m n`, then `groupNorm m x ≤ (radix m n : ℝ)⁻¹`. -/
theorem groupNorm_le_inv_radix_of_mem_zeroCylinder {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n : ℕ}
    {x : Group m} (hx : x ∈ zeroCylinder m n) :
    groupNorm m x ≤ (radix m n : ℝ)⁻¹ := by
  rw [groupNorm_def]
  refine (summable_groupNorm hm x).tsum_le_of_sum_range_le fun N ↦ ?_
  rcases le_total N n with hNn | hnN
  · have hzero : ∑ k ∈ Finset.range N, ((x k).val : ℝ) / (radix m (k + 1) : ℝ) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hkn : k < n := lt_of_lt_of_le (Finset.mem_range.1 hk) hNn
        simp [mem_zeroCylinder_iff.1 hx k hkn]
    rw [hzero]
    positivity
  · have hsplit :
        ∑ k ∈ Finset.range N, ((x k).val : ℝ) / (radix m (k + 1) : ℝ) =
          ∑ k ∈ Finset.Ico n N, ((x k).val : ℝ) / (radix m (k + 1) : ℝ) := by
      rw [← Finset.sum_range_add_sum_Ico _ hnN]
      have hpre : ∑ k ∈ Finset.range n, ((x k).val : ℝ) / (radix m (k + 1) : ℝ) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          simp [mem_zeroCylinder_iff.1 hx k (Finset.mem_range.1 hk)]
      rw [hpre, zero_add]
    rw [hsplit]
    calc
      ∑ k ∈ Finset.Ico n N, ((x k).val : ℝ) / (radix m (k + 1) : ℝ)
          ≤ ∑ k ∈ Finset.Ico n N, ((radix m k : ℝ)⁻¹ - (radix m (k + 1) : ℝ)⁻¹) :=
        Finset.sum_le_sum fun k _ ↦ term_le_inv_radix_sub hm x k
      _ = (radix m n : ℝ)⁻¹ - (radix m N : ℝ)⁻¹ := sum_Ico_inv_radix_sub n N hnN
      _ ≤ (radix m n : ℝ)⁻¹ := sub_le_self _ (by positivity)

/-- Upper bound `groupNorm m x ≤ 1` for all `x : Group m` when `∀ k, 2 ≤ m k`. -/
theorem groupNorm_le_one {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (x : Group m) :
    groupNorm m x ≤ 1 := by
  have hx : x ∈ zeroCylinder m 0 := by simp
  simpa using groupNorm_le_inv_radix_of_mem_zeroCylinder hm hx

/-- If `groupNorm m x < (radix m n : ℝ)⁻¹`, then `x ∈ zeroCylinder m n`. -/
theorem mem_zeroCylinder_of_groupNorm_lt {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n : ℕ}
    {x : Group m} (hx : groupNorm m x < (radix m n : ℝ)⁻¹) :
    x ∈ zeroCylinder m n := by
  have hmpos : ∀ j, 0 < m j := fun j ↦ lt_of_lt_of_le (by omega) (hm j)
  refine mem_zeroCylinder_iff.2 fun k hkn ↦ ?_
  have : NeZero (m k) := ⟨(hmpos k).ne'⟩
  by_contra hne
  have hval : 1 ≤ (x k).val := Nat.pos_of_ne_zero fun h0 ↦ by
    apply hne
    rw [← ZMod.natCast_zmod_val (x k), h0, Nat.cast_zero]
  have hterm : (radix m n : ℝ)⁻¹ ≤ ((x k).val : ℝ) / (radix m (k + 1) : ℝ) := by
    have hk1_pos : (0 : ℝ) < radix m (k + 1) := Nat.cast_pos.2 (radix_pos hmpos (k + 1))
    calc
      (radix m n : ℝ)⁻¹ ≤ (radix m (k + 1) : ℝ)⁻¹ :=
        inv_anti₀ hk1_pos (by exact_mod_cast radix_le_radix hmpos hkn)
      _ = 1 / (radix m (k + 1) : ℝ) := (one_div _).symm
      _ ≤ ((x k).val : ℝ) / (radix m (k + 1) : ℝ) := by
        gcongr
        exact_mod_cast hval
  have hle : ((x k).val : ℝ) / (radix m (k + 1) : ℝ) ≤ groupNorm m x := by
    rw [groupNorm_def]
    exact (summable_groupNorm hm x).le_tsum k fun j _ ↦ by positivity
  linarith

/-- If `x` vanishes at every coordinate `k ≠ n`, then `groupNorm m x < (radix m n : ℝ)⁻¹`. -/
theorem groupNorm_lt_inv_radix_of_coord_zero_ne {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n : ℕ}
    {x : Group m} (hx0 : ∀ k ≠ n, x k = 0) :
    groupNorm m x < (radix m n : ℝ)⁻¹ := by
  have hmpos : ∀ j, 0 < m j := fun j ↦ lt_of_lt_of_le (by omega) (hm j)
  have : NeZero (m n) := ⟨(hmpos n).ne'⟩
  have heq : groupNorm m x = ((x n).val : ℝ) / (radix m (n + 1) : ℝ) := by
    rw [groupNorm_def]
    refine tsum_eq_single n fun k hk ↦ ?_
    simp [hx0 k hk]
  rw [heq]
  have hmn_pos : (0 : ℝ) < m n := Nat.cast_pos.2 (hmpos n)
  have hn1_pos : (0 : ℝ) < radix m (n + 1) := Nat.cast_pos.2 (radix_pos hmpos (n + 1))
  have hlt : ((x n).val : ℝ) < (m n : ℝ) := by exact_mod_cast ZMod.val_lt (x n)
  calc
    ((x n).val : ℝ) / (radix m (n + 1) : ℝ)
        < (m n : ℝ) / (radix m (n + 1) : ℝ) := div_lt_div_of_pos_right hlt hn1_pos
    _ = (radix m n : ℝ)⁻¹ := by
      rw [radix_succ, Nat.cast_mul, div_mul_cancel_left₀ hmn_pos.ne']

/-- Every singleton `{y} ⊆ Group m` has `haarMeasure m hm`-measure zero when `∀ k, 2 ≤ m k`. -/
theorem haarMeasure_singleton_eq_zero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (y : Group m) :
    haarMeasure m hm {y} = 0 := by
  have hle : ∀ k : ℕ, haarMeasure m hm {y} ≤ ((2 : ℝ≥0∞)⁻¹) ^ k := fun k ↦ by
    have hsub : ({y} : Set (Group m)) ⊆ cylinder m k y :=
      Set.singleton_subset_iff.2 (mem_cylinder_self m k y)
    calc
      haarMeasure m hm {y} ≤ haarMeasure m hm (cylinder m k y) := measure_mono hsub
      _ = (radix m k : ℝ≥0∞)⁻¹ := haarMeasure_cylinder hm k y
      _ ≤ ((2 ^ k : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.inv_le_inv]
        exact_mod_cast two_pow_le_radix hm k
      _ = ((2 : ℝ≥0∞)⁻¹) ^ k := by
        push_cast
        rw [ENNReal.inv_pow]
  have htend : Filter.Tendsto (fun k : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ k) Filter.atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) bot_le

private lemma val_eq_base_sub_one_of_groupNorm_eq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n : ℕ}
    {x : Group m} (hx : x ∈ zeroCylinder m n) (hnorm : groupNorm m x = (radix m n : ℝ)⁻¹)
    {k₀ : ℕ} (hk₀ : n ≤ k₀) :
    (x k₀).val = m k₀ - 1 := by
  have hmpos : ∀ j, 0 < m j := fun j ↦ lt_of_lt_of_le (by omega) (hm j)
  have : NeZero (m k₀) := ⟨(hmpos k₀).ne'⟩
  have hlt_mk : (x k₀).val < m k₀ := ZMod.val_lt (x k₀)
  by_contra hne
  have hval_le : (x k₀).val + 1 ≤ m k₀ - 1 := by omega
  have hval_real : ((x k₀).val : ℝ) ≤ (m k₀ : ℝ) - 2 := by
    have h2 : 2 ≤ m k₀ := hm k₀
    have : ((x k₀).val : ℝ) + 1 ≤ (m k₀ : ℝ) - 1 := by
      have hcast : ((m k₀ - 1 : ℕ) : ℝ) = (m k₀ : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [← hcast]
      exact_mod_cast hval_le
    linarith
  have hk01_pos : (0 : ℝ) < radix m (k₀ + 1) := Nat.cast_pos.2 (radix_pos hmpos (k₀ + 1))
  have hmk0_pos : (0 : ℝ) < m k₀ := Nat.cast_pos.2 (hmpos k₀)
  have hterm_k0 :
      ((x k₀).val : ℝ) / (radix m (k₀ + 1) : ℝ) ≤
        ((radix m k₀ : ℝ)⁻¹ - (radix m (k₀ + 1) : ℝ)⁻¹) - (radix m (k₀ + 1) : ℝ)⁻¹ := by
    calc
      ((x k₀).val : ℝ) / (radix m (k₀ + 1) : ℝ)
          ≤ ((m k₀ : ℝ) - 2) / (radix m (k₀ + 1) : ℝ) :=
        div_le_div_of_nonneg_right hval_real hk01_pos.le
      _ = ((m k₀ : ℝ) - 1) / (radix m (k₀ + 1) : ℝ) - 1 / (radix m (k₀ + 1) : ℝ) := by ring
      _ = ((radix m k₀ : ℝ)⁻¹ - (radix m (k₀ + 1) : ℝ)⁻¹) - (radix m (k₀ + 1) : ℝ)⁻¹ := by
        rw [radix_succ, Nat.cast_mul, sub_div, div_mul_cancel_left₀ hmk0_pos.ne', one_div]
  have hbound : groupNorm m x ≤ (radix m n : ℝ)⁻¹ - (radix m (k₀ + 1) : ℝ)⁻¹ := by
    rw [groupNorm_def]
    refine (summable_groupNorm hm x).tsum_le_of_sum_range_le fun N ↦ ?_
    rcases le_or_gt N (k₀ + 1) with hNk | hkN
    · rcases le_total N n with hNn | hnN
      · have hzero : ∑ k ∈ Finset.range N, ((x k).val : ℝ) / (radix m (k + 1) : ℝ) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            simp [mem_zeroCylinder_iff.1 hx k (lt_of_lt_of_le (Finset.mem_range.1 hk) hNn)]
        have hn_pos' : (0 : ℝ) < radix m n := Nat.cast_pos.2 (radix_pos hmpos n)
        rw [hzero, sub_nonneg]
        exact inv_anti₀ hn_pos' (by exact_mod_cast radix_le_radix hmpos (by omega))
      · rw [← Finset.sum_range_add_sum_Ico _ hnN]
        have hpre : ∑ k ∈ Finset.range n, ((x k).val : ℝ) / (radix m (k + 1) : ℝ) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            simp [mem_zeroCylinder_iff.1 hx k (Finset.mem_range.1 hk)]
        rw [hpre, zero_add]
        have hle_n :
            ∑ k ∈ Finset.Ico n N, ((x k).val : ℝ) / (radix m (k + 1) : ℝ) ≤
              (radix m n : ℝ)⁻¹ - (radix m N : ℝ)⁻¹ := by
          calc
            ∑ k ∈ Finset.Ico n N, ((x k).val : ℝ) / (radix m (k + 1) : ℝ)
                ≤ ∑ k ∈ Finset.Ico n N, ((radix m k : ℝ)⁻¹ - (radix m (k + 1) : ℝ)⁻¹) :=
              Finset.sum_le_sum fun k _ ↦ term_le_inv_radix_sub hm x k
            _ = (radix m n : ℝ)⁻¹ - (radix m N : ℝ)⁻¹ := sum_Ico_inv_radix_sub n N hnN
        have hN_pos : (0 : ℝ) < radix m N := Nat.cast_pos.2 (radix_pos hmpos N)
        have hinv : (radix m (k₀ + 1) : ℝ)⁻¹ ≤ (radix m N : ℝ)⁻¹ :=
          inv_anti₀ hN_pos (by exact_mod_cast radix_le_radix hmpos hNk)
        linarith
    · have hnN : n ≤ N := le_trans hk₀ (by omega)
      rw [← Finset.sum_range_add_sum_Ico _ hnN]
      have hpre : ∑ k ∈ Finset.range n, ((x k).val : ℝ) / (radix m (k + 1) : ℝ) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          simp [mem_zeroCylinder_iff.1 hx k (Finset.mem_range.1 hk)]
      rw [hpre, zero_add]
      have hk0_mem : k₀ ∈ Finset.Ico n N := Finset.mem_Ico.2 ⟨hk₀, by omega⟩
      have hsum_le :
          ∑ k ∈ Finset.Ico n N, ((x k).val : ℝ) / (radix m (k + 1) : ℝ) ≤
            (∑ k ∈ Finset.Ico n N, ((radix m k : ℝ)⁻¹ - (radix m (k + 1) : ℝ)⁻¹)) -
              (radix m (k₀ + 1) : ℝ)⁻¹ := by
        rw [← Finset.add_sum_erase _ _ hk0_mem, ← Finset.add_sum_erase (Finset.Ico n N)
          (fun k ↦ (radix m k : ℝ)⁻¹ - (radix m (k + 1) : ℝ)⁻¹) hk0_mem]
        have hrest :
            ∑ k ∈ (Finset.Ico n N).erase k₀, ((x k).val : ℝ) / (radix m (k + 1) : ℝ) ≤
              ∑ k ∈ (Finset.Ico n N).erase k₀,
                ((radix m k : ℝ)⁻¹ - (radix m (k + 1) : ℝ)⁻¹) :=
          Finset.sum_le_sum fun k _ ↦ term_le_inv_radix_sub hm x k
        linarith
      rw [sum_Ico_inv_radix_sub n N hnN] at hsum_le
      have hpos_N : (0 : ℝ) ≤ (radix m N : ℝ)⁻¹ := by positivity
      linarith
  have hpos_k01 : (0 : ℝ) < (radix m (k₀ + 1) : ℝ)⁻¹ := inv_pos.2 hk01_pos
  linarith

/-- Almost every element `x ∈ zeroCylinder m n` satisfies both
`groupNorm m x < (radix m n : ℝ)⁻¹` and `groupNorm m (-x) < (radix m n : ℝ)⁻¹`. -/
theorem ae_groupNorm_lt_inv_radix_of_mem_zeroCylinder {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n : ℕ) :
    ∀ᵐ x ∂haarMeasure m hm,
      x ∈ zeroCylinder m n →
        groupNorm m x < (radix m n : ℝ)⁻¹ ∧ groupNorm m (-x) < (radix m n : ℝ)⁻¹ := by
  have hmpos : ∀ j, 0 < m j := fun j ↦ lt_of_lt_of_le (by omega) (hm j)
  let xMax : Group m := fun k ↦ if k < n then 0 else ((m k - 1 : ℕ) : ZMod (m k))
  have huniq : ∀ x : Group m, x ∈ zeroCylinder m n → groupNorm m x = (radix m n : ℝ)⁻¹ → x = xMax :=
    fun x hx hnorm ↦ by
      ext k
      have : NeZero (m k) := ⟨(hmpos k).ne'⟩
      by_cases hk : k < n
      · simp [xMax, hk, mem_zeroCylinder_iff.1 hx k hk]
      · have hkn : n ≤ k := Nat.not_lt.1 hk
        have hval : (x k).val = m k - 1 := val_eq_base_sub_one_of_groupNorm_eq hm hx hnorm hkn
        simp only [xMax, hk, ↓reduceIte]
        rw [← ZMod.natCast_zmod_val (x k), hval]
  have hnull : haarMeasure m hm ({xMax} ∪ {-xMax}) = 0 := by
    refine le_antisymm ?_ bot_le
    calc
      haarMeasure m hm ({xMax} ∪ {-xMax})
          ≤ haarMeasure m hm {xMax} + haarMeasure m hm {-xMax} := measure_union_le _ _
      _ = 0 := by
        rw [haarMeasure_singleton_eq_zero hm xMax, haarMeasure_singleton_eq_zero hm (-xMax),
          add_zero]
  have hset : {x : Group m | ¬(x ≠ xMax ∧ x ≠ -xMax)} = ({xMax} ∪ {-xMax} : Set (Group m)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
    tauto
  have hae : ∀ᵐ x ∂haarMeasure m hm, x ≠ xMax ∧ x ≠ -xMax := ae_iff.2 (by rw [hset]; exact hnull)
  filter_upwards [hae] with x hxnot hx
  refine ⟨?_, ?_⟩
  · have hle := groupNorm_le_inv_radix_of_mem_zeroCylinder hm hx
    exact lt_of_le_of_ne hle fun heq ↦ hxnot.1 (huniq x hx heq)
  · have hneg : -x ∈ zeroCylinder m n := neg_mem_zeroCylinder hx
    have hle := groupNorm_le_inv_radix_of_mem_zeroCylinder hm hneg
    refine lt_of_le_of_ne hle fun heq ↦ hxnot.2 ?_
    exact neg_eq_iff_eq_neg.1 (huniq (-x) hneg heq)

/-! ### Section 2: $L^p$ norms, Bochner--Minkowski inequality, and moduli of continuity -/

/-- The real-valued `L^p(haarMeasure m hm)` norm `(eLpNorm f (ENNReal.ofReal p) μ).toReal`. -/
noncomputable def lpNorm (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ) (f : Group m → ℂ) : ℝ :=
  (eLpNorm f (ENNReal.ofReal p) (haarMeasure m hm)).toReal

/-- Definitional unfolding of `Vilenkin.lpNorm`. -/
theorem lpNorm_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ) (f : Group m → ℂ) :
    lpNorm m hm p f = (eLpNorm f (ENNReal.ofReal p) (haarMeasure m hm)).toReal := by
  rw [lpNorm]

/-- Nonnegativity of `Vilenkin.lpNorm`. -/
theorem lpNorm_nonneg (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ) (f : Group m → ℂ) :
    0 ≤ lpNorm m hm p f := by
  rw [lpNorm_def]
  exact ENNReal.toReal_nonneg

/-- Integral power formula for `Vilenkin.lpNorm` when `1 ≤ p` and `f ∈ L^p`. -/
theorem lpNorm_eq_integral_rpow {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ} (hp : 1 ≤ p)
    {f : Group m → ℂ} (hf : MemLp f (ENNReal.ofReal p) (haarMeasure m hm)) :
    lpNorm m hm p f = (∫ x, ‖f x‖ ^ p ∂haarMeasure m hm) ^ (1 / p) := by
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp
  have hof0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hofTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [lpNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hof0 hofTop hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le, ← ENNReal.toReal_rpow]
  congr 1
  have hint : Integrable (fun x ↦ ‖f x‖ ^ p) (haarMeasure m hm) := by
    have := hf.integrable_norm_rpow hof0 hofTop
    simpa [ENNReal.toReal_ofReal hp0.le] using this
  have hpos_ae : 0 ≤ᵐ[haarMeasure m hm] fun x ↦ ‖f x‖ ^ p :=
    ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg _) p
  have heq :
      ∫⁻ x, ‖f x‖ₑ ^ p ∂haarMeasure m hm =
        ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ p) ∂haarMeasure m hm := by
    refine lintegral_congr fun x ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hint hpos_ae, ENNReal.toReal_ofReal]
  exact integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) p

/-- Triangle inequality for `Vilenkin.lpNorm` when `1 ≤ p` on `L^p`. -/
theorem lpNorm_add_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ} (hp : 1 ≤ p)
    {f g : Group m → ℂ} (hf : MemLp f (ENNReal.ofReal p) (haarMeasure m hm))
    (hg : MemLp g (ENNReal.ofReal p) (haarMeasure m hm)) :
    lpNorm m hm p (f + g) ≤ lpNorm m hm p f + lpNorm m hm p g := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  rw [lpNorm_def, lpNorm_def, lpNorm_def, ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hp1)

/-- Finite-sum triangle inequality for `Vilenkin.lpNorm` when `1 ≤ p` on `L^p`. -/
theorem lpNorm_sum_le {ι : Type*} {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ} (hp : 1 ≤ p)
    (s : Finset ι) {f : ι → Group m → ℂ}
    (hf : ∀ i ∈ s, MemLp (f i) (ENNReal.ofReal p) (haarMeasure m hm)) :
    lpNorm m hm p (fun x ↦ ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, lpNorm m hm p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lpNorm_def]
  | @insert a s ha ih =>
    have hfa : MemLp (f a) (ENNReal.ofReal p) (haarMeasure m hm) :=
      hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, MemLp (f i) (ENNReal.ofReal p) (haarMeasure m hm) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_mem : MemLp (fun x ↦ ∑ i ∈ s, f i x) (ENNReal.ofReal p) (haarMeasure m hm) :=
      memLp_finsetSum s hfs
    have hrew : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x
      simp [Finset.sum_insert ha]
    rw [hrew, Finset.sum_insert ha]
    refine (lpNorm_add_le hm hp hfa hsum_mem).trans ?_
    gcongr
    exact ih hfs

/-- Scalar homogeneity of `Vilenkin.lpNorm`. -/
theorem lpNorm_smul (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ) (c : ℂ) (f : Group m → ℂ) :
    lpNorm m hm p (c • f) = ‖c‖ * lpNorm m hm p f := by
  rw [lpNorm_def, lpNorm_def, eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]

/-- Bochner--Minkowski integral inequality for `Vilenkin.lpNorm` when `1 ≤ p`, proved via
`TauCeti.lintegral_Lp_lintegral_le`. -/
theorem lpNorm_integral_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ} (hp : 1 ≤ p)
    {H : Group m × Group m → ℂ}
    (hH : AEStronglyMeasurable H ((haarMeasure m hm).prod (haarMeasure m hm)))
    (hmem : ∀ᵐ u ∂haarMeasure m hm,
      MemLp (fun x ↦ H (u, x)) (ENNReal.ofReal p) (haarMeasure m hm))
    (hint : Integrable (fun u ↦ lpNorm m hm p (fun x ↦ H (u, x))) (haarMeasure m hm)) :
    lpNorm m hm p (fun x ↦ ∫ u, H (u, x) ∂haarMeasure m hm) ≤
      ∫ u, lpNorm m hm p (fun x ↦ H (u, x)) ∂haarMeasure m hm := by
  let μ := haarMeasure m hm
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp
  have hof0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have hofTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hF_meas : AEMeasurable (Function.uncurry fun x u ↦ ‖H (u, x)‖ₑ) (μ.prod μ) := by
    have hswap : AEStronglyMeasurable (fun z : Group m × Group m ↦ H z.swap) (μ.prod μ) :=
      hH.comp_quasiMeasurePreserving
        (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
    exact hswap.eNorm
  have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := μ) (ν := μ) hF_meas hp
  have heLp_le :
      eLpNorm (fun x ↦ ∫ u, H (u, x) ∂μ) (ENNReal.ofReal p) μ ≤
        ∫⁻ u, eLpNorm (fun x ↦ H (u, x)) (ENNReal.ofReal p) μ ∂μ := by
    have hint_meas : AEStronglyMeasurable (fun x ↦ ∫ u, H (u, x) ∂μ) μ :=
      AEStronglyMeasurable.integral_prod_right'
        (hH.comp_quasiMeasurePreserving
          (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hof0 hofTop hint_meas, ENNReal.toReal_ofReal hp0.le]
    have hpt :
        ∫⁻ x, ‖∫ u, H (u, x) ∂μ‖ₑ ^ p ∂μ ≤
          ∫⁻ x, (∫⁻ u, ‖H (u, x)‖ₑ ∂μ) ^ p ∂μ := by
      refine lintegral_mono fun x ↦ ?_
      exact ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) hp0.le
    calc
      (∫⁻ x, ‖∫ u, H (u, x) ∂μ‖ₑ ^ p ∂μ) ^ (1 / p)
          ≤ (∫⁻ x, (∫⁻ u, ‖H (u, x)‖ₑ ∂μ) ^ p ∂μ) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hpt (by positivity)
      _ ≤ ∫⁻ u, (∫⁻ x, ‖H (u, x)‖ₑ ^ p ∂μ) ^ (1 / p) ∂μ := hmink
      _ = ∫⁻ u, eLpNorm (fun x ↦ H (u, x)) (ENNReal.ofReal p) μ ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hmem] with u hu
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hof0 hofTop hu.aestronglyMeasurable,
          ENNReal.toReal_ofReal hp0.le]
  have hpos_ae : 0 ≤ᵐ[μ] fun u ↦ lpNorm m hm p (fun x ↦ H (u, x)) :=
    ae_of_all _ fun u ↦ lpNorm_nonneg m hm p _
  have hrhs :
      ∫⁻ u, eLpNorm (fun x ↦ H (u, x)) (ENNReal.ofReal p) μ ∂μ =
        ENNReal.ofReal (∫ u, lpNorm m hm p (fun x ↦ H (u, x)) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hpos_ae]
    refine lintegral_congr_ae ?_
    filter_upwards [hmem] with u hu
    rw [lpNorm_def, ENNReal.ofReal_toReal hu.eLpNorm_ne_top]
  rw [hrhs] at heLp_le
  rw [lpNorm_def]
  exact ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun u ↦ lpNorm_nonneg m hm p _) heLp_le

private lemma lpNorm_translate_eq {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ}
    {f : Group m → ℂ} (hf : MemLp f (ENNReal.ofReal p) (haarMeasure m hm)) (t : Group m) :
    lpNorm m hm p (fun x ↦ f (x + t)) = lpNorm m hm p f := by
  let μ := haarMeasure m hm
  have hmp : MeasurePreserving (fun x : Group m ↦ t + x) μ μ :=
    measurePreserving_add_left μ t
  have heq : (fun x : Group m ↦ f (x + t)) = f ∘ (fun x ↦ t + x) := by
    ext x
    rw [Function.comp_apply, add_comm]
  rw [lpNorm_def, lpNorm_def, heq, eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp]

private lemma memLp_translate {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (p : ℝ)
    {f : Group m → ℂ} (hf : MemLp f (ENNReal.ofReal p) (haarMeasure m hm)) (t : Group m) :
    MemLp (fun x ↦ f (x + t)) (ENNReal.ofReal p) (haarMeasure m hm) := by
  have hmp : MeasurePreserving (fun x : Group m ↦ t + x) (haarMeasure m hm) (haarMeasure m hm) :=
    measurePreserving_add_left (haarMeasure m hm) t
  have heq : (fun x : Group m ↦ f (x + t)) = f ∘ (fun x ↦ t + x) := by
    ext x
    rw [Function.comp_apply, add_comm]
  rw [heq]
  exact hf.comp_measurePreserving hmp

/-- The `L^p` modulus of continuity `ω_p(f, δ)` on `Vilenkin.Group m`. -/
noncomputable def modContLp (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ) (f : Group m → ℂ)
    (δ : ℝ) : ℝ :=
  sSup ((fun t : Group m ↦ lpNorm m hm p (fun x ↦ f (x + t) - f x)) '' {t | groupNorm m t < δ})

/-- Definitional unfolding of `Vilenkin.modContLp`. -/
theorem modContLp_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ) (f : Group m → ℂ) (δ : ℝ) :
    modContLp m hm p f δ =
      sSup ((fun t : Group m ↦ lpNorm m hm p (fun x ↦ f (x + t) - f x)) ''
        {t | groupNorm m t < δ}) := by
  rw [modContLp]

/-- Nonnegativity of `Vilenkin.modContLp`. -/
theorem modContLp_nonneg (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (p : ℝ) (f : Group m → ℂ) (δ : ℝ) :
    0 ≤ modContLp m hm p f δ := by
  rw [modContLp_def]
  refine Real.sSup_nonneg ?_
  rintro y ⟨t, _, rfl⟩
  exact lpNorm_nonneg m hm p _

private lemma bddAbove_modContLp {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ} (hp : 1 ≤ p)
    {f : Group m → ℂ} (hf : MemLp f (ENNReal.ofReal p) (haarMeasure m hm)) (δ : ℝ) :
    BddAbove ((fun t : Group m ↦ lpNorm m hm p (fun x ↦ f (x + t) - f x)) ''
      {t | groupNorm m t < δ}) := by
  refine ⟨2 * lpNorm m hm p f, ?_⟩
  rintro y ⟨t, _, rfl⟩
  have hsub : (fun x ↦ f (x + t) - f x) = (fun x ↦ f (x + t)) + (-f) := by
    ext x
    simp [sub_eq_add_neg]
  have hneg : MemLp (-f) (ENNReal.ofReal p) (haarMeasure m hm) := hf.neg
  have hneg_norm : lpNorm m hm p (-f) = lpNorm m hm p f := by
    rw [lpNorm_def, lpNorm_def, eLpNorm_neg]
  calc
    lpNorm m hm p (fun x ↦ f (x + t) - f x)
        = lpNorm m hm p ((fun x ↦ f (x + t)) + (-f)) := by rw [hsub]
    _ ≤ lpNorm m hm p (fun x ↦ f (x + t)) + lpNorm m hm p (-f) :=
      lpNorm_add_le hm hp (memLp_translate hm p hf t) hneg
    _ = 2 * lpNorm m hm p f := by
      rw [lpNorm_translate_eq hm hf t, hneg_norm]
      ring

/-- Monotonicity of `Vilenkin.modContLp` in `δ` when `1 ≤ p` and `f ∈ L^p`. -/
theorem modContLp_mono {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ} (hp : 1 ≤ p)
    {f : Group m → ℂ} (hf : MemLp f (ENNReal.ofReal p) (haarMeasure m hm))
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    modContLp m hm p f δ₁ ≤ modContLp m hm p f δ₂ := by
  rw [modContLp_def, modContLp_def]
  by_cases hpos : 0 < δ₁
  · refine csSup_le_csSup (bddAbove_modContLp hm hp hf δ₂) ?_ ?_
    · refine ⟨lpNorm m hm p (fun x ↦ f (x + 0) - f x), 0, ?_, rfl⟩
      simpa using hpos
    · exact Set.image_mono fun t ht ↦ lt_of_lt_of_le ht hδ
  · have hemp : {t : Group m | groupNorm m t < δ₁} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact le_trans (not_lt.1 hpos) (groupNorm_nonneg m t)
    rw [hemp, Set.image_empty, Real.sSup_empty, ← modContLp_def]
    exact modContLp_nonneg m hm p f δ₂

/-- Bounding `lpNorm m hm p (fun x ↦ f (x + t) - f x)` by `modContLp m hm p f δ`. -/
theorem lpNorm_translate_sub_le_modContLp {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ} (hp : 1 ≤ p)
    {f : Group m → ℂ} (hf : MemLp f (ENNReal.ofReal p) (haarMeasure m hm))
    {t : Group m} {δ : ℝ} (ht : groupNorm m t < δ) :
    lpNorm m hm p (fun x ↦ f (x + t) - f x) ≤ modContLp m hm p f δ := by
  rw [modContLp_def]
  exact le_csSup (bddAbove_modContLp hm hp hf δ) ⟨t, ht, rfl⟩

/-- Bounding `lpNorm m hm p (fun x ↦ f (x - t) - f x)` by `modContLp m hm p f δ`
when `groupNorm m (-t) < δ`. -/
theorem lpNorm_sub_translate_le_modContLp {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ} (hp : 1 ≤ p)
    {f : Group m → ℂ} (hf : MemLp f (ENNReal.ofReal p) (haarMeasure m hm))
    {t : Group m} {δ : ℝ} (ht : groupNorm m (-t) < δ) :
    lpNorm m hm p (fun x ↦ f (x - t) - f x) ≤ modContLp m hm p f δ := by
  simpa [sub_eq_add_neg] using lpNorm_translate_sub_le_modContLp hm hp hf ht

/-- The uniform modulus of continuity `ω(f, δ)` for `f : C(Group m, ℂ)`. -/
noncomputable def modContC (m : ℕ → ℕ) (f : C(Group m, ℂ)) (δ : ℝ) : ℝ :=
  sSup ((fun t : Group m ↦ sSup (Set.range fun x : Group m ↦ ‖f (x + t) - f x‖)) ''
    {t | groupNorm m t < δ})

/-- Definitional unfolding of `Vilenkin.modContC`. -/
theorem modContC_def (m : ℕ → ℕ) (f : C(Group m, ℂ)) (δ : ℝ) :
    modContC m f δ =
      sSup ((fun t : Group m ↦ sSup (Set.range fun x : Group m ↦ ‖f (x + t) - f x‖)) ''
        {t | groupNorm m t < δ}) := by
  rw [modContC]

/-- Nonnegativity of `Vilenkin.modContC`. -/
theorem modContC_nonneg (m : ℕ → ℕ) (f : C(Group m, ℂ)) (δ : ℝ) : 0 ≤ modContC m f δ := by
  rw [modContC_def]
  refine Real.sSup_nonneg ?_
  rintro y ⟨t, _, rfl⟩
  refine Real.sSup_nonneg ?_
  rintro z ⟨x, rfl⟩
  exact norm_nonneg _

private lemma bddAbove_range_norm_continuous {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (f : C(Group m, ℂ)) :
    BddAbove (Set.range fun x : Group m ↦ ‖f x‖) := by
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨(lt_of_lt_of_le (by omega) (hm k)).ne'⟩
  have : ∀ k, Finite (ZMod (m k)) := fun k ↦ inferInstance
  have : CompactSpace (Group m) := Pi.compactSpace
  have hcomp : IsCompact (Set.univ : Set (Group m)) := isCompact_univ
  rw [← Set.image_univ]
  exact (hcomp.image f.continuous.norm).bddAbove

private lemma bddAbove_range_diff_continuous {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (f : C(Group m, ℂ)) (t : Group m) :
    BddAbove (Set.range fun x : Group m ↦ ‖f (x + t) - f x‖) := by
  obtain ⟨M, hM⟩ := bddAbove_range_norm_continuous hm f
  refine ⟨2 * M, ?_⟩
  rintro y ⟨x, rfl⟩
  have hx1 : ‖f (x + t)‖ ≤ M := hM ⟨x + t, rfl⟩
  have hx2 : ‖f x‖ ≤ M := hM ⟨x, rfl⟩
  calc
    ‖f (x + t) - f x‖ ≤ ‖f (x + t)‖ + ‖f x‖ := norm_sub_le _ _
    _ ≤ M + M := add_le_add hx1 hx2
    _ = 2 * M := by ring

private lemma bddAbove_modContC {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (f : C(Group m, ℂ)) (δ : ℝ) :
    BddAbove ((fun t : Group m ↦ sSup (Set.range fun x : Group m ↦ ‖f (x + t) - f x‖)) ''
      {t | groupNorm m t < δ}) := by
  obtain ⟨M, hM⟩ := bddAbove_range_norm_continuous hm f
  refine ⟨2 * M, ?_⟩
  rintro y ⟨t, _, rfl⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro z ⟨x, rfl⟩
  have hx1 : ‖f (x + t)‖ ≤ M := hM ⟨x + t, rfl⟩
  have hx2 : ‖f x‖ ≤ M := hM ⟨x, rfl⟩
  calc
    ‖f (x + t) - f x‖ ≤ ‖f (x + t)‖ + ‖f x‖ := norm_sub_le _ _
    _ ≤ M + M := add_le_add hx1 hx2
    _ = 2 * M := by ring

/-- Monotonicity of `Vilenkin.modContC` in `δ` when `∀ k, 2 ≤ m k`. -/
theorem modContC_mono {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (f : C(Group m, ℂ))
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) :
    modContC m f δ₁ ≤ modContC m f δ₂ := by
  rw [modContC_def, modContC_def]
  by_cases hpos : 0 < δ₁
  · refine csSup_le_csSup (bddAbove_modContC hm f δ₂) ?_ ?_
    · refine ⟨sSup (Set.range fun x : Group m ↦ ‖f (x + 0) - f x‖), 0, ?_, rfl⟩
      simpa using hpos
    · exact Set.image_mono fun t ht ↦ lt_of_lt_of_le ht hδ
  · have hemp : {t : Group m | groupNorm m t < δ₁} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact le_trans (not_lt.1 hpos) (groupNorm_nonneg m t)
    rw [hemp, Set.image_empty, Real.sSup_empty, ← modContC_def]
    exact modContC_nonneg m f δ₂

/-- Pointwise bound `‖f (x + t) - f x‖ ≤ modContC m f δ` when `groupNorm m t < δ`. -/
theorem norm_translate_sub_le_modContC {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (f : C(Group m, ℂ))
    {t : Group m} {δ : ℝ} (ht : groupNorm m t < δ) (x : Group m) :
    ‖f (x + t) - f x‖ ≤ modContC m f δ := by
  have h1 : ‖f (x + t) - f x‖ ≤ sSup (Set.range fun y : Group m ↦ ‖f (y + t) - f y‖) :=
    le_csSup (bddAbove_range_diff_continuous hm f t) ⟨x, rfl⟩
  have h2 : sSup (Set.range fun y : Group m ↦ ‖f (y + t) - f y‖) ≤ modContC m f δ := by
    rw [modContC_def]
    exact le_csSup (bddAbove_modContC hm f δ) ⟨t, ht, rfl⟩
  exact h1.trans h2

/-- Pointwise bound `‖f (x - t) - f x‖ ≤ modContC m f δ` when `groupNorm m (-t) < δ`. -/
theorem norm_sub_translate_le_modContC {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (f : C(Group m, ℂ))
    {t : Group m} {δ : ℝ} (ht : groupNorm m (-t) < δ) (x : Group m) :
    ‖f (x - t) - f x‖ ≤ modContC m f δ := by
  simpa [sub_eq_add_neg] using norm_translate_sub_le_modContC hm f ht x

/-- The `L^p` Lipschitz class `Lip(α, p)`: `0 < α`, `f ∈ L^p`, and
`modContLp m hm p f δ = O(δ^α)` as `δ → 0⁺`. -/
def IsLipLp (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α p : ℝ) (f : Group m → ℂ) : Prop :=
  0 < α ∧ MemLp f (ENNReal.ofReal p) (haarMeasure m hm) ∧
    Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) (modContLp m hm p f) (fun δ ↦ δ ^ α)

/-- Definitional characterization of `Vilenkin.IsLipLp`. -/
theorem isLipLp_def (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α p : ℝ) (f : Group m → ℂ) :
    IsLipLp m hm α p f ↔
      0 < α ∧ MemLp f (ENNReal.ofReal p) (haarMeasure m hm) ∧
        Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) (modContLp m hm p f) (fun δ ↦ δ ^ α) := by
  rw [IsLipLp]

/-- Explicit constant-radius characterization of `Vilenkin.IsLipLp`. -/
theorem isLipLp_iff (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (α p : ℝ) (f : Group m → ℂ) :
    IsLipLp m hm α p f ↔
      0 < α ∧ MemLp f (ENNReal.ofReal p) (haarMeasure m hm) ∧
        ∃ C : ℝ, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → modContLp m hm p f δ ≤ C * δ ^ α := by
  rw [isLipLp_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [Asymptotics.isBigO_iff]
  constructor
  · rintro ⟨C, hC⟩
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
    obtain ⟨δ₀, hδ₀, hball⟩ := hC
    refine ⟨C, δ₀, hδ₀, fun δ hpos hlt ↦ ?_⟩
    have hdist : dist δ 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
      exact hlt
    have hle := hball hdist hpos
    rw [Real.norm_of_nonneg (modContLp_nonneg m hm p f δ),
      Real.norm_of_nonneg (Real.rpow_nonneg hpos.le α)] at hle
    exact hle
  · rintro ⟨C, δ₀, hδ₀, hbound⟩
    refine ⟨C, ?_⟩
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ₀, hδ₀, fun δ hdist hpos ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hdist
    rw [Real.norm_of_nonneg (modContLp_nonneg m hm p f δ),
      Real.norm_of_nonneg (Real.rpow_nonneg hpos.le α)]
    exact hbound δ hpos hdist

/-- The uniform Lipschitz class `Lip(α, C)`: `0 < α` and `modContC m f δ = O(δ^α)` as `δ → 0⁺`. -/
def IsLipC (m : ℕ → ℕ) (α : ℝ) (f : C(Group m, ℂ)) : Prop :=
  0 < α ∧ Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) (modContC m f) (fun δ ↦ δ ^ α)

/-- Definitional characterization of `Vilenkin.IsLipC`. -/
theorem isLipC_def (m : ℕ → ℕ) (α : ℝ) (f : C(Group m, ℂ)) :
    IsLipC m α f ↔
      0 < α ∧ Asymptotics.IsBigO (nhdsWithin 0 (Set.Ioi 0)) (modContC m f) (fun δ ↦ δ ^ α) := by
  rw [IsLipC]

/-- Explicit constant-radius characterization of `Vilenkin.IsLipC`. -/
theorem isLipC_iff (m : ℕ → ℕ) (α : ℝ) (f : C(Group m, ℂ)) :
    IsLipC m α f ↔
      0 < α ∧ ∃ C : ℝ, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → modContC m f δ ≤ C * δ ^ α := by
  rw [isLipC_def]
  refine and_congr_right fun _ ↦ ?_
  rw [Asymptotics.isBigO_iff]
  constructor
  · rintro ⟨C, hC⟩
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hC
    obtain ⟨δ₀, hδ₀, hball⟩ := hC
    refine ⟨C, δ₀, hδ₀, fun δ hpos hlt ↦ ?_⟩
    have hdist : dist δ 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
      exact hlt
    have hle := hball hdist hpos
    rw [Real.norm_of_nonneg (modContC_nonneg m f δ),
      Real.norm_of_nonneg (Real.rpow_nonneg hpos.le α)] at hle
    exact hle
  · rintro ⟨C, δ₀, hδ₀, hbound⟩
    refine ⟨C, ?_⟩
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ₀, hδ₀, fun δ hdist hpos ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hdist
    rw [Real.norm_of_nonneg (modContC_nonneg m f δ),
      Real.norm_of_nonneg (Real.rpow_nonneg hpos.le α)]
    exact hbound δ hpos hdist

/-! ### Section 3: Vilenkin polynomials and Blahota--Nagy shift-integral estimates -/

/-- A function `g : Group m → ℂ` is a Vilenkin polynomial of order `n` if it is a linear
combination of `vilenkinFun m k` for `k < n`. -/
def IsVilenkinPoly (m : ℕ → ℕ) (n : ℕ) (g : Group m → ℂ) : Prop :=
  ∃ a : ℕ → ℂ, g = fun x ↦ ∑ k ∈ Finset.range n, a k * vilenkinFun m k x

/-- Definitional characterization of `Vilenkin.IsVilenkinPoly`. -/
theorem isVilenkinPoly_def (m : ℕ → ℕ) (n : ℕ) (g : Group m → ℂ) :
    IsVilenkinPoly m n g ↔
      ∃ a : ℕ → ℂ, g = fun x ↦ ∑ k ∈ Finset.range n, a k * vilenkinFun m k x := by
  rw [IsVilenkinPoly]

/-- Pointwise evaluation characterization of `Vilenkin.IsVilenkinPoly`. -/
theorem isVilenkinPoly_iff (m : ℕ → ℕ) (n : ℕ) (g : Group m → ℂ) :
    IsVilenkinPoly m n g ↔
      ∃ a : ℕ → ℂ, ∀ x, g x = ∑ k ∈ Finset.range n, a k * vilenkinFun m k x := by
  rw [isVilenkinPoly_def]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, fun _ ↦ rfl⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, funext ha⟩

/-- Every Vilenkin polynomial of order `n ≤ radix m N` depends only on coordinates `< N`. -/
theorem IsVilenkinPoly.dependsOn {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n N : ℕ}
    {g : Group m → ℂ} (hg : IsVilenkinPoly m n g) (hn : n ≤ radix m N) :
    DependsOn g (Finset.range N) := by
  obtain ⟨a, rfl⟩ := (isVilenkinPoly_def m n g).1 hg
  intro x y hxy
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [dependsOn_vilenkinFun hm (lt_of_lt_of_le (Finset.mem_range.1 hk) hn) hxy]

/-- Every Vilenkin polynomial is continuous on `Vilenkin.Group m`. -/
theorem IsVilenkinPoly.continuous {m : ℕ → ℕ} {n : ℕ} {g : Group m → ℂ}
    (hg : IsVilenkinPoly m n g) : Continuous g := by
  obtain ⟨a, rfl⟩ := (isVilenkinPoly_def m n g).1 hg
  exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_vilenkinFun m k)

/-- Every Vilenkin polynomial is measurable on `Vilenkin.Group m`. -/
theorem IsVilenkinPoly.measurable {m : ℕ → ℕ} {n : ℕ} {g : Group m → ℂ}
    (hg : IsVilenkinPoly m n g) : Measurable g := by
  obtain ⟨a, rfl⟩ := (isVilenkinPoly_def m n g).1 hg
  exact Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_vilenkinFun m k)

/-- Every Vilenkin polynomial is `haarMeasure m hm`-integrable. -/
theorem IsVilenkinPoly.integrable {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n : ℕ} {g : Group m → ℂ}
    (hg : IsVilenkinPoly m n g) : Integrable g (haarMeasure m hm) := by
  obtain ⟨a, rfl⟩ := (isVilenkinPoly_def m n g).1 hg
  exact integrable_finsetSum _ fun k _ ↦
    ((memLp_vilenkinFun hm k 1).integrable le_rfl).const_mul (a k)

private lemma isVilenkinPoly_zero (m : ℕ → ℕ) (M : ℕ) : IsVilenkinPoly m M 0 :=
  (isVilenkinPoly_def m M 0).2 ⟨fun _ ↦ 0, by ext x; simp⟩

private lemma IsVilenkinPoly.add {m : ℕ → ℕ} {M : ℕ} {g₁ g₂ : Group m → ℂ}
    (h₁ : IsVilenkinPoly m M g₁) (h₂ : IsVilenkinPoly m M g₂) :
    IsVilenkinPoly m M (g₁ + g₂) := by
  obtain ⟨a₁, rfl⟩ := (isVilenkinPoly_def m M g₁).1 h₁
  obtain ⟨a₂, rfl⟩ := (isVilenkinPoly_def m M g₂).1 h₂
  refine (isVilenkinPoly_def m M _).2 ⟨fun k ↦ a₁ k + a₂ k, ?_⟩
  ext x
  simp [add_mul, Finset.sum_add_distrib]

private lemma IsVilenkinPoly.const_mul {m : ℕ → ℕ} {M : ℕ} (c : ℂ) {g : Group m → ℂ}
    (hg : IsVilenkinPoly m M g) : IsVilenkinPoly m M (fun x ↦ c * g x) := by
  obtain ⟨a, rfl⟩ := (isVilenkinPoly_def m M g).1 hg
  refine (isVilenkinPoly_def m M _).2 ⟨fun k ↦ c * a k, ?_⟩
  ext x
  simp [Finset.mul_sum, mul_assoc]

private lemma isVilenkinPoly_finset_sum {ι : Type*} {m : ℕ → ℕ} {M : ℕ} (s : Finset ι)
    {g : ι → Group m → ℂ} (hg : ∀ i ∈ s, IsVilenkinPoly m M (g i)) :
    IsVilenkinPoly m M (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change IsVilenkinPoly m M 0
    exact isVilenkinPoly_zero m M
  | @insert a s ha ih =>
    have ha' := hg a (Finset.mem_insert_self a s)
    have hs' := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hrew : (fun x ↦ ∑ i ∈ insert a s, g i x) = g a + fun x ↦ ∑ i ∈ s, g i x := by
      ext x
      simp [Finset.sum_insert ha]
    rw [hrew]
    exact ha'.add hs'

/-- Every Dirichlet kernel `dirichletKernel m n` with `n ≤ M` is a Vilenkin polynomial of
order `M`. -/
theorem isVilenkinPoly_dirichletKernel {m : ℕ → ℕ} {n M : ℕ} (hn : n ≤ M) :
    IsVilenkinPoly m M (dirichletKernel m n) := by
  refine (isVilenkinPoly_def m M (dirichletKernel m n)).2 ⟨fun k ↦ if k < n then 1 else 0, ?_⟩
  ext x
  rw [dirichletKernel_def]
  have hsplit : Finset.range M = Finset.range n ∪ Finset.Ico n M := by
    ext k
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_union (Finset.disjoint_iff_ne.2 fun a ha b hb _ ↦ by
    have := Finset.mem_range.1 ha
    have := Finset.mem_Ico.1 hb
    omega)]
  have h1 : ∑ k ∈ Finset.range n, (if k < n then (1 : ℂ) else 0) * vilenkinFun m k x =
      ∑ k ∈ Finset.range n, vilenkinFun m k x :=
    Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.1 hk]
  have h2 : ∑ k ∈ Finset.Ico n M, (if k < n then (1 : ℂ) else 0) * vilenkinFun m k x = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hk_n : ¬ k < n := not_lt.2 (Finset.mem_Ico.1 hk).1
      simp [hk_n]
  rw [h1, h2, add_zero]

/-- Every Fej\'er kernel `fejerKernel m n` with `n ≤ M + 1` is a Vilenkin polynomial of
order `M`. -/
theorem isVilenkinPoly_fejerKernel {m : ℕ → ℕ} {n M : ℕ} (hn : n ≤ M + 1) :
    IsVilenkinPoly m M (fejerKernel m n) := by
  have heq : fejerKernel m n = fun x ↦ (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, dirichletKernel m k x := by
    ext x
    exact fejerKernel_def m n x
  rw [heq]
  refine (isVilenkinPoly_finset_sum (Finset.range n) fun k hk ↦
    isVilenkinPoly_dirichletKernel
      (Nat.lt_succ_iff.1 (lt_of_lt_of_le (Finset.mem_range.1 hk) hn))).const_mul _

private lemma rademacher_nsmul {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n j : ℕ) (x : Group m) :
    rademacher m n (j • x) = rademacher m n x ^ j := by
  have hn : 0 < m n := lt_of_lt_of_le (by omega) (hm n)
  induction j with
  | zero => simp
  | succ j ih => rw [succ_nsmul, rademacher_add hn, ih, pow_succ]

private lemma sum_rademacher_shift_pow_eq_zero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n q : ℕ}
    (hq1 : 1 ≤ q) (hq2 : q ≤ m n - 1) (u : Group m) :
    ∑ j ∈ Finset.range (m n), rademacher m n (u + j • basisElem m n) ^ q = 0 := by
  have hn : 0 < m n := lt_of_lt_of_le (by omega) (hm n)
  have : NeZero (m n) := ⟨hn.ne'⟩
  have hne : (q • basisElem m n) n ≠ 0 := by
    rw [Pi.smul_apply, basisElem_apply_self, nsmul_eq_mul, mul_one]
    intro h0
    have hval := congrArg ZMod.val h0
    have hq_lt : q < m n := lt_of_le_of_lt hq2 (Nat.sub_lt hn zero_lt_one)
    rw [ZMod.val_natCast_of_lt hq_lt, ZMod.val_zero] at hval
    omega
  have hterm :
      ∀ j ∈ Finset.range (m n),
        rademacher m n (u + j • basisElem m n) ^ q =
          rademacher m n u ^ q * rademacher m n (q • basisElem m n) ^ j := fun j _ ↦ by
    rw [rademacher_add hn, mul_pow, rademacher_nsmul hm, rademacher_nsmul hm, ← pow_mul, ← pow_mul,
      mul_comm j q]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_range_rademacher_eq_zero_of_ne hn hne,
    mul_zero]

private lemma poly_add_nsmul_basisElem {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {n : ℕ}
    {g : Group m → ℂ} (hg : IsVilenkinPoly m (radix m n) g) (j : ℕ) (u : Group m) :
    g (u + j • basisElem m n) = g u := by
  refine hg.dependsOn hm le_rfl fun k hk ↦ ?_
  have hkn : k < n := Finset.mem_range.1 (Finset.mem_coe.1 hk)
  simp [basisElem_apply_of_ne m hkn.ne]

private lemma groupNorm_neg_nsmul_basisElem_lt {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n j : ℕ) :
    groupNorm m (-(j • basisElem m n)) < (radix m n : ℝ)⁻¹ := by
  refine groupNorm_lt_inv_radix_of_coord_zero_ne hm fun k hk ↦ ?_
  simp [basisElem_apply_of_ne m hk]

private lemma measurePreserving_sub_sub {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (c : Group m) :
    MeasurePreserving (fun p : Group m × Group m ↦ p.2 - p.1 - c)
      ((haarMeasure m hm).prod (haarMeasure m hm)) (haarMeasure m hm) := by
  let μ := haarMeasure m hm
  have hmeas : Measurable (fun p : Group m × Group m ↦ p.2 - p.1 - c) := by
    refine measurable_pi_iff.2 fun k ↦ ?_
    have : NeZero (m k) := ⟨(lt_of_lt_of_le (by omega) (hm k)).ne'⟩
    have : Countable (ZMod (m k)) := inferInstance
    have hfactor :
        (fun p : Group m × Group m ↦ (p.2 - p.1 - c) k) =
          (fun ab : ZMod (m k) × ZMod (m k) ↦ ab.2 - ab.1 - c k) ∘
            (fun p : Group m × Group m ↦ (p.1 k, p.2 k)) := by
      ext p
      simp
    rw [hfactor]
    exact (measurable_of_countable _).comp
      (((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd))
  refine ⟨hmeas, ?_⟩
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hmeas hs, Measure.prod_apply (hs.preimage hmeas)]
  have hslice : ∀ u : Group m,
      μ (Prod.mk u ⁻¹' ((fun p : Group m × Group m ↦ p.2 - p.1 - c) ⁻¹' s)) = μ s := fun u ↦ by
    have hset :
        Prod.mk u ⁻¹' ((fun p : Group m × Group m ↦ p.2 - p.1 - c) ⁻¹' s) =
          (fun x : Group m ↦ (-u - c) + x) ⁻¹' s := by
      ext x
      change x - u - c ∈ s ↔ (-u - c) + x ∈ s
      rw [show x - u - c = (-u - c) + x by abel]
    rw [hset, measure_preimage_add]
  rw [lintegral_congr hslice, lintegral_const, measure_univ, mul_one]

private lemma measurePreserving_sub_left_haar {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (x : Group m) :
    MeasurePreserving (fun u : Group m ↦ x - u) (haarMeasure m hm) (haarMeasure m hm) := by
  have heq : (fun u : Group m ↦ x - u) = (fun y ↦ x + y) ∘ Neg.neg := by
    ext u
    simp [sub_eq_add_neg]
  rw [heq]
  exact (measurePreserving_add_left (haarMeasure m hm) x).comp
    (Measure.measurePreserving_neg (haarMeasure m hm))

private lemma measurePreserving_sub_const_right_haar {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (u : Group m) :
    MeasurePreserving (fun x : Group m ↦ x - u) (haarMeasure m hm) (haarMeasure m hm) := by
  have heq : (fun x : Group m ↦ x - u) = (fun x ↦ (-u) + x) := by
    ext x
    rw [sub_eq_add_neg, add_comm]
  rw [heq]
  exact measurePreserving_add_left (haarMeasure m hm) (-u)

/-- Blahota--Nagy $L^p$ shift-integral estimate: for `1 ≤ q ≤ m n - 1`, `g` a Vilenkin polynomial
of order `radix m n`, `1 ≤ p`, and `f ∈ L^p(G_m)`:
`lpNorm m hm p (fun x ↦ ∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂μ)`
`≤ (m n : ℝ) * (∫ u, ‖g u‖ ∂μ) * modContLp m hm p f (radix m n : ℝ)⁻¹`. -/
theorem lpNorm_integral_rademacher_mul_poly_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n q : ℕ)
    (hq1 : 1 ≤ q) (hq2 : q ≤ m n - 1) {g : Group m → ℂ} (hg : IsVilenkinPoly m (radix m n) g)
    {p : ℝ} (hp : 1 ≤ p) {f : Group m → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (haarMeasure m hm)) :
    lpNorm m hm p
        (fun x ↦ ∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂haarMeasure m hm) ≤
      (m n : ℝ) * (∫ u, ‖g u‖ ∂haarMeasure m hm) * modContLp m hm p f (radix m n : ℝ)⁻¹ := by
  let μ := haarMeasure m hm
  let e := basisElem m n
  have hmn_pos : 0 < m n := lt_of_lt_of_le (by omega) (hm n)
  have hof_ge_one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hf_int : Integrable f μ := hf.integrable hof_ge_one
  have hg_cont : Continuous g := hg.continuous
  have hg_meas : Measurable g := hg.measurable
  obtain ⟨Mg, hMg⟩ := bddAbove_range_norm_continuous hm ⟨g, hg_cont⟩
  have hMg' : ∀ u, ‖g u‖ ≤ Mg := fun u ↦ hMg ⟨u, rfl⟩
  have hrad_meas : ∀ j : ℕ, Measurable fun u : Group m ↦ rademacher m n (u + j • e) ^ q :=
    fun j ↦ ((measurable_rademacher m n).comp (measurable_add_const (j • e))).pow_const q
  have hint_shift : ∀ (x : Group m) (j : ℕ),
      Integrable (fun u ↦ rademacher m n (u + j • e) ^ q * g u * (f (x - u - j • e) - f x)) μ :=
    fun x j ↦ by
      have hf_sub : Integrable (fun u ↦ f (x - u - j • e) - f x) μ := by
        have h1 : Integrable (fun u ↦ f ((x - j • e) - u)) μ :=
          (measurePreserving_sub_left_haar hm (x - j • e)).integrable_comp_of_integrable hf_int
        have h1_sub : Integrable (fun u ↦ f (x - u - j • e)) μ := by
          simpa [sub_right_comm] using h1
        exact h1_sub.sub (integrable_const _)
      refine hf_sub.bdd_mul (c := Mg) (((hrad_meas j).mul hg_meas).aestronglyMeasurable)
        (ae_of_all _ fun u ↦ ?_)
      rw [norm_mul, norm_pow, norm_rademacher, one_pow, one_mul]
      exact hMg' u
  have hint_diff : ∀ (x : Group m) (j : ℕ),
      Integrable (fun u ↦
        rademacher m n (u + j • e) ^ q * g u * (f (x - u - j • e) - f (x - u))) μ :=
    fun x j ↦ by
      have hf_sub : Integrable (fun u ↦ f (x - u - j • e) - f (x - u)) μ := by
        have h1 : Integrable (fun u ↦ f ((x - j • e) - u)) μ :=
          (measurePreserving_sub_left_haar hm (x - j • e)).integrable_comp_of_integrable hf_int
        have h2 : Integrable (fun u ↦ f (x - u)) μ :=
          (measurePreserving_sub_left_haar hm x).integrable_comp_of_integrable hf_int
        have h1_sub : Integrable (fun u ↦ f (x - u - j • e)) μ := by
          simpa [sub_right_comm] using h1
        exact h1_sub.sub h2
      refine hf_sub.bdd_mul (c := Mg) (((hrad_meas j).mul hg_meas).aestronglyMeasurable)
        (ae_of_all _ fun u ↦ ?_)
      rw [norm_mul, norm_pow, norm_rademacher, one_pow, one_mul]
      exact hMg' u
  have havg :
      (fun x ↦ (m n : ℂ) * ∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂μ) =
        fun x ↦ ∑ j ∈ Finset.range (m n),
          ∫ u, rademacher m n (u + j • e) ^ q * g u * (f (x - u - j • e) - f (x - u)) ∂μ := by
    ext x
    have hshift :
        ∀ j ∈ Finset.range (m n),
          (∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂μ) =
            ∫ u, rademacher m n (u + j • e) ^ q * g u * (f (x - u - j • e) - f x) ∂μ :=
      fun j _ ↦ by
        rw [← integral_add_left_eq_self hm _ (j • e)]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only
        have hcomm : j • e + u = u + j • e := add_comm _ _
        rw [hcomm, poly_add_nsmul_basisElem hm hg j u, sub_add_eq_sub_sub]
    calc
      (m n : ℂ) * ∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂μ
          = ∑ _ ∈ Finset.range (m n), ∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂μ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ j ∈ Finset.range (m n),
            ∫ u, rademacher m n (u + j • e) ^ q * g u * (f (x - u - j • e) - f x) ∂μ :=
        Finset.sum_congr rfl hshift
      _ = ∫ u, ∑ j ∈ Finset.range (m n),
            rademacher m n (u + j • e) ^ q * g u * (f (x - u - j • e) - f x) ∂μ :=
        (integral_finsetSum _ fun j _ ↦ hint_shift x j).symm
      _ = ∫ u, ∑ j ∈ Finset.range (m n),
            rademacher m n (u + j • e) ^ q * g u * (f (x - u - j • e) - f (x - u)) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only
        have hsplit :
            (∑ j ∈ Finset.range (m n),
              rademacher m n (u + j • e) ^ q * g u * (f (x - u - j • e) - f x)) =
              (∑ j ∈ Finset.range (m n),
                rademacher m n (u + j • e) ^ q * g u * (f (x - u - j • e) - f (x - u))) +
                (∑ j ∈ Finset.range (m n), rademacher m n (u + j • e) ^ q) *
                  g u * (f (x - u) - f x) := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hsplit, sum_rademacher_shift_pow_eq_zero hm hq1 hq2 u, zero_mul, zero_mul, add_zero]
      _ = ∑ j ∈ Finset.range (m n),
            ∫ u, rademacher m n (u + j • e) ^ q * g u * (f (x - u - j • e) - f (x - u)) ∂μ :=
        integral_finsetSum _ fun j _ ↦ hint_diff x j
  let H : ℕ → Group m × Group m → ℂ := fun j p ↦
    rademacher m n (p.1 + j • e) ^ q * g p.1 * (f (p.2 - p.1 - j • e) - f (p.2 - p.1))
  have hH_meas : ∀ j : ℕ, AEStronglyMeasurable (H j) (μ.prod μ) := fun j ↦ by
    have hcoeff : AEStronglyMeasurable
        (fun p : Group m × Group m ↦ rademacher m n (p.1 + j • e) ^ q * g p.1) (μ.prod μ) :=
      (((hrad_meas j).mul hg_meas).comp measurable_fst).aestronglyMeasurable
    have hf1 : AEStronglyMeasurable
        (fun p : Group m × Group m ↦ f (p.2 - p.1 - j • e)) (μ.prod μ) :=
      hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_sub_sub hm (j • e)).quasiMeasurePreserving
    have hf2 : AEStronglyMeasurable (fun p : Group m × Group m ↦ f (p.2 - p.1)) (μ.prod μ) := by
      have hsub0 : (fun p : Group m × Group m ↦ f (p.2 - p.1)) =
          f ∘ (fun p : Group m × Group m ↦ p.2 - p.1 - 0) := by
        ext p
        simp
      rw [hsub0]
      exact hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        (measurePreserving_sub_sub hm 0).quasiMeasurePreserving
    exact hcoeff.mul (hf1.sub hf2)
  have hdiff_mem : ∀ j : ℕ, MemLp (fun y ↦ f (y - j • e) - f y) (ENNReal.ofReal p) μ := fun j ↦
    (hf.comp_measurePreserving (measurePreserving_sub_const_right_haar hm (j • e))).sub hf
  have hH_fib : ∀ j u, MemLp (fun x ↦ H j (u, x)) (ENNReal.ofReal p) μ := fun j u ↦ by
    have h1 : MemLp (fun x ↦ f (x - (u + j • e))) (ENNReal.ofReal p) μ :=
      hf.comp_measurePreserving (measurePreserving_sub_const_right_haar hm (u + j • e))
    have h1_sub : MemLp (fun x ↦ f (x - u - j • e)) (ENNReal.ofReal p) μ := by
      simpa [sub_sub] using h1
    have h2 : MemLp (fun x ↦ f (x - u)) (ENNReal.ofReal p) μ :=
      hf.comp_measurePreserving (measurePreserving_sub_const_right_haar hm u)
    exact (h1_sub.sub h2).const_smul (rademacher m n (u + j • e) ^ q * g u)
  have hH_int_fib : ∀ j u,
      lpNorm m hm p (fun x ↦ H j (u, x)) ≤
        ‖g u‖ * modContLp m hm p f (radix m n : ℝ)⁻¹ := fun j u ↦ by
    have hsm : (fun x ↦ H j (u, x)) =
        (rademacher m n (u + j • e) ^ q * g u) • fun x ↦ f (x - u - j • e) - f (x - u) := rfl
    rw [hsm, lpNorm_smul, norm_mul, norm_pow, norm_rademacher, one_pow, one_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have heq : (fun x ↦ f (x - u - j • e) - f (x - u)) =
        (fun y ↦ f (y - j • e) - f y) ∘ (fun x ↦ x - u) := rfl
    have hmp := measurePreserving_sub_const_right_haar hm u
    have hnorm_eq :
        lpNorm m hm p (fun x ↦ f (x - u - j • e) - f (x - u)) =
          lpNorm m hm p (fun y ↦ f (y - j • e) - f y) := by
      rw [lpNorm_def, lpNorm_def, heq,
        eLpNorm_comp_measurePreserving (hdiff_mem j).aestronglyMeasurable hmp]
    rw [hnorm_eq]
    exact lpNorm_sub_translate_le_modContLp hm hp hf (groupNorm_neg_nsmul_basisElem_lt hm n j)
  have hH_int : ∀ j, Integrable (fun u ↦ lpNorm m hm p (fun x ↦ H j (u, x))) μ := fun j ↦ by
    have hmeas_norm : AEStronglyMeasurable (fun u ↦ lpNorm m hm p (fun x ↦ H j (u, x))) μ := by
      have h1 : (fun u ↦ lpNorm m hm p (fun x ↦ H j (u, x))) =
          fun u ↦ ‖g u‖ * lpNorm m hm p (fun y ↦ f (y - j • e) - f y) := by
        ext u
        have hsm : (fun x ↦ H j (u, x)) =
            (rademacher m n (u + j • e) ^ q * g u) • fun x ↦ f (x - u - j • e) - f (x - u) := rfl
        rw [hsm, lpNorm_smul, norm_mul, norm_pow, norm_rademacher, one_pow, one_mul]
        congr 1
        have heq : (fun x ↦ f (x - u - j • e) - f (x - u)) =
            (fun y ↦ f (y - j • e) - f y) ∘ (fun x ↦ x - u) := rfl
        rw [lpNorm_def, lpNorm_def, heq,
          eLpNorm_comp_measurePreserving (hdiff_mem j).aestronglyMeasurable
            (measurePreserving_sub_const_right_haar hm u)]
      rw [h1]
      exact (hg_meas.norm.mul_const _).aestronglyMeasurable
    refine ((hg.integrable hm).norm.mul_const (modContLp m hm p f (radix m n : ℝ)⁻¹)).mono'
      hmeas_norm (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (lpNorm_nonneg m hm p _)]
    exact hH_int_fib j u
  have hterm_mem : ∀ j : ℕ,
      MemLp (fun x ↦ ∫ u, H j (u, x) ∂μ) (ENNReal.ofReal p) μ := fun j ↦ by
    have hsm_int : AEStronglyMeasurable (fun x ↦ ∫ u, H j (u, x) ∂μ) μ :=
      AEStronglyMeasurable.integral_prod_right'
        ((hH_meas j).comp_quasiMeasurePreserving
          (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving)
    have hlt_top : eLpNorm (fun x ↦ ∫ u, H j (u, x) ∂μ) (ENNReal.ofReal p) μ < ⊤ := by
      have hp0 : (0 : ℝ) < p := lt_of_lt_of_le zero_lt_one hp
      have hof0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
      have hofTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
      have hF_meas : AEMeasurable (Function.uncurry fun x u ↦ ‖H j (u, x)‖ₑ) (μ.prod μ) := by
        have hswap : AEStronglyMeasurable (fun z : Group m × Group m ↦ H j z.swap) (μ.prod μ) :=
          (hH_meas j).comp_quasiMeasurePreserving
            (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
        exact hswap.eNorm
      have hmink := TauCeti.lintegral_Lp_lintegral_le (μ := μ) (ν := μ) hF_meas hp
      have hfin : ∫⁻ u, eLpNorm (fun x ↦ H j (u, x)) (ENNReal.ofReal p) μ ∂μ < ⊤ := by
        have hpos_ae : 0 ≤ᵐ[μ] fun u ↦ lpNorm m hm p (fun x ↦ H j (u, x)) :=
          ae_of_all _ fun u ↦ lpNorm_nonneg m hm p _
        have hrhs :
            ∫⁻ u, eLpNorm (fun x ↦ H j (u, x)) (ENNReal.ofReal p) μ ∂μ =
              ENNReal.ofReal (∫ u, lpNorm m hm p (fun x ↦ H j (u, x)) ∂μ) := by
          rw [ofReal_integral_eq_lintegral_ofReal (hH_int j) hpos_ae]
          refine lintegral_congr fun u ↦ ?_
          rw [lpNorm_def, ENNReal.ofReal_toReal (hH_fib j u).eLpNorm_ne_top]
        rw [hrhs]
        exact ENNReal.ofReal_lt_top
      refine lt_of_le_of_lt ?_ hfin
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hof0 hofTop hsm_int, ENNReal.toReal_ofReal hp0.le]
      have hpt :
          ∫⁻ x, ‖∫ u, H j (u, x) ∂μ‖ₑ ^ p ∂μ ≤
            ∫⁻ x, (∫⁻ u, ‖H j (u, x)‖ₑ ∂μ) ^ p ∂μ :=
        lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) hp0.le
      calc
        (∫⁻ x, ‖∫ u, H j (u, x) ∂μ‖ₑ ^ p ∂μ) ^ (1 / p)
            ≤ (∫⁻ x, (∫⁻ u, ‖H j (u, x)‖ₑ ∂μ) ^ p ∂μ) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hpt (by positivity)
        _ ≤ ∫⁻ u, (∫⁻ x, ‖H j (u, x)‖ₑ ^ p ∂μ) ^ (1 / p) ∂μ := hmink
        _ = ∫⁻ u, eLpNorm (fun x ↦ H j (u, x)) (ENNReal.ofReal p) μ ∂μ := by
          refine lintegral_congr fun u ↦ ?_
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hof0 hofTop (hH_fib j u).aestronglyMeasurable,
            ENNReal.toReal_ofReal hp0.le]
    exact hlt_top
  have hmain :
      (m n : ℝ) *
          lpNorm m hm p (fun x ↦ ∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂μ) ≤
        (m n : ℝ) * ((∫ u, ‖g u‖ ∂μ) * modContLp m hm p f (radix m n : ℝ)⁻¹) := by
    have hsm :
        (fun x ↦ (m n : ℂ) * ∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂μ) =
          ((m n : ℂ) • fun x ↦ ∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂μ) := rfl
    calc
      (m n : ℝ) *
          lpNorm m hm p (fun x ↦ ∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂μ)
          = lpNorm m hm p
              ((m n : ℂ) • fun x ↦ ∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂μ) := by
        rw [lpNorm_smul, Complex.norm_natCast]
      _ = lpNorm m hm p (fun x ↦ ∑ j ∈ Finset.range (m n), ∫ u, H j (u, x) ∂μ) := by
        rw [← hsm, havg]
      _ ≤ ∑ j ∈ Finset.range (m n), lpNorm m hm p (fun x ↦ ∫ u, H j (u, x) ∂μ) :=
        lpNorm_sum_le hm hp (Finset.range (m n)) fun j _ ↦ hterm_mem j
      _ ≤ ∑ j ∈ Finset.range (m n), ∫ u, lpNorm m hm p (fun x ↦ H j (u, x)) ∂μ :=
        Finset.sum_le_sum fun j _ ↦
          lpNorm_integral_le hm hp (hH_meas j) (ae_of_all _ (hH_fib j)) (hH_int j)
      _ ≤ ∑ _ ∈ Finset.range (m n), ∫ u, ‖g u‖ * modContLp m hm p f (radix m n : ℝ)⁻¹ ∂μ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact integral_mono (hH_int j)
          ((hg.integrable hm).norm.mul_const _) (hH_int_fib j)
      _ = (m n : ℝ) * ((∫ u, ‖g u‖ ∂μ) * modContLp m hm p f (radix m n : ℝ)⁻¹) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, integral_mul_const]
  have hsharp :
      lpNorm m hm p (fun x ↦ ∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂μ) ≤
        (∫ u, ‖g u‖ ∂μ) * modContLp m hm p f (radix m n : ℝ)⁻¹ :=
    le_of_mul_le_mul_left hmain (Nat.cast_pos.2 hmn_pos)
  have h1_le : (1 : ℝ) ≤ m n := by exact_mod_cast le_trans (by omega) (hm n)
  calc
    lpNorm m hm p (fun x ↦ ∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂μ)
        = 1 * lpNorm m hm p (fun x ↦ ∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂μ) :=
      (one_mul _).symm
    _ ≤ (m n : ℝ) * ((∫ u, ‖g u‖ ∂μ) * modContLp m hm p f (radix m n : ℝ)⁻¹) :=
      mul_le_mul h1_le hsharp (lpNorm_nonneg m hm p _) (by positivity)
    _ = (m n : ℝ) * (∫ u, ‖g u‖ ∂μ) * modContLp m hm p f (radix m n : ℝ)⁻¹ := by ring

/-- Blahota--Nagy uniform shift-integral estimate: for `1 ≤ q ≤ m n - 1`, `g` a Vilenkin
polynomial of order `radix m n`, and `f : C(Group m, ℂ)`:
`∀ x, ‖∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂μ‖`
`≤ (m n : ℝ) * (∫ u, ‖g u‖ ∂μ) * modContC m f (radix m n : ℝ)⁻¹`. -/
theorem norm_integral_rademacher_mul_poly_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (n q : ℕ)
    (hq1 : 1 ≤ q) (hq2 : q ≤ m n - 1) {g : Group m → ℂ} (hg : IsVilenkinPoly m (radix m n) g)
    (f : C(Group m, ℂ)) (x : Group m) :
    ‖∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂haarMeasure m hm‖ ≤
      (m n : ℝ) * (∫ u, ‖g u‖ ∂haarMeasure m hm) * modContC m f (radix m n : ℝ)⁻¹ := by
  let μ := haarMeasure m hm
  let e := basisElem m n
  have hmn_pos : 0 < m n := lt_of_lt_of_le (by omega) (hm n)
  have hg_cont : Continuous g := hg.continuous
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨(lt_of_lt_of_le (by omega) (hm k)).ne'⟩
  have : ∀ k, Finite (ZMod (m k)) := fun k ↦ inferInstance
  have : CompactSpace (Group m) := Pi.compactSpace
  have : ∀ k, BorelSpace (ZMod (m k)) := fun k ↦ ⟨borel_eq_top_of_discrete.symm⟩
  have : BorelSpace (Group m) := Pi.borelSpace
  obtain ⟨Mg, hMg⟩ := bddAbove_range_norm_continuous hm ⟨g, hg_cont⟩
  obtain ⟨Mf, hMf⟩ := bddAbove_range_norm_continuous hm f
  have hint_shift : ∀ j : ℕ,
      Integrable (fun u ↦ rademacher m n (u + j • e) ^ q * g u * (f (x - u - j • e) - f x)) μ :=
    fun j ↦ by
      have hcont : Continuous
          (fun u ↦ rademacher m n (u + j • e) ^ q * g u * (f (x - u - j • e) - f x)) := by
        refine ((((continuous_rademacher m n).comp (continuous_add_const _)).pow q).mul
          hg_cont).mul ?_
        exact (f.continuous.comp ((continuous_const.sub continuous_id).sub continuous_const)).sub
          continuous_const
      refine Integrable.of_bound hcont.aestronglyMeasurable (Mg * (Mf + Mf))
        (ae_of_all _ fun u ↦ ?_)
      rw [norm_mul, norm_mul, norm_pow, norm_rademacher, one_pow, one_mul]
      refine mul_le_mul (hMg ⟨u, rfl⟩) ?_ (norm_nonneg _) ?_
      · exact (norm_sub_le _ _).trans (add_le_add (hMf ⟨_, rfl⟩) (hMf ⟨_, rfl⟩))
      · exact le_trans (norm_nonneg _) (hMg ⟨u, rfl⟩)
  have havg :
      (m n : ℂ) * ∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂μ =
        ∫ u, ∑ j ∈ Finset.range (m n),
          rademacher m n (u + j • e) ^ q * g u * (f (x - u - j • e) - f (x - u)) ∂μ := by
    have hshift :
        ∀ j ∈ Finset.range (m n),
          (∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂μ) =
            ∫ u, rademacher m n (u + j • e) ^ q * g u * (f (x - u - j • e) - f x) ∂μ :=
      fun j _ ↦ by
        rw [← integral_add_left_eq_self hm _ (j • e)]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only
        have hcomm : j • e + u = u + j • e := add_comm _ _
        rw [hcomm, poly_add_nsmul_basisElem hm hg j u, sub_add_eq_sub_sub]
    calc
      (m n : ℂ) * ∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂μ
          = ∑ _ ∈ Finset.range (m n), ∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂μ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ j ∈ Finset.range (m n),
            ∫ u, rademacher m n (u + j • e) ^ q * g u * (f (x - u - j • e) - f x) ∂μ :=
        Finset.sum_congr rfl hshift
      _ = ∫ u, ∑ j ∈ Finset.range (m n),
            rademacher m n (u + j • e) ^ q * g u * (f (x - u - j • e) - f x) ∂μ :=
        (integral_finsetSum _ fun j _ ↦ hint_shift j).symm
      _ = ∫ u, ∑ j ∈ Finset.range (m n),
            rademacher m n (u + j • e) ^ q * g u * (f (x - u - j • e) - f (x - u)) ∂μ := by
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only
        have hsplit :
            (∑ j ∈ Finset.range (m n),
              rademacher m n (u + j • e) ^ q * g u * (f (x - u - j • e) - f x)) =
              (∑ j ∈ Finset.range (m n),
                rademacher m n (u + j • e) ^ q * g u * (f (x - u - j • e) - f (x - u))) +
                (∑ j ∈ Finset.range (m n), rademacher m n (u + j • e) ^ q) *
                  g u * (f (x - u) - f x) := by
          rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hsplit, sum_rademacher_shift_pow_eq_zero hm hq1 hq2 u, zero_mul, zero_mul, add_zero]
  have hpt :
      ∀ u : Group m,
        ‖∑ j ∈ Finset.range (m n),
            rademacher m n (u + j • e) ^ q * g u * (f (x - u - j • e) - f (x - u))‖ ≤
          (m n : ℝ) * (‖g u‖ * modContC m f (radix m n : ℝ)⁻¹) := fun u ↦ by
    calc
      ‖∑ j ∈ Finset.range (m n),
          rademacher m n (u + j • e) ^ q * g u * (f (x - u - j • e) - f (x - u))‖
          ≤ ∑ j ∈ Finset.range (m n),
              ‖rademacher m n (u + j • e) ^ q * g u * (f (x - u - j • e) - f (x - u))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range (m n), ‖g u‖ * modContC m f (radix m n : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, norm_mul, norm_pow, norm_rademacher, one_pow, one_mul]
        exact mul_le_mul_of_nonneg_left
          (norm_sub_translate_le_modContC hm f (groupNorm_neg_nsmul_basisElem_lt hm n j) (x - u))
          (norm_nonneg _)
      _ = (m n : ℝ) * (‖g u‖ * modContC m f (radix m n : ℝ)⁻¹) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmain :
      (m n : ℝ) * ‖∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂μ‖ ≤
        (m n : ℝ) * ((∫ u, ‖g u‖ ∂μ) * modContC m f (radix m n : ℝ)⁻¹) := by
    calc
      (m n : ℝ) * ‖∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂μ‖
          = ‖(m n : ℂ) * ∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂μ‖ := by
        rw [norm_mul, Complex.norm_natCast]
      _ = ‖∫ u, ∑ j ∈ Finset.range (m n),
            rademacher m n (u + j • e) ^ q * g u * (f (x - u - j • e) - f (x - u)) ∂μ‖ := by
        rw [havg]
      _ ≤ ∫ u, ‖∑ j ∈ Finset.range (m n),
            rademacher m n (u + j • e) ^ q * g u * (f (x - u - j • e) - f (x - u))‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ u, (m n : ℝ) * (‖g u‖ * modContC m f (radix m n : ℝ)⁻¹) ∂μ := by
        refine integral_mono ?_ (((hg.integrable hm).norm.mul_const _).const_mul _) hpt
        have hcont_sum : Continuous (fun u ↦ ∑ j ∈ Finset.range (m n),
            rademacher m n (u + j • e) ^ q * g u * (f (x - u - j • e) - f (x - u))) := by
          refine continuous_finsetSum _ fun j _ ↦ ?_
          refine (((continuous_rademacher m n).comp (continuous_add_const _)).pow q).mul hg_cont
            |>.mul ?_
          exact (f.continuous.comp ((continuous_const.sub continuous_id).sub continuous_const)).sub
            (f.continuous.comp (continuous_const.sub continuous_id))
        exact hcont_sum.norm.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      _ = (m n : ℝ) * ((∫ u, ‖g u‖ ∂μ) * modContC m f (radix m n : ℝ)⁻¹) := by
        rw [integral_const_mul, integral_mul_const]
  have hsharp :
      ‖∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂μ‖ ≤
        (∫ u, ‖g u‖ ∂μ) * modContC m f (radix m n : ℝ)⁻¹ :=
    le_of_mul_le_mul_left hmain (Nat.cast_pos.2 hmn_pos)
  have h1_le : (1 : ℝ) ≤ m n := by exact_mod_cast le_trans (by omega) (hm n)
  calc
    ‖∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂μ‖
        = 1 * ‖∫ u, rademacher m n u ^ q * g u * (f (x - u) - f x) ∂μ‖ := (one_mul _).symm
    _ ≤ (m n : ℝ) * ((∫ u, ‖g u‖ ∂μ) * modContC m f (radix m n : ℝ)⁻¹) :=
      mul_le_mul h1_le hsharp (norm_nonneg _) (by positivity)
    _ = (m n : ℝ) * (∫ u, ‖g u‖ ∂μ) * modContC m f (radix m n : ℝ)⁻¹ := by ring

end Vilenkin
