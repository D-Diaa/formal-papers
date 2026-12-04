/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.ExtendedTangentCone.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.VariationalAnalysis.ExtendedTangentCone.Calculus
import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Asymptotic Slices, Order Expansion, and Concrete Witnesses

This module develops horizon-ray characterizations of the asymptotic slice `T^k_⊤`, order-expansion
embeddings into order `(k - 1) * m + 1`, and concrete sharpness witnesses on
`EuclideanSpace ℝ (Fin 2)`:

1. **Horizon ray characterization of `extendedTangentSlice k ⊤`**:
   forward and converse sequential characterizations of the asymptotic slice via vanishing positive
   scales `γ n > 0` with `γ n • wseq n → w`, `TendstoHorizon wseq (horizonDir w hw)`, and the
   normed equivalence `Tendsto (fun n ↦ t n * ‖wseq n‖) atTop (𝓝 0)` for `w ≠ 0`.
2. **Order-expansion embedding (`PaperLib.VariationalAnalysis.dilateDirs`)**:
   embedding directions `h : Fin (k - 1) → E` into `Fin ((k - 1) * m) → E` by padding `m - 1`
   zeros before each component, yielding `T^k_α ⊆ T^{(k-1)m+1}_0` (`α ≠ ⊤`) and
   `T^{(k-1)m+1}_α ⊆ T^k_⊤` (`α ≠ 0`), together with `m = 2` specializations.
3. **Concrete witnesses on `EuclideanSpace ℝ (Fin 2)`**:
   the semicubic cusp `cuspSet` where `properTangentSet 2 = ∅` while
   `extendedTangentSlice 2 ⊤ = {w | 0 ≤ w 0}` is nonempty (positive `(1, 0)` and negative
   `(-1, 0)` witnesses), and the unit parabola `unitParabolaSet` witnessing exact `β ^ k` slice
   scaling under `h ↦ 2 • h`.

## Main declarations

- `PaperLib.VariationalAnalysis.exists_tendsto_smul_of_mem_extendedTangentSlice_top`,
  `PaperLib.VariationalAnalysis.exists_tendstoHorizon_of_mem_extendedTangentSlice_top`,
  `PaperLib.VariationalAnalysis.mem_extendedTangentSlice_top_of_tendsto_smul`,
  `PaperLib.VariationalAnalysis.mem_extendedTangentSlice_top_of_tendstoHorizon`,
  `PaperLib.VariationalAnalysis.mem_extendedTangentSlice_top_iff_exists_tendstoHorizon`.
- `PaperLib.VariationalAnalysis.dilateDirs`, `PaperLib.VariationalAnalysis.dilateDirs_def`,
  `PaperLib.VariationalAnalysis.dilateDirs_apply`,
  `PaperLib.VariationalAnalysis.extendedTangentSlice_subset_mul_slice_zero`,
  `PaperLib.VariationalAnalysis.extendedTangentSlice_mul_subset_top`,
  `PaperLib.VariationalAnalysis.extendedTangentSlice_subset_two_mul_slice_zero`,
  `PaperLib.VariationalAnalysis.extendedTangentSlice_two_mul_subset_top`.
- `PaperLib.VariationalAnalysis.cuspSet`, `PaperLib.VariationalAnalysis.cuspSet_def`,
  `PaperLib.VariationalAnalysis.mem_cuspSet_iff`,
  `PaperLib.VariationalAnalysis.euclideanSingle_one_mem_posTangentConeAt_cuspSet`,
  `PaperLib.VariationalAnalysis.properTangentSet_two_cuspSet_empty`,
  `PaperLib.VariationalAnalysis.mem_extendedTangentSlice_two_top_cuspSet_iff`,
  `PaperLib.VariationalAnalysis.euclideanSingle_zero_mem_extendedTangentSlice_two_top_cuspSet`,
  `PaperLib.VariationalAnalysis`
  `.neg_euclideanSingle_zero_notMem_extendedTangentSlice_two_top_cuspSet`.
- `PaperLib.VariationalAnalysis.unitParabolaSet`,
  `PaperLib.VariationalAnalysis.unitParabolaSet_def`,
  `PaperLib.VariationalAnalysis.mem_unitParabolaSet_iff`,
  `PaperLib.VariationalAnalysis.euclideanSingle_one_mem_properTangentSet_two_unitParabolaSet`,
  `PaperLib.VariationalAnalysis.four_smul_mem_extendedTangentSlice_two_one_unitParabolaSet`,
  `PaperLib.VariationalAnalysis`
  `.euclideanSingle_one_notMem_extendedTangentSlice_two_one_unitParabolaSet`,
  `PaperLib.VariationalAnalysis`
  `.euclideanSingle_one_mem_extendedTangentSlice_two_four_unitParabolaSet`.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology Pointwise ENNReal

namespace PaperLib.VariationalAnalysis

/-! ### Horizon ray characterization of the asymptotic slice `T^k_⊤` -/

section HorizonSlice

section Topological

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]

omit [ContinuousSMul ℝ E] in
/-- Forward sequential scaling characterization of the asymptotic slice `extendedTangentSlice k ⊤`:
every `w ∈ extendedTangentSlice k ⊤ S x h` is approached via `γ n • wseq n → w` with `t n > 0`,
`γ n > 0`, `t n → 0`, `γ n → 0`, `t n / γ n → 0`, and
`x + ∑ t_n^{j+1} h_j + t_n^k wseq_n ∈ S`. -/
theorem exists_tendsto_smul_of_mem_extendedTangentSlice_top {k : ℕ} {S : Set E} {x : E}
    {h : Fin (k - 1) → E} {w : E} (hw : w ∈ extendedTangentSlice k ⊤ S x h) :
    1 ≤ k ∧ ∃ (t γ : ℕ → ℝ) (wseq : ℕ → E), (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
      (∀ n, 0 < γ n) ∧ Tendsto γ atTop (𝓝 0) ∧ Tendsto (fun n ↦ t n / γ n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ γ n • wseq n) atTop (𝓝 w) ∧
      ∀ n, x + (∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) + (t n) ^ k • wseq n ∈ S := by
  rcases mem_extendedTangentSlice_top_iff.mp hw with
    ⟨hk, t, τ, w', htpos, ht0, hτpos, hτ0, hrat, hw', hS⟩
  refine ⟨hk, t, fun n ↦ t n / τ n, fun n ↦ (τ n / t n) • w' n, htpos, ht0,
    fun n ↦ div_pos (htpos n) (hτpos n), ?_, ?_, ?_, fun n ↦ ?_⟩
  · have hinv : (fun n ↦ t n / τ n) = fun n ↦ (τ n / t n)⁻¹ := by
      ext n
      rw [inv_div]
    rw [hinv]
    exact tendsto_inv_atTop_zero.comp hrat
  · have hdiv : (fun n ↦ t n / (t n / τ n)) = τ := by
      ext n
      field_simp [(htpos n).ne', (hτpos n).ne']
    rwa [hdiv]
  · refine hw'.congr fun n ↦ ?_
    rw [smul_smul]
    field_simp [(htpos n).ne', (hτpos n).ne']
    rw [one_smul]
  · have hcoeff : (t n) ^ k * (τ n / t n) = (t n) ^ (k - 1) * τ n := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      field_simp [(htpos n).ne']
    have hsmul : (t n) ^ k • ((τ n / t n) • w' n) = ((t n) ^ (k - 1) * τ n) • w' n := by
      rw [smul_smul, hcoeff]
    rw [hsmul]
    exact hS n

/-- Forward horizon-ray characterization for nonzero vectors in `extendedTangentSlice k ⊤`:
if `w ≠ 0` lies in `extendedTangentSlice k ⊤ S x h`, then there exist `t n > 0` tending to `0`
and a sequence `wseq` converging to `horizonDir w hw` such that
`x + ∑ t_n^{j+1} h_j + t_n^k wseq_n ∈ S`. -/
theorem exists_tendstoHorizon_of_mem_extendedTangentSlice_top {k : ℕ} {S : Set E} {x : E}
    {h : Fin (k - 1) → E} {w : E} (hw_ne : w ≠ 0)
    (hw : w ∈ extendedTangentSlice k ⊤ S x h) :
    1 ≤ k ∧ ∃ (t : ℕ → ℝ) (wseq : ℕ → E), (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
      TendstoHorizon wseq (horizonDir w hw_ne) ∧
      ∀ n, x + (∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) + (t n) ^ k • wseq n ∈ S := by
  rcases exists_tendsto_smul_of_mem_extendedTangentSlice_top hw with
    ⟨hk, t, γ, wseq, htpos, ht0, hγpos, hγ0, -, hγw, hS⟩
  exact ⟨hk, t, wseq, htpos, ht0, (tendstoHorizon_horizonDir_iff hw_ne).mpr ⟨γ, hγpos, hγ0, hγw⟩,
    hS⟩

omit [ContinuousSMul ℝ E] in
/-- Converse sequential scaling criterion for the asymptotic slice `extendedTangentSlice k ⊤`. -/
theorem mem_extendedTangentSlice_top_of_tendsto_smul {k : ℕ} (hk : 1 ≤ k) {S : Set E} {x : E}
    {h : Fin (k - 1) → E} {w : E} {t γ : ℕ → ℝ} {wseq : ℕ → E}
    (htpos : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (hγpos : ∀ n, 0 < γ n) (hγ0 : Tendsto γ atTop (𝓝 0))
    (htγ : Tendsto (fun n ↦ t n / γ n) atTop (𝓝 0))
    (hγw : Tendsto (fun n ↦ γ n • wseq n) atTop (𝓝 w))
    (hS : ∀ n, x + (∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) + (t n) ^ k • wseq n ∈ S) :
    w ∈ extendedTangentSlice k ⊤ S x h := by
  refine mem_extendedTangentSlice_top_iff.mpr
    ⟨hk, t, fun n ↦ t n / γ n, fun n ↦ γ n • wseq n, htpos, ht0,
      fun n ↦ div_pos (htpos n) (hγpos n), htγ, ?_, hγw, fun n ↦ ?_⟩
  · have hdiv : (fun n ↦ (t n / γ n) / t n) = fun n ↦ (γ n)⁻¹ := by
      ext n
      field_simp [(htpos n).ne', (hγpos n).ne']
    rw [hdiv]
    exact tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ hγ0 (Eventually.of_forall hγpos))
  · have hcoeff : (t n) ^ (k - 1) * (t n / γ n) * γ n = (t n) ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      field_simp [(hγpos n).ne']
    have hsmul : ((t n) ^ (k - 1) * (t n / γ n)) • (γ n • wseq n) = (t n) ^ k • wseq n := by
      rw [smul_smul, hcoeff]
    rw [hsmul]
    exact hS n

end Topological

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Converse horizon-ray criterion for nonzero vectors in a real normed space: if `w ≠ 0`,
`wseq` converges to `horizonDir w hw_ne`, `t n > 0`, `t n → 0`, `t n * ‖wseq n‖ → 0`, and
`x + ∑ t_n^{j+1} h_j + t_n^k wseq_n ∈ S`, then `w ∈ extendedTangentSlice k ⊤ S x h`. -/
theorem mem_extendedTangentSlice_top_of_tendstoHorizon {k : ℕ} (hk : 1 ≤ k) {S : Set E} {x : E}
    {h : Fin (k - 1) → E} {w : E} (hw_ne : w ≠ 0) {t : ℕ → ℝ} {wseq : ℕ → E}
    (htpos : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0))
    (hhoriz : TendstoHorizon wseq (horizonDir w hw_ne))
    (htw : Tendsto (fun n ↦ t n * ‖wseq n‖) atTop (𝓝 0))
    (hS : ∀ n, x + (∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) + (t n) ^ k • wseq n ∈ S) :
    w ∈ extendedTangentSlice k ⊤ S x h := by
  rcases (tendstoHorizon_horizonDir_iff hw_ne).mp hhoriz with ⟨γ, hγpos, hγ0, hγw⟩
  have hnorm_lim : Tendsto (fun n ↦ γ n * ‖wseq n‖) atTop (𝓝 ‖w‖) := by
    have hn := hγw.norm
    refine hn.congr fun n ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (hγpos n).le]
  have hdiv : Tendsto (fun n ↦ (t n * ‖wseq n‖) / (γ n * ‖wseq n‖)) atTop (𝓝 (0 / ‖w‖)) :=
    htw.div hnorm_lim (norm_ne_zero_iff.mpr hw_ne)
  rw [zero_div] at hdiv
  have hne0 : ∀ᶠ n in atTop, ‖wseq n‖ ≠ 0 := by
    filter_upwards [hnorm_lim.eventually (Ioi_mem_nhds (norm_pos_iff.mpr hw_ne))] with n hn
    intro h0
    rw [h0, mul_zero] at hn
    exact lt_irrefl 0 hn
  have htγ : Tendsto (fun n ↦ t n / γ n) atTop (𝓝 0) := by
    refine hdiv.congr' ?_
    filter_upwards [hne0] with n hn
    field_simp [hn, (hγpos n).ne']
  exact mem_extendedTangentSlice_top_of_tendsto_smul hk htpos ht0 hγpos hγ0 htγ hγw hS

/-- Complete horizon-ray equivalence for nonzero elements of `extendedTangentSlice k ⊤` in a real
normed space. -/
theorem mem_extendedTangentSlice_top_iff_exists_tendstoHorizon {k : ℕ} {S : Set E} {x : E}
    {h : Fin (k - 1) → E} {w : E} (hw_ne : w ≠ 0) :
    w ∈ extendedTangentSlice k ⊤ S x h ↔
      1 ≤ k ∧ ∃ (t : ℕ → ℝ) (wseq : ℕ → E), (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
        TendstoHorizon wseq (horizonDir w hw_ne) ∧
        Tendsto (fun n ↦ t n * ‖wseq n‖) atTop (𝓝 0) ∧
        ∀ n, x + (∑ j : Fin (k - 1), (t n) ^ (j.val + 1) • h j) + (t n) ^ k • wseq n ∈ S := by
  constructor
  · intro hw
    rcases exists_tendsto_smul_of_mem_extendedTangentSlice_top hw with
      ⟨hk, t, γ, wseq, htpos, ht0, hγpos, hγ0, htγ, hγw, hS⟩
    have hnorm : Tendsto (fun n ↦ t n * ‖wseq n‖) atTop (𝓝 (0 : ℝ)) := by
      have hmul := htγ.mul hγw.norm
      rw [zero_mul] at hmul
      refine hmul.congr fun n ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (hγpos n).le]
      field_simp [(hγpos n).ne']
    exact ⟨hk, t, wseq, htpos, ht0,
      (tendstoHorizon_horizonDir_iff hw_ne).mpr ⟨γ, hγpos, hγ0, hγw⟩, hnorm, hS⟩
  · rintro ⟨hk, t, wseq, htpos, ht0, hhoriz, htw, hS⟩
    exact mem_extendedTangentSlice_top_of_tendstoHorizon hk hw_ne htpos ht0 hhoriz htw hS

end Normed

end HorizonSlice

/-! ### Order-expansion embeddings -/

section OrderExpansion

/-- Pad a tuple `h : Fin (k - 1) → E` by `m - 1` zeros before each coordinate to form a tuple of
length `(k - 1) * m` corresponding to order `(k - 1) * m + 1`. -/
def dilateDirs {E : Type*} [Zero E] (k m : ℕ) (h : Fin (k - 1) → E) :
    Fin ((k - 1) * m) → E :=
  fun j ↦ if (j.val + 1) % m = 0 then
    h ⟨j.val / m, Nat.div_lt_of_lt_mul (mul_comm (k - 1) m ▸ j.isLt)⟩
  else 0

lemma dilateDirs_def {E : Type*} [Zero E] (k m : ℕ) (h : Fin (k - 1) → E) :
    dilateDirs k m h =
      fun j ↦ if (j.val + 1) % m = 0 then
        h ⟨j.val / m, Nat.div_lt_of_lt_mul (mul_comm (k - 1) m ▸ j.isLt)⟩
      else 0 :=
  by rfl

@[simp, grind =]
lemma dilateDirs_apply {E : Type*} [Zero E] (k m : ℕ) (h : Fin (k - 1) → E)
    (j : Fin ((k - 1) * m)) :
    dilateDirs k m h j =
      if (j.val + 1) % m = 0 then
        h ⟨j.val / m, Nat.div_lt_of_lt_mul (mul_comm (k - 1) m ▸ j.isLt)⟩
      else 0 :=
  by rfl

/-- Evaluating `dilateDirs k m h` on the zero tuple yields `0`. -/
@[simp]
theorem dilateDirs_zero {E : Type*} [Zero E] (k m : ℕ) :
    dilateDirs k m (0 : Fin (k - 1) → E) = 0 := by
  ext j
  simp

private lemma sum_dilateDirs {E : Type*} [AddCommGroup E] [Module ℝ E] {k m : ℕ} (hm : 1 ≤ m)
    (t : ℝ) (h : Fin (k - 1) → E) :
    ∑ j : Fin ((k - 1) * m), t ^ (j.val + 1) • dilateDirs k m h j =
      ∑ r : Fin (k - 1), (t ^ m) ^ (r.val + 1) • h r := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin ((k - 1) * m)))
    (fun j ↦ (j.val + 1) % m = 0)]
  have hzero :
      ∑ j ∈ Finset.univ.filter (fun j : Fin ((k - 1) * m) ↦ ¬ (j.val + 1) % m = 0),
          t ^ (j.val + 1) • dilateDirs k m h j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hnot : (j.val + 1) % m ≠ 0 := (Finset.mem_filter.mp hj).2
    rw [dilateDirs_apply, ite_eq_right_iff.mpr fun heq ↦ absurd heq hnot, smul_zero]
  rw [hzero, add_zero]
  refine Finset.sum_nbij'
    (fun j : Fin ((k - 1) * m) ↦
      ⟨j.val / m, Nat.div_lt_of_lt_mul (mul_comm (k - 1) m ▸ j.isLt)⟩)
    (fun r : Fin (k - 1) ↦ ⟨r.val * m + (m - 1), by
      have hr := r.isLt
      have hmul : (r.val + 1) * m ≤ (k - 1) * m := Nat.mul_le_mul_right m hr
      have hlt : r.val * m + (m - 1) < (r.val + 1) * m := by
        calc
          r.val * m + (m - 1) < r.val * m + m := by omega
          _ = (r.val + 1) * m := by ring
      exact lt_of_lt_of_le hlt hmul⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_univ _
  · intro r _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have heq : (r.val * m + (m - 1)) + 1 = (r.val + 1) * m := by
      calc
        r.val * m + (m - 1) + 1 = r.val * m + ((m - 1) + 1) := by ring
        _ = r.val * m + m := by rw [Nat.sub_add_cancel hm]
        _ = (r.val + 1) * m := by ring
    rw [heq, Nat.mul_mod_left]
  · intro j hj
    have hmod : (j.val + 1) % m = 0 := (Finset.mem_filter.mp hj).2
    have hdvd : m ∣ j.val + 1 := Nat.dvd_of_mod_eq_zero hmod
    rcases hdvd with ⟨q, hq⟩
    have hqpos : 1 ≤ q := by
      by_contra hq0
      have : q = 0 := by omega
      rw [this, mul_zero] at hq
      omega
    have hj_eq : j.val = m * (q - 1) + (m - 1) := by
      have hm1 : m * q = m * (q - 1) + m := by
        calc
          m * q = m * ((q - 1) + 1) := by rw [Nat.sub_add_cancel hqpos]
          _ = m * (q - 1) + m := by ring
      omega
    have hdiv_eq : j.val / m = q - 1 := by
      rw [hj_eq, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : m - 1 < m), add_zero]
    ext
    dsimp only
    rw [hdiv_eq, mul_comm (q - 1) m, ← hj_eq]
  · intro r _
    ext
    dsimp only
    rw [mul_comm r.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : m - 1 < m), add_zero]
  · intro j hj
    have hmod : (j.val + 1) % m = 0 := (Finset.mem_filter.mp hj).2
    rw [dilateDirs_apply, ite_eq_left_iff.mpr fun hne ↦ absurd hmod hne]
    have hdvd : m ∣ j.val + 1 := Nat.dvd_of_mod_eq_zero hmod
    rcases hdvd with ⟨q, hq⟩
    have hqpos : 1 ≤ q := by
      by_contra hq0
      have : q = 0 := by omega
      rw [this, mul_zero] at hq
      omega
    have hj_eq : j.val = m * (q - 1) + (m - 1) := by
      have hm1 : m * q = m * (q - 1) + m := by
        calc
          m * q = m * ((q - 1) + 1) := by rw [Nat.sub_add_cancel hqpos]
          _ = m * (q - 1) + m := by ring
      omega
    have hdiv_eq : j.val / m = q - 1 := by
      rw [hj_eq, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : m - 1 < m), add_zero]
    have hexp : j.val + 1 = m * (j.val / m + 1) := by
      rw [hq, hdiv_eq, Nat.sub_add_cancel hqpos]
    rw [hexp, pow_mul]

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Order-expansion embedding into the `0`-slice: for `2 ≤ m` and `α ≠ ⊤`,
`extendedTangentSlice k α S x h ⊆ extendedTangentSlice ((k - 1) * m + 1) 0 S x (dilateDirs k m h)`.
-/
theorem extendedTangentSlice_subset_mul_slice_zero {k m : ℕ} (hm : 2 ≤ m)
    {α : ℝ≥0∞} (hα : α ≠ ⊤) (S : Set E) (x : E) (h : Fin (k - 1) → E) :
    extendedTangentSlice k α S x h ⊆
      extendedTangentSlice ((k - 1) * m + 1) 0 S x (dilateDirs k m h) := by
  intro w hw
  have hcoe : ENNReal.ofReal α.toReal = α := ENNReal.ofReal_toReal hα
  rw [← hcoe] at hw
  rcases (mem_extendedTangentSlice_ofReal_iff_seq ENNReal.toReal_nonneg).mp hw with
    ⟨-, t, τ, wseq, htpos, ht0, hτpos, hτ0, hrat, hwseq, hS⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let t' : ℕ → ℝ := fun n ↦ (t n) ^ ((m : ℝ)⁻¹)
  have ht'_pos : ∀ n, 0 < t' n := fun n ↦ Real.rpow_pos_of_pos (htpos n) (m : ℝ)⁻¹
  have ht'_pow : ∀ n, (t' n) ^ m = t n := fun n ↦ by
    dsimp only [t']
    rw [← Real.rpow_natCast, ← Real.rpow_mul (htpos n).le, inv_mul_cancel₀ hm_pos.ne',
      Real.rpow_one]
  have ht'_0 : Tendsto t' atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ r ^ ((m : ℝ)⁻¹)) 0 :=
      Real.continuousAt_rpow_const 0 (m : ℝ)⁻¹ (Or.inr (inv_pos.mpr hm_pos).le)
    simpa only [Function.comp_def, Real.zero_rpow (inv_pos.mpr hm_pos).ne'] using
      hcont.tendsto.comp ht0
  refine mem_extendedTangentSlice_zero_iff.mpr
    ⟨by omega, t', τ, wseq, ht'_pos, ht'_0, hτpos, hτ0, ?_, hwseq, fun n ↦ ?_⟩
  · have hdiv : (fun n ↦ τ n / t' n) = fun n ↦ (τ n / t n) * (t' n) ^ (m - 1) := by
      ext n
      have htn_eq : t n = (t' n) ^ (m - 1) * t' n := by
        rw [← ht'_pow n]
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      rw [htn_eq]
      have h1 : t' n ≠ 0 := (ht'_pos n).ne'
      have h2 : (t' n) ^ (m - 1) ≠ 0 := (pow_pos (ht'_pos n) (m - 1)).ne'
      field_simp [h1, h2]
    rw [hdiv]
    have hpow0 : Tendsto (fun n ↦ (t' n) ^ (m - 1)) atTop (𝓝 (0 : ℝ)) := by
      simpa [zero_pow (by omega : m - 1 ≠ 0)] using ht'_0.pow (m - 1)
    simpa only [mul_zero] using hrat.mul hpow0
  · have hsum_eq :
        ∑ j : Fin (((k - 1) * m + 1) - 1), (t' n) ^ (j.val + 1) • dilateDirs k m h j =
          ∑ r : Fin (k - 1), (t n) ^ (r.val + 1) • h r := by
      change ∑ j : Fin ((k - 1) * m), (t' n) ^ (j.val + 1) • dilateDirs k m h j = _
      rw [sum_dilateDirs (by omega), ht'_pow n]
    have hpow_eq : (t' n) ^ (((k - 1) * m + 1) - 1) = (t n) ^ (k - 1) := by
      change (t' n) ^ ((k - 1) * m) = (t n) ^ (k - 1)
      rw [mul_comm, pow_mul, ht'_pow n]
    rw [hsum_eq, hpow_eq]
    exact hS n

/-- Order-expansion embedding from order `(k - 1) * m + 1` into the asymptotic slice `T^k_⊤`:
for `1 ≤ k`, `2 ≤ m`, and `α ≠ 0`,
`extendedTangentSlice ((k - 1) * m + 1) α S x (dilateDirs k m h) ⊆ extendedTangentSlice k ⊤ S x h`.
-/
theorem extendedTangentSlice_mul_subset_top {k m : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m)
    {α : ℝ≥0∞} (hα : α ≠ 0) (S : Set E) (x : E) (h : Fin (k - 1) → E) :
    extendedTangentSlice ((k - 1) * m + 1) α S x (dilateDirs k m h) ⊆
      extendedTangentSlice k ⊤ S x h := by
  intro w hw
  rcases mem_extendedTangentSlice_iff.mp hw with
    ⟨-, t, τ, wseq, htpos, ht0, hτpos, hτ0, hrat, hwseq, hS⟩
  refine mem_extendedTangentSlice_iff.mpr
    ⟨hk, fun n ↦ (t n) ^ m, τ, wseq, fun n ↦ pow_pos (htpos n) m, ?_, hτpos, hτ0, ?_, hwseq,
      fun n ↦ ?_⟩
  · simpa [zero_pow (by omega : m ≠ 0)] using ht0.pow m
  · have hdiv : (fun n ↦ ENNReal.ofReal (τ n / (t n) ^ m)) =
        fun n ↦ ENNReal.ofReal (τ n / t n) * (ENNReal.ofReal ((t n) ^ (m - 1)))⁻¹ := by
      ext n
      have hpow_split : (t n) ^ m = t n * (t n) ^ (m - 1) := by
        conv_lhs => rw [show m = 1 + (m - 1) by omega, pow_add, pow_one]
      rw [hpow_split, div_mul_eq_div_div, div_eq_mul_inv (τ n / t n)]
      rw [ENNReal.ofReal_mul (div_nonneg (hτpos n).le (htpos n).le),
        ENNReal.ofReal_inv_of_pos (pow_pos (htpos n) (m - 1))]
    rw [hdiv]
    have hpow0 : Tendsto (fun n ↦ (t n) ^ (m - 1)) atTop (𝓝 (0 : ℝ)) := by
      simpa [zero_pow (by omega : m - 1 ≠ 0)] using ht0.pow (m - 1)
    have hpow_gt : Tendsto (fun n ↦ (t n) ^ (m - 1)) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow0
        (Eventually.of_forall fun n ↦ pow_pos (htpos n) (m - 1))
    have hinv_top :
        Tendsto (fun n ↦ (ENNReal.ofReal ((t n) ^ (m - 1)))⁻¹) atTop (𝓝 (⊤ : ℝ≥0∞)) := by
      have heq : (fun n ↦ (ENNReal.ofReal ((t n) ^ (m - 1)))⁻¹) =
          fun n ↦ ENNReal.ofReal (((t n) ^ (m - 1))⁻¹) :=
        funext fun n ↦ (ENNReal.ofReal_inv_of_pos (pow_pos (htpos n) (m - 1))).symm
      rw [heq]
      exact ENNReal.tendsto_ofReal_nhds_top.mpr (tendsto_inv_nhdsGT_zero.comp hpow_gt)
    have hmul := ENNReal.Tendsto.mul hrat (Or.inl hα) hinv_top (Or.inl ENNReal.top_ne_zero)
    simpa only [ENNReal.mul_top hα] using hmul
  · have hsum_eq :
        ∑ r : Fin (k - 1), ((t n) ^ m) ^ (r.val + 1) • h r =
          ∑ j : Fin (((k - 1) * m + 1) - 1), (t n) ^ (j.val + 1) • dilateDirs k m h j := by
      change _ = ∑ j : Fin ((k - 1) * m), (t n) ^ (j.val + 1) • dilateDirs k m h j
      exact (sum_dilateDirs (by omega) (t n) h).symm
    have hpow_eq : ((t n) ^ m) ^ (k - 1) = (t n) ^ (((k - 1) * m + 1) - 1) := by
      change ((t n) ^ m) ^ (k - 1) = (t n) ^ ((k - 1) * m)
      rw [← pow_mul, mul_comm m (k - 1)]
    rw [hsum_eq, hpow_eq]
    exact hS n

/-- Specialization `m = 2` of `extendedTangentSlice_subset_mul_slice_zero`: for `α ≠ ⊤`,
`extendedTangentSlice k α S x h ⊆ extendedTangentSlice ((k - 1) * 2 + 1) 0 S x (dilateDirs k 2 h)`.
-/
theorem extendedTangentSlice_subset_two_mul_slice_zero {k : ℕ}
    {α : ℝ≥0∞} (hα : α ≠ ⊤) (S : Set E) (x : E) (h : Fin (k - 1) → E) :
    extendedTangentSlice k α S x h ⊆
      extendedTangentSlice ((k - 1) * 2 + 1) 0 S x (dilateDirs k 2 h) :=
  extendedTangentSlice_subset_mul_slice_zero le_rfl hα S x h

/-- Specialization `m = 2` of `extendedTangentSlice_mul_subset_top`: for `1 ≤ k` and `α ≠ 0`,
`extendedTangentSlice ((k - 1) * 2 + 1) α S x (dilateDirs k 2 h) ⊆ extendedTangentSlice k ⊤ S x h`.
-/
theorem extendedTangentSlice_two_mul_subset_top {k : ℕ} (hk : 1 ≤ k)
    {α : ℝ≥0∞} (hα : α ≠ 0) (S : Set E) (x : E) (h : Fin (k - 1) → E) :
    extendedTangentSlice ((k - 1) * 2 + 1) α S x (dilateDirs k 2 h) ⊆
      extendedTangentSlice k ⊤ S x h :=
  extendedTangentSlice_mul_subset_top hk le_rfl hα S x h

end OrderExpansion

/-! ### Concrete sharpness and scaling witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- The semicubic cusp `{p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ (p 0) ^ 2 = (p 1) ^ 3}` in
the Euclidean plane. -/
def cuspSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 0 ∧ (p 0) ^ 2 = (p 1) ^ 3}

lemma cuspSet_def :
    cuspSet = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0 ∧ (p 0) ^ 2 = (p 1) ^ 3} :=
  by rfl

@[simp, grind =]
lemma mem_cuspSet_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ cuspSet ↔ 0 ≤ p 0 ∧ (p 0) ^ 2 = (p 1) ^ 3 :=
  Iff.rfl

/-- First-order tangent witness on `cuspSet` at `0`: `(0, 1)` belongs to
`posTangentConeAt cuspSet 0`. -/
theorem euclideanSingle_one_mem_posTangentConeAt_cuspSet :
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ posTangentConeAt cuspSet 0 := by
  rw [mem_posTangentConeAt_iff_exists_seq_pos]
  let t : ℕ → ℝ := fun n ↦ (1 / ((n : ℝ) + 1)) ^ 2
  let wseq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
    (1 / ((n : ℝ) + 1)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  refine ⟨t, wseq, fun n ↦ by positivity, ?_, ?_, fun n ↦ ?_⟩
  · simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  · have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) •
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) atTop (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) := by
      simpa only [zero_smul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    simpa only [zero_add] using h0.add tendsto_const_nhds
  · rw [mem_cuspSet_iff]
    have h0_val : (0 + t n • wseq n) 0 = (1 / ((n : ℝ) + 1)) ^ 3 := by
      simp [t, wseq, PiLp.add_apply, PiLp.smul_apply]
      field_simp
    have h1_val : (0 + t n • wseq n) 1 = (1 / ((n : ℝ) + 1)) ^ 2 := by
      simp [t, wseq, PiLp.add_apply, PiLp.smul_apply]
    rw [h0_val, h1_val]
    refine ⟨by positivity, by ring⟩

/-- Negative second-order proper-tangent witness on `cuspSet`: along `(0, 1)`, the second-order
proper tangent set `properTangentSet 2 cuspSet 0 ![e₁]` is empty. -/
theorem properTangentSet_two_cuspSet_empty :
    properTangentSet 2 cuspSet 0 ![EuclideanSpace.single (1 : Fin 2) (1 : ℝ)] = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro w hw
  rcases mem_properTangentSet_iff.mp hw with ⟨-, t, wseq, htpos, ht0, hwseq, hS⟩
  have h1 : ∀ n, (t n) * (wseq n 0) ^ 2 = (1 + t n * wseq n 1) ^ 3 := fun n ↦ by
    have hn := mem_cuspSet_iff.mp (hS n)
    have h0_eq : (0 + ∑ j : Fin (2 - 1), (t n) ^ (j.val + 1) •
          (![EuclideanSpace.single (1 : Fin 2) (1 : ℝ)] j) + (t n) ^ 2 • wseq n) 0 =
        (t n) ^ 2 * wseq n 0 := by
      simp [PiLp.add_apply, PiLp.smul_apply]
    have h1_eq : (0 + ∑ j : Fin (2 - 1), (t n) ^ (j.val + 1) •
          (![EuclideanSpace.single (1 : Fin 2) (1 : ℝ)] j) + (t n) ^ 2 • wseq n) 1 =
        t n + (t n) ^ 2 * wseq n 1 := by
      simp [PiLp.add_apply, PiLp.smul_apply]
    have heq := hn.2
    rw [h0_eq, h1_eq] at heq
    have hmul : (t n) ^ 3 * (t n * (wseq n 0) ^ 2) =
        (t n) ^ 3 * (1 + t n * wseq n 1) ^ 3 := by
      calc
        (t n) ^ 3 * (t n * (wseq n 0) ^ 2) = ((t n) ^ 2 * wseq n 0) ^ 2 := by ring
        _ = (t n + (t n) ^ 2 * wseq n 1) ^ 3 := heq
        _ = (t n) ^ 3 * (1 + t n * wseq n 1) ^ 3 := by ring
    exact mul_left_cancel₀ (pow_pos (htpos n) 3).ne' hmul
  have hw0 : Tendsto (fun n ↦ wseq n 0) atTop (𝓝 (w 0)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).tendsto w |>.comp hwseq
  have hw1 : Tendsto (fun n ↦ wseq n 1) atTop (𝓝 (w 1)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).tendsto w |>.comp hwseq
  have hlhs : Tendsto (fun n ↦ (t n) * (wseq n 0) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using ht0.mul (hw0.pow 2)
  have hrhs : Tendsto (fun n ↦ (1 + t n * wseq n 1) ^ 3) atTop (𝓝 (1 : ℝ)) := by
    have hlin : Tendsto (fun n ↦ 1 + t n * wseq n 1) atTop (𝓝 (1 : ℝ)) := by
      simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (ht0.mul hw1)
    simpa only [one_pow] using hlin.pow 3
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlhs (hrhs.congr (fun n ↦ (h1 n).symm))
  norm_num at h01

/-- Exact formula for the asymptotic second-order slice of `cuspSet` at `0` along `(0, 1)`:
`extendedTangentSlice 2 ⊤ cuspSet 0 ![(0, 1)] = {w | 0 ≤ w 0}`. -/
theorem mem_extendedTangentSlice_two_top_cuspSet_iff {w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ extendedTangentSlice 2 ⊤ cuspSet 0 ![EuclideanSpace.single (1 : Fin 2) (1 : ℝ)] ↔
      0 ≤ w 0 := by
  constructor
  · intro hw
    rcases mem_extendedTangentSlice_top_iff.mp hw with
      ⟨-, t, τ, wseq, htpos, -, hτpos, -, -, hwseq, hS⟩
    have hnonneg : ∀ n, 0 ≤ wseq n 0 := fun n ↦ by
      have hn := (mem_cuspSet_iff.mp (hS n)).1
      have h0_eq : (0 + ∑ j : Fin (2 - 1), (t n) ^ (j.val + 1) •
            (![EuclideanSpace.single (1 : Fin 2) (1 : ℝ)] j) +
            ((t n) ^ (2 - 1) * τ n) • wseq n) 0 =
          (t n * τ n) * wseq n 0 := by
        simp [PiLp.add_apply, PiLp.smul_apply]
      rw [h0_eq] at hn
      exact nonneg_of_mul_nonneg_right hn (mul_pos (htpos n) (hτpos n))
    have hw0 : Tendsto (fun n ↦ wseq n 0) atTop (𝓝 (w 0)) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).tendsto w |>.comp hwseq
    exact isClosed_Ici.mem_of_tendsto hw0 (Eventually.of_forall hnonneg)
  · intro hw0
    let w0seq : ℕ → ℝ := fun n ↦ if 0 < w 0 then w 0 else 1 / ((n : ℝ) + 1)
    have hw0pos : ∀ n, 0 < w0seq n := fun n ↦ by
      dsimp only [w0seq]
      split_ifs with h
      · exact h
      · positivity
    have hw0lim : Tendsto w0seq atTop (𝓝 (w 0)) := by
      dsimp only [w0seq]
      split_ifs with h
      · exact tendsto_const_nhds
      · have hwz : w 0 = 0 := le_antisymm (not_lt.mp h) hw0
        simpa only [hwz] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    let τ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hτpos : ∀ n, 0 < τ n := fun n ↦ by positivity
    have hτ0 : Tendsto τ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hprod0 : Tendsto (fun n ↦ τ n * w 1) atTop (𝓝 0) := by
      simpa only [zero_mul] using hτ0.mul_const (w 1)
    have hlt_ev : ∀ᶠ n in atTop, (-1 / 2 : ℝ) < τ n * w 1 :=
      hprod0.eventually (Ioi_mem_nhds (show (-1 / 2 : ℝ) < 0 by norm_num))
    rcases eventually_atTop.mp hlt_ev with ⟨N, hN⟩
    let τ' : ℕ → ℝ := fun n ↦ τ (n + N)
    let w0' : ℕ → ℝ := fun n ↦ w0seq (n + N)
    let t : ℕ → ℝ := fun n ↦ (τ' n) ^ 2 * (w0' n) ^ 2 / (1 + τ' n * w 1) ^ 3
    let wseq : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
      w0' n • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        w 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hden_pos : ∀ n, 0 < 1 + τ' n * w 1 := fun n ↦ by
      have hge := hN (n + N) (Nat.le_add_left N n)
      linarith
    have htpos : ∀ n, 0 < t n := fun n ↦
      div_pos (mul_pos (sq_pos_of_pos (hτpos (n + N))) (sq_pos_of_pos (hw0pos (n + N))))
        (pow_pos (hden_pos n) 3)
    have hτ'0 : Tendsto τ' atTop (𝓝 0) := hτ0.comp (tendsto_add_atTop_nat N)
    have hw0'lim : Tendsto w0' atTop (𝓝 (w 0)) := hw0lim.comp (tendsto_add_atTop_nat N)
    have hden_lim : Tendsto (fun n ↦ (1 + τ' n * w 1) ^ 3) atTop (𝓝 (1 : ℝ)) := by
      have h1 : Tendsto (fun n ↦ 1 + τ' n * w 1) atTop (𝓝 (1 : ℝ)) := by
        simpa only [zero_mul, add_zero] using tendsto_const_nhds.add (hτ'0.mul_const (w 1))
      simpa only [one_pow] using h1.pow 3
    have ht0 : Tendsto t atTop (𝓝 0) := by
      have hnum : Tendsto (fun n ↦ (τ' n) ^ 2 * (w0' n) ^ 2) atTop (𝓝 (0 : ℝ)) := by
        simpa only [zero_pow two_ne_zero, zero_mul] using (hτ'0.pow 2).mul (hw0'lim.pow 2)
      have hdiv := hnum.div hden_lim one_ne_zero
      rw [zero_div] at hdiv
      exact hdiv
    have hrat : Tendsto (fun n ↦ τ' n / t n) atTop atTop := by
      have hratio : (fun n ↦ τ' n / t n) =
          fun n ↦ (1 + τ' n * w 1) ^ 3 / (τ' n * (w0' n) ^ 2) := by
        ext n
        dsimp only [t]
        have hτn : τ' n ≠ 0 := (hτpos (n + N)).ne'
        have hwn : w0' n ≠ 0 := (hw0pos (n + N)).ne'
        have hdn : (1 + τ' n * w 1) ^ 3 ≠ 0 := (pow_pos (hden_pos n) 3).ne'
        field_simp [hτn, hwn, hdn]
      rw [hratio]
      have hden0 : Tendsto (fun n ↦ τ' n * (w0' n) ^ 2) atTop (𝓝 (0 : ℝ)) := by
        simpa only [zero_mul] using hτ'0.mul (hw0'lim.pow 2)
      have hden_gt : Tendsto (fun n ↦ τ' n * (w0' n) ^ 2) atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden0
          (Eventually.of_forall fun n ↦ mul_pos (hτpos (n + N)) (sq_pos_of_pos (hw0pos (n + N))))
      have hinv : Tendsto (fun n ↦ (1 / 2 : ℝ) * (τ' n * (w0' n) ^ 2)⁻¹) atTop atTop :=
        (tendsto_inv_nhdsGT_zero.comp hden_gt).const_mul_atTop (by norm_num)
      refine tendsto_atTop_mono' atTop ?_ hinv
      filter_upwards [hden_lim (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hn
        (inv_nonneg.mpr (mul_pos (hτpos (n + N)) (sq_pos_of_pos (hw0pos (n + N)))).le)
    have hwseq_lim : Tendsto wseq atTop (𝓝 w) := by
      have heq_w : w = w 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          w 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        ext i
        fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply]
      rw [heq_w]
      exact (hw0'lim.smul_const _).add tendsto_const_nhds
    refine mem_extendedTangentSlice_top_iff.mpr
      ⟨by omega, t, τ', wseq, htpos, ht0, fun n ↦ hτpos (n + N), hτ'0, hrat, hwseq_lim,
        fun n ↦ ?_⟩
    rw [mem_cuspSet_iff]
    have h0_eq : (0 + ∑ j : Fin (2 - 1), (t n) ^ (j.val + 1) •
          (![EuclideanSpace.single (1 : Fin 2) (1 : ℝ)] j) +
          ((t n) ^ (2 - 1) * τ' n) • wseq n) 0 =
        (t n * τ' n) * w0' n := by
      simp [wseq, PiLp.add_apply, PiLp.smul_apply]
    have h1_eq : (0 + ∑ j : Fin (2 - 1), (t n) ^ (j.val + 1) •
          (![EuclideanSpace.single (1 : Fin 2) (1 : ℝ)] j) +
          ((t n) ^ (2 - 1) * τ' n) • wseq n) 1 =
        t n * (1 + τ' n * w 1) := by
      simp [wseq, PiLp.add_apply, PiLp.smul_apply]
      ring
    rw [h0_eq, h1_eq]
    refine ⟨mul_nonneg (mul_pos (htpos n) (hτpos (n + N))).le (hw0pos (n + N)).le, ?_⟩
    have ht_spec : t n * (1 + τ' n * w 1) ^ 3 = (τ' n) ^ 2 * (w0' n) ^ 2 := by
      dsimp only [t]
      have hdn : (1 + τ' n * w 1) ^ 3 ≠ 0 := (pow_pos (hden_pos n) 3).ne'
      rw [div_mul_cancel₀ _ hdn]
    calc
      (t n * τ' n * w0' n) ^ 2 = (t n) ^ 2 * ((τ' n) ^ 2 * (w0' n) ^ 2) := by ring
      _ = (t n) ^ 2 * (t n * (1 + τ' n * w 1) ^ 3) := by rw [ht_spec]
      _ = (t n * (1 + τ' n * w 1)) ^ 3 := by ring

/-- Positive asymptotic witness on `cuspSet`: `(1, 0) ∈ extendedTangentSlice 2 ⊤ cuspSet 0 ![e₁]`,
even though `properTangentSet 2 cuspSet 0 ![e₁] = ∅`. -/
theorem euclideanSingle_zero_mem_extendedTangentSlice_two_top_cuspSet :
    EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
      extendedTangentSlice 2 ⊤ cuspSet 0 ![EuclideanSpace.single (1 : Fin 2) (1 : ℝ)] := by
  rw [mem_extendedTangentSlice_two_top_cuspSet_iff]
  simp

/-- Negative asymptotic witness on `cuspSet`: `(-1, 0) ∉ extendedTangentSlice 2 ⊤ cuspSet 0 ![e₁]`.
-/
theorem neg_euclideanSingle_zero_notMem_extendedTangentSlice_two_top_cuspSet :
    -EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∉
      extendedTangentSlice 2 ⊤ cuspSet 0 ![EuclideanSpace.single (1 : Fin 2) (1 : ℝ)] := by
  rw [mem_extendedTangentSlice_two_top_cuspSet_iff]
  simp

/-- The unit parabola `{p : EuclideanSpace ℝ (Fin 2) | p 1 = (p 0) ^ 2}` in the Euclidean plane. -/
def unitParabolaSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 1 = (p 0) ^ 2}

lemma unitParabolaSet_def :
    unitParabolaSet = {p : EuclideanSpace ℝ (Fin 2) | p 1 = (p 0) ^ 2} :=
  by rfl

@[simp, grind =]
lemma mem_unitParabolaSet_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ unitParabolaSet ↔ p 1 = (p 0) ^ 2 :=
  Iff.rfl

/-- Base second-order proper-tangent witness on `unitParabolaSet`:
`(0, 1) ∈ properTangentSet 2 unitParabolaSet 0 ![(1, 0)]`. -/
theorem euclideanSingle_one_mem_properTangentSet_two_unitParabolaSet :
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈
      properTangentSet 2 unitParabolaSet 0 ![EuclideanSpace.single (0 : Fin 2) (1 : ℝ)] := by
  refine mem_properTangentSet_iff.mpr
    ⟨by omega, fun n ↦ 1 / ((n : ℝ) + 1), fun _ ↦ EuclideanSpace.single (1 : Fin 2) (1 : ℝ),
      fun n ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds,
      fun n ↦ ?_⟩
  rw [mem_unitParabolaSet_iff]
  simp [PiLp.add_apply, PiLp.smul_apply]

/-- Positive `β ^ k` dilation witness on `unitParabolaSet` (`k = 2, β = 2`):
`(0, 4) ∈ extendedTangentSlice 2 1 unitParabolaSet 0 ![(2, 0)]`. -/
theorem four_smul_mem_extendedTangentSlice_two_one_unitParabolaSet :
    (4 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈
      extendedTangentSlice 2 1 unitParabolaSet 0
        ![(2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)] := by
  have hfun :
      (fun j : Fin (2 - 1) ↦ (2 : ℝ) ^ (j.val + 1) •
          ![EuclideanSpace.single (0 : Fin 2) (1 : ℝ)] j) =
        ![(2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)] := by
    ext j i
    have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hj
    simp
  have hscale := extendedTangentSlice_smul_dirs (by norm_num : (0 : ℝ) < 2) 2 1 unitParabolaSet 0
    ![EuclideanSpace.single (0 : Fin 2) (1 : ℝ)]
  rw [hfun] at hscale
  rw [hscale]
  refine ⟨EuclideanSpace.single (1 : Fin 2) (1 : ℝ), ?_, by norm_num⟩
  rw [extendedTangentSlice_one_eq_properTangentSet]
  exact euclideanSingle_one_mem_properTangentSet_two_unitParabolaSet

/-- Negative sharpness witness for the `β ^ k` dilation factor on `unitParabolaSet`:
`(0, 1) ∉ extendedTangentSlice 2 1 unitParabolaSet 0 ![(2, 0)]`. -/
theorem euclideanSingle_one_notMem_extendedTangentSlice_two_one_unitParabolaSet :
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∉
      extendedTangentSlice 2 1 unitParabolaSet 0
        ![(2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)] := by
  rw [extendedTangentSlice_one_eq_properTangentSet]
  intro hw
  rcases mem_properTangentSet_iff.mp hw with ⟨-, t, wseq, htpos, ht0, hwseq, hS⟩
  have h1 : ∀ n, wseq n 1 = (2 + t n * wseq n 0) ^ 2 := fun n ↦ by
    have hn := mem_unitParabolaSet_iff.mp (hS n)
    have h0_eq : (0 + ∑ j : Fin (2 - 1), (t n) ^ (j.val + 1) •
          (![(2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)] j) +
          (t n) ^ 2 • wseq n) 0 =
        2 * t n + (t n) ^ 2 * wseq n 0 := by
      simp [PiLp.add_apply, PiLp.smul_apply]
      ring
    have h1_eq : (0 + ∑ j : Fin (2 - 1), (t n) ^ (j.val + 1) •
          (![(2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)] j) +
          (t n) ^ 2 • wseq n) 1 =
        (t n) ^ 2 * wseq n 1 := by
      simp [PiLp.add_apply, PiLp.smul_apply]
    rw [h0_eq, h1_eq] at hn
    have hmul : (t n) ^ 2 * wseq n 1 = (t n) ^ 2 * (2 + t n * wseq n 0) ^ 2 := by
      calc
        (t n) ^ 2 * wseq n 1 = (2 * t n + (t n) ^ 2 * wseq n 0) ^ 2 := hn
        _ = (t n) ^ 2 * (2 + t n * wseq n 0) ^ 2 := by ring
    exact mul_left_cancel₀ (sq_pos_of_pos (htpos n)).ne' hmul
  have hw0 : Tendsto (fun n ↦ wseq n 0) atTop (𝓝 (0 : ℝ)) := by
    have h := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).tendsto
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) |>.comp hwseq
    simpa [Function.comp_def] using h
  have hw1 : Tendsto (fun n ↦ wseq n 1) atTop (𝓝 (1 : ℝ)) := by
    have h := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).tendsto
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) |>.comp hwseq
    simpa [Function.comp_def] using h
  have hrhs : Tendsto (fun n ↦ (2 + t n * wseq n 0) ^ 2) atTop (𝓝 (4 : ℝ)) := by
    have hlin : Tendsto (fun n ↦ 2 + t n * wseq n 0) atTop (𝓝 (2 : ℝ)) := by
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (ht0.mul hw0)
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hlin.pow 2
  have h14 : (1 : ℝ) = 4 := tendsto_nhds_unique hw1 (hrhs.congr (fun n ↦ (h1 n).symm))
  norm_num at h14

/-- Positive slice-index `β ^ k` scaling witness on `unitParabolaSet` (`k = 2, β = 2`):
`(0, 1) ∈ extendedTangentSlice 2 (ENNReal.ofReal 4) unitParabolaSet 0 ![(2, 0)]`. -/
theorem euclideanSingle_one_mem_extendedTangentSlice_two_four_unitParabolaSet :
    EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈
      extendedTangentSlice 2 (ENNReal.ofReal 4) unitParabolaSet 0
        ![(2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)] := by
  have hfun :
      (fun j : Fin (2 - 1) ↦ (2 : ℝ) ^ (j.val + 1) •
          ![EuclideanSpace.single (0 : Fin 2) (1 : ℝ)] j) =
        ![(2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)] := by
    ext j i
    have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hj
    simp
  have hscale := extendedTangentSlice_smul_index (by norm_num : (0 : ℝ) < 2) 2 1 unitParabolaSet 0
    ![EuclideanSpace.single (0 : Fin 2) (1 : ℝ)]
  rw [hfun, mul_one, show (2 : ℝ) ^ 2 = 4 by norm_num] at hscale
  rw [hscale, extendedTangentSlice_one_eq_properTangentSet]
  exact euclideanSingle_one_mem_properTangentSet_two_unitParabolaSet

end Witnesses

end PaperLib.VariationalAnalysis
