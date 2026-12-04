module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre

import PaperLib.Analysis.Approximation.LegendreProjection
import PaperLib.NumericalAnalysis.Approximation.HybridLegendre.Legendre
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Real

/-!
# Block-Pulse Functions and the Hybrid Legendre Basis of $L^2([0, 1))$

Develops the piecewise-constant block-pulse functions and the hybrid Legendre--block-pulse
orthogonal basis on $[0, 1)$:

* **Block-pulse partition and orthogonality**: `PaperLib.HybridLegendre.subinterval`,
  `PaperLib.HybridLegendre.blockPulse`, pairwise disjointness, partition of $[0, 1)$,
  idempotence, and $L^2([0, 1))$ orthogonality
  (`PaperLib.HybridLegendre.integral_blockPulse_mul_blockPulse`).
* **Hybrid Legendre--block-pulse functions**: `PaperLib.HybridLegendre.hybridFun`,
  `PaperLib.HybridLegendre.hybridVec`, `PaperLib.HybridLegendre.hybridOrthonormal`,
  $L^2([0, 1))$ orthogonality (`PaperLib.HybridLegendre.integral_hybridFun_mul_hybridFun`),
  completeness, and the Hilbert basis `PaperLib.HybridLegendre.hybridHilbertBasis` with
  Parseval's identity.

## Main definitions

* `PaperLib.HybridLegendre.subinterval`: the `k`-th uniform half-open subinterval
  `[k / q, (k + 1) / q)` of `[0, 1)`.
* `PaperLib.HybridLegendre.blockPulse`: the `k`-th block-pulse indicator function on `[0, 1)`.
* `PaperLib.HybridLegendre.hybridFun`: the `(k, m)`-th hybrid Legendre--block-pulse function
  `b_{km}(t) = blockPulse q k t * P_m(2qt - 2k - 1)`.
* `PaperLib.HybridLegendre.hybridVec`: the flattened order-`(q, r)` hybrid basis vector in
  `Fin (q * r) → ℝ`.
* `PaperLib.HybridLegendre.hybridOrthonormal`: the $L^2([0, 1))$-normalized hybrid
  Legendre--block-pulse function.
* `PaperLib.HybridLegendre.hybridOrthonormalLp`: the normalized hybrid basis vector in
  `L²([0, 1))`.
* `PaperLib.HybridLegendre.hybridHilbertBasis`: complete orthonormal Hilbert basis of
  `L²([0, 1))` formed by `PaperLib.HybridLegendre.hybridOrthonormal`.

## Main results

* **Block-pulse partition & orthogonality**:
  `PaperLib.HybridLegendre.pairwise_disjoint_subinterval`,
  `PaperLib.HybridLegendre.iUnion_subinterval_eq_Ico`,
  `PaperLib.HybridLegendre.sum_blockPulse_eq_one`,
  `PaperLib.HybridLegendre.blockPulse_mul_blockPulse`,
  `PaperLib.HybridLegendre.integral_blockPulse`,
  `PaperLib.HybridLegendre.integral_blockPulse_mul_blockPulse`.
* **Hybrid functions & orthogonality**: `PaperLib.HybridLegendre.hybridFun_oneBased`,
  `PaperLib.HybridLegendre.hybridVec_finProdFinEquiv`,
  `PaperLib.HybridLegendre.integral_hybridFun_mul_hybridFun`,
  `PaperLib.HybridLegendre.integral_hybridOrthonormal_mul`.
* **$L^2([0, 1))$ Hilbert basis & Parseval**:
  `PaperLib.HybridLegendre.coeFn_hybridHilbertBasis`,
  `PaperLib.HybridLegendre.inner_hybridHilbertBasis_eq`,
  `PaperLib.HybridLegendre.ae_eq_zero_of_forall_integral_hybridFun_mul_eq_zero`,
  `PaperLib.HybridLegendre.parseval_hybridFun`,
  `PaperLib.HybridLegendre.parseval_hybridFun_of_memLp`.

## References

* Gábor Szegő, *Orthogonal Polynomials*, American Mathematical Society, 1939
  (DOI: 10.1090/coll/023).
* Z. H. Jiang and W. Schaufelberger, *Block Pulse Functions and Their Applications in Control
  Systems*, Springer, 1992 (DOI: 10.1007/bfb0009162).
* Hamid Reza Marzban and Mohsen Razzaghi, *Optimal control of linear delay systems via hybrid of
  block-pulse and Legendre polynomials*, Journal of the Franklin Institute, 2004
  (DOI: 10.1016/j.jfranklin.2003.12.011).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped Real ENNReal

namespace PaperLib.HybridLegendre

-- ## Shared integral helpers

section Helpers

private lemma intervalIntegral_zero_one_eq_setIntegral_Ico (f : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t in Set.Ico (0 : ℝ) 1, f t := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_Ico_eq_integral_Ioo]

private lemma integral_sq_Ico_eq_norm_toLp_sq {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    ∫ t in (0 : ℝ)..1, (f t) ^ 2 = ‖hf.toLp f‖ ^ 2 := by
  rw [intervalIntegral_zero_one_eq_setIntegral_Ico]
  simpa only [Real.norm_eq_abs, sq_abs] using hf.norm_toLp_sq.symm

end Helpers

-- ## Block-pulse functions

section BlockPulse

/-- The `k`-th uniform half-open subinterval `[(k : ℝ) / q, (k + 1 : ℝ) / q)` of `[0, 1)`
(0-based index `k` corresponding to 1-based `k + 1` in `1..q`). -/
@[expose]
def subinterval (q k : ℕ) : Set ℝ :=
  Set.Ico ((k : ℝ) / q) (((k : ℝ) + 1) / q)

/-- Definitional unfolding of `PaperLib.HybridLegendre.subinterval`. -/
lemma subinterval_def (q k : ℕ) :
    subinterval q k = Set.Ico ((k : ℝ) / q) (((k : ℝ) + 1) / q) := rfl

/-- Membership characterization for `PaperLib.HybridLegendre.subinterval`. -/
@[grind =]
lemma mem_subinterval_iff (q k : ℕ) (t : ℝ) :
    t ∈ subinterval q k ↔ (k : ℝ) / q ≤ t ∧ t < ((k : ℝ) + 1) / q := Iff.rfl

/-- At `q = 0`, every `subinterval 0 k` is empty. -/
@[simp]
theorem subinterval_zero (k : ℕ) : subinterval 0 k = ∅ := by
  simp [subinterval]

/-- Measurability of `PaperLib.HybridLegendre.subinterval q k`. -/
theorem measurableSet_subinterval (q k : ℕ) : MeasurableSet (subinterval q k) :=
  measurableSet_Ico

/-- For `k < q`, `subinterval q k` is contained in `[0, 1)`. -/
theorem subinterval_subset_Ico {q k : ℕ} (hk : k < q) :
    subinterval q k ⊆ Set.Ico (0 : ℝ) 1 := by
  intro t ht
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have hk1 : ((k : ℝ) + 1) / q ≤ 1 := by
    rw [div_le_one hq]
    exact_mod_cast Nat.succ_le_of_lt hk
  exact ⟨(div_nonneg (Nat.cast_nonneg k) hq.le).trans ht.1, ht.2.trans_le hk1⟩

/-- The subintervals `{subinterval q k}_{k ∈ ℕ}` are pairwise disjoint for every `q`. -/
theorem pairwise_disjoint_subinterval (q : ℕ) :
    Pairwise (fun k l : ℕ ↦ Disjoint (subinterval q k) (subinterval q l)) := by
  intro k l hkl
  rw [Set.disjoint_left]
  intro t htk htl
  rcases eq_or_ne q 0 with rfl | hq0
  · simp at htk
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
  rcases Nat.lt_or_gt_of_ne hkl with hlt | hlt
  · have hle : ((k : ℝ) + 1) / q ≤ (l : ℝ) / q :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hq.le
    linarith [htk.2, htl.1]
  · have hle : ((l : ℝ) + 1) / q ≤ (k : ℝ) / q :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hq.le
    linarith [htl.2, htk.1]

/-- For `0 < q`, the subintervals `subinterval q k` (`k : Fin q`) partition `[0, 1)`. -/
theorem iUnion_subinterval_eq_Ico {q : ℕ} (hq : 0 < q) :
    (⋃ k : Fin q, subinterval q k) = Set.Ico (0 : ℝ) 1 := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset fun k ↦ subinterval_subset_Ico k.isLt
  · intro t ht
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hqt_nn : 0 ≤ (q : ℝ) * t := mul_nonneg hq_pos.le ht.1
    have hqt_lt : (q : ℝ) * t < q := by
      simpa using mul_lt_mul_of_pos_left ht.2 hq_pos
    set k : ℕ := Nat.floor ((q : ℝ) * t)
    have hk_lt : k < q := by
      rw [← @Nat.cast_lt ℝ]
      exact (Nat.floor_le hqt_nn).trans_lt hqt_lt
    refine Set.mem_iUnion.mpr ⟨⟨k, hk_lt⟩, ?_⟩
    rw [mem_subinterval_iff, div_le_iff₀ hq_pos, lt_div_iff₀ hq_pos, mul_comm t]
    exact ⟨Nat.floor_le hqt_nn, Nat.lt_floor_add_one _⟩

/-- The `k`-th block-pulse function on `[0, 1)` (0-based `k`): equals `1` on `subinterval q k`
when `k < q`, and `0` otherwise. -/
@[expose]
def blockPulse (q k : ℕ) (t : ℝ) : ℝ :=
  if k < q then (subinterval q k).indicator (fun _ ↦ (1 : ℝ)) t else 0

/-- Definitional unfolding of `PaperLib.HybridLegendre.blockPulse`. -/
lemma blockPulse_def (q k : ℕ) :
    blockPulse q k =
      fun t ↦ if k < q then (subinterval q k).indicator (fun _ ↦ (1 : ℝ)) t else 0 := rfl

/-- Pointwise evaluation formula for `PaperLib.HybridLegendre.blockPulse`. -/
@[grind =]
lemma blockPulse_apply (q k : ℕ) (t : ℝ) :
    blockPulse q k t =
      if k < q then (subinterval q k).indicator (fun _ ↦ (1 : ℝ)) t else 0 := rfl

/-- For `k < q`, `blockPulse q k` is the indicator function of `subinterval q k`. -/
theorem blockPulse_eq_indicator {q k : ℕ} (hk : k < q) :
    blockPulse q k = (subinterval q k).indicator (fun _ ↦ (1 : ℝ)) := by
  ext t; simp [blockPulse_apply, hk]

/-- Evaluation of `blockPulse q k` at `t ∈ subinterval q k` when `k < q`. -/
theorem blockPulse_of_mem {q k : ℕ} (hk : k < q) {t : ℝ} (ht : t ∈ subinterval q k) :
    blockPulse q k t = 1 := by
  rw [blockPulse_eq_indicator hk, Set.indicator_of_mem ht]

/-- Evaluation of `blockPulse q k` at `t ∉ subinterval q k`. -/
theorem blockPulse_of_notMem {q k : ℕ} {t : ℝ} (ht : t ∉ subinterval q k) :
    blockPulse q k t = 0 := by
  rw [blockPulse_apply]
  split_ifs
  · exact Set.indicator_of_notMem ht _
  · rfl

/-- Outside `k < q`, `blockPulse q k` vanishes everywhere. -/
@[simp]
theorem blockPulse_eq_zero_of_le {q k : ℕ} (hk : q ≤ k) (t : ℝ) : blockPulse q k t = 0 := by
  simp [blockPulse_apply, Nat.not_lt.mpr hk]

/-- At `q = 0`, `blockPulse 0 k` vanishes everywhere. -/
theorem blockPulse_zero (k : ℕ) (t : ℝ) : blockPulse 0 k t = 0 :=
  blockPulse_eq_zero_of_le (Nat.zero_le k) t

/-- Outside `[0, 1)`, every `blockPulse q k` vanishes. -/
theorem blockPulse_eq_zero_of_notMem {q k : ℕ} {t : ℝ} (ht : t ∉ Set.Ico (0 : ℝ) 1) :
    blockPulse q k t = 0 := by
  by_cases hk : k < q
  · exact blockPulse_of_notMem fun h ↦ ht (subinterval_subset_Ico hk h)
  · exact blockPulse_eq_zero_of_le (Nat.le_of_not_lt hk) t

/-- Nonnegativity of `PaperLib.HybridLegendre.blockPulse`. -/
theorem blockPulse_nonneg (q k : ℕ) (t : ℝ) : 0 ≤ blockPulse q k t := by
  rw [blockPulse_apply]
  split_ifs
  · exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
  · exact le_rfl

/-- Upper bound `blockPulse q k t ≤ 1`. -/
theorem blockPulse_le_one (q k : ℕ) (t : ℝ) : blockPulse q k t ≤ 1 := by
  by_cases h : t ∈ subinterval q k
  · by_cases hk : k < q
    · rw [blockPulse_of_mem hk h]
    · rw [blockPulse_eq_zero_of_le (Nat.le_of_not_lt hk) t]; exact zero_le_one
  · rw [blockPulse_of_notMem h]; exact zero_le_one

/-- Absolute value bound `|blockPulse q k t| ≤ 1`. -/
theorem abs_blockPulse_le_one (q k : ℕ) (t : ℝ) : |blockPulse q k t| ≤ 1 :=
  abs_le.mpr ⟨by linarith [blockPulse_nonneg q k t], blockPulse_le_one q k t⟩

/-- Measurability of `PaperLib.HybridLegendre.blockPulse q k`. -/
@[fun_prop]
theorem measurable_blockPulse (q k : ℕ) : Measurable (blockPulse q k) := by
  by_cases hk : k < q
  · rw [blockPulse_eq_indicator hk]
    exact measurable_const.indicator (measurableSet_subinterval q k)
  · have hzero : blockPulse q k = fun _ ↦ (0 : ℝ) :=
      funext fun t ↦ blockPulse_eq_zero_of_le (Nat.le_of_not_lt hk) t
    rw [hzero]; exact measurable_const

/-- Pointwise product of block-pulse functions: `b_k(t) * b_l(t) = δ_{kl} b_k(t)`. -/
theorem blockPulse_mul_blockPulse (q k l : ℕ) (t : ℝ) :
    blockPulse q k t * blockPulse q l t = if k = l then blockPulse q k t else 0 := by
  split_ifs with hkl
  · subst hkl
    by_cases hk : k < q
    · by_cases ht : t ∈ subinterval q k
      · rw [blockPulse_of_mem hk ht, mul_one]
      · rw [blockPulse_of_notMem ht, mul_zero]
    · rw [blockPulse_eq_zero_of_le (Nat.le_of_not_lt hk) t, zero_mul]
  · by_cases ht : t ∈ subinterval q k
    · have hnot : t ∉ subinterval q l :=
        Set.disjoint_left.mp (pairwise_disjoint_subinterval q hkl) ht
      rw [blockPulse_of_notMem hnot, mul_zero]
    · rw [blockPulse_of_notMem ht, zero_mul]

/-- Partition-of-unity property on `[0, 1)` for `0 < q`: `∑ k : Fin q, blockPulse q k t = 1`. -/
theorem sum_blockPulse_eq_one {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    ∑ k : Fin q, blockPulse q k t = 1 := by
  have ht_u : t ∈ ⋃ k : Fin q, subinterval q k := (iUnion_subinterval_eq_Ico hq).symm ▸ ht
  obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp ht_u
  rw [Finset.sum_eq_single k₀]
  · exact blockPulse_of_mem k₀.isLt hk₀
  · intro k _ hk
    have hne : (k : ℕ) ≠ (k₀ : ℕ) := fun h ↦ hk (Fin.ext h)
    exact blockPulse_of_notMem fun h ↦
      Set.disjoint_left.mp (pairwise_disjoint_subinterval q hne) h hk₀
  · intro hmem; exact absurd (Finset.mem_univ k₀) hmem

/-- Exact integral of a single block-pulse function over `[0, 1]` for `k < q`:
`∫ t in 0..1, blockPulse q k t = (q : ℝ)⁻¹`. -/
theorem integral_blockPulse {q k : ℕ} (hk : k < q) :
    ∫ t in (0 : ℝ)..1, blockPulse q k t = (q : ℝ)⁻¹ := by
  rw [intervalIntegral_zero_one_eq_setIntegral_Ico, blockPulse_eq_indicator hk,
    setIntegral_indicator (measurableSet_subinterval q k),
    Set.inter_eq_self_of_subset_right (subinterval_subset_Ico hk),
    setIntegral_const, smul_eq_mul, mul_one, subinterval, Real.volume_real_Ico]
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have hle : (k : ℝ) / q ≤ ((k : ℝ) + 1) / q :=
    div_le_div_of_nonneg_right (by linarith) hq.le
  rw [max_eq_left (sub_nonneg.mpr hle)]
  field_simp [hq.ne']; ring

/-- $L^2([0, 1))$ orthogonality of block-pulse functions for `k < q` and `l < q`. -/
theorem integral_blockPulse_mul_blockPulse {q k l : ℕ} (hk : k < q) (_hl : l < q) :
    ∫ t in (0 : ℝ)..1, blockPulse q k t * blockPulse q l t =
      if k = l then (q : ℝ)⁻¹ else 0 := by
  simp_rw [blockPulse_mul_blockPulse]
  split_ifs with hkl
  · exact integral_blockPulse hk
  · simp

end BlockPulse

-- ## Hybrid Legendre--block-pulse functions and basis vector

section HybridFunctions

/-- The `(k, m)`-th hybrid Legendre--block-pulse function (0-based `k`):
`b_{km}(t) = blockPulse q k t * P_m(2qt - 2k - 1)`. -/
@[expose]
def hybridFun (q k m : ℕ) (t : ℝ) : ℝ :=
  blockPulse q k t * (Polynomial.legendre m).eval (2 * (q : ℝ) * t - 2 * (k : ℝ) - 1)

/-- Definitional unfolding of `PaperLib.HybridLegendre.hybridFun`. -/
lemma hybridFun_def (q k m : ℕ) :
    hybridFun q k m =
      fun t ↦ blockPulse q k t * (Polynomial.legendre m).eval (2 * (q : ℝ) * t - 2 * (k : ℝ) - 1) :=
  rfl

/-- Pointwise evaluation formula for `PaperLib.HybridLegendre.hybridFun`. -/
@[grind =]
lemma hybridFun_apply (q k m : ℕ) (t : ℝ) :
    hybridFun q k m t =
      blockPulse q k t * (Polynomial.legendre m).eval (2 * (q : ℝ) * t - 2 * (k : ℝ) - 1) := rfl

/-- Bridge to 1-based paper indexing: for `1 ≤ k ≤ q`, `hybridFun q (k - 1) m t` equals
`P_m(2qt - 2k + 1)` on `[(k - 1)/q, k/q)` and `0` elsewhere. -/
theorem hybridFun_oneBased {q k m : ℕ} (hk : 1 ≤ k) (hkq : k ≤ q) (t : ℝ) :
    hybridFun q (k - 1) m t =
      (Set.Ico (((k : ℝ) - 1) / q) ((k : ℝ) / q)).indicator
        (fun s ↦ (Polynomial.legendre m).eval (2 * (q : ℝ) * s - 2 * (k : ℝ) + 1)) t := by
  have hk_lt : k - 1 < q := by omega
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk, Nat.cast_one]
  rw [hybridFun_apply, blockPulse_eq_indicator hk_lt, subinterval, hcast,
    show (k : ℝ) - 1 + 1 = (k : ℝ) by ring,
    show 2 * (q : ℝ) * t - 2 * ((k : ℝ) - 1) - 1 = 2 * (q : ℝ) * t - 2 * (k : ℝ) + 1 by ring]
  by_cases ht : t ∈ Set.Ico (((k : ℝ) - 1) / q) ((k : ℝ) / q) <;> simp [ht]

/-- Outside `k < q`, `hybridFun q k m` vanishes everywhere. -/
@[simp]
theorem hybridFun_eq_zero_of_le {q k m : ℕ} (hk : q ≤ k) (t : ℝ) : hybridFun q k m t = 0 := by
  simp [hybridFun_apply, hk]

/-- At `q = 0`, `hybridFun 0 k m` vanishes everywhere. -/
theorem hybridFun_zero (k m : ℕ) (t : ℝ) : hybridFun 0 k m t = 0 :=
  hybridFun_eq_zero_of_le (Nat.zero_le k) t

/-- Outside `[0, 1)`, every `hybridFun q k m` vanishes. -/
theorem hybridFun_eq_zero_of_notMem {q k m : ℕ} {t : ℝ} (ht : t ∉ Set.Ico (0 : ℝ) 1) :
    hybridFun q k m t = 0 := by
  rw [hybridFun_apply, blockPulse_eq_zero_of_notMem ht, zero_mul]

/-- Uniform bound `|hybridFun q k m t| ≤ 1` everywhere on `ℝ`. -/
theorem abs_hybridFun_le_one (q k m : ℕ) (t : ℝ) : |hybridFun q k m t| ≤ 1 := by
  rw [hybridFun_apply]
  by_cases hk : k < q
  · by_cases ht : t ∈ subinterval q k
    · rw [blockPulse_of_mem hk ht, one_mul]
      refine Polynomial.abs_legendre_eval_le_one m ⟨?_, ?_⟩
      · have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
        have ht1 : (k : ℝ) ≤ (q : ℝ) * t := by
          simpa only [mul_comm] using (div_le_iff₀ hq).mp ht.1
        linarith
      · have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
        have ht2 : (q : ℝ) * t < (k : ℝ) + 1 := by
          simpa only [mul_comm] using (lt_div_iff₀ hq).mp ht.2
        linarith
    · rw [blockPulse_of_notMem ht, zero_mul, abs_zero]; exact zero_le_one
  · rw [blockPulse_eq_zero_of_le (Nat.le_of_not_lt hk) t, zero_mul, abs_zero]; exact zero_le_one

/-- Measurability of `PaperLib.HybridLegendre.hybridFun q k m`. -/
@[fun_prop]
theorem measurable_hybridFun (q k m : ℕ) : Measurable (hybridFun q k m) := by
  rw [hybridFun_def]
  have hpoly : Measurable fun u : ℝ ↦ (Polynomial.legendre m).eval u := by
    have hmul : (fun u : ℝ ↦ (Polynomial.legendre m).eval u) =
        fun u ↦ (Real.sqrt ((2 * (m : ℝ) + 1) / 2))⁻¹ *
          PaperLib.Polynomial.legendreOrthonormal m u := by
      ext u
      rw [PaperLib.Polynomial.legendreOrthonormal_apply, inv_mul_cancel_left₀
        (Real.sqrt_pos.mpr (by positivity)).ne']
    rw [hmul]
    exact measurable_const.mul (PaperLib.Polynomial.continuous_legendreOrthonormal m).measurable
  exact (measurable_blockPulse q k).mul (hpoly.comp (by fun_prop))

/-- `hybridFun q k m` belongs to `L²([0, 1))`. -/
theorem memLp_hybridFun (q k m : ℕ) :
    MemLp (hybridFun q k m) 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  have : Fact (volume (Set.Ico (0 : ℝ) 1) < ⊤) := ⟨by simp⟩
  exact MemLp.of_bound (measurable_hybridFun q k m).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun t ↦ by
      simpa only [Real.norm_eq_abs] using abs_hybridFun_le_one q k m t)

/-- The order-`(q, r)` hybrid basis vector `B(t) : Fin (q * r) → ℝ`, flattened in block-row
order `finProdFinEquiv (k, m) = ⟨m + r * k, ...⟩`. -/
@[expose]
def hybridVec (q r : ℕ) (t : ℝ) : Fin (q * r) → ℝ :=
  fun i ↦ let km := finProdFinEquiv.symm i; hybridFun q km.1 km.2 t

/-- Definitional unfolding of `PaperLib.HybridLegendre.hybridVec`. -/
lemma hybridVec_def (q r : ℕ) (t : ℝ) :
    hybridVec q r t = fun i ↦ let km := finProdFinEquiv.symm i; hybridFun q km.1 km.2 t := rfl

/-- Coordinate evaluation of `PaperLib.HybridLegendre.hybridVec`. -/
@[grind =]
lemma hybridVec_apply (q r : ℕ) (t : ℝ) (i : Fin (q * r)) :
    hybridVec q r t i =
      hybridFun q (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 t := rfl

/-- Indexing `hybridVec` via `finProdFinEquiv (k, m)` recovers `hybridFun q k m t`. -/
@[simp, grind =]
theorem hybridVec_finProdFinEquiv (q r : ℕ) (k : Fin q) (m : Fin r) (t : ℝ) :
    hybridVec q r t (finProdFinEquiv (k, m)) = hybridFun q k m t := by
  simp [hybridVec_apply]

/-- Outside `[0, 1)`, `hybridVec q r t` is the zero vector. -/
theorem hybridVec_eq_zero_of_notMem (q r : ℕ) {t : ℝ} (ht : t ∉ Set.Ico (0 : ℝ) 1) :
    hybridVec q r t = 0 := by
  ext i; exact hybridFun_eq_zero_of_notMem ht

/-- Measurability of each coordinate `t ↦ hybridVec q r t i`. -/
@[fun_prop]
theorem measurable_hybridVec_coord (q r : ℕ) (i : Fin (q * r)) :
    Measurable fun t ↦ hybridVec q r t i := by
  simp_rw [hybridVec_apply]; exact measurable_hybridFun q _ _

/-- Each coordinate `t ↦ hybridVec q r t i` belongs to `L²([0, 1))`. -/
theorem memLp_hybridVec_coord (q r : ℕ) (i : Fin (q * r)) :
    MemLp (fun t ↦ hybridVec q r t i) 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  simp_rw [hybridVec_apply]; exact memLp_hybridFun q _ _

private lemma intervalIntegral_blockPulse_mul {q k : ℕ} (hk : k < q) (g : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, blockPulse q k t * g (2 * (q : ℝ) * t - 2 * (k : ℝ) - 1) =
      (2 * (q : ℝ))⁻¹ * ∫ u in (-1 : ℝ)..1, g u := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have h2q : (2 * (q : ℝ)) ≠ 0 := by positivity
  have hind : (fun t ↦ blockPulse q k t * g (2 * (q : ℝ) * t - 2 * (k : ℝ) - 1)) =
      (subinterval q k).indicator (fun t ↦ g (2 * (q : ℝ) * t - 2 * (k : ℝ) - 1)) := by
    ext t; rw [blockPulse_eq_indicator hk]
    by_cases ht : t ∈ subinterval q k <;> simp [ht]
  rw [intervalIntegral_zero_one_eq_setIntegral_Ico, hind,
    setIntegral_indicator (measurableSet_subinterval q k),
    Set.inter_eq_self_of_subset_right (subinterval_subset_Ico hk),
    subinterval, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (div_le_div_of_nonneg_right (by linarith) hq.le)]
  have hsub := intervalIntegral.integral_comp_mul_sub
    (a := (k : ℝ) / q) (b := ((k : ℝ) + 1) / q) g h2q (2 * (k : ℝ) + 1)
  have hrew : (fun t : ℝ ↦ g (2 * (q : ℝ) * t - 2 * (k : ℝ) - 1)) =
      fun t : ℝ ↦ g (2 * (q : ℝ) * t - (2 * (k : ℝ) + 1)) := by ext t; ring_nf
  have ha : 2 * (q : ℝ) * ((k : ℝ) / q) - (2 * (k : ℝ) + 1) = -1 := by
    field_simp [hq.ne']; ring
  have hb : 2 * (q : ℝ) * (((k : ℝ) + 1) / q) - (2 * (k : ℝ) + 1) = 1 := by
    field_simp [hq.ne']; ring
  rw [hrew, hsub, ha, hb, smul_eq_mul]

/-- $L^2([0, 1))$ orthogonality and squared norm of `PaperLib.HybridLegendre.hybridFun` for
`k < q` and `l < q`. -/
theorem integral_hybridFun_mul_hybridFun {q k l : ℕ} (hk : k < q) (_hl : l < q) (m n : ℕ) :
    ∫ t in (0 : ℝ)..1, hybridFun q k m t * hybridFun q l n t =
      if k = l ∧ m = n then ((q : ℝ) * (2 * (m : ℝ) + 1))⁻¹ else 0 := by
  have hmul : (fun t ↦ hybridFun q k m t * hybridFun q l n t) =
      fun t ↦ (blockPulse q k t * blockPulse q l t) *
        ((Polynomial.legendre m).eval (2 * (q : ℝ) * t - 2 * (k : ℝ) - 1) *
         (Polynomial.legendre n).eval (2 * (q : ℝ) * t - 2 * (l : ℝ) - 1)) := by
    ext t; simp only [hybridFun_apply]; ring
  rw [hmul]
  simp_rw [blockPulse_mul_blockPulse]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte, true_and]
    rw [intervalIntegral_blockPulse_mul hk
        (fun u ↦ (Polynomial.legendre m).eval u * (Polynomial.legendre n).eval u),
      Polynomial.integral_legendre_mul_legendre]
    split_ifs with hmn
    · subst hmn
      have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
      have hm : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
      field_simp [hq.ne', hm.ne']
    · simp
  · simp [hkl]

/-- The $L^2([0, 1))$-normalized hybrid Legendre--block-pulse function:
`\hat{b}_{km}(t) = \sqrt{q(2m + 1)}\, b_{km}(t)`. -/
@[expose]
def hybridOrthonormal (q k m : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt ((q : ℝ) * (2 * (m : ℝ) + 1)) * hybridFun q k m t

/-- Definitional unfolding of `PaperLib.HybridLegendre.hybridOrthonormal`. -/
lemma hybridOrthonormal_def (q k m : ℕ) :
    hybridOrthonormal q k m =
      fun t ↦ Real.sqrt ((q : ℝ) * (2 * (m : ℝ) + 1)) * hybridFun q k m t := rfl

/-- Pointwise evaluation formula for `PaperLib.HybridLegendre.hybridOrthonormal`. -/
@[grind =]
lemma hybridOrthonormal_apply (q k m : ℕ) (t : ℝ) :
    hybridOrthonormal q k m t =
      Real.sqrt ((q : ℝ) * (2 * (m : ℝ) + 1)) * hybridFun q k m t := rfl

/-- At `q = 0`, `hybridOrthonormal 0 k m` vanishes everywhere. -/
@[simp]
theorem hybridOrthonormal_zero (k m : ℕ) (t : ℝ) : hybridOrthonormal 0 k m t = 0 := by
  simp [hybridOrthonormal_apply]

/-- Measurability of `PaperLib.HybridLegendre.hybridOrthonormal q k m`. -/
@[fun_prop]
theorem measurable_hybridOrthonormal (q k m : ℕ) : Measurable (hybridOrthonormal q k m) :=
  measurable_const.mul (measurable_hybridFun q k m)

/-- `hybridOrthonormal q k m` belongs to `L²([0, 1))`. -/
theorem memLp_hybridOrthonormal (q k m : ℕ) :
    MemLp (hybridOrthonormal q k m) 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  (memLp_hybridFun q k m).const_mul _

/-- $L^2([0, 1))$ orthonormality of `PaperLib.HybridLegendre.hybridOrthonormal` for `k < q` and
`l < q`. -/
theorem integral_hybridOrthonormal_mul {q k l : ℕ} (hk : k < q) (hl : l < q) (m n : ℕ) :
    ∫ t in (0 : ℝ)..1, hybridOrthonormal q k m t * hybridOrthonormal q l n t =
      if k = l ∧ m = n then 1 else 0 := by
  have hmul : (fun t ↦ hybridOrthonormal q k m t * hybridOrthonormal q l n t) =
      fun t ↦ (Real.sqrt ((q : ℝ) * (2 * (m : ℝ) + 1)) *
        Real.sqrt ((q : ℝ) * (2 * (n : ℝ) + 1))) *
        (hybridFun q k m t * hybridFun q l n t) := by
    ext t; simp only [hybridOrthonormal_apply]; ring
  rw [hmul, intervalIntegral.integral_const_mul, integral_hybridFun_mul_hybridFun hk hl m n]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    have hpos : (0 : ℝ) < (q : ℝ) * (2 * (m : ℝ) + 1) := by
      have : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
      positivity
    rw [Real.mul_self_sqrt hpos.le, mul_inv_cancel₀ hpos.ne']
  · simp

end HybridFunctions

-- ## Hilbert basis of `L²([0, 1))`

section HybridHilbertBasis

/-- The `(k, m)`-th normalized hybrid basis vector in `L²([0, 1))`. -/
def hybridOrthonormalLp (q : ℕ) (km : Fin q × ℕ) :
    Lp ℝ 2 (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  (memLp_hybridOrthonormal q km.1 km.2).toLp (hybridOrthonormal q km.1 km.2)

/-- Almost-everywhere representative of `PaperLib.HybridLegendre.hybridOrthonormalLp`. -/
theorem coeFn_hybridOrthonormalLp (q : ℕ) (km : Fin q × ℕ) :
    (hybridOrthonormalLp q km : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)]
      hybridOrthonormal q km.1 km.2 :=
  MemLp.coeFn_toLp _

/-- Inner product with `hybridOrthonormalLp q km` in `L²([0, 1))`. -/
theorem inner_hybridOrthonormalLp_eq (q : ℕ)
    (f : Lp ℝ 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) (km : Fin q × ℕ) :
    @inner ℝ _ _ f (hybridOrthonormalLp q km) =
      ∫ t in (0 : ℝ)..1, f t * hybridOrthonormal q km.1 km.2 t := by
  rw [L2.inner_def, intervalIntegral_zero_one_eq_setIntegral_Ico]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_hybridOrthonormalLp q km] with t ht
  rw [ht, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Orthonormality of `hybridOrthonormalLp q` in `L²([0, 1))`. -/
theorem orthonormal_hybridOrthonormalLp (q : ℕ) : Orthonormal ℝ (hybridOrthonormalLp q) := by
  rw [orthonormal_iff_ite]
  intro ⟨k, m⟩ ⟨l, n⟩
  rw [inner_hybridOrthonormalLp_eq]
  have hcoe : ∫ t in (0 : ℝ)..1, (hybridOrthonormalLp q (k, m) : ℝ → ℝ) t *
        hybridOrthonormal q l n t =
      ∫ t in (0 : ℝ)..1, hybridOrthonormal q k m t * hybridOrthonormal q l n t := by
    rw [intervalIntegral_zero_one_eq_setIntegral_Ico, intervalIntegral_zero_one_eq_setIntegral_Ico]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_hybridOrthonormalLp q (k, m)] with t ht; rw [ht]
  rw [hcoe, integral_hybridOrthonormal_mul k.isLt l.isLt m n]
  simp [Prod.ext_iff, Fin.ext_iff]

private lemma ae_eq_zero_on_subinterval_of_forall_integral {q k : ℕ} (hk : k < q) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1)))
    (horth : ∀ m : ℕ, ∫ t in (0 : ℝ)..1, f t * hybridFun q k m t = 0) :
    f =ᵐ[volume.restrict (subinterval q k)] 0 := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk)
  have h2q : (2 * (q : ℝ)) ≠ 0 := by positivity
  let F : ℝ → ℝ := (subinterval q k).indicator f
  have hF_mem : MemLp F 2 volume :=
    (memLp_indicator_iff_restrict (measurableSet_subinterval q k).nullMeasurableSet).mpr
      (hf.mono_measure (Measure.restrict_mono (subinterval_subset_Ico hk) le_rfl))
  let ψ : ℝ → ℝ := fun u ↦ (2 * (q : ℝ))⁻¹ * u + (2 * (k : ℝ) + 1) / (2 * (q : ℝ))
  let φ : ℝ → ℝ := fun t ↦ 2 * (q : ℝ) * t - (2 * (k : ℝ) + 1)
  have hψ_meas : Measurable ψ := by fun_prop
  have hφ_meas : Measurable φ := by fun_prop
  have hmap_ψ : volume.map ψ = ENNReal.ofReal (2 * (q : ℝ)) • volume := by
    simpa [ψ, abs_inv, abs_of_pos hq] using
      TauCeti.map_volume_mul_add (inv_ne_zero h2q) ((2 * (k : ℝ) + 1) / (2 * (q : ℝ)))
  have hFψ_mem : MemLp (F ∘ ψ) 2 (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
    ((hF_mem.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving
      ⟨hψ_meas, hmap_ψ⟩).mono_measure Measure.restrict_le_self
  have hcomp_id : ∀ t : ℝ, ψ (φ t) = t := fun t ↦ by dsimp [ψ, φ]; field_simp [h2q]; ring
  have hcomp_id' : ∀ u : ℝ, φ (ψ u) = u := fun u ↦ by dsimp [ψ, φ]; field_simp [h2q]; ring
  have hint_g : ∀ m : ℕ,
      ∫ u in Set.Icc (-1 : ℝ) 1, (F ∘ ψ) u * (Polynomial.legendre m).eval u = 0 := by
    intro m
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hsub := intervalIntegral.integral_comp_mul_sub
      (a := (k : ℝ) / q) (b := ((k : ℝ) + 1) / q)
      (fun u ↦ (F ∘ ψ) u * (Polynomial.legendre m).eval u) h2q (2 * (k : ℝ) + 1)
    have ha : 2 * (q : ℝ) * ((k : ℝ) / q) - (2 * (k : ℝ) + 1) = -1 := by
      field_simp [hq.ne']; ring
    have hb : 2 * (q : ℝ) * (((k : ℝ) + 1) / q) - (2 * (k : ℝ) + 1) = 1 := by
      field_simp [hq.ne']; ring
    rw [ha, hb, smul_eq_mul] at hsub
    have h_eq : ∫ t in ((k : ℝ) / q)..(((k : ℝ) + 1) / q),
        (F ∘ ψ) (2 * (q : ℝ) * t - (2 * (k : ℝ) + 1)) *
          (Polynomial.legendre m).eval (2 * (q : ℝ) * t - (2 * (k : ℝ) + 1)) =
        ∫ t in (0 : ℝ)..1, f t * hybridFun q k m t := by
      have h1 : (fun t : ℝ ↦ (F ∘ ψ) (2 * (q : ℝ) * t - (2 * (k : ℝ) + 1)) *
            (Polynomial.legendre m).eval (2 * (q : ℝ) * t - (2 * (k : ℝ) + 1))) =
          fun t : ℝ ↦ F t * (Polynomial.legendre m).eval (2 * (q : ℝ) * t - 2 * (k : ℝ) - 1) := by
        ext t
        rw [Function.comp_apply, show 2 * (q : ℝ) * t - (2 * (k : ℝ) + 1) = φ t from rfl,
          hcomp_id t]
        congr 2; dsimp [φ]; ring
      rw [h1, intervalIntegral_zero_one_eq_setIntegral_Ico]
      have h2 : (fun t : ℝ ↦ f t * hybridFun q k m t) =
          (fun t : ℝ ↦ F t * (Polynomial.legendre m).eval (2 * (q : ℝ) * t - 2 * (k : ℝ) - 1)) := by
        ext t; rw [hybridFun_apply, blockPulse_eq_indicator hk]
        by_cases ht : t ∈ subinterval q k <;> simp [F, ht]
      have h3 : (fun t : ℝ ↦ F t * (Polynomial.legendre m).eval
            (2 * (q : ℝ) * t - 2 * (k : ℝ) - 1)) =
          (subinterval q k).indicator
            (fun t ↦ f t * (Polynomial.legendre m).eval (2 * (q : ℝ) * t - 2 * (k : ℝ) - 1)) := by
        ext t; by_cases ht : t ∈ subinterval q k <;> simp [F, ht]
      rw [h2, h3, setIntegral_indicator (measurableSet_subinterval q k),
        Set.inter_eq_self_of_subset_right (subinterval_subset_Ico hk), subinterval,
        intervalIntegral.integral_of_le (div_le_div_of_nonneg_right (by linarith) hq.le),
        integral_Ioc_eq_integral_Ioo, ← integral_Ico_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ico fun t ht ↦ Set.indicator_of_mem ht _
    rw [h_eq, horth m] at hsub
    exact (mul_eq_zero.mp hsub.symm).resolve_left (inv_ne_zero h2q)
  have hzero_vol : (F ∘ ψ) =ᵐ[volume] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {u | (F ∘ ψ) u ≠ 0} ⊆ {u | (F ∘ ψ) u ≠ 0} ∩ Set.Icc (-1 : ℝ) 1 := by
      intro u hu
      refine ⟨hu, ?_⟩
      have hmem : ψ u ∈ subinterval q k := by
        by_contra hnot; apply hu; simp [Function.comp_apply, F, Set.indicator_of_notMem hnot]
      have hmem_Ico : u ∈ Set.Ico (-1 : ℝ) 1 := by
        rw [← hcomp_id' u]
        have ht1 : (k : ℝ) ≤ (q : ℝ) * ψ u := by
          simpa only [mul_comm] using (div_le_iff₀ hq).mp hmem.1
        have ht2 : (q : ℝ) * ψ u < (k : ℝ) + 1 := by
          simpa only [mul_comm] using (lt_div_iff₀ hq).mp hmem.2
        exact ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
      exact Set.Ico_subset_Icc_self hmem_Ico
    have hnull : volume ({u | (F ∘ ψ) u ≠ 0} ∩ Set.Icc (-1 : ℝ) 1) = 0 := by
      rw [← Measure.restrict_apply' measurableSet_Icc]
      exact ae_iff.mp
        (PaperLib.Polynomial.ae_eq_zero_of_forall_integral_legendre_mul_eq_zero hFψ_mem hint_g)
    exact measure_mono_null hsub hnull
  have hmap_φ : volume.map φ = ENNReal.ofReal (2 * (q : ℝ))⁻¹ • volume := by
    simpa [φ, sub_eq_add_neg, abs_of_pos hq] using
      TauCeti.map_volume_mul_add h2q (-(2 * (k : ℝ) + 1))
  have hqmp_φ : QuasiMeasurePreserving φ volume volume :=
    ⟨hφ_meas.aemeasurable,
      hmap_φ.absolutelyContinuous.trans (Measure.AbsolutelyContinuous.rfl.smul_left _)⟩
  have hF_zero : F =ᵐ[volume] 0 := by
    filter_upwards [hqmp_φ.ae hzero_vol] with t ht
    simpa [Function.comp_apply, hcomp_id t] using ht
  rw [Filter.EventuallyEq, ae_restrict_iff' (measurableSet_subinterval q k)]
  filter_upwards [hF_zero] with t ht htk
  simpa [F, Set.indicator_of_mem htk] using ht

/-- Completeness of `hybridFun`: if `0 < q` and `f ∈ L²([0, 1))` satisfies
`∫ t in 0..1, f t * hybridFun q k m t = 0` for all `k : Fin q` and `m : ℕ`, then `f = 0`
almost everywhere on `[0, 1)`. -/
theorem ae_eq_zero_of_forall_integral_hybridFun_mul_eq_zero {q : ℕ} (hq : 0 < q) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1)))
    (horth : ∀ (k : Fin q) (m : ℕ), ∫ t in (0 : ℝ)..1, f t * hybridFun q k m t = 0) :
    f =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)] 0 := by
  rw [← iUnion_subinterval_eq_Ico hq, Filter.EventuallyEq, ae_restrict_iUnion_iff]
  exact fun k ↦ ae_eq_zero_on_subinterval_of_forall_integral k.isLt hf (horth k)

/-- Trivial orthogonal complement of `span (range (hybridOrthonormalLp q))` for `0 < q`. -/
theorem orthogonal_span_range_hybridOrthonormalLp_eq_bot (q : ℕ) (hq : 0 < q) :
    (Submodule.span ℝ (Set.range (hybridOrthonormalLp q)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal] at hf
  have horth : ∀ (k : Fin q) (m : ℕ),
      ∫ t in (0 : ℝ)..1, (f : ℝ → ℝ) t * hybridFun q k m t = 0 := by
    intro k m
    have h0 := hf (hybridOrthonormalLp q (k, m)) (Submodule.subset_span ⟨(k, m), rfl⟩)
    rw [real_inner_comm, inner_hybridOrthonormalLp_eq] at h0
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hc_pos : (0 : ℝ) < Real.sqrt ((q : ℝ) * (2 * (m : ℝ) + 1)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hmul : (fun t ↦ (f : ℝ → ℝ) t * hybridOrthonormal q k m t) =
        fun t ↦ Real.sqrt ((q : ℝ) * (2 * (m : ℝ) + 1)) *
          ((f : ℝ → ℝ) t * hybridFun q k m t) := by
      ext t; rw [hybridOrthonormal_apply]; ring
    rw [hmul, intervalIntegral.integral_const_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hc_pos.ne'
  exact (Lp.eq_zero_iff_ae_eq_zero).mpr
    (ae_eq_zero_of_forall_integral_hybridFun_mul_eq_zero hq (Lp.memLp f) horth)

/-- Complete orthonormal Hilbert basis of `L²([0, 1))` formed by the normalized hybrid
Legendre--block-pulse functions `hybridOrthonormal`. -/
def hybridHilbertBasis (q : ℕ) (hq : 0 < q) :
    HilbertBasis (Fin q × ℕ) ℝ (Lp ℝ 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_hybridOrthonormalLp q)
    (orthogonal_span_range_hybridOrthonormalLp_eq_bot q hq)

/-- Almost-everywhere representative of the `(k, m)`-th vector of `hybridHilbertBasis`. -/
theorem coeFn_hybridHilbertBasis (q : ℕ) (hq : 0 < q) (km : Fin q × ℕ) :
    (hybridHilbertBasis q hq km : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)]
      hybridOrthonormal q km.1 km.2 := by
  rw [hybridHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact coeFn_hybridOrthonormalLp q km

/-- Exact integral formula for the `L²([0, 1))` inner product with `hybridHilbertBasis q hq km`. -/
theorem inner_hybridHilbertBasis_eq (q : ℕ) (hq : 0 < q)
    (f : Lp ℝ 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) (km : Fin q × ℕ) :
    @inner ℝ _ _ f (hybridHilbertBasis q hq km) =
      ∫ t in (0 : ℝ)..1, f t * hybridOrthonormal q km.1 km.2 t := by
  rw [hybridHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact inner_hybridOrthonormalLp_eq q f km

/-- Parseval `HasSum` identity in `L²([0, 1))` with respect to `hybridOrthonormal`. -/
theorem hasSum_sq_integral_hybridOrthonormal_mul (q : ℕ) (hq : 0 < q)
    (f : Lp ℝ 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    HasSum (fun km : Fin q × ℕ ↦
        (∫ t in (0 : ℝ)..1, f t * hybridOrthonormal q km.1 km.2 t) ^ 2)
      (‖f‖ ^ 2) := by
  have h := (hybridHilbertBasis q hq).hasSum_norm_sq_inner f
  refine h.congr_fun fun km ↦ ?_
  rw [real_inner_comm, inner_hybridHilbertBasis_eq, Real.norm_eq_abs, sq_abs]

/-- Parseval's identity in `L²([0, 1))` for `hybridFun`:
`‖f‖^2 = ∑' km : Fin q × ℕ, q * (2 * km.2 + 1) * (∫ t in 0..1, f t * hybridFun q km.1 km.2 t)^2`. -/
theorem parseval_hybridFun (q : ℕ) (hq : 0 < q)
    (f : Lp ℝ 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    ‖f‖ ^ 2 = ∑' km : Fin q × ℕ,
      (q : ℝ) * (2 * (km.2 : ℝ) + 1) * (∫ t in (0 : ℝ)..1, f t * hybridFun q km.1 km.2 t) ^ 2 := by
  rw [(hasSum_sq_integral_hybridOrthonormal_mul q hq f).tsum_eq.symm]
  refine tsum_congr fun km ↦ ?_
  have hmul : (fun t ↦ f t * hybridOrthonormal q km.1 km.2 t) =
      fun t ↦ Real.sqrt ((q : ℝ) * (2 * (km.2 : ℝ) + 1)) * (f t * hybridFun q km.1 km.2 t) := by
    ext t; rw [hybridOrthonormal_apply]; ring
  rw [hmul, intervalIntegral.integral_const_mul, mul_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (q : ℝ) * (2 * (km.2 : ℝ) + 1))]

/-- Parseval's identity in `L²([0, 1))` for any `MemLp f 2` function on `[0, 1)`. -/
theorem parseval_hybridFun_of_memLp (q : ℕ) (hq : 0 < q) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    ∫ t in (0 : ℝ)..1, (f t) ^ 2 = ∑' km : Fin q × ℕ,
      (q : ℝ) * (2 * (km.2 : ℝ) + 1) * (∫ t in (0 : ℝ)..1, f t * hybridFun q km.1 km.2 t) ^ 2 := by
  rw [integral_sq_Ico_eq_norm_toLp_sq hf, parseval_hybridFun q hq (hf.toLp f)]
  refine tsum_congr fun km ↦ ?_
  congr 2
  rw [intervalIntegral_zero_one_eq_setIntegral_Ico, intervalIntegral_zero_one_eq_setIntegral_Ico]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with t ht; rw [ht]

end HybridHilbertBasis

-- ## Non-vacuity and sharpness witnesses

section Witnesses

-- Non-vacuity witness: the `(0, 0)`-th vector of `hybridHilbertBasis 2` has unit norm.
example :
    ‖hybridHilbertBasis 2 (by norm_num) (0, 0)‖ = 1 :=
  (hybridHilbertBasis 2 (by norm_num)).orthonormal.1 (0, 0)

-- Concrete partition-of-unity witness at `q = 2` and `t = 1 / 4`.
example : ∑ k : Fin 2, blockPulse 2 k (1 / 4) = 1 :=
  sum_blockPulse_eq_one (by norm_num) (by norm_num : (1 / 4 : ℝ) ∈ Set.Ico (0 : ℝ) 1)

end Witnesses

end PaperLib.HybridLegendre
