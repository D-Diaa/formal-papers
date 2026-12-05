/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Function.VariableLp.Defs
public import PaperLib.Analysis.Normed.BanachLattice.DisjointOperators

import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Riesz–Fischer Completeness, Closed-Graph Inclusions, and Classical Specializations

Completeness, Banach function lattice structure, closed-graph automatic continuity of inclusions,
and classical specializations of `PaperLib.MeasureTheory.VariableExponentLp`:

1. **Riesz–Fischer completeness and function lattice**: convergence of norm-summable series,
   almost-everywhere absolute summability, `CompleteSpace (VariableExponentLp p μ)`,
   `PaperLib.MeasureTheory.FunctionLattice α μ (VariableExponentLp p μ)`, and almost-everywhere
   convergent subsequences of norm-convergent sequences.
2. **Closed-graph automatic continuity**: equivalence between set-theoretic inclusion and subspace
   inclusion (`PaperLib.MeasureTheory.forall_memVariableLp_imp_iff`), continuous positive
   injective inclusion `PaperLib.MeasureTheory.VariableExponentLp.inclusionCLM` via Banach's
   closed graph theorem, commutation with `PaperLib.MeasureTheory.VariableExponentLp.setRestrict`,
   and the function-level seminorm bound
   `PaperLib.MeasureTheory.exists_eVariableLpNorm_le_of_subset`.
3. **Constant-exponent specialization**: `PaperLib.MeasureTheory.eVariableLpNorm_const`,
   `PaperLib.MeasureTheory.memVariableLp_const_iff`, and order-preserving linear isometric
   equivalences `PaperLib.MeasureTheory.VariableExponentLp.constEquivLp` and
   `PaperLib.MeasureTheory.VariableExponentLp.oneEquivLp`.
4. **Nakano sequence space specialization**: `PaperLib.MeasureTheory.nakanoSeqModular`,
   `PaperLib.MeasureTheory.eNakanoSeqNorm`, `PaperLib.MeasureTheory.nakanoSeqNorm`,
   `PaperLib.MeasureTheory.MemNakanoSeq`, the complete Banach lattice
   `PaperLib.MeasureTheory.NakanoSeq`, canonical coordinate unit vectors
   `PaperLib.MeasureTheory.NakanoSeq.single`, and the order-preserving linear isometric equivalence
   `PaperLib.MeasureTheory.VariableExponentLp.countEquivNakanoSeq`.

## Main declarations

* `PaperLib.MeasureTheory.VariableExponentLp.ae_summable_norm_of_summable_norm`,
  `PaperLib.MeasureTheory.VariableExponentLp.ae_summable_of_summable_norm`,
  `PaperLib.MeasureTheory.VariableExponentLp.memVariableLp_tsum_of_summable_norm`,
  `PaperLib.MeasureTheory.VariableExponentLp.hasSum_of_summable_norm`,
  `PaperLib.MeasureTheory.VariableExponentLp.instCompleteSpace`,
  `PaperLib.MeasureTheory.VariableExponentLp.coeFn_tsum`,
  `PaperLib.MeasureTheory.VariableExponentLp.norm_tsum_le`,
  `PaperLib.MeasureTheory.VariableExponentLp.instFunctionLattice`,
  `PaperLib.MeasureTheory.VariableExponentLp.exists_subseq_ae_tendsto_of_tendsto`.
* `PaperLib.MeasureTheory.forall_memVariableLp_imp_iff`,
  `PaperLib.MeasureTheory.VariableExponentLp.inclusionLinearMap`,
  `PaperLib.MeasureTheory.VariableExponentLp.inclusionCLM`,
  `PaperLib.MeasureTheory.VariableExponentLp.inclusionCLM_injective`,
  `PaperLib.MeasureTheory.VariableExponentLp.inclusionCLM_setRestrict`,
  `PaperLib.MeasureTheory.exists_eVariableLpNorm_le_of_subset`.
* `PaperLib.MeasureTheory.eVariableLpNorm_const`,
  `PaperLib.MeasureTheory.memVariableLp_const_iff`,
  `PaperLib.MeasureTheory.VariableExponentLp.constEquivLp`,
  `PaperLib.MeasureTheory.VariableExponentLp.oneEquivLp`.
* `PaperLib.MeasureTheory.nakanoSeqModular`, `PaperLib.MeasureTheory.eNakanoSeqNorm`,
  `PaperLib.MeasureTheory.nakanoSeqNorm`, `PaperLib.MeasureTheory.MemNakanoSeq`,
  `PaperLib.MeasureTheory.NakanoSeq`, `PaperLib.MeasureTheory.NakanoSeq.single`,
  `PaperLib.MeasureTheory.VariableExponentLp.countEquivNakanoSeq`.
* `PaperLib.MeasureTheory.NakanoSeq.not_module_finite_unboundedCountExponent_and_hasSum_geom`,
  `PaperLib.MeasureTheory.VariableExponentLp.exists_nonconst_inclusionCLM_Ioo`,
  `PaperLib.MeasureTheory.not_forall_memVariableLp_two_imp_one_count`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### 1. Riesz–Fischer Completeness and `FunctionLattice` Instance -/

namespace VariableExponentLp

section Completeness

variable {α : Type*} [MeasurableSpace α] {p : α → ℝ} [IsExponent p] {μ : Measure α}

private lemma coeFn_finset_sum {ι : Type*} (s : Finset ι) (g : ι → VariableExponentLp p μ) :
    ⇑(∑ i ∈ s, g i) =ᵐ[μ] fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction with
  | empty =>
    filter_upwards [coeFn_zero (p := p) (μ := μ)] with x hx; simpa using hx
  | insert a t ha ih =>
    filter_upwards [coeFn_add (g a) (∑ i ∈ t, g i), ih] with x hadd hsum
    rw [Finset.sum_insert ha, hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

private lemma aemeasurable_finset_enorm_div_rpow (f : ℕ → VariableExponentLp p μ) (c : ℝ) (N : ℕ) :
    AEMeasurable (fun x ↦
      ((∑ n ∈ Finset.range N, ‖(f n : α → ℝ) x‖ₑ) / ENNReal.ofReal c) ^ p x) μ :=
  ((Finset.aemeasurable_fun_sum (Finset.range N) fun n _ ↦
    (f n).aestronglyMeasurable.eNorm).div_const _).pow IsExponent.aemeasurable

private lemma aemeasurable_tsum_enorm_div_rpow (f : ℕ → VariableExponentLp p μ) (c : ℝ) :
    AEMeasurable (fun x ↦ ((∑' n, ‖(f n : α → ℝ) x‖ₑ) / ENNReal.ofReal c) ^ p x) μ := by
  have heq : (fun x ↦ ((∑' n, ‖(f n : α → ℝ) x‖ₑ) / ENNReal.ofReal c) ^ p x) =
      fun x ↦ ⨆ N : ℕ, ((∑ n ∈ Finset.range N, ‖(f n : α → ℝ) x‖ₑ) /
        ENNReal.ofReal c) ^ p x := by
    ext x
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_div, ENNReal.iSup_rpow_of_pos (IsExponent.pos x)]
  rw [heq]; exact AEMeasurable.iSup (aemeasurable_finset_enorm_div_rpow f c)

private lemma lintegral_tsum_enorm_div_rpow_le_one {f : ℕ → VariableExponentLp p μ}
    (hf : Summable (fun n ↦ ‖f n‖)) {c : ℝ} (hc : 0 < c) (hSc : ∑' n, ‖f n‖ ≤ c) :
    ∫⁻ x, ((∑' n, ‖(f n : α → ℝ) x‖ₑ) / ENNReal.ofReal c) ^ p x ∂μ ≤ 1 := by
  let u : ℕ → α → ℝ≥0∞ := fun N x ↦
    ((∑ n ∈ Finset.range N, ‖(f n : α → ℝ) x‖ₑ) / ENNReal.ofReal c) ^ p x
  have hu_le : ∀ N, ∫⁻ x, u N x ∂μ ≤ 1 := fun N ↦ by
    let gN : VariableExponentLp p μ := ∑ n ∈ Finset.range N, |f n|
    have hgN_norm : ‖gN‖ ≤ c := (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum fun n _ ↦ (norm_abs_eq_norm (f n)).le).trans <|
        (hf.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _).trans hSc
    have hmod := (gN.norm_le_iff hc).mp hgN_norm
    have hae : (fun x ↦ gN x / c) =ᵐ[μ]
        fun x ↦ (∑ n ∈ Finset.range N, |(f n : α → ℝ) x|) / c := by
      filter_upwards [coeFn_finset_sum (Finset.range N) (fun n ↦ |f n|),
        ae_all_iff.mpr fun n ↦ coeFn_abs (f n)] with x hsum habs
      rw [hsum]; congr 1; exact Finset.sum_congr rfl fun n _ ↦ habs n
    rw [eVarLpModular_congr_ae hae, eVarLpModular_def] at hmod
    refine (lintegral_congr fun x ↦ ?_).trans_le hmod
    dsimp [u]; congr 1
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg
        (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hc.le),
      ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _]
    simp_rw [← Real.eNorm_eq_ofReal_abs]
  have hu_mono : ∀ x, Monotone (fun N ↦ u N x) := fun x M N hMN ↦
    ENNReal.rpow_le_rpow (ENNReal.div_le_div_right
      (Finset.sum_le_sum_of_subset (Finset.range_mono hMN)) _) (IsExponent.nonneg x)
  have hmct :=
    lintegral_iSup' (aemeasurable_finset_enorm_div_rpow f c) (Eventually.of_forall hu_mono)
  simp_rw [show ∀ x, (⨆ N, ((∑ n ∈ Finset.range N, ‖(f n : α → ℝ) x‖ₑ) /
      ENNReal.ofReal c) ^ p x) = ((∑' n, ‖(f n : α → ℝ) x‖ₑ) / ENNReal.ofReal c) ^ p x from
    fun x ↦ by rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_div,
      ENNReal.iSup_rpow_of_pos (IsExponent.pos x)]] at hmct
  exact hmct.trans_le (iSup_le hu_le)

private lemma eVarLpModular_tsum_div_le_one {f : ℕ → VariableExponentLp p μ}
    (hf : Summable (fun n ↦ ‖f n‖)) {c : ℝ} (hc : 0 < c) (hSc : ∑' n, ‖f n‖ ≤ c) :
    eVarLpModular p (fun x ↦ (∑' n, (f n : α → ℝ) x) / c) μ ≤ 1 := by
  rw [eVarLpModular_def]
  refine (lintegral_mono fun x ↦ ?_).trans (lintegral_tsum_enorm_div_rpow_le_one hf hc hSc)
  refine ENNReal.rpow_le_rpow ?_ (IsExponent.nonneg x)
  rw [Real.eNorm_eq_ofReal_abs, abs_div, abs_of_pos hc,
    ENNReal.ofReal_div_of_pos hc, ← Real.eNorm_eq_ofReal_abs]
  exact ENNReal.div_le_div_right eNorm_tsum_le_tsum_eNorm _

/-- For every norm-summable sequence `f : ℕ → VariableExponentLp p μ`, the scalar series
`∑' n, |(f n : α → ℝ) x|` converges `μ`-almost everywhere. -/
theorem ae_summable_norm_of_summable_norm {f : ℕ → VariableExponentLp p μ}
    (hf : Summable (fun n ↦ ‖f n‖)) :
    ∀ᵐ x ∂μ, Summable (fun n ↦ |(f n : α → ℝ) x|) := by
  let c : ℝ := (∑' n, ‖f n‖) + 1
  have hc : 0 < c := add_pos_of_nonneg_of_pos (tsum_nonneg fun _ ↦ norm_nonneg _) zero_lt_one
  have hfin : ∀ᵐ x ∂μ, ((∑' n, ‖(f n : α → ℝ) x‖ₑ) / ENNReal.ofReal c) ^ p x < ∞ :=
    ae_lt_top' (aemeasurable_tsum_enorm_div_rpow f c)
      ((lintegral_tsum_enorm_div_rpow_le_one hf hc
        (le_add_of_nonneg_right zero_le_one)).trans_lt ENNReal.one_lt_top).ne
  filter_upwards [hfin] with x hx
  have hdiv_lt : (∑' n, ‖(f n : α → ℝ) x‖ₑ) / ENNReal.ofReal c < ∞ :=
    (ENNReal.rpow_lt_top_iff_of_pos (IsExponent.pos x)).mp hx
  have hsum_ne_top : ∑' n, ‖(f n : α → ℝ) x‖ₑ ≠ ∞ := fun htop ↦ by
    rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at hdiv_lt
    exact lt_irrefl ∞ hdiv_lt
  simpa only [Real.norm_eq_abs] using tsum_eNorm_ne_top_iff_summable_norm.mp hsum_ne_top

/-- For every norm-summable sequence `f : ℕ → VariableExponentLp p μ`, the pointwise series
`∑' n, (f n : α → ℝ) x` converges `μ`-almost everywhere. -/
theorem ae_summable_of_summable_norm {f : ℕ → VariableExponentLp p μ}
    (hf : Summable (fun n ↦ ‖f n‖)) :
    ∀ᵐ x ∂μ, Summable (fun n ↦ (f n : α → ℝ) x) :=
  (ae_summable_norm_of_summable_norm hf).mono fun _ hx ↦
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using hx)

/-- The pointwise infinite sum `fun x ↦ ∑' n, (f n : α → ℝ) x` of a norm-summable sequence in
`VariableExponentLp p μ` belongs to `MemVarLp p · μ`. -/
theorem memVariableLp_tsum_of_summable_norm {f : ℕ → VariableExponentLp p μ}
    (hf : Summable (fun n ↦ ‖f n‖)) :
    MemVarLp p (fun x ↦ ∑' n, (f n : α → ℝ) x) μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ ∑' n, (f n : α → ℝ) x) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun n _ ↦ (f n).aestronglyMeasurable)
      ((ae_summable_of_summable_norm hf).mono fun _ hx ↦ hx.hasSum.tendsto_sum_nat)
  let c : ℝ := (∑' n, ‖f n‖) + 1
  have hc : 0 < c := add_pos_of_nonneg_of_pos (tsum_nonneg fun _ ↦ norm_nonneg _) zero_lt_one
  exact ⟨hmeas, eVarLpNorm_lt_top_of_modular_div_lt_top hc
    ((eVarLpModular_tsum_div_le_one hf hc (le_add_of_nonneg_right zero_le_one)).trans_lt
      ENNReal.one_lt_top)⟩

/-- A norm-summable series `f : ℕ → VariableExponentLp p μ` converges unconditionally in
`VariableExponentLp p μ` to the element represented by its pointwise sum
`fun x ↦ ∑' n, (f n : α → ℝ) x`. -/
theorem hasSum_of_summable_norm {f : ℕ → VariableExponentLp p μ} (hf : Summable (fun n ↦ ‖f n‖)) :
    HasSum f (MemVarLp.toVariableExponentLp (memVariableLp_tsum_of_summable_norm hf)) := by
  let g : VariableExponentLp p μ :=
    MemVarLp.toVariableExponentLp (memVariableLp_tsum_of_summable_norm hf)
  rw [hasSum_iff_tendsto_nat_of_summable_norm hf, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_sum_nat_add (fun n ↦ ‖f n‖)).eventually (Iic_mem_nhds (half_pos hε)))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  let fTail : ℕ → VariableExponentLp p μ := fun k ↦ f (k + N)
  have hfTail : Summable (fun k ↦ ‖fTail k‖) := (summable_nat_add_iff N).mpr hf
  have hae_tail : (⇑(g - ∑ n ∈ Finset.range N, f n) : α → ℝ) =ᵐ[μ]
      fun x ↦ ∑' k, (fTail k : α → ℝ) x := by
    filter_upwards [coeFn_sub g (∑ n ∈ Finset.range N, f n),
      coeFn_toVariableExponentLp (memVariableLp_tsum_of_summable_norm hf),
      coeFn_finset_sum (Finset.range N) f,
      ae_summable_of_summable_norm hf] with x hsub hg hpart hsum_x
    rw [hsub, Pi.sub_apply, hg, hpart, ← hsum_x.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hmod_tail : eVarLpModular p (fun x ↦ (g - ∑ n ∈ Finset.range N, f n) x / (ε / 2)) μ ≤
      1 := by
    rw [eVarLpModular_congr_ae (hae_tail.mono fun _ hx ↦ congrArg (· / (ε / 2)) hx)]
    exact eVarLpModular_tsum_div_le_one hfTail (half_pos hε) (hN₀ N hN)
  rw [dist_comm, dist_eq_norm]
  exact (((g - ∑ n ∈ Finset.range N, f n).norm_le_iff (half_pos hε)).mpr hmod_tail).trans_lt
    (half_lt_self hε)

end Completeness

/-- **Riesz–Fischer completeness** of `PaperLib.MeasureTheory.VariableExponentLp p μ`. -/
instance instCompleteSpace {α : Type*} [MeasurableSpace α] (p : α → ℝ) [IsExponent p]
    (μ : Measure α) : CompleteSpace (VariableExponentLp p μ) :=
  NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun _ hf ↦
    ⟨MemVarLp.toVariableExponentLp (memVariableLp_tsum_of_summable_norm hf),
      (hasSum_of_summable_norm hf).tendsto_sum_nat⟩

/-- Almost-everywhere pointwise representation of `∑' n, f n` for a norm-summable series in
`VariableExponentLp p μ`. -/
theorem coeFn_tsum {α : Type*} [MeasurableSpace α] {p : α → ℝ} [IsExponent p] {μ : Measure α}
    {f : ℕ → VariableExponentLp p μ} (hf : Summable (fun n ↦ ‖f n‖)) :
    ⇑(∑' n, f n) =ᵐ[μ] fun x ↦ ∑' n, (f n : α → ℝ) x := by
  rw [(hasSum_of_summable_norm hf).tsum_eq]
  exact coeFn_toVariableExponentLp (memVariableLp_tsum_of_summable_norm hf)

/-- Triangle inequality for norm-summable series in `VariableExponentLp p μ`. -/
theorem norm_tsum_le {α : Type*} [MeasurableSpace α] {p : α → ℝ} [IsExponent p] {μ : Measure α}
    {f : ℕ → VariableExponentLp p μ} (hf : Summable (fun n ↦ ‖f n‖)) :
    ‖∑' n, f n‖ ≤ ∑' n, ‖f n‖ :=
  norm_tsum_le_tsum_norm hf

private lemma exists_disjoint_measurableSet_of_disjoint {α : Type*} [MeasurableSpace α]
    {p : α → ℝ} [IsExponent p] {μ : Measure α} (x : ℕ → VariableExponentLp p μ)
    (hdisj : Pairwise (fun m n ↦ |x m| ⊓ |x n| = 0)) :
    ∃ (A : ℕ → Set α) (hA : ∀ n, MeasurableSet (A n)),
      Pairwise (Function.onFun Disjoint A) ∧ ∀ n, setRestrict (A n) (hA n) (x n) = x n := by
  have hdisj_ae : Pairwise (fun m n ↦ |(x m).toAEEqFun| ⊓ |(x n).toAEEqFun| = 0) :=
    fun m n hmn ↦ congrArg VariableExponentLp.toAEEqFun (hdisj hmn)
  obtain ⟨A, hA, hdisjA, hind⟩ :=
    AEEqFun.exists_disjoint_measurableSet_of_disjoint (fun n ↦ (x n).toAEEqFun) hdisj_ae
  exact ⟨A, hA, hdisjA, fun n ↦
    coeFn_inj.mpr ((coeFn_setRestrict (A n) (hA n) (x n)).trans (hind n))⟩

/-- `PaperLib.MeasureTheory.VariableExponentLp p μ` is a
`PaperLib.MeasureTheory.FunctionLattice`. -/
instance instFunctionLattice {α : Type*} [MeasurableSpace α] (p : α → ℝ)
    [IsExponent p] (μ : Measure α) : FunctionLattice α μ (VariableExponentLp p μ) where
  setRestrict := VariableExponentLp.setRestrict
  norm_setRestrict_le := VariableExponentLp.norm_setRestrict_apply_le
  setRestrict_empty := by
    ext1 f; refine coeFn_inj.mpr ?_
    filter_upwards [coeFn_setRestrict ∅ MeasurableSet.empty f,
      coeFn_zero (p := p) (μ := μ)] with x h1 h0
    rw [_root_.zero_apply, h1, h0, Set.indicator_empty, Pi.zero_apply]
  setRestrict_of_measure_zero := fun {s} hs hμs ↦ by
    ext1 f; refine coeFn_inj.mpr ?_
    have hnot : ∀ᵐ x ∂μ, x ∉ s := by simpa [ae_iff] using hμs
    filter_upwards [coeFn_setRestrict s hs f, coeFn_zero (p := p) (μ := μ), hnot]
      with x h1 h0 hxs
    rw [_root_.zero_apply, h1, h0, Set.indicator_of_notMem hxs, Pi.zero_apply]
  setRestrict_univ := by
    ext1 f; refine coeFn_inj.mpr ?_
    filter_upwards [coeFn_setRestrict Set.univ MeasurableSet.univ f] with x h1
    rw [_root_.ContinuousLinearMap.coe_id', id_eq, h1, Set.indicator_univ]
  setRestrict_inter := fun {s t} hs ht ↦ (VariableExponentLp.setRestrict_comp s t hs ht).symm
  setRestrict_union_of_disjoint := fun {s t} hs ht hst ↦ by
    ext1 f; refine coeFn_inj.mpr ?_
    filter_upwards [coeFn_setRestrict (s ∪ t) (hs.union ht) f,
      coeFn_add (setRestrict s hs f) (setRestrict t ht f),
      coeFn_setRestrict s hs f, coeFn_setRestrict t ht f] with x hu hadd hsx htx
    rw [hu, _root_.add_apply, hadd, Pi.add_apply, hsx, htx,
      Set.indicator_union_of_disjoint hst]
  setRestrict_nonneg := fun s hs _ hf ↦ VariableExponentLp.setRestrict_nonneg s hs hf
  abs_setRestrict_inf_eq_zero_of_disjoint := fun hs ht hst u v ↦
    VariableExponentLp.abs_setRestrict_inf_eq_zero u v hs ht hst
  exists_disjoint_measurableSet_of_disjoint := by exact exists_disjoint_measurableSet_of_disjoint

private def subseqLtHalfPow {α : Type*} [MeasurableSpace α] {p : α → ℝ} [IsExponent p]
    {μ : Measure α} {u : ℕ → VariableExponentLp p μ} {g : VariableExponentLp p μ}
    (hex : ∀ k N : ℕ, ∃ n ≥ N, ‖u n - g‖ < (1 / 2 : ℝ) ^ k) : ℕ → ℕ
  | 0 => Classical.choose (hex 0 0)
  | k + 1 => Classical.choose (hex (k + 1) (subseqLtHalfPow hex k + 1))

private lemma strictMono_subseqLtHalfPow {α : Type*} [MeasurableSpace α] {p : α → ℝ}
    [IsExponent p] {μ : Measure α} {u : ℕ → VariableExponentLp p μ} {g : VariableExponentLp p μ}
    (hex : ∀ k N : ℕ, ∃ n ≥ N, ‖u n - g‖ < (1 / 2 : ℝ) ^ k) : StrictMono (subseqLtHalfPow hex) :=
  strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hex (k + 1) (subseqLtHalfPow hex k + 1))).1

private lemma subseqLtHalfPow_spec {α : Type*} [MeasurableSpace α] {p : α → ℝ} [IsExponent p]
    {μ : Measure α} {u : ℕ → VariableExponentLp p μ} {g : VariableExponentLp p μ}
    (hex : ∀ k N : ℕ, ∃ n ≥ N, ‖u n - g‖ < (1 / 2 : ℝ) ^ k) :
    ∀ k, ‖u (subseqLtHalfPow hex k) - g‖ < (1 / 2 : ℝ) ^ k
  | 0 => (Classical.choose_spec (hex 0 0)).2
  | k + 1 => (Classical.choose_spec (hex (k + 1) (subseqLtHalfPow hex k + 1))).2

/-- Every norm-convergent sequence in `VariableExponentLp p μ` admits a strictly increasing
subsequence converging `μ`-almost everywhere pointwise to the limit function. -/
theorem exists_subseq_ae_tendsto_of_tendsto {α : Type*} [MeasurableSpace α] {p : α → ℝ}
    [IsExponent p] {μ : Measure α} {u : ℕ → VariableExponentLp p μ} {g : VariableExponentLp p μ}
    (hu : Tendsto u atTop (𝓝 g)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂μ, Tendsto (fun k ↦ (u (φ k) : α → ℝ) x) atTop (𝓝 ((g : α → ℝ) x)) := by
  have hex : ∀ k N : ℕ, ∃ n ≥ N, ‖u n - g‖ < (1 / 2 : ℝ) ^ k := fun k N ↦ by
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hu) ((1 / 2 : ℝ) ^ k) hpow
    exact ⟨max N M, le_max_left N M, by
      simpa [dist_eq_norm] using hM (max N M) (le_max_right N M)⟩
  let φ : ℕ → ℕ := subseqLtHalfPow hex
  have hsum : Summable (fun k ↦ ‖u (φ k) - g‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ (subseqLtHalfPow_spec hex k).le) summable_geometric_two
  refine ⟨φ, strictMono_subseqLtHalfPow hex, ?_⟩
  filter_upwards [ae_summable_norm_of_summable_norm hsum,
    ae_all_iff.mpr fun k ↦ coeFn_sub (u (φ k)) g] with x hx_sum hx_sub
  have hzero : Tendsto (fun k ↦ |((u (φ k) - g : VariableExponentLp p μ) : α → ℝ) x|) atTop (𝓝 0) :=
    hx_sum.tendsto_atTop_zero
  have hdist : Tendsto (fun k ↦ dist ((u (φ k) : α → ℝ) x) ((g : α → ℝ) x)) atTop (𝓝 0) :=
    hzero.congr fun k ↦ by rw [hx_sub k, Pi.sub_apply, Real.dist_eq]
  exact tendsto_iff_dist_tendsto_zero.mpr hdist

end VariableExponentLp

/-! ### 2. Closed-Graph Automatic Continuity of Set-Theoretic Inclusions -/

section ClosedGraphInclusion

variable {α : Type*} [MeasurableSpace α]

/-- Set-theoretic inclusion `MemVarLp p f μ → MemVarLp q f μ` across all measurable
functions is equivalent to inclusion of all elements of `VariableExponentLp p μ` in
`MemVarLp q · μ`. -/
theorem forall_memVariableLp_imp_iff {p q : α → ℝ} [IsExponent p] {μ : Measure α} :
    (∀ f : α → ℝ, MemVarLp p f μ → MemVarLp q f μ) ↔
      ∀ u : VariableExponentLp p μ, MemVarLp q u μ :=
  ⟨fun h u ↦ h u u.memVarLp,
    fun h _ hf ↦ (h (MemVarLp.toVariableExponentLp hf)).congr_ae
      (VariableExponentLp.coeFn_toVariableExponentLp hf)⟩

namespace VariableExponentLp

variable {p q : α → ℝ} [IsExponent p] [IsExponent q] {μ : Measure α}

/-- The underlying `ℝ`-linear inclusion `VariableExponentLp p μ →ₗ[ℝ] VariableExponentLp q μ`
induced by a set-theoretic inclusion `∀ f, MemVarLp p f μ → MemVarLp q f μ`. -/
@[expose] def inclusionLinearMap (h : ∀ f : α → ℝ, MemVarLp p f μ → MemVarLp q f μ) :
    VariableExponentLp p μ →ₗ[ℝ] VariableExponentLp q μ where
  toFun u := ⟨u.toAEEqFun, (h u u.memVarLp).eVarLpNorm_lt_top⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem toAEEqFun_inclusionLinearMap
    (h : ∀ f : α → ℝ, MemVarLp p f μ → MemVarLp q f μ) (u : VariableExponentLp p μ) :
    (inclusionLinearMap h u).toAEEqFun = u.toAEEqFun := rfl

private lemma continuous_inclusionLinearMap
    (h : ∀ f : α → ℝ, MemVarLp p f μ → MemVarLp q f μ) :
    Continuous (inclusionLinearMap h) := by
  refine (inclusionLinearMap h).continuous_of_isClosed_graph (IsSeqClosed.isClosed ?_)
  intro φ ⟨u, v⟩ hφ_mem hφ_lim
  simp only [SetLike.mem_coe, LinearMap.mem_graph_iff] at hφ_mem ⊢
  have h1 : Tendsto (fun n ↦ (φ n).1) atTop (𝓝 u) :=
    (continuous_fst.tendsto (u, v)).comp hφ_lim
  obtain ⟨ψ₁, hψ₁_mono, hψ₁_ae⟩ := exists_subseq_ae_tendsto_of_tendsto h1
  have h2 : Tendsto (fun k ↦ (φ (ψ₁ k)).2) atTop (𝓝 v) :=
    ((continuous_snd.tendsto (u, v)).comp hφ_lim).comp hψ₁_mono.tendsto_atTop
  obtain ⟨ψ₂, hψ₂_mono, hψ₂_ae⟩ := exists_subseq_ae_tendsto_of_tendsto h2
  have hae_eq : (u : α → ℝ) =ᵐ[μ] (v : α → ℝ) := by
    filter_upwards [hψ₁_ae, hψ₂_ae] with x hx1 hx2
    have hx1' : Tendsto (fun j ↦ ((φ (ψ₁ (ψ₂ j))).1 : α → ℝ) x) atTop (𝓝 ((u : α → ℝ) x)) :=
      hx1.comp hψ₂_mono.tendsto_atTop
    have hx2' : Tendsto (fun j ↦ ((φ (ψ₁ (ψ₂ j))).1 : α → ℝ) x) atTop (𝓝 ((v : α → ℝ) x)) := by
      refine hx2.congr fun j ↦ ?_
      rw [hφ_mem (ψ₁ (ψ₂ j))]; rfl
    exact tendsto_nhds_unique hx1' hx2'
  exact (coeFn_inj.mpr hae_eq).symm

/-- Automatic continuity via Banach's closed graph theorem: every set-theoretic inclusion
`∀ f, MemVarLp p f μ → MemVarLp q f μ` induces a continuous linear operator
`VariableExponentLp p μ →L[ℝ] VariableExponentLp q μ`. -/
@[expose] def inclusionCLM (h : ∀ f : α → ℝ, MemVarLp p f μ → MemVarLp q f μ) :
    VariableExponentLp p μ →L[ℝ] VariableExponentLp q μ where
  toLinearMap := inclusionLinearMap h
  cont := by exact continuous_inclusionLinearMap h

@[simp, grind =] theorem toAEEqFun_inclusionCLM
    (h : ∀ f : α → ℝ, MemVarLp p f μ → MemVarLp q f μ) (u : VariableExponentLp p μ) :
    (inclusionCLM h u).toAEEqFun = u.toAEEqFun := rfl

/-- Almost-everywhere representative preservation for `VariableExponentLp.inclusionCLM`. -/
theorem coeFn_inclusionCLM (h : ∀ f : α → ℝ, MemVarLp p f μ → MemVarLp q f μ)
    (u : VariableExponentLp p μ) : ⇑(inclusionCLM h u) =ᵐ[μ] ⇑u := EventuallyEq.rfl

/-- Order preservation of `VariableExponentLp.inclusionCLM`. -/
@[simp, grind =] theorem inclusionCLM_le_iff
    (h : ∀ f : α → ℝ, MemVarLp p f μ → MemVarLp q f μ) {u v : VariableExponentLp p μ} :
    inclusionCLM h u ≤ inclusionCLM h v ↔ u ≤ v := Iff.rfl

/-- Positivity of `VariableExponentLp.inclusionCLM`. -/
theorem inclusionCLM_nonneg (h : ∀ f : α → ℝ, MemVarLp p f μ → MemVarLp q f μ)
    {u : VariableExponentLp p μ} (hu : 0 ≤ u) : 0 ≤ inclusionCLM h u := hu

/-- Injectivity of `VariableExponentLp.inclusionCLM`. -/
theorem inclusionCLM_injective (h : ∀ f : α → ℝ, MemVarLp p f μ → MemVarLp q f μ) :
    Function.Injective (inclusionCLM h) := fun _ _ heq ↦
  VariableExponentLp.ext (congrArg (fun w : VariableExponentLp q μ ↦ w.toAEEqFun) heq)

/-- Commutation of `VariableExponentLp.inclusionCLM` with `VariableExponentLp.setRestrict`. -/
theorem inclusionCLM_setRestrict (h : ∀ f : α → ℝ, MemVarLp p f μ → MemVarLp q f μ)
    (s : Set α) (hs : MeasurableSet s) (u : VariableExponentLp p μ) :
    inclusionCLM h (setRestrict s hs u) = setRestrict s hs (inclusionCLM h u) := by
  refine coeFn_inj.mpr ?_
  filter_upwards [coeFn_inclusionCLM h (setRestrict s hs u), coeFn_setRestrict s hs u,
    coeFn_setRestrict s hs (inclusionCLM h u)] with x h1 h2 h3
  rw [h1, h2, h3]
  by_cases hxs : x ∈ s <;> simp [hxs]

end VariableExponentLp

/-- Function-level Luxemburg seminorm domination: if `MemVarLp p f μ → MemVarLp q f μ`
for all `f : α → ℝ`, then there exists `C ≥ 0` such that
`eVarLpNorm q f μ ≤ ENNReal.ofReal C * eVarLpNorm p f μ` for all `μ`-a.e. strongly
measurable `f`. -/
theorem exists_eVariableLpNorm_le_of_subset {p q : α → ℝ} [IsExponent p] [IsExponent q]
    {μ : Measure α} (h : ∀ f : α → ℝ, MemVarLp p f μ → MemVarLp q f μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : α → ℝ, AEStronglyMeasurable f μ →
      eVarLpNorm q f μ ≤ ENNReal.ofReal C * eVarLpNorm p f μ := by
  let I : VariableExponentLp p μ →L[ℝ] VariableExponentLp q μ := VariableExponentLp.inclusionCLM h
  let C : ℝ := max ‖I‖ 1
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_right ‖I‖ 1)
  refine ⟨C, hC_pos.le, fun f hf ↦ ?_⟩
  rcases eq_or_ne (eVarLpNorm p f μ) ∞ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hC_pos)]
    exact le_top
  · have hf_mem : MemVarLp p f μ := ⟨hf, lt_top_iff_ne_top.mpr hfin⟩
    let u : VariableExponentLp p μ := MemVarLp.toVariableExponentLp hf_mem
    have hnorm : ‖I u‖ ≤ C * ‖u‖ :=
      (I.le_opNorm u).trans (mul_le_mul_of_nonneg_right (le_max_left ‖I‖ 1) (norm_nonneg u))
    have hae : (f : α → ℝ) =ᵐ[μ] u := (VariableExponentLp.coeFn_toVariableExponentLp hf_mem).symm
    have haeI : (f : α → ℝ) =ᵐ[μ] I u := hae.trans (VariableExponentLp.coeFn_inclusionCLM h u).symm
    calc eVarLpNorm q f μ
        = eVarLpNorm q (I u) μ := eVarLpNorm_congr_ae haeI
      _ = ENNReal.ofReal ‖I u‖ := (VariableExponentLp.ennreal_norm_eq_eVarLpNorm (I u)).symm
      _ ≤ ENNReal.ofReal (C * ‖u‖) := ENNReal.ofReal_le_ofReal hnorm
      _ = ENNReal.ofReal C * ENNReal.ofReal ‖u‖ := ENNReal.ofReal_mul hC_pos.le
      _ = ENNReal.ofReal C * eVarLpNorm p u μ := by
          rw [VariableExponentLp.ennreal_norm_eq_eVarLpNorm]
      _ = ENNReal.ofReal C * eVarLpNorm p f μ := by
          rw [eVarLpNorm_congr_ae hae.symm]

end ClosedGraphInclusion

/-! ### 3. Constant-Exponent Specialization to `MeasureTheory.Lp` -/

section ConstantExponent

variable {α : Type*} [MeasurableSpace α]

/-- Constant exponent `1` on `α`. -/
instance instIsExponentOne : IsExponent (fun _ : α ↦ (1 : ℝ)) := IsExponent.const le_rfl

/-- Constant exponent `r` (`[Fact (1 ≤ r)]`) on `α`. -/
instance instIsExponentConst (r : ℝ) [Fact (1 ≤ r)] : IsExponent (fun _ : α ↦ r) :=
  IsExponent.const Fact.out

/-- Bridge `[Fact (1 ≤ r)]` in `ℝ` to `Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal r)`. -/
scoped instance VariableExponentLp.instFactOneLeENNRealOfReal (r : ℝ)
    [Fact (1 ≤ r)] : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal r) :=
  ⟨by simpa using ENNReal.ofReal_le_ofReal (Fact.out : 1 ≤ r)⟩

open scoped VariableExponentLp

/-- Equality of the constant-exponent Luxemburg seminorm with Mathlib's `eLpNorm` for
`μ`-a.e. strongly measurable functions. -/
theorem eVariableLpNorm_const {r : ℝ} (hr : 1 ≤ r) {f : α → ℝ} {μ : Measure α}
    (hf : AEStronglyMeasurable f μ) :
    eVarLpNorm (fun _ : α ↦ r) f μ = eLpNorm f (ENNReal.ofReal r) μ := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hr0
  let L : ℝ≥0∞ := eLpNorm f (ENNReal.ofReal r) μ
  have heLp : L = (∫⁻ x, ‖f x‖ₑ ^ r ∂μ) ^ (1 / r) := by
    dsimp [L]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr_ne0 ENNReal.ofReal_ne_top hf,
      ENNReal.toReal_ofReal hr0.le]
  have hL_pow : L ^ r = ∫⁻ x, ‖f x‖ₑ ^ r ∂μ := by
    rw [heLp, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
  have hmod_iff : ∀ {c : ℝ≥0}, 0 < c →
      (eVarLpModular (fun _ : α ↦ r) (fun x ↦ f x / c) μ ≤ 1 ↔ L ≤ (c : ℝ≥0∞)) := by
    intro c hc
    have hcr0 : (c : ℝ≥0∞) ^ r ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.coe_pos.mpr hc) ENNReal.coe_ne_top).ne'
    have hcr_top : (c : ℝ≥0∞) ^ r ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.coe_ne_top
    have hmod_eq : eVarLpModular (fun _ : α ↦ r) (fun x ↦ f x / c) μ =
        (L ^ r) * ((c : ℝ≥0∞) ^ r)⁻¹ := by
      rw [eVarLpModular_def, hL_pow, ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hcr0)]
      refine lintegral_congr fun x ↦ ?_
      rw [show ‖f x / (c : ℝ)‖ₑ = ‖f x‖ₑ / (c : ℝ≥0∞) by
          rw [eNorm_eq_nnNorm, nnNorm_div, NNReal.nnNorm_eq, ENNReal.coe_div hc.ne',
            ← eNorm_eq_nnNorm],
        ENNReal.div_rpow_of_nonneg _ _ hr0.le, div_eq_mul_inv]
    rw [hmod_eq, ← div_eq_mul_inv, ENNReal.div_le_iff_le_mul (Or.inl hcr0) (Or.inl hcr_top),
      one_mul, ENNReal.rpow_le_rpow_iff hr0]
  refine le_antisymm ?_ ?_
  · rcases eq_or_ne L ∞ with htop | hfin
    · simp [L, htop]
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      let c : ℝ≥0 := L.toNNReal + ε
      have hc0 : 0 < c := add_pos_of_nonneg_of_pos L.toNNReal.coe_nonneg hε
      have hexp : IsExponent (fun _ : α ↦ r) := IsExponent.const hr
      have hle_c := (eVarLpNorm_le_coe_iff_of_isExponent (p := fun _ : α ↦ r) hf hc0).mpr
        ((hmod_iff hc0).mpr (by rw [ENNReal.coe_add, ENNReal.coe_toNNReal hfin]; exact le_self_add))
      rwa [ENNReal.coe_add, ENNReal.coe_toNNReal hfin] at hle_c
  · rw [eVarLpNorm_def]
    exact le_iInf₂ fun c hc ↦ le_iInf fun hmod ↦
      (hmod_iff hc).mp ((eVarLpModular_div_coe_eq _ f μ hc).symm ▸ hmod)

/-- Characterization of `MemVarLp` for a constant exponent `r ≥ 1` via `MemLp`. -/
theorem memVariableLp_const_iff {r : ℝ} (hr : 1 ≤ r) {f : α → ℝ} {μ : Measure α} :
    MemVarLp (fun _ : α ↦ r) f μ ↔ MemLp f (ENNReal.ofReal r) μ := by
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
  · rw [memVarLp_iff] at hmem
    rw [memLp_iff, ← eVariableLpNorm_const hr hmem.1]; exact hmem.2
  · rw [memVarLp_iff]
    refine ⟨hmem.aestronglyMeasurable, ?_⟩
    rw [eVariableLpNorm_const hr hmem.aestronglyMeasurable]; exact hmem.eLpNorm_lt_top

namespace VariableExponentLp

/-- Isometric linear equivalence `VariableExponentLp (fun _ ↦ r) μ ≃ₗᵢ[ℝ] Lp ℝ (ENNReal.ofReal r) μ`
for a constant exponent `r ≥ 1`. -/
def constEquivLp (r : ℝ) [Fact (1 ≤ r)] (μ : Measure α) :
    VariableExponentLp (fun _ : α ↦ r) μ ≃ₗᵢ[ℝ] Lp ℝ (ENNReal.ofReal r) μ where
  toFun u := ⟨u.toAEEqFun,
    Lp.mem_Lp_iff_memLp.mpr ((memVariableLp_const_iff (Fact.out : 1 ≤ r)).mp u.memVarLp)⟩
  invFun v := ⟨(v : α →ₘ[μ] ℝ),
    ((memVariableLp_const_iff (Fact.out : 1 ≤ r)).mpr (Lp.memLp v)).eVarLpNorm_lt_top⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    rw [Lp.norm_def, norm_def]
    dsimp
    rw [← eVariableLpNorm_const (Fact.out : 1 ≤ r) u.aestronglyMeasurable]

@[simp, grind =] theorem toAEEqFun_constEquivLp (r : ℝ) [Fact (1 ≤ r)] {μ : Measure α}
    (u : VariableExponentLp (fun _ : α ↦ r) μ) :
    ((constEquivLp r μ u : Lp ℝ (ENNReal.ofReal r) μ) : α →ₘ[μ] ℝ) = u.toAEEqFun := by rfl

@[simp, grind =] theorem toAEEqFun_constEquivLp_symm (r : ℝ) [Fact (1 ≤ r)] {μ : Measure α}
    (v : Lp ℝ (ENNReal.ofReal r) μ) :
    ((constEquivLp r μ).symm v).toAEEqFun = (v : α →ₘ[μ] ℝ) := by rfl

@[grind =] theorem coeFn_constEquivLp (r : ℝ) [Fact (1 ≤ r)] {μ : Measure α}
    (u : VariableExponentLp (fun _ : α ↦ r) μ) : ⇑(constEquivLp r μ u) = ⇑u := by rfl

@[grind =] theorem coeFn_constEquivLp_symm (r : ℝ) [Fact (1 ≤ r)] {μ : Measure α}
    (v : Lp ℝ (ENNReal.ofReal r) μ) : ⇑((constEquivLp r μ).symm v) = ⇑v := by rfl

@[simp, grind =] theorem constEquivLp_le_iff (r : ℝ) [Fact (1 ≤ r)] {μ : Measure α}
    {u v : VariableExponentLp (fun _ : α ↦ r) μ} :
    constEquivLp r μ u ≤ constEquivLp r μ v ↔ u ≤ v := by rfl

theorem constEquivLp_setRestrict (r : ℝ) [Fact (1 ≤ r)] {μ : Measure α}
    (s : Set α) (hs : MeasurableSet s) (u : VariableExponentLp (fun _ : α ↦ r) μ) :
    constEquivLp r μ (setRestrict s hs u) = Lp.setRestrict s hs (constEquivLp r μ u) := by
  ext1
  filter_upwards [coeFn_setRestrict s hs u, Lp.coeFn_setRestrict s hs (constEquivLp r μ u)]
    with x h1 h2
  rw [coeFn_constEquivLp, h1, h2, coeFn_constEquivLp]

private lemma oneEquivLp_norm_map (μ : Measure α)
    (u : VariableExponentLp (fun _ : α ↦ (1 : ℝ)) μ) :
    ‖(⟨u.toAEEqFun, Lp.mem_Lp_iff_memLp.mpr
      (ENNReal.ofReal_one ▸ (memVariableLp_const_iff le_rfl).mp u.memVarLp)⟩ :
        Lp ℝ 1 μ)‖ = ‖u‖ := by
  rw [Lp.norm_def, norm_def]; dsimp
  rw [← ENNReal.ofReal_one, ← eVariableLpNorm_const le_rfl u.aestronglyMeasurable]

/-- Isometric linear equivalence `VariableExponentLp (fun _ ↦ 1) μ ≃ₗᵢ[ℝ] Lp ℝ 1 μ`. -/
@[expose] def oneEquivLp (μ : Measure α) :
    VariableExponentLp (fun _ : α ↦ (1 : ℝ)) μ ≃ₗᵢ[ℝ] Lp ℝ 1 μ where
  toFun u := ⟨u.toAEEqFun, Lp.mem_Lp_iff_memLp.mpr
    (ENNReal.ofReal_one ▸ (memVariableLp_const_iff le_rfl).mp u.memVarLp)⟩
  invFun v := ⟨(v : α →ₘ[μ] ℝ),
    ((memVariableLp_const_iff le_rfl).mpr
      (ENNReal.ofReal_one.symm ▸ Lp.memLp v)).eVarLpNorm_lt_top⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' := by exact oneEquivLp_norm_map μ

@[simp, grind =] theorem toAEEqFun_oneEquivLp {μ : Measure α}
    (u : VariableExponentLp (fun _ : α ↦ (1 : ℝ)) μ) :
    ((oneEquivLp μ u : Lp ℝ 1 μ) : α →ₘ[μ] ℝ) = u.toAEEqFun := rfl

@[simp, grind =] theorem toAEEqFun_oneEquivLp_symm {μ : Measure α} (v : Lp ℝ 1 μ) :
    ((oneEquivLp μ).symm v).toAEEqFun = (v : α →ₘ[μ] ℝ) := rfl

@[simp, grind =] theorem coeFn_oneEquivLp {μ : Measure α}
    (u : VariableExponentLp (fun _ : α ↦ (1 : ℝ)) μ) : ⇑(oneEquivLp μ u) = ⇑u := rfl

@[simp, grind =] theorem coeFn_oneEquivLp_symm {μ : Measure α} (v : Lp ℝ 1 μ) :
    ⇑((oneEquivLp μ).symm v) = ⇑v := rfl

@[simp, grind =] theorem oneEquivLp_le_iff {μ : Measure α}
    {u v : VariableExponentLp (fun _ : α ↦ (1 : ℝ)) μ} :
    oneEquivLp μ u ≤ oneEquivLp μ v ↔ u ≤ v := Iff.rfl

theorem oneEquivLp_setRestrict {μ : Measure α} (s : Set α) (hs : MeasurableSet s)
    (u : VariableExponentLp (fun _ : α ↦ (1 : ℝ)) μ) :
    oneEquivLp μ (setRestrict s hs u) = Lp.setRestrict s hs (oneEquivLp μ u) := by
  ext1
  filter_upwards [coeFn_setRestrict s hs u, Lp.coeFn_setRestrict s hs (oneEquivLp μ u)]
    with x h1 h2
  rw [coeFn_oneEquivLp, h1, h2, coeFn_oneEquivLp]

end VariableExponentLp

end ConstantExponent

/-! ### 4. Nakano Sequence Space Specialization `ℓ^{p(·)}` -/

section NakanoSequence

/-- The Nakano sequence modular `∑' n, ENNReal.ofReal (|x n| ^ p n)`. -/
def nakanoSeqModular (p : ℕ → ℝ) (x : ℕ → ℝ) : ℝ≥0∞ := ∑' n, ENNReal.ofReal (|x n| ^ p n)

/-- Definitional unfolding of `PaperLib.MeasureTheory.nakanoSeqModular`. -/
theorem nakanoSeqModular_def (p : ℕ → ℝ) (x : ℕ → ℝ) :
    nakanoSeqModular p x = ∑' n, ENNReal.ofReal (|x n| ^ p n) := by rfl

/-- The extended Luxemburg sequence norm
`⨅ (c : ℝ≥0) (_ : 0 < c) (_ : nakanoSeqModular p (fun n ↦ x n / c) ≤ 1), (c : ℝ≥0∞)`. -/
def eNakanoSeqNorm (p : ℕ → ℝ) (x : ℕ → ℝ) : ℝ≥0∞ :=
  ⨅ (c : ℝ≥0) (_ : 0 < c) (_ : nakanoSeqModular p (fun n ↦ x n / c) ≤ 1), (c : ℝ≥0∞)

/-- Definitional unfolding of `PaperLib.MeasureTheory.eNakanoSeqNorm`. -/
theorem eNakanoSeqNorm_def (p : ℕ → ℝ) (x : ℕ → ℝ) :
    eNakanoSeqNorm p x =
      ⨅ (c : ℝ≥0) (_ : 0 < c) (_ : nakanoSeqModular p (fun n ↦ x n / c) ≤ 1),
        (c : ℝ≥0∞) := by rfl

/-- The real-valued Luxemburg sequence norm `(eNakanoSeqNorm p x).toReal`. -/
def nakanoSeqNorm (p : ℕ → ℝ) (x : ℕ → ℝ) : ℝ := (eNakanoSeqNorm p x).toReal

/-- Definitional unfolding of `PaperLib.MeasureTheory.nakanoSeqNorm`. -/
theorem nakanoSeqNorm_def (p : ℕ → ℝ) (x : ℕ → ℝ) :
    nakanoSeqNorm p x = (eNakanoSeqNorm p x).toReal := by rfl

/-- Membership predicate for the Nakano sequence space `ℓ^{p(·)}`. -/
def MemNakanoSeq (p : ℕ → ℝ) (x : ℕ → ℝ) : Prop := eNakanoSeqNorm p x < ∞

/-- Definitional unfolding of `PaperLib.MeasureTheory.MemNakanoSeq`. -/
theorem memNakanoSeq_def (p : ℕ → ℝ) (x : ℕ → ℝ) :
    MemNakanoSeq p x ↔ eNakanoSeqNorm p x < ∞ := by rfl

/-- Bridge `nakanoSeqModular p x = eVarLpModular p x Measure.count`. -/
theorem nakanoSeqModular_eq_variableLpModular_count (p : ℕ → ℝ) [IsExponent p] (x : ℕ → ℝ) :
    nakanoSeqModular p x = eVarLpModular p x Measure.count := by
  rw [nakanoSeqModular_def, eVarLpModular_eq_lintegral_ofReal IsExponent.nonneg,
    lintegral_count]

/-- Bridge `eNakanoSeqNorm p x = eVarLpNorm p x Measure.count`. -/
theorem eNakanoSeqNorm_eq_eVariableLpNorm_count (p : ℕ → ℝ) [IsExponent p] (x : ℕ → ℝ) :
    eNakanoSeqNorm p x = eVarLpNorm p x Measure.count := by
  rw [eNakanoSeqNorm_def, eVarLpNorm_def]
  refine iInf_congr fun c ↦ iInf_congr fun hc ↦ ?_
  rw [nakanoSeqModular_eq_variableLpModular_count, eVarLpModular_div_coe_eq p x Measure.count hc]

/-- Bridge `nakanoSeqNorm p x = varLpNorm p x Measure.count`. -/
theorem nakanoSeqNorm_eq_variableLpNorm_count (p : ℕ → ℝ) [IsExponent p] (x : ℕ → ℝ) :
    nakanoSeqNorm p x = varLpNorm p x Measure.count := by
  rw [nakanoSeqNorm_def, varLpNorm_def, eNakanoSeqNorm_eq_eVariableLpNorm_count]

/-- Membership bridge `MemNakanoSeq p x ↔ MemVarLp p x Measure.count`. -/
@[simp, grind =]
theorem memNakanoSeq_iff_memVariableLp_count (p : ℕ → ℝ) [IsExponent p] (x : ℕ → ℝ) :
    MemNakanoSeq p x ↔ MemVarLp p x Measure.count := by
  rw [memNakanoSeq_def, memVarLp_iff, eNakanoSeqNorm_eq_eVariableLpNorm_count]
  exact ⟨fun h ↦ ⟨(measurable_of_countable x).aestronglyMeasurable, h⟩, fun h ↦ h.2⟩

theorem MemNakanoSeq.zero (p : ℕ → ℝ) [IsExponent p] : MemNakanoSeq p 0 :=
  (memNakanoSeq_iff_memVariableLp_count p 0).mpr (MemVarLp.zero IsExponent.ae_pos)

theorem MemNakanoSeq.add {p : ℕ → ℝ} [IsExponent p] {x y : ℕ → ℝ}
    (hx : MemNakanoSeq p x) (hy : MemNakanoSeq p y) : MemNakanoSeq p (x + y) :=
  (memNakanoSeq_iff_memVariableLp_count p _).mpr <|
    MemVarLp.add_of_isExponent ((memNakanoSeq_iff_memVariableLp_count p x).mp hx)
      ((memNakanoSeq_iff_memVariableLp_count p y).mp hy)

theorem MemNakanoSeq.neg {p : ℕ → ℝ} [IsExponent p] {x : ℕ → ℝ}
    (hx : MemNakanoSeq p x) : MemNakanoSeq p (-x) :=
  (memNakanoSeq_iff_memVariableLp_count p _).mpr
    ((memNakanoSeq_iff_memVariableLp_count p x).mp hx).neg

theorem MemNakanoSeq.sub {p : ℕ → ℝ} [IsExponent p] {x y : ℕ → ℝ}
    (hx : MemNakanoSeq p x) (hy : MemNakanoSeq p y) : MemNakanoSeq p (x - y) :=
  (memNakanoSeq_iff_memVariableLp_count p _).mpr <|
    MemVarLp.sub_of_isExponent ((memNakanoSeq_iff_memVariableLp_count p x).mp hx)
      ((memNakanoSeq_iff_memVariableLp_count p y).mp hy)

theorem MemNakanoSeq.const_smul {p : ℕ → ℝ} [IsExponent p] (c : ℝ) {x : ℕ → ℝ}
    (hx : MemNakanoSeq p x) : MemNakanoSeq p (c • x) :=
  (memNakanoSeq_iff_memVariableLp_count p _).mpr
    (((memNakanoSeq_iff_memVariableLp_count p x).mp hx).const_smul IsExponent.ae_pos c)

theorem MemNakanoSeq.abs {p : ℕ → ℝ} [IsExponent p] {x : ℕ → ℝ}
    (hx : MemNakanoSeq p x) : MemNakanoSeq p |x| :=
  (memNakanoSeq_iff_memVariableLp_count p _).mpr
    (MemVarLp.abs ((memNakanoSeq_iff_memVariableLp_count p x).mp hx))

private lemma memNakanoSeq_of_abs_le {p : ℕ → ℝ} [IsExponent p] {x y : ℕ → ℝ}
    (hy : MemNakanoSeq p y) (hxy : ∀ n, |x n| ≤ |y n|) : MemNakanoSeq p x :=
  (memNakanoSeq_iff_memVariableLp_count p _).mpr <|
    MemVarLp.of_ae_le ((memNakanoSeq_iff_memVariableLp_count p y).mp hy)
      (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun n ↦ by simpa [Real.norm_eq_abs] using hxy n)

theorem MemNakanoSeq.sup {p : ℕ → ℝ} [IsExponent p] {x y : ℕ → ℝ}
    (hx : MemNakanoSeq p x) (hy : MemNakanoSeq p y) : MemNakanoSeq p (x ⊔ y) :=
  memNakanoSeq_of_abs_le (hx.abs.add hy.abs) fun n ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg (x n)) (abs_nonneg (y n)))]
      using norm_sup_le_add (x n) (y n)

theorem MemNakanoSeq.inf {p : ℕ → ℝ} [IsExponent p] {x y : ℕ → ℝ}
    (hx : MemNakanoSeq p x) (hy : MemNakanoSeq p y) : MemNakanoSeq p (x ⊓ y) :=
  memNakanoSeq_of_abs_le (hx.abs.add hy.abs) fun n ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg (x n)) (abs_nonneg (y n)))]
      using norm_inf_le_add (x n) (y n)

/-- The Nakano variable-exponent sequence space `ℓ^{p(·)}` as a normed solid Riesz sequence space.
-/
@[ext]
structure NakanoSeq (p : ℕ → ℝ) [IsExponent p] : Type where
  /-- Underlying sequence `ℕ → ℝ`. -/
  toFun : ℕ → ℝ
  /-- Membership in the Nakano sequence class `MemNakanoSeq p`. -/
  memNakanoSeq' : MemNakanoSeq p toFun

namespace NakanoSeq

variable {p : ℕ → ℝ} [IsExponent p]

instance instFunLike : FunLike (NakanoSeq p) ℕ ℝ where
  coe x := x.toFun
  coe_injective x y h := by cases x; cases y; congr

@[simp, grind =] theorem coe_mk (x : ℕ → ℝ) (hx : MemNakanoSeq p x) (n : ℕ) :
    (⟨x, hx⟩ : NakanoSeq p) n = x n := rfl

instance instZero : Zero (NakanoSeq p) := ⟨⟨0, MemNakanoSeq.zero p⟩⟩

instance instInhabited : Inhabited (NakanoSeq p) := ⟨0⟩

instance instAdd : Add (NakanoSeq p) :=
  ⟨fun x y ↦ ⟨x + y, x.memNakanoSeq'.add y.memNakanoSeq'⟩⟩

instance instNeg : Neg (NakanoSeq p) := ⟨fun x ↦ ⟨-x, x.memNakanoSeq'.neg⟩⟩

instance instSub : Sub (NakanoSeq p) :=
  ⟨fun x y ↦ ⟨x - y, x.memNakanoSeq'.sub y.memNakanoSeq'⟩⟩

instance instSMul : SMul ℝ (NakanoSeq p) :=
  ⟨fun c x ↦ ⟨c • ⇑x, x.memNakanoSeq'.const_smul c⟩⟩

instance instSMulNat : SMul ℕ (NakanoSeq p) :=
  ⟨fun n x ↦ ⟨(n : ℝ) • ⇑x, x.memNakanoSeq'.const_smul n⟩⟩

instance instSMulInt : SMul ℤ (NakanoSeq p) :=
  ⟨fun z x ↦ ⟨(z : ℝ) • ⇑x, x.memNakanoSeq'.const_smul z⟩⟩

@[simp, grind =] theorem coe_zero (n : ℕ) : (0 : NakanoSeq p) n = 0 := rfl

@[simp, grind =] theorem coe_add (x y : NakanoSeq p) (n : ℕ) : (x + y) n = x n + y n := rfl

@[simp, grind =] theorem coe_neg (x : NakanoSeq p) (n : ℕ) : (-x) n = -x n := rfl

@[simp, grind =] theorem coe_sub (x y : NakanoSeq p) (n : ℕ) : (x - y) n = x n - y n := rfl

@[simp, grind =] theorem coe_smul (c : ℝ) (x : NakanoSeq p) (n : ℕ) : (c • x) n = c * x n := rfl

instance instAddCommGroup : AddCommGroup (NakanoSeq p) :=
  DFunLike.coe_injective.addCommGroup DFunLike.coe rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun n x ↦ by ext k; rw [Pi.smul_apply, nsmul_eq_mul]; rfl)
    (fun z x ↦ by ext k; rw [Pi.smul_apply, zsmul_eq_mul]; rfl)

instance instModule : Module ℝ (NakanoSeq p) :=
  DFunLike.coe_injective.module ℝ
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

instance instNorm : Norm (NakanoSeq p) := ⟨fun x ↦ nakanoSeqNorm p x⟩

theorem norm_def (x : NakanoSeq p) : ‖x‖ = nakanoSeqNorm p x := rfl

instance instNormedAddCommGroup : NormedAddCommGroup (NakanoSeq p) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := Norm.norm
      map_zero' := by
        rw [norm_def, nakanoSeqNorm_eq_variableLpNorm_count, varLpNorm_def,
          show (⇑(0 : NakanoSeq p) : ℕ → ℝ) = 0 from rfl, eVarLpNorm_zero IsExponent.ae_pos,
          ENNReal.toReal_zero]
      add_le' := fun x y ↦ by
        simp only [norm_def, nakanoSeqNorm_eq_variableLpNorm_count, varLpNorm_def]
        have hx_ne := ((memNakanoSeq_iff_memVariableLp_count p x).mp x.memNakanoSeq').2.ne
        have hy_ne := ((memNakanoSeq_iff_memVariableLp_count p y).mp y.memNakanoSeq').2.ne
        rw [← ENNReal.toReal_add hx_ne hy_ne]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx_ne, hy_ne⟩)
          (eVarLpNorm_add_le_of_isExponent (measurable_of_countable _).aestronglyMeasurable
            (measurable_of_countable _).aestronglyMeasurable)
      neg' := fun x ↦ by
        simp only [norm_def, nakanoSeqNorm_eq_variableLpNorm_count, varLpNorm_def]
        rw [show (⇑(-x) : ℕ → ℝ) = -⇑x from rfl, eVarLpNorm_neg]
      eq_zero_of_map_eq_zero' := fun x hx0 ↦ by
        simp only [norm_def, nakanoSeqNorm_eq_variableLpNorm_count, varLpNorm_def] at hx0
        have hx_ne := ((memNakanoSeq_iff_memVariableLp_count p x).mp x.memNakanoSeq').2.ne
        have he0 := ((ENNReal.toReal_eq_zero_iff _).mp hx0).resolve_right hx_ne
        exact DFunLike.ext x 0 (Measure.ae_count_iff.mp
          ((eVarLpNorm_eq_zero_iff_of_isExponent
            (measurable_of_countable _).aestronglyMeasurable).mp he0)) }

instance instNormedSpace : NormedSpace ℝ (NakanoSeq p) where
  norm_smul_le c x := by
    simp only [norm_def, nakanoSeqNorm_eq_variableLpNorm_count, varLpNorm_def]
    rw [show (⇑(c • x) : ℕ → ℝ) = c • ⇑x from rfl, eVarLpNorm_const_smul IsExponent.ae_pos,
      ENNReal.toReal_mul, toReal_eNorm]

instance instLE : LE (NakanoSeq p) := ⟨fun x y ↦ ∀ n, x n ≤ y n⟩

instance instLT : LT (NakanoSeq p) :=
  ⟨fun x y ↦ (∀ n, x n ≤ y n) ∧ ¬ ∀ n, y n ≤ x n⟩

instance instMax : Max (NakanoSeq p) :=
  ⟨fun x y ↦ ⟨x ⊔ y, x.memNakanoSeq'.sup y.memNakanoSeq'⟩⟩

instance instMin : Min (NakanoSeq p) :=
  ⟨fun x y ↦ ⟨x ⊓ y, x.memNakanoSeq'.inf y.memNakanoSeq'⟩⟩

@[simp, grind =] theorem coe_sup (x y : NakanoSeq p) (n : ℕ) : (x ⊔ y) n = max (x n) (y n) := rfl

@[simp, grind =] theorem coe_inf (x y : NakanoSeq p) (n : ℕ) : (x ⊓ y) n = min (x n) (y n) := rfl

theorem le_def {x y : NakanoSeq p} : x ≤ y ↔ ∀ n, x n ≤ y n := Iff.rfl

instance instLattice : Lattice (NakanoSeq p) :=
  DFunLike.coe_injective.lattice DFunLike.coe .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =] theorem coe_abs (x : NakanoSeq p) (n : ℕ) : |x| n = |x n| := rfl

instance instIsOrderedAddMonoid : IsOrderedAddMonoid (NakanoSeq p) where
  add_le_add_left _ _ h c n := add_le_add_left (h n) (c n)

instance instPosSMulMono : PosSMulMono ℝ (NakanoSeq p) where
  smul_le_smul_of_nonneg_left _ hc _ _ h n := mul_le_mul_of_nonneg_left (h n) hc

instance instHasSolidNorm : HasSolidNorm (NakanoSeq p) where
  solid x y hxy := by
    simp only [norm_def, nakanoSeqNorm_eq_variableLpNorm_count, varLpNorm_def]
    exact ENNReal.toReal_mono
      ((memNakanoSeq_iff_memVariableLp_count p y).mp y.memNakanoSeq').2.ne
      (eVarLpNorm_mono_ae IsExponent.ae_nonneg (Eventually.of_forall fun n ↦ by
        simpa [Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (hxy n)))

end NakanoSeq

namespace VariableExponentLp

/-- Order-preserving linear isometric equivalence between `VariableExponentLp p Measure.count` and
`NakanoSeq p` for `p : ℕ → ℝ` `[IsExponent p]`. -/
def countEquivNakanoSeq (p : ℕ → ℝ) [IsExponent p] :
    VariableExponentLp p Measure.count ≃ₗᵢ[ℝ] NakanoSeq p where
  toFun u := ⟨u, (memNakanoSeq_iff_memVariableLp_count p u).mpr u.memVarLp⟩
  invFun x :=
    MemVarLp.toVariableExponentLp ((memNakanoSeq_iff_memVariableLp_count p x).mp x.memNakanoSeq')
  left_inv u := coeFn_inj.mpr (coeFn_toVariableExponentLp u.memVarLp)
  right_inv x := DFunLike.ext _ _ fun n ↦
    Measure.ae_count_iff.mp (coeFn_toVariableExponentLp
      ((memNakanoSeq_iff_memVariableLp_count p x).mp x.memNakanoSeq')) n
  map_add' u v := DFunLike.ext _ _ fun n ↦ Measure.ae_count_iff.mp (coeFn_add u v) n
  map_smul' c u := DFunLike.ext _ _ fun n ↦ Measure.ae_count_iff.mp (coeFn_smul c u) n
  norm_map' u := by
    rw [NakanoSeq.norm_def, nakanoSeqNorm_eq_variableLpNorm_count, varLpNorm_def, norm_def]
    rfl

@[simp, grind =] theorem countEquivNakanoSeq_apply (p : ℕ → ℝ) [IsExponent p]
    (u : VariableExponentLp p Measure.count) (n : ℕ) : countEquivNakanoSeq p u n = u n := by rfl

@[simp, grind =] theorem coe_countEquivNakanoSeq_symm_apply (p : ℕ → ℝ) [IsExponent p]
    (x : NakanoSeq p) (n : ℕ) : ((countEquivNakanoSeq p).symm x : ℕ → ℝ) n = x n :=
  Measure.ae_count_iff.mp (coeFn_toVariableExponentLp ((memNakanoSeq_iff_memVariableLp_count p x).mp
    x.memNakanoSeq')) n

@[simp, grind =] theorem countEquivNakanoSeq_le_iff {p : ℕ → ℝ} [IsExponent p]
    {u v : VariableExponentLp p Measure.count} :
    countEquivNakanoSeq p u ≤ countEquivNakanoSeq p v ↔ u ≤ v :=
  (coeFn_le.symm.trans Measure.ae_count_iff).symm

end VariableExponentLp

namespace NakanoSeq

instance instCompleteSpace (p : ℕ → ℝ) [IsExponent p] : CompleteSpace (NakanoSeq p) :=
  (VariableExponentLp.countEquivNakanoSeq p).toIsometryEquiv.completeSpace_iff.mp inferInstance

/-- Canonical coordinate unit vector `e_n` in `NakanoSeq p`. -/
def single (p : ℕ → ℝ) [IsExponent p] (n : ℕ) : NakanoSeq p :=
  ⟨fun k ↦ if k = n then (1 : ℝ) else 0, by
    rw [memNakanoSeq_iff_memVariableLp_count]
    have hind : (fun k : ℕ ↦ if k = n then (1 : ℝ) else 0) = ({n} : Set ℕ).indicator 1 := by
      ext k; by_cases hk : k = n <;> simp [hk]
    rw [hind]
    exact memVarLp_indicator_one (measurableSet_singleton n) (by simp)⟩

variable {p : ℕ → ℝ} [IsExponent p]

@[simp, grind =] theorem single_apply (n k : ℕ) :
    single p n k = if k = n then 1 else 0 := by rfl

theorem single_apply_self (n : ℕ) : single p n n = 1 := by simp

theorem single_apply_of_ne {n k : ℕ} (hk : k ≠ n) : single p n k = 0 := by simp [hk]

/-- Every canonical coordinate unit vector `NakanoSeq.single p n` has exact Luxemburg norm `1`. -/
@[simp]
theorem norm_single (n : ℕ) : ‖single p n‖ = 1 := by
  let u : VariableExponentLp p Measure.count :=
    VariableExponentLp.indicator {n} (measurableSet_singleton n) (by simp)
  have hu_eq : VariableExponentLp.countEquivNakanoSeq p u = single p n := by
    refine DFunLike.ext _ _ fun k ↦ ?_
    have hk := Measure.ae_count_iff.mp
      (VariableExponentLp.coeFn_indicator (p := p) (μ := Measure.count) {n}
        (measurableSet_singleton n) (by simp)) k
    rw [VariableExponentLp.countEquivNakanoSeq_apply, hk, single_apply]
    by_cases hkn : k = n <;> simp [hkn]
  rw [← hu_eq, (VariableExponentLp.countEquivNakanoSeq p).norm_map]
  have hu_mod : eVarLpModular p u Measure.count = 1 := by simp [u]
  refine le_antisymm (u.norm_le_one_iff.mpr hu_mod.le) ?_
  by_contra! hlt
  have hle := eVarLpModular_le_eVarLpNorm_of_le_one u.aestronglyMeasurable
    (by
      rw [← VariableExponentLp.ennreal_norm_eq_eVarLpNorm]
      exact ENNReal.ofReal_le_one.mpr hlt.le)
  rw [hu_mod, ← VariableExponentLp.ennreal_norm_eq_eVarLpNorm] at hle
  exact hlt.not_ge (ENNReal.one_le_ofReal.mp hle)

/-- Pairwise lattice disjointness of distinct coordinate unit vectors in `NakanoSeq p`. -/
theorem abs_single_inf_abs_single {m n : ℕ} (hmn : m ≠ n) :
    |single p m| ⊓ |single p n| = 0 := by
  refine DFunLike.ext _ _ fun k ↦ ?_
  simp only [coe_inf, coe_abs, coe_zero, single_apply]
  split_ifs with h1 h2 <;> simp_all

theorem pairwise_disjoint_single :
    Pairwise (fun m n ↦ |single p m| ⊓ |single p n| = 0) :=
  fun _ _ hmn ↦ abs_single_inf_abs_single hmn

end NakanoSeq

end NakanoSequence

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section NonVacuityAndSharpness

/-- **Non-vacuity and infinite-dimensionality witness for unbounded-exponent Nakano sequence
spaces**: for `p = unboundedCountExponent` (`essSupENNReal p Measure.count = ∞`), `NakanoSeq p`
is infinite-dimensional and complete, with geometric series `∑' n, (1 / 2) ^ n • single p n`
converging to the geometric sequence `k ↦ (1 / 2) ^ k` of norm at most `2`. -/
theorem NakanoSeq.not_module_finite_unboundedCountExponent_and_hasSum_geom :
    essSupENNReal unboundedCountExponent Measure.count = ∞ ∧
      ¬ Module.Finite ℝ (NakanoSeq unboundedCountExponent) ∧
      ∃ s : NakanoSeq unboundedCountExponent,
        HasSum (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n) • NakanoSeq.single unboundedCountExponent n) s ∧
        (∀ k : ℕ, s k = (1 / 2 : ℝ) ^ k) ∧ ‖s‖ ≤ 2 := by
  have hinf : ¬ Module.Finite ℝ (NakanoSeq unboundedCountExponent) := fun _ ↦
    (inferInstance : Infinite ℕ).not_finite
      (PaperLib.HasSolidNorm.linearIndependent_of_pairwise_disjoint
        (fun n h0 ↦ by simpa [h0] using NakanoSeq.norm_single (p := unboundedCountExponent) n)
        (NakanoSeq.pairwise_disjoint_single (p := unboundedCountExponent))).finite
  let f : ℕ → NakanoSeq unboundedCountExponent :=
    fun n ↦ ((1 / 2 : ℝ) ^ n) • NakanoSeq.single unboundedCountExponent n
  have hf_norm : ∀ n : ℕ, ‖f n‖ = (1 / 2 : ℝ) ^ n := fun n ↦ by simp [f, norm_smul]
  have hf_sum_norm : Summable (fun n ↦ ‖f n‖) := by simp_rw [hf_norm]; exact summable_geometric_two
  have hf_sum : Summable f := Summable.of_norm hf_sum_norm
  let s : NakanoSeq unboundedCountExponent := ∑' n, f n
  have hs_eval : ∀ k : ℕ, s k = (1 / 2 : ℝ) ^ k := fun k ↦ by
    let ev : NakanoSeq unboundedCountExponent →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun x : NakanoSeq unboundedCountExponent ↦ x k
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1 fun x ↦ by
        rw [one_mul, Real.norm_eq_abs]
        have hsingle_nn : 0 ≤ NakanoSeq.single unboundedCountExponent k := fun j ↦ by
          simp only [NakanoSeq.coe_zero, NakanoSeq.single_apply]; split_ifs <;> norm_num
        have hle : |x k| • NakanoSeq.single unboundedCountExponent k ≤ |x| := fun j ↦ by
          simp only [NakanoSeq.coe_smul, NakanoSeq.single_apply, NakanoSeq.coe_abs]
          split_ifs with hjk
          · subst hjk; simp
          · simp [abs_nonneg]
        have hnorm := norm_le_norm_of_nonneg_of_le (smul_nonneg (abs_nonneg _) hsingle_nn) hle
        rwa [show ‖|x k| • NakanoSeq.single unboundedCountExponent k‖ = |x k| by
          simp [norm_smul, abs_abs], norm_abs_eq_norm] at hnorm
    have hsum_k : HasSum (fun n ↦ f n k) (s k) := hf_sum.hasSum.map ev ev.continuous
    have hsingle_k : (fun n ↦ f n k) = fun n ↦ if n = k then (1 / 2 : ℝ) ^ k else 0 := by
      ext n; by_cases hnk : n = k <;> simp [f, hnk, Ne.symm]
    rw [← hsum_k.tsum_eq, hsingle_k, tsum_ite_eq]
  exact ⟨essSupENNReal_unboundedCountExponent, hinf, s, hf_sum.hasSum, hs_eval,
    (norm_tsum_le_tsum_norm hf_sum_norm).trans_eq (by simp_rw [hf_norm]; exact tsum_geometric_two)⟩

/-- **Non-vacuity witness for closed-graph inclusions and `oneEquivLp`**: on `(ℝ, μ₀)` with
`μ₀ = volume.restrict (Ioo 0 1)` and `p₀ x = if x ∈ Ioo (1 / 2) 1 then 2 else 1`, every
`MemVarLp p₀ f μ₀` belongs to `MemVarLp (fun _ ↦ 1) f μ₀`, inducing a nonzero
injective continuous linear inclusion `VariableExponentLp p₀ μ₀ →L[ℝ] Lp ℝ 1 μ₀`. -/
theorem VariableExponentLp.exists_nonconst_inclusionCLM_Ioo :
    let μ₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    let p₀ : ℝ → ℝ := fun x ↦ if x ∈ Set.Ioo (1 / 2 : ℝ) 1 then 2 else 1
    ∃ (_ : IsExponent p₀) (T : VariableExponentLp p₀ μ₀ →L[ℝ] Lp ℝ 1 μ₀),
      Function.Injective T ∧ T ≠ 0 := by
  intro μ₀ p₀
  have hp₀ : IsExponent p₀ :=
    ⟨Measurable.ite measurableSet_Ioo measurable_const measurable_const,
      fun x ↦ by dsimp [p₀]; split_ifs <;> norm_num⟩
  have hμ₀_univ : μ₀ Set.univ = 1 := by simp [μ₀, Real.volume_Ioo]
  have hsub : ∀ f : ℝ → ℝ, MemVarLp p₀ f μ₀ → MemVarLp (fun _ : ℝ ↦ (1 : ℝ)) f μ₀ := by
    intro f hf
    obtain ⟨hf_meas, r, hr0, hmod⟩ := memVarLp_iff_exists_modular_lt_top.mp hf
    refine memVarLp_iff_exists_modular_lt_top.mpr ⟨hf_meas, r, hr0, ?_⟩
    rw [eVarLpModular_def] at hmod ⊢
    refine (lintegral_mono (g := fun x ↦ 1 + (‖f x / r‖₊ : ℝ≥0∞) ^ p₀ x) fun x ↦ ?_).trans_lt ?_
    · rw [ENNReal.rpow_one]
      rcases le_total (‖f x / r‖₊ : ℝ≥0∞) 1 with h1 | h1
      · exact h1.trans le_self_add
      · exact (show (‖f x / r‖₊ : ℝ≥0∞) ≤ (‖f x / r‖₊ : ℝ≥0∞) ^ p₀ x by
          simpa using ENNReal.rpow_le_rpow_of_exponent_le h1 (hp₀.one_le x)).trans le_add_self
    · rw [lintegral_add_left measurable_const, lintegral_const, one_mul, hμ₀_univ]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hmod⟩
  let T : VariableExponentLp p₀ μ₀ →L[ℝ] Lp ℝ 1 μ₀ :=
    (VariableExponentLp.oneEquivLp μ₀).toLinearIsometry.toContinuousLinearMap.comp
      (VariableExponentLp.inclusionCLM hsub)
  have hT_inj : Function.Injective T :=
    (VariableExponentLp.oneEquivLp μ₀).injective.comp
      (VariableExponentLp.inclusionCLM_injective hsub)
  refine ⟨hp₀, T, hT_inj, fun hT0 ↦ ?_⟩
  let u : VariableExponentLp p₀ μ₀ :=
    VariableExponentLp.indicator (Set.Ioo (0 : ℝ) 1) measurableSet_Ioo
      (by simp [μ₀, Real.volume_Ioo])
  have hu0 : u ≠ 0 := fun hu ↦ by
    have hae := (VariableExponentLp.coeFn_indicator (p := p₀) (μ := μ₀) (Set.Ioo (0 : ℝ) 1)
      measurableSet_Ioo (by simp [μ₀, Real.volume_Ioo])).symm.trans
      (hu ▸ VariableExponentLp.coeFn_zero)
    have hmeas0 : μ₀ (Set.Ioo (0 : ℝ) 1) = 0 := nonpos_iff_eq_zero.mp <|
      (measure_mono (t := {x | ¬ (Set.Ioo (0 : ℝ) 1).indicator (1 : ℝ → ℝ) x = 0})
        fun x hx ↦ by simpa using hx).trans_eq (ae_iff.mp hae)
    simp [μ₀, Real.volume_Ioo] at hmeas0
  exact hu0 (hT_inj ((by rw [hT0]; rfl : T u = 0).trans (map_zero T).symm))

/-- **Sharpness witness for set-theoretic inclusion**: on `(ℕ, Measure.count)`, the harmonic
sequence `n ↦ (n : ℝ)⁻¹` belongs to `MemVarLp (fun _ ↦ 2) · Measure.count` but not to
`MemVarLp (fun _ ↦ 1) · Measure.count`. -/
theorem not_forall_memVariableLp_two_imp_one_count :
    ¬ (∀ f : ℕ → ℝ, MemVarLp (fun _ : ℕ ↦ (2 : ℝ)) f Measure.count →
      MemVarLp (fun _ : ℕ ↦ (1 : ℝ)) f Measure.count) := by
  intro hsub
  have : Fact (1 ≤ (2 : ℝ)) := ⟨by norm_num⟩
  let f : ℕ → ℝ := fun n ↦ (n : ℝ)⁻¹
  have hf2 : MemVarLp (fun _ : ℕ ↦ (2 : ℝ)) f Measure.count := by
    refine memVarLp_iff_exists_modular_lt_top.mpr
      ⟨(measurable_of_countable f).aestronglyMeasurable, 1, zero_lt_one, ?_⟩
    rw [show (fun n : ℕ ↦ f n / (1 : ℝ)) = f by ext n; simp,
      eVarLpModular_eq_lintegral_ofReal (fun _ ↦ by norm_num), lintegral_count]
    have hpow : ∀ n : ℕ, |f n| ^ (2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ := fun n ↦ by
      dsimp [f]; rw [abs_inv, abs_of_nonneg (Nat.cast_nonneg n), Real.rpow_two, inv_pow]
    simp_rw [hpow]
    exact (Real.summable_nat_pow_inv.mpr (by norm_num)).tsum_ofReal_lt_top
  obtain ⟨_, r, hr0, hmod1⟩ := memVarLp_iff_exists_modular_lt_top.mp (hsub f hf2)
  rw [eVarLpModular_eq_lintegral_ofReal (fun _ ↦ zero_le_one), lintegral_count] at hmod1
  have hsum_r : Summable (fun n : ℕ ↦ |f n / r| ^ (1 : ℝ)) :=
    (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hmod1.ne)).congr fun n ↦
      Real.coe_toNNReal _ (Real.rpow_nonneg (abs_nonneg _) _)
  have hsum_harm : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 1)⁻¹) :=
    (hsum_r.mul_left r).congr fun n ↦ by
      dsimp [f]; rw [Real.rpow_one, abs_div, abs_inv, abs_of_nonneg (Nat.cast_nonneg n),
        abs_of_pos hr0, pow_one, mul_div_cancel₀ _ hr0.ne']
  exact (not_lt_of_ge le_rfl) (Real.summable_nat_pow_inv.mp hsum_harm)

end NonVacuityAndSharpness

end PaperLib.MeasureTheory

end
