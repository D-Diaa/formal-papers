/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.InfiniteAutMetric.HalmosMetric
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Completeness and Polish Structure of `HalmosAut`

This module proves that `MeasureTheory.MeasureAlgebraAut.HalmosAut A` is a complete metric space
and hence a Polish topological group for every $\sigma$-finite measure `μ` and admissible dense
sequence `A : MeasureTheory.MeasureAlgebra.AdmissibleDenseSeq μ`.

## Main declarations

- `MeasureTheory.MeasureAlgebraAut.HalmosAut.instCompleteSpace`.
- `MeasureTheory.MeasureAlgebraAut.HalmosAut.instPolishSpace`.
-/

@[expose] public section

open Set Filter Function Topology TopologicalSpace
open scoped ENNReal NNReal symmDiff Topology

namespace MeasureTheory

namespace MeasureAlgebraAut

namespace HalmosAut

private lemma exists_limit_of_finite_cauchy {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a : ℕ → MeasureAlgebra μ) (ha : ∀ n, (a n).measure < ⊤)
    (hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ((a m ∆ a n).measure).toReal < ε) :
    ∃ L : MeasureAlgebra μ, L.measure < ⊤ ∧
      Tendsto (fun n ↦ ((a n ∆ L).measure).toReal) atTop (𝓝 0) := by
  classical
  choose N hN using fun k : ℕ ↦ hcauchy ((2 : ℝ)⁻¹ ^ k) (by positivity)
  let φ : ℕ → ℕ := Nat.rec (N 0) fun k ih ↦ max (ih + 1) (N (k + 1))
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_le : ∀ k, N k ≤ φ k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  have hstep : ∀ k, ((a (φ (k + 1)) ∆ a (φ k)).measure).toReal < (2 : ℝ)⁻¹ ^ k := fun k ↦
    hN k (φ (k + 1)) ((hN_le k).trans (hφ_mono (Nat.lt_succ_self k)).le) (φ k) (hN_le k)
  have hstep_enn : ∀ k, (a (φ (k + 1)) ∆ a (φ k)).measure ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
    intro k
    rw [← ENNReal.ofReal_toReal (MeasureAlgebra.measure_symmDiff_lt_top (ha _) (ha _)).ne]
    exact ENNReal.ofReal_le_ofReal (hstep k).le
  let E : ℕ → MeasureAlgebra μ := fun M ↦
    MeasureAlgebra.cSup (fun j : ℕ ↦ a (φ (M + j + 1)) ∆ a (φ (M + j)))
  let u : ℕ → MeasureAlgebra μ := fun M ↦ MeasureAlgebra.cSup (fun k : ℕ ↦ a (φ (M + k)))
  let L : MeasureAlgebra μ := MeasureAlgebra.cInf u
  have hdiff_le : ∀ M k : ℕ, a (φ (M + k)) ∆ a (φ M) ≤ E M := by
    intro M k
    induction k with
    | zero => simp
    | succ k ih =>
      calc a (φ (M + (k + 1))) ∆ a (φ M)
          ≤ (a (φ (M + k + 1)) ∆ a (φ (M + k))) ⊔ (a (φ (M + k)) ∆ a (φ M)) :=
            symmDiff_triangle _ _ _
        _ ≤ E M ⊔ E M := sup_le_sup (MeasureAlgebra.le_cSup _ k) ih
        _ = E M := sup_idem _
  have hu_le : ∀ M : ℕ, u M ≤ E M ⊔ a (φ M) := by
    intro M
    rw [MeasureAlgebra.cSup_le_iff]
    intro k
    calc a (φ (M + k))
        ≤ a (φ M) ⊔ (a (φ (M + k)) ∆ a (φ M)) := le_sup_sdiff.trans (sup_le_sup_left le_sup_left _)
      _ ≤ a (φ M) ⊔ E M := sup_le_sup_left (hdiff_le M k) _
      _ = E M ⊔ a (φ M) := sup_comm _ _
  have hu_anti : ∀ M K : ℕ, M ≤ K → u K ≤ u M := by
    intro M K hMK
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMK
    rw [MeasureAlgebra.cSup_le_iff]
    intro k
    rw [add_assoc]
    exact MeasureAlgebra.le_cSup _ (d + k)
  have hL_symmDiff : ∀ M : ℕ, L ∆ a (φ M) ≤ E M := by
    intro M
    rw [symmDiff_def, sup_le_iff]
    refine ⟨?_, ?_⟩
    · calc L \ a (φ M)
          ≤ u M \ a (φ M) := sdiff_le_sdiff_right (MeasureAlgebra.cInf_le u M)
        _ ≤ E M := sdiff_le_iff.mpr ((hu_le M).trans_eq (sup_comm _ _))
    · have hsub : a (φ M) \ E M ≤ L := by
        rw [MeasureAlgebra.le_cInf_iff]
        intro K
        rw [sdiff_le_iff]
        rcases le_total M K with hMK | hKM
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hMK
          have hdk := hdiff_le M k
          rw [symmDiff_comm] at hdk
          have h1 : a (φ M) \ a (φ (M + k)) ≤ E M := le_sup_left.trans hdk
          calc a (φ M)
              ≤ E M ⊔ a (φ (M + k)) := (sdiff_le_iff.mp h1).trans_eq (sup_comm _ _)
            _ ≤ E M ⊔ u (M + k) := sup_le_sup_left (MeasureAlgebra.le_cSup _ 0) _
        · calc a (φ M)
              ≤ u M := MeasureAlgebra.le_cSup _ 0
            _ ≤ u K := hu_anti K M hKM
            _ ≤ E M ⊔ u K := le_sup_right
      exact sdiff_le_iff.mpr ((sdiff_le_iff.mp hsub).trans_eq (sup_comm _ _))
  have hE_meas : ∀ M : ℕ, (E M).measure ≤ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ M * 2) := by
    intro M
    calc (E M).measure
        ≤ ∑' j : ℕ, (a (φ (M + j + 1)) ∆ a (φ (M + j))).measure :=
          MeasureAlgebra.measure_cSup_le_tsum _
      _ ≤ ∑' j : ℕ, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (M + j)) :=
          tsum_le_tsum fun j ↦ hstep_enn (M + j)
      _ = ENNReal.ofReal (∑' j : ℕ, (2 : ℝ)⁻¹ ^ (M + j)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)]
          exact (summable_geometric_two.comp_injective (add_left_injective M)).congr
            fun j ↦ by simp [add_comm]
      _ = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ M * 2) := by
          congr 1
          have heq : (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (M + j)) =
              fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ M * ((1 : ℝ) / 2) ^ j := by
            ext j; rw [pow_add]; norm_num
          rw [heq, tsum_mul_left, tsum_geometric_two]
  have hL_lt : L.measure < ⊤ := by
    have hL_le : L ≤ E 0 ⊔ a (φ 0) := (MeasureAlgebra.cInf_le u 0).trans (hu_le 0)
    have hE0_lt : (E 0).measure < ⊤ := (hE_meas 0).trans_lt ENNReal.ofReal_lt_top
    exact (MeasureAlgebra.measure_mono hL_le).trans_lt
      ((MeasureAlgebra.measure_sup_le_add (E 0) (a (φ 0))).trans_lt
        (ENNReal.add_lt_top.mpr ⟨hE0_lt, ha (φ 0)⟩))
  refine ⟨L, hL_lt, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hcauchy (ε / 2) (half_pos hε)
  have htend_geom : Tendsto (fun M : ℕ ↦ (2 : ℝ)⁻¹ ^ M * 2) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity)
        (by norm_num)).mul_const 2
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp htend_geom (ε / 2) (half_pos hε))
  let M : ℕ := max N₁ M₁
  have hφM_ge : N₁ ≤ φ M :=
    (le_max_left N₁ M₁).trans ((le_of_eq (id_eq M)).trans (hφ_mono.id_le M))
  have hEM_lt : ((a (φ M) ∆ L).measure).toReal < ε / 2 := by
    rw [symmDiff_comm]
    have hm1 : ((L ∆ a (φ M)).measure).toReal ≤ ((E M).measure).toReal :=
      ENNReal.toReal_mono ((hE_meas M).trans_lt ENNReal.ofReal_lt_top).ne
        (MeasureAlgebra.measure_mono (hL_symmDiff M))
    have hm2 : ((E M).measure).toReal ≤ (2 : ℝ)⁻¹ ^ M * 2 := by
      rw [← ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ M * 2)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hE_meas M)
    have hm3 : (2 : ℝ)⁻¹ ^ M * 2 < ε / 2 := by
      have hd := hM₁ M (le_max_right N₁ M₁)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
      exact hd
    linarith
  refine eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  have h1 := MeasureAlgebra.toReal_symmDiff_triangle (ha n) (ha (φ M)) hL_lt
  have h2 := hN₁ n hn (φ M) hφM_ge
  linarith

private lemma measure_eq_of_tendsto_symmDiff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a : ℕ → MeasureAlgebra μ} {L : MeasureAlgebra μ} (ha : ∀ n, (a n).measure < ⊤)
    (hL : L.measure < ⊤) (htend : Tendsto (fun n ↦ ((a n ∆ L).measure).toReal) atTop (𝓝 0))
    (hconst : ∀ n, (a n).measure = (a 0).measure) :
    L.measure = (a 0).measure := by
  have hreal : L.measure.toReal = (a 0).measure.toReal := by
    have hle : ∀ n, |((a n).measure).toReal - L.measure.toReal| ≤ ((a n ∆ L).measure).toReal := by
      intro n
      have h1 : (a n).measure ≤ L.measure + (a n ∆ L).measure :=
        (MeasureAlgebra.measure_mono (le_sup_sdiff.trans (sup_le_sup_left le_sup_left L))).trans
          (MeasureAlgebra.measure_sup_le_add L (a n ∆ L))
      have h2 : L.measure ≤ (a n).measure + (a n ∆ L).measure := by
        rw [symmDiff_comm]
        exact (MeasureAlgebra.measure_mono
          (le_sup_sdiff.trans (sup_le_sup_left le_sup_left (a n)))).trans
          (MeasureAlgebra.measure_sup_le_add (a n) (L ∆ a n))
      have hfin := MeasureAlgebra.measure_symmDiff_lt_top (ha n) hL
      have h1' : ((a n).measure).toReal ≤ L.measure.toReal + ((a n ∆ L).measure).toReal := by
        rw [← ENNReal.toReal_add hL.ne hfin.ne]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hL.ne, hfin.ne⟩) h1
      have h2' : L.measure.toReal ≤ ((a n).measure).toReal + ((a n ∆ L).measure).toReal := by
        rw [← ENNReal.toReal_add (ha n).ne hfin.ne]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨(ha n).ne, hfin.ne⟩) h2
      rw [abs_sub_le_iff]
      exact ⟨by linarith, by linarith⟩
    have hconst_tend : Tendsto (fun _ : ℕ ↦ |(a 0).measure.toReal - L.measure.toReal|)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) htend
      rw [← hconst n]
      exact hle n
    exact (sub_eq_zero.mp (abs_eq_zero.mp (tendsto_const_nhds_iff.mp hconst_tend))).symm
  exact (ENNReal.toReal_eq_toReal_iff' hL.ne (ha 0).ne).mp hreal

private lemma eq_of_tendsto_symmDiff_unique {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a : ℕ → MeasureAlgebra μ} {L₁ L₂ : MeasureAlgebra μ} (ha : ∀ n, (a n).measure < ⊤)
    (hL₁ : L₁.measure < ⊤) (hL₂ : L₂.measure < ⊤)
    (ht₁ : Tendsto (fun n ↦ ((a n ∆ L₁).measure).toReal) atTop (𝓝 0))
    (ht₂ : Tendsto (fun n ↦ ((a n ∆ L₂).measure).toReal) atTop (𝓝 0)) :
    L₁ = L₂ := by
  refine MeasureAlgebra.eq_of_toReal_symmDiff_eq_zero hL₁ hL₂ ?_
  have hle : ∀ n, ((L₁ ∆ L₂).measure).toReal ≤
      ((a n ∆ L₁).measure).toReal + ((a n ∆ L₂).measure).toReal := fun n ↦ by
    rw [symmDiff_comm (a n) L₁]
    exact MeasureAlgebra.toReal_symmDiff_triangle hL₁ (ha n) hL₂
  have ht : Tendsto (fun _ : ℕ ↦ ((L₁ ∆ L₂).measure).toReal) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hle (by simpa only [add_zero] using ht₁.add ht₂)
  exact tendsto_const_nhds_iff.mp ht

private lemma symmDiff_measure_eq_of_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b : ℕ → MeasureAlgebra μ} {La Lb : MeasureAlgebra μ}
    (ha : ∀ n, (a n).measure < ⊤) (hb : ∀ n, (b n).measure < ⊤)
    (hLa : La.measure < ⊤) (hLb : Lb.measure < ⊤)
    (hta : Tendsto (fun n ↦ ((a n ∆ La).measure).toReal) atTop (𝓝 0))
    (htb : Tendsto (fun n ↦ ((b n ∆ Lb).measure).toReal) atTop (𝓝 0))
    (hconst : ∀ n, (a n ∆ b n).measure = (a 0 ∆ b 0).measure) :
    (La ∆ Lb).measure = (a 0 ∆ b 0).measure := by
  have h1 : Tendsto (fun n ↦ ((a n ∆ La).measure).toReal + ((a 0 ∆ b 0).measure).toReal +
      ((b n ∆ Lb).measure).toReal) atTop (𝓝 ((a 0 ∆ b 0).measure).toReal) := by
    simpa only [zero_add, add_zero] using (hta.add tendsto_const_nhds).add htb
  have hle1 : ((La ∆ Lb).measure).toReal ≤ ((a 0 ∆ b 0).measure).toReal := by
    refine ge_of_tendsto h1 (Eventually.of_forall fun n ↦ ?_)
    rw [← hconst n, symmDiff_comm (a n) La]
    linarith [MeasureAlgebra.toReal_symmDiff_triangle hLa (ha n) hLb,
      MeasureAlgebra.toReal_symmDiff_triangle (ha n) (hb n) hLb]
  have h2 : Tendsto (fun n ↦ ((a n ∆ La).measure).toReal + ((La ∆ Lb).measure).toReal +
      ((b n ∆ Lb).measure).toReal) atTop (𝓝 ((La ∆ Lb).measure).toReal) := by
    simpa only [zero_add, add_zero] using (hta.add tendsto_const_nhds).add htb
  have hle2 : ((a 0 ∆ b 0).measure).toReal ≤ ((La ∆ Lb).measure).toReal := by
    refine ge_of_tendsto h2 (Eventually.of_forall fun n ↦ ?_)
    rw [← hconst n, symmDiff_comm (b n) Lb]
    linarith [MeasureAlgebra.toReal_symmDiff_triangle (ha n) hLa (hb n),
      MeasureAlgebra.toReal_symmDiff_triangle hLa hLb (hb n)]
  exact (ENNReal.toReal_eq_toReal_iff' (MeasureAlgebra.measure_symmDiff_lt_top hLa hLb).ne
    (MeasureAlgebra.measure_symmDiff_lt_top (ha 0) (hb 0)).ne).mp (le_antisymm hle1 hle2)

private lemma mono_of_symmDiff_measure_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (F₀ : MeasureAlgebra μ → MeasureAlgebra μ)
    (hF₀_lt : ∀ {a}, a.measure < ⊤ → (F₀ a).measure < ⊤)
    (hF₀_meas : ∀ {a}, a.measure < ⊤ → (F₀ a).measure = a.measure)
    (hF₀_symm : ∀ {a b}, a.measure < ⊤ → b.measure < ⊤ → (F₀ a ∆ F₀ b).measure = (a ∆ b).measure)
    {a b : MeasureAlgebra μ} (ha : a.measure < ⊤) (hb : b.measure < ⊤) (hab : a ≤ b) :
    F₀ a ≤ F₀ b := by
  have h := hF₀_symm ha hb
  have hab0 : a \ b = ⊥ := sdiff_eq_bot_iff.mpr hab
  have hsymm : a ∆ b = b \ a := by rw [symmDiff_def, hab0, bot_sup_eq]
  have hm : (F₀ a ∆ F₀ b).measure = (F₀ b).measure - (F₀ a).measure := by
    rw [h, hsymm, hF₀_meas ha, hF₀_meas hb]
    induction a using MeasureAlgebra.ind with | _ A hA =>
    induction b using MeasureAlgebra.ind with | _ B hB =>
    rw [MeasureAlgebra.mk_le_mk_iff] at hab
    rw [← MeasureAlgebra.mk_sdiff, MeasureAlgebra.measure_mk, MeasureAlgebra.measure_mk,
      MeasureAlgebra.measure_mk]
    have hBA : μ (B \ A) = μ (B \ (A ∩ B)) := by
      congr 1; ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
    rw [hBA, measure_sdiff inter_subset_right (hA.inter hB).nullMeasurableSet
      ((measure_mono inter_subset_left).trans_lt (by simpa using ha)).ne]
    congr 1
    have h1 : A = (A ∩ B) ∪ (A \ B) := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    conv_rhs => rw [h1]
    have hdisj : Disjoint (A ∩ B) (A \ B) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rw [Set.mem_inter_iff] at hx1
      rw [Set.mem_sdiff] at hx2
      exact hx2.2 hx1.2
    rw [measure_union hdisj (hA.diff hB), hab, add_zero]
  have hle_m : (F₀ a \ F₀ b).measure = 0 := by
    have hsplit : (F₀ a ∆ F₀ b).measure = (F₀ a \ F₀ b).measure + (F₀ b \ F₀ a).measure := by
      rw [symmDiff_def]
      exact MeasureAlgebra.measure_sup_of_disjoint disjoint_sdiff_sdiff
    have h2 : (F₀ b).measure - (F₀ a).measure ≤ (F₀ b \ F₀ a).measure := by
      rw [tsub_le_iff_left]
      exact (MeasureAlgebra.measure_mono le_sup_sdiff).trans
        (MeasureAlgebra.measure_sup_le_add (F₀ a) (F₀ b \ F₀ a))
    rw [hm] at hsplit
    have hfin1 : (F₀ a \ F₀ b).measure ≠ ∞ :=
      ((MeasureAlgebra.measure_mono sdiff_le).trans_lt (hF₀_lt ha)).ne
    have hfin2 : (F₀ b \ F₀ a).measure ≠ ∞ :=
      ((MeasureAlgebra.measure_mono sdiff_le).trans_lt (hF₀_lt hb)).ne
    have hreal : ((F₀ a \ F₀ b).measure).toReal = 0 := by
      have h1' : ((F₀ b).measure - (F₀ a).measure).toReal =
          ((F₀ a \ F₀ b).measure).toReal + ((F₀ b \ F₀ a).measure).toReal := by
        rw [hsplit, ENNReal.toReal_add hfin1 hfin2]
      have h2' : ((F₀ b).measure - (F₀ a).measure).toReal ≤ ((F₀ b \ F₀ a).measure).toReal :=
        ENNReal.toReal_mono hfin2 h2
      linarith [ENNReal.toReal_nonneg (a := (F₀ a \ F₀ b).measure)]
    rw [ENNReal.toReal_eq_zero_iff] at hreal
    exact hreal.resolve_right hfin1
  exact sdiff_eq_bot_iff.mp (MeasureAlgebra.measure_eq_zero_iff.mp hle_m)

private lemma extension_left_inv {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (F₀ G₀ : MeasureAlgebra μ → MeasureAlgebra μ)
    (hF₀_lt : ∀ {a}, a.measure < ⊤ → (F₀ a).measure < ⊤)
    (hG₀_lt : ∀ {a}, a.measure < ⊤ → (G₀ a).measure < ⊤)
    (hF₀_meas : ∀ {a}, a.measure < ⊤ → (F₀ a).measure = a.measure)
    (hF₀_mono : ∀ {a b}, a.measure < ⊤ → b.measure < ⊤ → a ≤ b → F₀ a ≤ F₀ b)
    (hG₀_mono : ∀ {a b}, a.measure < ⊤ → b.measure < ⊤ → a ≤ b → G₀ a ≤ G₀ b)
    (hF₀_disj : ∀ {a b}, a.measure < ⊤ → b.measure < ⊤ → Disjoint a b → Disjoint (F₀ a) (F₀ b))
    (hFG₀ : ∀ {a}, a.measure < ⊤ → F₀ (G₀ a) = a)
    (hGF₀ : ∀ {a}, a.measure < ⊤ → G₀ (F₀ a) = a)
    (hG₀_symm : ∀ {a b}, a.measure < ⊤ → b.measure < ⊤ → (G₀ a ∆ G₀ b).measure = (a ∆ b).measure)
    (a : MeasureAlgebra μ) :
    let s : ℕ → MeasureAlgebra μ := fun k ↦
      MeasureAlgebra.mk μ (spanningSets μ k) (measurableSet_spanningSets μ k)
    MeasureAlgebra.cSup (fun m ↦ G₀ ((MeasureAlgebra.cSup (fun k ↦ F₀ (a ⊓ s k))) ⊓ s m)) = a := by
  intro s
  let F : MeasureAlgebra μ → MeasureAlgebra μ := fun x ↦
    MeasureAlgebra.cSup (fun k : ℕ ↦ F₀ (x ⊓ s k))
  let G : MeasureAlgebra μ → MeasureAlgebra μ := fun x ↦
    MeasureAlgebra.cSup (fun m : ℕ ↦ G₀ (x ⊓ s m))
  have hs_lt : ∀ k, (s k).measure < ⊤ := fun k ↦ by
    rw [MeasureAlgebra.measure_mk]; exact measure_spanningSets_lt_top μ k
  have h_inf : ∀ x k, (x ⊓ s k).measure < ⊤ := fun x k ↦
    (MeasureAlgebra.measure_mono inf_le_right).trans_lt (hs_lt k)
  refine le_antisymm ?_ ?_
  · rw [MeasureAlgebra.cSup_le_iff]
    intro m
    let y : MeasureAlgebra μ := F a ⊓ s m
    have hy_lt : y.measure < ⊤ := h_inf (F a) m
    have hy_le : y ≤ F a := inf_le_left
    rw [← sdiff_eq_bot_iff, ← le_bot_iff,
      ← MeasureAlgebra.cSup_inf_spanningSets μ (G₀ y \ a), MeasureAlgebra.cSup_le_iff]
    intro k
    rw [le_bot_iff]
    let z : MeasureAlgebra μ := (G₀ y \ a) ⊓ s k
    have hz_lt : z.measure < ⊤ := h_inf (G₀ y \ a) k
    have hz_le_G : z ≤ G₀ y := inf_le_left.trans sdiff_le
    have hFz_le : F₀ z ≤ F a := (hF₀_mono hz_lt (hG₀_lt hy_lt) hz_le_G).trans
      ((hFG₀ hy_lt).le.trans hy_le)
    have hFz_compl : F₀ z ≤ (F a)ᶜ := by
      rw [MeasureAlgebra.compl_cSup, MeasureAlgebra.le_cInf_iff]
      intro j
      refine (hF₀_disj hz_lt (h_inf a j) (disjoint_iff.mpr ?_)).le_compl_right
      rw [← le_bot_iff]
      calc z ⊓ (a ⊓ s j)
          ≤ (G₀ y \ a) ⊓ a := inf_le_inf inf_le_left inf_le_left
        _ = ⊥ := disjoint_sdiff_self_left.eq_bot
    have hFz_bot : F₀ z = ⊥ := le_bot_iff.mp ((le_inf hFz_le hFz_compl).trans_eq inf_compl_eq_bot)
    have hz_meas0 : z.measure = 0 := by
      rw [← hF₀_meas hz_lt, hFz_bot, MeasureAlgebra.measure_bot]
    exact MeasureAlgebra.measure_eq_zero_iff.mp hz_meas0
  · conv_lhs => rw [← MeasureAlgebra.cSup_inf_spanningSets μ a]
    refine MeasureAlgebra.cSup_le_iff.mpr fun k ↦ ?_
    let b : MeasureAlgebra μ := F₀ (a ⊓ s k)
    have hb_lt : b.measure < ⊤ := hF₀_lt (h_inf a k)
    have hb_le : b ≤ F a := MeasureAlgebra.le_cSup _ k
    have hle_m : ∀ m : ℕ, (G₀ b \ G (F a)).measure ≤ (b \ s m).measure := by
      intro m
      have hm1 : G₀ (b ⊓ s m) ≤ G (F a) :=
        (hG₀_mono (h_inf b m) (h_inf (F a) m) (inf_le_inf_right (s m) hb_le)).trans
          (MeasureAlgebra.le_cSup _ m)
      have hm2 : G₀ b \ G (F a) ≤ G₀ b ∆ G₀ (b ⊓ s m) :=
        (sdiff_le_sdiff_left (c := G₀ b) hm1).trans le_sup_left
      have hm3 : (G₀ b ∆ G₀ (b ⊓ s m)).measure = (b ∆ (b ⊓ s m)).measure :=
        hG₀_symm hb_lt (h_inf b m)
      have hm4 : b ∆ (b ⊓ s m) = b \ s m := by
        rw [symmDiff_def, sdiff_inf_self_left]
        have h2 : (b ⊓ s m) \ b = ⊥ := sdiff_eq_bot_iff.mpr inf_le_left
        rw [h2, sup_bot_eq]
      exact (MeasureAlgebra.measure_mono hm2).trans_eq
        (hm3.trans (congrArg MeasureAlgebra.measure hm4))
    have htend0 : Tendsto (fun _ : ℕ ↦ ((G₀ b \ G (F a)).measure).toReal) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun m ↦ ?_)
        (MeasureAlgebra.tendsto_measure_sdiff_spanningSets μ hb_lt)
      exact ENNReal.toReal_mono ((MeasureAlgebra.measure_mono sdiff_le).trans_lt hb_lt).ne (hle_m m)
    have hmeas0 : (G₀ b \ G (F a)).measure = 0 := by
      have hfin : (G₀ b \ G (F a)).measure < ⊤ :=
        (MeasureAlgebra.measure_mono sdiff_le).trans_lt (hG₀_lt hb_lt)
      have hreal0 := tendsto_const_nhds_iff.mp htend0
      rw [ENNReal.toReal_eq_zero_iff] at hreal0
      exact hreal0.resolve_right hfin.ne
    have hle_G : G₀ b ≤ G (F a) :=
      sdiff_eq_bot_iff.mp (MeasureAlgebra.measure_eq_zero_iff.mp hmeas0)
    exact (hGF₀ (h_inf a k)).symm.le.trans hle_G

section Complete

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : MeasureAlgebra.AdmissibleDenseSeq μ}

private lemma cauchy_eval_of_halmos [SigmaFinite μ] (A : MeasureAlgebra.AdmissibleDenseSeq μ)
    (Φseq : ℕ → HalmosAut A) (hΦcauchy : CauchySeq Φseq)
    (g : HalmosAut A → MeasureAlgebraAut μ)
    (hg : ∀ Φ Ψ, admissibleHalmosDist A (g Φ) (g Ψ) = admissibleHalmosDist A Φ.toAut Ψ.toAut)
    {a : MeasureAlgebra μ} (ha : a.measure < ⊤) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      ((g (Φseq m) a ∆ g (Φseq n) a).measure).toReal < ε := by
  intro ε hε
  obtain ⟨i, hi⟩ := A.dense a ha (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hΦcauchy (ε / (3 * 2 ^ (i + 1))) (by positivity)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hle := toReal_symmDiff_eval_le A (g (Φseq m)) (g (Φseq n)) ha i
  rw [hg, ← dist_eq] at hle
  have hmul : 2 ^ (i + 1) * dist (Φseq m) (Φseq n) < ε / 3 := by
    calc 2 ^ (i + 1) * dist (Φseq m) (Φseq n)
        < 2 ^ (i + 1) * (ε / (3 * 2 ^ (i + 1))) :=
          mul_lt_mul_of_pos_left (hN m hm n hn) (by positivity)
      _ = ε / 3 := by field_simp
  linarith

private lemma halmos_limit_preserves_sup {Φseq : ℕ → HalmosAut A}
    (g : HalmosAut A → MeasureAlgebraAut μ)
    (F₀ : MeasureAlgebra μ → MeasureAlgebra μ)
    (hF₀_lt : ∀ {a}, a.measure < ⊤ → (F₀ a).measure < ⊤)
    (hF₀_tend : ∀ {a}, a.measure < ⊤ →
      Tendsto (fun n ↦ ((g (Φseq n) a ∆ F₀ a).measure).toReal) atTop (𝓝 0))
    {a b : MeasureAlgebra μ} (ha : a.measure < ⊤) (hb : b.measure < ⊤) :
    F₀ (a ⊔ b) = F₀ a ⊔ F₀ b := by
  have hab : (a ⊔ b).measure < ⊤ :=
    (MeasureAlgebra.measure_sup_le_add a b).trans_lt (ENNReal.add_lt_top.mpr ⟨ha, hb⟩)
  refine eq_of_tendsto_symmDiff_unique
    (fun n ↦ by rw [MeasureAlgebraAut.measure_apply]; exact hab) (hF₀_lt hab)
    ((MeasureAlgebra.measure_sup_le_add (F₀ a) (F₀ b)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hF₀_lt ha, hF₀_lt hb⟩))
    (hF₀_tend hab) ?_
  have hle : ∀ n, ((g (Φseq n) (a ⊔ b) ∆ (F₀ a ⊔ F₀ b)).measure).toReal ≤
      ((g (Φseq n) a ∆ F₀ a).measure).toReal +
        ((g (Φseq n) b ∆ F₀ b).measure).toReal := by
    intro n
    rw [map_sup]
    have hsub : (g (Φseq n) a ⊔ g (Φseq n) b) ∆ (F₀ a ⊔ F₀ b) ≤
        (g (Φseq n) a ∆ F₀ a) ⊔ (g (Φseq n) b ∆ F₀ b) := by
      have hL1 : g (Φseq n) a ≤ (F₀ a ⊔ F₀ b) ⊔
          ((g (Φseq n) a ∆ F₀ a) ⊔ (g (Φseq n) b ∆ F₀ b)) := by
        calc g (Φseq n) a
            ≤ F₀ a ⊔ (g (Φseq n) a ∆ F₀ a) := le_sup_sdiff.trans (sup_le_sup_left le_sup_left _)
          _ ≤ (F₀ a ⊔ F₀ b) ⊔ (g (Φseq n) a ∆ F₀ a ⊔ g (Φseq n) b ∆ F₀ b) :=
              sup_le_sup le_sup_left le_sup_left
      have hL2 : g (Φseq n) b ≤ (F₀ a ⊔ F₀ b) ⊔
          ((g (Φseq n) a ∆ F₀ a) ⊔ (g (Φseq n) b ∆ F₀ b)) := by
        calc g (Φseq n) b
            ≤ F₀ b ⊔ (g (Φseq n) b ∆ F₀ b) := le_sup_sdiff.trans (sup_le_sup_left le_sup_left _)
          _ ≤ (F₀ a ⊔ F₀ b) ⊔ (g (Φseq n) a ∆ F₀ a ⊔ g (Φseq n) b ∆ F₀ b) :=
              sup_le_sup le_sup_right le_sup_right
      have hR1 : F₀ a ≤ (g (Φseq n) a ⊔ g (Φseq n) b) ⊔
          ((g (Φseq n) a ∆ F₀ a) ⊔ (g (Φseq n) b ∆ F₀ b)) := by
        rw [symmDiff_comm (g (Φseq n) a)]
        calc F₀ a
            ≤ g (Φseq n) a ⊔ (F₀ a ∆ g (Φseq n) a) :=
              le_sup_sdiff.trans (sup_le_sup_left le_sup_left _)
          _ ≤ (g (Φseq n) a ⊔ g (Φseq n) b) ⊔
                ((F₀ a ∆ g (Φseq n) a) ⊔ (g (Φseq n) b ∆ F₀ b)) :=
              sup_le_sup le_sup_left le_sup_left
      have hR2 : F₀ b ≤ (g (Φseq n) a ⊔ g (Φseq n) b) ⊔
          ((g (Φseq n) a ∆ F₀ a) ⊔ (g (Φseq n) b ∆ F₀ b)) := by
        rw [symmDiff_comm (g (Φseq n) b)]
        calc F₀ b
            ≤ g (Φseq n) b ⊔ (F₀ b ∆ g (Φseq n) b) :=
              le_sup_sdiff.trans (sup_le_sup_left le_sup_left _)
          _ ≤ (g (Φseq n) a ⊔ g (Φseq n) b) ⊔
                ((g (Φseq n) a ∆ F₀ a) ⊔ (F₀ b ∆ g (Φseq n) b)) :=
              sup_le_sup le_sup_right le_sup_right
      exact sup_le (sdiff_le_iff.mpr (sup_le hL1 hL2)) (sdiff_le_iff.mpr (sup_le hR1 hR2))
    have hfa : (g (Φseq n) a ∆ F₀ a).measure < ⊤ :=
      MeasureAlgebra.measure_symmDiff_lt_top (by simpa using ha) (hF₀_lt ha)
    have hfb : (g (Φseq n) b ∆ F₀ b).measure < ⊤ :=
      MeasureAlgebra.measure_symmDiff_lt_top (by simpa using hb) (hF₀_lt hb)
    have hm := (MeasureAlgebra.measure_mono hsub).trans
      (MeasureAlgebra.measure_sup_le_add (g (Φseq n) a ∆ F₀ a) (g (Φseq n) b ∆ F₀ b))
    rw [← ENNReal.toReal_add hfa.ne hfb.ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfa.ne, hfb.ne⟩) hm
  exact squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hle
    (by simpa only [add_zero] using (hF₀_tend ha).add (hF₀_tend hb))

private lemma halmos_limit_preserves_disjoint_of_sup
    (H₀ : MeasureAlgebra μ → MeasureAlgebra μ)
    (hH_meas : ∀ {a}, a.measure < ⊤ → (H₀ a).measure = a.measure)
    (hH_sup : ∀ {a b}, a.measure < ⊤ → b.measure < ⊤ → H₀ (a ⊔ b) = H₀ a ⊔ H₀ b)
    {a b : MeasureAlgebra μ} (ha : a.measure < ⊤) (hb : b.measure < ⊤) (hd : Disjoint a b) :
    Disjoint (H₀ a) (H₀ b) := by
  have hab : (a ⊔ b).measure < ⊤ :=
    (MeasureAlgebra.measure_sup_le_add a b).trans_lt (ENNReal.add_lt_top.mpr ⟨ha, hb⟩)
  have hmod1 := MeasureAlgebra.measure_sup_add_measure_inf (H₀ a) (H₀ b)
  have hmod2 := MeasureAlgebra.measure_sup_add_measure_inf a b
  rw [← hH_sup ha hb, hH_meas hab, hH_meas ha, hH_meas hb, ← hmod2, hd.eq_bot,
    MeasureAlgebra.measure_bot, add_zero] at hmod1
  have hinf0 : (H₀ a ⊓ H₀ b).measure = 0 :=
    (ENNReal.add_right_inj (hH_meas hab ▸ hab.ne)).mp (hmod1.trans (add_zero _).symm)
  exact disjoint_iff.mpr (MeasureAlgebra.measure_eq_zero_iff.mp hinf0)

private lemma halmos_ext_cSup_spanning_eq [SigmaFinite μ]
    (H₀ : MeasureAlgebra μ → MeasureAlgebra μ)
    (hH_lt : ∀ {a}, a.measure < ⊤ → (H₀ a).measure < ⊤)
    (hH_mono : ∀ {a b}, a.measure < ⊤ → b.measure < ⊤ → a ≤ b → H₀ a ≤ H₀ b)
    (hH_symm : ∀ {a b}, a.measure < ⊤ → b.measure < ⊤ → (H₀ a ∆ H₀ b).measure = (a ∆ b).measure)
    {a : MeasureAlgebra μ} (ha : a.measure < ⊤) :
    MeasureAlgebra.cSup (fun k : ℕ ↦
      H₀ (a ⊓ MeasureAlgebra.mk μ (spanningSets μ k) (measurableSet_spanningSets μ k))) =
      H₀ a := by
  let s : ℕ → MeasureAlgebra μ := fun k ↦
    MeasureAlgebra.mk μ (spanningSets μ k) (measurableSet_spanningSets μ k)
  have hs_lt : ∀ k, (s k).measure < ⊤ := fun k ↦ by
    rw [MeasureAlgebra.measure_mk]; exact measure_spanningSets_lt_top μ k
  have h_inf_s_lt : ∀ k : ℕ, (a ⊓ s k).measure < ⊤ := fun k ↦
    (MeasureAlgebra.measure_mono inf_le_right).trans_lt (hs_lt k)
  refine le_antisymm (MeasureAlgebra.cSup_le_iff.mpr fun k ↦
    hH_mono (h_inf_s_lt k) ha inf_le_left) ?_
  have hle : ∀ k, (H₀ a \ MeasureAlgebra.cSup (fun j ↦ H₀ (a ⊓ s j))).measure ≤
      (a \ s k).measure := fun k ↦ by
    have h1 := sdiff_le_sdiff_left (c := H₀ a)
      (MeasureAlgebra.le_cSup (fun j ↦ H₀ (a ⊓ s j)) k)
    have h2 : (H₀ a \ H₀ (a ⊓ s k)).measure ≤ (H₀ a ∆ H₀ (a ⊓ s k)).measure :=
      MeasureAlgebra.measure_mono le_sup_left
    have h3 : (H₀ a ∆ H₀ (a ⊓ s k)).measure = (a ∆ (a ⊓ s k)).measure :=
      hH_symm ha (h_inf_s_lt k)
    have h4 : a ∆ (a ⊓ s k) = a \ s k := by
      rw [symmDiff_def, sdiff_inf_self_left]
      have ha2 : (a ⊓ s k) \ a = ⊥ := sdiff_eq_bot_iff.mpr inf_le_left
      rw [ha2, sup_bot_eq]
    exact (MeasureAlgebra.measure_mono h1).trans (h2.trans_eq (h3.trans (congrArg _ h4)))
  have htend0 : Tendsto
      (fun _ : ℕ ↦ ((H₀ a \ MeasureAlgebra.cSup (fun j ↦ H₀ (a ⊓ s j))).measure).toReal)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun k ↦
      ENNReal.toReal_mono ((MeasureAlgebra.measure_mono sdiff_le).trans_lt ha).ne (hle k))
      (MeasureAlgebra.tendsto_measure_sdiff_spanningSets μ ha)
  have hfin : (H₀ a \ MeasureAlgebra.cSup (fun j ↦ H₀ (a ⊓ s j))).measure < ⊤ :=
    (MeasureAlgebra.measure_mono sdiff_le).trans_lt (hH_lt ha)
  have hreal0 := tendsto_const_nhds_iff.mp htend0
  rw [ENNReal.toReal_eq_zero_iff] at hreal0
  exact sdiff_eq_bot_iff.mp (MeasureAlgebra.measure_eq_zero_iff.mp (hreal0.resolve_right hfin.ne))

private lemma halmos_extension_measure_eq [SigmaFinite μ]
    (e : MeasureAlgebra μ ≃o MeasureAlgebra μ)
    (F₀ : MeasureAlgebra μ → MeasureAlgebra μ)
    (_hF₀_lt : ∀ {a}, a.measure < ⊤ → (F₀ a).measure < ⊤)
    (hF₀_meas : ∀ {a}, a.measure < ⊤ → (F₀ a).measure = a.measure)
    (he_eq_F₀ : ∀ {a}, a.measure < ⊤ → e a = F₀ a)
    (a : MeasureAlgebra μ) : (e a).measure = a.measure := by
  let s : ℕ → MeasureAlgebra μ := fun k ↦
    MeasureAlgebra.mk μ (spanningSets μ k) (measurableSet_spanningSets μ k)
  have hs_lt : ∀ k, (s k).measure < ⊤ := fun k ↦ by
    rw [MeasureAlgebra.measure_mk]; exact measure_spanningSets_lt_top μ k
  have h_inf_s_lt : ∀ k : ℕ, (a ⊓ s k).measure < ⊤ := fun k ↦
    (MeasureAlgebra.measure_mono inf_le_right).trans_lt (hs_lt k)
  let d : ℕ → MeasureAlgebra μ :=
    Nat.rec (a ⊓ s 0) fun k _ ↦ (a ⊓ s (k + 1)) \ (a ⊓ s k)
  have hd_lt : ∀ k, (d k).measure < ⊤ := fun k ↦ by
    cases k with
    | zero => exact h_inf_s_lt 0
    | succ k => exact (MeasureAlgebra.measure_mono sdiff_le).trans_lt (h_inf_s_lt (k + 1))
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun k ↦ by
    rw [MeasureAlgebra.mk_le_mk_iff, sdiff_eq_empty.mpr (monotone_spanningSets μ (Nat.le_succ k)),
      measure_empty]
  have hd_cum : ∀ n : ℕ,
      MeasureAlgebra.cSup (fun k : ℕ ↦ if k ≤ n then d k else ⊥) = a ⊓ s n := by
    intro n
    induction n with
    | zero =>
      refine le_antisymm (MeasureAlgebra.cSup_le_iff.mpr fun k ↦ ?_) ?_
      · split_ifs with hk
        · rw [Nat.le_zero.mp hk]; rfl
        · exact bot_le
      · exact MeasureAlgebra.le_cSup (fun k : ℕ ↦ if k ≤ 0 then d k else ⊥) 0
    | succ n ih =>
      refine le_antisymm (MeasureAlgebra.cSup_le_iff.mpr fun k ↦ ?_) ?_
      · split_ifs with hk
        · rcases Nat.lt_or_eq_of_le hk with hlt | rfl
          · have hk_le : k ≤ n := Nat.lt_succ_iff.mp hlt
            have hle1 : d k ≤ a ⊓ s n := by
              have hle' := MeasureAlgebra.le_cSup (fun j : ℕ ↦ if j ≤ n then d j else ⊥) k
              simpa only [hk_le, ↓reduceIte, ih] using hle'
            exact hle1.trans (inf_le_inf_left a (hs_mono (Nat.le_succ n)))
          · exact sdiff_le
        · exact bot_le
      · have hle1 : a ⊓ s n ≤
            MeasureAlgebra.cSup (fun k : ℕ ↦ if k ≤ n + 1 then d k else ⊥) := by
          rw [← ih, MeasureAlgebra.cSup_le_iff]
          intro k
          split_ifs with hk
          · have hk' : k ≤ n + 1 := hk.trans (Nat.le_succ n)
            have hle' := MeasureAlgebra.le_cSup
              (fun j : ℕ ↦ if j ≤ n + 1 then d j else ⊥) k
            simpa only [hk', ↓reduceIte] using hle'
          · exact bot_le
        have hle2 : d (n + 1) ≤
            MeasureAlgebra.cSup (fun k : ℕ ↦ if k ≤ n + 1 then d k else ⊥) := by
          have hle' := MeasureAlgebra.le_cSup
            (fun j : ℕ ↦ if j ≤ n + 1 then d j else ⊥) (n + 1)
          simpa only [le_rfl, ↓reduceIte] using hle'
        calc a ⊓ s (n + 1)
            ≤ (a ⊓ s n) ⊔ ((a ⊓ s (n + 1)) \ (a ⊓ s n)) := le_sup_sdiff
          _ = (a ⊓ s n) ⊔ d (n + 1) := rfl
          _ ≤ _ := sup_le hle1 hle2
  have hd_cSup : MeasureAlgebra.cSup d = a := by
    refine le_antisymm (MeasureAlgebra.cSup_le_iff.mpr fun k ↦ ?_) ?_
    · cases k with
      | zero => exact inf_le_left
      | succ k => exact sdiff_le.trans inf_le_left
    · rw [← MeasureAlgebra.cSup_inf_spanningSets μ a, MeasureAlgebra.cSup_le_iff]
      intro n
      rw [← hd_cum n, MeasureAlgebra.cSup_le_iff]
      intro k
      split_ifs
      · exact MeasureAlgebra.le_cSup d k
      · exact bot_le
  have hd_disj : Pairwise (Disjoint on d) := by
    have hlt : ∀ {i j : ℕ}, i < j → Disjoint (d i) (d j) := by
      intro i j hij
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
      rw [Nat.succ_add]
      have hi_le : d i ≤ a ⊓ s (i + m) := by
        have hle' := MeasureAlgebra.le_cSup (fun k : ℕ ↦ if k ≤ i + m then d k else ⊥) i
        simpa only [Nat.le_add_right i m, ↓reduceIte, hd_cum (i + m)] using hle'
      exact disjoint_sdiff_self_right.mono_left hi_le
    intro i j hij
    exact (hij.lt_or_gt).elim hlt (fun h ↦ (hlt h).symm)
  have hed_disj : Pairwise (Disjoint on (e ∘ d)) := fun i j hij ↦ by
    dsimp only [Function.onFun, Function.comp_apply]
    rw [disjoint_iff, ← e.map_inf, ← e.map_bot]
    exact congrArg e (hd_disj hij).eq_bot
  have he_cSup : e (MeasureAlgebra.cSup d) = MeasureAlgebra.cSup (e ∘ d) := by
    have hlub : IsLUB (Set.range (e ∘ d)) (e (MeasureAlgebra.cSup d)) := by
      have himg : (e : MeasureAlgebra μ → _) '' Set.range d = Set.range (e ∘ d) := by
        ext x; simp
      have h1 := e.isLUB_image (s := Set.range d) (x := e (MeasureAlgebra.cSup d))
      rw [OrderIso.symm_apply_apply, himg] at h1
      exact h1.mpr (MeasureAlgebra.isLUB_range_cSup d)
    exact hlub.unique (MeasureAlgebra.isLUB_range_cSup _)
  calc (e a).measure
      = (e (MeasureAlgebra.cSup d)).measure := by rw [hd_cSup]
    _ = (MeasureAlgebra.cSup (e ∘ d)).measure := congrArg MeasureAlgebra.measure he_cSup
    _ = ∑' k, (e (d k)).measure := MeasureAlgebra.measure_cSup_of_pairwise_disjoint hed_disj
    _ = ∑' k, (d k).measure := tsum_congr fun k ↦ by
        rw [he_eq_F₀ (hd_lt k), hF₀_meas (hd_lt k)]
    _ = (MeasureAlgebra.cSup d).measure :=
        (MeasureAlgebra.measure_cSup_of_pairwise_disjoint hd_disj).symm
    _ = a.measure := congrArg MeasureAlgebra.measure hd_cSup

/-- Completeness of `HalmosAut A` for any $\sigma$-finite measure `μ`. -/
instance instCompleteSpace [SigmaFinite μ] : CompleteSpace (HalmosAut A) := by
  classical
  refine Metric.complete_of_cauchySeq_tendsto fun Φseq hΦcauchy ↦ ?_
  have hex_F₀ : ∀ a : MeasureAlgebra μ, a.measure < ⊤ →
      ∃ L : MeasureAlgebra μ, L.measure < ⊤ ∧
        Tendsto (fun n ↦ (((Φseq n).toAut a ∆ L).measure).toReal) atTop (𝓝 0) :=
    fun a ha ↦ exists_limit_of_finite_cauchy (fun n ↦ (Φseq n).toAut a)
      (fun n ↦ by simpa using ha)
      (cauchy_eval_of_halmos A Φseq hΦcauchy (fun Φ ↦ Φ.toAut) (fun _ _ ↦ rfl) ha)
  have hex_G₀ : ∀ a : MeasureAlgebra μ, a.measure < ⊤ →
      ∃ L : MeasureAlgebra μ, L.measure < ⊤ ∧
        Tendsto (fun n ↦ (((Φseq n).toAut⁻¹ a ∆ L).measure).toReal) atTop (𝓝 0) :=
    fun a ha ↦ exists_limit_of_finite_cauchy (fun n ↦ (Φseq n).toAut⁻¹ a)
      (fun n ↦ by simpa using ha)
      (cauchy_eval_of_halmos A Φseq hΦcauchy (fun Φ ↦ Φ.toAut⁻¹)
        (fun Φ Ψ ↦ admissibleHalmosDist_inv A Φ.toAut Ψ.toAut) ha)
  let F₀ : MeasureAlgebra μ → MeasureAlgebra μ := fun a ↦
    if ha : a.measure < ⊤ then Classical.choose (hex_F₀ a ha) else ⊥
  let G₀ : MeasureAlgebra μ → MeasureAlgebra μ := fun a ↦
    if ha : a.measure < ⊤ then Classical.choose (hex_G₀ a ha) else ⊥
  have hF₀_lt : ∀ {a}, a.measure < ⊤ → (F₀ a).measure < ⊤ := fun {a} ha ↦ by
    simpa only [F₀, ha, ↓reduceDIte] using (Classical.choose_spec (hex_F₀ a ha)).1
  have hF₀_tend : ∀ {a}, a.measure < ⊤ →
      Tendsto (fun n ↦ (((Φseq n).toAut a ∆ F₀ a).measure).toReal) atTop (𝓝 0) := fun {a} ha ↦ by
    simpa only [F₀, ha, ↓reduceDIte] using (Classical.choose_spec (hex_F₀ a ha)).2
  have hG₀_lt : ∀ {a}, a.measure < ⊤ → (G₀ a).measure < ⊤ := fun {a} ha ↦ by
    simpa only [G₀, ha, ↓reduceDIte] using (Classical.choose_spec (hex_G₀ a ha)).1
  have hG₀_tend : ∀ {a}, a.measure < ⊤ →
      Tendsto (fun n ↦ (((Φseq n).toAut⁻¹ a ∆ G₀ a).measure).toReal) atTop (𝓝 0) := fun {a} ha ↦ by
    simpa only [G₀, ha, ↓reduceDIte] using (Classical.choose_spec (hex_G₀ a ha)).2
  have hF₀_meas : ∀ {a}, a.measure < ⊤ → (F₀ a).measure = a.measure := fun {a} ha ↦ by
    simpa using measure_eq_of_tendsto_symmDiff (fun n ↦ by simpa using ha) (hF₀_lt ha)
      (hF₀_tend ha) (fun n ↦ by simp)
  have hG₀_meas : ∀ {a}, a.measure < ⊤ → (G₀ a).measure = a.measure := fun {a} ha ↦ by
    simpa using measure_eq_of_tendsto_symmDiff (fun n ↦ by simpa using ha) (hG₀_lt ha)
      (hG₀_tend ha) (fun n ↦ by simp)
  have hF₀_symm : ∀ {a b}, a.measure < ⊤ → b.measure < ⊤ →
      (F₀ a ∆ F₀ b).measure = (a ∆ b).measure := fun {a b} ha hb ↦ by
    have hconst : ∀ n, ((Φseq n).toAut a ∆ (Φseq n).toAut b).measure =
        ((Φseq 0).toAut a ∆ (Φseq 0).toAut b).measure := fun n ↦ by
      rw [← map_symmDiff, measure_apply, ← map_symmDiff, measure_apply]
    have h := symmDiff_measure_eq_of_tendsto (fun n ↦ by simpa using ha)
      (fun n ↦ by simpa using hb) (hF₀_lt ha) (hF₀_lt hb) (hF₀_tend ha) (hF₀_tend hb) hconst
    rwa [← map_symmDiff, measure_apply] at h
  have hG₀_symm : ∀ {a b}, a.measure < ⊤ → b.measure < ⊤ →
      (G₀ a ∆ G₀ b).measure = (a ∆ b).measure := fun {a b} ha hb ↦ by
    have hconst : ∀ n, ((Φseq n).toAut⁻¹ a ∆ (Φseq n).toAut⁻¹ b).measure =
        ((Φseq 0).toAut⁻¹ a ∆ (Φseq 0).toAut⁻¹ b).measure := fun n ↦ by
      rw [← map_symmDiff, measure_apply, ← map_symmDiff, measure_apply]
    have h := symmDiff_measure_eq_of_tendsto (fun n ↦ by simpa using ha)
      (fun n ↦ by simpa using hb) (hG₀_lt ha) (hG₀_lt hb) (hG₀_tend ha) (hG₀_tend hb) hconst
    rwa [← map_symmDiff, measure_apply] at h
  have hF₀_mono : ∀ {a b}, a.measure < ⊤ → b.measure < ⊤ → a ≤ b → F₀ a ≤ F₀ b :=
    fun ha hb hab ↦ mono_of_symmDiff_measure_eq F₀ hF₀_lt hF₀_meas hF₀_symm ha hb hab
  have hG₀_mono : ∀ {a b}, a.measure < ⊤ → b.measure < ⊤ → a ≤ b → G₀ a ≤ G₀ b :=
    fun ha hb hab ↦ mono_of_symmDiff_measure_eq G₀ hG₀_lt hG₀_meas hG₀_symm ha hb hab
  have hF₀_sup : ∀ {a b}, a.measure < ⊤ → b.measure < ⊤ → F₀ (a ⊔ b) = F₀ a ⊔ F₀ b :=
    fun ha hb ↦ halmos_limit_preserves_sup (fun Φ ↦ Φ.toAut) F₀ hF₀_lt hF₀_tend ha hb
  have hG₀_sup : ∀ {a b}, a.measure < ⊤ → b.measure < ⊤ → G₀ (a ⊔ b) = G₀ a ⊔ G₀ b :=
    fun ha hb ↦ halmos_limit_preserves_sup (fun Φ ↦ Φ.toAut⁻¹) G₀ hG₀_lt hG₀_tend ha hb
  have hF₀_disj : ∀ {a b}, a.measure < ⊤ → b.measure < ⊤ → Disjoint a b →
      Disjoint (F₀ a) (F₀ b) :=
    fun ha hb hd ↦ halmos_limit_preserves_disjoint_of_sup F₀ hF₀_meas hF₀_sup ha hb hd
  have hG₀_disj : ∀ {a b}, a.measure < ⊤ → b.measure < ⊤ → Disjoint a b →
      Disjoint (G₀ a) (G₀ b) :=
    fun ha hb hd ↦ halmos_limit_preserves_disjoint_of_sup G₀ hG₀_meas hG₀_sup ha hb hd
  have hGF₀ : ∀ {a}, a.measure < ⊤ → G₀ (F₀ a) = a := fun {a} ha ↦ by
    have hFa : (F₀ a).measure < ⊤ := hF₀_lt ha
    refine eq_of_tendsto_symmDiff_unique (fun n ↦ by simpa using hFa) (hG₀_lt hFa) ha
      (hG₀_tend hFa) ?_
    have heq : (fun n ↦ (((Φseq n).toAut⁻¹ (F₀ a) ∆ a).measure).toReal) =
        fun n ↦ (((Φseq n).toAut a ∆ F₀ a).measure).toReal := funext fun n ↦ by
      have h1 : (Φseq n).toAut⁻¹ (F₀ a) ∆ a =
          (Φseq n).toAut⁻¹ (F₀ a ∆ (Φseq n).toAut a) := by
        rw [map_symmDiff, inv_apply_apply]
      rw [h1, measure_apply, symmDiff_comm]
    rw [heq]
    exact hF₀_tend ha
  have hFG₀ : ∀ {a}, a.measure < ⊤ → F₀ (G₀ a) = a := fun {a} ha ↦ by
    have hGa : (G₀ a).measure < ⊤ := hG₀_lt ha
    refine eq_of_tendsto_symmDiff_unique (fun n ↦ by simpa using hGa) (hF₀_lt hGa) ha
      (hF₀_tend hGa) ?_
    have heq : (fun n ↦ (((Φseq n).toAut (G₀ a) ∆ a).measure).toReal) =
        fun n ↦ (((Φseq n).toAut⁻¹ a ∆ G₀ a).measure).toReal := funext fun n ↦ by
      have h1 : (Φseq n).toAut (G₀ a) ∆ a =
          (Φseq n).toAut (G₀ a ∆ (Φseq n).toAut⁻¹ a) := by
        rw [map_symmDiff, apply_inv_apply]
      rw [h1, measure_apply, symmDiff_comm]
    rw [heq]
    exact hG₀_tend ha
  let s : ℕ → MeasureAlgebra μ := fun k ↦
    MeasureAlgebra.mk μ (spanningSets μ k) (measurableSet_spanningSets μ k)
  have hs_lt : ∀ k, (s k).measure < ⊤ := fun k ↦ by
    rw [MeasureAlgebra.measure_mk]; exact measure_spanningSets_lt_top μ k
  have h_inf_s_lt : ∀ a : MeasureAlgebra μ, ∀ k : ℕ, (a ⊓ s k).measure < ⊤ := fun a k ↦
    (MeasureAlgebra.measure_mono inf_le_right).trans_lt (hs_lt k)
  let F : MeasureAlgebra μ → MeasureAlgebra μ := fun a ↦
    MeasureAlgebra.cSup (fun k : ℕ ↦ F₀ (a ⊓ s k))
  let G : MeasureAlgebra μ → MeasureAlgebra μ := fun a ↦
    MeasureAlgebra.cSup (fun k : ℕ ↦ G₀ (a ⊓ s k))
  have hF_eq_F₀ : ∀ {a}, a.measure < ⊤ → F a = F₀ a :=
    fun ha ↦ halmos_ext_cSup_spanning_eq F₀ hF₀_lt hF₀_mono hF₀_symm ha
  have hG_eq_G₀ : ∀ {a}, a.measure < ⊤ → G a = G₀ a :=
    fun ha ↦ halmos_ext_cSup_spanning_eq G₀ hG₀_lt hG₀_mono hG₀_symm ha
  have hGF : ∀ a, G (F a) = a :=
    extension_left_inv μ F₀ G₀ hF₀_lt hG₀_lt hF₀_meas hF₀_mono hG₀_mono hF₀_disj hFG₀ hGF₀ hG₀_symm
  have hFG : ∀ a, F (G a) = a :=
    extension_left_inv μ G₀ F₀ hG₀_lt hF₀_lt hG₀_meas hG₀_mono hF₀_mono hG₀_disj hGF₀ hFG₀ hF₀_symm
  have hF_mono : Monotone F := fun a b hab ↦ MeasureAlgebra.cSup_le_iff.mpr fun k ↦
    (hF₀_mono (h_inf_s_lt a k) (h_inf_s_lt b k) (inf_le_inf_right (s k) hab)).trans
      (MeasureAlgebra.le_cSup _ k)
  have hG_mono : Monotone G := fun a b hab ↦ MeasureAlgebra.cSup_le_iff.mpr fun k ↦
    (hG₀_mono (h_inf_s_lt a k) (h_inf_s_lt b k) (inf_le_inf_right (s k) hab)).trans
      (MeasureAlgebra.le_cSup _ k)
  let e : MeasureAlgebra μ ≃o MeasureAlgebra μ :=
    { toFun := F, invFun := G, left_inv := hGF, right_inv := hFG
      map_rel_iff' := fun {a b} ↦
        ⟨fun h ↦ by
            change F a ≤ F b at h
            simpa only [hGF] using hG_mono h,
          fun h ↦ hF_mono h⟩ }
  have hF_meas : ∀ a, (e a).measure = a.measure :=
    halmos_extension_measure_eq e F₀ hF₀_lt hF₀_meas (fun ha ↦ hF_eq_F₀ ha)
  let Φ : HalmosAut A := ⟨⟨e, hF_meas⟩⟩
  refine ⟨Φ, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htend : Tendsto (fun n ↦ dist (Φseq n) Φ) atTop (𝓝 0) := by
    simp_rw [dist_eq, admissibleHalmosDist_def]
    refine MeasureAlgebra.tendsto_tsum_zero_of_dominated (A.summable_weight.mul_left 2)
      (fun n i ↦ admissibleHalmosDist_term_nonneg A (Φseq n).toAut Φ.toAut i)
      (fun n i ↦ admissibleHalmosDist_term_le A (Φseq n).toAut Φ.toAut i) (fun i ↦ ?_)
    have hi : (A.seq i).measure < ⊤ := A.measure_lt_top i
    have hfwd : Tendsto (fun n ↦ (((Φseq n).toAut (A.seq i) ∆ Φ.toAut (A.seq i)).measure).toReal)
        atTop (𝓝 0) := by
      have heq : Φ.toAut (A.seq i) = F₀ (A.seq i) := hF_eq_F₀ hi
      rw [heq]; exact hF₀_tend hi
    have hinv : Tendsto (fun n ↦
        (((Φseq n).toAut⁻¹ (A.seq i) ∆ Φ.toAut⁻¹ (A.seq i)).measure).toReal) atTop (𝓝 0) := by
      have heq : Φ.toAut⁻¹ (A.seq i) = G₀ (A.seq i) := hG_eq_G₀ hi
      rw [heq]; exact hG₀_tend hi
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.mul (hinv.add hfwd)
  filter_upwards [(Metric.tendsto_nhds.mp htend) ε hε] with n hn
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hn

/-- Polish space structure on `HalmosAut A` for any $\sigma$-finite measure `μ`. -/
instance instPolishSpace [SigmaFinite μ] : PolishSpace (HalmosAut A) :=
  inferInstance

end Complete

end HalmosAut

end MeasureAlgebraAut

end MeasureTheory
