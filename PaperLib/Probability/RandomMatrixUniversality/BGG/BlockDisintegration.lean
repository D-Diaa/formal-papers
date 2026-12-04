/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrixUniversality.BGG.WeylLocalized

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Block Coordinate Disintegration and Conditional Gibbs LSI for `GOE(N)`

Splits the ordered `GOE(N)` eigenvalue configuration `x : Fin N → ℝ` into an interior bulk block
`I = [a, a + K)` and exterior particles `BlockExt N a K`:
1. Measure-preserving coordinate splitting `blockSplitEquiv`, exact characterization of
   `dysonWeylChamber N` in block coordinates, and factorization of `goeWeylWeight N`.
2. Conditional block Gibbs measure `goeCondBlockMeasure ha hN y` (`σ_y`) on the open bounded
   simplex `blockChamber K (y_L) (y_R)` and exact Tonelli disintegration of `goeEigenvalueMeasure N`
   into `goeExtMarginal N a K` and `σ_y`.
3. Strong convexity of `condBlockPotential` driven by nearby exterior particles and the resulting
   Bakry--Émery logarithmic Sobolev inequality `goeCondBlockMeasure_lsi_density` (with automatic
   integrability on the bounded simplex).
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Block coordinate splitting and Weyl chamber factorization -/

/-- Exterior index subtype `I^c = {k ∈ Fin N | k < a ∨ a + K ≤ k}` for the block `[a, a + K)`.
-/
abbrev BlockExt (N a K : ℕ) : Type :=
  {k : Fin N // k.val < a ∨ a + K ≤ k.val}

/-- Embedding `Fin K → Fin N` of block index `j ↦ a + j`. -/
def blockIdx {N a K : ℕ} (h : a + K ≤ N) (j : Fin K) : Fin N :=
  ⟨a + j.val, by omega⟩

/-- Definitional expansion of `ProbabilityTheory.blockIdx`. -/
theorem blockIdx_def {N a K : ℕ} (h : a + K ≤ N) (j : Fin K) :
    blockIdx h j = ⟨a + j.val, by omega⟩ := (rfl)

/-- Merge interior block coordinates `u : Fin K → ℝ` and exterior coordinates
`y : BlockExt N a K → ℝ` into a full configuration `Fin N → ℝ`. -/
def blockMerge {N a K : ℕ} (_h : a + K ≤ N) (u : Fin K → ℝ) (y : BlockExt N a K → ℝ)
    (k : Fin N) : ℝ :=
  if hk : a ≤ k.val ∧ k.val < a + K then u ⟨k.val - a, by omega⟩
  else y ⟨k, by omega⟩

/-- Definitional expansion of `ProbabilityTheory.blockMerge`. -/
theorem blockMerge_def {N a K : ℕ} (h : a + K ≤ N) (u : Fin K → ℝ)
    (y : BlockExt N a K → ℝ) (k : Fin N) :
    blockMerge h u y k =
      if hk : a ≤ k.val ∧ k.val < a + K then u ⟨k.val - a, by omega⟩
      else y ⟨k, by omega⟩ := (rfl)

/-- Evaluating `blockMerge` at an interior block index recovers `u`. -/
@[simp] theorem blockMerge_blockIdx {N a K : ℕ} (h : a + K ≤ N)
    (u : Fin K → ℝ) (y : BlockExt N a K → ℝ) (j : Fin K) :
    blockMerge h u y (blockIdx h j) = u j := by
  rw [blockMerge_def, blockIdx_def]
  have hk : a ≤ a + j.val ∧ a + j.val < a + K := ⟨Nat.le_add_right a j.val, by omega⟩
  simp only [hk, and_self, ↓reduceDIte]
  congr 1; ext; dsimp; omega

/-- Evaluating `blockMerge` at an exterior index recovers `y`. -/
@[simp] theorem blockMerge_ext {N a K : ℕ} (h : a + K ≤ N)
    (u : Fin K → ℝ) (y : BlockExt N a K → ℝ) (r : BlockExt N a K) :
    blockMerge h u y r.1 = y r := by
  rw [blockMerge_def]
  have hk : ¬(a ≤ r.1.val ∧ r.1.val < a + K) := by
    rcases r.2 with h1 | h2 <;> omega
  simp only [hk, ↓reduceDIte]

/-- Measurable equivalence splitting `Fin N → ℝ` into interior block `Fin K → ℝ` and
exterior `BlockExt N a K → ℝ`. -/
def blockSplitEquiv {N a K : ℕ} (h : a + K ≤ N) :
    (Fin N → ℝ) ≃ᵐ ((Fin K → ℝ) × (BlockExt N a K → ℝ)) where
  toFun x := (fun j ↦ x (blockIdx h j), fun r ↦ x r.1)
  invFun p := blockMerge h p.1 p.2
  left_inv x := by
    funext k
    dsimp only
    rw [blockMerge_def]
    split_ifs with hk
    · rw [blockIdx_def]; congr 1; ext; dsimp; omega
    · rfl
  right_inv p := Prod.ext (funext fun j ↦ blockMerge_blockIdx h p.1 p.2 j)
    (funext fun r ↦ blockMerge_ext h p.1 p.2 r)
  measurable_toFun :=
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (blockIdx h j)).prodMk
      (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1)
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    have hfun : (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦ blockMerge h p.1 p.2 k) =
        if hk : a ≤ k.val ∧ k.val < a + K then fun p ↦ p.1 ⟨k.val - a, by omega⟩
        else fun p ↦ p.2 ⟨k, by omega⟩ := by
      funext p; rw [blockMerge_def]; split_ifs <;> rfl
    change Measurable (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦ blockMerge h p.1 p.2 k)
    rw [hfun]
    split_ifs
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd

/-- Definitional expansion of `ProbabilityTheory.blockSplitEquiv`. -/
theorem blockSplitEquiv_apply {N a K : ℕ} (h : a + K ≤ N) (x : Fin N → ℝ) :
    blockSplitEquiv h x = (fun j ↦ x (blockIdx h j), fun r ↦ x r.1) := (rfl)

/-- Definitional expansion of `(blockSplitEquiv h).symm`. -/
theorem blockSplitEquiv_symm_apply {N a K : ℕ} (h : a + K ≤ N)
    (p : (Fin K → ℝ) × (BlockExt N a K → ℝ)) :
    (blockSplitEquiv h).symm p = blockMerge h p.1 p.2 := (rfl)

private def finEquivBlockSum {N a K : ℕ} (h : a + K ≤ N) :
    Fin N ≃ Fin K ⊕ BlockExt N a K where
  toFun k :=
    if hk : a ≤ k.val ∧ k.val < a + K then Sum.inl ⟨k.val - a, by omega⟩
    else Sum.inr ⟨k, by omega⟩
  invFun s := Sum.elim (blockIdx h) Subtype.val s
  left_inv k := by
    dsimp only
    split_ifs with hk
    · rw [Sum.elim_inl, blockIdx_def]; ext; dsimp; omega
    · rfl
  right_inv s := by
    cases s with
    | inl j =>
      simp only [Sum.elim_inl, blockIdx_def]
      have hk : a ≤ a + j.val ∧ a + j.val < a + K := ⟨Nat.le_add_right a j.val, by omega⟩
      simp only [hk, and_self, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    | inr r =>
      simp only [Sum.elim_inr]
      have hk : ¬(a ≤ r.1.val ∧ r.1.val < a + K) := by rcases r.2 with h1 | h2 <;> omega
      simp only [hk, ↓reduceDIte]

/-- `blockSplitEquiv h` preserves Lebesgue measure between `volume` on `Fin N → ℝ` and
`volume.prod volume`. -/
theorem measurePreserving_blockSplitEquiv {N a K : ℕ} (h : a + K ≤ N) :
    MeasurePreserving (blockSplitEquiv h) volume
      ((volume : Measure (Fin K → ℝ)).prod (volume : Measure (BlockExt N a K → ℝ))) := by
  have hsymm : MeasurePreserving (blockSplitEquiv h).symm
      ((volume : Measure (Fin K → ℝ)).prod
        (volume : Measure (BlockExt N a K → ℝ))) volume := by
    refine ⟨(blockSplitEquiv h).symm.measurable, ?_⟩
    symm
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply (blockSplitEquiv h).symm.measurable (MeasurableSet.univ_pi hs)]
    have hpre : (blockSplitEquiv h).symm ⁻¹' Set.univ.pi s =
        (Set.univ.pi fun j : Fin K ↦ s (blockIdx h j)) ×ˢ
          (Set.univ.pi fun r : BlockExt N a K ↦ s r.1) := by
      ext ⟨u, y⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod,
        blockSplitEquiv_symm_apply]
      constructor
      · intro hmem
        exact ⟨fun j ↦ by simpa [blockMerge_blockIdx] using hmem (blockIdx h j),
          fun r ↦ by simpa [blockMerge_ext] using hmem r.1⟩
      · rintro ⟨h1, h2⟩ k
        rw [blockMerge_def]
        split_ifs with hk
        · have hk' : blockIdx h ⟨k.val - a, by omega⟩ = k := by
            rw [blockIdx_def]; ext; dsimp; omega
          simpa [hk'] using h1 ⟨k.val - a, by omega⟩
        · exact h2 ⟨k, by omega⟩
    rw [hpre, Measure.prod_prod, volume_pi_pi, volume_pi_pi]
    rw [Fintype.prod_equiv (finEquivBlockSum h) _
      (fun α ↦ volume (s (Sum.elim (blockIdx h) Subtype.val α)))
      (fun k ↦ by
        dsimp only [finEquivBlockSum, Equiv.coe_fn_mk]
        split_ifs with hk
        · simp only [Sum.elim_inl, blockIdx_def]; congr 2; ext; dsimp; omega
        · rfl)]
    exact (Fintype.prod_sum_type
      (fun α : Fin K ⊕ BlockExt N a K ↦ volume (s (Sum.elim (blockIdx h) Subtype.val α)))).symm
  exact hsymm.symm

/-- Open ordered exterior Weyl chamber `extWeylChamber N a K`. -/
def extWeylChamber (N a K : ℕ) : Set (BlockExt N a K → ℝ) :=
  {y | ∀ p q : BlockExt N a K, p.1 < q.1 → y p < y q}

/-- Definitional expansion of `ProbabilityTheory.extWeylChamber`. -/
theorem extWeylChamber_def (N a K : ℕ) :
    extWeylChamber N a K = {y | ∀ p q : BlockExt N a K, p.1 < q.1 → y p < y q} := (rfl)

/-- `extWeylChamber N a K` is open. -/
theorem isOpen_extWeylChamber (N a K : ℕ) : IsOpen (extWeylChamber N a K) := by
  have heq : extWeylChamber N a K =
      ⋂ p : {pq : BlockExt N a K × BlockExt N a K // pq.1.1 < pq.2.1},
        {y | y p.1.1 < y p.1.2} := by
    ext y
    change (∀ p q : BlockExt N a K, p.1 < q.1 → y p < y q) ↔ _
    simp only [Set.mem_iInter]
    exact ⟨fun h pq ↦ h pq.1.1 pq.1.2 pq.2, fun h p q hpq ↦ h ⟨(p, q), hpq⟩⟩
  rw [heq]
  exact isOpen_iInter_of_finite fun pq ↦
    isOpen_lt (continuous_apply pq.1.1) (continuous_apply pq.1.2)

/-- Open bounded simplex
`blockChamber K yL yR = {u : Fin K → ℝ | yL < u_0 < ... < u_{K-1} < yR}`. -/
def blockChamber (K : ℕ) (yL yR : ℝ) : Set (Fin K → ℝ) :=
  {u | StrictMono u ∧ ∀ j : Fin K, yL < u j ∧ u j < yR}

/-- Definitional expansion of `ProbabilityTheory.blockChamber`. -/
theorem blockChamber_def (K : ℕ) (yL yR : ℝ) :
    blockChamber K yL yR = {u | StrictMono u ∧ ∀ j : Fin K, yL < u j ∧ u j < yR} := (rfl)

/-- `blockChamber K yL yR` is open. -/
theorem isOpen_blockChamber (K : ℕ) (yL yR : ℝ) : IsOpen (blockChamber K yL yR) := by
  have heq : blockChamber K yL yR =
      (dysonWeylChamber K ∩ ⋂ j : Fin K, {u : Fin K → ℝ | yL < u j}) ∩
        (⋂ j : Fin K, {u : Fin K → ℝ | u j < yR}) := by
    ext u
    change (StrictMono u ∧ ∀ j : Fin K, yL < u j ∧ u j < yR) ↔ _
    simp only [Set.mem_inter_iff, mem_dysonWeylChamber_iff, Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun j ↦ (h2 j).1⟩, fun j ↦ (h2 j).2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun j ↦ ⟨h2 j, h3 j⟩⟩
  rw [heq]
  exact ((isOpen_dysonWeylChamber K).inter
    (isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply j))).inter
    (isOpen_iInter_of_finite fun j ↦ isOpen_lt (continuous_apply j) continuous_const)

/-- `blockChamber K yL yR` is convex. -/
theorem convex_blockChamber (K : ℕ) (yL yR : ℝ) : Convex ℝ (blockChamber K yL yR) := by
  intro u hu v hv α β hα hβ hαβ
  rw [blockChamber_def] at hu hv ⊢
  refine ⟨?_, fun j ↦ ?_⟩
  · have hu' : u ∈ dysonWeylChamber K := mem_dysonWeylChamber_iff.mpr hu.1
    have hv' : v ∈ dysonWeylChamber K := mem_dysonWeylChamber_iff.mpr hv.1
    exact mem_dysonWeylChamber_iff.mp (convex_dysonWeylChamber K hu' hv' hα hβ hαβ)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := (hu.2 j).1; have h2 := (hu.2 j).2
    have h3 := (hv.2 j).1; have h4 := (hv.2 j).2
    constructor
    · by_cases hα0 : α = 0
      · have hβ1 : β = 1 := by linarith
        rw [hα0, hβ1]; linarith
      · have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
        have ha1 : α * yL < α * u j := mul_lt_mul_of_pos_left h1 hαp
        have hb1 : β * yL ≤ β * v j := mul_le_mul_of_nonneg_left h3.le hβ
        have hsum : α * yL + β * yL = yL := by linear_combination yL * hαβ
        linarith
    · by_cases hα0 : α = 0
      · have hβ1 : β = 1 := by linarith
        rw [hα0, hβ1]; linarith
      · have hαp : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
        have ha2 : α * u j < α * yR := mul_lt_mul_of_pos_left h2 hαp
        have hb2 : β * v j ≤ β * yR := mul_le_mul_of_nonneg_left h4.le hβ
        have hsum : α * yR + β * yR = yR := by linear_combination yR * hαβ
        linarith

/-- Whenever `yL < yR`, `blockChamber K yL yR` is nonempty. -/
theorem nonempty_blockChamber (K : ℕ) {yL yR : ℝ} (hLR : yL < yR) :
    (blockChamber K yL yR).Nonempty := by
  refine ⟨fun j : Fin K ↦
      yL + ((j.val + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) * (yR - yL), ?_, ?_⟩
  · intro i j hij
    have hKpos : (0 : ℝ) < (K + 1 : ℕ) := by positivity
    have hlt : ((i.val + 1 : ℕ) : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_lt_succ hij
    have hdiv : ((i.val + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) <
        ((j.val + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) := div_lt_div_of_pos_right hlt hKpos
    nlinarith
  · intro j
    have hKpos : (0 : ℝ) < (K + 1 : ℕ) := by positivity
    have hj_pos : (0 : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by positivity
    have hj_lt : ((j.val + 1 : ℕ) : ℝ) < ((K + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_lt_succ j.isLt
    have h0 : 0 < ((j.val + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) := div_pos hj_pos hKpos
    have h1 : ((j.val + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) < 1 := (div_lt_one hKpos).mpr hj_lt
    exact ⟨by nlinarith, by nlinarith⟩

/-- Left boundary exterior index `a - 1` when `1 ≤ a` and `a + K < N`. -/
def blockLeftIdx {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) : BlockExt N a K :=
  ⟨⟨a - 1, by omega⟩, Or.inl (by dsimp; omega)⟩

/-- Definitional expansion of `ProbabilityTheory.blockLeftIdx`. -/
theorem blockLeftIdx_def {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) :
    blockLeftIdx ha hN = ⟨⟨a - 1, by omega⟩, Or.inl (by dsimp; omega)⟩ := (rfl)

/-- Right boundary exterior index `a + K` when `a + K < N`. -/
def blockRightIdx {N a K : ℕ} (hN : a + K < N) : BlockExt N a K :=
  ⟨⟨a + K, hN⟩, Or.inr le_rfl⟩

/-- Definitional expansion of `ProbabilityTheory.blockRightIdx`. -/
theorem blockRightIdx_def {N a K : ℕ} (hN : a + K < N) :
    blockRightIdx hN = ⟨⟨a + K, hN⟩, Or.inr le_rfl⟩ := (rfl)

/-- Exact characterization of `dysonWeylChamber N` in block-split coordinates. -/
theorem blockMerge_mem_dysonWeylChamber_iff {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (u : Fin K → ℝ) (y : BlockExt N a K → ℝ) :
    blockMerge (le_of_lt hN) u y ∈ dysonWeylChamber N ↔
      y ∈ extWeylChamber N a K ∧
        u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) := by
  rw [mem_dysonWeylChamber_iff, extWeylChamber_def, blockChamber_def]
  constructor
  · intro hst
    refine ⟨fun p q hpq ↦ ?_, fun i j hij ↦ ?_, fun j ↦ ⟨?_, ?_⟩⟩
    · simpa [blockMerge_ext] using hst hpq
    · have hlt : blockIdx (le_of_lt hN) i < blockIdx (le_of_lt hN) j := by
        rw [Fin.lt_def, blockIdx_def, blockIdx_def]; dsimp; omega
      simpa [blockMerge_blockIdx] using hst hlt
    · have hlt : (blockLeftIdx ha hN).1 < blockIdx (le_of_lt hN) j := by
        rw [Fin.lt_def, blockLeftIdx_def, blockIdx_def]; dsimp; omega
      simpa [blockMerge_ext, blockMerge_blockIdx] using hst hlt
    · have hlt : blockIdx (le_of_lt hN) j < (blockRightIdx hN).1 := by
        rw [Fin.lt_def, blockIdx_def, blockRightIdx_def]; dsimp; omega
      simpa [blockMerge_ext, blockMerge_blockIdx] using hst hlt
  · rintro ⟨hy, hu_mono, hu_bnd⟩ p q hpq
    rw [blockMerge_def, blockMerge_def]
    split_ifs with hp hq
    · exact hu_mono (by rw [Fin.lt_def]; dsimp; omega)
    · have hqR : a + K ≤ q.val := by omega
      have hle : y (blockRightIdx hN) ≤ y ⟨q, by omega⟩ := by
        rcases eq_or_lt_of_le hqR with heq | hlt
        · have : blockRightIdx hN = ⟨q, by omega⟩ := by
            ext; rw [blockRightIdx_def]; exact heq
          rw [this]
        · exact (hy (blockRightIdx hN) ⟨q, by omega⟩ (by
            rw [Fin.lt_def, blockRightIdx_def]; exact hlt)).le
      exact lt_of_lt_of_le (hu_bnd ⟨p.val - a, by omega⟩).2 hle
    · have hpL : p.val ≤ a - 1 := by omega
      have hle : y ⟨p, by omega⟩ ≤ y (blockLeftIdx ha hN) := by
        rcases eq_or_lt_of_le hpL with heq | hlt
        · have : (⟨p, by omega⟩ : BlockExt N a K) = blockLeftIdx ha hN := by
            ext; rw [blockLeftIdx_def]; exact heq
          rw [this]
        · exact (hy ⟨p, by omega⟩ (blockLeftIdx ha hN) (by
            rw [Fin.lt_def, blockLeftIdx_def]; exact hlt)).le
      exact lt_of_le_of_lt hle (hu_bnd ⟨q.val - a, by omega⟩).1
    · exact hy ⟨p, by omega⟩ ⟨q, by omega⟩ hpq

/-! ### 2. Conditional block Gibbs measure `σ_y` and exact disintegration -/

/-- Conditional block log-gas potential `V_y(u)` for fixed exterior coordinates `y`. -/
def condBlockPotential {N a K : ℕ} (_h : a + K ≤ N) (y : BlockExt N a K → ℝ)
    (u : Fin K → ℝ) : ℝ :=
  (N : ℝ) / 4 * (∑ j : Fin K, (u j) ^ 2) -
    (∑ p : {ij : Fin K × Fin K // ij.1 < ij.2}, Real.log (u p.1.2 - u p.1.1)) -
    ∑ j : Fin K, ∑ r : BlockExt N a K,
      Real.log (if r.1.val < a then u j - y r else y r - u j)

/-- Definitional expansion of `ProbabilityTheory.condBlockPotential`. -/
theorem condBlockPotential_def {N a K : ℕ} (h : a + K ≤ N) (y : BlockExt N a K → ℝ)
    (u : Fin K → ℝ) :
    condBlockPotential h y u =
      (N : ℝ) / 4 * (∑ j : Fin K, (u j) ^ 2) -
        (∑ p : {ij : Fin K × Fin K // ij.1 < ij.2}, Real.log (u p.1.2 - u p.1.1)) -
        ∑ j : Fin K, ∑ r : BlockExt N a K,
          Real.log (if r.1.val < a then u j - y r else y r - u j) := (rfl)

/-- Unnormalized conditional block Gibbs weight on `blockChamber K (y_L) (y_R)`. -/
def condBlockWeight {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (y : BlockExt N a K → ℝ) (u : Fin K → ℝ) : ℝ≥0∞ :=
  (blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))).indicator
    (fun v ↦ ENNReal.ofReal (Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (v j) ^ 2) *
      (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (v p.1.2 - v p.1.1)) *
      ∏ j : Fin K, ∏ r : BlockExt N a K,
        (if r.1.val < a then v j - y r else y r - v j))) u

/-- Definitional expansion of `ProbabilityTheory.condBlockWeight`. -/
theorem condBlockWeight_def {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (y : BlockExt N a K → ℝ) (u : Fin K → ℝ) :
    condBlockWeight ha hN y u =
      (blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))).indicator
        (fun v ↦ ENNReal.ofReal (Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (v j) ^ 2) *
          (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (v p.1.2 - v p.1.1)) *
          ∏ j : Fin K, ∏ r : BlockExt N a K,
            (if r.1.val < a then v j - y r else y r - v j))) u := (rfl)

/-- Outside `blockChamber`, `condBlockWeight` vanishes. -/
@[simp] theorem condBlockWeight_of_not_mem {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} {u : Fin K → ℝ}
    (hu : u ∉ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) :
    condBlockWeight ha hN y u = 0 := by
  rw [condBlockWeight_def, Set.indicator_of_notMem hu]

private lemma condBlock_gap_pos {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {u : Fin K → ℝ}
    (hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)))
    (j : Fin K) (r : BlockExt N a K) :
    0 < (if r.1.val < a then u j - y r else y r - u j) := by
  rw [extWeylChamber_def] at hy
  rw [blockChamber_def] at hu
  split_ifs with hr
  · have hle : y r ≤ y (blockLeftIdx ha hN) := by
      rcases eq_or_lt_of_le (show r.1.val ≤ a - 1 by omega) with heq | hlt
      · have : r = blockLeftIdx ha hN := by ext; rw [blockLeftIdx_def]; exact heq
        rw [this]
      · exact (hy r (blockLeftIdx ha hN) (by rw [Fin.lt_def, blockLeftIdx_def]; exact hlt)).le
    linarith [(hu.2 j).1]
  · have hge : a + K ≤ r.1.val := r.2.resolve_left hr
    have hle : y (blockRightIdx hN) ≤ y r := by
      rcases eq_or_lt_of_le hge with heq | hlt
      · have : blockRightIdx hN = r := by ext; rw [blockRightIdx_def]; exact heq
        rw [this]
      · exact (hy (blockRightIdx hN) r (by rw [Fin.lt_def, blockRightIdx_def]; exact hlt)).le
    linarith [(hu.2 j).2]

/-- On `blockChamber`, `condBlockWeight ha hN y u` equals `exp (-condBlockPotential)`. -/
theorem condBlockWeight_eq_exp_neg_potential {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {u : Fin K → ℝ}
    (hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) :
    condBlockWeight ha hN y u =
      ENNReal.ofReal (Real.exp (-condBlockPotential (le_of_lt hN) y u)) := by
  rw [condBlockWeight_def, condBlockPotential_def, Set.indicator_of_mem hu]
  congr 1
  have hsub : -((N : ℝ) / 4 * (∑ j : Fin K, (u j) ^ 2) -
      (∑ p : {ij : Fin K × Fin K // ij.1 < ij.2}, Real.log (u p.1.2 - u p.1.1)) -
      ∑ j : Fin K, ∑ r : BlockExt N a K,
        Real.log (if r.1.val < a then u j - y r else y r - u j)) =
      (-(N : ℝ) / 4 * ∑ j : Fin K, (u j) ^ 2) +
        (∑ p : {ij : Fin K × Fin K // ij.1 < ij.2}, Real.log (u p.1.2 - u p.1.1)) +
        ∑ j : Fin K, ∑ r : BlockExt N a K,
          Real.log (if r.1.val < a then u j - y r else y r - u j) := by ring
  rw [hsub, Real.exp_add, Real.exp_add, Real.exp_sum, Real.exp_sum]
  congr 1
  · congr 1
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    exact (Real.exp_log (sub_pos.mpr (hu.1 p.2))).symm
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    exact (Real.exp_log (condBlock_gap_pos ha hN hy hu j r)).symm

/-- Unnormalized exterior weight `extBlockWeight` carrying the `y`-only factors of
`goeWeylWeight`. -/
def extBlockWeight (N a K : ℕ) (y : BlockExt N a K → ℝ) : ℝ≥0∞ :=
  (extWeylChamber N a K).indicator
    (fun z ↦ ENNReal.ofReal (Real.exp (-(N : ℝ) / 4 * ∑ r : BlockExt N a K, (z r) ^ 2) *
      ∏ p : {rs : BlockExt N a K × BlockExt N a K // rs.1.1 < rs.2.1}, (z p.1.2 - z p.1.1))) y

/-- Definitional expansion of `ProbabilityTheory.extBlockWeight`. -/
theorem extBlockWeight_def (N a K : ℕ) (y : BlockExt N a K → ℝ) :
    extBlockWeight N a K y =
      (extWeylChamber N a K).indicator
        (fun z ↦ ENNReal.ofReal (Real.exp (-(N : ℝ) / 4 * ∑ r : BlockExt N a K, (z r) ^ 2) *
          ∏ p : {rs : BlockExt N a K × BlockExt N a K // rs.1.1 < rs.2.1},
            (z p.1.2 - z p.1.1))) y := (rfl)

private def upperPairEquivBlock {N a K : ℕ} (h : a + K ≤ N) :
    {pq : Fin N × Fin N // pq.1 < pq.2} ≃
      ({ij : Fin K × Fin K // ij.1 < ij.2} ⊕ (Fin K × BlockExt N a K)) ⊕
        {rs : BlockExt N a K × BlockExt N a K // rs.1.1 < rs.2.1} where
  toFun pq :=
    if hp : a ≤ pq.1.1.val ∧ pq.1.1.val < a + K then
      if hq : a ≤ pq.1.2.val ∧ pq.1.2.val < a + K then
        Sum.inl (Sum.inl ⟨(⟨pq.1.1.val - a, by omega⟩, ⟨pq.1.2.val - a, by omega⟩),
          by rw [Fin.lt_def]; dsimp; have := Fin.lt_def.mp pq.2; omega⟩)
      else
        Sum.inl (Sum.inr (⟨pq.1.1.val - a, by omega⟩, ⟨pq.1.2, by omega⟩))
    else
      if hq : a ≤ pq.1.2.val ∧ pq.1.2.val < a + K then
        Sum.inl (Sum.inr (⟨pq.1.2.val - a, by omega⟩, ⟨pq.1.1, by omega⟩))
      else
        Sum.inr ⟨(⟨pq.1.1, by omega⟩, ⟨pq.1.2, by omega⟩), pq.2⟩
  invFun s :=
    match s with
    | Sum.inl (Sum.inl ij) =>
      ⟨(blockIdx h ij.1.1, blockIdx h ij.1.2), by
        rw [Fin.lt_def, blockIdx_def, blockIdx_def]; dsimp; have := Fin.lt_def.mp ij.2; omega⟩
    | Sum.inl (Sum.inr ⟨j, r⟩) =>
      if hr : r.1.val < a then
        ⟨(r.1, blockIdx h j), by rw [Fin.lt_def, blockIdx_def]; dsimp; omega⟩
      else
        ⟨(blockIdx h j, r.1), by
          rw [Fin.lt_def, blockIdx_def]; dsimp; rcases r.2 with h1 | h2
          · exact absurd h1 hr
          · omega⟩
    | Sum.inr rs => ⟨(rs.1.1.1, rs.1.2.1), rs.2⟩
  left_inv pq := by
    have hlt := Fin.lt_def.mp pq.2
    dsimp only
    by_cases hp : a ≤ pq.1.1.val ∧ pq.1.1.val < a + K
    · by_cases hq : a ≤ pq.1.2.val ∧ pq.1.2.val < a + K
      · simp only [hp, hq, and_self, ↓reduceDIte]
        apply Subtype.ext; apply Prod.ext <;> (dsimp; rw [blockIdx_def]; ext; dsimp; omega)
      · have hnot : ¬(pq.1.2.val < a) := by omega
        simp only [hp, hq, hnot, and_self, ↓reduceDIte]
        apply Subtype.ext; apply Prod.ext
        · dsimp; rw [blockIdx_def]; ext; dsimp; omega
        · rfl
    · by_cases hq : a ≤ pq.1.2.val ∧ pq.1.2.val < a + K
      · have hlt_a : pq.1.1.val < a := by omega
        simp only [hp, hq, hlt_a, and_self, ↓reduceDIte]
        apply Subtype.ext; apply Prod.ext
        · rfl
        · dsimp; rw [blockIdx_def]; ext; dsimp; omega
      · simp only [hp, hq, ↓reduceDIte]
  right_inv s := by
    rcases s with (ij | ⟨j, r⟩) | rs
    · simp only [blockIdx_def]
      have h1 : a ≤ a + ij.1.1.val ∧ a + ij.1.1.val < a + K :=
        ⟨Nat.le_add_right _ _, by omega⟩
      have h2 : a ≤ a + ij.1.2.val ∧ a + ij.1.2.val < a + K :=
        ⟨Nat.le_add_right _ _, by omega⟩
      simp only [h1, h2, and_self, ↓reduceDIte]
      congr 1; congr 1; apply Subtype.ext; apply Prod.ext <;> (ext; dsimp; omega)
    · dsimp only
      by_cases hr : r.1.val < a
      · have h1 : ¬(a ≤ r.1.val ∧ r.1.val < a + K) := by omega
        have h2 : a ≤ (blockIdx h j).val ∧ (blockIdx h j).val < a + K := by
          rw [blockIdx_def]; dsimp; omega
        simp only [hr, h1, h2, and_self, ↓reduceDIte]
        congr 1; congr 1; apply Prod.ext
        · ext; dsimp; rw [blockIdx_def]; dsimp; omega
        · rfl
      · have h1 : a ≤ (blockIdx h j).val ∧ (blockIdx h j).val < a + K := by
          rw [blockIdx_def]; dsimp; omega
        have h2 : ¬(a ≤ r.1.val ∧ r.1.val < a + K) := by
          have := r.2.resolve_left hr; omega
        simp only [hr, h1, h2, and_self, ↓reduceDIte]
        congr 1; congr 1; apply Prod.ext
        · ext; dsimp; rw [blockIdx_def]; dsimp; omega
        · rfl
    · dsimp only
      have h1 : ¬(a ≤ rs.1.1.1.val ∧ rs.1.1.1.val < a + K) := by
        rcases rs.1.1.2 with ha' | hb' <;> omega
      have h2 : ¬(a ≤ rs.1.2.1.val ∧ rs.1.2.1.val < a + K) := by
        rcases rs.1.2.2 with ha' | hb' <;> omega
      simp only [h1, h2, ↓reduceDIte]

/-- Exact factorization of `goeWeylWeight N (blockMerge h u y)` into conditional block weight
times exterior weight. -/
theorem goeWeylWeight_blockMerge {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (u : Fin K → ℝ) (y : BlockExt N a K → ℝ) :
    goeWeylWeight N (blockMerge (le_of_lt hN) u y) =
      condBlockWeight ha hN y u * extBlockWeight N a K y := by
  by_cases hmem : blockMerge (le_of_lt hN) u y ∈ dysonWeylChamber N
  · obtain ⟨hy, hu⟩ := (blockMerge_mem_dysonWeylChamber_iff ha hN u y).mp hmem
    rw [goeWeylWeight_def, condBlockWeight_def, extBlockWeight_def,
      Set.indicator_of_mem hmem, Set.indicator_of_mem hu, Set.indicator_of_mem hy]
    set x := blockMerge (le_of_lt hN) u y
    have hsum_sq : ∑ k : Fin N, (x k) ^ 2 =
        (∑ j : Fin K, (u j) ^ 2) + ∑ r : BlockExt N a K, (y r) ^ 2 := by
      rw [Fintype.sum_equiv (finEquivBlockSum (le_of_lt hN)) _
        (fun α ↦ Sum.elim (fun j ↦ (u j) ^ 2) (fun r ↦ (y r) ^ 2) α)
        (fun k ↦ by
          dsimp only [finEquivBlockSum, Equiv.coe_fn_mk, x]
          rw [blockMerge_def]
          split_ifs <;> rfl)]
      exact Fintype.sum_sum_type _
    have hprod : ∏ p : {pq : Fin N × Fin N // pq.1 < pq.2}, (x p.1.2 - x p.1.1) =
        ((∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1)) *
          (∏ j : Fin K, ∏ r : BlockExt N a K,
            (if r.1.val < a then u j - y r else y r - u j))) *
        ∏ p : {rs : BlockExt N a K × BlockExt N a K // rs.1.1 < rs.2.1},
          (y p.1.2 - y p.1.1) := by
      rw [Fintype.prod_equiv (upperPairEquivBlock (le_of_lt hN)) _
        (fun α ↦ match α with
          | Sum.inl (Sum.inl ij) => u ij.1.2 - u ij.1.1
          | Sum.inl (Sum.inr ⟨j, r⟩) => if r.1.val < a then u j - y r else y r - u j
          | Sum.inr rs => y rs.1.2 - y rs.1.1)
        (fun pq ↦ by
          have hlt := Fin.lt_def.mp pq.2
          dsimp only [upperPairEquivBlock, Equiv.coe_fn_mk, x]
          rw [blockMerge_def, blockMerge_def]
          by_cases hp : a ≤ pq.1.1.val ∧ pq.1.1.val < a + K
          · by_cases hq : a ≤ pq.1.2.val ∧ pq.1.2.val < a + K
            · simp only [hp, hq, and_self, ↓reduceDIte]
            · have hnot : ¬(pq.1.2.val < a) := by omega
              simp only [hp, hq, hnot, and_self, ↓reduceDIte, ↓reduceIte]
          · by_cases hq : a ≤ pq.1.2.val ∧ pq.1.2.val < a + K
            · have hlt_a : pq.1.1.val < a := by omega
              simp only [hp, hq, hlt_a, and_self, ↓reduceDIte, ↓reduceIte]
            · simp only [hp, hq, ↓reduceDIte])]
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type]
    have hnn1 : 0 ≤ Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (u j) ^ 2) *
        (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (u p.1.2 - u p.1.1)) *
        ∏ j : Fin K, ∏ r : BlockExt N a K, (if r.1.val < a then u j - y r else y r - u j) := by
      refine mul_nonneg (mul_nonneg (Real.exp_pos _).le ?_) ?_
      · exact Finset.prod_nonneg fun p _ ↦ sub_nonneg.mpr (hu.1 p.2).le
      · exact Finset.prod_nonneg fun j _ ↦ Finset.prod_nonneg fun r _ ↦
          (condBlock_gap_pos ha hN hy hu j r).le
    rw [← ENNReal.ofReal_mul hnn1]
    congr 1
    rw [hsum_sq, mul_add, Real.exp_add, hprod]
    ring
  · rw [goeWeylWeight_of_not_mem hmem]
    have hnot : ¬(y ∈ extWeylChamber N a K ∧
        u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))) :=
      fun h ↦ hmem ((blockMerge_mem_dysonWeylChamber_iff ha hN u y).mpr h)
    by_cases hy : y ∈ extWeylChamber N a K
    · have hu : u ∉ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)) :=
        fun h ↦ hnot ⟨hy, h⟩
      rw [condBlockWeight_of_not_mem ha hN hu, zero_mul]
    · rw [extBlockWeight_def, Set.indicator_of_notMem hy, mul_zero]

/-- Conditional block partition function `Z_y = ∫_{blockChamber} condBlockWeight y u du`. -/
def condBlockZ {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (y : BlockExt N a K → ℝ) : ℝ≥0∞ :=
  ∫⁻ u in blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)),
    condBlockWeight ha hN y u ∂volume

/-- Definitional expansion of `ProbabilityTheory.condBlockZ`. -/
theorem condBlockZ_def {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) (y : BlockExt N a K → ℝ) :
    condBlockZ ha hN y =
      ∫⁻ u in blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)),
        condBlockWeight ha hN y u ∂volume := (rfl)

/-- For every `y ∈ extWeylChamber N a K`, `0 < condBlockZ ha hN y < ⊤`. -/
theorem condBlockZ_pos_and_ne_top {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) :
    0 < condBlockZ ha hN y ∧ condBlockZ ha hN y ≠ ⊤ := by
  set yL := y (blockLeftIdx ha hN)
  set yR := y (blockRightIdx hN)
  have hLR : yL < yR := hy (blockLeftIdx ha hN) (blockRightIdx hN) (by
    rw [Fin.lt_def, blockLeftIdx_def, blockRightIdx_def]; dsimp; omega)
  set F : (Fin K → ℝ) → ℝ := fun v ↦
    Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (v j) ^ 2) *
      (∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (v p.1.2 - v p.1.1)) *
      ∏ j : Fin K, ∏ r : BlockExt N a K, (if r.1.val < a then v j - y r else y r - v j)
  have hF_cont : Continuous F := by
    have h1 : Continuous (fun v : Fin K → ℝ ↦
        Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (v j) ^ 2)) :=
      Real.continuous_exp.comp
        (continuous_const.mul (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).pow 2))
    have h2 : Continuous (fun v : Fin K → ℝ ↦
        ∏ p : {ij : Fin K × Fin K // ij.1 < ij.2}, (v p.1.2 - v p.1.1)) :=
      continuous_finsetProd _ fun p _ ↦ (continuous_apply p.1.2).sub (continuous_apply p.1.1)
    have h3 : Continuous (fun v : Fin K → ℝ ↦
        ∏ j : Fin K, ∏ r : BlockExt N a K, (if r.1.val < a then v j - y r else y r - v j)) :=
      continuous_finsetProd _ fun j _ ↦ continuous_finsetProd _ fun r _ ↦ by
        split_ifs
        · exact (continuous_apply j).sub continuous_const
        · exact continuous_const.sub (continuous_apply j)
    exact (h1.mul h2).mul h3
  have hF_pos : ∀ u ∈ blockChamber K yL yR, 0 < F u := fun u hu ↦ by
    refine mul_pos (mul_pos (Real.exp_pos _) ?_) ?_
    · exact Finset.prod_pos fun p _ ↦ sub_pos.mpr (hu.1 p.2)
    · exact Finset.prod_pos fun j _ ↦ Finset.prod_pos fun r _ ↦
        condBlock_gap_pos ha hN hy hu j r
  rw [condBlockZ_def]
  have hcongr : ∫⁻ u in blockChamber K yL yR, condBlockWeight ha hN y u ∂volume =
      ∫⁻ u in blockChamber K yL yR, ENNReal.ofReal (F u) ∂volume := by
    refine setLIntegral_congr_fun (isOpen_blockChamber K yL yR).measurableSet fun u hu ↦ ?_
    rw [condBlockWeight_def, Set.indicator_of_mem hu]
  rw [hcongr]
  constructor
  · obtain ⟨u₀, hu₀⟩ := nonempty_blockChamber K hLR
    set ε : ℝ := F u₀ / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith [hF_pos u₀ hu₀]
    let U : Set (Fin K → ℝ) := blockChamber K yL yR ∩ {u | ε < F u}
    have hU_open : IsOpen U :=
      (isOpen_blockChamber K yL yR).inter (isOpen_lt continuous_const hF_cont)
    have hU_pos : 0 < volume U :=
      hU_open.measure_pos _ ⟨u₀, hu₀, by change ε < F u₀; dsimp only [ε]; linarith [hF_pos u₀ hu₀]⟩
    have hle : ENNReal.ofReal ε * volume U ≤
        ∫⁻ u in blockChamber K yL yR, ENNReal.ofReal (F u) ∂volume := by
      calc ENNReal.ofReal ε * volume U
          = ∫⁻ _u in U, ENNReal.ofReal ε ∂volume := by rw [setLIntegral_const]
        _ ≤ ∫⁻ u in U, ENNReal.ofReal (F u) ∂volume :=
            setLIntegral_mono' hU_open.measurableSet fun u hu ↦ ENNReal.ofReal_le_ofReal hu.2.le
        _ ≤ ∫⁻ u in blockChamber K yL yR, ENNReal.ofReal (F u) ∂volume :=
            lintegral_mono_set Set.inter_subset_left
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hε_pos).ne' hU_pos.ne') hle
  · let B : Set (Fin K → ℝ) := Set.univ.pi fun _ ↦ Set.Icc yL yR
    have hsub : blockChamber K yL yR ⊆ B := fun u hu j _ ↦ ⟨(hu.2 j).1.le, (hu.2 j).2.le⟩
    have hB_cpt : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
    obtain ⟨M, hM⟩ := hB_cpt.exists_bound_of_continuousOn hF_cont.continuousOn
    have hle : ∫⁻ u in blockChamber K yL yR, ENNReal.ofReal (F u) ∂volume ≤
        ENNReal.ofReal (max M 0) * volume B := by
      calc ∫⁻ u in blockChamber K yL yR, ENNReal.ofReal (F u) ∂volume
          ≤ ∫⁻ u in B, ENNReal.ofReal (F u) ∂volume := lintegral_mono_set hsub
        _ ≤ ∫⁻ _u in B, ENNReal.ofReal (max M 0) ∂volume :=
            setLIntegral_mono' hB_cpt.measurableSet fun u hu ↦
              ENNReal.ofReal_le_ofReal
                ((le_abs_self (F u)).trans ((hM u hu).trans (le_max_left _ _)))
        _ = ENNReal.ofReal (max M 0) * volume B := by rw [setLIntegral_const]
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_cpt.measure_lt_top.ne) hle

/-- Conditional block Gibbs probability measure `σ_y` on `Fin K → ℝ` for fixed exterior
configuration `y`. -/
def goeCondBlockMeasure {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (y : BlockExt N a K → ℝ) : Measure (Fin K → ℝ) :=
  (condBlockZ ha hN y)⁻¹ •
    Measure.withDensity
      (volume.restrict (blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))))
      (condBlockWeight ha hN y)

/-- Definitional expansion of `ProbabilityTheory.goeCondBlockMeasure`. -/
theorem goeCondBlockMeasure_def {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    (y : BlockExt N a K → ℝ) :
    goeCondBlockMeasure ha hN y =
      (condBlockZ ha hN y)⁻¹ •
        Measure.withDensity
          (volume.restrict (blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))))
          (condBlockWeight ha hN y) := (rfl)

/-- `goeCondBlockMeasure ha hN y` is a probability measure for every `y ∈ extWeylChamber`. -/
theorem isProbabilityMeasure_goeCondBlockMeasure {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K) :
    IsProbabilityMeasure (goeCondBlockMeasure ha hN y) := by
  obtain ⟨hZ_pos, hZ_ne⟩ := condBlockZ_pos_and_ne_top ha hN hy
  refine ⟨?_⟩
  rw [goeCondBlockMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← condBlockZ_def,
    ENNReal.inv_mul_cancel hZ_pos.ne' hZ_ne]

/-- Marginal law of the exterior coordinates `y : BlockExt N a K → ℝ` under `GOE(N)`. -/
def goeExtMarginal (N a K : ℕ) : Measure (BlockExt N a K → ℝ) :=
  (goeEigenvalueMeasure N).map (fun x (r : BlockExt N a K) ↦ x r.1)

/-- Definitional expansion of `ProbabilityTheory.goeExtMarginal`. -/
theorem goeExtMarginal_def (N a K : ℕ) :
    goeExtMarginal N a K =
      (goeEigenvalueMeasure N).map (fun x (r : BlockExt N a K) ↦ x r.1) := (rfl)

/-- `goeExtMarginal N a K` is a probability measure for `1 ≤ N`. -/
theorem isProbabilityMeasure_goeExtMarginal {N a K : ℕ} (hN : 1 ≤ N) :
    IsProbabilityMeasure (goeExtMarginal N a K) := by
  have _ : IsProbabilityMeasure (goeEigenvalueMeasure N) :=
    isProbabilityMeasure_goeEigenvalueMeasure hN
  rw [goeExtMarginal_def]
  have hmeas : Measurable (fun x : Fin N → ℝ ↦ fun r : BlockExt N a K ↦ x r.1) :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1
  exact (Measure.isProbabilityMeasure_map_iff (μ := goeEigenvalueMeasure N)
    hmeas.aemeasurable).mpr inferInstance

private lemma measurable_condBlockWeight_uncurry {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) :
    Measurable (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦
      condBlockWeight ha hN p.2 p.1) := by
  set S : Set ((Fin K → ℝ) × (BlockExt N a K → ℝ)) :=
    {p | p.1 ∈ blockChamber K (p.2 (blockLeftIdx ha hN)) (p.2 (blockRightIdx hN))}
  have hS_open : IsOpen S := by
    have heq : S = (Prod.fst ⁻¹' dysonWeylChamber K) ∩
        (⋂ j : Fin K, {p : (Fin K → ℝ) × (BlockExt N a K → ℝ) |
          p.2 (blockLeftIdx ha hN) < p.1 j}) ∩
        (⋂ j : Fin K, {p : (Fin K → ℝ) × (BlockExt N a K → ℝ) |
          p.1 j < p.2 (blockRightIdx hN)}) := by
      ext ⟨u, y⟩
      change (StrictMono u ∧ ∀ j : Fin K,
        y (blockLeftIdx ha hN) < u j ∧ u j < y (blockRightIdx hN)) ↔ _
      simp only [Set.mem_inter_iff, Set.mem_preimage, mem_dysonWeylChamber_iff, Set.mem_iInter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun j ↦ (h2 j).1⟩, fun j ↦ (h2 j).2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, fun j ↦ ⟨h2 j, h3 j⟩⟩
    rw [heq]
    refine (((isOpen_dysonWeylChamber K).preimage continuous_fst).inter
      (isOpen_iInter_of_finite fun j ↦ isOpen_lt
        ((continuous_apply (blockLeftIdx ha hN)).comp continuous_snd)
        ((continuous_apply j).comp continuous_fst))).inter
      (isOpen_iInter_of_finite fun j ↦ isOpen_lt
        ((continuous_apply j).comp continuous_fst)
        ((continuous_apply (blockRightIdx hN)).comp continuous_snd))
  have heq :
      (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦ condBlockWeight ha hN p.2 p.1) =
      S.indicator (fun p ↦ ENNReal.ofReal
        (Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (p.1 j) ^ 2) *
          (∏ q : {ij : Fin K × Fin K // ij.1 < ij.2}, (p.1 q.1.2 - p.1 q.1.1)) *
          ∏ j : Fin K, ∏ r : BlockExt N a K,
            (if r.1.val < a then p.1 j - p.2 r else p.2 r - p.1 j))) := by
    funext ⟨u, y⟩
    rw [condBlockWeight_def]
    by_cases h : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show (u, y) ∈ S from h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show (u, y) ∉ S from h)]
  rw [heq]
  refine Measurable.indicator (ENNReal.continuous_ofReal.measurable.comp ?_) hS_open.measurableSet
  have h1 : Continuous (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦
      Real.exp (-(N : ℝ) / 4 * ∑ j : Fin K, (p.1 j) ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun j _ ↦ ((continuous_apply j).comp continuous_fst).pow 2))
  have h2 : Continuous (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦
      ∏ q : {ij : Fin K × Fin K // ij.1 < ij.2}, (p.1 q.1.2 - p.1 q.1.1)) :=
    continuous_finsetProd _ fun q _ ↦
      ((continuous_apply q.1.2).comp continuous_fst).sub
        ((continuous_apply q.1.1).comp continuous_fst)
  have h3 : Continuous (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦
      ∏ j : Fin K, ∏ r : BlockExt N a K,
        (if r.1.val < a then p.1 j - p.2 r else p.2 r - p.1 j)) :=
    continuous_finsetProd _ fun j _ ↦ continuous_finsetProd _ fun r _ ↦ by
      split_ifs
      · exact ((continuous_apply j).comp continuous_fst).sub
          ((continuous_apply r).comp continuous_snd)
      · exact ((continuous_apply r).comp continuous_snd).sub
          ((continuous_apply j).comp continuous_fst)
  exact ((h1.mul h2).mul h3).measurable

private lemma measurable_extBlockWeight (N a K : ℕ) : Measurable (extBlockWeight N a K) := by
  have heq : extBlockWeight N a K = (extWeylChamber N a K).indicator
      (fun z ↦ ENNReal.ofReal (Real.exp (-(N : ℝ) / 4 * ∑ r : BlockExt N a K, (z r) ^ 2) *
        ∏ p : {rs : BlockExt N a K × BlockExt N a K // rs.1.1 < rs.2.1}, (z p.1.2 - z p.1.1))) :=
    funext fun y ↦ extBlockWeight_def N a K y
  rw [heq]
  refine Measurable.indicator (ENNReal.continuous_ofReal.measurable.comp ?_)
    (isOpen_extWeylChamber N a K).measurableSet
  have h1 : Continuous (fun z : BlockExt N a K → ℝ ↦
      Real.exp (-(N : ℝ) / 4 * ∑ r : BlockExt N a K, (z r) ^ 2)) :=
    Real.continuous_exp.comp
      (continuous_const.mul (continuous_finsetSum _ fun r _ ↦ (continuous_apply r).pow 2))
  have h2 : Continuous (fun z : BlockExt N a K → ℝ ↦
      ∏ p : {rs : BlockExt N a K × BlockExt N a K // rs.1.1 < rs.2.1}, (z p.1.2 - z p.1.1)) :=
    continuous_finsetProd _ fun p _ ↦ (continuous_apply p.1.2).sub (continuous_apply p.1.1)
  exact (h1.mul h2).measurable

/-- Exact density of `goeExtMarginal N a K` with respect to Lebesgue measure on
`BlockExt N a K → ℝ`. -/
theorem goeExtMarginal_eq_withDensity {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) :
    goeExtMarginal N a K =
      volume.withDensity (fun y ↦
        (goePartitionFn N)⁻¹ * (extBlockWeight N a K y * condBlockZ ha hN y)) := by
  have hZ_eq : ∀ y : BlockExt N a K → ℝ,
      condBlockZ ha hN y = ∫⁻ u, condBlockWeight ha hN y u ∂volume := fun y ↦ by
    rw [condBlockZ_def, ← lintegral_indicator
      (isOpen_blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))).measurableSet]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu, condBlockWeight_of_not_mem ha hN hu]
  have hZ_meas : Measurable (condBlockZ ha hN) := by
    have heq : condBlockZ ha hN = fun y ↦ ∫⁻ u, condBlockWeight ha hN y u ∂volume :=
      funext hZ_eq
    rw [heq]
    exact ((measurable_condBlockWeight_uncurry ha hN).comp measurable_swap).lintegral_prod_right'
  ext s hs
  have hproj_meas : Measurable (fun x : Fin N → ℝ ↦ fun r : BlockExt N a K ↦ x r.1) :=
    measurable_pi_iff.mpr fun r ↦ measurable_pi_apply r.1
  rw [goeExtMarginal_def, Measure.map_apply hproj_meas hs, goeEigenvalueMeasure_def,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, withDensity_apply _ (hproj_meas hs),
    Measure.restrict_restrict (hproj_meas hs),
    withDensity_apply _ hs, ← lintegral_indicator hs, ← lintegral_indicator
      ((hproj_meas hs).inter (isOpen_dysonWeylChamber N).measurableSet)]
  have hind_lhs :
      ((fun x : Fin N → ℝ ↦ fun r : BlockExt N a K ↦ x r.1) ⁻¹' s ∩
          dysonWeylChamber N).indicator (goeWeylWeight N) =
      fun x ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (fun r ↦ x r.1) * goeWeylWeight N x := by
    funext x
    by_cases hx : x ∈ dysonWeylChamber N
    · by_cases hxs : (fun r : BlockExt N a K ↦ x r.1) ∈ s
      · have hmem : x ∈ (fun x : Fin N → ℝ ↦ fun r : BlockExt N a K ↦ x r.1) ⁻¹' s ∩
            dysonWeylChamber N := ⟨hxs, hx⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hxs, one_mul]
      · have hnmem : x ∉ (fun x : Fin N → ℝ ↦ fun r : BlockExt N a K ↦ x r.1) ⁻¹' s ∩
            dysonWeylChamber N := fun h ↦ hxs h.1
        rw [Set.indicator_of_notMem hnmem, Set.indicator_of_notMem hxs, zero_mul]
    · have hnmem : x ∉ (fun x : Fin N → ℝ ↦ fun r : BlockExt N a K ↦ x r.1) ⁻¹' s ∩
          dysonWeylChamber N := fun h ↦ hx h.2
      rw [Set.indicator_of_notMem hnmem, goeWeylWeight_of_not_mem hx, mul_zero]
  rw [hind_lhs]
  have hmp := (measurePreserving_blockSplitEquiv (le_of_lt hN)).symm
  have hF_meas : Measurable (fun x : Fin N → ℝ ↦
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (fun r ↦ x r.1) * goeWeylWeight N x) :=
    ((measurable_const.indicator hs).comp hproj_meas).mul (measurable_goeWeylWeight N)
  rw [← hmp.lintegral_comp hF_meas]
  have hprod_eq : (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦
      s.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (fun r ↦ (blockSplitEquiv (le_of_lt hN)).symm p r.1) *
        goeWeylWeight N ((blockSplitEquiv (le_of_lt hN)).symm p)) =
      fun p ↦ (s.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 * extBlockWeight N a K p.2) *
        condBlockWeight ha hN p.2 p.1 := by
    funext ⟨u, y⟩
    simp only [blockSplitEquiv_symm_apply, blockMerge_ext, goeWeylWeight_blockMerge ha hN u y]
    ring
  have hprod_meas : Measurable (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦
      (s.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 * extBlockWeight N a K p.2) *
        condBlockWeight ha hN p.2 p.1) :=
    (((measurable_const.indicator hs).comp measurable_snd).mul
      ((measurable_extBlockWeight N a K).comp measurable_snd)).mul
      (measurable_condBlockWeight_uncurry ha hN)
  rw [hprod_eq, lintegral_prod_symm _ hprod_meas.aemeasurable]
  have hinner : ∀ y : BlockExt N a K → ℝ,
      ∫⁻ u, (s.indicator (fun _ ↦ (1 : ℝ≥0∞)) y * extBlockWeight N a K y) *
          condBlockWeight ha hN y u ∂volume =
        s.indicator (fun y' ↦ extBlockWeight N a K y' * condBlockZ ha hN y') y := fun y ↦ by
    have hc_meas : Measurable (condBlockWeight ha hN y) :=
      (measurable_condBlockWeight_uncurry ha hN).comp (measurable_id.prodMk measurable_const)
    rw [lintegral_const_mul _ hc_meas, ← hZ_eq y]
    by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, one_mul]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul, zero_mul]
  simp_rw [hinner]
  have hmul_ind_meas : Measurable
      (s.indicator fun y' ↦ extBlockWeight N a K y' * condBlockZ ha hN y') :=
    ((measurable_extBlockWeight N a K).mul hZ_meas).indicator hs
  rw [← lintegral_const_mul _ hmul_ind_meas]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ s
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]

/-- Almost every exterior configuration under `goeExtMarginal N a K` lies in `extWeylChamber`. -/
theorem ae_extWeylChamber_goeExtMarginal {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N) :
    ∀ᵐ y ∂(goeExtMarginal N a K), y ∈ extWeylChamber N a K := by
  rw [ae_iff, show {y | y ∉ extWeylChamber N a K} = (extWeylChamber N a K)ᶜ from rfl,
    goeExtMarginal_eq_withDensity ha hN,
    withDensity_apply _ (isOpen_extWeylChamber N a K).measurableSet.compl]
  have hzero : ∀ y ∈ (extWeylChamber N a K)ᶜ,
      (goePartitionFn N)⁻¹ * (extBlockWeight N a K y * condBlockZ ha hN y) = 0 := fun y hy ↦ by
    rw [extBlockWeight_def, Set.indicator_of_notMem hy, zero_mul, mul_zero]
  rw [setLIntegral_congr_fun (isOpen_extWeylChamber N a K).measurableSet.compl hzero,
    lintegral_zero]

/-- **Exact Tonelli disintegration of `goeEigenvalueMeasure N`** into exterior marginal `y` and
conditional block Gibbs measure `goeCondBlockMeasure ha hN y` (`σ_y`). -/
theorem lintegral_goeEigenvalueMeasure_disintegrate {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {F : (Fin N → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂(goeEigenvalueMeasure N) =
      ∫⁻ y, (∫⁻ u, F (blockMerge (le_of_lt hN) u y) ∂(goeCondBlockMeasure ha hN y))
        ∂(goeExtMarginal N a K) := by
  have hZ_meas : Measurable (condBlockZ ha hN) := by
    have heq : condBlockZ ha hN = fun y ↦ ∫⁻ u, condBlockWeight ha hN y u ∂volume := by
      funext y
      rw [condBlockZ_def, ← lintegral_indicator
        (isOpen_blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))).measurableSet]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu, condBlockWeight_of_not_mem ha hN hu]
    rw [heq]
    exact ((measurable_condBlockWeight_uncurry ha hN).comp measurable_swap).lintegral_prod_right'
  have hF_merge_meas : Measurable (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦
      F (blockMerge (le_of_lt hN) p.1 p.2)) :=
    hF.comp (blockSplitEquiv (le_of_lt hN)).symm.measurable
  have hcond_eq : ∀ y : BlockExt N a K → ℝ,
      ∫⁻ u, F (blockMerge (le_of_lt hN) u y) ∂(goeCondBlockMeasure ha hN y) =
        (condBlockZ ha hN y)⁻¹ *
          ∫⁻ u, condBlockWeight ha hN y u *
            F (blockMerge (le_of_lt hN) u y) ∂volume := fun y ↦ by
    have hc_meas : Measurable (condBlockWeight ha hN y) :=
      (measurable_condBlockWeight_uncurry ha hN).comp (measurable_id.prodMk measurable_const)
    have hFy_meas : Measurable (fun u ↦ F (blockMerge (le_of_lt hN) u y)) :=
      hF_merge_meas.comp (measurable_id.prodMk measurable_const)
    rw [goeCondBlockMeasure_def, lintegral_smul_measure, smul_eq_mul,
      lintegral_withDensity_eq_lintegral_mul _ hc_meas hFy_meas]
    congr 1
    rw [← lintegral_indicator
      (isOpen_blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))).measurableSet]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN))
    · rw [Set.indicator_of_mem hu]; rfl
    · rw [Set.indicator_of_notMem hu, condBlockWeight_of_not_mem ha hN hu, zero_mul]
  have hinner_meas : Measurable (fun y ↦
      ∫⁻ u, F (blockMerge (le_of_lt hN) u y) ∂(goeCondBlockMeasure ha hN y)) := by
    have heq : (fun y ↦
        ∫⁻ u, F (blockMerge (le_of_lt hN) u y) ∂(goeCondBlockMeasure ha hN y)) =
        fun y ↦ (condBlockZ ha hN y)⁻¹ *
          ∫⁻ u, condBlockWeight ha hN y u * F (blockMerge (le_of_lt hN) u y) ∂volume :=
      funext hcond_eq
    rw [heq]
    exact hZ_meas.inv.mul
      ((((measurable_condBlockWeight_uncurry ha hN).mul hF_merge_meas).comp
        measurable_swap).lintegral_prod_right')
  have hdens_meas : Measurable (fun y : BlockExt N a K → ℝ ↦
      (goePartitionFn N)⁻¹ * (extBlockWeight N a K y * condBlockZ ha hN y)) :=
    measurable_const.mul ((measurable_extBlockWeight N a K).mul hZ_meas)
  rw [goeExtMarginal_eq_withDensity ha hN,
    lintegral_withDensity_eq_lintegral_mul _ hdens_meas hinner_meas]
  have hrhs_congr : ∀ y : BlockExt N a K → ℝ,
      (goePartitionFn N)⁻¹ * (extBlockWeight N a K y * condBlockZ ha hN y) *
          (∫⁻ u, F (blockMerge (le_of_lt hN) u y) ∂(goeCondBlockMeasure ha hN y)) =
        (goePartitionFn N)⁻¹ *
          ∫⁻ u, (extBlockWeight N a K y * condBlockWeight ha hN y u) *
            F (blockMerge (le_of_lt hN) u y) ∂volume := fun y ↦ by
    rw [hcond_eq y]
    by_cases hy : y ∈ extWeylChamber N a K
    · obtain ⟨hZp, hZn⟩ := condBlockZ_pos_and_ne_top ha hN hy
      set I := ∫⁻ u, condBlockWeight ha hN y u * F (blockMerge (le_of_lt hN) u y) ∂volume
      have hmul_cancel : (goePartitionFn N)⁻¹ * (extBlockWeight N a K y * condBlockZ ha hN y) *
          ((condBlockZ ha hN y)⁻¹ * I) =
          (goePartitionFn N)⁻¹ * (extBlockWeight N a K y * I) := by
        calc (goePartitionFn N)⁻¹ * (extBlockWeight N a K y * condBlockZ ha hN y) *
              ((condBlockZ ha hN y)⁻¹ * I)
            = (goePartitionFn N)⁻¹ * (extBlockWeight N a K y *
                ((condBlockZ ha hN y * (condBlockZ ha hN y)⁻¹) * I)) := by
              simp only [mul_assoc]
          _ = (goePartitionFn N)⁻¹ * (extBlockWeight N a K y * I) := by
              rw [ENNReal.mul_inv_cancel hZp.ne' hZn, one_mul]
      rw [hmul_cancel]
      congr 1
      have hprod_m : Measurable (fun u ↦
          condBlockWeight ha hN y u * F (blockMerge (le_of_lt hN) u y)) :=
        ((measurable_condBlockWeight_uncurry ha hN).comp
            (measurable_id.prodMk measurable_const)).mul
          (hF_merge_meas.comp (measurable_id.prodMk measurable_const))
      rw [← lintegral_const_mul _ hprod_m]
      refine lintegral_congr fun u ↦ (mul_assoc _ _ _).symm
    · rw [extBlockWeight_def, Set.indicator_of_notMem hy]
      simp only [zero_mul, mul_zero, lintegral_zero]
  simp_rw [Pi.mul_apply, hrhs_congr]
  have hprod_all : Measurable (fun p : (Fin K → ℝ) × (BlockExt N a K → ℝ) ↦
      (extBlockWeight N a K p.2 * condBlockWeight ha hN p.2 p.1) *
        F (blockMerge (le_of_lt hN) p.1 p.2)) :=
    (((measurable_extBlockWeight N a K).comp measurable_snd).mul
      (measurable_condBlockWeight_uncurry ha hN)).mul hF_merge_meas
  have hinner_all_meas : Measurable (fun y : BlockExt N a K → ℝ ↦
      ∫⁻ u, (extBlockWeight N a K y * condBlockWeight ha hN y u) *
        F (blockMerge (le_of_lt hN) u y) ∂volume) :=
    (hprod_all.comp measurable_swap).lintegral_prod_right'
  rw [lintegral_const_mul _ hinner_all_meas, ← lintegral_prod_symm _ hprod_all.aemeasurable]
  rw [goeEigenvalueMeasure_def, lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_goeWeylWeight N) hF]
  congr 1
  rw [← lintegral_indicator (isOpen_dysonWeylChamber N).measurableSet]
  have hind : (dysonWeylChamber N).indicator (goeWeylWeight N * F) = goeWeylWeight N * F := by
    funext x
    by_cases hx : x ∈ dysonWeylChamber N
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Pi.mul_apply, goeWeylWeight_of_not_mem hx, zero_mul]
  rw [hind]
  have hmp := (measurePreserving_blockSplitEquiv (le_of_lt hN)).symm
  rw [← hmp.lintegral_comp ((measurable_goeWeylWeight N).mul hF)]
  refine lintegral_congr fun ⟨u, y⟩ ↦ ?_
  simp only [Pi.mul_apply, blockSplitEquiv_symm_apply, goeWeylWeight_blockMerge ha hN u y]
  ring

/-! ### 3. Strong convexity and Bakry--Émery LSI for `goeCondBlockMeasure` (`σ_y`) -/

/-- Strong convexity of `condBlockPotential` on `blockChamber K (y_L) (y_R)` driven by any finset
`S` of exterior particles within distance `R` of the opposite boundary of the block. -/
theorem isStronglyConvexOn_condBlockPotential {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {S : Finset (BlockExt N a K)} {R : ℝ} (hR : 0 < R)
    (hS : ∀ r ∈ S,
      (r.1.val < a → y (blockRightIdx hN) - y r ≤ R) ∧
      (¬r.1.val < a → y r - y (blockLeftIdx ha hN) ≤ R)) :
    IsStronglyConvexOn
      (blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)))
      (condBlockPotential (le_of_lt hN) y)
      ((N : ℝ) / 2 + (S.card : ℝ) / R ^ 2) := by
  set yL := y (blockLeftIdx ha hN)
  set yR := y (blockRightIdx hN)
  set Ω := blockChamber K yL yR
  have hLR : yL < yR := hy (blockLeftIdx ha hN) (blockRightIdx hN) (by
    rw [Fin.lt_def, blockLeftIdx_def, blockRightIdx_def]; dsimp; omega)
  have hquad : IsStronglyConvexOn Ω
      (fun u : Fin K → ℝ ↦ ((N : ℝ) / 4) * ∑ j : Fin K, (u j - 0) ^ 2)
      (2 * ((N : ℝ) / 4)) :=
    isStronglyConvexOn_sum_sq_sub Ω (0 : Fin K → ℝ)
  have hpair : IsStronglyConvexOn Ω
      (fun u : Fin K → ℝ ↦ ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2},
        (-Real.log (u p.1.2 - u p.1.1)))
      (∑ _p : {ij : Fin K × Fin K // ij.1 < ij.2}, (0 : ℝ)) :=
    isStronglyConvexOn_sum fun p _ ↦
      isStronglyConvexOn_neg_log_sub fun u hu ↦ hu.1 p.2
  have hext : IsStronglyConvexOn Ω
      (fun u : Fin K → ℝ ↦ ∑ r : BlockExt N a K, ∑ j : Fin K,
        (-Real.log (if r.1.val < a then u j - y r else y r - u j)))
      ((S.card : ℝ) / R ^ 2) := by
    let c_r : BlockExt N a K → ℝ := fun r ↦ if r ∈ S then (R ^ 2)⁻¹ else 0
    have hsum_c : ∑ r : BlockExt N a K, c_r r = (S.card : ℝ) / R ^ 2 := by
      simp only [c_r, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        div_eq_mul_inv]
    rw [← hsum_c]
    refine isStronglyConvexOn_sum fun r _ ↦ ?_
    rw [isStronglyConvexOn_def]
    intro u hu v hv θ hθ
    have hcoord (j : Fin K) :
        -Real.log (if r.1.val < a then ((1 - θ) • u + θ • v) j - y r
          else y r - ((1 - θ) • u + θ • v) j) ≤
        (1 - θ) * (-Real.log (if r.1.val < a then u j - y r else y r - u j)) +
          θ * (-Real.log (if r.1.val < a then v j - y r else y r - v j)) -
          (c_r r / 2) * θ * (1 - θ) * (u j - v j) ^ 2 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      split_ifs with hr
      · have hyr_le : y r ≤ yL := by
          rcases eq_or_lt_of_le (show r.1.val ≤ a - 1 by omega) with heq | hlt
          · have : r = blockLeftIdx ha hN := by ext; rw [blockLeftIdx_def]; exact heq
            rw [this]
          · exact (hy r (blockLeftIdx ha hN) (by rw [Fin.lt_def, blockLeftIdx_def]; exact hlt)).le
        have h1 := neg_log_sub_strong_convex_Ioo hyr_le hLR (hu.2 j) (hv.2 j) hθ
        have hle_c : c_r r ≤ ((yR - y r) ^ 2)⁻¹ := by
          dsimp only [c_r]
          split_ifs with hrS
          · exact inv_anti₀ (sq_pos_of_pos (by linarith))
              (sq_le_sq' (by linarith) ((hS r hrS).1 hr))
          · positivity
        have hnn : 0 ≤ θ * (1 - θ) * (u j - v j) ^ 2 :=
          mul_nonneg (mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2)) (sq_nonneg _)
        nlinarith
      · have hge : a + K ≤ r.1.val := r.2.resolve_left hr
        have hyR_le : yR ≤ y r := by
          rcases eq_or_lt_of_le hge with heq | hlt
          · have : blockRightIdx hN = r := by ext; rw [blockRightIdx_def]; exact heq
            rw [← this]
          · exact (hy (blockRightIdx hN) r (by rw [Fin.lt_def, blockRightIdx_def]; exact hlt)).le
        have h1 := neg_log_const_sub_strong_convex_Ioo hLR hyR_le (hu.2 j) (hv.2 j) hθ
        have hle_c : c_r r ≤ ((y r - yL) ^ 2)⁻¹ := by
          dsimp only [c_r]
          split_ifs with hrS
          · exact inv_anti₀ (sq_pos_of_pos (by linarith))
              (sq_le_sq' (by linarith) ((hS r hrS).2 hr))
          · positivity
        have hnn : 0 ≤ θ * (1 - θ) * (u j - v j) ^ 2 :=
          mul_nonneg (mul_nonneg hθ.1 (sub_nonneg.mpr hθ.2)) (sq_nonneg _)
        nlinarith
    calc ∑ j : Fin K, -Real.log (if r.1.val < a then ((1 - θ) • u + θ • v) j - y r
            else y r - ((1 - θ) • u + θ • v) j)
        ≤ ∑ j : Fin K, ((1 - θ) * (-Real.log (if r.1.val < a then u j - y r else y r - u j)) +
            θ * (-Real.log (if r.1.val < a then v j - y r else y r - v j)) -
            (c_r r / 2) * θ * (1 - θ) * (u j - v j) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = (1 - θ) * (∑ j : Fin K, -Real.log (if r.1.val < a then u j - y r else y r - u j)) +
          θ * (∑ j : Fin K, -Real.log (if r.1.val < a then v j - y r else y r - v j)) -
          (c_r r / 2) * θ * (1 - θ) * ∑ j : Fin K, (u j - v j) ^ 2 := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have htot := (hquad.add hpair).add hext
  simp only [Finset.sum_const_zero, add_zero] at htot
  have heq : condBlockPotential (le_of_lt hN) y = fun u : Fin K → ℝ ↦
      ((N : ℝ) / 4) * ∑ j : Fin K, (u j - 0) ^ 2 +
        (∑ p : {ij : Fin K × Fin K // ij.1 < ij.2}, -Real.log (u p.1.2 - u p.1.1)) +
        ∑ r : BlockExt N a K, ∑ j : Fin K,
          -Real.log (if r.1.val < a then u j - y r else y r - u j) := by
    funext u
    rw [condBlockPotential_def, Finset.sum_comm]
    simp only [sub_zero, Finset.sum_neg_distrib]
    ring
  rw [heq]
  exact htot.mono (by ring_nf; exact le_rfl)

private lemma measurable_condBlockPotential {N a K : ℕ} (h : a + K ≤ N)
    (y : BlockExt N a K → ℝ) : Measurable (condBlockPotential h y) := by
  have heq : condBlockPotential h y = fun u : Fin K → ℝ ↦
      (N : ℝ) / 4 * (∑ j : Fin K, (u j) ^ 2) -
        (∑ p : {ij : Fin K × Fin K // ij.1 < ij.2}, Real.log (u p.1.2 - u p.1.1)) -
        ∑ j : Fin K, ∑ r : BlockExt N a K,
          Real.log (if r.1.val < a then u j - y r else y r - u j) :=
    funext fun u ↦ condBlockPotential_def h y u
  rw [heq]
  have h1 : Measurable (fun u : Fin K → ℝ ↦ (N : ℝ) / 4 * ∑ j : Fin K, (u j) ^ 2) :=
    (continuous_const.mul
      (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).pow 2)).measurable
  have h2 : Measurable (fun u : Fin K → ℝ ↦
      ∑ p : {ij : Fin K × Fin K // ij.1 < ij.2}, Real.log (u p.1.2 - u p.1.1)) :=
    Finset.measurable_sum _ fun p _ ↦
      Real.measurable_log.comp ((continuous_apply p.1.2).sub (continuous_apply p.1.1)).measurable
  have h3 : Measurable (fun u : Fin K → ℝ ↦
      ∑ j : Fin K, ∑ r : BlockExt N a K,
        Real.log (if r.1.val < a then u j - y r else y r - u j)) :=
    Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun r _ ↦ by
      split_ifs
      · exact Real.measurable_log.comp ((continuous_apply j).sub continuous_const).measurable
      · exact Real.measurable_log.comp (continuous_const.sub (continuous_apply j)).measurable
  exact (h1.sub h2).sub h3

/-- **Bakry--Émery logarithmic Sobolev inequality for `goeCondBlockMeasure ha hN y` (`σ_y`)** on
any globally `C¹` positive probability density `g` w.r.t. `σ_y` (all integrability hypotheses are
automatic because `blockChamber` is bounded). -/
theorem goeCondBlockMeasure_lsi_density {N a K : ℕ} (ha : 1 ≤ a) (hN : a + K < N)
    {y : BlockExt N a K → ℝ} (hy : y ∈ extWeylChamber N a K)
    {c : ℝ} (hc : 0 < c)
    (hV_sc : IsStronglyConvexOn
      (blockChamber K (y (blockLeftIdx ha hN)) (y (blockRightIdx hN)))
      (condBlockPotential (le_of_lt hN) y) c)
    {g : (Fin K → ℝ) → ℝ} (hg_c1 : ContDiff ℝ 1 g) (hg_pos : ∀ u, 0 < g u)
    (hg_prob : ∫ u, g u ∂(goeCondBlockMeasure ha hN y) = 1) :
    ∫ u, g u * Real.log (g u) ∂(goeCondBlockMeasure ha hN y) ≤
      (1 / (2 * c)) * ∫ u, sqGradNorm g u / g u ∂(goeCondBlockMeasure ha hN y) := by
  have _ : IsProbabilityMeasure (goeCondBlockMeasure ha hN y) :=
    isProbabilityMeasure_goeCondBlockMeasure ha hN hy
  set yL := y (blockLeftIdx ha hN)
  set yR := y (blockRightIdx hN)
  set Ω := blockChamber K yL yR
  obtain ⟨hZ_pos, hZ_ne⟩ := condBlockZ_pos_and_ne_top ha hN hy
  have hZ_rpos : 0 < (condBlockZ ha hN y).toReal := ENNReal.toReal_pos hZ_pos.ne' hZ_ne
  set C : ℝ := Real.log (condBlockZ ha hN y).toReal
  have hσ_eq : goeCondBlockMeasure ha hN y =
      (volume.restrict Ω).withDensity
        (fun u ↦ ENNReal.ofReal (Real.exp (-(condBlockPotential (le_of_lt hN) y u + C)))) := by
    have hinv : (condBlockZ ha hN y)⁻¹ = ENNReal.ofReal (Real.exp (-C)) := by
      rw [Real.exp_neg, Real.exp_log hZ_rpos, ENNReal.ofReal_inv_of_pos hZ_rpos,
        ENNReal.ofReal_toReal hZ_ne]
    have hc_meas : Measurable (condBlockWeight ha hN y) :=
      (measurable_condBlockWeight_uncurry ha hN).comp (measurable_id.prodMk measurable_const)
    ext s hs
    rw [goeCondBlockMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      withDensity_apply _ hs, withDensity_apply _ hs, hinv, ← lintegral_const_mul _ hc_meas,
      Measure.restrict_restrict hs]
    refine setLIntegral_congr_fun (hs.inter (isOpen_blockChamber K yL yR).measurableSet)
      fun u hu ↦ ?_
    rw [condBlockWeight_eq_exp_neg_potential ha hN hy hu.2,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  set h : (Fin K → ℝ) → ℝ := fun u ↦ Real.sqrt (g u)
  have hh_c1 : ContDiff ℝ 1 h :=
    contDiff_iff_contDiffAt.mpr fun u ↦
      (Real.contDiffAt_sqrt (hg_pos u).ne').comp u (hg_c1.contDiffAt)
  have hh_sq_pt : ∀ u, h u ^ 2 = g u := fun u ↦ Real.sq_sqrt (hg_pos u).le
  have hh_grad : sqGradNorm h = fun u ↦ (1 / 4 : ℝ) * (sqGradNorm g u / g u) := by
    funext u
    rw [sqGradNorm_def, sqGradNorm_def]
    have hfd : HasFDerivAt h ((2 * Real.sqrt (g u))⁻¹ • fderiv ℝ g u) u := by
      have h1 := Real.hasDerivAt_sqrt (hg_pos u).ne'
      have h2 := (hg_c1.differentiable (by norm_num) u).hasFDerivAt
      have hcomp : HasFDerivAt h ((1 / (2 * Real.sqrt (g u))) • fderiv ℝ g u) u :=
        h1.comp_hasFDerivAt u h2
      rwa [one_div] at hcomp
    rw [hfd.fderiv]
    have hrew : ∀ j : Fin K,
        (((2 * Real.sqrt (g u))⁻¹ • fderiv ℝ g u) (Pi.single j 1)) ^ 2 =
          (1 / 4 : ℝ) * ((fderiv ℝ g u (Pi.single j 1)) ^ 2 / g u) := fun j ↦ by
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow,
        Real.sq_sqrt (hg_pos u).le]
      field_simp [(hg_pos u).ne']
      ring
    simp_rw [hrew, ← Finset.mul_sum, Finset.sum_div]
  let B : Set (Fin K → ℝ) := Set.univ.pi fun _ ↦ Set.Icc yL yR
  have hB_cpt : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hΩ_sub : Ω ⊆ B := fun u hu j _ ↦ ⟨(hu.2 j).1.le, (hu.2 j).2.le⟩
  have hae_B : ∀ᵐ u ∂(goeCondBlockMeasure ha hN y), u ∈ B := by
    have hae_Ω : ∀ᵐ u ∂(goeCondBlockMeasure ha hN y), u ∈ Ω := by
      rw [ae_iff, hσ_eq, show {u | u ∉ Ω} = Ωᶜ from rfl,
        withDensity_apply _ (isOpen_blockChamber K yL yR).measurableSet.compl,
        Measure.restrict_restrict (isOpen_blockChamber K yL yR).measurableSet.compl,
        Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]
    filter_upwards [hae_Ω] with u hu using hΩ_sub hu
  have hint_of_cont : ∀ {φ : (Fin K → ℝ) → ℝ}, Continuous φ →
      Integrable φ (goeCondBlockMeasure ha hN y) := fun {φ} hφ ↦ by
    obtain ⟨M, hM⟩ := hB_cpt.exists_bound_of_continuousOn hφ.continuousOn
    refine Integrable.of_bound hφ.aestronglyMeasurable M ?_
    filter_upwards [hae_B] with u hu using hM u hu
  have hg_cont : Continuous g := hg_c1.continuous
  have hsqg_cont : Continuous (sqGradNorm g) := by
    have heq : sqGradNorm g = fun u ↦ ∑ j : Fin K, (fderiv ℝ g u (Pi.single j 1)) ^ 2 :=
      funext fun u ↦ sqGradNorm_def g u
    rw [heq]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).continuous.comp
      (hg_c1.continuous_fderiv one_ne_zero)).pow 2
  have hg_int : Integrable g (goeCondBlockMeasure ha hN y) := hint_of_cont hg_cont
  have hgent_int : Integrable (fun u ↦ g u * Real.log (g u)) (goeCondBlockMeasure ha hN y) :=
    hint_of_cont (hg_cont.mul (hg_cont.log fun u ↦ (hg_pos u).ne'))
  have hfish_int : Integrable (fun u ↦ sqGradNorm g u / g u) (goeCondBlockMeasure ha hN y) :=
    hint_of_cont (hsqg_cont.div hg_cont fun u ↦ (hg_pos u).ne')
  have hlsi := bakry_emery_lsi_contDiff (isOpen_blockChamber K yL yR) (convex_blockChamber K yL yR)
    ((measurable_condBlockPotential (le_of_lt hN) y).add measurable_const) hc
    (hV_sc.add_const) hσ_eq hh_c1
    (by simpa only [hh_sq_pt] using hg_int)
    (by simpa only [hh_sq_pt] using hgent_int)
    (by rw [hh_grad]; exact hfish_int.const_mul _)
  simp_rw [hh_sq_pt] at hlsi
  rw [hg_prob, Real.log_one, mul_zero, sub_zero, hh_grad, integral_const_mul] at hlsi
  calc ∫ u, g u * Real.log (g u) ∂(goeCondBlockMeasure ha hN y)
      ≤ (2 / c) * ((1 / 4 : ℝ) *
          ∫ u, sqGradNorm g u / g u ∂(goeCondBlockMeasure ha hN y)) := hlsi
    _ = (1 / (2 * c)) * ∫ u, sqGradNorm g u / g u ∂(goeCondBlockMeasure ha hN y) := by
        field_simp [hc.ne']; ring

end ProbabilityTheory
