/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.MixedCEM.OversampledBasis

/-!
# Coarse Piecewise-Affine Patch Cutoffs and Constrained Spectral Cutoff Stability

Constructs coarse piecewise-affine rectangular cutoff weights (`patchCutoff1D`, `patchCutoffX`,
`patchCutoffY`) separating an inner oversampled patch `G.patchRect I₀ J₀ k` from the next layer
`G.patchRect I₀ J₀ (k + 1)`, defines the unconstrained $\mathrm{RT}_0$ cutoff operator
`rt0PatchCutoff` with its exact divergence product-rule identity (`divOp_rt0PatchCutoff`) and
energy stability bounds in the auxiliary weight `auxWeight G κ`, and constructs the divergence-
constrained spectral cutoff operator `constrainedPatchCutoff` preserving `divOrthSubmodule`,
bubble support on `G.patchRect I₀ J₀ (k + 1)`, exact coincidence on `G.patchRect I₀ J₀ k`, and
graph-norm stability `8 + 4 * Λ⁻¹` (`cutoffStabilityConst`) on the annular patch ring
`patchRing G I₀ J₀ k`. All declarations are proved under standard Lean axioms.

## Main declarations

* `FiniteElement.MixedCEM.patchCutoff1D`, `FiniteElement.MixedCEM.patchCutoffX`,
  `FiniteElement.MixedCEM.patchCutoffY`, `FiniteElement.MixedCEM.patchCutoffXMid`,
  `FiniteElement.MixedCEM.patchCutoffYMid`, `FiniteElement.MixedCEM.patchCutoffDX`,
  `FiniteElement.MixedCEM.patchCutoffDY`: coarse piecewise-affine patch cutoff weights and cell
  slopes/midpoints.
* `FiniteElement.MixedCEM.rt0PatchCutoff`, `FiniteElement.MixedCEM.divOp_rt0PatchCutoff`,
  `FiniteElement.MixedCEM.rt0PatchCutoff_mem_patchBubble`: unconstrained $\mathrm{RT}_0$ patch
  cutoff operator, exact discrete divergence identity, and bubble support.
* `FiniteElement.MixedCEM.patchRing`, `FiniteElement.MixedCEM.cutoffStabilityConst`,
  `FiniteElement.MixedCEM.constrainedPatchCutoff`: annular patch ring, stability factor
  `8 + 4 * Λ⁻¹`, and constrained Fortin-corrected patch cutoff operator.
* `FiniteElement.MixedCEM.constrainedPatchCutoff_mem_divOrthSubmodule`,
  `FiniteElement.MixedCEM.constrainedPatchCutoff_mem_patchBubble`,
  `FiniteElement.MixedCEM.graphNormSqOn_patchRing_constrainedPatchCutoff_le`,
  `FiniteElement.MixedCEM.graphNormSqOn_patchRing_sub_constrainedPatchCutoff_le`,
  `FiniteElement.MixedCEM.graphNormSqOn_patchRect_constrainedPatchCutoff_le`:
  auxiliary-orthogonality preservation, patch bubble localization, inner exactness, and
  graph-norm ring stability estimates.
-/

public section

noncomputable section

namespace FiniteElement.MixedCEM

open Set

/-! ### 1. Coarse Piecewise-Affine Patch Cutoffs and Gradient-Average Bounds -/

/-- One-dimensional coarse piecewise-affine cutoff supported in the `(k + 1)`-layer coarse
neighborhood around `I₀` and equal to `1` on the `k`-layer coarse neighborhood around `I₀`. -/
def patchCutoff1D (N : ℕ) (node : Fin (N + 1) → ℝ) (I₀ : Fin N) (k : ℕ) (x : ℝ) : ℝ :=
  let a₀ : Fin (N + 1) := ⟨I₀.1 - k, by omega⟩
  let a₁ : Fin (N + 1) := ⟨min (I₀.1 + k + 1) N, by omega⟩
  let c₀ : Fin (N + 1) := ⟨I₀.1 - (k + 1), by omega⟩
  let c₁ : Fin (N + 1) := ⟨min (I₀.1 + k + 2) N, by omega⟩
  if x ≤ node c₀ then if c₀ = a₀ then 1 else 0
  else if x ≤ node a₀ then (x - node c₀) / (node a₀ - node c₀)
  else if x ≤ node a₁ then 1
  else if x ≤ node c₁ then (node c₁ - x) / (node c₁ - node a₁)
  else 0

lemma patchCutoff1D_def (N : ℕ) (node : Fin (N + 1) → ℝ) (I₀ : Fin N) (k : ℕ) (x : ℝ) :
    patchCutoff1D N node I₀ k x =
      let a₀ : Fin (N + 1) := ⟨I₀.1 - k, by omega⟩
      let a₁ : Fin (N + 1) := ⟨min (I₀.1 + k + 1) N, by omega⟩
      let c₀ : Fin (N + 1) := ⟨I₀.1 - (k + 1), by omega⟩
      let c₁ : Fin (N + 1) := ⟨min (I₀.1 + k + 2) N, by omega⟩
      if x ≤ node c₀ then if c₀ = a₀ then 1 else 0
      else if x ≤ node a₀ then (x - node c₀) / (node a₀ - node c₀)
      else if x ≤ node a₁ then 1
      else if x ≤ node c₁ then (node c₁ - x) / (node c₁ - node a₁)
      else 0 := by rfl

private lemma patchCutoff1D_bounds {N : ℕ} {node : Fin (N + 1) → ℝ} (hnode : StrictMono node)
    (I₀ : Fin N) (k : ℕ) (x : ℝ) :
    0 ≤ patchCutoff1D N node I₀ k x ∧ patchCutoff1D N node I₀ k x ≤ 1 := by
  rw [patchCutoff1D_def]; dsimp only
  have hca : node ⟨I₀.1 - (k + 1), by omega⟩ ≤ node ⟨I₀.1 - k, by omega⟩ :=
    hnode.monotone (Fin.le_def.2 (by dsimp; omega))
  have hac : node ⟨min (I₀.1 + k + 1) N, by omega⟩ ≤ node ⟨min (I₀.1 + k + 2) N, by omega⟩ :=
    hnode.monotone (Fin.le_def.2 (by dsimp; omega))
  split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem patchCutoff1D_nonneg {N : ℕ} {node : Fin (N + 1) → ℝ} (hnode : StrictMono node)
    (I₀ : Fin N) (k : ℕ) (x : ℝ) : 0 ≤ patchCutoff1D N node I₀ k x :=
  (patchCutoff1D_bounds hnode I₀ k x).1

theorem patchCutoff1D_le_one {N : ℕ} {node : Fin (N + 1) → ℝ} (hnode : StrictMono node)
    (I₀ : Fin N) (k : ℕ) (x : ℝ) : patchCutoff1D N node I₀ k x ≤ 1 :=
  (patchCutoff1D_bounds hnode I₀ k x).2

theorem patchCutoff1D_eq_one_of_mem {N : ℕ} {node : Fin (N + 1) → ℝ} (hnode : StrictMono node)
    (I₀ : Fin N) (k : ℕ) {x : ℝ}
    (hx : x ∈ Icc (node ⟨I₀.1 - k, by omega⟩) (node ⟨min (I₀.1 + k + 1) N, by omega⟩)) :
    patchCutoff1D N node I₀ k x = 1 := by
  rw [patchCutoff1D_def]; dsimp only
  let a₀ : Fin (N + 1) := ⟨I₀.1 - k, by omega⟩
  let c₀ : Fin (N + 1) := ⟨I₀.1 - (k + 1), by omega⟩
  rcases Nat.eq_zero_or_pos (I₀.1 - k) with h0 | hpos
  · have hca : c₀ = a₀ := Fin.ext (by dsimp [c₀, a₀]; omega)
    rcases eq_or_lt_of_le (show node c₀ ≤ x by rw [hca]; exact hx.1) with hxeq | hgt
    · rw [ite_eq_left hxeq.symm.le, ite_eq_left hca]
    · have hnle : ¬ x ≤ node a₀ := by rwa [← hca, not_le]
      rw [ite_eq_right (not_le.2 hgt), ite_eq_right hnle, ite_eq_left hx.2]
  · have hnc : node c₀ < node a₀ := hnode (Fin.lt_def.2 (by dsimp [c₀, a₀]; omega))
    rcases eq_or_lt_of_le hx.1 with hxeq | hgt
    · rw [ite_eq_right (not_le.2 (hnc.trans_le hx.1)), ite_eq_left hxeq.symm.le, ← hxeq,
        div_self (sub_ne_zero.2 hnc.ne')]
    · rw [ite_eq_right (not_le.2 (hnc.trans_le hx.1)), ite_eq_right (not_le.2 hgt),
        ite_eq_left hx.2]

theorem patchCutoff1D_eq_zero_left {N : ℕ} {node : Fin (N + 1) → ℝ} (_hnode : StrictMono node)
    (I₀ : Fin N) (k : ℕ) (h0 : 0 < I₀.1 - k) {x : ℝ}
    (hx : x ≤ node ⟨I₀.1 - (k + 1), by omega⟩) :
    patchCutoff1D N node I₀ k x = 0 := by
  rw [patchCutoff1D_def]; dsimp only
  have hne : (⟨I₀.1 - (k + 1), by omega⟩ : Fin (N + 1)) ≠ ⟨I₀.1 - k, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [ite_eq_left hx, ite_eq_right hne]

theorem patchCutoff1D_eq_zero_right {N : ℕ} {node : Fin (N + 1) → ℝ} (hnode : StrictMono node)
    (I₀ : Fin N) (k : ℕ) (h1 : I₀.1 + k + 1 < N) {x : ℝ}
    (hx : node ⟨min (I₀.1 + k + 2) N, by omega⟩ ≤ x) :
    patchCutoff1D N node I₀ k x = 0 := by
  rw [patchCutoff1D_def]; dsimp only
  have hna₁ : node ⟨min (I₀.1 + k + 1) N, by omega⟩ < node ⟨min (I₀.1 + k + 2) N, by omega⟩ :=
    hnode (Fin.lt_def.2 (by dsimp; omega))
  have hna₀ : node ⟨I₀.1 - k, by omega⟩ < node ⟨min (I₀.1 + k + 2) N, by omega⟩ :=
    (hnode.monotone (Fin.le_def.2 (by dsimp; omega))).trans_lt hna₁
  have hnc₀ : node ⟨I₀.1 - (k + 1), by omega⟩ < node ⟨min (I₀.1 + k + 2) N, by omega⟩ :=
    (hnode.monotone (Fin.le_def.2 (by dsimp; omega))).trans_lt hna₀
  rw [ite_eq_right (not_le.2 (hnc₀.trans_le hx)), ite_eq_right (not_le.2 (hna₀.trans_le hx)),
    ite_eq_right (not_le.2 (hna₁.trans_le hx))]
  rcases eq_or_lt_of_le hx with rfl | hgt
  · rw [ite_eq_left le_rfl, sub_self, zero_div]
  · rw [ite_eq_right (not_le.2 hgt)]

private lemma patchCutoff1D_of_mem_coarseIcc {N : ℕ} {node : Fin (N + 1) → ℝ}
    (hnode : StrictMono node) (I₀ I : Fin N) (k : ℕ)
    {x : ℝ} (hx : x ∈ Icc (node I.castSucc) (node I.succ)) :
    (I.1 < I₀.1 - (k + 1) → patchCutoff1D N node I₀ k x = 0) ∧
    (0 < I₀.1 - k ∧ I.1 = I₀.1 - (k + 1) →
      patchCutoff1D N node I₀ k x = (x - node I.castSucc) / (node I.succ - node I.castSucc)) ∧
    (I₀.1 - k ≤ I.1 ∧ I.1 < min (I₀.1 + k + 1) N → patchCutoff1D N node I₀ k x = 1) ∧
    (I₀.1 + k + 1 < N ∧ I.1 = min (I₀.1 + k + 1) N →
      patchCutoff1D N node I₀ k x = (node I.succ - x) / (node I.succ - node I.castSucc)) ∧
    (min (I₀.1 + k + 2) N ≤ I.1 → patchCutoff1D N node I₀ k x = 0) := by
  have hx0 := hx.1; have hx1 := hx.2
  have hI : node I.castSucc < node I.succ := hnode (Fin.castSucc_lt_succ (i := I))
  refine ⟨fun hlt ↦ patchCutoff1D_eq_zero_left hnode I₀ k (by omega)
      (hx1.trans (hnode.monotone (Fin.le_def.2 (by dsimp; omega)))),
    fun ⟨hpos, heq⟩ ↦ ?_,
    fun ⟨hlo, hhi⟩ ↦ patchCutoff1D_eq_one_of_mem hnode I₀ k
      ⟨(hnode.monotone (Fin.le_def.2 (by dsimp; omega))).trans hx0,
        hx1.trans (hnode.monotone (Fin.le_def.2 (by dsimp; omega)))⟩,
    fun ⟨hltN, heq⟩ ↦ ?_,
    fun hge ↦ patchCutoff1D_eq_zero_right hnode I₀ k (by have := I.2; omega)
      ((hnode.monotone (Fin.le_def.2 (by dsimp; omega))).trans hx0)⟩
  · have hcast : I.castSucc = ⟨I₀.1 - (k + 1), by omega⟩ := Fin.ext (by dsimp; exact heq)
    have hsucc : I.succ = ⟨I₀.1 - k, by omega⟩ := Fin.ext (by dsimp; omega)
    rcases eq_or_lt_of_le hx0 with rfl | hgt
    · rw [patchCutoff1D_eq_zero_left hnode I₀ k hpos (by rw [← hcast]), sub_self, zero_div]
    · rw [patchCutoff1D_def]; dsimp only
      rw [← hcast, ← hsucc, ite_eq_right (not_le.2 hgt), ite_eq_left hx1]
  · have hcast : I.castSucc = ⟨min (I₀.1 + k + 1) N, by omega⟩ := Fin.ext (by dsimp; exact heq)
    have hsucc : I.succ = ⟨min (I₀.1 + k + 2) N, by omega⟩ := Fin.ext (by dsimp; omega)
    rcases eq_or_lt_of_le hx0 with rfl | hgt
    · rw [patchCutoff1D_eq_one_of_mem hnode I₀ k ⟨hnode.monotone (Fin.le_def.2 (by
        dsimp; omega)), by rw [← hcast]⟩, div_self (sub_ne_zero.2 hI.ne')]
    · rw [patchCutoff1D_def]; dsimp only
      have hca : node ⟨I₀.1 - (k + 1), by omega⟩ ≤ node I.castSucc :=
        hnode.monotone (Fin.le_def.2 (by dsimp; omega))
      have haa : node ⟨I₀.1 - k, by omega⟩ ≤ node I.castSucc :=
        hnode.monotone (Fin.le_def.2 (by dsimp; omega))
      rw [← hcast, ← hsucc, ite_eq_right (not_le.2 (hca.trans_lt hgt)),
        ite_eq_right (not_le.2 (haa.trans_lt hgt)), ite_eq_right (not_le.2 hgt),
        ite_eq_left hx1]

private lemma patchCutoff1D_slope_sq_le {N : ℕ} {node : Fin (N + 1) → ℝ}
    (hnode : StrictMono node) (I₀ I : Fin N) (k : ℕ) {a b : ℝ} (hab : a < b)
    (ha : a ∈ Icc (node I.castSucc) (node I.succ))
    (hb : b ∈ Icc (node I.castSucc) (node I.succ)) :
    ((patchCutoff1D N node I₀ k b - patchCutoff1D N node I₀ k a) / (b - a)) ^ 2 ≤
      1 / (node I.succ - node I.castSucc) ^ 2 := by
  have hI : 0 < node I.succ - node I.castSucc :=
    sub_pos.2 (hnode (Fin.castSucc_lt_succ (i := I)))
  have hab_ne : b - a ≠ 0 := sub_ne_zero.2 hab.ne'
  have hW_ne : node I.succ - node I.castSucc ≠ 0 := hI.ne'
  have hA := patchCutoff1D_of_mem_coarseIcc hnode I₀ I k ha
  have hB := patchCutoff1D_of_mem_coarseIcc hnode I₀ I k hb
  by_cases h1 : I.1 < I₀.1 - (k + 1)
  · rw [hA.1 h1, hB.1 h1, sub_self, zero_div, zero_pow two_ne_zero]; positivity
  · by_cases h2 : 0 < I₀.1 - k ∧ I.1 = I₀.1 - (k + 1)
    · rw [hA.2.1 h2, hB.2.1 h2]
      have heq : (((b - node I.castSucc) / (node I.succ - node I.castSucc) -
            (a - node I.castSucc) / (node I.succ - node I.castSucc)) / (b - a)) =
          1 / (node I.succ - node I.castSucc) := by field_simp; ring
      rw [heq, one_div, inv_pow, one_div]
    · by_cases h3 : I₀.1 - k ≤ I.1 ∧ I.1 < min (I₀.1 + k + 1) N
      · rw [hA.2.2.1 h3, hB.2.2.1 h3, sub_self, zero_div, zero_pow two_ne_zero]; positivity
      · by_cases h4 : I₀.1 + k + 1 < N ∧ I.1 = min (I₀.1 + k + 1) N
        · rw [hA.2.2.2.1 h4, hB.2.2.2.1 h4]
          have heq : (((node I.succ - b) / (node I.succ - node I.castSucc) -
                (node I.succ - a) / (node I.succ - node I.castSucc)) / (b - a)) =
              -(1 / (node I.succ - node I.castSucc)) := by field_simp; ring
          rw [heq, neg_sq, one_div, inv_pow, one_div]
        · have h5 : min (I₀.1 + k + 2) N ≤ I.1 := by have := I.2; omega
          rw [hA.2.2.2.2 h5, hB.2.2.2.2 h5, sub_self, zero_div, zero_pow two_ne_zero]; positivity

/-- Horizontal fine-node evaluation of `patchCutoff1D` for patch `(I₀, J₀, k)`. -/
def patchCutoffX (G : NestedGrid2D) (I₀ : Fin G.coarseN1) (k : ℕ)
    (i : Fin (G.fineN1 + 1)) : ℝ :=
  patchCutoff1D G.coarseN1 G.coarseNode1 I₀ k (G.fineNode1 i)

/-- Vertical fine-node evaluation of `patchCutoff1D` for patch `(I₀, J₀, k)`. -/
def patchCutoffY (G : NestedGrid2D) (J₀ : Fin G.coarseN2) (k : ℕ)
    (j : Fin (G.fineN2 + 1)) : ℝ :=
  patchCutoff1D G.coarseN2 G.coarseNode2 J₀ k (G.fineNode2 j)

/-- Fine-cell midpoint horizontal cutoff weight. -/
def patchCutoffXMid (G : NestedGrid2D) (I₀ : Fin G.coarseN1) (k : ℕ) (i : Fin G.fineN1) : ℝ :=
  (patchCutoffX G I₀ k i.castSucc + patchCutoffX G I₀ k i.succ) / 2

/-- Fine-cell midpoint vertical cutoff weight. -/
def patchCutoffYMid (G : NestedGrid2D) (J₀ : Fin G.coarseN2) (k : ℕ) (j : Fin G.fineN2) : ℝ :=
  (patchCutoffY G J₀ k j.castSucc + patchCutoffY G J₀ k j.succ) / 2

/-- Fine-cell discrete x-derivative of `patchCutoffX`. -/
def patchCutoffDX (G : NestedGrid2D) (I₀ : Fin G.coarseN1) (k : ℕ) (i : Fin G.fineN1) : ℝ :=
  (patchCutoffX G I₀ k i.succ - patchCutoffX G I₀ k i.castSucc) / G.fineWidth1 i

/-- Fine-cell discrete y-derivative of `patchCutoffY`. -/
def patchCutoffDY (G : NestedGrid2D) (J₀ : Fin G.coarseN2) (k : ℕ) (j : Fin G.fineN2) : ℝ :=
  (patchCutoffY G J₀ k j.succ - patchCutoffY G J₀ k j.castSucc) / G.fineWidth2 j

@[simp] lemma patchCutoffX_apply (G : NestedGrid2D) (I₀ : Fin G.coarseN1) (k : ℕ)
    (i : Fin (G.fineN1 + 1)) :
    patchCutoffX G I₀ k i = patchCutoff1D G.coarseN1 G.coarseNode1 I₀ k (G.fineNode1 i) := by
  rfl

@[simp] lemma patchCutoffY_apply (G : NestedGrid2D) (J₀ : Fin G.coarseN2) (k : ℕ)
    (j : Fin (G.fineN2 + 1)) :
    patchCutoffY G J₀ k j = patchCutoff1D G.coarseN2 G.coarseNode2 J₀ k (G.fineNode2 j) := by
  rfl

@[simp] lemma patchCutoffXMid_apply (G : NestedGrid2D) (I₀ : Fin G.coarseN1) (k : ℕ)
    (i : Fin G.fineN1) :
    patchCutoffXMid G I₀ k i =
      (patchCutoffX G I₀ k i.castSucc + patchCutoffX G I₀ k i.succ) / 2 := by rfl

@[simp] lemma patchCutoffYMid_apply (G : NestedGrid2D) (J₀ : Fin G.coarseN2) (k : ℕ)
    (j : Fin G.fineN2) :
    patchCutoffYMid G J₀ k j =
      (patchCutoffY G J₀ k j.castSucc + patchCutoffY G J₀ k j.succ) / 2 := by rfl

@[simp] lemma patchCutoffDX_apply (G : NestedGrid2D) (I₀ : Fin G.coarseN1) (k : ℕ)
    (i : Fin G.fineN1) :
    patchCutoffDX G I₀ k i =
      (patchCutoffX G I₀ k i.succ - patchCutoffX G I₀ k i.castSucc) / G.fineWidth1 i := by rfl

@[simp] lemma patchCutoffDY_apply (G : NestedGrid2D) (J₀ : Fin G.coarseN2) (k : ℕ)
    (j : Fin G.fineN2) :
    patchCutoffDY G J₀ k j =
      (patchCutoffY G J₀ k j.succ - patchCutoffY G J₀ k j.castSucc) / G.fineWidth2 j := by rfl

lemma patchCutoffX_nonneg (G : NestedGrid2D) (I₀ : Fin G.coarseN1) (k : ℕ)
    (i : Fin (G.fineN1 + 1)) : 0 ≤ patchCutoffX G I₀ k i :=
  patchCutoff1D_nonneg G.coarseNode1_strictMono I₀ k (G.fineNode1 i)

lemma patchCutoffX_le_one (G : NestedGrid2D) (I₀ : Fin G.coarseN1) (k : ℕ)
    (i : Fin (G.fineN1 + 1)) : patchCutoffX G I₀ k i ≤ 1 :=
  patchCutoff1D_le_one G.coarseNode1_strictMono I₀ k (G.fineNode1 i)

lemma patchCutoffY_nonneg (G : NestedGrid2D) (J₀ : Fin G.coarseN2) (k : ℕ)
    (j : Fin (G.fineN2 + 1)) : 0 ≤ patchCutoffY G J₀ k j :=
  patchCutoff1D_nonneg G.coarseNode2_strictMono J₀ k (G.fineNode2 j)

lemma patchCutoffY_le_one (G : NestedGrid2D) (J₀ : Fin G.coarseN2) (k : ℕ)
    (j : Fin (G.fineN2 + 1)) : patchCutoffY G J₀ k j ≤ 1 :=
  patchCutoff1D_le_one G.coarseNode2_strictMono J₀ k (G.fineNode2 j)

lemma patchCutoffXMid_nonneg (G : NestedGrid2D) (I₀ : Fin G.coarseN1) (k : ℕ)
    (i : Fin G.fineN1) : 0 ≤ patchCutoffXMid G I₀ k i := by
  rw [patchCutoffXMid_apply]
  linarith [patchCutoffX_nonneg G I₀ k i.castSucc, patchCutoffX_nonneg G I₀ k i.succ]

lemma patchCutoffXMid_le_one (G : NestedGrid2D) (I₀ : Fin G.coarseN1) (k : ℕ)
    (i : Fin G.fineN1) : patchCutoffXMid G I₀ k i ≤ 1 := by
  rw [patchCutoffXMid_apply]
  linarith [patchCutoffX_le_one G I₀ k i.castSucc, patchCutoffX_le_one G I₀ k i.succ]

lemma patchCutoffYMid_nonneg (G : NestedGrid2D) (J₀ : Fin G.coarseN2) (k : ℕ)
    (j : Fin G.fineN2) : 0 ≤ patchCutoffYMid G J₀ k j := by
  rw [patchCutoffYMid_apply]
  linarith [patchCutoffY_nonneg G J₀ k j.castSucc, patchCutoffY_nonneg G J₀ k j.succ]

lemma patchCutoffYMid_le_one (G : NestedGrid2D) (J₀ : Fin G.coarseN2) (k : ℕ)
    (j : Fin G.fineN2) : patchCutoffYMid G J₀ k j ≤ 1 := by
  rw [patchCutoffYMid_apply]
  linarith [patchCutoffY_le_one G J₀ k j.castSucc, patchCutoffY_le_one G J₀ k j.succ]

private lemma patchCutoff1D_trace_props {cN sN : ℕ} {cNode : Fin (cN + 1) → ℝ}
    (hc : StrictMono cNode) {fNode : Fin (cN * sN + 1) → ℝ} (hf : StrictMono fNode)
    (heq : ∀ I : Fin (cN + 1), cNode I = fNode ⟨I.1 * sN, by nlinarith [I.2]⟩)
    (I₀ : Fin cN) (k : ℕ) (i : Fin (cN * sN + 1)) :
    (((I₀.1 - k) * sN ≤ i.1 → i.1 ≤ min (I₀.1 + k + 1) cN * sN →
      patchCutoff1D cN cNode I₀ k (fNode i) = 1) ∧
    (0 < I₀.1 - k → i.1 ≤ (I₀.1 - (k + 1)) * sN →
      patchCutoff1D cN cNode I₀ k (fNode i) = 0) ∧
    (I₀.1 + k + 1 < cN → min (I₀.1 + k + 2) cN * sN ≤ i.1 →
      patchCutoff1D cN cNode I₀ k (fNode i) = 0)) := by
  refine ⟨fun h0 h1 ↦ patchCutoff1D_eq_one_of_mem hc I₀ k ⟨?_, ?_⟩,
    fun hpos h0 ↦ patchCutoff1D_eq_zero_left hc I₀ k hpos ?_,
    fun hlt h1 ↦ patchCutoff1D_eq_zero_right hc I₀ k hlt ?_⟩ <;>
    · rw [heq]; exact hf.monotone (Fin.le_def.2 (by assumption))

private lemma patchCutoffX_eq_one_of_range {G : NestedGrid2D} (I₀ : Fin G.coarseN1) (k : ℕ)
    {i : Fin (G.fineN1 + 1)} (hi0 : (I₀.1 - k) * G.subN1 ≤ i.1)
    (hi1 : i.1 ≤ min (I₀.1 + k + 1) G.coarseN1 * G.subN1) : patchCutoffX G I₀ k i = 1 :=
  (patchCutoff1D_trace_props G.coarseNode1_strictMono G.fineNode1_strictMono
    G.coarseNode1_eq_fineNode1 I₀ k i).1 hi0 hi1

private lemma patchCutoffY_eq_one_of_range {G : NestedGrid2D} (J₀ : Fin G.coarseN2) (k : ℕ)
    {j : Fin (G.fineN2 + 1)} (hj0 : (J₀.1 - k) * G.subN2 ≤ j.1)
    (hj1 : j.1 ≤ min (J₀.1 + k + 1) G.coarseN2 * G.subN2) : patchCutoffY G J₀ k j = 1 :=
  (patchCutoff1D_trace_props G.coarseNode2_strictMono G.fineNode2_strictMono
    G.coarseNode2_eq_fineNode2 J₀ k j).1 hj0 hj1

private lemma patchCutoffX_eq_zero_of_le {G : NestedGrid2D} (I₀ : Fin G.coarseN1) (k : ℕ)
    {i : Fin (G.fineN1 + 1)} (hpos : 0 < I₀.1 - k)
    (hi : i.1 ≤ (I₀.1 - (k + 1)) * G.subN1) : patchCutoffX G I₀ k i = 0 :=
  (patchCutoff1D_trace_props G.coarseNode1_strictMono G.fineNode1_strictMono
    G.coarseNode1_eq_fineNode1 I₀ k i).2.1 hpos hi

private lemma patchCutoffX_eq_zero_of_ge {G : NestedGrid2D} (I₀ : Fin G.coarseN1) (k : ℕ)
    {i : Fin (G.fineN1 + 1)} (hlt : I₀.1 + k + 1 < G.coarseN1)
    (hi : min (I₀.1 + k + 2) G.coarseN1 * G.subN1 ≤ i.1) : patchCutoffX G I₀ k i = 0 :=
  (patchCutoff1D_trace_props G.coarseNode1_strictMono G.fineNode1_strictMono
    G.coarseNode1_eq_fineNode1 I₀ k i).2.2 hlt hi

private lemma patchCutoffY_eq_zero_of_le {G : NestedGrid2D} (J₀ : Fin G.coarseN2) (k : ℕ)
    {j : Fin (G.fineN2 + 1)} (hpos : 0 < J₀.1 - k)
    (hj : j.1 ≤ (J₀.1 - (k + 1)) * G.subN2) : patchCutoffY G J₀ k j = 0 :=
  (patchCutoff1D_trace_props G.coarseNode2_strictMono G.fineNode2_strictMono
    G.coarseNode2_eq_fineNode2 J₀ k j).2.1 hpos hj

private lemma patchCutoffY_eq_zero_of_ge {G : NestedGrid2D} (J₀ : Fin G.coarseN2) (k : ℕ)
    {j : Fin (G.fineN2 + 1)} (hlt : J₀.1 + k + 1 < G.coarseN2)
    (hj : min (J₀.1 + k + 2) G.coarseN2 * G.subN2 ≤ j.1) : patchCutoffY G J₀ k j = 0 :=
  (patchCutoff1D_trace_props G.coarseNode2_strictMono G.fineNode2_strictMono
    G.coarseNode2_eq_fineNode2 J₀ k j).2.2 hlt hj

private lemma fineNode_mem_coarseIcc_1D {cN sN : ℕ} {cNode : Fin (cN + 1) → ℝ}
    {fNode : Fin (cN * sN + 1) → ℝ} (hf : StrictMono fNode)
    (heq : ∀ I : Fin (cN + 1), cNode I = fNode ⟨I.1 * sN, by nlinarith [I.2]⟩)
    (I : Fin cN) (i : Fin (cN * sN)) (hi0 : I.1 * sN ≤ i.1) (hi1 : i.1 < (I.1 + 1) * sN) :
    fNode i.castSucc ∈ Icc (cNode I.castSucc) (cNode I.succ) ∧
      fNode i.succ ∈ Icc (cNode I.castSucc) (cNode I.succ) := by
  have hL : cNode I.castSucc ≤ fNode i.castSucc := by
    rw [heq]; exact hf.monotone (Fin.le_def.2 hi0)
  have hR : fNode i.succ ≤ cNode I.succ := by
    rw [heq]; exact hf.monotone (Fin.le_def.2 (by dsimp; exact hi1))
  have hM : fNode i.castSucc ≤ fNode i.succ := hf.monotone (Fin.castSucc_lt_succ (i := i)).le
  exact ⟨⟨hL, hM.trans hR⟩, ⟨hL.trans hM, hR⟩⟩

/-- Key cutoff gradient-weight compatibility: on every fine cell `(i, j)`, the squared cutoff
gradient norm is bounded by `pouGradSqCellAvg G i j`. -/
theorem patchCutoffDX_sq_add_patchCutoffDY_sq_le (G : NestedGrid2D) (I₀ : Fin G.coarseN1)
    (J₀ : Fin G.coarseN2) (k : ℕ) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    (patchCutoffDX G I₀ k i * patchCutoffYMid G J₀ k j) ^ 2 +
        (patchCutoffXMid G I₀ k i * patchCutoffDY G J₀ k j) ^ 2 ≤
      pouGradSqCellAvg G i j := by
  have hmx := FineSubRect.mem_cells_iff.1 (G.mem_coarseRect_coarseOfFine i ⟨0, G.fineN2_pos⟩)
  have hmy := FineSubRect.mem_cells_iff.1 (G.mem_coarseRect_coarseOfFine ⟨0, G.fineN1_pos⟩ j)
  rw [G.coarseRect_i0] at hmx; rw [G.coarseRect_i1] at hmx
  rw [G.coarseRect_j0] at hmy; rw [G.coarseRect_j1] at hmy
  obtain ⟨ha, hb⟩ := fineNode_mem_coarseIcc_1D G.fineNode1_strictMono G.coarseNode1_eq_fineNode1
    (G.coarseColOfFine i) i hmx.1 hmx.2.1
  obtain ⟨hc, hd⟩ := fineNode_mem_coarseIcc_1D G.fineNode2_strictMono G.coarseNode2_eq_fineNode2
    (G.coarseRowOfFine j) j hmy.2.2.1 hmy.2.2.2
  have hdx := patchCutoff1D_slope_sq_le G.coarseNode1_strictMono I₀ (G.coarseColOfFine i) k
    (G.fineNode1_strictMono (Fin.castSucc_lt_succ (i := i))) ha hb
  have hdy := patchCutoff1D_slope_sq_le G.coarseNode2_strictMono J₀ (G.coarseRowOfFine j) k
    (G.fineNode2_strictMono (Fin.castSucc_lt_succ (i := j))) hc hd
  rw [show G.fineNode1 i.succ - G.fineNode1 i.castSucc = G.fineWidth1 i by
      linarith [G.fineNode1_succ i],
    show G.coarseNode1 (G.coarseColOfFine i).succ - G.coarseNode1 (G.coarseColOfFine i).castSucc =
      G.coarseWidth1 (G.coarseColOfFine i) by linarith [G.coarseNode1_succ (G.coarseColOfFine i)],
    ← patchCutoffX_apply, ← patchCutoffX_apply, ← patchCutoffDX_apply] at hdx
  rw [show G.fineNode2 j.succ - G.fineNode2 j.castSucc = G.fineWidth2 j by
      linarith [G.fineNode2_succ j],
    show G.coarseNode2 (G.coarseRowOfFine j).succ - G.coarseNode2 (G.coarseRowOfFine j).castSucc =
      G.coarseWidth2 (G.coarseRowOfFine j) by linarith [G.coarseNode2_succ (G.coarseRowOfFine j)],
    ← patchCutoffY_apply, ← patchCutoffY_apply, ← patchCutoffDY_apply] at hdy
  have hxmid_sq : patchCutoffXMid G I₀ k i ^ 2 ≤ 1 := by
    nlinarith [patchCutoffXMid_nonneg G I₀ k i, patchCutoffXMid_le_one G I₀ k i]
  have hymid_sq : patchCutoffYMid G J₀ k j ^ 2 ≤ 1 := by
    nlinarith [patchCutoffYMid_nonneg G J₀ k j, patchCutoffYMid_le_one G J₀ k j]
  have hterm1 : (patchCutoffDX G I₀ k i * patchCutoffYMid G J₀ k j) ^ 2 ≤
      1 / G.coarseWidth1 (G.coarseColOfFine i) ^ 2 := by
    rw [mul_pow]; nlinarith [sq_nonneg (patchCutoffDX G I₀ k i), hdx]
  have hterm2 : (patchCutoffXMid G I₀ k i * patchCutoffDY G J₀ k j) ^ 2 ≤
      1 / G.coarseWidth2 (G.coarseRowOfFine j) ^ 2 := by
    rw [mul_pow]; nlinarith [sq_nonneg (patchCutoffDY G J₀ k j), hdy]
  exact (add_le_add hterm1 hterm2).trans
    (coarseWidth_sq_inv_le_pouGradSqCellAvg (G.mem_coarseRect_coarseOfFine i j)).1

/-! ### 2. Unconstrained $\mathrm{RT}_0$ Patch Cutoff Operator -/

/-- Unconstrained $\mathrm{RT}_0$ patch cutoff operator multiplying horizontal edge fluxes by
`ηx(x_i) * ηyMid(j)` and vertical edge fluxes by `ηxMid(i) * ηy(y_j)`. -/
def rt0PatchCutoff (G : NestedGrid2D) (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2) (k : ℕ) :
    RT0Space G.fineN1 G.fineN2 →ₗ[ℝ] RT0Space G.fineN1 G.fineN2 where
  toFun u :=
    { xFlux := fun i j ↦ patchCutoffX G I₀ k i * patchCutoffYMid G J₀ k j * u.xFlux i j
      yFlux := fun i j ↦ patchCutoffXMid G I₀ k i * patchCutoffY G J₀ k j * u.yFlux i j }
  map_add' u v := by ext i j <;> simp [mul_add]
  map_smul' c u := by ext i j <;> simp [mul_left_comm, mul_assoc]

@[simp] lemma rt0PatchCutoff_xFlux (G : NestedGrid2D) (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2)
    (k : ℕ) (u : RT0Space G.fineN1 G.fineN2) (i : Fin (G.fineN1 + 1)) (j : Fin G.fineN2) :
    (rt0PatchCutoff G I₀ J₀ k u).xFlux i j =
      patchCutoffX G I₀ k i * patchCutoffYMid G J₀ k j * u.xFlux i j := by rfl

@[simp] lemma rt0PatchCutoff_yFlux (G : NestedGrid2D) (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2)
    (k : ℕ) (u : RT0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin (G.fineN2 + 1)) :
    (rt0PatchCutoff G I₀ J₀ k u).yFlux i j =
      patchCutoffXMid G I₀ k i * patchCutoffY G J₀ k j * u.yFlux i j := by rfl

/-- Exact algebraic discrete divergence product-rule identity for `rt0PatchCutoff`:
$\mathrm{div}_h(\mathcal{I}_\eta u) = \bar{\eta}_x \bar{\eta}_y \mathrm{div}_h\,u +
(\partial_x \eta_x) \bar{\eta}_y u_1^{\mathrm{mid}} +
\bar{\eta}_x (\partial_y \eta_y) u_2^{\mathrm{mid}}$. -/
theorem divOp_rt0PatchCutoff (G : NestedGrid2D) (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2)
    (k : ℕ) (u : RT0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    RT0Space.divOp G (rt0PatchCutoff G I₀ J₀ k u) i j =
      patchCutoffXMid G I₀ k i * patchCutoffYMid G J₀ k j * RT0Space.divOp G u i j +
        patchCutoffDX G I₀ k i * patchCutoffYMid G J₀ k j * u.cellMidFlux1 i j +
        patchCutoffXMid G I₀ k i * patchCutoffDY G J₀ k j * u.cellMidFlux2 i j := by
  have hw1 : G.fineWidth1 i ≠ 0 := (G.fineWidth1_pos i).ne'
  have hw2 : G.fineWidth2 j ≠ 0 := (G.fineWidth2_pos j).ne'
  simp only [RT0Space.divOp_apply, rt0PatchCutoff_xFlux, rt0PatchCutoff_yFlux,
    patchCutoffXMid_apply, patchCutoffYMid_apply, patchCutoffDX_apply, patchCutoffDY_apply,
    RT0Space.cellMidFlux1_apply, RT0Space.cellMidFlux2_apply]
  field_simp; ring

private lemma cutoff_node_range_of_ne_zero {cN sN : ℕ} (I₀ : Fin cN) (k : ℕ)
    (f : Fin (cN * sN + 1) → ℝ)
    (hzL : ∀ {i : Fin (cN * sN + 1)}, 0 < I₀.1 - k → i.1 ≤ (I₀.1 - (k + 1)) * sN → f i = 0)
    (hzR : ∀ {i : Fin (cN * sN + 1)}, I₀.1 + k + 1 < cN →
      min (I₀.1 + k + 2) cN * sN ≤ i.1 → f i = 0)
    {i : Fin (cN * sN + 1)} (hi0 : 0 < i.1) (hiN : i.1 < cN * sN) (hne : f i ≠ 0) :
    (I₀.1 - (k + 1)) * sN < i.1 ∧ i.1 < min (I₀.1 + (k + 1) + 1) cN * sN := by
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (I₀.1 - (k + 1)) with h0 | _
    · rw [h0, zero_mul]; exact hi0
    · by_contra hle; exact hne (hzL (by omega) (by omega))
  · by_cases hlt : I₀.1 + k + 1 < cN
    · by_contra hle; push Not at hle
      exact hne (hzR hlt (by
        rw [show min (I₀.1 + k + 2) cN = min (I₀.1 + (k + 1) + 1) cN by congr 1]; exact hle))
    · have hmin : min (I₀.1 + (k + 1) + 1) cN = cN := by omega
      rw [hmin]; exact hiN

private lemma cutoff_mid_range_of_ne_zero {cN sN : ℕ} (I₀ : Fin cN) (k : ℕ)
    (f : Fin (cN * sN + 1) → ℝ)
    (hzL : ∀ {i : Fin (cN * sN + 1)}, 0 < I₀.1 - k → i.1 ≤ (I₀.1 - (k + 1)) * sN → f i = 0)
    (hzR : ∀ {i : Fin (cN * sN + 1)}, I₀.1 + k + 1 < cN →
      min (I₀.1 + k + 2) cN * sN ≤ i.1 → f i = 0)
    {i : Fin (cN * sN)} (hne : (f i.castSucc + f i.succ) / 2 ≠ 0) :
    (I₀.1 - (k + 1)) * sN ≤ i.1 ∧ i.1 < min (I₀.1 + (k + 1) + 1) cN * sN := by
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (I₀.1 - (k + 1)) with h0 | _
    · rw [h0, zero_mul]; exact Nat.zero_le _
    · by_contra hlt; push Not at hlt
      exact hne (by rw [hzL (by omega) (by simp; omega), hzL (by omega) (by simp; omega)]; ring)
  · by_cases hlt : I₀.1 + k + 1 < cN
    · by_contra hle; push Not at hle
      have hm : min (I₀.1 + k + 2) cN = min (I₀.1 + (k + 1) + 1) cN := by congr 1
      exact hne (by
        rw [hzR hlt (by rw [hm]; simp; omega), hzR hlt (by rw [hm]; simp; omega)]; ring)
    · have hmin : min (I₀.1 + (k + 1) + 1) cN = cN := by omega
      rw [hmin]; exact i.2

/-- For any global no-flow field `u ∈ globalNoFlowSubmodule G`, `rt0PatchCutoff G I₀ J₀ k u`
lies in `patchBubbleSubmodule G (G.patchRect I₀ J₀ (k + 1))`. -/
theorem rt0PatchCutoff_mem_patchBubble {G : NestedGrid2D} (I₀ : Fin G.coarseN1)
    (J₀ : Fin G.coarseN2) (k : ℕ) {u : RT0Space G.fineN1 G.fineN2}
    (hu : u ∈ globalNoFlowSubmodule G) :
    rt0PatchCutoff G I₀ J₀ k u ∈ patchBubbleSubmodule G (G.patchRect I₀ J₀ (k + 1)) := by
  rw [mem_globalNoFlowSubmodule_iff] at hu
  rw [mem_patchBubbleSubmodule_iff]
  refine ⟨fun i j hx ↦ ?_, fun i j hy ↦ ?_⟩
  · rw [rt0PatchCutoff_xFlux] at hx
    have hxu := hu.1 i j fun h ↦ hx (by rw [h, mul_zero])
    have hi := cutoff_node_range_of_ne_zero I₀ k (patchCutoffX G I₀ k)
      (patchCutoffX_eq_zero_of_le I₀ k) (patchCutoffX_eq_zero_of_ge I₀ k) hxu.1 hxu.2
      fun h ↦ hx (by rw [h, zero_mul, zero_mul])
    have hj := cutoff_mid_range_of_ne_zero J₀ k (patchCutoffY G J₀ k)
      (patchCutoffY_eq_zero_of_le J₀ k) (patchCutoffY_eq_zero_of_ge J₀ k)
      fun h ↦ hx (by rw [patchCutoffYMid_apply, h, mul_zero, zero_mul])
    rw [G.patchRect_i0, G.patchRect_i1, G.patchRect_j0, G.patchRect_j1]
    exact ⟨hi.1, hi.2, hj.1, hj.2⟩
  · rw [rt0PatchCutoff_yFlux] at hy
    have hyu := hu.2 i j fun h ↦ hy (by rw [h, mul_zero])
    have hi := cutoff_mid_range_of_ne_zero I₀ k (patchCutoffX G I₀ k)
      (patchCutoffX_eq_zero_of_le I₀ k) (patchCutoffX_eq_zero_of_ge I₀ k)
      fun h ↦ hy (by rw [patchCutoffXMid_apply, h, zero_mul, zero_mul])
    have hj := cutoff_node_range_of_ne_zero J₀ k (patchCutoffY G J₀ k)
      (patchCutoffY_eq_zero_of_le J₀ k) (patchCutoffY_eq_zero_of_ge J₀ k) hyu.1 hyu.2
      fun h ↦ hy (by rw [h, mul_zero, zero_mul])
    rw [G.patchRect_i0, G.patchRect_i1, G.patchRect_j0, G.patchRect_j1]
    exact ⟨hi.1, hi.2, hj.1, hj.2⟩

/-- Exact inner coincidence of `rt0PatchCutoff G I₀ J₀ k u` with `u` on every fine cell
`(i, j) ∈ (G.patchRect I₀ J₀ k).cells`. -/
theorem rt0PatchCutoff_eq_on_inner {G : NestedGrid2D} (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2)
    (k : ℕ) (u : RT0Space G.fineN1 G.fineN2) {i : Fin G.fineN1} {j : Fin G.fineN2}
    (hij : (i, j) ∈ (G.patchRect I₀ J₀ k).cells) :
    (rt0PatchCutoff G I₀ J₀ k u).xFlux i.castSucc j = u.xFlux i.castSucc j ∧
    (rt0PatchCutoff G I₀ J₀ k u).xFlux i.succ j = u.xFlux i.succ j ∧
    (rt0PatchCutoff G I₀ J₀ k u).yFlux i j.castSucc = u.yFlux i j.castSucc ∧
    (rt0PatchCutoff G I₀ J₀ k u).yFlux i j.succ = u.yFlux i j.succ ∧
    RT0Space.divOp G (rt0PatchCutoff G I₀ J₀ k u) i j = RT0Space.divOp G u i j := by
  obtain ⟨hi0, hi1, hj0, hj1⟩ := FineSubRect.mem_cells_iff.1 hij
  dsimp at hi0 hi1 hj0 hj1
  rw [G.patchRect_i0] at hi0; rw [G.patchRect_i1] at hi1
  rw [G.patchRect_j0] at hj0; rw [G.patchRect_j1] at hj1
  have hxc : patchCutoffX G I₀ k i.castSucc = 1 :=
    patchCutoffX_eq_one_of_range I₀ k (by rw [Fin.val_castSucc]; exact hi0)
      (by rw [Fin.val_castSucc]; exact hi1.le)
  have hxs : patchCutoffX G I₀ k i.succ = 1 :=
    patchCutoffX_eq_one_of_range I₀ k (by rw [Fin.val_succ]; omega)
      (by rw [Fin.val_succ]; exact hi1)
  have hyc : patchCutoffY G J₀ k j.castSucc = 1 :=
    patchCutoffY_eq_one_of_range J₀ k (by rw [Fin.val_castSucc]; exact hj0)
      (by rw [Fin.val_castSucc]; exact hj1.le)
  have hys : patchCutoffY G J₀ k j.succ = 1 :=
    patchCutoffY_eq_one_of_range J₀ k (by rw [Fin.val_succ]; omega)
      (by rw [Fin.val_succ]; exact hj1)
  have hxmid : patchCutoffXMid G I₀ k i = 1 := by rw [patchCutoffXMid_apply, hxc, hxs]; ring
  have hymid : patchCutoffYMid G J₀ k j = 1 := by rw [patchCutoffYMid_apply, hyc, hys]; ring
  have hdx : patchCutoffDX G I₀ k i = 0 := by rw [patchCutoffDX_apply, hxc, hxs]; ring
  have hdy : patchCutoffDY G J₀ k j = 0 := by rw [patchCutoffDY_apply, hyc, hys]; ring
  exact ⟨by rw [rt0PatchCutoff_xFlux, hxc, hymid]; ring,
    by rw [rt0PatchCutoff_xFlux, hxs, hymid]; ring,
    by rw [rt0PatchCutoff_yFlux, hxmid, hyc]; ring,
    by rw [rt0PatchCutoff_yFlux, hxmid, hys]; ring,
    by rw [divOp_rt0PatchCutoff, hxmid, hymid, hdx, hdy]; ring⟩

private lemma cellFluxInner_edge_scale_le (G : NestedGrid2D) (i : Fin G.fineN1) (j : Fin G.fineN2)
    (v u : RT0Space G.fineN1 G.fineN2) (c1 c2 c3 c4 : ℝ)
    (hc1 : c1 ^ 2 ≤ 1) (hc2 : c2 ^ 2 ≤ 1) (hc3 : c3 ^ 2 ≤ 1) (hc4 : c4 ^ 2 ≤ 1)
    (hv1 : v.xFlux i.castSucc j = c1 * u.xFlux i.castSucc j)
    (hv2 : v.xFlux i.succ j = c2 * u.xFlux i.succ j)
    (hv3 : v.yFlux i j.castSucc = c3 * u.yFlux i j.castSucc)
    (hv4 : v.yFlux i j.succ = c4 * u.yFlux i j.succ) :
    cellFluxInner G i j v v ≤ 3 * cellFluxInner G i j u u := by
  have hedge : v.xFlux i.castSucc j ^ 2 + v.xFlux i.succ j ^ 2 +
      v.yFlux i j.castSucc ^ 2 + v.yFlux i j.succ ^ 2 ≤
      u.xFlux i.castSucc j ^ 2 + u.xFlux i.succ j ^ 2 +
      u.yFlux i j.castSucc ^ 2 + u.yFlux i j.succ ^ 2 := by
    rw [hv1, hv2, hv3, hv4, mul_pow, mul_pow, mul_pow, mul_pow]
    nlinarith [sq_nonneg (u.xFlux i.castSucc j), sq_nonneg (u.xFlux i.succ j),
      sq_nonneg (u.yFlux i j.castSucc), sq_nonneg (u.yFlux i j.succ)]
  have hup := cellFluxInner_le_half_area_mul_edgeFluxSq G i j v
  have hlo := sixth_area_mul_edgeFluxSq_le_cellFluxInner G i j u
  have hA : 0 ≤ G.cellArea i j := (G.cellArea_pos i j).le
  have hmid : G.cellArea i j / 2 * (u.xFlux i.castSucc j ^ 2 + u.xFlux i.succ j ^ 2 +
      u.yFlux i j.castSucc ^ 2 + u.yFlux i j.succ ^ 2) =
      3 * (G.cellArea i j / 6 * (u.xFlux i.castSucc j ^ 2 + u.xFlux i.succ j ^ 2 +
        u.yFlux i j.castSucc ^ 2 + u.yFlux i j.succ ^ 2)) := by ring
  nlinarith

private lemma prod_unit_sq_le_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) : (a * b) ^ 2 ≤ 1 ∧ (1 - a * b) ^ 2 ≤ 1 := by
  have h0 : 0 ≤ a * b := mul_nonneg ha0 hb0
  have h1 : a * b ≤ 1 := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

private lemma darcyNormSqOn_rt0PatchCutoff_aux (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) {κ : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (u v : RT0Space G.fineN1 G.fineN2)
    (hcell : ∀ c ∈ T, cellFluxInner G c.1 c.2 v v ≤ 3 * cellFluxInner G c.1 c.2 u u) :
    darcyNormSqOn G T κ v ≤ 3 * darcyNormSqOn G T κ u := by
  simp only [darcyNormSqOn_eq, darcyFormOn_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc ↦ ?_
  rw [← mul_assoc, mul_comm 3, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hcell c hc) (inv_nonneg.2 (hκ c.1 c.2).le)

theorem darcyNormSqOn_rt0PatchCutoff_le (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2)
    (k : ℕ) {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (u : RT0Space G.fineN1 G.fineN2) :
    darcyNormSqOn G T κ (rt0PatchCutoff G I₀ J₀ k u) ≤ 3 * darcyNormSqOn G T κ u :=
  darcyNormSqOn_rt0PatchCutoff_aux G T hκ u _ fun c _ ↦
    cellFluxInner_edge_scale_le G c.1 c.2 _ u _ _ _ _
      (prod_unit_sq_le_one (patchCutoffX_nonneg G I₀ k _) (patchCutoffX_le_one G I₀ k _)
        (patchCutoffYMid_nonneg G J₀ k c.2) (patchCutoffYMid_le_one G J₀ k c.2)).1
      (prod_unit_sq_le_one (patchCutoffX_nonneg G I₀ k _) (patchCutoffX_le_one G I₀ k _)
        (patchCutoffYMid_nonneg G J₀ k c.2) (patchCutoffYMid_le_one G J₀ k c.2)).1
      (prod_unit_sq_le_one (patchCutoffXMid_nonneg G I₀ k c.1) (patchCutoffXMid_le_one G I₀ k c.1)
        (patchCutoffY_nonneg G J₀ k _) (patchCutoffY_le_one G J₀ k _)).1
      (prod_unit_sq_le_one (patchCutoffXMid_nonneg G I₀ k c.1) (patchCutoffXMid_le_one G I₀ k c.1)
        (patchCutoffY_nonneg G J₀ k _) (patchCutoffY_le_one G J₀ k _)).1
      (rt0PatchCutoff_xFlux G I₀ J₀ k u _ _) (rt0PatchCutoff_xFlux G I₀ J₀ k u _ _)
      (rt0PatchCutoff_yFlux G I₀ J₀ k u _ _) (rt0PatchCutoff_yFlux G I₀ J₀ k u _ _)

theorem darcyNormSqOn_sub_rt0PatchCutoff_le (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2)
    (k : ℕ) {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (u : RT0Space G.fineN1 G.fineN2) :
    darcyNormSqOn G T κ (u - rt0PatchCutoff G I₀ J₀ k u) ≤ 3 * darcyNormSqOn G T κ u :=
  darcyNormSqOn_rt0PatchCutoff_aux G T hκ u _ fun c _ ↦
    cellFluxInner_edge_scale_le G c.1 c.2 _ u _ _ _ _
      (prod_unit_sq_le_one (patchCutoffX_nonneg G I₀ k _) (patchCutoffX_le_one G I₀ k _)
        (patchCutoffYMid_nonneg G J₀ k c.2) (patchCutoffYMid_le_one G J₀ k c.2)).2
      (prod_unit_sq_le_one (patchCutoffX_nonneg G I₀ k _) (patchCutoffX_le_one G I₀ k _)
        (patchCutoffYMid_nonneg G J₀ k c.2) (patchCutoffYMid_le_one G J₀ k c.2)).2
      (prod_unit_sq_le_one (patchCutoffXMid_nonneg G I₀ k c.1) (patchCutoffXMid_le_one G I₀ k c.1)
        (patchCutoffY_nonneg G J₀ k _) (patchCutoffY_le_one G J₀ k _)).2
      (prod_unit_sq_le_one (patchCutoffXMid_nonneg G I₀ k c.1) (patchCutoffXMid_le_one G I₀ k c.1)
        (patchCutoffY_nonneg G J₀ k _) (patchCutoffY_le_one G J₀ k _)).2
      (by simp only [RT0Space.sub_xFlux, rt0PatchCutoff_xFlux]; ring)
      (by simp only [RT0Space.sub_xFlux, rt0PatchCutoff_xFlux]; ring)
      (by simp only [RT0Space.sub_yFlux, rt0PatchCutoff_yFlux]; ring)
      (by simp only [RT0Space.sub_yFlux, rt0PatchCutoff_yFlux]; ring)

private lemma divSq_weighted_cell_bound (G : NestedGrid2D) (I₀ : Fin G.coarseN1)
    (J₀ : Fin G.coarseN2) (k : ℕ) {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (u : RT0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin G.fineN2) (s α : ℝ)
    (hα : α ^ 2 ≤ 1) (hs : s = 1 ∨ s = -1) :
    G.cellArea i j * (auxWeight G κ i j)⁻¹ *
        (α * RT0Space.divOp G u i j + s *
          (patchCutoffDX G I₀ k i * patchCutoffYMid G J₀ k j * u.cellMidFlux1 i j +
            patchCutoffXMid G I₀ k i * patchCutoffDY G J₀ k j * u.cellMidFlux2 i j)) ^ 2 ≤
      2 * ((κ i j)⁻¹ * cellFluxInner G i j u u +
        G.cellArea i j * (auxWeight G κ i j)⁻¹ * (RT0Space.divOp G u i j) ^ 2) := by
  let B := patchCutoffDX G I₀ k i * patchCutoffYMid G J₀ k j * u.cellMidFlux1 i j +
    patchCutoffXMid G I₀ k i * patchCutoffDY G J₀ k j * u.cellMidFlux2 i j
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hsq1 : (α * RT0Space.divOp G u i j + s * B) ^ 2 ≤
      2 * (α * RT0Space.divOp G u i j) ^ 2 + 2 * B ^ 2 := by
    have : 0 ≤ (α * RT0Space.divOp G u i j - s * B) ^ 2 := sq_nonneg _
    have hB : (s * B) ^ 2 = B ^ 2 := by rw [mul_pow, hs_sq, one_mul]
    linarith
  have hα_div : (α * RT0Space.divOp G u i j) ^ 2 ≤ (RT0Space.divOp G u i j) ^ 2 := by
    rw [mul_pow]; nlinarith [sq_nonneg (RT0Space.divOp G u i j)]
  have hcs_grad : B ^ 2 ≤ ((patchCutoffDX G I₀ k i * patchCutoffYMid G J₀ k j) ^ 2 +
      (patchCutoffXMid G I₀ k i * patchCutoffDY G J₀ k j) ^ 2) *
      (u.cellMidFlux1 i j ^ 2 + u.cellMidFlux2 i j ^ 2) := by
    dsimp [B]
    have h0 : 0 ≤ (patchCutoffDX G I₀ k i * patchCutoffYMid G J₀ k j * u.cellMidFlux2 i j -
        patchCutoffXMid G I₀ k i * patchCutoffDY G J₀ k j * u.cellMidFlux1 i j) ^ 2 := sq_nonneg _
    linarith
  have hpou := patchCutoffDX_sq_add_patchCutoffDY_sq_le G I₀ J₀ k i j
  have hB_le : B ^ 2 ≤ pouGradSqCellAvg G i j *
      (u.cellMidFlux1 i j ^ 2 + u.cellMidFlux2 i j ^ 2) :=
    hcs_grad.trans (mul_le_mul_of_nonneg_right hpou (by positivity))
  have hw_pos : 0 < auxWeight G κ i j := auxWeight_pos G hκ i j
  have hA : 0 ≤ G.cellArea i j := (G.cellArea_pos i j).le
  have hpou_pos : 0 < pouGradSqCellAvg G i j := pouGradSqCellAvg_pos G i j
  have hκ_pos : 0 < κ i j := hκ i j
  have hB_weighted : G.cellArea i j * (auxWeight G κ i j)⁻¹ * B ^ 2 ≤
      (κ i j)⁻¹ * cellFluxInner G i j u u := by
    calc G.cellArea i j * (auxWeight G κ i j)⁻¹ * B ^ 2
        ≤ G.cellArea i j * (auxWeight G κ i j)⁻¹ *
            (pouGradSqCellAvg G i j * (u.cellMidFlux1 i j ^ 2 + u.cellMidFlux2 i j ^ 2)) :=
          mul_le_mul_of_nonneg_left hB_le (mul_nonneg hA (inv_nonneg.2 hw_pos.le))
      _ = (κ i j)⁻¹ * (G.cellArea i j * (u.cellMidFlux1 i j ^ 2 + u.cellMidFlux2 i j ^ 2)) := by
          rw [auxWeight_apply]; have h1 := hκ_pos.ne'; have h2 := hpou_pos.ne'; field_simp
      _ ≤ (κ i j)⁻¹ * cellFluxInner G i j u u :=
          mul_le_mul_of_nonneg_left (area_mul_cellMidFluxSq_le_cellFluxInner G i j u)
            (inv_nonneg.2 hκ_pos.le)
  have hcoeff : 0 ≤ G.cellArea i j * (auxWeight G κ i j)⁻¹ := mul_nonneg hA (inv_nonneg.2 hw_pos.le)
  calc G.cellArea i j * (auxWeight G κ i j)⁻¹ * (α * RT0Space.divOp G u i j + s * B) ^ 2
      ≤ G.cellArea i j * (auxWeight G κ i j)⁻¹ *
          (2 * (RT0Space.divOp G u i j) ^ 2 + 2 * B ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hcoeff
    _ = 2 * (G.cellArea i j * (auxWeight G κ i j)⁻¹ * B ^ 2 +
          G.cellArea i j * (auxWeight G κ i j)⁻¹ * (RT0Space.divOp G u i j) ^ 2) := by ring
    _ ≤ 2 * ((κ i j)⁻¹ * cellFluxInner G i j u u +
          G.cellArea i j * (auxWeight G κ i j)⁻¹ * (RT0Space.divOp G u i j) ^ 2) := by linarith

private lemma patchCutoffMid_prod_mem_Icc (G : NestedGrid2D) (I₀ : Fin G.coarseN1)
    (J₀ : Fin G.coarseN2) (k : ℕ) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    0 ≤ patchCutoffXMid G I₀ k i * patchCutoffYMid G J₀ k j ∧
      patchCutoffXMid G I₀ k i * patchCutoffYMid G J₀ k j ≤ 1 :=
  ⟨mul_nonneg (patchCutoffXMid_nonneg G I₀ k i) (patchCutoffYMid_nonneg G J₀ k j),
    by nlinarith [patchCutoffXMid_le_one G I₀ k i, patchCutoffYMid_le_one G J₀ k j,
      patchCutoffYMid_nonneg G J₀ k j]⟩

private lemma divNormSqOn_rt0PatchCutoff_aux (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2)
    (k : ℕ) {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (u v : RT0Space G.fineN1 G.fineN2) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (α : Fin G.fineN1 → Fin G.fineN2 → ℝ) (hα : ∀ c ∈ T, (α c.1 c.2) ^ 2 ≤ 1)
    (hdiv : ∀ c ∈ T, RT0Space.divOp G v c.1 c.2 = α c.1 c.2 * RT0Space.divOp G u c.1 c.2 + s *
      (patchCutoffDX G I₀ k c.1 * patchCutoffYMid G J₀ k c.2 * u.cellMidFlux1 c.1 c.2 +
        patchCutoffXMid G I₀ k c.1 * patchCutoffDY G J₀ k c.2 * u.cellMidFlux2 c.1 c.2)) :
    ∑ c ∈ T, G.cellArea c.1 c.2 * (auxWeight G κ c.1 c.2)⁻¹ * (RT0Space.divOp G v c.1 c.2) ^ 2 ≤
      2 * graphNormSqOn G T κ (auxWeight G κ) u := by
  rw [graphNormSqOn_def, darcyNormSqOn_eq, darcyFormOn_def, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun c hc ↦ (hdiv c hc) ▸
    divSq_weighted_cell_bound G I₀ J₀ k hκ u c.1 c.2 s (α c.1 c.2) (hα c hc) hs

theorem divNormSqOn_rt0PatchCutoff_le (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2)
    (k : ℕ) {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (u : RT0Space G.fineN1 G.fineN2) :
    ∑ c ∈ T, G.cellArea c.1 c.2 * (auxWeight G κ c.1 c.2)⁻¹ *
        (RT0Space.divOp G (rt0PatchCutoff G I₀ J₀ k u) c.1 c.2) ^ 2 ≤
      2 * graphNormSqOn G T κ (auxWeight G κ) u :=
  divNormSqOn_rt0PatchCutoff_aux G T I₀ J₀ k hκ u _ 1 (Or.inl rfl)
    (fun i j ↦ patchCutoffXMid G I₀ k i * patchCutoffYMid G J₀ k j)
    (fun c _ ↦ by obtain ⟨h0, h1⟩ := patchCutoffMid_prod_mem_Icc G I₀ J₀ k c.1 c.2; nlinarith)
    (fun c _ ↦ by rw [divOp_rt0PatchCutoff]; ring)

theorem divNormSqOn_sub_rt0PatchCutoff_le (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2)
    (k : ℕ) {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    (u : RT0Space G.fineN1 G.fineN2) :
    ∑ c ∈ T, G.cellArea c.1 c.2 * (auxWeight G κ c.1 c.2)⁻¹ *
        (RT0Space.divOp G (u - rt0PatchCutoff G I₀ J₀ k u) c.1 c.2) ^ 2 ≤
      2 * graphNormSqOn G T κ (auxWeight G κ) u :=
  divNormSqOn_rt0PatchCutoff_aux G T I₀ J₀ k hκ u _ (-1) (Or.inr rfl)
    (fun i j ↦ 1 - patchCutoffXMid G I₀ k i * patchCutoffYMid G J₀ k j)
    (fun c _ ↦ by obtain ⟨h0, h1⟩ := patchCutoffMid_prod_mem_Icc G I₀ J₀ k c.1 c.2; nlinarith)
    (fun c _ ↦ by simp only [map_sub, Pi.sub_apply, divOp_rt0PatchCutoff]; ring)

/-! ### 3. Constrained Spectral Cutoff and Ring Graph-Norm Stability -/

/-- Annular coarse-grid ring $K_{I_0, J_0, k + 1} \setminus K_{I_0, J_0, k}$ between layers `k`
and `k + 1`. -/
def patchRing (G : NestedGrid2D) (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2) (k : ℕ) :
    Finset (Fin G.fineN1 × Fin G.fineN2) :=
  (G.patchRect I₀ J₀ (k + 1)).cells \ (G.patchRect I₀ J₀ k).cells

lemma patchRing_def (G : NestedGrid2D) (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2) (k : ℕ) :
    patchRing G I₀ J₀ k = (G.patchRect I₀ J₀ (k + 1)).cells \ (G.patchRect I₀ J₀ k).cells := by
  rfl

lemma patchRing_disjoint_inner (G : NestedGrid2D) (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2)
    (k : ℕ) : Disjoint (G.patchRect I₀ J₀ k).cells (patchRing G I₀ J₀ k) := by
  rw [patchRing_def]
  exact Finset.disjoint_left.2 fun _ ha hb ↦ (Finset.mem_sdiff.1 hb).2 ha

lemma inner_union_patchRing (G : NestedGrid2D) (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2)
    (k : ℕ) :
    (G.patchRect I₀ J₀ k).cells ∪ patchRing G I₀ J₀ k = (G.patchRect I₀ J₀ (k + 1)).cells := by
  rw [patchRing_def]
  exact Finset.union_sdiff_of_subset (G.patchRect_cells_mono (Nat.le_succ k))

/-- Universal ring stability constant $8 + 4\Lambda^{-1}$ for `constrainedPatchCutoff`. -/
def cutoffStabilityConst (Λ : ℝ) : ℝ := 8 + 4 * Λ⁻¹

lemma cutoffStabilityConst_def (Λ : ℝ) : cutoffStabilityConst Λ = 8 + 4 * Λ⁻¹ := by rfl

lemma one_le_cutoffStabilityConst {Λ : ℝ} (hΛ : 0 ≤ Λ) : 1 ≤ cutoffStabilityConst Λ := by
  rw [cutoffStabilityConst_def]; linarith [inv_nonneg.2 hΛ]

private lemma bFormOn_sum_left {ι : Type*} (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (s : Finset ι)
    (f : ι → RT0Space G.fineN1 G.fineN2) (q : P0Space G.fineN1 G.fineN2) :
    bFormOn G T (∑ x ∈ s, f x) q = ∑ x ∈ s, bFormOn G T (f x) q := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih => rw [Finset.sum_insert has, bFormOn_add_left, ih, Finset.sum_insert has]

private lemma darcyFormOn_sum_left {ι : Type*} (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (κ : P0Space G.fineN1 G.fineN2) (s : Finset ι)
    (f : ι → RT0Space G.fineN1 G.fineN2) (u : RT0Space G.fineN1 G.fineN2) :
    darcyFormOn G T κ (∑ x ∈ s, f x) u = ∑ x ∈ s, darcyFormOn G T κ (f x) u := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, darcyFormOn_add_left, ih, Finset.sum_insert has]

private lemma darcyFormOn_sum_right {ι : Type*} (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) (κ : P0Space G.fineN1 G.fineN2)
    (u : RT0Space G.fineN1 G.fineN2) (s : Finset ι) (f : ι → RT0Space G.fineN1 G.fineN2) :
    darcyFormOn G T κ u (∑ x ∈ s, f x) = ∑ x ∈ s, darcyFormOn G T κ u (f x) := by
  simp_rw [darcyFormOn_symm G T κ u, darcyFormOn_sum_left]

/-- Constrained spectral patch cutoff map $\mathcal{C}_{I_0, J_0, k} : V_h \to V_h$,
removing the high-mode divergence remainder from `rt0PatchCutoff` via `localSpectralLift`. -/
def constrainedPatchCutoff (G : NestedGrid2D) (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2)
    (k : ℕ) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ)
    (u : RT0Space G.fineN1 G.fineN2) : RT0Space G.fineN1 G.fineN2 :=
  let v0 := rt0PatchCutoff G I₀ J₀ k u
  let q0 : P0Space G.fineN1 G.fineN2 := fun i j ↦ (w i j)⁻¹ * RT0Space.divOp G v0 i j
  v0 - ∑ p : Fin G.coarseN1 × Fin G.coarseN2,
    localSpectralLift G p.1 p.2 κ w Jcount (q0 - sProj G κ w Jcount q0)

theorem constrainedPatchCutoff_def (G : NestedGrid2D) (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2)
    (k : ℕ) (κ w : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) (u : RT0Space G.fineN1 G.fineN2) :
    constrainedPatchCutoff G I₀ J₀ k κ w Jcount u =
      let v0 := rt0PatchCutoff G I₀ J₀ k u
      let q0 : P0Space G.fineN1 G.fineN2 := fun i j ↦ (w i j)⁻¹ * RT0Space.divOp G v0 i j
      v0 - ∑ p : Fin G.coarseN1 × Fin G.coarseN2,
        localSpectralLift G p.1 p.2 κ w Jcount (q0 - sProj G κ w Jcount q0) := by rfl

/-- Weak divergence identity: for all `r ∈ Q_h`,
$b_{\Omega}(\mathcal{C}_\eta u, r) = s_{\Omega}(w; \pi_s(w^{-1}\mathrm{div}_h(\mathcal{I}_\eta u)),
r)$. -/
theorem bFormOn_constrainedPatchCutoff_eq {G : NestedGrid2D} (I₀ : Fin G.coarseN1)
    (J₀ : Fin G.coarseN2) (k : ℕ) {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    (u : RT0Space G.fineN1 G.fineN2) (r : P0Space G.fineN1 G.fineN2) :
    bFormOn G G.fullCells (constrainedPatchCutoff G I₀ J₀ k κ w Jcount u) r =
      sFormOn G w G.fullCells (sProj G κ w Jcount (fun i j ↦
        (w i j)⁻¹ * RT0Space.divOp G (rt0PatchCutoff G I₀ J₀ k u) i j)) r := by
  let v0 := rt0PatchCutoff G I₀ J₀ k u
  let q0 : P0Space G.fineN1 G.fineN2 := fun i j ↦ (w i j)⁻¹ * RT0Space.divOp G v0 i j
  have hproj0 : sProj G κ w Jcount (q0 - sProj G κ w Jcount q0) = 0 := by
    rw [map_sub, sProj_idem hκ hw, sub_self]
  have hbv : bFormOn G G.fullCells v0 r = sFormOn G w G.fullCells q0 r := by
    rw [bFormOn_def, sFormOn_def]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hwc := (hw c.1 c.2).ne'; dsimp [q0]; field_simp
  have hblift : bFormOn G G.fullCells (∑ p : Fin G.coarseN1 × Fin G.coarseN2,
        localSpectralLift G p.1 p.2 κ w Jcount (q0 - sProj G κ w Jcount q0)) r =
      sFormOn G w G.fullCells (q0 - sProj G κ w Jcount q0) r := by
    rw [bFormOn_sum_left, sFormOn_fullCells_eq_sum_coarseRect]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsub : (G.coarseRect p.1 p.2).cells ⊆ G.fullCells := by
      rw [← G.biUnion_coarseRect_cells]
      exact Finset.subset_biUnion_of_mem
        (fun x : Fin G.coarseN1 × Fin G.coarseN2 ↦ (G.coarseRect x.1 x.2).cells)
        (Finset.mem_univ p)
    rw [bFormOn_eq_of_mem_patchBubble hsub
      (localSpectralLift_mem_patchBubble G p.1 p.2 κ w Jcount _)]
    exact bFormOn_localSpectralLift_of_sProj_eq_zero p.1 p.2 hκ hw hJ hproj0 r
  rw [constrainedPatchCutoff_def, bFormOn_sub_left, hblift, hbv, sFormOn_sub_left]
  change sFormOn G w G.fullCells q0 r -
      (sFormOn G w G.fullCells q0 r - sFormOn G w G.fullCells (sProj G κ w Jcount q0) r) = _
  ring

/-- Pointwise divergence formula:
$\mathrm{div}_h(\mathcal{C}_\eta u) = w\,\pi_s(w^{-1}\,\mathrm{div}_h(\mathcal{I}_\eta u))$. -/
theorem divOp_constrainedPatchCutoff_eq {G : NestedGrid2D} (I₀ : Fin G.coarseN1)
    (J₀ : Fin G.coarseN2) (k : ℕ) {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    (u : RT0Space G.fineN1 G.fineN2) (i : Fin G.fineN1) (j : Fin G.fineN2) :
    RT0Space.divOp G (constrainedPatchCutoff G I₀ J₀ k κ w Jcount u) i j =
      w i j * sProj G κ w Jcount (fun a b ↦
        (w a b)⁻¹ * RT0Space.divOp G (rt0PatchCutoff G I₀ J₀ k u) a b) i j := by
  classical
  let r : P0Space G.fineN1 G.fineN2 := fun a b ↦ if (a, b) = (i, j) then 1 else 0
  have hb := bFormOn_constrainedPatchCutoff_eq I₀ J₀ k hκ hw hJ u r
  have hsum (f : Fin G.fineN1 → Fin G.fineN2 → ℝ) :
      ∑ c ∈ G.fullCells, f c.1 c.2 * r c.1 c.2 = f i j := by
    have h1 : ∀ c ∈ G.fullCells, f c.1 c.2 * r c.1 c.2 =
        if c = (i, j) then f i j else 0 := fun c _ ↦ by
      dsimp [r]; split_ifs with h
      · rw [(Prod.ext_iff.1 h).1, (Prod.ext_iff.1 h).2, mul_one]
      · ring
    rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
    simp
  rw [bFormOn_def, sFormOn_def] at hb
  have hL := hsum fun a b ↦ G.cellArea a b *
    RT0Space.divOp G (constrainedPatchCutoff G I₀ J₀ k κ w Jcount u) a b
  have hR := hsum fun a b ↦ G.cellArea a b * w a b *
    sProj G κ w Jcount (fun x y ↦ (w x y)⁻¹ * RT0Space.divOp G (rt0PatchCutoff G I₀ J₀ k u) x y) a b
  rw [hL, hR] at hb
  exact mul_left_cancel₀ (G.cellArea_pos i j).ne' (by linarith)

/-- `constrainedPatchCutoff` maps every global no-flow field `u ∈ globalNoFlowSubmodule G`
into `divOrthSubmodule G κ w Jcount`. -/
theorem constrainedPatchCutoff_mem_divOrthSubmodule {G : NestedGrid2D} (I₀ : Fin G.coarseN1)
    (J₀ : Fin G.coarseN2) (k : ℕ) {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    {u : RT0Space G.fineN1 G.fineN2} (hu : u ∈ globalNoFlowSubmodule G) :
    constrainedPatchCutoff G I₀ J₀ k κ w Jcount u ∈ divOrthSubmodule G κ w Jcount := by
  rw [mem_divOrthSubmodule_iff]
  refine ⟨?_, fun r hr ↦ ?_⟩
  · rw [constrainedPatchCutoff_def]
    exact (globalNoFlowSubmodule G).sub_mem
      (patchBubbleSubmodule_le_globalNoFlowSubmodule G _
        (rt0PatchCutoff_mem_patchBubble I₀ J₀ k hu))
      (Submodule.sum_mem _ fun p _ ↦ patchBubbleSubmodule_le_globalNoFlowSubmodule G _
        (localSpectralLift_mem_patchBubble G p.1 p.2 κ w Jcount _))
  · rw [bFormOn_constrainedPatchCutoff_eq I₀ J₀ k hκ hw hJ u r, sFormOn_symm_sProj, hr,
      sFormOn_zero_right]

private def ringBlocks (G : NestedGrid2D) (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2)
    (k : ℕ) : Finset (Fin G.coarseN1 × Fin G.coarseN2) :=
  Finset.univ.filter fun p ↦ (G.coarseRect p.1 p.2).cells ⊆ patchRing G I₀ J₀ k

private lemma coarseRect_subset_patchRect_of_bounds {G : NestedGrid2D} (I₀ : Fin G.coarseN1)
    (J₀ : Fin G.coarseN2) (k : ℕ) {p : Fin G.coarseN1 × Fin G.coarseN2}
    (h1 : I₀.1 - k ≤ p.1.1 ∧ p.1.1 < min (I₀.1 + k + 1) G.coarseN1 ∧
      J₀.1 - k ≤ p.2.1 ∧ p.2.1 < min (J₀.1 + k + 1) G.coarseN2) :
    (G.coarseRect p.1 p.2).cells ⊆ (G.patchRect I₀ J₀ k).cells := by
  intro c hc
  obtain ⟨hcol, hrow⟩ := (G.mem_coarseRect_cells_iff p.1 p.2 c.1 c.2).1 hc
  have hcx : c.1.1 / G.subN1 = p.1.1 := by simpa [G.coarseColOfFine_val] using congrArg Fin.val hcol
  have hcy : c.2.1 / G.subN2 = p.2.1 := by simpa [G.coarseRowOfFine_val] using congrArg Fin.val hrow
  rw [FineSubRect.mem_cells_iff, G.patchRect_i0, G.patchRect_i1, G.patchRect_j0, G.patchRect_j1]
  exact ⟨(Nat.mul_le_mul_right _ h1.1).trans (hcx ▸ Nat.div_mul_le_self c.1.1 G.subN1),
    (Nat.div_lt_iff_lt_mul G.subN1_pos).1 (hcx ▸ h1.2.1),
    (Nat.mul_le_mul_right _ h1.2.2.1).trans (hcy ▸ Nat.div_mul_le_self c.2.1 G.subN2),
    (Nat.div_lt_iff_lt_mul G.subN2_pos).1 (hcy ▸ h1.2.2.2)⟩

private lemma coarseRect_cases_patch (G : NestedGrid2D) (I₀ : Fin G.coarseN1)
    (J₀ : Fin G.coarseN2) (k : ℕ) (p : Fin G.coarseN1 × Fin G.coarseN2) :
    (G.coarseRect p.1 p.2).cells ⊆ (G.patchRect I₀ J₀ k).cells ∨
    Disjoint (G.coarseRect p.1 p.2).cells (G.patchRect I₀ J₀ (k + 1)).cells ∨
    p ∈ ringBlocks G I₀ J₀ k := by
  have hbox : ∀ {m : ℕ} {c : Fin G.fineN1 × Fin G.fineN2},
      c ∈ (G.coarseRect p.1 p.2).cells → c ∈ (G.patchRect I₀ J₀ m).cells →
      I₀.1 - m ≤ p.1.1 ∧ p.1.1 < min (I₀.1 + m + 1) G.coarseN1 ∧
      J₀.1 - m ≤ p.2.1 ∧ p.2.1 < min (J₀.1 + m + 1) G.coarseN2 := by
    intro m c hc hcm
    obtain ⟨hcol, hrow⟩ := (G.mem_coarseRect_cells_iff p.1 p.2 c.1 c.2).1 hc
    have hcx : c.1.1 / G.subN1 = p.1.1 := by
      simpa [G.coarseColOfFine_val] using congrArg Fin.val hcol
    have hcy : c.2.1 / G.subN2 = p.2.1 := by
      simpa [G.coarseRowOfFine_val] using congrArg Fin.val hrow
    rw [FineSubRect.mem_cells_iff, G.patchRect_i0, G.patchRect_i1,
      G.patchRect_j0, G.patchRect_j1] at hcm
    exact ⟨hcx ▸ (Nat.le_div_iff_mul_le G.subN1_pos).2 hcm.1,
      hcx ▸ (Nat.div_lt_iff_lt_mul G.subN1_pos).2 hcm.2.1,
      hcy ▸ (Nat.le_div_iff_mul_le G.subN2_pos).2 hcm.2.2.1,
      hcy ▸ (Nat.div_lt_iff_lt_mul G.subN2_pos).2 hcm.2.2.2⟩
  by_cases h1 : I₀.1 - k ≤ p.1.1 ∧ p.1.1 < min (I₀.1 + k + 1) G.coarseN1 ∧
      J₀.1 - k ≤ p.2.1 ∧ p.2.1 < min (J₀.1 + k + 1) G.coarseN2
  · exact Or.inl (coarseRect_subset_patchRect_of_bounds I₀ J₀ k h1)
  · by_cases h2 : I₀.1 - (k + 1) ≤ p.1.1 ∧ p.1.1 < min (I₀.1 + (k + 1) + 1) G.coarseN1 ∧
        J₀.1 - (k + 1) ≤ p.2.1 ∧ p.2.1 < min (J₀.1 + (k + 1) + 1) G.coarseN2
    · exact Or.inr (Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun c hc ↦
        Finset.mem_sdiff.2 ⟨coarseRect_subset_patchRect_of_bounds I₀ J₀ (k + 1) h2 hc,
          fun hc1 ↦ h1 (hbox hc hc1)⟩⟩))
    · exact Or.inr (Or.inl (Finset.disjoint_left.2 fun c hc hc1 ↦ h2 (hbox hc hc1)))

private lemma patchRing_eq_biUnion_ringBlocks (G : NestedGrid2D) (I₀ : Fin G.coarseN1)
    (J₀ : Fin G.coarseN2) (k : ℕ) :
    patchRing G I₀ J₀ k =
      (ringBlocks G I₀ J₀ k).biUnion fun p ↦ (G.coarseRect p.1 p.2).cells := by
  ext c; constructor
  · intro hc
    have hfull : c ∈ G.fullCells := by simp
    rw [← G.biUnion_coarseRect_cells, Finset.mem_biUnion] at hfull
    obtain ⟨p, _, hp⟩ := hfull
    refine Finset.mem_biUnion.2 ⟨p, ?_, hp⟩
    rcases coarseRect_cases_patch G I₀ J₀ k p with hsub | hdisj | hring
    · exact absurd (hsub hp) (Finset.mem_sdiff.1 hc).2
    · exact absurd (Finset.mem_sdiff.1 hc).1 (Finset.disjoint_left.1 hdisj hp)
    · exact hring
  · intro hc
    rw [Finset.mem_biUnion] at hc
    obtain ⟨p, hp, hpc⟩ := hc
    exact (Finset.mem_filter.1 hp).2 hpc

private lemma restrictPressure_q0_sub_sProj_eq_zero {G : NestedGrid2D} (I₀ : Fin G.coarseN1)
    (J₀ : Fin G.coarseN2) (k : ℕ) {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} {u : RT0Space G.fineN1 G.fineN2}
    (hu : u ∈ divOrthSubmodule G κ w Jcount) {p : Fin G.coarseN1 × Fin G.coarseN2}
    (hp : p ∉ ringBlocks G I₀ J₀ k) :
    let q0 : P0Space G.fineN1 G.fineN2 := fun i j ↦
      (w i j)⁻¹ * RT0Space.divOp G (rt0PatchCutoff G I₀ J₀ k u) i j
    restrictPressure G (G.coarseRect p.1 p.2) (q0 - sProj G κ w Jcount q0) = 0 := by
  intro q0
  have hmem_orth := (mem_divOrthSubmodule_iff_inv_mul_divOp_mem hκ hw).1 hu
  let qu : P0Space G.fineN1 G.fineN2 := fun i j ↦ (w i j)⁻¹ * RT0Space.divOp G u i j
  rcases coarseRect_cases_patch G I₀ J₀ k p with hsub | hdisj | hring
  · have hres_eq : restrictPressure G (G.coarseRect p.1 p.2) q0 =
        restrictPressure G (G.coarseRect p.1 p.2) qu := by
      ext i j; simp only [restrictPressure_apply]; split_ifs with hc
      · dsimp [q0, qu]; rw [(rt0PatchCutoff_eq_on_inner I₀ J₀ k u (hsub hc)).2.2.2.2]
      · rfl
    have hs_eq : restrictPressure G (G.coarseRect p.1 p.2) (sProj G κ w Jcount q0) =
        restrictPressure G (G.coarseRect p.1 p.2) qu := by
      rw [restrictPressure_sProj_coarseRect, hres_eq, ← restrictPressure_sProj_coarseRect,
        sProj_eq_self_of_mem hκ hw hmem_orth.2]
    rw [map_sub, hres_eq, hs_eq, sub_self]
  · have hv0_pb := rt0PatchCutoff_mem_patchBubble I₀ J₀ k hmem_orth.1
    have hres_eq : restrictPressure G (G.coarseRect p.1 p.2) q0 = 0 := by
      ext i j; simp only [restrictPressure_apply, Pi.zero_apply]; split_ifs with hc
      · dsimp [q0]
        rw [divOp_eq_zero_of_not_mem_patchBubble hv0_pb (Finset.disjoint_left.1 hdisj hc),
          mul_zero]
      · rfl
    rw [map_sub, hres_eq, restrictPressure_sProj_coarseRect, hres_eq, map_zero, sub_zero]
  · exact absurd hring hp

private lemma localSpectralLift_eq_zero_of_not_mem_ringBlocks {G : NestedGrid2D}
    (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2) (k : ℕ) {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    {u : RT0Space G.fineN1 G.fineN2} (hu : u ∈ divOrthSubmodule G κ w Jcount)
    {p : Fin G.coarseN1 × Fin G.coarseN2} (hp : p ∉ ringBlocks G I₀ J₀ k) :
    let q0 : P0Space G.fineN1 G.fineN2 := fun i j ↦
      (w i j)⁻¹ * RT0Space.divOp G (rt0PatchCutoff G I₀ J₀ k u) i j
    localSpectralLift G p.1 p.2 κ w Jcount (q0 - sProj G κ w Jcount q0) = 0 := by
  intro q0
  have hproj0 : sProj G κ w Jcount (q0 - sProj G κ w Jcount q0) = 0 := by
    rw [map_sub, sProj_idem hκ hw, sub_self]
  have hres_zero := restrictPressure_q0_sub_sProj_eq_zero I₀ J₀ k hκ hw hu hp
  have hs0 : sFormOn G w (G.coarseRect p.1 p.2).cells (q0 - sProj G κ w Jcount q0)
      (q0 - sProj G κ w Jcount q0) = 0 := by
    rw [← sFormOn_restrictPressure_left, hres_zero, sFormOn_zero_left]
  have hle := darcyNormSqOn_localSpectralLift_le p.1 p.2 hκ hw hJ (spectralGap_pos hκ hw hJ)
    (fun _ hm ↦ spectralGap_le_localEigenval κ w Jcount p.1 p.2 hm) hproj0
  rw [hs0, mul_zero] at hle
  by_contra hne
  exact absurd hle (not_le.2 (darcyNormSqOn_pos_of_mem_patchBubble hκ
    (localSpectralLift_mem_patchBubble G p.1 p.2 κ w Jcount _) hne))

private lemma sum_localSpectralLift_cutoff_eq_sum_ringBlocks {G : NestedGrid2D}
    (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2) (k : ℕ) {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    {u : RT0Space G.fineN1 G.fineN2} (hu : u ∈ divOrthSubmodule G κ w Jcount) :
    (∑ p : Fin G.coarseN1 × Fin G.coarseN2,
        localSpectralLift G p.1 p.2 κ w Jcount
          ((fun i j ↦ (w i j)⁻¹ * RT0Space.divOp G (rt0PatchCutoff G I₀ J₀ k u) i j) -
            sProj G κ w Jcount
              (fun i j ↦ (w i j)⁻¹ * RT0Space.divOp G (rt0PatchCutoff G I₀ J₀ k u) i j))) =
      ∑ p ∈ ringBlocks G I₀ J₀ k,
        localSpectralLift G p.1 p.2 κ w Jcount
          ((fun i j ↦ (w i j)⁻¹ * RT0Space.divOp G (rt0PatchCutoff G I₀ J₀ k u) i j) -
            sProj G κ w Jcount
              (fun i j ↦ (w i j)⁻¹ * RT0Space.divOp G (rt0PatchCutoff G I₀ J₀ k u) i j)) := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦
    localSpectralLift_eq_zero_of_not_mem_ringBlocks I₀ J₀ k hκ hw hJ hu hp

/-- When `u ∈ divOrthSubmodule G κ w Jcount`, `constrainedPatchCutoff G I₀ J₀ k κ w Jcount u`
lies in `patchBubbleSubmodule G (G.patchRect I₀ J₀ (k + 1))`. -/
theorem constrainedPatchCutoff_mem_patchBubble {G : NestedGrid2D} (I₀ : Fin G.coarseN1)
    (J₀ : Fin G.coarseN2) (k : ℕ) {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    {u : RT0Space G.fineN1 G.fineN2} (hu : u ∈ divOrthSubmodule G κ w Jcount) :
    constrainedPatchCutoff G I₀ J₀ k κ w Jcount u ∈
      patchBubbleSubmodule G (G.patchRect I₀ J₀ (k + 1)) := by
  rw [constrainedPatchCutoff_def]; dsimp only
  rw [sum_localSpectralLift_cutoff_eq_sum_ringBlocks I₀ J₀ k hκ hw hJ hu]
  refine (patchBubbleSubmodule G (G.patchRect I₀ J₀ (k + 1))).sub_mem
    (rt0PatchCutoff_mem_patchBubble I₀ J₀ k (mem_divOrthSubmodule_iff.1 hu).1)
    (Submodule.sum_mem _ fun p hp ↦ ?_)
  have hmem := (Finset.mem_sdiff.1 ((Finset.mem_filter.1 hp).2
    (G.mem_coarseRect_fineIdx p.1 p.2 ⟨0, G.subN1_pos⟩ ⟨0, G.subN2_pos⟩))).1
  obtain ⟨h1, h2, h3, h4⟩ := FineSubRect.mem_cells_iff.1 hmem
  rw [G.fineColIdx_val] at h1 h2; rw [G.fineRowIdx_val] at h3 h4
  dsimp only at h1 h2 h3 h4; rw [add_zero] at h1 h2 h3 h4
  have hmono : patchBubbleSubmodule G (G.coarseRect p.1 p.2) ≤
      patchBubbleSubmodule G (G.patchRect I₀ J₀ (k + 1)) := by
    refine patchBubbleSubmodule_mono (by rw [G.coarseRect_i0]; exact h1) ?_
      (by rw [G.coarseRect_j0]; exact h3) ?_
    · rw [G.coarseRect_i1, G.patchRect_i1]; rw [G.patchRect_i1] at h2
      exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right h2)
    · rw [G.coarseRect_j1, G.patchRect_j1]; rw [G.patchRect_j1] at h4
      exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right h4)
  exact hmono (localSpectralLift_mem_patchBubble G p.1 p.2 κ w Jcount _)

private lemma edgeFlux_eq_zero_of_not_mem {G : NestedGrid2D} {S : FineSubRect G}
    {v : RT0Space G.fineN1 G.fineN2} (hv : v ∈ patchBubbleSubmodule G S)
    {c : Fin G.fineN1 × Fin G.fineN2} (hc : c ∉ S.cells) :
    v.xFlux c.1.castSucc c.2 = 0 ∧ v.xFlux c.1.succ c.2 = 0 ∧
      v.yFlux c.1 c.2.castSucc = 0 ∧ v.yFlux c.1 c.2.succ = 0 := by
  rw [mem_patchBubbleSubmodule_iff] at hv
  simp only [FineSubRect.mem_cells_iff, not_and, not_lt] at hc
  refine ⟨by_contra fun h ↦ ?_, by_contra fun h ↦ ?_, by_contra fun h ↦ ?_, by_contra fun h ↦ ?_⟩
  · obtain ⟨a, b, _, _⟩ := hv.1 _ _ h; simp only [Fin.val_castSucc] at a b; omega
  · obtain ⟨a, b, _, _⟩ := hv.1 _ _ h; simp only [Fin.val_succ] at a b; omega
  · obtain ⟨_, _, c1, d1⟩ := hv.2 _ _ h; simp only [Fin.val_castSucc] at c1 d1; omega
  · obtain ⟨_, _, c1, d1⟩ := hv.2 _ _ h; simp only [Fin.val_succ] at c1 d1; omega

private lemma sum_rt0_xFlux {ι : Type*} {N1 N2 : ℕ} (s : Finset ι) (f : ι → RT0Space N1 N2)
    (i : Fin (N1 + 1)) (j : Fin N2) :
    (∑ p ∈ s, f p).xFlux i j = ∑ p ∈ s, (f p).xFlux i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, RT0Space.add_xFlux, ih]

private lemma sum_rt0_yFlux {ι : Type*} {N1 N2 : ℕ} (s : Finset ι) (f : ι → RT0Space N1 N2)
    (i : Fin N1) (j : Fin (N2 + 1)) :
    (∑ p ∈ s, f p).yFlux i j = ∑ p ∈ s, (f p).yFlux i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, RT0Space.add_yFlux, ih]

/-- Exact inner coincidence: when `u ∈ divOrthSubmodule G κ w Jcount`,
`u - constrainedPatchCutoff G I₀ J₀ k κ w Jcount u` has zero graph norm on
`(G.patchRect I₀ J₀ k).cells`. -/
theorem graphNormSqOn_inner_sub_constrainedPatchCutoff_eq_zero {G : NestedGrid2D}
    (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2) (k : ℕ) {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    {u : RT0Space G.fineN1 G.fineN2} (hu : u ∈ divOrthSubmodule G κ w Jcount) :
    graphNormSqOn G (G.patchRect I₀ J₀ k).cells κ w
      (u - constrainedPatchCutoff G I₀ J₀ k κ w Jcount u) = 0 := by
  let q0 : P0Space G.fineN1 G.fineN2 :=
    fun i j ↦ (w i j)⁻¹ * RT0Space.divOp G (rt0PatchCutoff G I₀ J₀ k u) i j
  let liftFn : Fin G.coarseN1 × Fin G.coarseN2 → RT0Space G.fineN1 G.fineN2 :=
    fun p ↦ localSpectralLift G p.1 p.2 κ w Jcount (q0 - sProj G κ w Jcount q0)
  have hlift_sum := sum_localSpectralLift_cutoff_eq_sum_ringBlocks I₀ J₀ k hκ hw hJ hu
  have hsub_eq : u - constrainedPatchCutoff G I₀ J₀ k κ w Jcount u =
      u - (rt0PatchCutoff G I₀ J₀ k u - ∑ p ∈ ringBlocks G I₀ J₀ k, liftFn p) := by
    rw [constrainedPatchCutoff_def]; dsimp only; rw [hlift_sum]
  have hcell : ∀ c ∈ (G.patchRect I₀ J₀ k).cells,
      cellFluxInner G c.1 c.2 (u - constrainedPatchCutoff G I₀ J₀ k κ w Jcount u)
        (u - constrainedPatchCutoff G I₀ J₀ k κ w Jcount u) = 0 ∧
      RT0Space.divOp G (u - constrainedPatchCutoff G I₀ J₀ k κ w Jcount u) c.1 c.2 = 0 := by
    intro c hc
    have hinner := rt0PatchCutoff_eq_on_inner I₀ J₀ k u hc
    have hlift_zero : ∀ p ∈ ringBlocks G I₀ J₀ k,
        (liftFn p).xFlux c.1.castSucc c.2 = 0 ∧ (liftFn p).xFlux c.1.succ c.2 = 0 ∧
        (liftFn p).yFlux c.1 c.2.castSucc = 0 ∧ (liftFn p).yFlux c.1 c.2.succ = 0 := fun p hp ↦
      edgeFlux_eq_zero_of_not_mem (localSpectralLift_mem_patchBubble G p.1 p.2 κ w Jcount _)
        fun hc2 ↦ (Finset.mem_sdiff.1 ((Finset.mem_filter.1 hp).2 hc2)).2 hc
    have hx1 : (u - constrainedPatchCutoff G I₀ J₀ k κ w Jcount u).xFlux c.1.castSucc c.2 = 0 := by
      rw [hsub_eq]; simp only [RT0Space.sub_xFlux]
      rw [hinner.1, sum_rt0_xFlux, Finset.sum_eq_zero fun p hp ↦ (hlift_zero p hp).1]; ring
    have hx2 : (u - constrainedPatchCutoff G I₀ J₀ k κ w Jcount u).xFlux c.1.succ c.2 = 0 := by
      rw [hsub_eq]; simp only [RT0Space.sub_xFlux]
      rw [hinner.2.1, sum_rt0_xFlux, Finset.sum_eq_zero fun p hp ↦ (hlift_zero p hp).2.1]; ring
    have hy1 : (u - constrainedPatchCutoff G I₀ J₀ k κ w Jcount u).yFlux c.1 c.2.castSucc = 0 := by
      rw [hsub_eq]; simp only [RT0Space.sub_yFlux]
      rw [hinner.2.2.1, sum_rt0_yFlux, Finset.sum_eq_zero fun p hp ↦ (hlift_zero p hp).2.2.1]; ring
    have hy2 : (u - constrainedPatchCutoff G I₀ J₀ k κ w Jcount u).yFlux c.1 c.2.succ = 0 := by
      rw [hsub_eq]; simp only [RT0Space.sub_yFlux]
      rw [hinner.2.2.2.1, sum_rt0_yFlux, Finset.sum_eq_zero fun p hp ↦ (hlift_zero p hp).2.2.2]
      ring
    refine ⟨(cellFluxInner_self_eq_zero_iff G c.1 c.2 _).2 ⟨hx1, hx2, hy1, hy2⟩, ?_⟩
    rw [RT0Space.divOp_apply, hx1, hx2, hy1, hy2]; simp
  rw [graphNormSqOn_def, darcyNormSqOn_eq, darcyFormOn_def]
  rw [Finset.sum_eq_zero fun c hc ↦ by rw [(hcell c hc).1, mul_zero],
    Finset.sum_eq_zero fun c hc ↦ by rw [(hcell c hc).2]; ring, add_zero]

private lemma sFormOn_fullCells_restrictPressure_both {G : NestedGrid2D} (S : FineSubRect G)
    (w r : P0Space G.fineN1 G.fineN2) :
    sFormOn G w G.fullCells (restrictPressure G S r) (restrictPressure G S r) =
      sFormOn G w S.cells r r := by
  simp only [sFormOn_def]
  rw [← Finset.sum_subset (show S.cells ⊆ G.fullCells from fun c _ ↦ by simp)]
  · exact Finset.sum_congr rfl fun c hc ↦ by simp [hc]
  · intro c _ hc; simp [hc]

private lemma sFormOn_coarseRect_sProj_add_sub_sProj {G : NestedGrid2D}
    (p : Fin G.coarseN1 × Fin G.coarseN2) {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) (q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w (G.coarseRect p.1 p.2).cells q q =
      sFormOn G w (G.coarseRect p.1 p.2).cells (sProj G κ w Jcount q) (sProj G κ w Jcount q) +
        sFormOn G w (G.coarseRect p.1 p.2).cells (q - sProj G κ w Jcount q)
          (q - sProj G κ w Jcount q) := by
  have hpy := sFormOn_eq_sProj_add_sub_sProj hκ hw Jcount
    (restrictPressure G (G.coarseRect p.1 p.2) q)
  have hsub_eq : sProj G κ w Jcount (restrictPressure G (G.coarseRect p.1 p.2) q) =
      restrictPressure G (G.coarseRect p.1 p.2) (sProj G κ w Jcount q) :=
    sProj_restrictPressure_eq_restrictPressure_sProj_of_isCoarseAligned
      (isCoarseAligned_coarseRect G p.1 p.2) κ w Jcount q
  rw [hsub_eq, ← map_sub] at hpy
  simpa only [sFormOn_fullCells_restrictPressure_both] using hpy

private lemma sFormOn_patchRing_sProj_le {G : NestedGrid2D} (I₀ : Fin G.coarseN1)
    (J₀ : Fin G.coarseN2) (k : ℕ) {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) (q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w (patchRing G I₀ J₀ k) (sProj G κ w Jcount q) (sProj G κ w Jcount q) ≤
      sFormOn G w (patchRing G I₀ J₀ k) q q := by
  rw [patchRing_eq_biUnion_ringBlocks,
    sFormOn_biUnion_disjoint G w _ _ (fun _ _ _ _ hne ↦ G.coarseRect_cells_disjoint hne),
    sFormOn_biUnion_disjoint G w _ _ (fun _ _ _ _ hne ↦ G.coarseRect_cells_disjoint hne)]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  linarith [sFormOn_coarseRect_sProj_add_sub_sProj p hκ hw Jcount q,
    sFormOn_self_nonneg G (fun i j ↦ (hw i j).le) (G.coarseRect p.1 p.2).cells
      (q - sProj G κ w Jcount q)]

private lemma sFormOn_patchRing_sub_sProj_le {G : NestedGrid2D} (I₀ : Fin G.coarseN1)
    (J₀ : Fin G.coarseN2) (k : ℕ) {κ w : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (hw : ∀ i j, 0 < w i j)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) (q : P0Space G.fineN1 G.fineN2) :
    sFormOn G w (patchRing G I₀ J₀ k) (q - sProj G κ w Jcount q) (q - sProj G κ w Jcount q) ≤
      sFormOn G w (patchRing G I₀ J₀ k) q q := by
  rw [patchRing_eq_biUnion_ringBlocks,
    sFormOn_biUnion_disjoint G w _ _ (fun _ _ _ _ hne ↦ G.coarseRect_cells_disjoint hne),
    sFormOn_biUnion_disjoint G w _ _ (fun _ _ _ _ hne ↦ G.coarseRect_cells_disjoint hne)]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  linarith [sFormOn_coarseRect_sProj_add_sub_sProj p hκ hw Jcount q,
    sFormOn_self_nonneg G (fun i j ↦ (hw i j).le) (G.coarseRect p.1 p.2).cells
      (sProj G κ w Jcount q)]

private lemma darcyFormOn_coarseRect_localSpectralLift_eq_zero {G : NestedGrid2D}
    (p : Fin G.coarseN1 × Fin G.coarseN2) {x : Fin G.coarseN1 × Fin G.coarseN2} (hne : x ≠ p)
    (κ w : P0Space G.fineN1 G.fineN2) (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ)
    (q : P0Space G.fineN1 G.fineN2) (u : RT0Space G.fineN1 G.fineN2) :
    darcyFormOn G (G.coarseRect p.1 p.2).cells κ
      (localSpectralLift G x.1 x.2 κ w Jcount q) u = 0 := by
  rw [darcyFormOn_def]; refine Finset.sum_eq_zero fun c hc ↦ ?_
  rw [cellFluxInner_eq_zero_of_not_mem_patchBubble_left
    (localSpectralLift_mem_patchBubble G x.1 x.2 κ w Jcount q) u
    (Finset.disjoint_left.1 (G.coarseRect_cells_disjoint hne.symm) hc), mul_zero]

private lemma darcyNormSqOn_patchRing_lift_le {G : NestedGrid2D} (I₀ : Fin G.coarseN1)
    (J₀ : Fin G.coarseN2) (k : ℕ) {κ : P0Space G.fineN1 G.fineN2} (hκ : ∀ i j, 0 < κ i j)
    {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ} (hJ : ∀ I J, 1 ≤ Jcount I J)
    {u : RT0Space G.fineN1 G.fineN2} (hu : u ∈ divOrthSubmodule G κ (auxWeight G κ) Jcount) :
    let w := auxWeight G κ
    let v0 := rt0PatchCutoff G I₀ J₀ k u
    let q0 : P0Space G.fineN1 G.fineN2 := fun i j ↦ (w i j)⁻¹ * RT0Space.divOp G v0 i j
    let lift := ∑ p : Fin G.coarseN1 × Fin G.coarseN2,
      localSpectralLift G p.1 p.2 κ w Jcount (q0 - sProj G κ w Jcount q0)
    darcyNormSqOn G (patchRing G I₀ J₀ k) κ lift ≤
      (spectralGap G κ w Jcount)⁻¹ *
        ∑ c ∈ patchRing G I₀ J₀ k,
          G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ * (RT0Space.divOp G v0 c.1 c.2) ^ 2 := by
  intro w v0 q0 lift
  have hw : ∀ i j, 0 < w i j := auxWeight_pos G hκ
  have hproj0 : sProj G κ w Jcount (q0 - sProj G κ w Jcount q0) = 0 := by
    rw [map_sub, sProj_idem hκ hw, sub_self]
  have hlift_sum := sum_localSpectralLift_cutoff_eq_sum_ringBlocks I₀ J₀ k hκ hw hJ hu
  have hlift_eq : darcyNormSqOn G (patchRing G I₀ J₀ k) κ lift =
      ∑ p ∈ ringBlocks G I₀ J₀ k, darcyNormSqOn G (G.coarseRect p.1 p.2).cells κ
        (localSpectralLift G p.1 p.2 κ w Jcount (q0 - sProj G κ w Jcount q0)) := by
    change darcyNormSqOn G (patchRing G I₀ J₀ k) κ (∑ p, _) = _
    rw [hlift_sum, darcyNormSqOn_eq, patchRing_eq_biUnion_ringBlocks,
      darcyFormOn_biUnion_disjoint G _ _ (fun _ _ _ _ hne ↦ G.coarseRect_cells_disjoint hne)]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [darcyFormOn_sum_left, Finset.sum_eq_single p
      (fun x _ hne ↦ darcyFormOn_coarseRect_localSpectralLift_eq_zero p hne κ w Jcount _ _)
      (fun h ↦ absurd hp h), darcyFormOn_sum_right, Finset.sum_eq_single p
      (fun x _ hne ↦ by
        rw [darcyFormOn_symm]
        exact darcyFormOn_coarseRect_localSpectralLift_eq_zero p hne κ w Jcount _ _)
      (fun h ↦ absurd hp h), darcyNormSqOn_eq]
  have hsum_loc : ∑ p ∈ ringBlocks G I₀ J₀ k, darcyNormSqOn G (G.coarseRect p.1 p.2).cells κ
        (localSpectralLift G p.1 p.2 κ w Jcount (q0 - sProj G κ w Jcount q0)) ≤
      (spectralGap G κ w Jcount)⁻¹ *
        sFormOn G w (patchRing G I₀ J₀ k) (q0 - sProj G κ w Jcount q0)
          (q0 - sProj G κ w Jcount q0) := by
    rw [patchRing_eq_biUnion_ringBlocks,
      sFormOn_biUnion_disjoint G w _ _ (fun _ _ _ _ hne ↦ G.coarseRect_cells_disjoint hne),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    exact darcyNormSqOn_localSpectralLift_le p.1 p.2 hκ hw hJ (spectralGap_pos hκ hw hJ)
      (fun _ hm ↦ spectralGap_le_localEigenval κ w Jcount p.1 p.2 hm) hproj0
  have hq0_sq : sFormOn G w (patchRing G I₀ J₀ k) q0 q0 =
      ∑ c ∈ patchRing G I₀ J₀ k,
        G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ * (RT0Space.divOp G v0 c.1 c.2) ^ 2 := by
    rw [sFormOn_def]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hwc := (hw c.1 c.2).ne'; dsimp [q0]; field_simp
  have hgap_nn : 0 ≤ (spectralGap G κ w Jcount)⁻¹ :=
    inv_nonneg.2 (spectralGap_pos hκ hw hJ).le
  rw [hlift_eq]
  refine hsum_loc.trans ?_
  rw [← hq0_sq]
  exact mul_le_mul_of_nonneg_left (sFormOn_patchRing_sub_sProj_le I₀ J₀ k hκ hw Jcount q0) hgap_nn

private lemma darcyNormSqOn_add_le_two_add (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) {κ : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (u v : RT0Space G.fineN1 G.fineN2) :
    darcyNormSqOn G T κ (u + v) ≤ 2 * darcyNormSqOn G T κ u + 2 * darcyNormSqOn G T κ v := by
  have hnn : 0 ≤ darcyNormSqOn G T κ (u - v) := by
    rw [darcyNormSqOn_eq]; exact darcyFormOn_self_nonneg G T hκ (u - v)
  simp only [darcyNormSqOn_eq] at hnn ⊢
  rw [darcyFormOn_add_left, darcyFormOn_add_right, darcyFormOn_add_right,
    darcyFormOn_symm G T κ v u]
  rw [darcyFormOn_sub_left, darcyFormOn_sub_right, darcyFormOn_sub_right,
    darcyFormOn_symm G T κ v u] at hnn
  linarith

private lemma darcyNormSqOn_sub_le_two_add (G : NestedGrid2D)
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) {κ : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (u v : RT0Space G.fineN1 G.fineN2) :
    darcyNormSqOn G T κ (u - v) ≤ 2 * darcyNormSqOn G T κ u + 2 * darcyNormSqOn G T κ v := by
  simpa [sub_eq_add_neg, darcyFormOn_neg_left, darcyFormOn_neg_right] using
    darcyNormSqOn_add_le_two_add G T hκ u (-v)

private lemma graphNormSqOn_patchRing_cutoff_combine {G : NestedGrid2D}
    (T : Finset (Fin G.fineN1 × Fin G.fineN2)) {κ : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ)
    (u out u0 lift : RT0Space G.fineN1 G.fineN2)
    (hdarcy : darcyNormSqOn G T κ out ≤ 2 * darcyNormSqOn G T κ u0 + 2 * darcyNormSqOn G T κ lift)
    (hu0_d : darcyNormSqOn G T κ u0 ≤ 3 * darcyNormSqOn G T κ u)
    (hu0_div : ∑ c ∈ T, G.cellArea c.1 c.2 * (auxWeight G κ c.1 c.2)⁻¹ *
      (RT0Space.divOp G u0 c.1 c.2) ^ 2 ≤ 2 * graphNormSqOn G T κ (auxWeight G κ) u)
    (hlift : darcyNormSqOn G T κ lift ≤
      (spectralGap G κ (auxWeight G κ) Jcount)⁻¹ * (2 * graphNormSqOn G T κ (auxWeight G κ) u))
    (hdiv_out : ∑ c ∈ T, G.cellArea c.1 c.2 * (auxWeight G κ c.1 c.2)⁻¹ *
        (RT0Space.divOp G out c.1 c.2) ^ 2 ≤
      ∑ c ∈ T, G.cellArea c.1 c.2 * (auxWeight G κ c.1 c.2)⁻¹ *
        (RT0Space.divOp G u0 c.1 c.2) ^ 2) :
    graphNormSqOn G T κ (auxWeight G κ) out ≤
      cutoffStabilityConst (spectralGap G κ (auxWeight G κ) Jcount) *
        graphNormSqOn G T κ (auxWeight G κ) u := by
  have hd_le_g : darcyNormSqOn G T κ u ≤ graphNormSqOn G T κ (auxWeight G κ) u :=
    darcyNormSqOn_le_graphNormSqOn G _ κ (fun i j ↦ (auxWeight_pos G hκ i j).le) u
  rw [graphNormSqOn_def, cutoffStabilityConst_def]
  change darcyNormSqOn G T κ out + ∑ c ∈ T, G.cellArea c.1 c.2 * (auxWeight G κ c.1 c.2)⁻¹ *
      (RT0Space.divOp G out c.1 c.2) ^ 2 ≤ _
  linarith [hdiv_out.trans hu0_div]

private lemma cutoff_scal_sq {a b s : ℝ} (hb : b ≠ 0) : a * b⁻¹ * (b * s) ^ 2 = a * b * s * s := by
  field_simp

private lemma cutoff_scal_inv {a b s : ℝ} (hb : b ≠ 0) :
    a * b * (b⁻¹ * s) * (b⁻¹ * s) = a * b⁻¹ * s ^ 2 := by
  field_simp

/-- Ring graph-norm stability of the constrained cutoff operator:
$\|\mathcal{C}_\eta u\|_{V, R_k}^2 \le (8 + 4\Lambda^{-1}) \|u\|_{V, R_k}^2$. -/
theorem graphNormSqOn_patchRing_constrainedPatchCutoff_le {G : NestedGrid2D}
    (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2) (k : ℕ) {κ : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ}
    (hJ : ∀ I J, 1 ≤ Jcount I J) {u : RT0Space G.fineN1 G.fineN2}
    (hu : u ∈ divOrthSubmodule G κ (auxWeight G κ) Jcount) :
    graphNormSqOn G (patchRing G I₀ J₀ k) κ (auxWeight G κ)
        (constrainedPatchCutoff G I₀ J₀ k κ (auxWeight G κ) Jcount u) ≤
      cutoffStabilityConst (spectralGap G κ (auxWeight G κ) Jcount) *
        graphNormSqOn G (patchRing G I₀ J₀ k) κ (auxWeight G κ) u := by
  let w := auxWeight G κ
  let v0 := rt0PatchCutoff G I₀ J₀ k u
  let q0 : P0Space G.fineN1 G.fineN2 := fun i j ↦ (w i j)⁻¹ * RT0Space.divOp G v0 i j
  let lift := ∑ p : Fin G.coarseN1 × Fin G.coarseN2,
    localSpectralLift G p.1 p.2 κ w Jcount (q0 - sProj G κ w Jcount q0)
  have hw : ∀ i j, 0 < w i j := auxWeight_pos G hκ
  refine graphNormSqOn_patchRing_cutoff_combine (patchRing G I₀ J₀ k) hκ Jcount u _ v0 lift
    (by rw [constrainedPatchCutoff_def]; exact darcyNormSqOn_sub_le_two_add G _ hκ v0 lift)
    (darcyNormSqOn_rt0PatchCutoff_le G _ I₀ J₀ k hκ u)
    (divNormSqOn_rt0PatchCutoff_le G _ I₀ J₀ k hκ u) ?_ ?_
  · exact (darcyNormSqOn_patchRing_lift_le I₀ J₀ k hκ hJ hu).trans
      (mul_le_mul_of_nonneg_left (divNormSqOn_rt0PatchCutoff_le G _ I₀ J₀ k hκ u)
        (inv_nonneg.2 (spectralGap_pos hκ hw hJ).le))
  · have hL : ∑ c ∈ patchRing G I₀ J₀ k, G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ *
        (RT0Space.divOp G (constrainedPatchCutoff G I₀ J₀ k κ w Jcount u) c.1 c.2) ^ 2 =
        sFormOn G w (patchRing G I₀ J₀ k) (sProj G κ w Jcount q0) (sProj G κ w Jcount q0) := by
      rw [sFormOn_def]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [divOp_constrainedPatchCutoff_eq I₀ J₀ k hκ hw hJ u c.1 c.2]
      exact cutoff_scal_sq (hw c.1 c.2).ne'
    have hR : sFormOn G w (patchRing G I₀ J₀ k) q0 q0 = ∑ c ∈ patchRing G I₀ J₀ k,
        G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ * (RT0Space.divOp G v0 c.1 c.2) ^ 2 := by
      rw [sFormOn_def]; refine Finset.sum_congr rfl fun c _ ↦ cutoff_scal_inv (hw c.1 c.2).ne'
    rw [hL, ← hR]; exact sFormOn_patchRing_sProj_le I₀ J₀ k hκ hw Jcount q0

/-- Ring graph-norm stability of the remainder operator `u - constrainedPatchCutoff`:
$\|u - \mathcal{C}_\eta u\|_{V, R_k}^2 \le (8 + 4\Lambda^{-1}) \|u\|_{V, R_k}^2$. -/
theorem graphNormSqOn_patchRing_sub_constrainedPatchCutoff_le {G : NestedGrid2D}
    (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2) (k : ℕ) {κ : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ}
    (hJ : ∀ I J, 1 ≤ Jcount I J) {u : RT0Space G.fineN1 G.fineN2}
    (hu : u ∈ divOrthSubmodule G κ (auxWeight G κ) Jcount) :
    graphNormSqOn G (patchRing G I₀ J₀ k) κ (auxWeight G κ)
        (u - constrainedPatchCutoff G I₀ J₀ k κ (auxWeight G κ) Jcount u) ≤
      cutoffStabilityConst (spectralGap G κ (auxWeight G κ) Jcount) *
        graphNormSqOn G (patchRing G I₀ J₀ k) κ (auxWeight G κ) u := by
  let w := auxWeight G κ
  let v0 := rt0PatchCutoff G I₀ J₀ k u
  let q0 : P0Space G.fineN1 G.fineN2 := fun i j ↦ (w i j)⁻¹ * RT0Space.divOp G v0 i j
  let qu : P0Space G.fineN1 G.fineN2 := fun i j ↦ (w i j)⁻¹ * RT0Space.divOp G u i j
  let lift := ∑ p : Fin G.coarseN1 × Fin G.coarseN2,
    localSpectralLift G p.1 p.2 κ w Jcount (q0 - sProj G κ w Jcount q0)
  have hw : ∀ i j, 0 < w i j := auxWeight_pos G hκ
  have hs_qu : sProj G κ w Jcount qu = qu :=
    sProj_eq_self_of_mem hκ hw ((mem_divOrthSubmodule_iff_inv_mul_divOp_mem hκ hw).1 hu).2
  have hsub_eq : u - constrainedPatchCutoff G I₀ J₀ k κ w Jcount u = (u - v0) + lift := by
    rw [constrainedPatchCutoff_def]; dsimp only; abel
  refine graphNormSqOn_patchRing_cutoff_combine (patchRing G I₀ J₀ k) hκ Jcount u _ (u - v0) lift
    (by rw [hsub_eq]; exact darcyNormSqOn_add_le_two_add G _ hκ (u - v0) lift)
    (darcyNormSqOn_sub_rt0PatchCutoff_le G _ I₀ J₀ k hκ u)
    (divNormSqOn_sub_rt0PatchCutoff_le G _ I₀ J₀ k hκ u) ?_ ?_
  · exact (darcyNormSqOn_patchRing_lift_le I₀ J₀ k hκ hJ hu).trans
      (mul_le_mul_of_nonneg_left (divNormSqOn_rt0PatchCutoff_le G _ I₀ J₀ k hκ u)
        (inv_nonneg.2 (spectralGap_pos hκ hw hJ).le))
  · have hL : ∑ c ∈ patchRing G I₀ J₀ k, G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ *
        (RT0Space.divOp G (u - constrainedPatchCutoff G I₀ J₀ k κ w Jcount u) c.1 c.2) ^ 2 =
        sFormOn G w (patchRing G I₀ J₀ k) (sProj G κ w Jcount (qu - q0))
          (sProj G κ w Jcount (qu - q0)) := by
      rw [sFormOn_def]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hdiv_eq : RT0Space.divOp G
            (u - constrainedPatchCutoff G I₀ J₀ k κ w Jcount u) c.1 c.2 =
          w c.1 c.2 * sProj G κ w Jcount (qu - q0) c.1 c.2 := by
        simp only [map_sub, Pi.sub_apply]
        rw [divOp_constrainedPatchCutoff_eq I₀ J₀ k hκ hw hJ u c.1 c.2, hs_qu, mul_sub]
        have h1 : RT0Space.divOp G u c.1 c.2 = w c.1 c.2 * qu c.1 c.2 := by
          dsimp [qu]; rw [mul_inv_cancel_left₀ (hw c.1 c.2).ne']
        rw [h1]
      rw [hdiv_eq]; exact cutoff_scal_sq (hw c.1 c.2).ne'
    have hR : sFormOn G w (patchRing G I₀ J₀ k) (qu - q0) (qu - q0) = ∑ c ∈ patchRing G I₀ J₀ k,
        G.cellArea c.1 c.2 * (w c.1 c.2)⁻¹ * (RT0Space.divOp G (u - v0) c.1 c.2) ^ 2 := by
      rw [sFormOn_def]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hsub : (qu - q0) c.1 c.2 = (w c.1 c.2)⁻¹ * RT0Space.divOp G (u - v0) c.1 c.2 := by
        simp only [Pi.sub_apply, map_sub]; dsimp [qu, q0]; ring
      rw [hsub]; exact cutoff_scal_inv (hw c.1 c.2).ne'
    rw [hL, ← hR]; exact sFormOn_patchRing_sProj_le I₀ J₀ k hκ hw Jcount (qu - q0)

/-- Patch-level graph-norm stability of `constrainedPatchCutoff`:
$\|\mathcal{C}_\eta u\|_{V, K_{I_0, J_0, k + 1}}^2 \le
(8 + 4\Lambda^{-1}) \|u\|_{V, K_{I_0, J_0, k + 1}}^2$. -/
theorem graphNormSqOn_patchRect_constrainedPatchCutoff_le {G : NestedGrid2D}
    (I₀ : Fin G.coarseN1) (J₀ : Fin G.coarseN2) (k : ℕ) {κ : P0Space G.fineN1 G.fineN2}
    (hκ : ∀ i j, 0 < κ i j) {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ}
    (hJ : ∀ I J, 1 ≤ Jcount I J) {u : RT0Space G.fineN1 G.fineN2}
    (hu : u ∈ divOrthSubmodule G κ (auxWeight G κ) Jcount) :
    graphNormSqOn G (G.patchRect I₀ J₀ (k + 1)).cells κ (auxWeight G κ)
        (constrainedPatchCutoff G I₀ J₀ k κ (auxWeight G κ) Jcount u) ≤
      cutoffStabilityConst (spectralGap G κ (auxWeight G κ) Jcount) *
        graphNormSqOn G (G.patchRect I₀ J₀ (k + 1)).cells κ (auxWeight G κ) u := by
  let w := auxWeight G κ
  let u1 := constrainedPatchCutoff G I₀ J₀ k κ w Jcount u
  have hw : ∀ i j, 0 < w i j := auxWeight_pos G hκ
  have hw0 : ∀ i j, 0 ≤ w i j := fun i j ↦ (hw i j).le
  have hzero : graphNormSqOn G (G.patchRect I₀ J₀ k).cells κ w (u - u1) = 0 :=
    graphNormSqOn_inner_sub_constrainedPatchCutoff_eq_zero I₀ J₀ k hκ hw hJ hu
  have hneg : graphNormSqOn G (G.patchRect I₀ J₀ k).cells κ w (-(u - u1)) = 0 := by
    rw [graphNormSqOn_def, darcyNormSqOn_eq, darcyFormOn_neg_left, darcyFormOn_neg_right,
      neg_neg, ← darcyNormSqOn_eq]
    simp_rw [map_neg, Pi.neg_apply, neg_sq]; rw [← graphNormSqOn_def]; exact hzero
  have hinner_eq : graphNormSqOn G (G.patchRect I₀ J₀ k).cells κ w u1 =
      graphNormSqOn G (G.patchRect I₀ J₀ k).cells κ w u := by
    have h1 := graphNormOn_add_le G (G.patchRect I₀ J₀ k).cells hκ hw0 u (-(u - u1))
    rw [show u + -(u - u1) = u1 by abel] at h1
    simp only [graphNormOn_def, hneg, Real.sqrt_zero, add_zero] at h1
    have h2 := graphNormOn_add_le G (G.patchRect I₀ J₀ k).cells hκ hw0 u1 (u - u1)
    rw [show u1 + (u - u1) = u by abel] at h2
    simp only [graphNormOn_def, hzero, Real.sqrt_zero, add_zero] at h2
    have hsq := congrArg (· ^ 2) (le_antisymm h1 h2)
    rwa [Real.sq_sqrt (graphNormSqOn_nonneg _ _ hκ hw0 _),
      Real.sq_sqrt (graphNormSqOn_nonneg _ _ hκ hw0 _)] at hsq
  have hinner_le : graphNormSqOn G (G.patchRect I₀ J₀ k).cells κ w u1 ≤
      cutoffStabilityConst (spectralGap G κ w Jcount) *
        graphNormSqOn G (G.patchRect I₀ J₀ k).cells κ w u := by
    rw [hinner_eq]
    have h1 := one_le_cutoffStabilityConst (spectralGap_pos hκ hw hJ).le
    nlinarith [graphNormSqOn_nonneg G (G.patchRect I₀ J₀ k).cells hκ hw0 u]
  have hring := graphNormSqOn_patchRing_constrainedPatchCutoff_le I₀ J₀ k hκ hJ hu
  rw [← inner_union_patchRing,
    graphNormSqOn_union_disjoint G (patchRing_disjoint_inner G I₀ J₀ k),
    graphNormSqOn_union_disjoint G (patchRing_disjoint_inner G I₀ J₀ k)]
  linarith

end FiniteElement.MixedCEM
