/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.IOPTreeCombinators
public import PaperLib.Computability.Complexity.MultilinearPolyIOP

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PLONK Table Reindexing, 4-Quadrant Matrix Decomposition, and Binary-Tree Splits

Under standard Lean axioms, this module provides the indexing and multilinear-evaluation bridges
needed to compile the `2 ^ (2 * μ)`-row HyperPlonk polynomial IOP onto `s × s` square-tensor
matrices (`s ≤ 2 ^ μ ≤ 2 * s`):

1. **Table reindexing (`PlonkTable.reindex`, `rowPerm2D`, `pad2D_eq_rowPerm2D_symm`)**: permutes
   rows of a `2 ^ (2 * μ)`-row `PlonkTable` so that the linear witness segment `[0, s * s)` maps
   onto the upper-left `s × s` block of the `2 ^ μ × 2 ^ μ` grid, making the witness column equal
   to `pad2D hs W`.
2. **4-quadrant decomposition (`quadDecomp`, `quadReconstruct`, `quadEqVec`,
   `mleEval_quadReconstruct`)**: decomposes any `Fin (2 ^ (2 * μ)) → F` vector into `4` `s × s`
   matrices whose `tsBilinearEval` sum with `quadEqVec` unconditionally equals `mleEval` of the
   reconstructed table.
3. **Binary-tree split/merge identities (`mergeTree`, `rootPt`, `mleEval_rootPt`,
   `mleEval_tree_from_topBot`)**: expresses `T ⟨1, _⟩`, `mleEval (treeEven T) r`, and
   `mleEval (treeOdd T) r` uniformly for all `ν ≥ 0` in terms of `mleEval (treeTop T)` and
   `mleEval (treeBot T)`.

## Main definitions

* `PaperLib.Complexity.PlonkTable.reindex`: row-reindexed PLONK table.
* `PaperLib.Complexity.rowPerm2D`: row permutation aligning `[0, s * s)` with `pad2D`.
* `PaperLib.Complexity.quadDecomp`, `PaperLib.Complexity.quadReconstruct`,
  `PaperLib.Complexity.quadEqVec`: 4-quadrant `s × s` decomposition and evaluation weights.
* `PaperLib.Complexity.mergeTree`, `PaperLib.Complexity.rootPt`: binary-tree reconstruction and
  root evaluation point.

## Main results

* `PaperLib.Complexity.PlonkTable.satisfied_reindex_iff`: satisfiability invariance under row
  reindexing.
* `PaperLib.Complexity.pad2D_eq_rowPerm2D_symm`: exact alignment between `pad2D` and `rowPerm2D`.
* `PaperLib.Complexity.quadReconstruct_quadDecomp`, `PaperLib.Complexity.mleEval_quadReconstruct`:
  round-trip and unconditional bilinear evaluation identity for 4-quadrant decompositions.
* `PaperLib.Complexity.mleEval_rootPt`, `PaperLib.Complexity.mleEval_tree_from_topBot`: uniform
  root and half-tree multilinear evaluation identities.

## References

* B. Chen, B. Bünz, D. Boneh, and Z. Zhang, *HyperPlonk: Plonk with linear-time prover and
  high-degree custom gates*, Advances in Cryptology – EUROCRYPT 2023, Part II, LNCS **14005**,
  Springer, 499–530, `doi:10.1007/978-3-031-30617-4_17`.

## Tags

PLONK, HyperPlonk, multilinear extension, tensor codes, quadrant decomposition
-/

public section

open scoped BigOperators
open PaperLib.Coding

namespace PaperLib.Complexity

universe u

/-! ### 1. PLONK Table Row Reindexing and 2D-Padding Alignment -/

/-- Reindex the rows of a `PlonkTable F ν` by a permutation `π : Equiv.Perm (Fin (2 ^ ν))` so
that `cols'` satisfies `T.reindex π` iff `fun c r ↦ cols' c (π r)` satisfies `T`. -/
@[expose] def PlonkTable.reindex {F : Type u} [CommRing F] {ν : ℕ}
    (T : PlonkTable F ν) (π : Equiv.Perm (Fin (2 ^ ν))) : PlonkTable F ν where
  qMul y := T.qMul (π.symm y)
  qA y := T.qA (π.symm y)
  qB y := T.qB (π.symm y)
  qC y := T.qC (π.symm y)
  qEn y := T.qEn (π.symm y)
  qLink y := T.qLink (π.symm y)
  qBool y := T.qBool (π.symm y)
  qZero y := T.qZero (π.symm y)
  perm :=
    (Equiv.prodCongr (Equiv.refl (Fin 4)) π.symm).trans
      (T.perm.trans (Equiv.prodCongr (Equiv.refl (Fin 4)) π))

theorem PlonkTable.satisfied_reindex_iff {F : Type u} [CommRing F] {ν : ℕ}
    (T : PlonkTable F ν) (π : Equiv.Perm (Fin (2 ^ ν))) (cols' : Fin 4 → Fin (2 ^ ν) → F) :
    (T.reindex π).Satisfied cols' ↔ T.Satisfied (fun c r ↦ cols' c (π r)) := by
  rw [PlonkTable.satisfied_iff, PlonkTable.satisfied_iff]
  unfold PlonkTable.reindex
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun r ↦ by simpa using h1 (π r), fun r ↦ by simpa using h2 (π r),
      fun r ↦ by simpa using h3 (π r), fun r ↦ by simpa using h4 (π r), fun p ↦ ?_⟩
    rcases p with ⟨c, r⟩; simpa using h5 (c, π r)
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun y ↦ by simpa using h1 (π.symm y), fun y ↦ by simpa using h2 (π.symm y),
      fun y ↦ by simpa using h3 (π.symm y), fun y ↦ by simpa using h4 (π.symm y), fun p ↦ ?_⟩
    rcases p with ⟨c, y⟩; simpa using h5 (c, π.symm y)

private def rowPerm2DSub {s μ : ℕ} (hs : s ≤ 2 ^ μ) :
    {x : Fin (2 ^ (2 * μ)) // x.val < s * s} ≃
    {y : Fin (2 ^ (2 * μ)) // y.val / 2 ^ μ < s ∧ y.val % 2 ^ μ < s} where
  toFun x :=
    have hs_pos : 0 < s := by
      by_contra h0; have hs0 : s = 0 := by omega
      have := x.2; simp [hs0] at this
    have hdiv_lt : x.1.val / s < s := (Nat.div_lt_iff_lt_mul hs_pos).mpr x.2
    have hmod_lt : x.1.val % s < s := Nat.mod_lt _ hs_pos
    have hpow : 2 ^ (2 * μ) = 2 ^ μ * 2 ^ μ := by rw [two_mul, pow_add]
    have hpos : 0 < 2 ^ μ := by positivity
    have hlt : (x.1.val / s) * 2 ^ μ + x.1.val % s < 2 ^ (2 * μ) := by
      have h1 : x.1.val / s + 1 ≤ 2 ^ μ := by omega
      have h2 : x.1.val % s < 2 ^ μ := by omega
      nlinarith
    ⟨⟨(x.1.val / s) * 2 ^ μ + x.1.val % s, hlt⟩, by
      have hd : ((x.1.val / s) * 2 ^ μ + x.1.val % s) / 2 ^ μ = x.1.val / s := by
        rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega : x.1.val % s < 2 ^ μ),
          add_zero]
      have hm : ((x.1.val / s) * 2 ^ μ + x.1.val % s) % 2 ^ μ = x.1.val % s := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : x.1.val % s < 2 ^ μ)]
      exact ⟨by dsimp only; rw [hd]; exact hdiv_lt, by dsimp only; rw [hm]; exact hmod_lt⟩⟩
  invFun y :=
    have hpow : 2 ^ (2 * μ) = 2 ^ μ * 2 ^ μ := by rw [two_mul, pow_add]
    have hss : s * s ≤ 2 ^ (2 * μ) := by rw [hpow]; exact Nat.mul_le_mul hs hs
    have hlt : (y.1.val / 2 ^ μ) * s + y.1.val % 2 ^ μ < s * s := by
      have h1 : y.1.val / 2 ^ μ + 1 ≤ s := y.2.1
      have h2 : y.1.val % 2 ^ μ < s := y.2.2
      nlinarith
    ⟨⟨(y.1.val / 2 ^ μ) * s + y.1.val % 2 ^ μ, lt_of_lt_of_le hlt hss⟩, hlt⟩
  left_inv x := by
    have hs_pos : 0 < s := by
      by_contra h0; have hs0 : s = 0 := by omega
      have := x.2; simp [hs0] at this
    have hpos : 0 < 2 ^ μ := by positivity
    have hmod_lt : x.1.val % s < 2 ^ μ := lt_of_lt_of_le (Nat.mod_lt _ hs_pos) hs
    ext; dsimp only
    rw [mul_comm (x.1.val / s), Nat.mul_add_div hpos, Nat.div_eq_of_lt hmod_lt, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt, mul_comm, Nat.div_add_mod]
  right_inv y := by
    have hs_pos : 0 < s := by have := y.2.1; omega
    ext; dsimp only
    rw [mul_comm (y.1.val / 2 ^ μ), Nat.mul_add_div hs_pos, Nat.div_eq_of_lt y.2.2, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt y.2.2, mul_comm, Nat.div_add_mod]

private lemma rowPerm2D_card_compl {s μ : ℕ} (hs : s ≤ 2 ^ μ) :
    Fintype.card {x : Fin (2 ^ (2 * μ)) // ¬ x.val < s * s} =
    Fintype.card {y : Fin (2 ^ (2 * μ)) // ¬ (y.val / 2 ^ μ < s ∧ y.val % 2 ^ μ < s)} := by
  have hcard_sub : Fintype.card {x : Fin (2 ^ (2 * μ)) // x.val < s * s} =
      Fintype.card {y : Fin (2 ^ (2 * μ)) // y.val / 2 ^ μ < s ∧ y.val % 2 ^ μ < s} :=
    Fintype.card_congr (rowPerm2DSub hs)
  have h1 := Fintype.card_subtype_compl (fun x : Fin (2 ^ (2 * μ)) ↦ x.val < s * s)
  have h2 := Fintype.card_subtype_compl
    (fun y : Fin (2 ^ (2 * μ)) ↦ y.val / 2 ^ μ < s ∧ y.val % 2 ^ μ < s)
  omega

/-- Permutation of `Fin (2 ^ (2 * μ))` mapping the linear prefix `[0, s * s)` onto the upper-left
`s × s` block of the `2 ^ μ × 2 ^ μ` grid (`(r, c) ↦ r * 2 ^ μ + c`). -/
noncomputable def rowPerm2D {s μ : ℕ} (hs : s ≤ 2 ^ μ) : Equiv.Perm (Fin (2 ^ (2 * μ))) :=
  (Equiv.sumCompl (fun x : Fin (2 ^ (2 * μ)) ↦ x.val < s * s)).symm.trans
    ((Equiv.sumCongr (rowPerm2DSub hs) (Fintype.equivOfCardEq (rowPerm2D_card_compl hs))).trans
      (Equiv.sumCompl (fun y : Fin (2 ^ (2 * μ)) ↦ y.val / 2 ^ μ < s ∧ y.val % 2 ^ μ < s)))

theorem rowPerm2D_symm_of_lt {s μ : ℕ} (hs : s ≤ 2 ^ μ) (y : Fin (2 ^ (2 * μ)))
    (hr : y.val / 2 ^ μ < s) (hc : y.val % 2 ^ μ < s) :
    ((rowPerm2D hs).symm y).val = (y.val / 2 ^ μ) * s + y.val % 2 ^ μ := by
  dsimp only [rowPerm2D]
  rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply,
    Equiv.sumCompl_symm_apply_of_pos
      (p := fun y : Fin (2 ^ (2 * μ)) ↦ y.val / 2 ^ μ < s ∧ y.val % 2 ^ μ < s) ⟨hr, hc⟩]
  simp [rowPerm2DSub]

theorem rowPerm2D_symm_not_lt {s μ : ℕ} (hs : s ≤ 2 ^ μ) (y : Fin (2 ^ (2 * μ)))
    (hnot : ¬ (y.val / 2 ^ μ < s ∧ y.val % 2 ^ μ < s)) :
    ¬ ((rowPerm2D hs).symm y).val < s * s := by
  dsimp only [rowPerm2D]
  rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply,
    Equiv.sumCompl_symm_apply_of_neg
      (p := fun y : Fin (2 ^ (2 * μ)) ↦ y.val / 2 ^ μ < s ∧ y.val % 2 ^ μ < s) hnot]
  simpa using ((Fintype.equivOfCardEq (rowPerm2D_card_compl hs)).symm ⟨y, hnot⟩).2

/-- Exact alignment between `pad2D hs W` and reindexing a length-`(s * s)` vector by `rowPerm2D`. -/
theorem pad2D_eq_rowPerm2D_symm {F : Type u} [Zero F] {s μ : ℕ} (hs : s ≤ 2 ^ μ)
    (W : Fin (s * s) → F) (y : Fin (2 ^ (2 * μ))) :
    pad2D hs W y =
      if h : ((rowPerm2D hs).symm y).val < s * s then W ⟨((rowPerm2D hs).symm y).val, h⟩
      else 0 := by
  by_cases hrc : y.val / 2 ^ μ < s ∧ y.val % 2 ^ μ < s
  · have hval := rowPerm2D_symm_of_lt hs y hrc.1 hrc.2
    have hlt : ((rowPerm2D hs).symm y).val < s * s := by
      rw [hval]
      have h1 : y.val / 2 ^ μ + 1 ≤ s := hrc.1
      have h2 : y.val % 2 ^ μ < s := hrc.2
      nlinarith
    simp only [pad2D_apply, hrc.1, hrc.2, hlt, ↓reduceDIte]
    congr 1; ext; simp [finProdFinEquiv, hval]; ring
  · have hnot := rowPerm2D_symm_not_lt hs y hrc
    simp only [pad2D_apply, hnot, ↓reduceDIte]
    by_cases hr : y.val / 2 ^ μ < s
    · have hc : ¬ y.val % 2 ^ μ < s := fun hc ↦ hrc ⟨hr, hc⟩
      simp [hr, hc]
    · simp [hr]

/-- Under `rowPerm2D hs`, column `0` of `honestPlonkCols` equals `pad2D hs` applied to the
zero-padded witness `zeroPadLinear F hN' (encodeBoolSatWitness ...)`. -/
theorem honestPlonkCols_zero_rowPerm2D_symm {F : Type u} [CommRing F]
    {n m S kOut s μ : ℕ} (hN' : S + n + m + kOut ≤ s * s) (hs : s ≤ 2 ^ μ)
    (hN : S + n + m + kOut ≤ 2 ^ (2 * μ)) (inst : BooleanCircuitSatInst n m S kOut)
    (wit : BooleanCircuitSatWit m S) (y : Fin (2 ^ (2 * μ))) :
    honestPlonkCols F hN inst wit 0 ((rowPerm2D hs).symm y) =
      pad2D hs (LinearEncodableCode.zeroPadLinear F hN'
        (encodeBoolSatWitness F (S + n + m + kOut) wit)) y := by
  rw [pad2D_eq_rowPerm2D_symm hs, honestPlonkCols_zero]
  by_cases hlt : ((rowPerm2D hs).symm y).val < s * s
  · simp only [hlt, ↓reduceDIte]
    by_cases hNlt : ((rowPerm2D hs).symm y).val < S + n + m + kOut
    · rw [LinearEncodableCode.zeroPadLinear_apply_of_lt hN' _ _ hNlt]
      simp only [hNlt, ↓reduceDIte]
    · rw [LinearEncodableCode.zeroPadLinear_apply_of_ge hN' _ _ hNlt]
      simp only [hNlt, ↓reduceDIte]
  · have hnotN : ¬ ((rowPerm2D hs).symm y).val < S + n + m + kOut := by omega
    simp [hlt, hnotN]

/-! ### 2. 4-Quadrant Decomposition and Unconditional Multilinear Evaluation -/

/-- Decompose a table `f : Fin (2 ^ (2 * μ)) → F` into `4` `s × s` quadrant matrices (`s ≤ 2 ^ μ`).
Entries with `q₁ * s + r ≥ 2 ^ μ` or `q₂ * s + c ≥ 2 ^ μ` are set to `0`. -/
@[expose] def quadDecomp {F : Type u} [Zero F] {s μ : ℕ} (_hs : s ≤ 2 ^ μ)
    (f : Fin (2 ^ (2 * μ)) → F) (q₁ q₂ : Fin 2) : Fin (s * s) → F :=
  fun idx ↦
    let rc := finProdFinEquiv.symm idx
    let R := q₁.val * s + rc.1.val
    let C := q₂.val * s + rc.2.val
    if hR : R < 2 ^ μ then
      if hC : C < 2 ^ μ then
        f ⟨R * 2 ^ μ + C, by
          have hpow : 2 ^ (2 * μ) = 2 ^ μ * 2 ^ μ := by rw [two_mul, pow_add]
          rw [hpow]; have : R + 1 ≤ 2 ^ μ := hR; nlinarith⟩
      else 0
    else 0

/-- Reconstruct a table `Fin (2 ^ (2 * μ)) → F` from `4` `s × s` quadrant matrices whenever
`s ≤ 2 ^ μ ≤ 2 * s`. -/
@[expose] def quadReconstruct {F : Type u} {s μ : ℕ} (_hs : s ≤ 2 ^ μ) (h2s : 2 ^ μ ≤ 2 * s)
    (Ws : Fin 2 → Fin 2 → Fin (s * s) → F) : Fin (2 ^ (2 * μ)) → F :=
  fun idx ↦
    have hpow : 2 ^ (2 * μ) = 2 ^ μ * 2 ^ μ := by rw [two_mul, pow_add]
    have hpos : 0 < 2 ^ μ := by positivity
    let R := idx.val / 2 ^ μ
    let C := idx.val % 2 ^ μ
    have hR_lt : R < 2 ^ μ := (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [← hpow]; exact idx.isLt)
    have hC_lt : C < 2 ^ μ := Nat.mod_lt _ hpos
    let q₁ : Fin 2 := if R < s then 0 else 1
    let r : Fin s := ⟨if R < s then R else R - s, by split_ifs <;> omega⟩
    let q₂ : Fin 2 := if C < s then 0 else 1
    let c : Fin s := ⟨if C < s then C else C - s, by split_ifs <;> omega⟩
    Ws q₁ q₂ (finProdFinEquiv (r, c))

@[simp] theorem quadReconstruct_quadDecomp {F : Type u} [Zero F] {s μ : ℕ}
    (hs : s ≤ 2 ^ μ) (h2s : 2 ^ μ ≤ 2 * s) (f : Fin (2 ^ (2 * μ)) → F) :
    quadReconstruct hs h2s (quadDecomp hs f) = f := by
  funext idx
  have hpow : 2 ^ (2 * μ) = 2 ^ μ * 2 ^ μ := by rw [two_mul, pow_add]
  have hpos : 0 < 2 ^ μ := by positivity
  have hR_lt : idx.val / 2 ^ μ < 2 ^ μ :=
    (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [← hpow]; exact idx.isLt)
  have hC_lt : idx.val % 2 ^ μ < 2 ^ μ := Nat.mod_lt _ hpos
  unfold quadReconstruct quadDecomp
  simp only [Equiv.symm_apply_apply]
  have hRq : (if idx.val / 2 ^ μ < s then (0 : Fin 2) else 1).val * s +
      (if idx.val / 2 ^ μ < s then idx.val / 2 ^ μ else idx.val / 2 ^ μ - s) =
      idx.val / 2 ^ μ := by split_ifs <;> simp; omega
  have hCq : (if idx.val % 2 ^ μ < s then (0 : Fin 2) else 1).val * s +
      (if idx.val % 2 ^ μ < s then idx.val % 2 ^ μ else idx.val % 2 ^ μ - s) =
      idx.val % 2 ^ μ := by split_ifs <;> simp; omega
  simp only [hRq, hCq, hR_lt, hC_lt, ↓reduceDIte]
  congr 1; ext; dsimp only; rw [mul_comm, Nat.div_add_mod]

/-- Quadrant evaluation weight vector: restricts `eqVec aPt` to block `q ∈ {0, 1}` of length `s`,
zeroing coordinates `q * s + r ≥ 2 ^ μ`. -/
@[expose] def quadEqVec {F : Type u} [CommRing F] {s μ : ℕ} (_hs : s ≤ 2 ^ μ)
    (aPt : Fin μ → F) (q : Fin 2) : Fin s → F :=
  fun r ↦ if h : q.val * s + r.val < 2 ^ μ then eqVec aPt ⟨q.val * s + r.val, h⟩ else 0

private lemma sum_split_quad {F : Type u} [AddCommMonoid F] {s μ : ℕ}
    (hs : s ≤ 2 ^ μ) (h2s : 2 ^ μ ≤ 2 * s) (g : Fin (2 ^ μ) → F) :
    (∑ x : Fin (2 ^ μ), g x) =
      (∑ r : Fin s, g ⟨r.val, lt_of_lt_of_le r.isLt hs⟩) +
      (∑ r : Fin s, if h : s + r.val < 2 ^ μ then g ⟨s + r.val, h⟩ else 0) := by
  have hsplit : (∑ x : Fin (2 ^ μ), g x) =
      (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) ↦ x.val < s), g x) +
      (∑ x ∈ Finset.univ.filter (fun x : Fin (2 ^ μ) ↦ ¬ x.val < s), g x) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin (2 ^ μ) ↦ x.val < s) g).symm
  rw [hsplit]
  congr 1
  · refine Finset.sum_bij (fun x hx ↦ ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val (n := s)) h))
      (fun r _ ↦ ⟨⟨r.val, lt_of_lt_of_le r.isLt hs⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  · rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun r : Fin s ↦ s + r.val < 2 ^ μ)
      (Finset.subset_univ _)]
    · refine Finset.sum_bij
        (fun x hx ↦ ⟨x.val - s, by
          have hxlt := x.isLt; have hge := (Finset.mem_filter.mp hx).2; omega⟩)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hxlt := x.isLt; have hge := (Finset.mem_filter.mp hx).2; dsimp only; omega⟩)
        (fun a ha b hb h ↦ Fin.ext (by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have := congrArg (Fin.val (n := s)) h; dsimp at this; omega))
        (fun r hr ↦ ⟨⟨s + r.val, (Finset.mem_filter.mp hr).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by ext; dsimp; omega⟩)
        (fun x hx ↦ by
          have hxlt := x.isLt
          have hx' := (Finset.mem_filter.mp hx).2
          have hlt : s + (x.val - s) < 2 ^ μ := by omega
          simp only [hlt, ↓reduceDIte]; congr 1; ext; dsimp; omega)
    · intro r _ hr
      have hnot : ¬ s + r.val < 2 ^ μ := by simpa using hr
      simp [hnot]

/-- **Unconditional 4-quadrant bilinear evaluation identity**: for ANY `4` `s × s` matrices `Ws`,
`mleEval (quadReconstruct hs h2s Ws) pt` equals the sum of the `4` bilinear evaluations of
`Ws q₁ q₂` against `quadEqVec` on the left and right halves of `pt`. -/
theorem mleEval_quadReconstruct {F : Type u} [CommRing F] {s μ : ℕ}
    (hs : s ≤ 2 ^ μ) (h2s : 2 ^ μ ≤ 2 * s)
    (Ws : Fin 2 → Fin 2 → Fin (s * s) → F) (pt : Fin (2 * μ) → F) :
    mleEval (quadReconstruct hs h2s Ws) pt =
      ∑ q₁ : Fin 2, ∑ q₂ : Fin 2,
        tsBilinearEval (Ws q₁ q₂)
          (quadEqVec hs (fun i : Fin μ ↦ pt ⟨i.val, by omega⟩) q₁)
          (quadEqVec hs (fun i : Fin μ ↦ pt ⟨μ + i.val, by omega⟩) q₂) := by
  rw [mleEval_eq_sum]
  simp_rw [tsBilinearEval_eq]
  have hpow : 2 ^ (2 * μ) = 2 ^ μ * 2 ^ μ := by rw [two_mul, pow_add]
  have hpos : 0 < 2 ^ μ := by positivity
  let aPt : Fin μ → F := fun i ↦ pt ⟨i.val, by omega⟩
  let bPt : Fin μ → F := fun i ↦ pt ⟨μ + i.val, by omega⟩
  let e : Fin (2 ^ (2 * μ)) ≃ Fin (2 ^ μ) × Fin (2 ^ μ) :=
    (Fin.castOrderIso hpow).toEquiv.trans finProdFinEquiv.symm
  rw [Fintype.sum_equiv e _
    (fun p ↦ quadReconstruct hs h2s Ws (e.symm p) * eqVec pt (e.symm p)) (fun x ↦ by simp),
    Fintype.sum_prod_type]
  have hterm : ∀ (R C : Fin (2 ^ μ)),
      quadReconstruct hs h2s Ws (e.symm (R, C)) * eqVec pt (e.symm (R, C)) =
        eqVec aPt R *
          Ws (if R.val < s then 0 else 1) (if C.val < s then 0 else 1)
            (finProdFinEquiv (⟨if R.val < s then R.val else R.val - s, by split_ifs <;> omega⟩,
              ⟨if C.val < s then C.val else C.val - s, by split_ifs <;> omega⟩)) *
          eqVec bPt C := by
    intro R C
    have heq_val : (e.symm (R, C)).val = R.val * 2 ^ μ + C.val := by
      simp [e, finProdFinEquiv]; ring
    have hdiv : (R.val * 2 ^ μ + C.val) / 2 ^ μ = R.val := by
      rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt C.isLt, add_zero]
    have hmod : (R.val * 2 ^ μ + C.val) % 2 ^ μ = C.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt C.isLt]
    have hfin : e.symm (R, C) = ⟨R.val * 2 ^ μ + C.val, by
        rw [hpow]; have : R.val + 1 ≤ 2 ^ μ := R.isLt; have := C.isLt; nlinarith⟩ :=
      Fin.ext heq_val
    have heqv : eqVec pt (e.symm (R, C)) = eqVec aPt R * eqVec bPt C := by
      rw [hfin]; exact eqVec_split_two_mul pt R C
    rw [heqv]
    unfold quadReconstruct
    simp only [heq_val, hdiv, hmod]
    ring
  simp_rw [hterm]
  have hinner : ∀ (R : Fin (2 ^ μ)),
      (∑ C : Fin (2 ^ μ), eqVec aPt R *
        Ws (if R.val < s then 0 else 1) (if C.val < s then 0 else 1)
          (finProdFinEquiv (⟨if R.val < s then R.val else R.val - s, by split_ifs <;> omega⟩,
            ⟨if C.val < s then C.val else C.val - s, by split_ifs <;> omega⟩)) *
        eqVec bPt C) =
      ∑ q₂ : Fin 2, ∑ c : Fin s,
        eqVec aPt R *
          Ws (if R.val < s then 0 else 1) q₂
            (finProdFinEquiv
              (⟨if R.val < s then R.val else R.val - s, by split_ifs <;> omega⟩, c)) *
          quadEqVec hs bPt q₂ c := by
    intro R
    rw [sum_split_quad hs h2s, Fin.sum_univ_two]
    congr 1
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp [quadEqVec, c.isLt, lt_of_lt_of_le c.isLt hs]
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hC : s + c.val < 2 ^ μ
      · simp only [hC, ↓reduceDIte, quadEqVec, Fin.val_one, one_mul,
          show ¬ s + c.val < s by omega, Nat.add_sub_cancel_left]
        rfl
      · simp [hC, quadEqVec]
  simp_rw [hinner]
  rw [sum_split_quad hs h2s, Fin.sum_univ_two]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₂ _ ↦ Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun c _ ↦ ?_
    simp [quadEqVec, aPt, bPt, r.isLt, lt_of_lt_of_le r.isLt hs]
  · have hite : ∀ r : Fin s,
        (if h : s + r.val < 2 ^ μ then
          ∑ q₂ : Fin 2, ∑ c : Fin s,
            eqVec aPt ⟨s + r.val, h⟩ *
              Ws (if s + r.val < s then 0 else 1) q₂
                (finProdFinEquiv (⟨if s + r.val < s then s + r.val else s + r.val - s,
                  by split_ifs <;> omega⟩, c)) *
              quadEqVec hs bPt q₂ c
        else 0) =
        ∑ q₂ : Fin 2, ∑ c : Fin s,
          quadEqVec hs aPt 1 r * Ws 1 q₂ (finProdFinEquiv (r, c)) * quadEqVec hs bPt q₂ c := by
      intro r
      by_cases hR : s + r.val < 2 ^ μ
      · simp only [hR, ↓reduceDIte, quadEqVec, Fin.val_one, one_mul,
          show ¬ s + r.val < s by omega, Nat.add_sub_cancel_left]
        rfl
      · simp [hR, quadEqVec]
    simp_rw [hite]
    rw [Finset.sum_comm]

/-! ### 3. Binary-Tree Merge and Uniform Root / Shift Evaluation Identities -/

/-- Reconstruct a length-`2 ^ (ν + 1)` binary tree from its top and bottom halves. -/
@[expose] def mergeTree {F : Type u} {ν : ℕ}
    (vTop vBot : Fin (2 ^ ν) → F) : Fin (2 ^ (ν + 1)) → F :=
  fun idx ↦
    if h : idx.val < 2 ^ ν then vTop ⟨idx.val, h⟩
    else vBot ⟨idx.val - 2 ^ ν, by have := pow_succ 2 ν; have := idx.isLt; omega⟩

theorem treeTop_mergeTree {F : Type u} {ν : ℕ} (vTop vBot : Fin (2 ^ ν) → F) :
    treeTop (mergeTree vTop vBot) = vTop := by
  funext i; simp [treeTop_eq_splitLeft, splitLeft_apply, mergeTree, i.isLt]

theorem treeBot_mergeTree {F : Type u} {ν : ℕ} (vTop vBot : Fin (2 ^ ν) → F) :
    treeBot (mergeTree vTop vBot) = vBot := by
  funext i
  simp [treeBot_eq_splitRight, splitRight_apply, mergeTree, show ¬ 2 ^ ν + i.val < 2 ^ ν by omega]

/-- Evaluation point `(0, ..., 0, 1) ∈ F^{ν + 1}` selecting index `1` of a `2 ^ (ν + 1)`-vector. -/
@[expose] def rootPt {F : Type u} [Zero F] [One F] (ν : ℕ) : Fin (ν + 1) → F :=
  fun i ↦ if i.val = ν then 1 else 0

private lemma eqVec_rootPt {F : Type u} [CommRing F] :
    ∀ (ν : ℕ) (idx : Fin (2 ^ (ν + 1))),
      eqVec (rootPt (F := F) ν) idx = if idx.val = 1 then 1 else 0
  | 0, idx => by
    have hlt : idx.val < 2 := by simpa using idx.isLt
    rcases (show idx.val = 0 ∨ idx.val = 1 by omega) with h0 | h1
    · have : idx = ⟨0, by decide⟩ := Fin.ext h0; subst this; simp [rootPt]
    · have : idx = ⟨1, by decide⟩ := Fin.ext h1; subst this; simp [rootPt]
  | ν + 1, idx => by
    have h0 : rootPt (F := F) (ν + 1) 0 = 0 := by simp [rootPt]
    have hsucc : rootPt (F := F) (ν + 1) ∘ Fin.succ = rootPt (F := F) ν := by
      funext i; simp [rootPt]
    by_cases hlt : idx.val < 2 ^ (ν + 1)
    · rw [eqVec_succ_of_lt _ _ hlt, h0, sub_zero, one_mul, hsucc]
      exact eqVec_rootPt ν ⟨idx.val, hlt⟩
    · have hne1 : idx.val ≠ 1 := by
        have h2 : 2 ≤ 2 ^ (ν + 1) := by
          have := Nat.one_le_pow ν 2 (by omega); have := pow_succ 2 ν; omega
        omega
      rw [eqVec_succ_of_ge _ _ hlt, h0, zero_mul]; simp [hne1]

/-- For every `ν ≥ 0`, `mleEval T (rootPt ν) = T ⟨1, _⟩`. -/
theorem mleEval_rootPt {F : Type u} [CommRing F] {ν : ℕ} (T : Fin (2 ^ (ν + 1)) → F) :
    mleEval T (rootPt ν) =
      T ⟨1, by have := Nat.one_le_pow ν 2 (by omega); have := pow_succ 2 ν; omega⟩ := by
  rw [mleEval_eq_sum]
  simp_rw [eqVec_rootPt, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single
    ⟨1, by have := Nat.one_le_pow ν 2 (by omega); have := pow_succ 2 ν; omega⟩]
  · simp
  · intro b _ hb; simp [show b.val ≠ 1 from fun h ↦ hb (Fin.ext h)]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Any evaluation `mleEval T pt` (`T : Fin (2 ^ (ν + 1)) → F`) is a linear combination of
`mleEval (treeTop T)` and `mleEval (treeBot T)` at `pt ∘ Fin.succ`. -/
theorem mleEval_tree_from_topBot {F : Type u} [CommRing F] {ν : ℕ}
    (T : Fin (2 ^ (ν + 1)) → F) (pt : Fin (ν + 1) → F) :
    mleEval T pt =
      (1 - pt 0) * mleEval (treeTop T) (pt ∘ Fin.succ) +
      pt 0 * mleEval (treeBot T) (pt ∘ Fin.succ) := by
  rw [mleEval_succ, mleEval_eq_sum, mleEval_eq_sum, mleEval_eq_sum]
  simp_rw [foldMsg_apply, ← treeTop_eq_splitLeft, ← treeBot_eq_splitRight, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]

/-! ### 4. 29-Matrix / 77-Evaluation HyperPlonk Batching Bridge -/

theorem mergeTree_treeTop_treeBot {F : Type u} {ν : ℕ} (T : Fin (2 ^ (ν + 1)) → F) :
    mergeTree (treeTop T) (treeBot T) = T := by
  funext idx
  by_cases h : idx.val < 2 ^ ν
  · simp [mergeTree, treeTop_eq_splitLeft, splitLeft_apply, h]
  · simp only [mergeTree, treeBot_eq_splitRight, splitRight_apply, h, ↓reduceDIte]
    congr 1; ext; dsimp only; omega

/-- Four evaluation points `(r, snoc r 0 ∘ succ, snoc r 1 ∘ succ, rootPt ∘ succ)` for binary-tree
halves. -/
@[expose] def hpPt4 {F : Type u} [Zero F] [One F] {μ : ℕ} (r : Fin (2 * μ) → F) (k : Fin 4) :
    Fin (2 * μ) → F :=
  match k.val with
  | 0 => r
  | 1 => Fin.snoc (α := fun _ ↦ F) r 0 ∘ Fin.succ
  | 2 => Fin.snoc (α := fun _ ↦ F) r 1 ∘ Fin.succ
  | _ => rootPt (2 * μ) ∘ Fin.succ

/-- Matrix index `hpMatIdx : Fin 77 → Fin 29` mapping each bilinear query to its committed
matrix (`0` = witness, `1..12` = auxiliary columns, `13..28` = grand-product tree quadrants). -/
@[expose] def hpMatIdx (p : Fin 77) : Fin 29 :=
  if p.val = 0 then 0
  else if h1 : p.val < 13 then ⟨p.val, by omega⟩
  else ⟨13 + (p.val - 13) % 16, by omega⟩

/-- Left evaluation vector `hpAVec` for each of the `77` HyperPlonk bilinear queries. -/
@[expose] def hpAVec {F : Type u} [CommRing F] {s μ : ℕ} (hs : s ≤ 2 ^ μ) (r : Fin (2 * μ) → F)
    (p : Fin 77) : Fin s → F :=
  if p.val = 0 then
    fun i ↦ eqVec (fun u : Fin μ ↦ r ⟨u.val, by omega⟩) ⟨i.val, lt_of_lt_of_le i.isLt hs⟩
  else if p.val < 13 then
    let q₁ : Fin 2 := ⟨((p.val - 1) % 4) / 2, by omega⟩
    quadEqVec hs (fun u : Fin μ ↦ r ⟨u.val, by omega⟩) q₁
  else
    let k : Fin 4 := ⟨(p.val - 13) / 16, by omega⟩
    let q₁ : Fin 2 := ⟨((p.val - 13) % 4) / 2, by omega⟩
    quadEqVec hs (fun u : Fin μ ↦ hpPt4 r k ⟨u.val, by omega⟩) q₁

/-- Right evaluation vector `hpBVec` for each of the `77` HyperPlonk bilinear queries. -/
@[expose] def hpBVec {F : Type u} [CommRing F] {s μ : ℕ} (hs : s ≤ 2 ^ μ) (r : Fin (2 * μ) → F)
    (p : Fin 77) : Fin s → F :=
  if p.val = 0 then
    fun j ↦ eqVec (fun u : Fin μ ↦ r ⟨μ + u.val, by omega⟩) ⟨j.val, lt_of_lt_of_le j.isLt hs⟩
  else if p.val < 13 then
    let q₂ : Fin 2 := ⟨(p.val - 1) % 2, by omega⟩
    quadEqVec hs (fun u : Fin μ ↦ r ⟨μ + u.val, by omega⟩) q₂
  else
    let k : Fin 4 := ⟨(p.val - 13) / 16, by omega⟩
    let q₂ : Fin 2 := ⟨(p.val - 13) % 2, by omega⟩
    quadEqVec hs (fun u : Fin μ ↦ hpPt4 r k ⟨μ + u.val, by omega⟩) q₂

/-- Reconstruct the `4` PLONK columns from the first `13` committed `s × s` matrices. -/
@[expose] def hpColsFromWs {F : Type u} [Zero F] {s μ : ℕ} (hs : s ≤ 2 ^ μ) (h2s : 2 ^ μ ≤ 2 * s)
    (Ws : Fin 29 → Fin (s * s) → F) : Fin 4 → Fin (2 ^ (2 * μ)) → F :=
  fun c ↦
    if c.val = 0 then pad2D hs (Ws 0)
    else quadReconstruct hs h2s fun q₁ q₂ ↦
      Ws ⟨1 + 4 * (c.val - 1) + 2 * q₁.val + q₂.val, by omega⟩

@[simp] theorem hpColsFromWs_zero {F : Type u} [Zero F] {s μ : ℕ} (hs : s ≤ 2 ^ μ)
    (h2s : 2 ^ μ ≤ 2 * s) (Ws : Fin 29 → Fin (s * s) → F) :
    hpColsFromWs hs h2s Ws 0 = pad2D hs (Ws 0) := rfl

theorem hpColsFromWs_of_ne_zero {F : Type u} [Zero F] {s μ : ℕ} (hs : s ≤ 2 ^ μ)
    (h2s : 2 ^ μ ≤ 2 * s) (Ws : Fin 29 → Fin (s * s) → F) {c : Fin 4} (hc : c.val ≠ 0) :
    hpColsFromWs hs h2s Ws c = quadReconstruct hs h2s fun q₁ q₂ ↦
      Ws ⟨1 + 4 * (c.val - 1) + 2 * q₁.val + q₂.val, by omega⟩ := by
  simp [hpColsFromWs, hc]

/-- Reconstruct left (`side = 0`) or right (`side = 1`) grand-product binary tree from matrices
`13..28`. -/
@[expose] def hpTreeFromWs {F : Type u} {s μ : ℕ} (hs : s ≤ 2 ^ μ) (h2s : 2 ^ μ ≤ 2 * s)
    (Ws : Fin 29 → Fin (s * s) → F) (side : Fin 2) : Fin (2 ^ (2 * μ + 1)) → F :=
  mergeTree
    (quadReconstruct hs h2s fun q₁ q₂ ↦
      Ws ⟨13 + 8 * side.val + 2 * q₁.val + q₂.val, by omega⟩)
    (quadReconstruct hs h2s fun q₁ q₂ ↦
      Ws ⟨17 + 8 * side.val + 2 * q₁.val + q₂.val, by omega⟩)

theorem hpTreeFromWs_eq {F : Type u} {s μ : ℕ} (hs : s ≤ 2 ^ μ) (h2s : 2 ^ μ ≤ 2 * s)
    (Ws : Fin 29 → Fin (s * s) → F) (side : Fin 2) :
    hpTreeFromWs hs h2s Ws side = mergeTree
      (quadReconstruct hs h2s fun q₁ q₂ ↦ Ws ⟨13 + 8 * side.val + 2 * q₁.val + q₂.val, by omega⟩)
      (quadReconstruct hs h2s fun q₁ q₂ ↦ Ws ⟨17 + 8 * side.val + 2 * q₁.val + q₂.val, by omega⟩) :=
  rfl

/-- Column evaluation reconstructed from `vals : Fin 77 → F`. -/
@[expose] def hpValCol {F : Type u} [AddCommMonoid F] (vals : Fin 77 → F) (c : Fin 4) : F :=
  if c.val = 0 then vals 0
  else ∑ q₁ : Fin 2, ∑ q₂ : Fin 2, vals ⟨1 + 4 * (c.val - 1) + 2 * q₁.val + q₂.val, by omega⟩

/-- Binary-tree half evaluation reconstructed from `vals : Fin 77 → F`. -/
@[expose] def hpValTreeHalf {F : Type u} [AddCommMonoid F] (vals : Fin 77 → F) (t k : Fin 4) : F :=
  ∑ q₁ : Fin 2, ∑ q₂ : Fin 2,
    vals ⟨13 + 16 * k.val + 4 * t.val + 2 * q₁.val + q₂.val, by omega⟩

/-- Full binary-tree evaluation at `pt` reconstructed from `vals : Fin 77 → F`. -/
@[expose] def hpValTreePt {F : Type u} [CommRing F] {μ : ℕ} (vals : Fin 77 → F) (side : Fin 2)
    (pt : Fin (2 * μ + 1) → F) (k : Fin 4) : F :=
  (1 - pt 0) * hpValTreeHalf vals ⟨2 * side.val, by omega⟩ k +
    pt 0 * hpValTreeHalf vals ⟨2 * side.val + 1, by omega⟩ k

/-- Assemble the `30` multilinear evaluations entering `hyperPlonkGate` from `vals : Fin 77 → F`. -/
@[expose] def hpXVec {F : Type u} [CommRing F] {μ : ℕ} (T' : PlonkTable F (2 * μ))
    (cellId : Fin 4 × Fin (2 ^ (2 * μ)) → F) (z r : Fin (2 * μ) → F)
    (vals : Fin 77 → F) (a : Fin 30) : F :=
  match a.val with
  | 18 => hpValCol vals 0
  | 19 => hpValCol vals 1
  | 20 => hpValCol vals 2
  | 21 => hpValCol vals 3
  | 22 => hpValTreeHalf vals 0 0
  | 23 => hpValTreeHalf vals 1 0
  | 24 => hpValTreePt vals 0 (Fin.snoc r 0) 1
  | 25 => hpValTreePt vals 0 (Fin.snoc r 1) 2
  | 26 => hpValTreeHalf vals 2 0
  | 27 => hpValTreeHalf vals 3 0
  | 28 => hpValTreePt vals 1 (Fin.snoc r 0) 1
  | 29 => hpValTreePt vals 1 (Fin.snoc r 1) 2
  | _ => mleEval (hyperPlonkTables T' cellId z (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) a) r

/-- HyperPlonk verifier acceptance check evaluated directly from claimed bilinear evaluations
`vals : Fin 77 → F`. -/
@[expose] def hpCheckAccepts {F : Type u} [CommRing F] [DecidableEq F] {μ : ℕ}
    (T' : PlonkTable F (2 * μ)) (cellId : Fin 4 × Fin (2 ^ (2 * μ)) → F)
    (β γ lam : F) (z r : Fin (2 * μ) → F)
    (H_hp : (k : Fin (2 * μ)) → (Fin k.val → F) → Fin 6 → F)
    (vals : Fin 77 → F) : Bool :=
  let rootL := hpValTreePt vals 0 (rootPt (2 * μ)) 3
  let rootR := hpValTreePt vals 1 (rootPt (2 * μ)) 3
  decide (rootL = rootR) &&
    sumcheckVerify 5 (2 * μ) 0 H_hp r (hyperPlonkGate β γ lam (hpXVec T' cellId z r vals))

theorem hpCheckAccepts_eq {F : Type u} [CommRing F] [DecidableEq F] {μ : ℕ}
    (T' : PlonkTable F (2 * μ)) (cellId : Fin 4 × Fin (2 ^ (2 * μ)) → F)
    (β γ lam : F) (z r : Fin (2 * μ) → F)
    (H_hp : (k : Fin (2 * μ)) → (Fin k.val → F) → Fin 6 → F) (vals : Fin 77 → F) :
    hpCheckAccepts T' cellId β γ lam z r H_hp vals =
      (decide (hpValTreePt vals 0 (rootPt (2 * μ)) 3 = hpValTreePt vals 1 (rootPt (2 * μ)) 3) &&
        sumcheckVerify 5 (2 * μ) 0 H_hp r (hyperPlonkGate β γ lam (hpXVec T' cellId z r vals))) :=
  rfl

private lemma hpValCol_eq {F : Type u} [CommRing F] {s μ : ℕ} (hs : s ≤ 2 ^ μ) (h2s : 2 ^ μ ≤ 2 * s)
    (Ws : Fin 29 → Fin (s * s) → F) (r : Fin (2 * μ) → F) (vals : Fin 77 → F)
    (hv : ∀ p : Fin 77, vals p = tsBilinearEval (Ws (hpMatIdx p)) (hpAVec hs r p) (hpBVec hs r p))
    (c : Fin 4) :
    hpValCol vals c = mleEval (hpColsFromWs hs h2s Ws c) r := by
  by_cases hc : c.val = 0
  · simp only [hpValCol, hpColsFromWs, hc, ↓reduceIte, hv]
    simpa [hpMatIdx, hpAVec, hpBVec] using (mleEval_pad2D_eq_tsBilinearEval hs (Ws 0) r).symm
  · simp only [hpValCol, hpColsFromWs, hc, ↓reduceIte]
    rw [mleEval_quadReconstruct hs h2s]
    refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
    rw [hv]
    have hlt13 : 1 + 4 * (c.val - 1) + 2 * q₁.val + q₂.val < 13 := by omega
    have hne0 : 1 + 4 * (c.val - 1) + 2 * q₁.val + q₂.val ≠ 0 := by omega
    have hq1 : ((1 + 4 * (c.val - 1) + 2 * q₁.val + q₂.val - 1) % 4) / 2 = q₁.val := by omega
    have hq2 : (1 + 4 * (c.val - 1) + 2 * q₁.val + q₂.val - 1) % 2 = q₂.val := by omega
    simp only [hpMatIdx, hpAVec, hpBVec, hne0, hlt13, ↓reduceIte]
    congr 2
    · exact Fin.ext hq1
    · exact Fin.ext hq2

private lemma hpValTreeHalf_eq {F : Type u} [CommRing F] {s μ : ℕ}
    (hs : s ≤ 2 ^ μ) (h2s : 2 ^ μ ≤ 2 * s)
    (Ws : Fin 29 → Fin (s * s) → F) (r : Fin (2 * μ) → F) (vals : Fin 77 → F)
    (hv : ∀ p : Fin 77, vals p = tsBilinearEval (Ws (hpMatIdx p)) (hpAVec hs r p) (hpBVec hs r p))
    (side : Fin 2) (b : Fin 2) (k : Fin 4) :
    hpValTreeHalf vals ⟨2 * side.val + b.val, by omega⟩ k =
      mleEval (if b.val = 0 then treeTop (hpTreeFromWs hs h2s Ws side)
        else treeBot (hpTreeFromWs hs h2s Ws side)) (hpPt4 r k) := by
  have hhalf : (if b.val = 0 then treeTop (hpTreeFromWs hs h2s Ws side)
      else treeBot (hpTreeFromWs hs h2s Ws side)) =
      quadReconstruct hs h2s fun q₁ q₂ ↦
        Ws ⟨13 + 4 * (2 * side.val + b.val) + 2 * q₁.val + q₂.val, by omega⟩ := by
    fin_cases b
    · simp only [↓reduceIte, hpTreeFromWs, treeTop_mergeTree]
      congr 1; funext q₁ q₂; congr 1; ext; dsimp; omega
    · simp only [one_ne_zero, ↓reduceIte, hpTreeFromWs, treeBot_mergeTree]
      congr 1; funext q₁ q₂; congr 1; ext; dsimp; omega
  rw [hhalf, mleEval_quadReconstruct hs h2s]
  unfold hpValTreeHalf
  refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
  rw [hv]
  simp only [hpMatIdx, hpAVec, hpBVec]
  have hne0 : 13 + 16 * k.val + 4 * (2 * side.val + b.val) + 2 * q₁.val + q₂.val ≠ 0 := by omega
  have hge13 : ¬ 13 + 16 * k.val + 4 * (2 * side.val + b.val) + 2 * q₁.val + q₂.val < 13 := by
    omega
  simp only [hne0, hge13, ↓reduceIte, ↓reduceDIte]
  have hMat : (⟨13 + (13 + 16 * k.val + 4 * (2 * side.val + b.val) + 2 * q₁.val + q₂.val - 13) %
      16, by omega⟩ : Fin 29) =
      ⟨13 + 4 * (2 * side.val + b.val) + 2 * q₁.val + q₂.val, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hK : (⟨(13 + 16 * k.val + 4 * (2 * side.val + b.val) + 2 * q₁.val + q₂.val - 13) / 16,
      by omega⟩ : Fin 4) = k := Fin.ext (by dsimp; omega)
  have hQ1 : (⟨((13 + 16 * k.val + 4 * (2 * side.val + b.val) + 2 * q₁.val + q₂.val - 13) % 4) /
      2, by omega⟩ : Fin 2) = q₁ := Fin.ext (by dsimp; omega)
  have hQ2 : (⟨(13 + 16 * k.val + 4 * (2 * side.val + b.val) + 2 * q₁.val + q₂.val - 13) % 2,
      by omega⟩ : Fin 2) = q₂ := Fin.ext (by dsimp; omega)
  rw [hMat, hK, hQ1, hQ2]

private lemma hpValTreePt_eq {F : Type u} [CommRing F] {s μ : ℕ}
    (hs : s ≤ 2 ^ μ) (h2s : 2 ^ μ ≤ 2 * s)
    (Ws : Fin 29 → Fin (s * s) → F) (r : Fin (2 * μ) → F) (vals : Fin 77 → F)
    (hv : ∀ p : Fin 77, vals p = tsBilinearEval (Ws (hpMatIdx p)) (hpAVec hs r p) (hpBVec hs r p))
    (side : Fin 2) (pt : Fin (2 * μ + 1) → F) (k : Fin 4) (hpt : pt ∘ Fin.succ = hpPt4 r k) :
    hpValTreePt vals side pt k = mleEval (hpTreeFromWs hs h2s Ws side) pt := by
  rw [mleEval_tree_from_topBot, hpt]
  unfold hpValTreePt
  have htop := hpValTreeHalf_eq hs h2s Ws r vals hv side 0 k
  have hbot := hpValTreeHalf_eq hs h2s Ws r vals hv side 1 k
  simp only [Fin.val_zero, add_zero, ↓reduceIte, Fin.val_one, one_ne_zero] at htop hbot
  rw [htop, hbot]

/-- **Core algebraic bridge**: whenever `vals : Fin 77 → F` agrees with `tsBilinearEval` on `Ws`,
`hpCheckAccepts` equals `plonkPolyIOPAccepts` on the reconstructed `(cols', TL, TR)`. -/
theorem hpCheckAccepts_eq_plonkPolyIOPAccepts {F : Type u} [CommRing F] [DecidableEq F] {s μ : ℕ}
    (hs : s ≤ 2 ^ μ) (h2s : 2 ^ μ ≤ 2 * s)
    (T' : PlonkTable F (2 * μ)) (cellId : Fin 4 × Fin (2 ^ (2 * μ)) → F)
    (Ws : Fin 29 → Fin (s * s) → F) (β γ lam : F) (z r : Fin (2 * μ) → F)
    (H_hp : (k : Fin (2 * μ)) → (Fin k.val → F) → Fin 6 → F) (vals : Fin 77 → F)
    (hv : ∀ p : Fin 77, vals p = tsBilinearEval (Ws (hpMatIdx p)) (hpAVec hs r p) (hpBVec hs r p)) :
    hpCheckAccepts T' cellId β γ lam z r H_hp vals =
      plonkPolyIOPAccepts T' cellId (hpColsFromWs hs h2s Ws)
        (hpTreeFromWs hs h2s Ws 0) (hpTreeFromWs hs h2s Ws 1) β γ lam z r H_hp := by
  have hrootL : hpValTreePt vals 0 (rootPt (2 * μ)) 3 =
      hpTreeFromWs hs h2s Ws 0 ⟨1, by
        have := pow_succ 2 (2 * μ); have := Nat.one_le_pow (2 * μ) 2 (by omega); omega⟩ := by
    rw [hpValTreePt_eq hs h2s Ws r vals hv 0 (rootPt (2 * μ)) 3 rfl, mleEval_rootPt]
  have hrootR : hpValTreePt vals 1 (rootPt (2 * μ)) 3 =
      hpTreeFromWs hs h2s Ws 1 ⟨1, by
        have := pow_succ 2 (2 * μ); have := Nat.one_le_pow (2 * μ) 2 (by omega); omega⟩ := by
    rw [hpValTreePt_eq hs h2s Ws r vals hv 1 (rootPt (2 * μ)) 3 rfl, mleEval_rootPt]
  have hX : hpXVec T' cellId z r vals =
      fun a ↦ mleEval (hyperPlonkTables T' cellId z (hpColsFromWs hs h2s Ws)
        (hpTreeFromWs hs h2s Ws 0) (hpTreeFromWs hs h2s Ws 1) a) r := by
    funext a
    by_cases ha18 : a.val < 18
    · have hlt : hpXVec T' cellId z r vals a =
          mleEval (hyperPlonkTables T' cellId z (fun _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) a) r := by
        fin_cases a <;> first | rfl | (dsimp at ha18; omega)
      rw [hlt, hyperPlonkTables_of_lt18 T' cellId z _ (hpColsFromWs hs h2s Ws) _ _
        (hpTreeFromWs hs h2s Ws 0) (hpTreeFromWs hs h2s Ws 1) a ha18]
    · by_cases ha22 : a.val < 22
      · let c : Fin 4 := ⟨a.val - 18, by omega⟩
        have ha_eq : a = ⟨18 + c.val, by omega⟩ := Fin.ext (by dsimp [c]; omega)
        rw [ha_eq, hyperPlonkTables_col]
        have hx : ∀ c' : Fin 4, hpXVec T' cellId z r vals ⟨18 + c'.val, by omega⟩ =
            hpValCol vals c' := fun c' ↦ by fin_cases c' <;> rfl
        rw [hx c]; exact hpValCol_eq hs h2s Ws r vals hv c
      · let b : Fin 8 := ⟨a.val - 22, by omega⟩
        have ha_eq : a = ⟨22 + b.val, by omega⟩ := Fin.ext (by dsimp [b]; omega)
        rw [ha_eq, hyperPlonkTables_tree]
        have htr : ∀ b' : Fin 8, hpXVec T' cellId z r vals ⟨22 + b'.val, by omega⟩ =
            mleEval (![treeTop (hpTreeFromWs hs h2s Ws 0), treeBot (hpTreeFromWs hs h2s Ws 0),
              treeEven (hpTreeFromWs hs h2s Ws 0), treeOdd (hpTreeFromWs hs h2s Ws 0),
              treeTop (hpTreeFromWs hs h2s Ws 1), treeBot (hpTreeFromWs hs h2s Ws 1),
              treeEven (hpTreeFromWs hs h2s Ws 1), treeOdd (hpTreeFromWs hs h2s Ws 1)] b') r := by
          intro b'; fin_cases b'
          · have h := hpValTreeHalf_eq hs h2s Ws r vals hv 0 0 0; simpa [hpXVec, hpPt4] using h
          · have h := hpValTreeHalf_eq hs h2s Ws r vals hv 0 1 0; simpa [hpXVec, hpPt4] using h
          · have h := hpValTreePt_eq hs h2s Ws r vals hv 0 (Fin.snoc r 0) 1 rfl
            simpa [hpXVec, mleEval_treeEven] using h
          · have h := hpValTreePt_eq hs h2s Ws r vals hv 0 (Fin.snoc r 1) 2 rfl
            simpa [hpXVec, mleEval_treeOdd] using h
          · have h := hpValTreeHalf_eq hs h2s Ws r vals hv 1 0 0; simpa [hpXVec, hpPt4] using h
          · have h := hpValTreeHalf_eq hs h2s Ws r vals hv 1 1 0; simpa [hpXVec, hpPt4] using h
          · have h := hpValTreePt_eq hs h2s Ws r vals hv 1 (Fin.snoc r 0) 1 rfl
            simpa [hpXVec, mleEval_treeEven] using h
          · have h := hpValTreePt_eq hs h2s Ws r vals hv 1 (Fin.snoc r 1) 2 rfl
            simpa [hpXVec, mleEval_treeOdd] using h
        exact htr b
  rw [hpCheckAccepts_eq, plonkPolyIOPAccepts_eq, hrootL, hrootR, hX]

/-- HyperPlonk round-`0` verifier message history (`[[]]`). -/
@[expose] def hpHist1 {F : Type u} : Fin 1 → List F := fun _ ↦ []

/-- HyperPlonk round-`1` verifier message history (`[[], [β, γ]]`). -/
@[expose] def hpHist2 {F : Type u} (β γ : F) : Fin 2 → List F :=
  Fin.snoc (α := fun _ ↦ List F) hpHist1 [β, γ]

/-- HyperPlonk round-`2` verifier message history (`[[], [β, γ], lam :: z]`). -/
@[expose] def hpHist3 {F : Type u} {ν : ℕ} (β γ lam : F) (z : Fin ν → F) : Fin 3 → List F :=
  Fin.snoc (α := fun _ ↦ List F) (hpHist2 β γ) (lam :: List.ofFn z)

/-- HyperPlonk sumcheck message history appending `rPref` after `(β, γ, lam, z)`. -/
@[expose] def hpHistR {F : Type u} {ν k : ℕ} (β γ lam : F) (z : Fin ν → F) (rPref : Fin k → F) :
    Fin (3 + k) → List F :=
  appendMsgs (hpHist3 β γ lam z) fun t ↦ [rPref t]

theorem hpHistR_lt {F : Type u} {ν k : ℕ} (β γ lam : F) (z : Fin ν → F) (rPref : Fin k → F)
    {t : ℕ} (ht : t < 3) :
    hpHistR β γ lam z rPref ⟨t, by omega⟩ = hpHist3 β γ lam z ⟨t, ht⟩ := by
  simp [hpHistR, ht]

theorem hpHistR_zero {F : Type u} {ν k : ℕ} (β γ lam : F) (z : Fin ν → F) (rPref : Fin k → F) :
    hpHistR β γ lam z rPref ⟨0, by omega⟩ = [] := by
  rw [hpHistR_lt _ _ _ _ _ (by omega)]; rfl

theorem hpHistR_one {F : Type u} {ν k : ℕ} (β γ lam : F) (z : Fin ν → F) (rPref : Fin k → F) :
    hpHistR β γ lam z rPref ⟨1, by omega⟩ = [β, γ] := by
  rw [hpHistR_lt _ _ _ _ _ (by omega)]; rfl

theorem hpHistR_two {F : Type u} {ν k : ℕ} (β γ lam : F) (z : Fin ν → F) (rPref : Fin k → F) :
    hpHistR β γ lam z rPref ⟨2, by omega⟩ = lam :: List.ofFn z := by
  rw [hpHistR_lt _ _ _ _ _ (by omega)]; rfl

theorem hpHistR_ge {F : Type u} {ν k : ℕ} (β γ lam : F) (z : Fin ν → F) (rPref : Fin k → F)
    {t : ℕ} (ht : t < k) :
    hpHistR β γ lam z rPref ⟨3 + t, by omega⟩ = [rPref ⟨t, ht⟩] := by
  dsimp only [hpHistR]; rw [appendMsgs_of_ge _ _ _ (by dsimp; omega)]
  exact congrArg (fun x ↦ [rPref x]) (Fin.ext (by dsimp only; omega))

theorem hpHistR_agree {F : Type u} {ν k : ℕ} (hk : k ≤ ν) (β γ lam : F) (z r : Fin ν → F)
    {t : ℕ} (ht : t < 3 + k) :
    hpHistR β γ lam z r ⟨t, by omega⟩ = hpHistR β γ lam z (prefixVec hk r) ⟨t, ht⟩ := by
  simp only [hpHistR, appendMsgs_apply]; rfl

end PaperLib.Complexity
