/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.MultilinearSumcheck
public import PaperLib.InformationTheory.Coding.BaseFoldIOP
public import PaperLib.InformationTheory.Coding.TensorProximityGap

import CslibFrontier.Probability.PMF.UniformBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# TensorSwitch Proximity and Multi-Point Bilinear Evaluation IOP

Under standard Lean axioms, this module builds on `TensorProximityGap`, `MultilinearSumcheck`, and
`BaseFoldIOP` to formalize the batched TensorSwitch proximity-plus-evaluation interactive oracle
proof for square-tensor linear codes `E₀.tensor E₀` over arbitrary odd-characteristic finite
fields `F`.

## Main definitions

* `PaperLib.Complexity.tsBilinearEval`, `PaperLib.Complexity.tsLinearCoeff`,
  `PaperLib.Complexity.tsLinearRhs`: bilinear evaluation and linear-constraint system for
  TensorSwitch.
* `PaperLib.Complexity.tsBatchAccepts`: verifier acceptance predicate for batched TensorSwitch
  proximity and bilinear evaluation.

## Main results

* `PaperLib.Complexity.tsBatchAccepts_honest`: deterministic perfect completeness of batched
  TensorSwitch.
* `PaperLib.Complexity.tsBatch_soundness`: simultaneous proximity (`δ < δ₀ ^ 2 / 4`) and
  multi-point bilinear evaluation soundness of batched TensorSwitch.

## References

* B. Bünz, G. Fenzi, R. D. Rothblum, and W. Wang, *TensorSwitch: Nearly Optimal Polynomial
  Commitments from Tensor Codes*, Advances in Cryptology – CRYPTO 2026, Lecture Notes in Computer
  Science, Springer, 297–329, `doi:10.1007/978-3-032-35424-2_11`.
* H. Zeilberger, B. Chen, and B. Fisch, *BaseFold: Efficient Field-Agnostic Polynomial Commitment
  Schemes from Foldable Codes*, Advances in Cryptology – CRYPTO 2024, Springer.

## Tags

TensorSwitch, tensor codes, BaseFold, polynomial commitments, IOP
-/

public section

open scoped BigOperators ENNReal
open Cslib.Probability PaperLib.Coding

namespace PaperLib.Complexity

universe u

/-! ### 2. Batched TensorSwitch Proximity and Multi-Point Bilinear Evaluation IOP -/

/-- Coefficient table `tsLinearCoeff` for equation `e : Fin (tsNumEqs M_cnt E_cnt qCol qRow)`
acting on vector `v : Fin (tsNumVecs M_cnt E_cnt qCol)` and coordinate `k : Fin (2 ^ μ)`. -/
def tsLinearCoeff {F : Type u} [CommRing F] {s ℓ μ M_cnt E_cnt qCol qRow : ℕ}
    (E₀ : LinearEncodableCode F s ℓ) (hs : s ≤ 2 ^ μ)
    (matIdx : Fin E_cnt → Fin M_cnt) (aVec bVec : Fin E_cnt → Fin s → F)
    (zProx : Fin μ → F) (jCol : Fin qCol → Fin ℓ) (iRow : Fin qCol → Fin qRow → Fin ℓ)
    (e : Fin (tsNumEqs M_cnt E_cnt qCol qRow))
    (v : Fin (tsNumVecs M_cnt E_cnt qCol)) (k : Fin (2 ^ μ)) : F :=
  if hk : k.val < s then
    let ks : Fin s := ⟨k.val, hk⟩
    if h1 : e.val < E_cnt then
      let p : Fin E_cnt := ⟨e.val, h1⟩
      if v = tsIdxEval p then bVec p ks else 0
    else if h2 : e.val - E_cnt < M_cnt * qCol then
      let off := e.val - E_cnt
      have hq : 0 < qCol := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h2
      let m : Fin M_cnt := ⟨off / qCol, (Nat.div_lt_iff_lt_mul hq).mpr (by omega)⟩
      let r : Fin qCol := ⟨off % qCol, Nat.mod_lt _ hq⟩
      (if v = tsIdxProx m then tsGenMat E₀ (jCol r) ks else 0) -
        (if v = tsIdxCol m r then eqVec zProx ⟨ks.val, lt_of_lt_of_le ks.isLt hs⟩ else 0)
    else if h3 : e.val - (E_cnt + M_cnt * qCol) < E_cnt * qCol then
      let off := e.val - (E_cnt + M_cnt * qCol)
      have hq : 0 < qCol := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h3
      let p : Fin E_cnt := ⟨off / qCol, (Nat.div_lt_iff_lt_mul hq).mpr (by omega)⟩
      let r : Fin qCol := ⟨off % qCol, Nat.mod_lt _ hq⟩
      (if v = tsIdxEval p then tsGenMat E₀ (jCol r) ks else 0) -
        (if v = tsIdxCol (matIdx p) r then aVec p ks else 0)
    else
      let off := e.val - (E_cnt + M_cnt * qCol + E_cnt * qCol)
      have hq : 0 < qCol := Nat.pos_of_ne_zero fun h0 ↦ by
        have := e.isLt; simp [tsNumEqs_eq, h0] at this; omega
      have hr : 0 < qRow := Nat.pos_of_ne_zero fun h0 ↦ by
        have := e.isLt; simp [tsNumEqs_eq, h0] at this; omega
      let t : Fin qRow := ⟨off % qRow, Nat.mod_lt _ hr⟩
      let mr := off / qRow
      have hmr : mr < M_cnt * qCol := by
        have := lt_of_lt_of_eq e.isLt (tsNumEqs_eq _ _ _ _)
        exact (Nat.div_lt_iff_lt_mul hr).mpr (by omega)
      let m : Fin M_cnt := ⟨mr / qCol, (Nat.div_lt_iff_lt_mul hq).mpr (by omega)⟩
      let r : Fin qCol := ⟨mr % qCol, Nat.mod_lt _ hq⟩
      if v = tsIdxCol m r then tsGenMat E₀ (iRow r t) ks else 0
  else 0

/-- Right-hand side `tsLinearRhs` for equation `e : Fin (tsNumEqs M_cnt E_cnt qCol qRow)`. -/
@[expose] def tsLinearRhs {F : Type u} [Zero F] {ℓ M_cnt E_cnt qCol qRow : ℕ}
    (Ms : Fin M_cnt → Fin (ℓ * ℓ) → F) (vals : Fin E_cnt → F)
    (jCol : Fin qCol → Fin ℓ) (iRow : Fin qCol → Fin qRow → Fin ℓ)
    (e : Fin (tsNumEqs M_cnt E_cnt qCol qRow)) : F :=
  if h1 : e.val < E_cnt then
    vals ⟨e.val, h1⟩
  else if h2 : e.val - E_cnt < M_cnt * qCol then
    0
  else if h3 : e.val - (E_cnt + M_cnt * qCol) < E_cnt * qCol then
    0
  else
    let off := e.val - (E_cnt + M_cnt * qCol + E_cnt * qCol)
    have hq : 0 < qCol := Nat.pos_of_ne_zero fun h0 ↦ by
      have := e.isLt; simp [tsNumEqs_eq, h0] at this; omega
    have hr : 0 < qRow := Nat.pos_of_ne_zero fun h0 ↦ by
      have := e.isLt; simp [tsNumEqs_eq, h0] at this; omega
    let t : Fin qRow := ⟨off % qRow, Nat.mod_lt _ hr⟩
    let mr := off / qRow
    have hmr : mr < M_cnt * qCol := by
      have := lt_of_lt_of_eq e.isLt (tsNumEqs_eq _ _ _ _)
      exact (Nat.div_lt_iff_lt_mul hr).mpr (by omega)
    let m : Fin M_cnt := ⟨mr / qCol, (Nat.div_lt_iff_lt_mul hq).mpr (by omega)⟩
    let r : Fin qCol := ⟨mr % qCol, Nat.mod_lt _ hq⟩
    Ms m (finProdFinEquiv (iRow r t, jCol r))

/-- Combined coefficient vector for `v : Fin (tsNumVecs M_cnt E_cnt qCol)` under challenge `γ`. -/
def tsCombCoeff {F : Type u} [CommRing F] {s ℓ μ M_cnt E_cnt qCol qRow : ℕ}
    (E₀ : LinearEncodableCode F s ℓ) (hs : s ≤ 2 ^ μ)
    (matIdx : Fin E_cnt → Fin M_cnt) (aVec bVec : Fin E_cnt → Fin s → F)
    (zProx : Fin μ → F) (jCol : Fin qCol → Fin ℓ) (iRow : Fin qCol → Fin qRow → Fin ℓ)
    (γ : F) (v : Fin (tsNumVecs M_cnt E_cnt qCol)) (k : Fin (2 ^ μ)) : F :=
  ∑ e : Fin (tsNumEqs M_cnt E_cnt qCol qRow),
    γ ^ e.val * tsLinearCoeff E₀ hs matIdx aVec bVec zProx jCol iRow e v k

/-- Combined right-hand side under challenge `γ`. -/
@[expose] def tsCombRhs {F : Type u} [CommRing F] {ℓ M_cnt E_cnt qCol qRow : ℕ}
    (Ms : Fin M_cnt → Fin (ℓ * ℓ) → F) (vals : Fin E_cnt → F)
    (jCol : Fin qCol → Fin ℓ) (iRow : Fin qCol → Fin qRow → Fin ℓ) (γ : F) : F :=
  ∑ e : Fin (tsNumEqs M_cnt E_cnt qCol qRow),
    γ ^ e.val * tsLinearRhs Ms vals jCol iRow e

theorem tsCombRhs_congr {F : Type u} [CommRing F] {ℓ M_cnt E_cnt qCol qRow : ℕ}
    {Ms₁ Ms₂ : Fin M_cnt → Fin (ℓ * ℓ) → F} (vals : Fin E_cnt → F)
    (jCol : Fin qCol → Fin ℓ) (iRow : Fin qCol → Fin qRow → Fin ℓ) (γ : F)
    (hMs : ∀ m r t, Ms₁ m (finProdFinEquiv (iRow r t, jCol r)) =
      Ms₂ m (finProdFinEquiv (iRow r t, jCol r))) :
    tsCombRhs Ms₁ vals jCol iRow γ = tsCombRhs Ms₂ vals jCol iRow γ := by
  unfold tsCombRhs; refine Finset.sum_congr rfl fun e _ ↦ congrArg (γ ^ e.val * ·) ?_
  unfold tsLinearRhs; split_ifs <;> try rfl
  exact hMs _ _ _

/-- Degree-`2` inner-product sumcheck gate on `2 * R` inputs (`0..R-1`: coefficients, `R..2R-1`:
vectors). -/
@[expose]
def tsInnerGate {F : Type u} [CommRing F] (R : ℕ) (x : Fin (R + R) → F) : F :=
  ∑ v : Fin R, x (Fin.castAdd R v) * x (Fin.natAdd R v)

@[simp] theorem tsInnerGate_zero {F : Type u} [CommRing F] (x : Fin (0 + 0) → F) :
    tsInnerGate 0 x = 0 := by simp [tsInnerGate]

/-- Polynomial-ring counterpart of `tsInnerGate` (degree `≤ 2`). -/
noncomputable def tsInnerGatePoly {F : Type u} [CommRing F] (R : ℕ)
    (q : Fin (R + R) → Polynomial F) : Polynomial F :=
  ∑ v : Fin R, q (Fin.castAdd R v) * q (Fin.natAdd R v)

private lemma tsInnerGatePoly_eval {F : Type u} [CommRing F] (R : ℕ)
    (q : Fin (R + R) → Polynomial F) (x : F) :
    (tsInnerGatePoly R q).eval x = tsInnerGate R fun a ↦ (q a).eval x := by
  change (Polynomial.evalRingHom x) (tsInnerGatePoly R q) = _
  simp [tsInnerGatePoly, tsInnerGate, map_sum]

private lemma tsInnerGatePoly_natDegree_le {F : Type u} [CommRing F] (R : ℕ)
    (q : Fin (R + R) → Polynomial F) (hq : ∀ a, (q a).natDegree ≤ 1) :
    (tsInnerGatePoly R q).natDegree ≤ 2 := by
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun v _ ↦ ?_
  exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add (hq _) (hq _))

/-- Verifier acceptance predicate for batched TensorSwitch proximity and bilinear evaluation. -/
@[expose] def tsBatchAccepts {F : Type u} [Field F] [DecidableEq F]
    {s ℓ c μ M_cnt E_cnt qCol qRow : ℕ} (hc : 1 ≤ c)
    (E₀ : LinearEncodableCode F s ℓ) (hs : s ≤ 2 ^ μ) (fc : FoldableCode F c μ)
    (Ms : Fin M_cnt → Fin (ℓ * ℓ) → F)
    (matIdx : Fin E_cnt → Fin M_cnt) (aVec bVec : Fin E_cnt → Fin s → F) (vals : Fin E_cnt → F)
    (zProx : Fin μ → F)
    (πProx : Fin M_cnt → Fin (c * 2 ^ μ) → F)
    (πEval : Fin E_cnt → Fin (c * 2 ^ μ) → F)
    (jCol : Fin qCol → Fin ℓ)
    (πCol : Fin M_cnt → Fin qCol → Fin (c * 2 ^ μ) → F)
    (iRow : Fin qCol → Fin qRow → Fin ℓ)
    (γ : F)
    (H_sc : (k : Fin μ) → (Fin k.val → F) → Fin 3 → F)
    (z_sc : Fin μ → F)
    (y_sc : Fin (tsNumVecs M_cnt E_cnt qCol) → F)
    (η : Fin (tsNumVecs M_cnt E_cnt qCol) → F)
    (H_bf : (k : Fin μ) → (Fin k.val → F) → Fin 3 → F)
    (Pi_bf : (k : Fin μ) → (Fin (k.val + 1) → F) → Fin (c * 2 ^ (μ - 1 - k.val)) → F)
    (β_bf : Fin μ → F)
    (J_bf : (k : Fin μ) → Fin 64 → Fin (c * 2 ^ (μ - 1 - k.val))) : Bool :=
  let R := tsNumVecs M_cnt E_cnt qCol
  let πs : Fin R → Fin (c * 2 ^ μ) → F := tsPackVecs πProx πEval πCol
  let scOk := sumcheckVerify 2 μ (tsCombRhs Ms vals jCol iRow γ) H_sc z_sc
    (∑ v : Fin R, mleEval (tsCombCoeff E₀ hs matIdx aVec bVec zProx jCol iRow γ v) z_sc * y_sc v)
  let bfOk := baseFoldAccepts hc fc z_sc (∑ v : Fin R, η v * y_sc v)
    (fun idx ↦ ∑ v : Fin R, η v * πs v idx) H_bf Pi_bf β_bf J_bf
  scOk && bfOk

theorem tsBatchAccepts_eq {F : Type u} [Field F] [DecidableEq F]
    {s ℓ c μ M_cnt E_cnt qCol qRow : ℕ} (hc : 1 ≤ c)
    (E₀ : LinearEncodableCode F s ℓ) (hs : s ≤ 2 ^ μ) (fc : FoldableCode F c μ)
    (Ms : Fin M_cnt → Fin (ℓ * ℓ) → F) (matIdx : Fin E_cnt → Fin M_cnt)
    (aVec bVec : Fin E_cnt → Fin s → F) (vals : Fin E_cnt → F) (zProx : Fin μ → F)
    (πProx : Fin M_cnt → Fin (c * 2 ^ μ) → F) (πEval : Fin E_cnt → Fin (c * 2 ^ μ) → F)
    (jCol : Fin qCol → Fin ℓ) (πCol : Fin M_cnt → Fin qCol → Fin (c * 2 ^ μ) → F)
    (iRow : Fin qCol → Fin qRow → Fin ℓ) (γ : F)
    (H_sc : (k : Fin μ) → (Fin k.val → F) → Fin 3 → F) (z_sc : Fin μ → F)
    (y_sc : Fin (tsNumVecs M_cnt E_cnt qCol) → F) (η : Fin (tsNumVecs M_cnt E_cnt qCol) → F)
    (H_bf : (k : Fin μ) → (Fin k.val → F) → Fin 3 → F)
    (Pi_bf : (k : Fin μ) → (Fin (k.val + 1) → F) → Fin (c * 2 ^ (μ - 1 - k.val)) → F)
    (β_bf : Fin μ → F)
    (J_bf : (k : Fin μ) → Fin 64 → Fin (c * 2 ^ (μ - 1 - k.val))) :
    tsBatchAccepts hc E₀ hs fc Ms matIdx aVec bVec vals zProx πProx πEval jCol πCol iRow γ
      H_sc z_sc y_sc η H_bf Pi_bf β_bf J_bf =
      (sumcheckVerify 2 μ (tsCombRhs Ms vals jCol iRow γ) H_sc z_sc
        (∑ v, mleEval (tsCombCoeff E₀ hs matIdx aVec bVec zProx jCol iRow γ v) z_sc * y_sc v) &&
       baseFoldAccepts hc fc z_sc (∑ v, η v * y_sc v)
        (fun idx ↦ ∑ v, η v * tsPackVecs πProx πEval πCol v idx) H_bf Pi_bf β_bf J_bf) := rfl

/-- Zero-pad an `s`-vector to `Fin (2 ^ μ) → F`. -/
@[expose]
def tsPadVec {F : Type u} [Zero F] {s μ : ℕ} (_hs : s ≤ 2 ^ μ) (u : Fin s → F) : Fin (2 ^ μ) → F :=
  fun k ↦ if hk : k.val < s then u ⟨k.val, hk⟩ else 0

private lemma tsLinearEq_eval_sum {F : Type u} [CommRing F]
    {s ℓ μ M_cnt E_cnt qCol qRow : ℕ}
    (E₀ : LinearEncodableCode F s ℓ) (hs : s ≤ 2 ^ μ)
    (matIdx : Fin E_cnt → Fin M_cnt) (aVec bVec : Fin E_cnt → Fin s → F)
    (zProx : Fin μ → F) (jCol : Fin qCol → Fin ℓ) (iRow : Fin qCol → Fin qRow → Fin ℓ)
    (vecs : Fin (tsNumVecs M_cnt E_cnt qCol) → Fin (2 ^ μ) → F) :
    (∀ (p : Fin E_cnt),
      (∑ k : Fin s, bVec p k * vecs (tsIdxEval p) ⟨k.val, lt_of_lt_of_le k.isLt hs⟩) =
        ∑ v : Fin (tsNumVecs M_cnt E_cnt qCol), ∑ k : Fin (2 ^ μ),
          tsLinearCoeff E₀ hs matIdx aVec bVec zProx jCol iRow
            ⟨p.val, by rw [tsNumEqs_eq]; omega⟩ v k * vecs v k) ∧
    (∀ (m : Fin M_cnt) (r : Fin qCol),
      (E₀.encode (fun ks : Fin s ↦ vecs (tsIdxProx m) ⟨ks.val, lt_of_lt_of_le ks.isLt hs⟩)
          (jCol r) -
        ∑ ks : Fin s, eqVec zProx ⟨ks.val, lt_of_lt_of_le ks.isLt hs⟩ *
          vecs (tsIdxCol m r) ⟨ks.val, lt_of_lt_of_le ks.isLt hs⟩) =
        ∑ v : Fin (tsNumVecs M_cnt E_cnt qCol), ∑ k : Fin (2 ^ μ),
          tsLinearCoeff E₀ hs matIdx aVec bVec zProx jCol iRow
            ⟨E_cnt + (m.val * qCol + r.val), by
              rw [tsNumEqs_eq]
              have : m.val * qCol + r.val < M_cnt * qCol := by
                have hm : m.val + 1 ≤ M_cnt := m.isLt; have hr := r.isLt; nlinarith
              omega⟩ v k * vecs v k) ∧
    (∀ (p : Fin E_cnt) (r : Fin qCol),
      (E₀.encode (fun ks : Fin s ↦ vecs (tsIdxEval p) ⟨ks.val, lt_of_lt_of_le ks.isLt hs⟩)
          (jCol r) -
        ∑ ks : Fin s, aVec p ks *
          vecs (tsIdxCol (matIdx p) r) ⟨ks.val, lt_of_lt_of_le ks.isLt hs⟩) =
        ∑ v : Fin (tsNumVecs M_cnt E_cnt qCol), ∑ k : Fin (2 ^ μ),
          tsLinearCoeff E₀ hs matIdx aVec bVec zProx jCol iRow
            ⟨E_cnt + M_cnt * qCol + (p.val * qCol + r.val), by
              rw [tsNumEqs_eq]
              have : p.val * qCol + r.val < E_cnt * qCol := by
                have hp : p.val + 1 ≤ E_cnt := p.isLt; have hr := r.isLt; nlinarith
              omega⟩ v k * vecs v k) ∧
    (∀ (m : Fin M_cnt) (r : Fin qCol) (t : Fin qRow),
      E₀.encode (fun ks : Fin s ↦ vecs (tsIdxCol m r) ⟨ks.val, lt_of_lt_of_le ks.isLt hs⟩)
          (iRow r t) =
        ∑ v : Fin (tsNumVecs M_cnt E_cnt qCol), ∑ k : Fin (2 ^ μ),
          tsLinearCoeff E₀ hs matIdx aVec bVec zProx jCol iRow
            ⟨E_cnt + M_cnt * qCol + E_cnt * qCol + ((m.val * qCol + r.val) * qRow + t.val), by
              rw [tsNumEqs_eq]
              have h1 : m.val * qCol + r.val < M_cnt * qCol := by
                have hm : m.val + 1 ≤ M_cnt := m.isLt; have hr := r.isLt; nlinarith
              have h2 : (m.val * qCol + r.val) * qRow + t.val < M_cnt * qCol * qRow := by
                have ht := t.isLt; nlinarith
              omega⟩ v k * vecs v k) := by
  have hpad_sum : ∀ (f : Fin s → F),
      (∑ k : Fin (2 ^ μ), if hk : k.val < s then f ⟨k.val, hk⟩ else 0) = ∑ ks : Fin s, f ks := by
    intro f
    rw [← Finset.sum_subset (s₁ := Finset.univ.filter fun k : Fin (2 ^ μ) ↦ k.val < s)
      (Finset.subset_univ _)]
    · refine Finset.sum_bij (fun k hk ↦ ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val (n := s)) h))
        (fun ks _ ↦ ⟨⟨ks.val, lt_of_lt_of_le ks.isLt hs⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ks.isLt⟩, rfl⟩)
        (fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2])
    · intro k _ hk; have hnot : ¬ k.val < s := (by simpa using hk); simp [hnot]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    rw [Finset.sum_comm, ← hpad_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.val < s
    · simp only [hk, ↓reduceDIte, tsLinearCoeff, p.isLt, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    · simp [tsLinearCoeff, hk]
  · intro m r
    have hq : 0 < qCol := Nat.pos_of_ne_zero (by have := r.isLt; omega)
    have hmr : m.val * qCol + r.val < M_cnt * qCol := by
      have hm : m.val + 1 ≤ M_cnt := m.isLt; have hr := r.isLt; nlinarith
    have hnot1 : ¬ E_cnt + (m.val * qCol + r.val) < E_cnt := by omega
    have hdiv : (m.val * qCol + r.val) / qCol = m.val := by
      rw [mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt r.isLt, add_zero]
    have hmod : (m.val * qCol + r.val) % qCol = r.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    rw [encode_eq_sum_tsGenMat, ← Finset.sum_sub_distrib, Finset.sum_comm, ← hpad_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.val < s
    · simp only [hk, ↓reduceDIte, tsLinearCoeff, hnot1, Nat.add_sub_cancel_left, hmr, sub_mul,
        ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hm_eq : ∀ h, (⟨(m.val * qCol + r.val) / qCol, h⟩ : Fin M_cnt) = m := fun _ ↦ Fin.ext hdiv
      have hr_eq : ∀ h, (⟨(m.val * qCol + r.val) % qCol, h⟩ : Fin qCol) = r := fun _ ↦ Fin.ext hmod
      simp only [hm_eq, hr_eq]
    · simp [tsLinearCoeff, hk]
  · intro p r
    have hq : 0 < qCol := Nat.pos_of_ne_zero (by have := r.isLt; omega)
    have hpr : p.val * qCol + r.val < E_cnt * qCol := by
      have hp : p.val + 1 ≤ E_cnt := p.isLt; have hr := r.isLt; nlinarith
    have hnot1 : ¬ E_cnt + M_cnt * qCol + (p.val * qCol + r.val) < E_cnt := by omega
    have hnot2 : ¬ E_cnt + M_cnt * qCol + (p.val * qCol + r.val) - E_cnt < M_cnt * qCol := by omega
    have hdiv : (p.val * qCol + r.val) / qCol = p.val := by
      rw [mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt r.isLt, add_zero]
    have hmod : (p.val * qCol + r.val) % qCol = r.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    rw [encode_eq_sum_tsGenMat, ← Finset.sum_sub_distrib, Finset.sum_comm, ← hpad_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.val < s
    · simp only [hk, ↓reduceDIte, tsLinearCoeff, hnot1, hnot2, Nat.add_sub_cancel_left, hpr,
        sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      have hp_eq : (⟨(p.val * qCol + r.val) / qCol, by rw [hdiv]; exact p.isLt⟩ : Fin E_cnt) = p :=
        Fin.ext hdiv
      have hr_eq : (⟨(p.val * qCol + r.val) % qCol, by rw [hmod]; exact r.isLt⟩ : Fin qCol) = r :=
        Fin.ext hmod
      simp only [hp_eq, hr_eq]
    · simp [tsLinearCoeff, hk]
  · intro m r t
    have hq : 0 < qCol := Nat.pos_of_ne_zero (by have := r.isLt; omega)
    have hqr : 0 < qRow := Nat.pos_of_ne_zero (by have := t.isLt; omega)
    have hmr : m.val * qCol + r.val < M_cnt * qCol := by
      have hm : m.val + 1 ≤ M_cnt := m.isLt; have hr := r.isLt; nlinarith
    have hnot1 : ¬ E_cnt + M_cnt * qCol + E_cnt * qCol +
        ((m.val * qCol + r.val) * qRow + t.val) < E_cnt := by omega
    have hnot2 : ¬ E_cnt + M_cnt * qCol + E_cnt * qCol +
        ((m.val * qCol + r.val) * qRow + t.val) - E_cnt < M_cnt * qCol := by omega
    have hnot3 : ¬ E_cnt + M_cnt * qCol + E_cnt * qCol +
        ((m.val * qCol + r.val) * qRow + t.val) - (E_cnt + M_cnt * qCol) < E_cnt * qCol := by omega
    have hdiv1 : ((m.val * qCol + r.val) * qRow + t.val) / qRow = m.val * qCol + r.val := by
      rw [mul_comm, Nat.mul_add_div hqr, Nat.div_eq_of_lt t.isLt, add_zero]
    have hmod1 : ((m.val * qCol + r.val) * qRow + t.val) % qRow = t.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
    have hdiv2 : (m.val * qCol + r.val) / qCol = m.val := by
      rw [mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt r.isLt, add_zero]
    have hmod2 : (m.val * qCol + r.val) % qCol = r.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
    rw [encode_eq_sum_tsGenMat, Finset.sum_comm, ← hpad_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k.val < s
    · simp only [hk, ↓reduceDIte, tsLinearCoeff, hnot1, hnot2, hnot3, Nat.add_sub_cancel_left,
        ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have ht_eq : ∀ h, (⟨((m.val * qCol + r.val) * qRow + t.val) % qRow, h⟩ : Fin qRow) = t :=
        fun _ ↦ Fin.ext hmod1
      have hm_eq : ∀ h, (⟨(((m.val * qCol + r.val) * qRow + t.val) / qRow) / qCol, h⟩ :
          Fin M_cnt) = m := fun _ ↦ Fin.ext (by dsimp only; rw [hdiv1, hdiv2])
      have hr_eq : ∀ h, (⟨(((m.val * qCol + r.val) * qRow + t.val) / qRow) % qCol, h⟩ :
          Fin qCol) = r := fun _ ↦ Fin.ext (by dsimp only; rw [hdiv1, hmod2])
      simp only [ht_eq, hm_eq, hr_eq]
    · simp [tsLinearCoeff, hk]

private lemma tsLinearRhs_row_eq {F : Type u} [Zero F] {ℓ M_cnt E_cnt qCol qRow : ℕ}
    (Ms : Fin M_cnt → Fin (ℓ * ℓ) → F) (vals : Fin E_cnt → F)
    (jCol : Fin qCol → Fin ℓ) (iRow : Fin qCol → Fin qRow → Fin ℓ)
    (m₀ : Fin M_cnt) (r₀ : Fin qCol) (t₀ : Fin qRow)
    (he : E_cnt + M_cnt * qCol + E_cnt * qCol +
      ((m₀.val * qCol + r₀.val) * qRow + t₀.val) < tsNumEqs M_cnt E_cnt qCol qRow) :
    tsLinearRhs Ms vals jCol iRow
      ⟨E_cnt + M_cnt * qCol + E_cnt * qCol + ((m₀.val * qCol + r₀.val) * qRow + t₀.val), he⟩ =
      Ms m₀ (finProdFinEquiv (iRow r₀ t₀, jCol r₀)) := by
  have hq : 0 < qCol := Nat.pos_of_ne_zero (by have := r₀.isLt; omega)
  have hqr : 0 < qRow := Nat.pos_of_ne_zero (by have := t₀.isLt; omega)
  have hnot1 : ¬ E_cnt + M_cnt * qCol + E_cnt * qCol +
      ((m₀.val * qCol + r₀.val) * qRow + t₀.val) < E_cnt := by omega
  have hnot2 : ¬ E_cnt + M_cnt * qCol + E_cnt * qCol +
      ((m₀.val * qCol + r₀.val) * qRow + t₀.val) - E_cnt < M_cnt * qCol := by omega
  have hnot3 : ¬ E_cnt + M_cnt * qCol + E_cnt * qCol +
      ((m₀.val * qCol + r₀.val) * qRow + t₀.val) - (E_cnt + M_cnt * qCol) < E_cnt * qCol := by
    omega
  have hdiv1 : ((m₀.val * qCol + r₀.val) * qRow + t₀.val) / qRow = m₀.val * qCol + r₀.val := by
    rw [mul_comm, Nat.mul_add_div hqr, Nat.div_eq_of_lt t₀.isLt, add_zero]
  have hmod1 : ((m₀.val * qCol + r₀.val) * qRow + t₀.val) % qRow = t₀.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t₀.isLt]
  have hdiv2 : (m₀.val * qCol + r₀.val) / qCol = m₀.val := by
    rw [mul_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt r₀.isLt, add_zero]
  have hmod2 : (m₀.val * qCol + r₀.val) % qCol = r₀.val := by
    rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r₀.isLt]
  simp only [tsLinearRhs, hnot1, hnot2, hnot3, ↓reduceDIte, Nat.add_sub_cancel_left]
  exact congrArg₂ Ms (Fin.ext (by dsimp; rw [hdiv1, hdiv2])) <| congrArg finProdFinEquiv <|
    Prod.ext (congrArg₂ iRow (Fin.ext (by dsimp; rw [hdiv1, hmod2])) (Fin.ext hmod1))
      (congrArg jCol (Fin.ext (by dsimp; rw [hdiv1, hmod2])))

/-- **Perfect completeness of batched TensorSwitch**: on honest tensor codewords
`Ms m = (E₀.tensor E₀).encode (Ws m)` with
`tsBilinearEval (Ws (matIdx p)) (aVec p) (bVec p) = vals p`,
the honest prover passes `tsBatchAccepts` deterministically for every choice of verifier coins. -/
theorem tsBatchAccepts_honest {F : Type u} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {s ℓ c μ M_cnt E_cnt qCol qRow : ℕ} (hc : 1 ≤ c)
    (E₀ : LinearEncodableCode F s ℓ) (hs : s ≤ 2 ^ μ) (fc : FoldableCode F c μ)
    (Ws : Fin M_cnt → Fin (s * s) → F)
    (matIdx : Fin E_cnt → Fin M_cnt) (aVec bVec : Fin E_cnt → Fin s → F)
    (zProx : Fin μ → F) (jCol : Fin qCol → Fin ℓ) (iRow : Fin qCol → Fin qRow → Fin ℓ)
    (γ : F) (z_sc : Fin μ → F) (η : Fin (tsNumVecs M_cnt E_cnt qCol) → F)
    (β_bf : Fin μ → F)
    (J_bf : (k : Fin μ) → Fin 64 → Fin (c * 2 ^ (μ - 1 - k.val))) :
    let Ms := fun m ↦ (E₀.tensor E₀).encode (Ws m)
    let vals := fun p ↦ tsBilinearEval (Ws (matIdx p)) (aVec p) (bVec p)
    let uProx : Fin M_cnt → Fin (2 ^ μ) → F := fun m ↦
      tsPadVec hs fun k ↦ ∑ r : Fin s,
        eqVec zProx ⟨r.val, lt_of_lt_of_le r.isLt hs⟩ * Ws m (finProdFinEquiv (r, k))
    let uEval : Fin E_cnt → Fin (2 ^ μ) → F := fun p ↦
      tsPadVec hs fun k ↦ ∑ r : Fin s, aVec p r * Ws (matIdx p) (finProdFinEquiv (r, k))
    let cCol : Fin M_cnt → Fin qCol → Fin (2 ^ μ) → F := fun m r ↦
      tsPadVec hs (tsRowEncode E₀ (Ws m) (jCol r))
    let R := tsNumVecs M_cnt E_cnt qCol
    let vecs : Fin R → Fin (2 ^ μ) → F := tsPackVecs uProx uEval cCol
    let scTables : Fin (R + R) → Fin (2 ^ μ) → F :=
      Fin.addCases (tsCombCoeff E₀ hs matIdx aVec bVec zProx jCol iRow γ) vecs
    let H_sc := polySumcheckHonestH (d := 2) (tsInnerGatePoly R) scTables
    let y_sc := fun v : Fin R ↦ mleEval (vecs v) z_sc
    let mComb : Fin (2 ^ μ) → F := fun k ↦ ∑ v : Fin R, η v * vecs v k
    tsBatchAccepts hc E₀ hs fc Ms matIdx aVec bVec vals zProx
      (fun m ↦ fc.encode μ le_rfl (uProx m))
      (fun p ↦ fc.encode μ le_rfl (uEval p))
      jCol (fun m r ↦ fc.encode μ le_rfl (cCol m r))
      iRow γ H_sc z_sc y_sc η
      (baseFoldHonestH mComb z_sc) (baseFoldHonestPi fc mComb) β_bf J_bf = true := by
  intro Ms vals uProx uEval cCol R vecs scTables H_sc y_sc mComb
  have heqAll : ∀ e : Fin (tsNumEqs M_cnt E_cnt qCol qRow),
      (∑ v : Fin R, ∑ k : Fin (2 ^ μ),
        tsLinearCoeff E₀ hs matIdx aVec bVec zProx jCol iRow e v k * vecs v k) =
      tsLinearRhs Ms vals jCol iRow e := by
    intro e
    obtain ⟨h1, h2', h3, h4⟩ := tsLinearEq_eval_sum E₀ hs matIdx aVec bVec zProx jCol iRow vecs
    by_cases he1 : e.val < E_cnt
    · let p : Fin E_cnt := ⟨e.val, he1⟩
      have he_eq : e = ⟨p.val, by rw [tsNumEqs_eq]; omega⟩ := Fin.ext rfl
      rw [he_eq, ← h1 p]
      simp only [tsLinearRhs, p, he1, ↓reduceDIte, vals, tsBilinearEval_eq, vecs, tsPackVecs_eval,
        uEval, tsPadVec, Fin.is_lt]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · by_cases he2 : e.val - E_cnt < M_cnt * qCol
      · have hq : 0 < qCol := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at he2
        let m : Fin M_cnt := ⟨(e.val - E_cnt) / qCol, (Nat.div_lt_iff_lt_mul hq).mpr (by omega)⟩
        let r : Fin qCol := ⟨(e.val - E_cnt) % qCol, Nat.mod_lt _ hq⟩
        have hmr : m.val * qCol + r.val < M_cnt * qCol := by
          have hm : m.val + 1 ≤ M_cnt := m.isLt; have hr := r.isLt; nlinarith
        have he_eq : e = ⟨E_cnt + (m.val * qCol + r.val), by rw [tsNumEqs_eq]; omega⟩ := by
          ext; dsimp [m, r]
          have hdm := Nat.div_add_mod (e.val - E_cnt) qCol; rw [mul_comm] at hdm; omega
        rw [he_eq, ← h2' m r]
        have hnot1 : ¬ E_cnt + (m.val * qCol + r.val) < E_cnt := by omega
        simp only [tsLinearRhs, hnot1, Nat.add_sub_cancel_left, hmr, ↓reduceDIte]
        have hpr : (fun ks : Fin s ↦ vecs (tsIdxProx m) ⟨ks.val, lt_of_lt_of_le ks.isLt hs⟩) =
            fun k ↦ ∑ i : Fin s,
              eqVec zProx ⟨i.val, lt_of_lt_of_le i.isLt hs⟩ * Ws m (finProdFinEquiv (i, k)) := by
          funext ks; simp [vecs, tsPackVecs_prox, uProx, tsPadVec, ks.isLt]
        have hco : ∀ ks : Fin s, vecs (tsIdxCol m r) ⟨ks.val, lt_of_lt_of_le ks.isLt hs⟩ =
            tsRowEncode E₀ (Ws m) (jCol r) ks := fun ks ↦ by
          simp [vecs, tsPackVecs_col, cCol, tsPadVec, ks.isLt]
        simp_rw [hpr, hco]; rw [sum_mul_tsRowEncode, sub_self]
      · by_cases he3 : e.val - (E_cnt + M_cnt * qCol) < E_cnt * qCol
        · have hq : 0 < qCol := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at he3
          let off := e.val - (E_cnt + M_cnt * qCol)
          let p : Fin E_cnt := ⟨off / qCol, (Nat.div_lt_iff_lt_mul hq).mpr (by omega)⟩
          let r : Fin qCol := ⟨off % qCol, Nat.mod_lt _ hq⟩
          have hpr : p.val * qCol + r.val < E_cnt * qCol := by
            have hp : p.val + 1 ≤ E_cnt := p.isLt; have hr := r.isLt; nlinarith
          have he_eq : e = ⟨E_cnt + M_cnt * qCol + (p.val * qCol + r.val), by
              rw [tsNumEqs_eq]; omega⟩ := by
            ext; dsimp only [p, r, off]
            have hdm := Nat.div_add_mod (e.val - (E_cnt + M_cnt * qCol)) qCol
            rw [mul_comm] at hdm; omega
          rw [he_eq, ← h3 p r]
          have hnot1 : ¬ E_cnt + M_cnt * qCol + (p.val * qCol + r.val) < E_cnt := by omega
          have hnot2 : ¬ E_cnt + M_cnt * qCol + (p.val * qCol + r.val) - E_cnt < M_cnt * qCol := by
            omega
          simp only [tsLinearRhs, hnot1, hnot2, Nat.add_sub_cancel_left, hpr, ↓reduceDIte]
          have hev : (fun ks : Fin s ↦ vecs (tsIdxEval p) ⟨ks.val, lt_of_lt_of_le ks.isLt hs⟩) =
              fun k ↦ ∑ i : Fin s, aVec p i * Ws (matIdx p) (finProdFinEquiv (i, k)) := by
            funext ks; simp [vecs, tsPackVecs_eval, uEval, tsPadVec, ks.isLt]
          have hco : ∀ ks : Fin s,
              vecs (tsIdxCol (matIdx p) r) ⟨ks.val, lt_of_lt_of_le ks.isLt hs⟩ =
              tsRowEncode E₀ (Ws (matIdx p)) (jCol r) ks := fun ks ↦ by
            simp [vecs, tsPackVecs_col, cCol, tsPadVec, ks.isLt]
          simp_rw [hev, hco]; rw [sum_mul_tsRowEncode, sub_self]
        · have hq : 0 < qCol := Nat.pos_of_ne_zero fun h0 ↦ by
            have := e.isLt; simp [tsNumEqs_eq, h0] at this; omega
          have hqr : 0 < qRow := Nat.pos_of_ne_zero fun h0 ↦ by
            have := e.isLt; simp [tsNumEqs_eq, h0] at this; omega
          let off := e.val - (E_cnt + M_cnt * qCol + E_cnt * qCol)
          let t : Fin qRow := ⟨off % qRow, Nat.mod_lt _ hqr⟩
          let mr := off / qRow
          have hmr : mr < M_cnt * qCol := by
            have := lt_of_lt_of_eq e.isLt (tsNumEqs_eq _ _ _ _)
            exact (Nat.div_lt_iff_lt_mul hqr).mpr (by omega)
          let m : Fin M_cnt := ⟨mr / qCol, (Nat.div_lt_iff_lt_mul hq).mpr (by omega)⟩
          let r : Fin qCol := ⟨mr % qCol, Nat.mod_lt _ hq⟩
          have hlt_all : E_cnt + M_cnt * qCol + E_cnt * qCol +
              ((m.val * qCol + r.val) * qRow + t.val) < tsNumEqs M_cnt E_cnt qCol qRow := by
            rw [tsNumEqs_eq]
            have h1' : m.val * qCol + r.val < M_cnt * qCol := by
              have hm : m.val + 1 ≤ M_cnt := m.isLt; have hr := r.isLt; nlinarith
            have h2'' : (m.val * qCol + r.val) * qRow + t.val < M_cnt * qCol * qRow := by
              have ht := t.isLt; nlinarith
            omega
          have he_eq : e = ⟨E_cnt + M_cnt * qCol + E_cnt * qCol +
              ((m.val * qCol + r.val) * qRow + t.val), hlt_all⟩ := by
            ext
            have hdm1 := Nat.div_add_mod off qRow
            have hdm2 := Nat.div_add_mod (off / qRow) qCol
            rw [mul_comm] at hdm1 hdm2; dsimp only [m, r, t, mr]
            rw [hdm2, hdm1]; dsimp [off]; omega
          rw [he_eq, ← h4 m r t, tsLinearRhs_row_eq Ms vals jCol iRow m r t hlt_all]
          have hco : (fun ks : Fin s ↦ vecs (tsIdxCol m r) ⟨ks.val, lt_of_lt_of_le ks.isLt hs⟩) =
              tsRowEncode E₀ (Ws m) (jCol r) := funext fun ks ↦ by
            simp [vecs, tsPackVecs_col, cCol, tsPadVec, ks.isLt]
          rw [hco, ← tensor_encode_entry]
  have hsc_sum : (∑ k : Fin (2 ^ μ), tsInnerGate R fun a ↦ scTables a k) =
      tsCombRhs Ms vals jCol iRow γ := by
    simp only [tsInnerGate, scTables, Fin.addCases_left, Fin.addCases_right, tsCombCoeff, tsCombRhs]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    calc _ = ∑ v : Fin R, ∑ e : Fin (tsNumEqs M_cnt E_cnt qCol qRow), ∑ k : Fin (2 ^ μ),
          γ ^ e.val * tsLinearCoeff E₀ hs matIdx aVec bVec zProx jCol iRow e v k * vecs v k :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ e : Fin (tsNumEqs M_cnt E_cnt qCol qRow), ∑ v : Fin R, ∑ k : Fin (2 ^ μ),
          γ ^ e.val * tsLinearCoeff E₀ hs matIdx aVec bVec zProx jCol iRow e v k * vecs v k :=
          Finset.sum_comm
      _ = ∑ e : Fin (tsNumEqs M_cnt E_cnt qCol qRow), γ ^ e.val *
            ∑ v : Fin R, ∑ k : Fin (2 ^ μ),
              tsLinearCoeff E₀ hs matIdx aVec bVec zProx jCol iRow e v k * vecs v k :=
          Finset.sum_congr rfl fun e _ ↦ by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = _ := Finset.sum_congr rfl fun e _ ↦ by rw [heqAll e]
  have hsc_ok : sumcheckVerify 2 μ (tsCombRhs Ms vals jCol iRow γ) H_sc z_sc
      (∑ v : Fin R, mleEval (tsCombCoeff E₀ hs matIdx aVec bVec zProx jCol iRow γ v) z_sc *
        y_sc v) = true := by
    rw [← hsc_sum]
    simpa only [tsInnerGate, scTables, Fin.addCases_left, Fin.addCases_right, y_sc] using
      sumcheck_honest_complete (tsInnerGate R) (tsInnerGatePoly R)
        (tsInnerGatePoly_natDegree_le R) (tsInnerGatePoly_eval R) scTables z_sc
  have hbf_ok : baseFoldAccepts hc fc z_sc (∑ v : Fin R, η v * y_sc v)
      (fun idx ↦ ∑ v : Fin R, η v *
        tsPackVecs (fun m ↦ fc.encode μ le_rfl (uProx m))
          (fun p ↦ fc.encode μ le_rfl (uEval p))
          (fun m r ↦ fc.encode μ le_rfl (cCol m r)) v idx)
      (baseFoldHonestH mComb z_sc) (baseFoldHonestPi fc mComb) β_bf J_bf = true := by
    have henc_pack : tsPackVecs (fun m ↦ fc.encode μ le_rfl (uProx m))
        (fun p ↦ fc.encode μ le_rfl (uEval p))
        (fun m r ↦ fc.encode μ le_rfl (cCol m r)) =
        fun v ↦ fc.encode μ le_rfl (vecs v) := funext fun v ↦ by
      dsimp only [vecs]; rw [tsPackVecs_apply, tsPackVecs_apply]; split_ifs <;> rfl
    have hcomb_enc : (fun idx ↦ ∑ v : Fin R, η v * fc.encode μ le_rfl (vecs v) idx) =
        fc.encode μ le_rfl mComb := by
      have hm : mComb = ∑ v : Fin R, η v • vecs v := by funext k; simp [mComb, Finset.sum_apply]
      rw [hm, map_sum]
      funext idx; simp [Finset.sum_apply, map_smul]
    have hcomb_val : (∑ v : Fin R, η v * y_sc v) = mleEval mComb z_sc := by
      have h1 := mleEval_sum Finset.univ (fun (v : Fin R) k ↦ η v * vecs v k) z_sc
      exact (Finset.sum_congr rfl fun v _ ↦ (mleEval_smul (η v) (vecs v) z_sc).symm).trans h1.symm
    rw [henc_pack, hcomb_enc, hcomb_val]
    exact baseFoldAccepts_honest h2 hc fc mComb z_sc β_bf J_bf
  dsimp only [tsBatchAccepts]
  rw [hsc_ok, hbf_ok]; rfl

section TSSoundness

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]
  {s ℓ c μ M_cnt E_cnt qCol qRow : ℕ} [NeZero ℓ] [NeZero c]

omit [NeZero ℓ] in
private lemma tsBatch_inner_soundness (h2 : (2 : F) ≠ 0) (hc : 8 ≤ c) (hs : s ≤ 2 ^ μ)
    (E₀ : LinearEncodableCode F s ℓ) (fc : FoldableCode F c μ)
    (hgood : ∀ (j : ℕ) (hj : j ≤ μ) (m : Fin (2 ^ j) → F), m ≠ 0 →
      3 * (c * 2 ^ j) ≤ 4 * hammingNorm (fc.encode j hj m))
    (Ms : Fin M_cnt → Fin (ℓ * ℓ) → F) (matIdx : Fin E_cnt → Fin M_cnt)
    (aVec bVec : Fin E_cnt → Fin s → F) (vals : Fin E_cnt → F)
    (zProx : Fin μ → F) (πProx_z : Fin M_cnt → Fin (c * 2 ^ μ) → F)
    (πEval_z : Fin E_cnt → Fin (c * 2 ^ μ) → F) (jCol : Fin qCol → Fin ℓ)
    (πCol_zj : Fin M_cnt → Fin qCol → Fin (c * 2 ^ μ) → F) (iRow : Fin qCol → Fin qRow → Fin ℓ)
    (H_sc : F → (k : Fin μ) → (Fin k.val → F) → Fin 3 → F)
    (y_sc : F → (Fin μ → F) → Fin (tsNumVecs M_cnt E_cnt qCol) → F)
    (H_bf : F → (Fin μ → F) → (Fin (tsNumVecs M_cnt E_cnt qCol) → F) →
      (k : Fin μ) → (Fin k.val → F) → Fin 3 → F)
    (Pi_bf : F → (Fin μ → F) → (Fin (tsNumVecs M_cnt E_cnt qCol) → F) →
      (k : Fin μ) → (Fin (k.val + 1) → F) → Fin (c * 2 ^ (μ - 1 - k.val)) → F)
    (hviol : ∀ vecs : Fin (tsNumVecs M_cnt E_cnt qCol) → Fin (2 ^ μ) → F,
      hammingDist (fun j v ↦ tsPackVecs πProx_z πEval_z πCol_zj v j)
        (fun j v ↦ fc.encode μ le_rfl (vecs v) j) ≤ c * 2 ^ μ / 8 →
      ∃ e : Fin (tsNumEqs M_cnt E_cnt qCol qRow),
        (∑ v : Fin (tsNumVecs M_cnt E_cnt qCol), ∑ k : Fin (2 ^ μ),
          tsLinearCoeff E₀ hs matIdx aVec bVec zProx jCol iRow e v k * vecs v k) ≠
        tsLinearRhs Ms vals jCol iRow e) :
    (PMF.uniformOfFintype
      (F × (Fin μ → F) × (Fin (tsNumVecs M_cnt E_cnt qCol) → F) × (Fin μ → F) ×
        ((k : Fin μ) → Fin 64 →
          Fin (c * 2 ^ (μ - 1 - k.val))))).toOuterMeasure
      {q | tsBatchAccepts (by omega) E₀ hs fc Ms matIdx aVec bVec vals zProx
        πProx_z πEval_z jCol πCol_zj iRow q.1 (H_sc q.1) q.2.1 (y_sc q.1 q.2.1) q.2.2.1
        (H_bf q.1 q.2.1 q.2.2.1) (Pi_bf q.1 q.2.1 q.2.2.1) q.2.2.2.1 q.2.2.2.2 = true} ≤
      (((tsNumEqs M_cnt E_cnt qCol qRow + 4 * μ + 2 * (c * 2 ^ μ) + 2 : ℕ) : ℝ≥0∞) /
        (Fintype.card F : ℝ≥0∞)) + ENNReal.ofReal ((1 : ℝ) / 1000) := by
  classical
  let R := tsNumVecs M_cnt E_cnt qCol
  let L := tsNumEqs M_cnt E_cnt qCol qRow
  let πs : Fin R → Fin (c * 2 ^ μ) → F := tsPackVecs πProx_z πEval_z πCol_zj
  by_cases hclose : ∃ vecs : Fin R → Fin (2 ^ μ) → F,
      hammingDist (fun j v ↦ πs v j) (fun j v ↦ fc.encode μ le_rfl (vecs v) j) ≤ c * 2 ^ μ / 8
  · obtain ⟨vecs, hvecs_close⟩ := hclose
    obtain ⟨e₀, he₀_ne⟩ := hviol vecs hvecs_close
    let diffVec : Fin L → F := fun e ↦
      (∑ v : Fin R, ∑ k : Fin (2 ^ μ),
        tsLinearCoeff E₀ hs matIdx aVec bVec zProx jCol iRow e v k * vecs v k) -
      tsLinearRhs Ms vals jCol iRow e
    have hdiff_ne : diffVec e₀ ≠ 0 := sub_ne_zero.mpr he₀_ne
    have hγ_prob : (PMF.uniformOfFintype F).toOuterMeasure
        {γ | ∑ e : Fin L, γ ^ e.val * diffVec e = 0} ≤
        (L : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
      let p : Polynomial F := ∑ e : Fin L, Polynomial.C (diffVec e) * Polynomial.X ^ e.val
      have hp_ne : p ≠ 0 := by
        intro h0
        have hc0 := congrArg (fun q : Polynomial F ↦ (Polynomial.lcoeff F e₀.val) q) h0
        simp only [p, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_zero, mul_ite, mul_one, mul_zero] at hc0
        rw [Finset.sum_eq_single e₀] at hc0
        · exact hdiff_ne (by simpa using hc0)
        · intro b _ hb; simp [show e₀.val ≠ b.val from fun h ↦ hb (Fin.ext h.symm)]
        · intro h; exact absurd (Finset.mem_univ e₀) h
      have hp_deg : p.natDegree ≤ L := by
        refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun e _ ↦ ?_
        exact (Polynomial.natDegree_C_mul_le _ _).trans
          ((Polynomial.natDegree_X_pow_le e.val).trans (Nat.le_of_lt e.isLt))
      refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_le_div
        (Fintype.card_pos (α := F)) ?_
      have hsub : (Finset.univ.filter fun γ : F ↦ ∑ e : Fin L, γ ^ e.val * diffVec e = 0).val ⊆
          p.roots := by
        intro γ hγ
        rw [Finset.mem_val, Finset.mem_filter] at hγ
        rw [Polynomial.mem_roots hp_ne, Polynomial.IsRoot]
        change (Polynomial.evalRingHom γ) p = 0
        simp only [p, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
          Polynomial.eval_C, Polynomial.eval_X]
        simpa only [mul_comm] using hγ.2
      have hcard :
          (Finset.univ.filter fun γ : F ↦ ∑ e : Fin L, γ ^ e.val * diffVec e = 0).card ≤ L :=
        (Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)).trans
          ((Polynomial.card_roots' p).trans hp_deg)
      simpa [mul_comm] using Nat.mul_le_mul_left (Fintype.card F) hcard
    refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
      (fun γ ↦ ∑ e : Fin L, γ ^ e.val * diffVec e ≠ 0) _
      (p_top := (L : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
      (p_bot := (((4 * μ + 2 * (c * 2 ^ μ) + 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) +
        ENNReal.ofReal ((1 : ℝ) / 1000)) ?_ ?_).trans ?_
    · simpa only [not_not] using hγ_prob
    · intro γ hγ_ne
      let scTables : Fin (R + R) → Fin (2 ^ μ) → F :=
        Fin.addCases (tsCombCoeff E₀ hs matIdx aVec bVec zProx jCol iRow γ) vecs
      have hsum_ne : tsCombRhs Ms vals jCol iRow γ ≠
          ∑ k : Fin (2 ^ μ), tsInnerGate R fun a ↦ scTables a k := by
        intro hEq
        apply hγ_ne
        have h1 : (∑ k : Fin (2 ^ μ), tsInnerGate R fun a ↦ scTables a k) =
            ∑ e : Fin L, γ ^ e.val * ∑ v : Fin R, ∑ k : Fin (2 ^ μ),
              tsLinearCoeff E₀ hs matIdx aVec bVec zProx jCol iRow e v k * vecs v k := by
          simp only [tsInnerGate, scTables, Fin.addCases_left, Fin.addCases_right, tsCombCoeff]
          simp_rw [Finset.sum_mul]
          calc _ = ∑ k : Fin (2 ^ μ), ∑ e : Fin L, ∑ v : Fin R,
                γ ^ e.val * tsLinearCoeff E₀ hs matIdx aVec bVec zProx jCol iRow e v k * vecs v k :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ e : Fin L, ∑ k : Fin (2 ^ μ), ∑ v : Fin R,
                γ ^ e.val * tsLinearCoeff E₀ hs matIdx aVec bVec zProx jCol iRow e v k * vecs v k :=
                Finset.sum_comm
            _ = ∑ e : Fin L, ∑ v : Fin R, ∑ k : Fin (2 ^ μ),
                γ ^ e.val * tsLinearCoeff E₀ hs matIdx aVec bVec zProx jCol iRow e v k * vecs v k :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = _ := Finset.sum_congr rfl fun e _ ↦ by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        simp only [diffVec, mul_sub, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr (h1.symm.trans hEq.symm)
      have hsc_prob := sumcheck_soundness (tsInnerGate R) (tsInnerGatePoly R)
        (tsInnerGatePoly_natDegree_le R) (tsInnerGatePoly_eval R) scTables
        (tsCombRhs Ms vals jCol iRow γ) hsum_ne (H_sc γ)
      refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
        (fun z_sc ↦ sumcheckVerify 2 μ (tsCombRhs Ms vals jCol iRow γ)
          (H_sc γ) z_sc (tsInnerGate R fun a ↦ mleEval (scTables a) z_sc) ≠ true) _
        (p_top := ((2 * μ : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
        (p_bot := (((2 * μ + 2 * (c * 2 ^ μ) + 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) +
          ENNReal.ofReal ((1 : ℝ) / 1000)) ?_ ?_).trans ?_
      · simpa only [not_not] using hsc_prob
      · intro z_sc hsc_bad
        by_cases hy_eq : ∀ v : Fin R, y_sc γ z_sc v = mleEval (vecs v) z_sc
        · have hemp : {q : (Fin R → F) × (Fin μ → F) ×
              ((k : Fin μ) → Fin 64 → Fin (c * 2 ^ (μ - 1 - k.val))) |
              tsBatchAccepts (by omega) E₀ hs fc Ms matIdx aVec bVec vals zProx
                πProx_z πEval_z jCol πCol_zj iRow γ (H_sc γ) z_sc (y_sc γ z_sc) q.1
                (H_bf γ z_sc q.1) (Pi_bf γ z_sc q.1) q.2.1 q.2.2 = true} = ∅ := by
            ext q
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, tsBatchAccepts,
              Bool.and_eq_true, not_and]
            intro hsc_ok; exfalso; apply hsc_bad
            have hval_eq : (∑ v : Fin R, mleEval (tsCombCoeff E₀ hs matIdx aVec bVec zProx jCol
                iRow γ v) z_sc * y_sc γ z_sc v) =
                tsInnerGate R fun a ↦ mleEval (scTables a) z_sc := by
              simp only [tsInnerGate, scTables, Fin.addCases_left, Fin.addCases_right]
              exact Finset.sum_congr rfl fun v _ ↦ by rw [hy_eq v]
            rwa [hval_eq] at hsc_ok
          simp only [Equiv.refl_symm, Equiv.refl_apply]; rw [hemp]; simp
        · push Not at hy_eq; obtain ⟨v₀, hv₀⟩ := hy_eq
          have hbf := baseFold_batch_soundness_three_fourths h2 hc fc hgood z_sc πs
            (y_sc γ z_sc) (H_bf γ z_sc) (Pi_bf γ z_sc) (Or.inr ⟨vecs, hvecs_close, v₀, hv₀.symm⟩)
          refine (MeasureTheory.measure_mono fun q hq ↦ ?_).trans hbf
          simp only [Set.mem_ofPred_eq, Equiv.refl_symm, Equiv.refl_apply, tsBatchAccepts,
            Bool.and_eq_true] at hq ⊢; exact hq.2
      · rw [← add_assoc, ← ENNReal.add_div, ← Nat.cast_add]
        exact add_le_add (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _) le_rfl
    · rw [← add_assoc, ← ENNReal.add_div, ← Nat.cast_add]
      exact add_le_add (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _) le_rfl
  · have hfar_bf : ∀ V ∈ Cslib.Code.interleavedLinear (Fin R) (fc.codeSubmodule μ le_rfl),
        c * 2 ^ μ / 8 < hammingDist (fun j v ↦ πs v j) V := by
      intro V hV
      by_contra hle
      apply hclose
      choose mOf hmOf using fun v ↦
        (fc.mem_codeSubmodule_iff μ le_rfl _).mp ((Cslib.Code.mem_interleavedLinear.mp hV) v)
      refine ⟨mOf, ?_⟩
      have hVeq : (fun j v ↦ fc.encode μ le_rfl (mOf v) j) = V := by
        funext j v; exact congrFun (hmOf v) j
      rw [hVeq]; exact Nat.le_of_not_lt hle
    refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
      (fun _ : F ↦ True) _ (p_top := 0)
      (p_bot := (((2 * μ + 2 * (c * 2 ^ μ) + 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) +
        ENNReal.ofReal ((1 : ℝ) / 1000)) (by simp) fun γ _ ↦ ?_).trans ?_
    · refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
        (fun _ : Fin μ → F ↦ True) _ (p_top := 0)
        (p_bot := (((2 * μ + 2 * (c * 2 ^ μ) + 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) +
          ENNReal.ofReal ((1 : ℝ) / 1000)) (by simp) fun z_sc _ ↦ ?_).trans ?_
      · have hbf := baseFold_batch_soundness_three_fourths h2 hc fc hgood z_sc πs
          (y_sc γ z_sc) (H_bf γ z_sc) (Pi_bf γ z_sc) (Or.inl hfar_bf)
        refine (MeasureTheory.measure_mono ?_).trans hbf
        intro q hq
        simp only [Set.mem_ofPred_eq, Equiv.refl_symm, Equiv.refl_apply, tsBatchAccepts,
          Bool.and_eq_true] at hq ⊢
        exact hq.2
      · rw [zero_add]
    · rw [zero_add]
      exact add_le_add (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _) le_rfl

private lemma tsBatch_colRow_soundness (h2 : (2 : F) ≠ 0) (hc : 8 ≤ c) (hs : s ≤ 2 ^ μ)
    (E₀ : LinearEncodableCode F s ℓ) {δ εq : ℝ} (hεq_nn : 0 ≤ εq)
    (hqCol : ∀ S : Finset (Fin ℓ), (δ / 4) * (ℓ : ℝ) ≤ (S.card : ℝ) →
      (PMF.uniformOfFintype (Fin qCol → Fin ℓ)).toOuterMeasure {J | ∀ r : Fin qCol, J r ∉ S} ≤
        ENNReal.ofReal εq)
    (hqRow : ∀ S : Finset (Fin ℓ), (δ / 4) * (ℓ : ℝ) ≤ (S.card : ℝ) →
      (PMF.uniformOfFintype (Fin qRow → Fin ℓ)).toOuterMeasure {I | ∀ t : Fin qRow, I t ∉ S} ≤
        ENNReal.ofReal εq)
    (fc : FoldableCode F c μ)
    (hgood : ∀ (j : ℕ) (hj : j ≤ μ) (m : Fin (2 ^ j) → F), m ≠ 0 →
      3 * (c * 2 ^ j) ≤ 4 * hammingNorm (fc.encode j hj m))
    (Ms : Fin M_cnt → Fin (ℓ * ℓ) → F)
    (matIdx : Fin E_cnt → Fin M_cnt) (aVec bVec : Fin E_cnt → Fin s → F) (vals : Fin E_cnt → F)
    (zProx : Fin μ → F) (πProx_z : Fin M_cnt → Fin (c * 2 ^ μ) → F)
    (πEval_z : Fin E_cnt → Fin (c * 2 ^ μ) → F)
    (πCol_z : (Fin qCol → Fin ℓ) → Fin M_cnt → Fin qCol → Fin (c * 2 ^ μ) → F)
    (H_sc : (Fin qCol → Fin ℓ) → (Fin qCol → Fin qRow → Fin ℓ) → F →
      (k : Fin μ) → (Fin k.val → F) → Fin 3 → F)
    (y_sc : (Fin qCol → Fin ℓ) → (Fin qCol → Fin qRow → Fin ℓ) → F →
      (Fin μ → F) → Fin (tsNumVecs M_cnt E_cnt qCol) → F)
    (H_bf : (Fin qCol → Fin ℓ) → (Fin qCol → Fin qRow → Fin ℓ) → F →
      (Fin μ → F) → (Fin (tsNumVecs M_cnt E_cnt qCol) → F) →
      (k : Fin μ) → (Fin k.val → F) → Fin 3 → F)
    (Pi_bf : (Fin qCol → Fin ℓ) → (Fin qCol → Fin qRow → Fin ℓ) → F →
      (Fin μ → F) → (Fin (tsNumVecs M_cnt E_cnt qCol) → F) →
      (k : Fin μ) → (Fin (k.val + 1) → F) → Fin (c * 2 ^ (μ - 1 - k.val)) → F)
    (Scol : Finset (Fin ℓ)) (hScol_card : (δ / 4) * (ℓ : ℝ) ≤ (Scol.card : ℝ))
    (hbranch : ∀ (jCol : Fin qCol → Fin ℓ) (r₀ : Fin qCol), jCol r₀ ∈ Scol →
      (∀ vecs : Fin (tsNumVecs M_cnt E_cnt qCol) → Fin (2 ^ μ) → F,
        hammingDist (fun j v ↦ tsPackVecs πProx_z πEval_z (πCol_z jCol) v j)
          (fun j v ↦ fc.encode μ le_rfl (vecs v) j) ≤ c * 2 ^ μ / 8 →
        ∀ iRow : Fin qCol → Fin qRow → Fin ℓ, ∃ e : Fin (tsNumEqs M_cnt E_cnt qCol qRow),
          (∑ v : Fin (tsNumVecs M_cnt E_cnt qCol), ∑ k : Fin (2 ^ μ),
            tsLinearCoeff E₀ hs matIdx aVec bVec zProx jCol iRow e v k * vecs v k) ≠
          tsLinearRhs Ms vals jCol iRow e) ∨
      ∃ Srow : Finset (Fin ℓ), (δ / 4) * (ℓ : ℝ) ≤ (Srow.card : ℝ) ∧
        ∀ iRow : Fin qCol → Fin qRow → Fin ℓ, (∃ t : Fin qRow, iRow r₀ t ∈ Srow) →
          ∀ vecs : Fin (tsNumVecs M_cnt E_cnt qCol) → Fin (2 ^ μ) → F,
            hammingDist (fun j v ↦ tsPackVecs πProx_z πEval_z (πCol_z jCol) v j)
              (fun j v ↦ fc.encode μ le_rfl (vecs v) j) ≤ c * 2 ^ μ / 8 →
            ∃ e : Fin (tsNumEqs M_cnt E_cnt qCol qRow),
              (∑ v : Fin (tsNumVecs M_cnt E_cnt qCol), ∑ k : Fin (2 ^ μ),
                tsLinearCoeff E₀ hs matIdx aVec bVec zProx jCol iRow e v k * vecs v k) ≠
              tsLinearRhs Ms vals jCol iRow e) :
    (PMF.uniformOfFintype
      ((Fin qCol → Fin ℓ) × (Fin qCol → Fin qRow → Fin ℓ) × F × (Fin μ → F) ×
        (Fin (tsNumVecs M_cnt E_cnt qCol) → F) × (Fin μ → F) ×
        ((k : Fin μ) → Fin 64 →
          Fin (c * 2 ^ (μ - 1 - k.val))))).toOuterMeasure
      {q | tsBatchAccepts (by omega) E₀ hs fc Ms matIdx aVec bVec vals zProx
        πProx_z πEval_z q.1 (πCol_z q.1) q.2.1 q.2.2.1
        (H_sc q.1 q.2.1 q.2.2.1) q.2.2.2.1 (y_sc q.1 q.2.1 q.2.2.1 q.2.2.2.1)
        q.2.2.2.2.1 (H_bf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1)
        (Pi_bf q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1) q.2.2.2.2.2.1 q.2.2.2.2.2.2 = true} ≤
      ENNReal.ofReal (2 * εq) +
        (((tsNumEqs M_cnt E_cnt qCol qRow + 4 * μ + 2 * (c * 2 ^ μ) + 2 : ℕ) : ℝ≥0∞) /
          (Fintype.card F : ℝ≥0∞)) + ENNReal.ofReal ((1 : ℝ) / 1000) := by
  classical
  let R := tsNumVecs M_cnt E_cnt qCol
  let L := tsNumEqs M_cnt E_cnt qCol qRow
  let B := (((L + 4 * μ + 2 * (c * 2 ^ μ) + 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) +
    ENNReal.ofReal ((1 : ℝ) / 1000)
  refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
    (fun jCol ↦ ∃ r₀ : Fin qCol, jCol r₀ ∈ Scol) _
    (p_top := ENNReal.ofReal εq) (p_bot := ENNReal.ofReal εq + B) ?_ ?_).trans ?_
  · have hnot : {jCol : Fin qCol → Fin ℓ | ¬ ∃ r₀ : Fin qCol, jCol r₀ ∈ Scol} =
        {jCol | ∀ r₀ : Fin qCol, jCol r₀ ∉ Scol} := by ext jCol; simp
    rw [hnot]; exact hqCol Scol hScol_card
  · intro jCol ⟨r₀, hr₀⟩
    rcases hbranch jCol r₀ hr₀ with hall | ⟨Srow, hSrow_card, hhit⟩
    · refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
        (fun _ : Fin qCol → Fin qRow → Fin ℓ ↦ True) _ (p_top := 0) (p_bot := B) (by simp)
        fun iRow _ ↦ tsBatch_inner_soundness h2 hc hs E₀ fc hgood Ms matIdx aVec bVec vals
          zProx πProx_z πEval_z jCol (πCol_z jCol) iRow (H_sc jCol iRow) (y_sc jCol iRow)
          (H_bf jCol iRow) (Pi_bf jCol iRow) (fun vecs hv ↦ hall vecs hv iRow)).trans ?_
      rw [zero_add]
      exact le_add_of_nonneg_left (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal εq)
    · let splitRow : (Fin qCol → Fin qRow → Fin ℓ) ≃
          (Fin qRow → Fin ℓ) × ({r : Fin qCol // r ≠ r₀} → Fin qRow → Fin ℓ) :=
        { toFun := fun f ↦ (f r₀, fun r ↦ f r.1)
          invFun := fun p r ↦ if hr : r = r₀ then p.1 else p.2 ⟨r, hr⟩
          left_inv := fun f ↦ by funext r; by_cases hr : r = r₀ <;> simp [hr]
          right_inv := fun ⟨a, g⟩ ↦ Prod.ext (by simp) (funext fun r ↦ by simp [r.2]) }
      have hmiss_prob : (PMF.uniformOfFintype (Fin qCol → Fin qRow → Fin ℓ)).toOuterMeasure
          {iRow | ∀ t : Fin qRow, iRow r₀ t ∉ Srow} ≤ ENNReal.ofReal εq := by
        have hproj : (PMF.uniformOfFintype (Fin qCol → Fin qRow → Fin ℓ)).toOuterMeasure
            {iRow | ∀ t : Fin qRow, iRow r₀ t ∉ Srow} ≤
            (PMF.uniformOfFintype (Fin qRow → Fin ℓ)).toOuterMeasure
              {I | ∀ t : Fin qRow, I t ∉ Srow} + 0 := by
          refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le splitRow
            (fun I ↦ ¬ ∀ t : Fin qRow, I t ∉ Srow) _ (by simp only [not_not]; exact le_rfl) ?_
          intro I hI
          have hemp : {g : {r : Fin qCol // r ≠ r₀} → Fin qRow → Fin ℓ |
              ∀ t : Fin qRow, splitRow.symm (I, g) r₀ t ∉ Srow} = ∅ := by
            ext g; simp [splitRow, hI]
          simp [hemp]
        rw [add_zero] at hproj
        exact hproj.trans (hqRow Srow hSrow_card)
      refine Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
        (fun iRow ↦ ∃ t : Fin qRow, iRow r₀ t ∈ Srow) _
        (p_top := ENNReal.ofReal εq) (p_bot := B) ?_ fun iRow hhit_i ↦
        tsBatch_inner_soundness h2 hc hs E₀ fc hgood Ms matIdx aVec bVec vals
          zProx πProx_z πEval_z jCol (πCol_z jCol) iRow (H_sc jCol iRow) (y_sc jCol iRow)
          (H_bf jCol iRow) (Pi_bf jCol iRow) (hhit iRow hhit_i)
      have hnot : {iRow : Fin qCol → Fin qRow → Fin ℓ | ¬ ∃ t : Fin qRow, iRow r₀ t ∈ Srow} =
          {iRow | ∀ t : Fin qRow, iRow r₀ t ∉ Srow} := by ext iRow; simp
      rw [hnot]; exact hmiss_prob
  · have h2ε : ENNReal.ofReal εq + ENNReal.ofReal εq = ENNReal.ofReal (2 * εq) := by
      rw [← ENNReal.ofReal_add hεq_nn hεq_nn, two_mul]
    dsimp only [B]
    rw [← add_assoc, h2ε, ← add_assoc]

omit [Fintype F] [NeZero c] [NeZero ℓ] in
private lemma tsBatch_bf_unique (hc : 8 ≤ c) (fc : FoldableCode F c μ)
    (hgood : ∀ (j : ℕ) (hj : j ≤ μ) (m : Fin (2 ^ j) → F), m ≠ 0 →
      3 * (c * 2 ^ j) ≤ 4 * hammingNorm (fc.encode j hj m))
    (w₁ w₂ : Fin (2 ^ μ) → F) (π : Fin (c * 2 ^ μ) → F)
    (h1 : hammingDist π (fc.encode μ le_rfl w₁) ≤ c * 2 ^ μ / 8)
    (h2' : hammingDist π (fc.encode μ le_rfl w₂) ≤ c * 2 ^ μ / 8) : w₁ = w₂ := by
  have hc1 : 1 ≤ c := by omega
  have hpos : (0 : ℝ) < ((c * 2 ^ μ : ℕ) : ℝ) := by positivity
  have hrel : ∀ w, hammingDist π (fc.encode μ le_rfl w) ≤ c * 2 ^ μ / 8 →
      finRelHammingDist π (fc.encode μ le_rfl w) ≤ (1 : ℝ) / 8 := fun w hw ↦ by
    rw [finRelHammingDist_eq_div]
    have h8 : 8 * hammingDist π (fc.encode μ le_rfl w) ≤ c * 2 ^ μ := by omega
    have h8r : (8 : ℝ) * (hammingDist π (fc.encode μ le_rfl w) : ℝ) ≤ ((c * 2 ^ μ : ℕ) : ℝ) := by
      exact_mod_cast h8
    rw [div_le_div_iff₀ hpos (by norm_num)]; linarith
  exact eq_of_relHammingDist_lt_half (fc.injective_encode_of_good hc1 hgood μ le_rfl)
    (lt_of_lt_of_le (by norm_num : (1 : ℝ) / 8 < (3 : ℝ) / 4 / 2)
      (div_le_div_of_nonneg_right (fc.three_fourths_le_encodingRelDist hc1 hgood μ le_rfl)
        (by norm_num))) (hrel w₁ h1) (hrel w₂ h2')

omit [Fintype F] [NeZero c] [NeZero ℓ] in
private lemma tsBatch_col_dist_of_close
    {πProx_z : Fin M_cnt → Fin (c * 2 ^ μ) → F} {πEval_z : Fin E_cnt → Fin (c * 2 ^ μ) → F}
    {πCol_zj : Fin M_cnt → Fin qCol → Fin (c * 2 ^ μ) → F}
    {fc : FoldableCode F c μ} {vecs : Fin (tsNumVecs M_cnt E_cnt qCol) → Fin (2 ^ μ) → F}
    (hcl : hammingDist (fun j v ↦ tsPackVecs πProx_z πEval_z πCol_zj v j)
      (fun j v ↦ fc.encode μ le_rfl (vecs v) j) ≤ c * 2 ^ μ / 8)
    (v : Fin (tsNumVecs M_cnt E_cnt qCol)) :
    hammingDist (tsPackVecs πProx_z πEval_z πCol_zj v) (fc.encode μ le_rfl (vecs v)) ≤
      c * 2 ^ μ / 8 := by
  refine (Finset.card_le_card fun j hj ↦ ?_).trans hcl
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨Finset.mem_univ _, fun hEq ↦ hj.2 (congrFun hEq v)⟩

omit [Fintype F] [NeZero c] [NeZero ℓ] in
private lemma tsBatch_row_hit_viol (hc : 8 ≤ c) (hs : s ≤ 2 ^ μ)
    (E₀ : LinearEncodableCode F s ℓ) (fc : FoldableCode F c μ)
    (hgood : ∀ (j : ℕ) (hj : j ≤ μ) (m : Fin (2 ^ j) → F), m ≠ 0 →
      3 * (c * 2 ^ j) ≤ 4 * hammingNorm (fc.encode j hj m))
    (Ms : Fin M_cnt → Fin (ℓ * ℓ) → F)
    (matIdx : Fin E_cnt → Fin M_cnt) (aVec bVec : Fin E_cnt → Fin s → F) (vals : Fin E_cnt → F)
    (zProx : Fin μ → F) (πProx_z : Fin M_cnt → Fin (c * 2 ^ μ) → F)
    (πEval_z : Fin E_cnt → Fin (c * 2 ^ μ) → F) (jCol : Fin qCol → Fin ℓ)
    (πCol_zj : Fin M_cnt → Fin qCol → Fin (c * 2 ^ μ) → F)
    (m₀ : Fin M_cnt) (r₀ : Fin qCol) (cStar : Fin (2 ^ μ) → F)
    (hcStar : hammingDist (πCol_zj m₀ r₀) (fc.encode μ le_rfl cStar) ≤ c * 2 ^ μ / 8)
    (iRow : Fin qCol → Fin qRow → Fin ℓ) (t₀ : Fin qRow)
    (hne : E₀.encode (fun ks : Fin s ↦ cStar ⟨ks.val, lt_of_lt_of_le ks.isLt hs⟩) (iRow r₀ t₀) ≠
      Ms m₀ (finProdFinEquiv (iRow r₀ t₀, jCol r₀)))
    (vecs : Fin (tsNumVecs M_cnt E_cnt qCol) → Fin (2 ^ μ) → F)
    (hvecs : hammingDist (fun j v ↦ tsPackVecs πProx_z πEval_z πCol_zj v j)
      (fun j v ↦ fc.encode μ le_rfl (vecs v) j) ≤ c * 2 ^ μ / 8) :
    ∃ e : Fin (tsNumEqs M_cnt E_cnt qCol qRow),
      (∑ v : Fin (tsNumVecs M_cnt E_cnt qCol), ∑ k : Fin (2 ^ μ),
        tsLinearCoeff E₀ hs matIdx aVec bVec zProx jCol iRow e v k * vecs v k) ≠
      tsLinearRhs Ms vals jCol iRow e := by
  have hvec_c : vecs (tsIdxCol m₀ r₀) = cStar := by
    have h1 := tsBatch_col_dist_of_close hvecs (tsIdxCol m₀ r₀)
    rw [tsPackVecs_col] at h1
    exact tsBatch_bf_unique hc fc hgood _ _ _ h1 hcStar
  let e₀ : Fin (tsNumEqs M_cnt E_cnt qCol qRow) :=
    ⟨E_cnt + M_cnt * qCol + E_cnt * qCol + ((m₀.val * qCol + r₀.val) * qRow + t₀.val), by
      rw [tsNumEqs_eq]
      have h1 : m₀.val * qCol + r₀.val < M_cnt * qCol := by
        have hm : m₀.val + 1 ≤ M_cnt := m₀.isLt; have hr := r₀.isLt; nlinarith
      have h2' : (m₀.val * qCol + r₀.val) * qRow + t₀.val < M_cnt * qCol * qRow := by
        have ht := t₀.isLt; nlinarith
      omega⟩
  refine ⟨e₀, ?_⟩
  rw [← (tsLinearEq_eval_sum E₀ hs matIdx aVec bVec zProx jCol iRow vecs).2.2.2 m₀ r₀ t₀,
    hvec_c, tsLinearRhs_row_eq Ms vals jCol iRow m₀ r₀ t₀ e₀.isLt]
  exact hne

end TSSoundness

/-- **Soundness of batched TensorSwitch proximity and multi-point bilinear evaluation**:
whenever `0 < δ < δ₀ ^ 2 / 4`, `(1 - δ / 4) ^ qCol ≤ εq` and `(1 - δ / 4) ^ qRow ≤ εq` (via
`exists_sample_count_miss_prob_le`), and EITHER:
(A) some `Ms m₀` is strictly more than `δ`-far from `Set.range (E₀.tensor E₀).encode`, OR
(B) every `Ms m` is `≤ δ`-close to `(E₀.tensor E₀).encode (Ws m)` and some evaluation claim `p₀` is
false (`tsBilinearEval (Ws (matIdx p₀)) (aVec p₀) (bVec p₀) ≠ vals p₀`),
any causal cheating prover passes `tsBatchAccepts` with probability at most
`(μ * (ℓ + 1) + tsNumEqs M_cnt E_cnt qCol qRow + 4 * μ + 2 * c * 2 ^ μ + 2) / |F|`
plus `2 * εq + 1 / 1000`. -/
theorem tsBatch_soundness {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {s ℓ c μ M_cnt E_cnt qCol qRow : ℕ}
    [NeZero ℓ] [NeZero c]
    (_hs1 : 1 ≤ s) (hℓ1 : 1 ≤ ℓ) (hc : 8 ≤ c) (hs : s ≤ 2 ^ μ)
    (E₀ : LinearEncodableCode F s ℓ) {δ₀ δ εq : ℝ}
    (hδ₀ : 0 < δ₀) (hδ₀_dist : δ₀ ≤ encodingRelDist E₀.encode)
    (hδ_pos : 0 < δ) (hδ_lt : δ < δ₀ ^ 2 / 4) (hεq_nn : 0 ≤ εq)
    (hqCol : ∀ S : Finset (Fin ℓ), (δ / 4) * (ℓ : ℝ) ≤ (S.card : ℝ) →
      (PMF.uniformOfFintype (Fin qCol → Fin ℓ)).toOuterMeasure {J | ∀ r : Fin qCol, J r ∉ S} ≤
        ENNReal.ofReal εq)
    (hqRow : ∀ S : Finset (Fin ℓ), (δ / 4) * (ℓ : ℝ) ≤ (S.card : ℝ) →
      (PMF.uniformOfFintype (Fin qRow → Fin ℓ)).toOuterMeasure {I | ∀ t : Fin qRow, I t ∉ S} ≤
        ENNReal.ofReal εq)
    (fc : FoldableCode F c μ)
    (hgood : ∀ (j : ℕ) (hj : j ≤ μ) (m : Fin (2 ^ j) → F), m ≠ 0 →
      3 * (c * 2 ^ j) ≤ 4 * hammingNorm (fc.encode j hj m))
    (Ms : Fin M_cnt → Fin (ℓ * ℓ) → F)
    (matIdx : Fin E_cnt → Fin M_cnt) (aVec bVec : Fin E_cnt → Fin s → F) (vals : Fin E_cnt → F)
    (πProx : (Fin μ → F) → Fin M_cnt → Fin (c * 2 ^ μ) → F)
    (πEval : (Fin μ → F) → Fin E_cnt → Fin (c * 2 ^ μ) → F)
    (πCol : (Fin μ → F) → (Fin qCol → Fin ℓ) → Fin M_cnt → Fin qCol → Fin (c * 2 ^ μ) → F)
    (H_sc : (Fin μ → F) → (Fin qCol → Fin ℓ) → (Fin qCol → Fin qRow → Fin ℓ) → F →
      (k : Fin μ) → (Fin k.val → F) → Fin 3 → F)
    (y_sc : (Fin μ → F) → (Fin qCol → Fin ℓ) → (Fin qCol → Fin qRow → Fin ℓ) → F →
      (Fin μ → F) → Fin (tsNumVecs M_cnt E_cnt qCol) → F)
    (H_bf : (Fin μ → F) → (Fin qCol → Fin ℓ) → (Fin qCol → Fin qRow → Fin ℓ) → F →
      (Fin μ → F) → (Fin (tsNumVecs M_cnt E_cnt qCol) → F) →
      (k : Fin μ) → (Fin k.val → F) → Fin 3 → F)
    (Pi_bf : (Fin μ → F) → (Fin qCol → Fin ℓ) → (Fin qCol → Fin qRow → Fin ℓ) → F →
      (Fin μ → F) → (Fin (tsNumVecs M_cnt E_cnt qCol) → F) →
      (k : Fin μ) → (Fin (k.val + 1) → F) → Fin (c * 2 ^ (μ - 1 - k.val)) → F)
    (hfalse :
      (∃ m₀ : Fin M_cnt, δ < relHammingDistSet (Ms m₀) (Set.range (E₀.tensor E₀).encode)) ∨
      (∃ Ws : Fin M_cnt → Fin (s * s) → F,
        (∀ m : Fin M_cnt, finRelHammingDist (Ms m) ((E₀.tensor E₀).encode (Ws m)) ≤ δ) ∧
        ∃ p₀ : Fin E_cnt, tsBilinearEval (Ws (matIdx p₀)) (aVec p₀) (bVec p₀) ≠ vals p₀)) :
    (PMF.uniformOfFintype
      ((Fin μ → F) × (Fin qCol → Fin ℓ) × (Fin qCol → Fin qRow → Fin ℓ) ×
        F × (Fin μ → F) × (Fin (tsNumVecs M_cnt E_cnt qCol) → F) × (Fin μ → F) ×
        ((k : Fin μ) → Fin 64 →
          Fin (c * 2 ^ (μ - 1 - k.val))))).toOuterMeasure
      {q |
        let zProx := q.1
        let jCol := q.2.1
        let iRow := q.2.2.1
        let γ := q.2.2.2.1
        let z_sc := q.2.2.2.2.1
        let η := q.2.2.2.2.2.1
        let β_bf := q.2.2.2.2.2.2.1
        let J_bf := q.2.2.2.2.2.2.2
        tsBatchAccepts (by omega) E₀ hs fc Ms matIdx aVec bVec vals zProx
          (πProx zProx) (πEval zProx) jCol (πCol zProx jCol) iRow γ
          (H_sc zProx jCol iRow γ) z_sc (y_sc zProx jCol iRow γ z_sc) η
          (H_bf zProx jCol iRow γ z_sc η) (Pi_bf zProx jCol iRow γ z_sc η) β_bf J_bf = true} ≤
      (((μ * (ℓ + 1) + tsNumEqs M_cnt E_cnt qCol qRow + 4 * μ + 2 * (c * 2 ^ μ) + 2 : ℕ) : ℝ≥0∞) /
        (Fintype.card F : ℝ≥0∞)) + ENNReal.ofReal (2 * εq) + ENNReal.ofReal ((1 : ℝ) / 1000) := by
  classical
  let R := tsNumVecs M_cnt E_cnt qCol
  let L := tsNumEqs M_cnt E_cnt qCol qRow
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hδ₀_le1 : δ₀ ≤ 1 := hδ₀_dist.trans (codeMinRelDist_le_one hℓ1 _)
  have hδ_lt_δ₀ : δ < δ₀ := by nlinarith
  have hbot_le : ENNReal.ofReal (2 * εq) +
      (((L + 4 * μ + 2 * (c * 2 ^ μ) + 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) +
      ENNReal.ofReal ((1 : ℝ) / 1000) ≤
      (((μ * (ℓ + 1) + L + 4 * μ + 2 * (c * 2 ^ μ) + 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) +
        ENNReal.ofReal (2 * εq) + ENNReal.ofReal ((1 : ℝ) / 1000) := by
    rw [add_comm (ENNReal.ofReal (2 * εq))]
    exact add_le_add (add_le_add (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _) le_rfl)
      le_rfl
  have hconst_inner : ∀ (zProx : Fin μ → F),
      (∀ (jCol : Fin qCol → Fin ℓ) (iRow : Fin qCol → Fin qRow → Fin ℓ)
        (vecs : Fin R → Fin (2 ^ μ) → F),
        hammingDist (fun j v ↦ tsPackVecs (πProx zProx) (πEval zProx) (πCol zProx jCol) v j)
          (fun j v ↦ fc.encode μ le_rfl (vecs v) j) ≤ c * 2 ^ μ / 8 →
        ∃ e : Fin L,
          (∑ v : Fin R, ∑ k : Fin (2 ^ μ),
            tsLinearCoeff E₀ hs matIdx aVec bVec zProx jCol iRow e v k * vecs v k) ≠
          tsLinearRhs Ms vals jCol iRow e) →
      (PMF.uniformOfFintype
        ((Fin qCol → Fin ℓ) × (Fin qCol → Fin qRow → Fin ℓ) × F × (Fin μ → F) × (Fin R → F) ×
          (Fin μ → F) × ((k : Fin μ) → Fin 64 →
            Fin (c * 2 ^ (μ - 1 - k.val))))).toOuterMeasure
        {q | tsBatchAccepts (by omega) E₀ hs fc Ms matIdx aVec bVec vals zProx
          (πProx zProx) (πEval zProx) q.1 (πCol zProx q.1) q.2.1 q.2.2.1
          (H_sc zProx q.1 q.2.1 q.2.2.1) q.2.2.2.1 (y_sc zProx q.1 q.2.1 q.2.2.1 q.2.2.2.1)
          q.2.2.2.2.1 (H_bf zProx q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1)
          (Pi_bf zProx q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1) q.2.2.2.2.2.1 q.2.2.2.2.2.2 =
          true} ≤
        ENNReal.ofReal (2 * εq) +
          (((L + 4 * μ + 2 * (c * 2 ^ μ) + 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) +
          ENNReal.ofReal ((1 : ℝ) / 1000) := by
    intro zProx hv
    refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
      (fun _ : Fin qCol → Fin ℓ ↦ True) _ (p_top := 0)
      (p_bot := (((L + 4 * μ + 2 * (c * 2 ^ μ) + 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) +
        ENNReal.ofReal ((1 : ℝ) / 1000)) (by simp) fun jCol _ ↦ ?_).trans ?_
    · refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
        (fun _ : Fin qCol → Fin qRow → Fin ℓ ↦ True) _ (p_top := 0)
        (p_bot := (((L + 4 * μ + 2 * (c * 2 ^ μ) + 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) +
          ENNReal.ofReal ((1 : ℝ) / 1000)) (by simp) fun iRow _ ↦
        tsBatch_inner_soundness h2 hc hs E₀ fc hgood Ms matIdx aVec bVec vals zProx (πProx zProx)
          (πEval zProx) jCol (πCol zProx jCol) iRow (H_sc zProx jCol iRow) (y_sc zProx jCol iRow)
          (H_bf zProx jCol iRow) (Pi_bf zProx jCol iRow) (hv jCol iRow)).trans ?_
      rw [zero_add]
    · rw [zero_add]
      exact (le_add_of_nonneg_left (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * εq))).trans_eq
        (add_assoc _ _ _).symm
  rcases hfalse with ⟨m₀, hm₀_far⟩ | ⟨Ws, hWs_close, p₀, hp₀_ne⟩
  · -- Case A: `Ms m₀` is `> δ`-far from `Set.range (E₀.tensor E₀).encode`
    let colOf (j : Fin ℓ) : Fin ℓ → F := fun i ↦ Ms m₀ (finProdFinEquiv (i, j))
    let C₀ : Submodule F (Fin ℓ → F) := LinearMap.range E₀.encode
    let BadCol : Finset (Fin ℓ) :=
      Finset.univ.filter fun j : Fin ℓ ↦ (δ / 4) ≤ relHammingDistSet (colOf j) (C₀ : Set _)
    by_cases hBadBig : (δ / 4) * (ℓ : ℝ) ≤ (BadCol.card : ℝ)
    · refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
        (fun _ : Fin μ → F ↦ True) _ (p_top := 0)
        (p_bot := ENNReal.ofReal (2 * εq) +
          (((L + 4 * μ + 2 * (c * 2 ^ μ) + 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) +
          ENNReal.ofReal ((1 : ℝ) / 1000)) (by simp) fun zProx _ ↦ ?_).trans ?_
      · refine tsBatch_colRow_soundness h2 hc hs E₀ hεq_nn hqCol hqRow fc hgood Ms matIdx aVec bVec
          vals zProx (πProx zProx) (πEval zProx) (πCol zProx) (H_sc zProx) (y_sc zProx)
          (H_bf zProx) (Pi_bf zProx) BadCol hBadBig fun jCol r₀ hr₀ ↦ ?_
        have hcol_far : δ / 4 ≤ relHammingDistSet (colOf (jCol r₀)) (C₀ : Set _) :=
          (Finset.mem_filter.mp hr₀).2
        by_cases hc_close : ∃ cStar : Fin (2 ^ μ) → F,
            hammingDist (πCol zProx jCol m₀ r₀) (fc.encode μ le_rfl cStar) ≤ c * 2 ^ μ / 8
        · obtain ⟨cStar, hcStar⟩ := hc_close
          right
          let cw : Fin ℓ → F := E₀.encode fun ks : Fin s ↦
            cStar ⟨ks.val, lt_of_lt_of_le ks.isLt hs⟩
          let Srow : Finset (Fin ℓ) := Finset.univ.filter fun i : Fin ℓ ↦ cw i ≠ colOf (jCol r₀) i
          have hSrow_card : (δ / 4) * (ℓ : ℝ) ≤ (Srow.card : ℝ) := by
            have hle := hcol_far.trans (relHammingDistSet_le_of_mem (u := colOf (jCol r₀))
              (⟨_, rfl⟩ : cw ∈ C₀))
            rw [finRelHammingDist_comm] at hle
            rw [finRelHammingDist_eq_div] at hle
            have hhd_eq : hammingDist cw (colOf (jCol r₀)) = Srow.card := rfl
            rw [hhd_eq, le_div_iff₀ hℓ_pos] at hle
            exact hle
          exact ⟨Srow, hSrow_card, fun iRow ⟨t₀, ht₀⟩ ↦
            tsBatch_row_hit_viol hc hs E₀ fc hgood Ms matIdx aVec bVec vals zProx (πProx zProx)
              (πEval zProx) jCol (πCol zProx jCol) m₀ r₀ cStar hcStar iRow t₀
              (Finset.mem_filter.mp ht₀).2⟩
        · left
          intro vecs hvecs _
          exfalso; apply hc_close
          have h1 := tsBatch_col_dist_of_close hvecs (tsIdxCol m₀ r₀)
          rw [tsPackVecs_col] at h1
          exact ⟨vecs (tsIdxCol m₀ r₀), h1⟩
      · rw [zero_add]; exact hbot_le
    · push Not at hBadBig
      have hex_near : ∀ j : Fin ℓ, ∃ u : Fin s → F,
          finRelHammingDist (colOf j) (E₀.encode u) = relHammingDistSet (colOf j) (C₀ : Set _) := by
        intro j
        obtain ⟨cw, ⟨u, rfl⟩, hu⟩ := exists_mem_relHammingDistSet_eq (u := colOf j) ⟨0, C₀.zero_mem⟩
        exact ⟨u, hu⟩
      choose uCol huCol using hex_near
      let eGap : ℕ := Nat.floor ((δ / 2) * (ℓ : ℝ))
      have heGap_le_real : (eGap : ℝ) ≤ (δ / 2) * (ℓ : ℝ) := Nat.floor_le (by positivity)
      have heGap_lt_real : (δ / 2) * (ℓ : ℝ) < (eGap : ℝ) + 1 := Nat.lt_floor_add_one _
      have heGap_le_ℓ : eGap ≤ ℓ := by
        have h1 : (eGap : ℝ) ≤ (ℓ : ℝ) := heGap_le_real.trans (by nlinarith)
        exact_mod_cast h1
      have hmin_C₀ : 3 * (eGap : ℕ∞) < Cslib.Code.minDist (C₀ : Set (Fin ℓ → F)) := by
        have hlt : ((3 * eGap : ℕ) : ℕ∞) < Cslib.Code.minDist (C₀ : Set (Fin ℓ → F)) := by
          rw [Cslib.Code.natCast_lt_minDist_iff]
          rintro x ⟨mx, rfl⟩ y ⟨my, rfl⟩ hne
          have hdist := hδ₀_dist.trans (codeMinRelDist_le_finRelHammingDist ⟨mx, rfl⟩ ⟨my, rfl⟩ hne)
          rw [finRelHammingDist_eq_div] at hdist
          rw [le_div_iff₀ hℓ_pos] at hdist
          have h3e : ((3 * eGap : ℕ) : ℝ) < (hammingDist (E₀.encode mx) (E₀.encode my) : ℝ) := by
            push_cast
            have hsq : δ₀ ^ 2 ≤ δ₀ := by nlinarith
            nlinarith
          exact_mod_cast h3e
        simpa [Nat.cast_mul] using hlt
      have hfar_uCol :
          ∀ V ∈ Cslib.Code.interleavedLinear (Fin s) C₀, eGap < hammingDist uCol V := by
        intro V hV
        by_contra hle
        push Not at hle
        choose rowM hrowM using fun r : Fin s ↦ (Cslib.Code.mem_interleavedLinear.mp hV) r
        let Wstar : Fin (s * s) → F := fun idx ↦ rowM (finProdFinEquiv.symm idx).1
          (finProdFinEquiv.symm idx).2
        have hV_eq : ∀ (j : Fin ℓ) (r : Fin s), V j r = tsRowEncode E₀ Wstar j r := fun j r ↦ by
          have := congrFun (hrowM r) j
          have hrow : tsRowEncode E₀ Wstar j r =
              E₀.encode (fun c ↦ Wstar (finProdFinEquiv (r, c))) j := by
            have h1 := sum_mul_tsRowEncode E₀ Wstar (Pi.single r (1 : F)) j
            simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte] at h1
            exact h1
          rw [← this, hrow]
          exact congrFun (congrArg E₀.encode
            (funext fun c ↦ by dsimp only [Wstar]; rw [Equiv.symm_apply_apply])) j
        let DisCol : Finset (Fin ℓ) := Finset.univ.filter fun j : Fin ℓ ↦ uCol j ≠ V j
        have hhd_tot : (hammingDist (Ms m₀) ((E₀.tensor E₀).encode Wstar) : ℝ) ≤
            δ * ((ℓ * ℓ : ℕ) : ℝ) := by
          have hsplit : hammingDist (Ms m₀) ((E₀.tensor E₀).encode Wstar) =
              ∑ j : Fin ℓ, hammingDist (colOf j) (E₀.encode (tsRowEncode E₀ Wstar j)) := by
            unfold hammingDist
            rw [Finset.card_filter,
              ← Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl,
              Fintype.sum_prod_type_right]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [colOf, tensor_encode_entry]
          have hcol_le : ∀ j : Fin ℓ,
              (hammingDist (colOf j) (E₀.encode (tsRowEncode E₀ Wstar j)) : ℝ) ≤
                (if j ∈ BadCol then (ℓ : ℝ) else 0) +
                (if j ∈ DisCol then (ℓ : ℝ) else 0) + (δ / 4) * (ℓ : ℝ) := by
            intro j
            have hle_ℓ : (hammingDist (colOf j) (E₀.encode (tsRowEncode E₀ Wstar j)) : ℝ) ≤
                (ℓ : ℝ) := by
              exact_mod_cast (show hammingDist _ _ ≤ ℓ by
                simpa using hammingDist_le_card_fintype (x := colOf j))
            by_cases hB : j ∈ BadCol
            · simp only [hB, ↓reduceIte]
              split_ifs <;> linarith [mul_nonneg (by linarith : 0 ≤ δ / 4) hℓ_pos.le]
            · by_cases hD : j ∈ DisCol
              · simp only [hB, hD, ↓reduceIte]
                linarith [mul_nonneg (by linarith : 0 ≤ δ / 4) hℓ_pos.le]
              · simp only [hB, hD, ↓reduceIte, add_zero, zero_add]
                have hu_eq_V : uCol j = V j := by
                  by_contra hne; exact hD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
                have hu_eq_row : uCol j = tsRowEncode E₀ Wstar j := by
                  rw [hu_eq_V]; funext r; exact hV_eq j r
                have hlt_rel : finRelHammingDist (colOf j) (E₀.encode (uCol j)) < δ / 4 := by
                  rw [huCol j]
                  by_contra hge
                  exact hB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hge⟩)
                rw [hu_eq_row] at hlt_rel
                rw [finRelHammingDist_eq_div] at hlt_rel
                rw [div_lt_iff₀ hℓ_pos] at hlt_rel
                linarith
          rw [hsplit, Nat.cast_sum]
          calc ∑ j : Fin ℓ, (hammingDist (colOf j) (E₀.encode (tsRowEncode E₀ Wstar j)) : ℝ)
              ≤ ∑ j : Fin ℓ, ((if j ∈ BadCol then (ℓ : ℝ) else 0) +
                  (if j ∈ DisCol then (ℓ : ℝ) else 0) + (δ / 4) * (ℓ : ℝ)) :=
                Finset.sum_le_sum fun j _ ↦ hcol_le j
            _ = (BadCol.card : ℝ) * (ℓ : ℝ) + (DisCol.card : ℝ) * (ℓ : ℝ) +
                  (ℓ : ℝ) * ((δ / 4) * (ℓ : ℝ)) := by
                simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
                  Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ ((δ / 4) * (ℓ : ℝ)) * (ℓ : ℝ) + ((δ / 2) * (ℓ : ℝ)) * (ℓ : ℝ) +
                  (ℓ : ℝ) * ((δ / 4) * (ℓ : ℝ)) := by
                have hDis_le : (DisCol.card : ℝ) ≤ (δ / 2) * (ℓ : ℝ) :=
                  (show (DisCol.card : ℝ) ≤ (eGap : ℝ) by exact_mod_cast hle).trans heGap_le_real
                nlinarith
            _ = δ * ((ℓ * ℓ : ℕ) : ℝ) := by push_cast; ring
        have hrel_le : finRelHammingDist (Ms m₀) ((E₀.tensor E₀).encode Wstar) ≤ δ := by
          rw [finRelHammingDist_eq_div]
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((ℓ * ℓ : ℕ) : ℝ))]
          exact hhd_tot
        exact not_le.mpr (lt_of_lt_of_le hm₀_far
          (relHammingDistSet_le_of_mem (S := Set.range (E₀.tensor E₀).encode) ⟨Wstar, rfl⟩)) hrel_le
      have hgap := tensor_eqVec_proximity_gap_pad hs hmin_C₀ uCol hfar_uCol
      let BadZ (zProx : Fin μ → F) : Prop :=
        ∃ cw ∈ C₀, hammingDist (fun j ↦
          ∑ i : Fin s, eqVec zProx ⟨i.val, lt_of_lt_of_le i.isLt hs⟩ * uCol j i) cw ≤ eGap
      refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
        (fun zProx ↦ ¬ BadZ zProx) _
        (p_top := ((μ * (eGap + 1) : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
        (p_bot := ENNReal.ofReal (2 * εq) +
          (((L + 4 * μ + 2 * (c * 2 ^ μ) + 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) +
          ENNReal.ofReal ((1 : ℝ) / 1000)) ?_ ?_).trans ?_
      · simpa only [not_not] using hgap
      · intro zProx hgoodZ
        by_cases hup_close : ∃ uStar : Fin (2 ^ μ) → F,
            hammingDist (πProx zProx m₀) (fc.encode μ le_rfl uStar) ≤ c * 2 ^ μ / 8
        · obtain ⟨uStar, huStar⟩ := hup_close
          let yProx : Fin ℓ → F := E₀.encode fun ks : Fin s ↦
            uStar ⟨ks.val, lt_of_lt_of_le ks.isLt hs⟩
          let DisP : Finset (Fin ℓ) := Finset.univ.filter fun j : Fin ℓ ↦
            yProx j ≠ ∑ i : Fin s, eqVec zProx ⟨i.val, lt_of_lt_of_le i.isLt hs⟩ * uCol j i
          have hDisP_gt : eGap < DisP.card := by
            by_contra hle
            apply hgoodZ
            refine ⟨yProx, ⟨_, rfl⟩, ?_⟩
            rw [hammingDist_comm]
            exact Nat.le_of_not_lt hle
          let Scol : Finset (Fin ℓ) := DisP \ BadCol
          have hScol_card : (δ / 4) * (ℓ : ℝ) ≤ (Scol.card : ℝ) := by
            have h1 : DisP.card ≤ Scol.card + BadCol.card := by
              have hsub : DisP ⊆ Scol ∪ BadCol := fun j hj ↦ by
                by_cases hb : j ∈ BadCol
                · exact Finset.mem_union_right _ hb
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj, hb⟩)
              exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have hDisP_real : (δ / 2) * (ℓ : ℝ) < (DisP.card : ℝ) := by
              have : (eGap : ℝ) + 1 ≤ (DisP.card : ℝ) := by exact_mod_cast hDisP_gt
              linarith
            have h1r : (DisP.card : ℝ) ≤ (Scol.card : ℝ) + (BadCol.card : ℝ) := by
              exact_mod_cast h1
            linarith
          refine tsBatch_colRow_soundness h2 hc hs E₀ hεq_nn hqCol hqRow fc hgood Ms matIdx aVec
            bVec vals zProx (πProx zProx) (πEval zProx) (πCol zProx) (H_sc zProx) (y_sc zProx)
            (H_bf zProx) (Pi_bf zProx) Scol hScol_card fun jCol r₀ hr₀ ↦ ?_
          have hdis_r₀ : yProx (jCol r₀) ≠
              ∑ i : Fin s, eqVec zProx ⟨i.val, lt_of_lt_of_le i.isLt hs⟩ * uCol (jCol r₀) i :=
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr₀).1).2
          have hgood_r₀ :
              finRelHammingDist (colOf (jCol r₀)) (E₀.encode (uCol (jCol r₀))) < δ / 4 := by
            rw [huCol (jCol r₀)]
            have hnotB : jCol r₀ ∉ BadCol := (Finset.mem_sdiff.mp hr₀).2
            by_contra hge
            exact hnotB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hge⟩)
          by_cases hc_close : ∃ cStar : Fin (2 ^ μ) → F,
              hammingDist (πCol zProx jCol m₀ r₀) (fc.encode μ le_rfl cStar) ≤ c * 2 ^ μ / 8
          · obtain ⟨cStar, hcStar⟩ := hc_close
            let cS : Fin s → F := fun ks ↦ cStar ⟨ks.val, lt_of_lt_of_le ks.isLt hs⟩
            by_cases hcomb_eq : yProx (jCol r₀) =
                ∑ ks : Fin s, eqVec zProx ⟨ks.val, lt_of_lt_of_le ks.isLt hs⟩ * cS ks
            · have hcS_ne : cS ≠ uCol (jCol r₀) := fun hEq ↦ hdis_r₀ (hcomb_eq.trans (by rw [hEq]))
              have hE_far : δ / 4 ≤ finRelHammingDist (E₀.encode cS) (colOf (jCol r₀)) := by
                have hcd := hδ₀_dist.trans (codeMinRelDist_le_finRelHammingDist ⟨cS, rfl⟩
                  ⟨uCol (jCol r₀), rfl⟩ (fun h ↦ hcS_ne (E₀.injective h)))
                have htri := finRelHammingDist_triangle (E₀.encode cS) (colOf (jCol r₀))
                  (E₀.encode (uCol (jCol r₀)))
                linarith
              right
              let Srow : Finset (Fin ℓ) := Finset.univ.filter fun i : Fin ℓ ↦
                E₀.encode cS i ≠ colOf (jCol r₀) i
              have hSrow_card : (δ / 4) * (ℓ : ℝ) ≤ (Srow.card : ℝ) := by
                rw [finRelHammingDist_eq_div] at hE_far
                rw [le_div_iff₀ hℓ_pos] at hE_far
                exact hE_far
              exact ⟨Srow, hSrow_card, fun iRow ⟨t₀, ht₀⟩ ↦
                tsBatch_row_hit_viol hc hs E₀ fc hgood Ms matIdx aVec bVec vals zProx (πProx zProx)
                  (πEval zProx) jCol (πCol zProx jCol) m₀ r₀ cStar hcStar iRow t₀
                  (Finset.mem_filter.mp ht₀).2⟩
            · left
              intro vecs hvecs iRow
              have hvec_u : vecs (tsIdxProx m₀) = uStar := by
                have h1 := tsBatch_col_dist_of_close hvecs (tsIdxProx m₀)
                rw [tsPackVecs_prox] at h1
                exact tsBatch_bf_unique hc fc hgood _ _ _ h1 huStar
              have hvec_c : vecs (tsIdxCol m₀ r₀) = cStar := by
                have h1 := tsBatch_col_dist_of_close hvecs (tsIdxCol m₀ r₀)
                rw [tsPackVecs_col] at h1
                exact tsBatch_bf_unique hc fc hgood _ _ _ h1 hcStar
              have hmr : m₀.val * qCol + r₀.val < M_cnt * qCol := by
                have hm : m₀.val + 1 ≤ M_cnt := m₀.isLt; have hr := r₀.isLt; nlinarith
              let e₀ : Fin L := ⟨E_cnt + (m₀.val * qCol + r₀.val), by
                dsimp only [L]; rw [tsNumEqs_eq]; omega⟩
              refine ⟨e₀, ?_⟩
              have heval := (tsLinearEq_eval_sum E₀ hs matIdx aVec bVec zProx jCol iRow vecs).2.1
                m₀ r₀
              rw [← heval, hvec_u, hvec_c]
              have hrhs0 : tsLinearRhs Ms vals jCol iRow e₀ = 0 := by
                have hnot1 : ¬ e₀.val < E_cnt := by dsimp [e₀]; omega
                have hlt2 : e₀.val - E_cnt < M_cnt * qCol := by dsimp [e₀]; omega
                simp [tsLinearRhs, hnot1, hlt2]
              rw [hrhs0]
              exact sub_ne_zero.mpr hcomb_eq
          · left
            intro vecs hvecs _; exfalso; apply hc_close
            have h1 := tsBatch_col_dist_of_close hvecs (tsIdxCol m₀ r₀)
            rw [tsPackVecs_col] at h1; exact ⟨vecs (tsIdxCol m₀ r₀), h1⟩
        · exact hconst_inner zProx fun jCol _ vecs hvecs ↦ by
            exfalso; apply hup_close
            have h1 := tsBatch_col_dist_of_close hvecs (tsIdxProx m₀)
            rw [tsPackVecs_prox] at h1; exact ⟨vecs (tsIdxProx m₀), h1⟩
      · have hmul_le : μ * (eGap + 1) ≤ μ * (ℓ + 1) :=
          Nat.mul_le_mul_left μ (Nat.add_le_add_right heGap_le_ℓ 1)
        rw [add_comm (ENNReal.ofReal (2 * εq)), ← add_assoc, ← add_assoc, ← ENNReal.add_div,
          ← Nat.cast_add]
        exact add_le_add (add_le_add (ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _)
          le_rfl) le_rfl
  · -- Case B: every `Ms m` is `≤ δ`-close to `(E₀.tensor E₀).encode (Ws m)` and eval `p₀` is false!
    let m₀ := matIdx p₀
    let colOf (j : Fin ℓ) : Fin ℓ → F := fun i ↦ Ms m₀ (finProdFinEquiv (i, j))
    let MstarCol (j : Fin ℓ) : Fin ℓ → F := E₀.encode (tsRowEncode E₀ (Ws m₀) j)
    let CorrCol : Finset (Fin ℓ) :=
      Finset.univ.filter fun j : Fin ℓ ↦ δ₀ / 2 ≤ finRelHammingDist (colOf j) (MstarCol j)
    have hCorr_lt : (CorrCol.card : ℝ) < (δ₀ / 2) * (ℓ : ℝ) := by
      have hsum_hd : ∑ j : Fin ℓ, (hammingDist (colOf j) (MstarCol j) : ℝ) ≤
          δ * ((ℓ : ℝ) * (ℓ : ℝ)) := by
        have hhd_eq : hammingDist (Ms m₀) ((E₀.tensor E₀).encode (Ws m₀)) =
            ∑ j : Fin ℓ, hammingDist (colOf j) (MstarCol j) := by
          unfold hammingDist
          rw [Finset.card_filter, ← Fintype.sum_equiv finProdFinEquiv _ _ fun _ ↦ rfl,
            Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [colOf, MstarCol, tensor_encode_entry]
        have hcl := hWs_close m₀
        rw [finRelHammingDist_eq_div] at hcl
        rw [hhd_eq, div_le_iff₀ (by positivity : (0 : ℝ) < ((ℓ * ℓ : ℕ) : ℝ))] at hcl
        simpa [Nat.cast_sum, Nat.cast_mul] using hcl
      have hmarkov : (CorrCol.card : ℝ) * ((δ₀ / 2) * (ℓ : ℝ)) ≤
          ∑ j : Fin ℓ, (hammingDist (colOf j) (MstarCol j) : ℝ) := by
        calc (CorrCol.card : ℝ) * ((δ₀ / 2) * (ℓ : ℝ))
            = ∑ _j ∈ CorrCol, (δ₀ / 2) * (ℓ : ℝ) := by simp
          _ ≤ ∑ j ∈ CorrCol, (hammingDist (colOf j) (MstarCol j) : ℝ) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hge := (Finset.mem_filter.mp hj).2
              rw [finRelHammingDist_eq_div] at hge
              rwa [le_div_iff₀ hℓ_pos] at hge
          _ ≤ ∑ j : Fin ℓ, (hammingDist (colOf j) (MstarCol j) : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
      have hsq_pos : 0 < (ℓ : ℝ) * (ℓ : ℝ) := mul_pos hℓ_pos hℓ_pos
      have hlt_sq : δ * ((ℓ : ℝ) * (ℓ : ℝ)) < ((δ₀ / 2) * (ℓ : ℝ)) * ((δ₀ / 2) * (ℓ : ℝ)) := by
        nlinarith
      nlinarith [mul_pos hδ₀ hℓ_pos]
    refine (Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
      (fun _ : Fin μ → F ↦ True) _ (p_top := 0)
      (p_bot := ENNReal.ofReal (2 * εq) +
        (((L + 4 * μ + 2 * (c * 2 ^ μ) + 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) +
        ENNReal.ofReal ((1 : ℝ) / 1000)) (by simp) fun zProx _ ↦ ?_).trans ?_
    · by_cases hu_close : ∃ uStar : Fin (2 ^ μ) → F,
          hammingDist (πEval zProx p₀) (fc.encode μ le_rfl uStar) ≤ c * 2 ^ μ / 8
      · obtain ⟨uStar, huStar⟩ := hu_close
        let uS : Fin s → F := fun ks ↦ uStar ⟨ks.val, lt_of_lt_of_le ks.isLt hs⟩
        by_cases hval_eq : (∑ ks : Fin s, bVec p₀ ks * uS ks) = vals p₀
        · let uTrue : Fin s → F := fun k ↦
            ∑ i : Fin s, aVec p₀ i * Ws m₀ (finProdFinEquiv (i, k))
          have huS_ne : uS ≠ uTrue := by
            intro hEq
            apply hp₀_ne
            rw [← hval_eq, hEq, tsBilinearEval_eq]
            dsimp only [uTrue]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          let DisE : Finset (Fin ℓ) := Finset.univ.filter fun j : Fin ℓ ↦
            E₀.encode uS j ≠ E₀.encode uTrue j
          have hDisE_ge : δ₀ * (ℓ : ℝ) ≤ (DisE.card : ℝ) := by
            have hcd := hδ₀_dist.trans (codeMinRelDist_le_finRelHammingDist ⟨uS, rfl⟩ ⟨uTrue, rfl⟩
              (fun h ↦ huS_ne (E₀.injective h)))
            rw [finRelHammingDist_eq_div] at hcd
            rwa [le_div_iff₀ hℓ_pos] at hcd
          let Scol : Finset (Fin ℓ) := DisE \ CorrCol
          have hScol_card : (δ / 4) * (ℓ : ℝ) ≤ (Scol.card : ℝ) := by
            have h1 : DisE.card ≤ Scol.card + CorrCol.card := by
              have hsub : DisE ⊆ Scol ∪ CorrCol := fun j hj ↦ by
                by_cases hc' : j ∈ CorrCol
                · exact Finset.mem_union_right _ hc'
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hj, hc'⟩)
              exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have h1r : (DisE.card : ℝ) ≤ (Scol.card : ℝ) + (CorrCol.card : ℝ) := by
              exact_mod_cast h1
            nlinarith
          refine tsBatch_colRow_soundness h2 hc hs E₀ hεq_nn hqCol hqRow fc hgood Ms matIdx aVec
            bVec vals zProx (πProx zProx) (πEval zProx) (πCol zProx) (H_sc zProx) (y_sc zProx)
            (H_bf zProx) (Pi_bf zProx) Scol hScol_card fun jCol r₀ hr₀ ↦ ?_
          have hdis_r₀ : E₀.encode uS (jCol r₀) ≠
              ∑ r : Fin s, aVec p₀ r * tsRowEncode E₀ (Ws m₀) (jCol r₀) r := by
            rw [sum_mul_tsRowEncode]
            exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr₀).1).2
          have hgood_r₀ : finRelHammingDist (colOf (jCol r₀)) (MstarCol (jCol r₀)) < δ₀ / 2 := by
            have hnotC : jCol r₀ ∉ CorrCol := (Finset.mem_sdiff.mp hr₀).2
            by_contra hge
            exact hnotC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hge⟩)
          by_cases hc_close : ∃ cStar : Fin (2 ^ μ) → F,
              hammingDist (πCol zProx jCol m₀ r₀) (fc.encode μ le_rfl cStar) ≤ c * 2 ^ μ / 8
          · obtain ⟨cStar, hcStar⟩ := hc_close
            let cS : Fin s → F := fun ks ↦ cStar ⟨ks.val, lt_of_lt_of_le ks.isLt hs⟩
            by_cases hcomb_eq : E₀.encode uS (jCol r₀) = ∑ ks : Fin s, aVec p₀ ks * cS ks
            · have hcS_ne : cS ≠ tsRowEncode E₀ (Ws m₀) (jCol r₀) :=
                fun hEq ↦ hdis_r₀ (hcomb_eq.trans (by rw [hEq]))
              have hE_far : δ / 4 ≤ finRelHammingDist (E₀.encode cS) (colOf (jCol r₀)) := by
                have hcd := hδ₀_dist.trans (codeMinRelDist_le_finRelHammingDist ⟨cS, rfl⟩
                  ⟨tsRowEncode E₀ (Ws m₀) (jCol r₀), rfl⟩ (fun h ↦ hcS_ne (E₀.injective h)))
                have htri := finRelHammingDist_triangle (E₀.encode cS) (colOf (jCol r₀))
                  (MstarCol (jCol r₀))
                change δ₀ ≤ finRelHammingDist (E₀.encode cS) (MstarCol (jCol r₀)) at hcd
                linarith
              right
              let Srow : Finset (Fin ℓ) := Finset.univ.filter fun i : Fin ℓ ↦
                E₀.encode cS i ≠ colOf (jCol r₀) i
              have hSrow_card : (δ / 4) * (ℓ : ℝ) ≤ (Srow.card : ℝ) := by
                rw [finRelHammingDist_eq_div] at hE_far
                rwa [le_div_iff₀ hℓ_pos] at hE_far
              exact ⟨Srow, hSrow_card, fun iRow ⟨t₀, ht₀⟩ ↦
                tsBatch_row_hit_viol hc hs E₀ fc hgood Ms matIdx aVec bVec vals zProx (πProx zProx)
                  (πEval zProx) jCol (πCol zProx jCol) m₀ r₀ cStar hcStar iRow t₀
                  (Finset.mem_filter.mp ht₀).2⟩
            · left
              intro vecs hvecs iRow
              have hvec_u : vecs (tsIdxEval p₀) = uStar := by
                have h1 := tsBatch_col_dist_of_close hvecs (tsIdxEval p₀)
                rw [tsPackVecs_eval] at h1
                exact tsBatch_bf_unique hc fc hgood _ _ _ h1 huStar
              have hvec_c : vecs (tsIdxCol m₀ r₀) = cStar := by
                have h1 := tsBatch_col_dist_of_close hvecs (tsIdxCol m₀ r₀)
                rw [tsPackVecs_col] at h1
                exact tsBatch_bf_unique hc fc hgood _ _ _ h1 hcStar
              have hpr : p₀.val * qCol + r₀.val < E_cnt * qCol := by
                have hp : p₀.val + 1 ≤ E_cnt := p₀.isLt; have hr := r₀.isLt; nlinarith
              let e₀ : Fin L := ⟨E_cnt + M_cnt * qCol + (p₀.val * qCol + r₀.val), by
                dsimp only [L]; rw [tsNumEqs_eq]; omega⟩
              refine ⟨e₀, ?_⟩
              have heval := (tsLinearEq_eval_sum E₀ hs matIdx aVec bVec zProx jCol iRow vecs).2.2.1
                p₀ r₀
              rw [← heval, hvec_u]
              have hc' : vecs (tsIdxCol (matIdx p₀) r₀) = cStar := hvec_c
              rw [hc']
              have hrhs0 : tsLinearRhs Ms vals jCol iRow e₀ = 0 := by
                have hnot1 : ¬ e₀.val < E_cnt := by dsimp [e₀]; omega
                have hnot2 : ¬ e₀.val - E_cnt < M_cnt * qCol := by dsimp [e₀]; omega
                have hlt3 : e₀.val - (E_cnt + M_cnt * qCol) < E_cnt * qCol := by
                  dsimp [e₀]; omega
                simp [tsLinearRhs, hnot1, hnot2, hlt3]
              rw [hrhs0]
              exact sub_ne_zero.mpr hcomb_eq
          · left
            intro vecs hvecs _
            exfalso; apply hc_close
            have h1 := tsBatch_col_dist_of_close hvecs (tsIdxCol m₀ r₀)
            rw [tsPackVecs_col] at h1; exact ⟨vecs (tsIdxCol m₀ r₀), h1⟩
        · exact hconst_inner zProx fun jCol iRow vecs hvecs ↦ by
            have hvec_u : vecs (tsIdxEval p₀) = uStar := by
              have h1 := tsBatch_col_dist_of_close hvecs (tsIdxEval p₀)
              rw [tsPackVecs_eval] at h1; exact tsBatch_bf_unique hc fc hgood _ _ _ h1 huStar
            let e₀ : Fin L := ⟨p₀.val, by dsimp only [L]; rw [tsNumEqs_eq]; omega⟩
            refine ⟨e₀, ?_⟩
            rw [← (tsLinearEq_eval_sum E₀ hs matIdx aVec bVec zProx jCol iRow vecs).1 p₀, hvec_u]
            simpa [tsLinearRhs, e₀, p₀.isLt] using hval_eq
      · exact hconst_inner zProx fun jCol _ vecs hvecs ↦ by
          exfalso; apply hu_close
          have h1 := tsBatch_col_dist_of_close hvecs (tsIdxEval p₀)
          rw [tsPackVecs_eval] at h1; exact ⟨vecs (tsIdxEval p₀), h1⟩
    · rw [zero_add]; exact hbot_le

end PaperLib.Complexity
