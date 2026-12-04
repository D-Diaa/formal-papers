/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Bi-Partition Lowest $K$-Type Bijection for $(\mathrm{U}(p, q), \mathrm{U}(r, s))$

This module constructs the algebraic bi-partition combinatorics of lowest $K$-types in the
$(\mathrm{U}(p, q), \mathrm{U}(r, s))$ Howe correspondence under standard Lean axioms:

1. **Signed Young-diagram decomposition**: splitting any `TauCeti.DominantWeight n` into
   disjoint positive and negative Young diagrams `posPart` and `negPart`, with full
   reconstruction `compositeWeight`.
2. **Admissible weights and Howe duality bijection**: the structure `AdmissibleKWeights p q r s`
   encoding `k₁ + l₁ ≤ r` and `k₂ + l₂ ≤ s`, and the involutive bijection
   `howeLowestKTypeEquiv : AdmissibleKWeights p q r s ≃ AdmissibleKWeights r s p q`.
3. **Shifted weights and exact Casimir matching**: shifted highest weights `howeWeightPQPos`,
   `howeWeightPQNeg`, `howeWeightRSPos`, `howeWeightRSNeg`, exact central eigenvalue matching
   `sum_howeWeightPQ_eq_sum_howeWeightRS`, and the quadratic Casimir transition formula
   `howeCasimirPQ_sub_howeCasimirRS_eq`.

## Main declarations

* `UnitaryHoweDuality.posPart`, `UnitaryHoweDuality.negPart`, `UnitaryHoweDuality.compositeWeight`.
* `UnitaryHoweDuality.AdmissibleKWeights`, `UnitaryHoweDuality.howeLowestKTypeEquiv`.
* `UnitaryHoweDuality.howeWeightPQPos`, `UnitaryHoweDuality.howeWeightPQNeg`,
  `UnitaryHoweDuality.howeWeightRSPos`, `UnitaryHoweDuality.howeWeightRSNeg`.
* `UnitaryHoweDuality.sum_howeWeightPQ_eq_sum_howeWeightRS`,
  `UnitaryHoweDuality.howeCasimirPQ_sub_howeCasimirRS_eq`.
* `UnitaryHoweDuality.witness_bipartition_ktype_u21_u11`.
-/

public section

namespace UnitaryHoweDuality

/-! ### 1. Signed Young-Diagram Decomposition and Reconstruction -/

section SignedYoung

/-- Positive Young-diagram part of a `TauCeti.DominantWeight n`, collecting the nonnegative
entries `i ↦ (l.1 i).toNat`. -/
noncomputable def posPart {n : ℕ} (l : TauCeti.DominantWeight n) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin n ↦ (l.1 i).toNat) l.toNat_antitone

theorem posPart_def {n : ℕ} (l : TauCeti.DominantWeight n) :
    posPart l = YoungDiagram.ofRowLensFin (fun i : Fin n ↦ (l.1 i).toNat) l.toNat_antitone := by
  rfl

@[simp]
theorem posPart_rowLen {n : ℕ} (l : TauCeti.DominantWeight n) (i : Fin n) :
    (posPart l).rowLen i = (l.1 i).toNat :=
  YoungDiagram.rowLen_ofRowLensFin _ _ i

theorem posPart_rowLen_eq_zero_of_le {n : ℕ} (l : TauCeti.DominantWeight n) {i : ℕ}
    (hi : n ≤ i) : (posPart l).rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

theorem posPart_colLen_zero_le {n : ℕ} (l : TauCeti.DominantWeight n) :
    (posPart l).colLen 0 ≤ n :=
  YoungDiagram.colLen_zero_ofRowLensFin_le _ _

/-- Negative Young-diagram part of a `TauCeti.DominantWeight n`, defined as `posPart l.dual`. -/
noncomputable def negPart {n : ℕ} (l : TauCeti.DominantWeight n) : YoungDiagram :=
  posPart l.dual

theorem negPart_def {n : ℕ} (l : TauCeti.DominantWeight n) : negPart l = posPart l.dual := by rfl

@[simp]
theorem negPart_rowLen {n : ℕ} (l : TauCeti.DominantWeight n) (i : Fin n) :
    (negPart l).rowLen i = (-l.1 i.rev).toNat := by
  rw [negPart_def, posPart_rowLen, TauCeti.DominantWeight.dual_apply]

theorem negPart_rowLen_eq_zero_of_le {n : ℕ} (l : TauCeti.DominantWeight n) {i : ℕ}
    (hi : n ≤ i) : (negPart l).rowLen i = 0 :=
  posPart_rowLen_eq_zero_of_le l.dual hi

theorem negPart_colLen_zero_le {n : ℕ} (l : TauCeti.DominantWeight n) :
    (negPart l).colLen 0 ≤ n :=
  posPart_colLen_zero_le l.dual

theorem posPart_negPart_colLen_sum_le {n : ℕ} (l : TauCeti.DominantWeight n) :
    (posPart l).colLen 0 + (negPart l).colLen 0 ≤ n := by
  by_contra hlt
  push Not at hlt
  have ha := posPart_colLen_zero_le l
  have hb := negPart_colLen_zero_le l
  let i : Fin n := ⟨n - (negPart l).colLen 0, by omega⟩
  have hpos_cell : (i.1, 0) ∈ posPart l := YoungDiagram.mem_iff_lt_colLen.mpr (by dsimp [i]; omega)
  have hpos_len : 0 < (posPart l).rowLen i.1 := YoungDiagram.mem_iff_lt_rowLen.mp hpos_cell
  rw [posPart_rowLen] at hpos_len
  have hneg_cell : ((i.rev : ℕ), 0) ∈ negPart l := YoungDiagram.mem_iff_lt_colLen.mpr (by
    rw [Fin.val_rev]; dsimp [i]; omega)
  have hneg_len : 0 < (negPart l).rowLen i.rev := YoungDiagram.mem_iff_lt_rowLen.mp hneg_cell
  rw [negPart_rowLen, Fin.rev_rev] at hneg_len
  omega

/-- Reconstruct a signed `TauCeti.DominantWeight n` from disjoint positive and negative
Young diagrams satisfying `α.colLen 0 + β.colLen 0 ≤ n`. -/
noncomputable def compositeWeight (n : ℕ) (α β : YoungDiagram)
    (_h : α.colLen 0 + β.colLen 0 ≤ n) : TauCeti.DominantWeight n :=
  ⟨fun i : Fin n ↦ (α.rowLen i.1 : ℤ) - (β.rowLen (Fin.rev i).1 : ℤ), fun i j hij ↦ by
    dsimp only
    have h1 := α.rowLen_anti i.1 j.1 hij
    have h2 := β.rowLen_anti (Fin.rev j).1 (Fin.rev i).1 (Fin.rev_le_rev.mpr hij)
    omega⟩

@[simp]
theorem compositeWeight_apply (n : ℕ) (α β : YoungDiagram)
    (h : α.colLen 0 + β.colLen 0 ≤ n) (i : Fin n) :
    (compositeWeight n α β h).1 i = (α.rowLen i.1 : ℤ) - (β.rowLen (Fin.rev i).1 : ℤ) := by rfl

theorem compositeWeight_dual (n : ℕ) (α β : YoungDiagram)
    (h : α.colLen 0 + β.colLen 0 ≤ n) :
    (compositeWeight n α β h).dual = compositeWeight n β α (by omega) := by
  ext i
  rw [TauCeti.DominantWeight.dual_apply, compositeWeight_apply, compositeWeight_apply, Fin.rev_rev]
  ring

private lemma rowLen_eq_zero_of_colLen_zero_le (μ : YoungDiagram) {k : ℕ}
    (hk : μ.colLen 0 ≤ k) : μ.rowLen k = 0 := by
  by_contra hne
  have hcell : (k, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
  exact absurd (YoungDiagram.mem_iff_lt_colLen.mp hcell) (by omega)

@[simp]
theorem posPart_compositeWeight (n : ℕ) (α β : YoungDiagram)
    (h : α.colLen 0 + β.colLen 0 ≤ n) : posPart (compositeWeight n α β h) = α := by
  rw [posPart_def]
  have hfun : (fun i : Fin n ↦ ((compositeWeight n α β h).1 i).toNat) =
      fun i : Fin n ↦ α.rowLen i := by
    ext i
    rw [compositeWeight_apply]
    rcases Nat.lt_or_ge i.1 (α.colLen 0) with hi | hi
    · have hβ0 : β.rowLen (Fin.rev i).1 = 0 :=
        rowLen_eq_zero_of_colLen_zero_le β (by rw [Fin.val_rev]; omega)
      rw [hβ0, Int.ofNat_zero, sub_zero, Int.toNat_natCast]
    · have hα0 : α.rowLen i.1 = 0 := rowLen_eq_zero_of_colLen_zero_le α hi
      rw [hα0, Int.ofNat_zero, zero_sub, Int.toNat_of_nonpos (by omega)]
  have h_eq : YoungDiagram.ofRowLensFin (fun i : Fin n ↦ ((compositeWeight n α β h).1 i).toNat)
      (compositeWeight n α β h).toNat_antitone =
      YoungDiagram.ofRowLensFin (fun i : Fin n ↦ α.rowLen i)
        (fun _ _ hij ↦ α.rowLen_anti _ _ hij) := by
    congr 1
  rw [h_eq]
  exact YoungDiagram.ofRowLensFin_rowLen α (by omega)

@[simp]
theorem negPart_compositeWeight (n : ℕ) (α β : YoungDiagram)
    (h : α.colLen 0 + β.colLen 0 ≤ n) : negPart (compositeWeight n α β h) = β := by
  rw [negPart_def, compositeWeight_dual, posPart_compositeWeight]

@[simp]
theorem compositeWeight_posPart_negPart (n : ℕ) (l : TauCeti.DominantWeight n) :
    compositeWeight n (posPart l) (negPart l) (posPart_negPart_colLen_sum_le l) = l := by
  ext i
  rw [compositeWeight_apply, posPart_rowLen, negPart_rowLen, Fin.rev_rev]
  omega

end SignedYoung

/-! ### 2. Admissible $K$-Weights, Howe Bijection, and Shifted Casimirs -/

section HoweBijection

/-- Admissible $K_{p,q}$-highest weights appearing in the $(\mathrm{U}(p, q), \mathrm{U}(r, s))$
oscillator duality correspondence: pairs `(posWeight, negWeight)` of dominant weights for
$\mathrm{U}(p) \times \mathrm{U}(q)$ whose four signed Young diagrams satisfy the dual-side
depth constraints `k₁ + l₁ ≤ r` and `k₂ + l₂ ≤ s`. -/
@[ext]
structure AdmissibleKWeights (p q r s : ℕ) where
  /-- Positive-signature $\mathrm{U}(p)$ dominant weight. -/
  posWeight : TauCeti.DominantWeight p
  /-- Negative-signature $\mathrm{U}(q)$ dominant weight. -/
  negWeight : TauCeti.DominantWeight q
  colLen_sum_pos_le : (posPart posWeight).colLen 0 + (negPart negWeight).colLen 0 ≤ r
  colLen_sum_neg_le : (negPart posWeight).colLen 0 + (posPart negWeight).colLen 0 ≤ s

theorem AdmissibleKWeights.posPos_colLen_le {p q r s : ℕ} (w : AdmissibleKWeights p q r s) :
    (posPart w.posWeight).colLen 0 ≤ r := by
  have := w.colLen_sum_pos_le; omega

theorem AdmissibleKWeights.posNeg_colLen_le {p q r s : ℕ} (w : AdmissibleKWeights p q r s) :
    (negPart w.posWeight).colLen 0 ≤ s := by
  have := w.colLen_sum_neg_le; omega

theorem AdmissibleKWeights.negPos_colLen_le {p q r s : ℕ} (w : AdmissibleKWeights p q r s) :
    (negPart w.negWeight).colLen 0 ≤ r := by
  have := w.colLen_sum_pos_le; omega

theorem AdmissibleKWeights.negNeg_colLen_le {p q r s : ℕ} (w : AdmissibleKWeights p q r s) :
    (posPart w.negWeight).colLen 0 ≤ s := by
  have := w.colLen_sum_neg_le; omega

/-- Explicit bi-partition lowest $K$-type bijection
$\mathrm{AdmissibleKWeights}\,p\,q\,r\,s \simeq \mathrm{AdmissibleKWeights}\,r\,s\,p\,q$
realizing the $(\mathrm{U}(p, q), \mathrm{U}(r, s))$ theta correspondence on $K$-types. -/
noncomputable def howeLowestKTypeEquiv (p q r s : ℕ) :
    AdmissibleKWeights p q r s ≃ AdmissibleKWeights r s p q where
  toFun w :=
    { posWeight := compositeWeight r (posPart w.posWeight) (negPart w.negWeight)
        w.colLen_sum_pos_le
      negWeight := compositeWeight s (posPart w.negWeight) (negPart w.posWeight)
        (by have := w.colLen_sum_neg_le; omega)
      colLen_sum_pos_le := by
        rw [posPart_compositeWeight, negPart_compositeWeight]
        exact posPart_negPart_colLen_sum_le w.posWeight
      colLen_sum_neg_le := by
        rw [negPart_compositeWeight, posPart_compositeWeight]
        have := posPart_negPart_colLen_sum_le w.negWeight; omega }
  invFun w' :=
    { posWeight := compositeWeight p (posPart w'.posWeight) (negPart w'.negWeight)
        w'.colLen_sum_pos_le
      negWeight := compositeWeight q (posPart w'.negWeight) (negPart w'.posWeight)
        (by have := w'.colLen_sum_neg_le; omega)
      colLen_sum_pos_le := by
        rw [posPart_compositeWeight, negPart_compositeWeight]
        exact posPart_negPart_colLen_sum_le w'.posWeight
      colLen_sum_neg_le := by
        rw [negPart_compositeWeight, posPart_compositeWeight]
        have := posPart_negPart_colLen_sum_le w'.negWeight; omega }
  left_inv w := by
    ext i
    · dsimp only
      rw [compositeWeight_apply, posPart_compositeWeight, negPart_compositeWeight,
        ← compositeWeight_apply p (posPart w.posWeight) (negPart w.posWeight)
          (posPart_negPart_colLen_sum_le w.posWeight),
        compositeWeight_posPart_negPart]
    · dsimp only
      rw [compositeWeight_apply, posPart_compositeWeight, negPart_compositeWeight,
        ← compositeWeight_apply q (posPart w.negWeight) (negPart w.negWeight)
          (posPart_negPart_colLen_sum_le w.negWeight),
        compositeWeight_posPart_negPart]
  right_inv w' := by
    ext α
    · dsimp only
      rw [compositeWeight_apply, posPart_compositeWeight, negPart_compositeWeight,
        ← compositeWeight_apply r (posPart w'.posWeight) (negPart w'.posWeight)
          (posPart_negPart_colLen_sum_le w'.posWeight),
        compositeWeight_posPart_negPart]
    · dsimp only
      rw [compositeWeight_apply, posPart_compositeWeight, negPart_compositeWeight,
        ← compositeWeight_apply s (posPart w'.negWeight) (negPart w'.negWeight)
          (posPart_negPart_colLen_sum_le w'.negWeight),
        compositeWeight_posPart_negPart]

theorem howeLowestKTypeEquiv_symm_eq (p q r s : ℕ) :
    (howeLowestKTypeEquiv p q r s).symm = howeLowestKTypeEquiv r s p q := by rfl

@[simp]
theorem howeLowestKTypeEquiv_posPart_posWeight (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    posPart (howeLowestKTypeEquiv p q r s w).posWeight = posPart w.posWeight := by
  simp only [howeLowestKTypeEquiv, Equiv.coe_fn_mk, posPart_compositeWeight]

@[simp]
theorem howeLowestKTypeEquiv_negPart_posWeight (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    negPart (howeLowestKTypeEquiv p q r s w).posWeight = negPart w.negWeight := by
  simp only [howeLowestKTypeEquiv, Equiv.coe_fn_mk, negPart_compositeWeight]

@[simp]
theorem howeLowestKTypeEquiv_posPart_negWeight (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    posPart (howeLowestKTypeEquiv p q r s w).negWeight = posPart w.negWeight := by
  simp only [howeLowestKTypeEquiv, Equiv.coe_fn_mk, posPart_compositeWeight]

@[simp]
theorem howeLowestKTypeEquiv_negPart_negWeight (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    negPart (howeLowestKTypeEquiv p q r s w).negWeight = negPart w.posWeight := by
  simp only [howeLowestKTypeEquiv, Equiv.coe_fn_mk, negPart_compositeWeight]

/-- Shifted $\mathfrak{gl}_p$-highest weight of `w : AdmissibleKWeights p q r s`
in the oscillator representation: $w^+_i + (r - s)/2$. -/
noncomputable def howeWeightPQPos (p q r s : ℕ) (w : AdmissibleKWeights p q r s) : Fin p → ℂ :=
  fun i ↦ (w.posWeight.1 i : ℂ) + ((r : ℂ) - s) / 2

theorem howeWeightPQPos_def (p q r s : ℕ) (w : AdmissibleKWeights p q r s) (i : Fin p) :
    howeWeightPQPos p q r s w i = (w.posWeight.1 i : ℂ) + ((r : ℂ) - s) / 2 := by rfl

/-- Shifted $\mathfrak{gl}_q$-highest weight of `w : AdmissibleKWeights p q r s`
in the oscillator representation: $w^-_j + (s - r)/2$. -/
noncomputable def howeWeightPQNeg (p q r s : ℕ) (w : AdmissibleKWeights p q r s) : Fin q → ℂ :=
  fun j ↦ (w.negWeight.1 j : ℂ) + ((s : ℂ) - r) / 2

theorem howeWeightPQNeg_def (p q r s : ℕ) (w : AdmissibleKWeights p q r s) (j : Fin q) :
    howeWeightPQNeg p q r s w j = (w.negWeight.1 j : ℂ) + ((s : ℂ) - r) / 2 := by rfl

/-- Combined shifted $\mathfrak{gl}_p \oplus \mathfrak{gl}_q$ highest weight of
`w : AdmissibleKWeights p q r s` on the $\mathrm{U}(p, q)$ side. -/
noncomputable def howeWeightPQ (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    (Fin p → ℂ) × (Fin q → ℂ) :=
  (howeWeightPQPos p q r s w, howeWeightPQNeg p q r s w)

theorem howeWeightPQ_def (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    howeWeightPQ p q r s w = (howeWeightPQPos p q r s w, howeWeightPQNeg p q r s w) := by rfl

/-- Shifted $\mathfrak{gl}_r$-highest weight of `w : AdmissibleKWeights p q r s`
on the dual $\mathrm{U}(r, s)$ side via `howeLowestKTypeEquiv`. -/
noncomputable def howeWeightRSPos (p q r s : ℕ) (w : AdmissibleKWeights p q r s) : Fin r → ℂ :=
  howeWeightPQPos r s p q (howeLowestKTypeEquiv p q r s w)

theorem howeWeightRSPos_def (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    howeWeightRSPos p q r s w = howeWeightPQPos r s p q (howeLowestKTypeEquiv p q r s w) := by
  rfl

/-- Shifted $\mathfrak{gl}_s$-highest weight of `w : AdmissibleKWeights p q r s`
on the dual $\mathrm{U}(r, s)$ side via `howeLowestKTypeEquiv`. -/
noncomputable def howeWeightRSNeg (p q r s : ℕ) (w : AdmissibleKWeights p q r s) : Fin s → ℂ :=
  howeWeightPQNeg r s p q (howeLowestKTypeEquiv p q r s w)

theorem howeWeightRSNeg_def (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    howeWeightRSNeg p q r s w = howeWeightPQNeg r s p q (howeLowestKTypeEquiv p q r s w) := by
  rfl

/-- Combined shifted $\mathfrak{gl}_r \oplus \mathfrak{gl}_s$ highest weight of
`w : AdmissibleKWeights p q r s` on the $\mathrm{U}(r, s)$ side. -/
noncomputable def howeWeightRS (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    (Fin r → ℂ) × (Fin s → ℂ) :=
  (howeWeightRSPos p q r s w, howeWeightRSNeg p q r s w)

theorem howeWeightRS_def (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    howeWeightRS p q r s w = (howeWeightRSPos p q r s w, howeWeightRSNeg p q r s w) := by rfl

/-- Sum of `Fin n` row lengths of a Young diagram with `μ.colLen 0 ≤ n` equals `μ.card`. -/
theorem sum_rowLen_eq_card {n : ℕ} (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    (∑ i : Fin n, (μ.rowLen i : ℂ)) = (μ.card : ℂ) := by
  have h := TauCeti.DominantWeight.natCast_card_shape (TauCeti.isPolynomial_weightOfShape n μ)
  rw [TauCeti.shape_weightOfShape hμ] at h
  have hc := congrArg (Int.cast (R := ℂ)) h
  simp only [Int.cast_natCast, Int.cast_sum, TauCeti.weightOfShape_apply] at hc
  exact hc.symm

private lemma sum_fin_rev {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    (∑ i : Fin n, f (Fin.rev i)) = ∑ i : Fin n, f i :=
  Fintype.sum_equiv Fin.revPerm (fun i ↦ f (Fin.rev i)) f fun _ ↦ rfl

private lemma sum_compositeWeight_cast {n : ℕ} (α β : YoungDiagram)
    (h : α.colLen 0 + β.colLen 0 ≤ n) :
    (∑ i : Fin n, ((compositeWeight n α β h).1 i : ℂ)) = (α.card : ℂ) - (β.card : ℂ) := by
  simp only [compositeWeight_apply, Int.cast_sub, Int.cast_natCast, Finset.sum_sub_distrib]
  rw [sum_rowLen_eq_card α (by omega),
    sum_fin_rev (fun i : Fin n ↦ (β.rowLen i : ℂ)),
    sum_rowLen_eq_card β (by omega)]

/-- Exact central eigenvalue matching between the shifted $K_{p,q}$-type and its Howe-dual
$K_{r,s}$-type. -/
theorem sum_howeWeightPQ_eq_sum_howeWeightRS (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    (∑ i : Fin p, howeWeightPQPos p q r s w i) +
        (∑ j : Fin q, howeWeightPQNeg p q r s w j) =
      (∑ α : Fin r, howeWeightRSPos p q r s w α) +
        (∑ β : Fin s, howeWeightRSNeg p q r s w β) := by
  have h1 : (∑ i : Fin p, (w.posWeight.1 i : ℂ)) =
      ((posPart w.posWeight).card : ℂ) - ((negPart w.posWeight).card : ℂ) := by
    conv_lhs => rw [← compositeWeight_posPart_negPart p w.posWeight]
    exact sum_compositeWeight_cast _ _ _
  have h2 : (∑ j : Fin q, (w.negWeight.1 j : ℂ)) =
      ((posPart w.negWeight).card : ℂ) - ((negPart w.negWeight).card : ℂ) := by
    conv_lhs => rw [← compositeWeight_posPart_negPart q w.negWeight]
    exact sum_compositeWeight_cast _ _ _
  have h3 : (∑ α : Fin r, ((howeLowestKTypeEquiv p q r s w).posWeight.1 α : ℂ)) =
      ((posPart w.posWeight).card : ℂ) - ((negPart w.negWeight).card : ℂ) := by
    change (∑ α : Fin r, ((compositeWeight r (posPart w.posWeight) (negPart w.negWeight)
      w.colLen_sum_pos_le).1 α : ℂ)) = _
    exact sum_compositeWeight_cast _ _ _
  have h4 : (∑ β : Fin s, ((howeLowestKTypeEquiv p q r s w).negWeight.1 β : ℂ)) =
      ((posPart w.negWeight).card : ℂ) - ((negPart w.posWeight).card : ℂ) := by
    change (∑ β : Fin s, ((compositeWeight s (posPart w.negWeight) (negPart w.posWeight)
      (by have := w.colLen_sum_neg_le; omega)).1 β : ℂ)) = _
    exact sum_compositeWeight_cast _ _ _
  simp only [howeWeightRSPos, howeWeightRSNeg, howeWeightPQPos, howeWeightPQNeg,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [h1, h2, h3, h4]
  ring

/-- Quadratic Casimir eigenvalue of `howeWeightPQPos` for $\mathfrak{gl}_p(\mathbb{C})$. -/
noncomputable def howeCasimirPQPos (p q r s : ℕ) (w : AdmissibleKWeights p q r s) : ℂ :=
  ∑ i : Fin p, howeWeightPQPos p q r s w i *
    (howeWeightPQPos p q r s w i + (p : ℂ) - 1 - 2 * (i : ℂ))

theorem howeCasimirPQPos_def (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    howeCasimirPQPos p q r s w = ∑ i : Fin p, howeWeightPQPos p q r s w i *
      (howeWeightPQPos p q r s w i + (p : ℂ) - 1 - 2 * (i : ℂ)) := by rfl

/-- Quadratic Casimir eigenvalue of `howeWeightPQNeg` for $\mathfrak{gl}_q(\mathbb{C})$. -/
noncomputable def howeCasimirPQNeg (p q r s : ℕ) (w : AdmissibleKWeights p q r s) : ℂ :=
  ∑ j : Fin q, howeWeightPQNeg p q r s w j *
    (howeWeightPQNeg p q r s w j + (q : ℂ) - 1 - 2 * (j : ℂ))

theorem howeCasimirPQNeg_def (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    howeCasimirPQNeg p q r s w = ∑ j : Fin q, howeWeightPQNeg p q r s w j *
      (howeWeightPQNeg p q r s w j + (q : ℂ) - 1 - 2 * (j : ℂ)) := by rfl

/-- Combined compact Casimir eigenvalue for $K_{p,q}$. -/
noncomputable def howeCasimirPQ (p q r s : ℕ) (w : AdmissibleKWeights p q r s) : ℂ :=
  howeCasimirPQPos p q r s w + howeCasimirPQNeg p q r s w

theorem howeCasimirPQ_def (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    howeCasimirPQ p q r s w = howeCasimirPQPos p q r s w + howeCasimirPQNeg p q r s w := by rfl

/-- Quadratic Casimir eigenvalue of `howeWeightRSPos` for $\mathfrak{gl}_r(\mathbb{C})$. -/
noncomputable def howeCasimirRSPos (p q r s : ℕ) (w : AdmissibleKWeights p q r s) : ℂ :=
  howeCasimirPQPos r s p q (howeLowestKTypeEquiv p q r s w)

theorem howeCasimirRSPos_def (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    howeCasimirRSPos p q r s w = howeCasimirPQPos r s p q (howeLowestKTypeEquiv p q r s w) := by
  rfl

/-- Quadratic Casimir eigenvalue of `howeWeightRSNeg` for $\mathfrak{gl}_s(\mathbb{C})$. -/
noncomputable def howeCasimirRSNeg (p q r s : ℕ) (w : AdmissibleKWeights p q r s) : ℂ :=
  howeCasimirPQNeg r s p q (howeLowestKTypeEquiv p q r s w)

theorem howeCasimirRSNeg_def (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    howeCasimirRSNeg p q r s w = howeCasimirPQNeg r s p q (howeLowestKTypeEquiv p q r s w) := by
  rfl

/-- Combined compact Casimir eigenvalue for $K_{r,s}$. -/
noncomputable def howeCasimirRS (p q r s : ℕ) (w : AdmissibleKWeights p q r s) : ℂ :=
  howeCasimirPQ r s p q (howeLowestKTypeEquiv p q r s w)

theorem howeCasimirRS_def (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    howeCasimirRS p q r s w = howeCasimirPQ r s p q (howeLowestKTypeEquiv p q r s w) := by rfl

private noncomputable def diagramCasimirCore (μ : YoungDiagram) : ℂ :=
  ∑ i : Fin (μ.colLen 0), (μ.rowLen i : ℂ) * ((μ.rowLen i : ℂ) - 1 - 2 * (i : ℂ))

private lemma sum_fin_staircase_eq_zero (n : ℕ) :
    (∑ i : Fin n, ((n : ℂ) - 1 - 2 * (i : ℂ))) = 0 := by
  have hrev : (∑ i : Fin n, ((n : ℂ) - 1 - 2 * ((Fin.rev i : ℕ) : ℂ))) =
      ∑ i : Fin n, ((n : ℂ) - 1 - 2 * (i : ℂ)) :=
    sum_fin_rev (fun i : Fin n ↦ ((n : ℂ) - 1 - 2 * (i : ℂ)))
  have hneg : (∑ i : Fin n, ((n : ℂ) - 1 - 2 * ((Fin.rev i : ℕ) : ℂ))) =
      -∑ i : Fin n, ((n : ℂ) - 1 - 2 * (i : ℂ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.val_rev, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    ring
  rw [hrev] at hneg
  have h2 : (2 : ℂ) * ∑ i : Fin n, ((n : ℂ) - 1 - 2 * (i : ℂ)) = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma sum_diagram_casimir_eq_core {n : ℕ} (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ n) :
    (∑ i : Fin n, (μ.rowLen i : ℂ) * ((μ.rowLen i : ℂ) + (n : ℂ) - 1 - 2 * (i : ℂ))) =
      diagramCasimirCore μ + (n : ℂ) * (μ.card : ℂ) := by
  have hsplit : (∑ i : Fin n, (μ.rowLen i : ℂ) *
        ((μ.rowLen i : ℂ) + (n : ℂ) - 1 - 2 * (i : ℂ))) =
      (∑ i : Fin n, (μ.rowLen i : ℂ) * ((μ.rowLen i : ℂ) - 1 - 2 * (i : ℂ))) +
        (n : ℂ) * ∑ i : Fin n, (μ.rowLen i : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, sum_rowLen_eq_card μ hμ]
  congr 1
  have heqv := Fintype.sum_equiv (finCongr (Nat.add_sub_of_le hμ))
    (fun i : Fin (μ.colLen 0 + (n - μ.colLen 0)) ↦
      (μ.rowLen i.1 : ℂ) * ((μ.rowLen i.1 : ℂ) - 1 - 2 * (i.1 : ℂ)))
    (fun i : Fin n ↦
      (μ.rowLen i.1 : ℂ) * ((μ.rowLen i.1 : ℂ) - 1 - 2 * (i.1 : ℂ)))
    (fun _ ↦ rfl)
  rw [← heqv, Fin.sum_univ_add]
  have hleft : (∑ i : Fin (μ.colLen 0),
      (μ.rowLen (Fin.castAdd (n - μ.colLen 0) i).1 : ℂ) *
        ((μ.rowLen (Fin.castAdd (n - μ.colLen 0) i).1 : ℂ) - 1 -
          2 * ((Fin.castAdd (n - μ.colLen 0) i).1 : ℂ))) = diagramCasimirCore μ := by
    rw [diagramCasimirCore]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hright : (∑ i : Fin (n - μ.colLen 0),
      (μ.rowLen (Fin.natAdd (μ.colLen 0) i).1 : ℂ) *
        ((μ.rowLen (Fin.natAdd (μ.colLen 0) i).1 : ℂ) - 1 -
          2 * ((Fin.natAdd (μ.colLen 0) i).1 : ℂ))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have h0 : μ.rowLen (μ.colLen 0 + i.1) = 0 :=
        rowLen_eq_zero_of_colLen_zero_le μ (by omega)
      simp [h0]
  rw [hleft, hright, add_zero]

private lemma sum_shifted_compositeWeight_casimir {n : ℕ} (α β : YoungDiagram)
    (h : α.colLen 0 + β.colLen 0 ≤ n) (c : ℂ) :
    (∑ i : Fin n, (((compositeWeight n α β h).1 i : ℂ) + c) *
        (((compositeWeight n α β h).1 i : ℂ) + c + (n : ℂ) - 1 - 2 * (i : ℂ))) =
      diagramCasimirCore α + diagramCasimirCore β + (n : ℂ) * ((α.card : ℂ) + (β.card : ℂ)) +
        2 * c * ((α.card : ℂ) - (β.card : ℂ)) + (n : ℂ) * c ^ 2 := by
  have h0 : ∀ i : Fin n, (((compositeWeight n α β h).1 i : ℂ) + c) *
        (((compositeWeight n α β h).1 i : ℂ) + c + (n : ℂ) - 1 - 2 * (i : ℂ)) =
      ((compositeWeight n α β h).1 i : ℂ) *
          (((compositeWeight n α β h).1 i : ℂ) + (n : ℂ) - 1 - 2 * (i : ℂ)) +
        2 * c * ((compositeWeight n α β h).1 i : ℂ) +
        c * ((n : ℂ) - 1 - 2 * (i : ℂ)) + c ^ 2 := fun i ↦ by ring
  simp_rw [h0, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_fin_staircase_eq_zero, mul_zero, add_zero,
    sum_compositeWeight_cast]
  have hdisj : ∀ i : Fin n, (α.rowLen i.1 : ℂ) * (β.rowLen (Fin.rev i).1 : ℂ) = 0 := fun i ↦ by
    rcases Nat.lt_or_ge i.1 (α.colLen 0) with hi | hi
    · have hβ0 := rowLen_eq_zero_of_colLen_zero_le β (k := (Fin.rev i).1)
        (by rw [Fin.val_rev]; omega)
      rw [hβ0]; simp
    · have hα0 := rowLen_eq_zero_of_colLen_zero_le α hi
      rw [hα0]; simp
  have hsplit : (∑ i : Fin n, ((compositeWeight n α β h).1 i : ℂ) *
        (((compositeWeight n α β h).1 i : ℂ) + (n : ℂ) - 1 - 2 * (i : ℂ))) =
      (∑ i : Fin n, (α.rowLen i.1 : ℂ) * ((α.rowLen i.1 : ℂ) + (n : ℂ) - 1 - 2 * (i : ℂ))) +
        ∑ i : Fin n, (β.rowLen (Fin.rev i).1 : ℂ) *
          ((β.rowLen (Fin.rev i).1 : ℂ) - ((n : ℂ) - 1 - 2 * (i : ℂ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd := hdisj i
    rw [compositeWeight_apply, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    linear_combination -2 * hd
  have hrev_β : (∑ i : Fin n, (β.rowLen (Fin.rev i).1 : ℂ) *
        ((β.rowLen (Fin.rev i).1 : ℂ) - ((n : ℂ) - 1 - 2 * (i : ℂ)))) =
      ∑ k : Fin n, (β.rowLen k.1 : ℂ) * ((β.rowLen k.1 : ℂ) + (n : ℂ) - 1 - 2 * (k : ℂ)) := by
    rw [← sum_fin_rev (fun k : Fin n ↦
      (β.rowLen k.1 : ℂ) * ((β.rowLen k.1 : ℂ) + (n : ℂ) - 1 - 2 * (k : ℂ)))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.val_rev, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    ring
  rw [hsplit, hrev_β, sum_diagram_casimir_eq_core α (by omega),
    sum_diagram_casimir_eq_core β (by omega)]
  ring

/-- **Exact compact Casimir transition formula** under the Howe lowest $K$-type bijection
`howeLowestKTypeEquiv`. -/
theorem howeCasimirPQ_sub_howeCasimirRS_eq (p q r s : ℕ) (w : AdmissibleKWeights p q r s) :
    howeCasimirPQ p q r s w - howeCasimirRS p q r s w =
      ((q : ℂ) - s) * ((posPart w.posWeight).card : ℂ) +
        ((q : ℂ) - r) * ((negPart w.posWeight).card : ℂ) +
        ((p : ℂ) - s) * ((negPart w.negWeight).card : ℂ) +
        ((p : ℂ) - r) * ((posPart w.negWeight).card : ℂ) +
        (((p : ℂ) + q) * ((r : ℂ) - s) ^ 2 - ((r : ℂ) + s) * ((p : ℂ) - q) ^ 2) / 4 := by
  have hPQPos : howeCasimirPQPos p q r s w =
      diagramCasimirCore (posPart w.posWeight) + diagramCasimirCore (negPart w.posWeight) +
        (p : ℂ) * (((posPart w.posWeight).card : ℂ) + ((negPart w.posWeight).card : ℂ)) +
        2 * (((r : ℂ) - s) / 2) *
          (((posPart w.posWeight).card : ℂ) - ((negPart w.posWeight).card : ℂ)) +
        (p : ℂ) * (((r : ℂ) - s) / 2) ^ 2 := by
    simp only [howeCasimirPQPos, howeWeightPQPos]
    conv_lhs =>
      arg 2; ext i
      rw [← compositeWeight_posPart_negPart p w.posWeight]
    exact sum_shifted_compositeWeight_casimir (posPart w.posWeight) (negPart w.posWeight)
      (posPart_negPart_colLen_sum_le w.posWeight) (((r : ℂ) - s) / 2)
  have hPQNeg : howeCasimirPQNeg p q r s w =
      diagramCasimirCore (posPart w.negWeight) + diagramCasimirCore (negPart w.negWeight) +
        (q : ℂ) * (((posPart w.negWeight).card : ℂ) + ((negPart w.negWeight).card : ℂ)) +
        2 * (((s : ℂ) - r) / 2) *
          (((posPart w.negWeight).card : ℂ) - ((negPart w.negWeight).card : ℂ)) +
        (q : ℂ) * (((s : ℂ) - r) / 2) ^ 2 := by
    simp only [howeCasimirPQNeg, howeWeightPQNeg]
    conv_lhs =>
      arg 2; ext j
      rw [← compositeWeight_posPart_negPart q w.negWeight]
    exact sum_shifted_compositeWeight_casimir (posPart w.negWeight) (negPart w.negWeight)
      (posPart_negPart_colLen_sum_le w.negWeight) (((s : ℂ) - r) / 2)
  have hRSPos : howeCasimirRSPos p q r s w =
      diagramCasimirCore (posPart w.posWeight) + diagramCasimirCore (negPart w.negWeight) +
        (r : ℂ) * (((posPart w.posWeight).card : ℂ) + ((negPart w.negWeight).card : ℂ)) +
        2 * (((p : ℂ) - q) / 2) *
          (((posPart w.posWeight).card : ℂ) - ((negPart w.negWeight).card : ℂ)) +
        (r : ℂ) * (((p : ℂ) - q) / 2) ^ 2 := by
    simp only [howeCasimirRSPos, howeCasimirPQPos, howeWeightPQPos, howeLowestKTypeEquiv,
      Equiv.coe_fn_mk]
    exact sum_shifted_compositeWeight_casimir (posPart w.posWeight) (negPart w.negWeight)
      w.colLen_sum_pos_le (((p : ℂ) - q) / 2)
  have hRSNeg : howeCasimirRSNeg p q r s w =
      diagramCasimirCore (posPart w.negWeight) + diagramCasimirCore (negPart w.posWeight) +
        (s : ℂ) * (((posPart w.negWeight).card : ℂ) + ((negPart w.posWeight).card : ℂ)) +
        2 * (((q : ℂ) - p) / 2) *
          (((posPart w.negWeight).card : ℂ) - ((negPart w.posWeight).card : ℂ)) +
        (s : ℂ) * (((q : ℂ) - p) / 2) ^ 2 := by
    simp only [howeCasimirRSNeg, howeCasimirPQNeg, howeWeightPQNeg, howeLowestKTypeEquiv,
      Equiv.coe_fn_mk]
    exact sum_shifted_compositeWeight_casimir (posPart w.negWeight) (negPart w.posWeight)
      (by have := w.colLen_sum_neg_le; omega) (((q : ℂ) - p) / 2)
  change (howeCasimirPQPos p q r s w + howeCasimirPQNeg p q r s w) -
      (howeCasimirRSPos p q r s w + howeCasimirRSNeg p q r s w) = _
  rw [hPQPos, hPQNeg, hRSPos, hRSNeg]
  ring

end HoweBijection

/-! ### 3. Non-Vacuity Witness -/

section Witness

/-- Non-vacuity witness on $(\mathrm{U}(2, 1), \mathrm{U}(1, 1))$ for the mixed-sign dominant
weight `![1, -1]` on $\mathrm{U}(2)$: verifies admissibility, nontrivial `posPart`/`negPart`,
central matching, and the exact Casimir difference formula. -/
theorem witness_bipartition_ktype_u21_u11 :
    ∃ w : AdmissibleKWeights 2 1 1 1,
      w.posWeight.1 = ![1, -1] ∧
      (howeLowestKTypeEquiv 2 1 1 1 w).posWeight.1 = ![1] ∧
      (howeLowestKTypeEquiv 2 1 1 1 w).negWeight.1 = ![-1] ∧
      howeCasimirPQ 2 1 1 1 w - howeCasimirRS 2 1 1 1 w = (-1 / 2 : ℂ) := by
  let lp : TauCeti.DominantWeight 2 := ⟨![1, -1], fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all⟩
  have hpr0 : (posPart lp).rowLen (0 : Fin 2) = 1 := by rw [posPart_rowLen]; simp [lp]
  have hpr1 : (posPart lp).rowLen (1 : Fin 2) = 0 := by rw [posPart_rowLen]; simp [lp]
  have hnr0 : (negPart lp).rowLen (0 : Fin 2) = 1 := by rw [negPart_rowLen]; simp [lp]
  have hnr1 : (negPart lp).rowLen (1 : Fin 2) = 0 := by rw [negPart_rowLen]; simp [lp]
  have hzp0 : (posPart (0 : TauCeti.DominantWeight 1)).rowLen (0 : Fin 1) = 0 := by
    rw [posPart_rowLen]; simp
  have hzn0 : (negPart (0 : TauCeti.DominantWeight 1)).rowLen (0 : Fin 1) = 0 := by
    rw [negPart_rowLen]; simp
  have hpos_col : (posPart lp).colLen 0 = 1 := by
    have h0 : ((0 : ℕ), 0) ∈ posPart lp :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (show 0 < (posPart lp).rowLen (0 : Fin 2) by omega)
    have h1 : ¬((1 : ℕ), 0) ∈ posPart lp := fun hc ↦ by
      have ht := YoungDiagram.mem_iff_lt_rowLen.mp hc
      change 0 < (posPart lp).rowLen (1 : Fin 2) at ht
      omega
    have hl0 := YoungDiagram.mem_iff_lt_colLen.mp h0
    have hl1 : ¬(1 < (posPart lp).colLen 0) := fun hc ↦ h1 (YoungDiagram.mem_iff_lt_colLen.mpr hc)
    omega
  have hneg_col : (negPart lp).colLen 0 = 1 := by
    have h0 : ((0 : ℕ), 0) ∈ negPart lp :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (show 0 < (negPart lp).rowLen (0 : Fin 2) by omega)
    have h1 : ¬((1 : ℕ), 0) ∈ negPart lp := fun hc ↦ by
      have ht := YoungDiagram.mem_iff_lt_rowLen.mp hc
      change 0 < (negPart lp).rowLen (1 : Fin 2) at ht
      omega
    have hl0 := YoungDiagram.mem_iff_lt_colLen.mp h0
    have hl1 : ¬(1 < (negPart lp).colLen 0) := fun hc ↦ h1 (YoungDiagram.mem_iff_lt_colLen.mpr hc)
    omega
  have hz_pos : (posPart (0 : TauCeti.DominantWeight 1)).colLen 0 = 0 := by
    by_contra hne
    have hc := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne))
    change 0 < (posPart (0 : TauCeti.DominantWeight 1)).rowLen (0 : Fin 1) at hc
    omega
  have hz_neg : (negPart (0 : TauCeti.DominantWeight 1)).colLen 0 = 0 := by
    by_contra hne
    have hc := YoungDiagram.mem_iff_lt_rowLen.mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hne))
    change 0 < (negPart (0 : TauCeti.DominantWeight 1)).rowLen (0 : Fin 1) at hc
    omega
  let w : AdmissibleKWeights 2 1 1 1 :=
    { posWeight := lp
      negWeight := 0
      colLen_sum_pos_le := by omega
      colLen_sum_neg_le := by omega }
  have hc1 : (posPart lp).card = 1 := by
    have hsr := sum_rowLen_eq_card (posPart lp) (posPart_colLen_zero_le lp)
    rw [Fin.sum_univ_two] at hsr
    change ((posPart lp).rowLen (0 : Fin 2) : ℂ) +
      ((posPart lp).rowLen (1 : Fin 2) : ℂ) = _ at hsr
    rw [hpr0, hpr1] at hsr
    norm_num at hsr
    exact_mod_cast hsr.symm
  have hc2 : (negPart lp).card = 1 := by
    have hsr := sum_rowLen_eq_card (negPart lp) (negPart_colLen_zero_le lp)
    rw [Fin.sum_univ_two] at hsr
    change ((negPart lp).rowLen (0 : Fin 2) : ℂ) +
      ((negPart lp).rowLen (1 : Fin 2) : ℂ) = _ at hsr
    rw [hnr0, hnr1] at hsr
    norm_num at hsr
    exact_mod_cast hsr.symm
  have hc3 : (negPart (0 : TauCeti.DominantWeight 1)).card = 0 := by
    have hsr := sum_rowLen_eq_card (negPart (0 : TauCeti.DominantWeight 1))
      (negPart_colLen_zero_le 0)
    rw [Fin.sum_univ_one] at hsr
    change ((negPart (0 : TauCeti.DominantWeight 1)).rowLen (0 : Fin 1) : ℂ) = _ at hsr
    rw [hzn0] at hsr
    norm_num at hsr
    exact_mod_cast hsr.symm
  have hc4 : (posPart (0 : TauCeti.DominantWeight 1)).card = 0 := by
    have hsr := sum_rowLen_eq_card (posPart (0 : TauCeti.DominantWeight 1))
      (posPart_colLen_zero_le 0)
    rw [Fin.sum_univ_one] at hsr
    change ((posPart (0 : TauCeti.DominantWeight 1)).rowLen (0 : Fin 1) : ℂ) = _ at hsr
    rw [hzp0] at hsr
    norm_num at hsr
    exact_mod_cast hsr.symm
  refine ⟨w, rfl, ?_, ?_, ?_⟩
  · ext α; fin_cases α
    simp only [howeLowestKTypeEquiv, Equiv.coe_fn_mk, compositeWeight_apply, w]
    change ((posPart lp).rowLen (0 : Fin 2) : ℤ) -
      ((negPart (0 : TauCeti.DominantWeight 1)).rowLen (0 : Fin 1) : ℤ) = 1
    rw [hpr0, hzn0]
    norm_num
  · ext β; fin_cases β
    simp only [howeLowestKTypeEquiv, Equiv.coe_fn_mk, compositeWeight_apply, w]
    change ((posPart (0 : TauCeti.DominantWeight 1)).rowLen (0 : Fin 1) : ℤ) -
      ((negPart lp).rowLen (0 : Fin 2) : ℤ) = -1
    rw [hzp0, hnr0]
    norm_num
  · rw [howeCasimirPQ_sub_howeCasimirRS_eq]
    simp only [w, hc1, hc2, hc3, hc4]
    norm_num

end Witness

end UnitaryHoweDuality
