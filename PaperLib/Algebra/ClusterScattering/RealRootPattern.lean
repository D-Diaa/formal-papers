module

public import PaperLib.Algebra.ClusterScattering.FramedMatrix
public import PaperLib.Algebra.ClusterScattering.QuasiCartanCompanion

/-!
# Dual $c$-Vectors, Real-Root $Y$-Seed Patterns, and Rank-Two Sign Coherence

This module develops dual $c$-vectors, canonical integer companions, real-root $Y$-seed patterns,
root-reflection mutation updates, source-adapted acyclic sequences, and the unconditional
rank-$\le 2$ real-root and sign-coherence theorems on top of
`PaperLib.Algebra.ClusterScattering.FramedMatrix` and
`PaperLib.Algebra.ClusterScattering.QuasiCartanCompanion`:

1. **Dual $c$-vectors, canonical companions, and Cartan duality**: `dualCMatrixMutation`,
   `dualCVector`, `canonicalYSeedCompanion`, `mul_dualCVector_eq_sum_cartanCounterpart`,
   `mul_canonicalYSeedCompanion_eq_cartanBilinForm`, and `symmetrizes_canonicalYSeedCompanion`.
2. **Sign compatibility and real-root $Y$-seed patterns**: `IsSignCompatibleCompanion`,
   `IsRealRootYSeedAt`, `HasRealRootYSeedPattern`, and
   `HasRealRootYSeedPattern.hasSignCoherentYSeedPattern`.
3. **Root-reflection updates and incident companion steps**:
   `exists_rootReflection_cMatrix_append_singleton_of_isRealRootYSeedAt` and preservation of
   Weyl-orbit membership, sign coherence, diagonal $2$, and incident companion magnitudes/signs.
4. **Source-adapted acyclic real-root sequences**: `IsSourceAdaptedWord` and
   `sourceAdaptedWeylElem`, proving Weyl-orbit formulas, sign-coherent step sequences, framed
   alignment, acyclicity, Cartan-counterpart invariance, and companion admissibility.
5. **Unconditional rank-$\le 2$ theorems and witnesses**: `hasRealRootYSeedPattern_of_card_le_two`,
   `hasSignCoherentYSeedPattern_of_card_le_two`, and positive/negative witnesses on `Fin 2`.

## Main declarations

- `TauCeti.dualCMatrixMutation`, `TauCeti.dualCVector`, `TauCeti.canonicalYSeedCompanion`,
  `TauCeti.mul_dualCVector_eq_sum_cartanCounterpart`,
  `TauCeti.mul_canonicalYSeedCompanion_eq_cartanBilinForm`,
  `TauCeti.symmetrizes_canonicalYSeedCompanion`
- `TauCeti.IsSignCompatibleCompanion`, `TauCeti.IsRealRootYSeedAt`, `TauCeti.isRealRootYSeedAt_nil`,
  `TauCeti.HasRealRootYSeedPattern`, `TauCeti.HasRealRootYSeedPattern.hasSignCoherentYSeedPattern`
- `TauCeti.exists_rootReflection_cMatrix_append_singleton_of_isRealRootYSeedAt`,
  `TauCeti.isCartanRealRootOf_append_singleton_of_isRealRootYSeedAt`,
  `TauCeti.isSignCoherent_append_singleton_of_isRealRootYSeedAt`,
  `TauCeti.canonicalYSeedCompanion_diag_append_singleton_of_isRealRootYSeedAt`,
  `TauCeti.abs_canonicalYSeedCompanion_append_singleton_of_mem`,
  `TauCeti.signCompatible_append_singleton_of_mem`
- `TauCeti.IsSourceAdaptedWord`, `TauCeti.sourceAdaptedWeylElem`,
  `TauCeti.IsSourceAdaptedWord.cMatrix_eq_sourceAdaptedWeylElem`,
  `TauCeti.IsSourceAdaptedWord.isCartanRealRootOf`,
  `TauCeti.IsSourceAdaptedWord.isSignCoherentStepSeq`,
  `TauCeti.IsSourceAdaptedWord.framedCMatrix_eq_cMatrix`,
  `TauCeti.IsSourceAdaptedWord.isAcyclicDiagram`,
  `TauCeti.IsSourceAdaptedWord.cartanCounterpart_matrixAtWord`,
  `TauCeti.IsSourceAdaptedWord.canonicalYSeedCompanion_eq`,
  `TauCeti.IsSourceAdaptedWord.isAdmissibleQuasiCartanCompanion`
- `TauCeti.hasRealRootYSeedPattern_of_card_le_two`,
  `TauCeti.hasSignCoherentYSeedPattern_of_card_le_two`,
  `TauCeti.exists_nontrivial_hasRealRootYSeedPattern`,
  `TauCeti.exists_nontrivial_not_hasRealRootYSeedPattern`

## Source correspondence

- `subsec:cs-real-roots`: Kac–Moody Weyl orbits, dual $c$-vectors, and rank-two real-root patterns.
- `def:cs-kac-moody-real-roots`: `TauCeti.dualCMatrixMutation`, `TauCeti.dualCVector`,
  `TauCeti.canonicalYSeedCompanion`, `TauCeti.mul_dualCVector_eq_sum_cartanCounterpart`,
  `TauCeti.mul_canonicalYSeedCompanion_eq_cartanBilinForm`,
  `TauCeti.symmetrizes_canonicalYSeedCompanion`, `TauCeti.IsSignCompatibleCompanion`,
  `TauCeti.isSignCompatibleCompanion_cartanCounterpart_one`, `TauCeti.IsRealRootYSeedAt`,
  `TauCeti.isRealRootYSeedAt_nil`, `TauCeti.HasRealRootYSeedPattern`,
  `TauCeti.HasRealRootYSeedPattern.hasSignCoherentYSeedPattern`.
- `thm:cs-weyl-invariance-and-rank-two`:
  `TauCeti.exists_rootReflection_cMatrix_append_singleton_of_isRealRootYSeedAt`,
  `TauCeti.isCartanRealRootOf_append_singleton_of_isRealRootYSeedAt`,
  `TauCeti.isSignCoherent_append_singleton_of_isRealRootYSeedAt`,
  `TauCeti.canonicalYSeedCompanion_diag_append_singleton_of_isRealRootYSeedAt`,
  `TauCeti.abs_canonicalYSeedCompanion_append_singleton_of_mem`,
  `TauCeti.signCompatible_append_singleton_of_mem`, `TauCeti.IsSourceAdaptedWord`,
  `TauCeti.sourceAdaptedWeylElem`, `TauCeti.sourceAdaptedWeylElem_mem_cartanWeylGroup`,
  `TauCeti.IsSourceAdaptedWord.cMatrix_eq_sourceAdaptedWeylElem`,
  `TauCeti.IsSourceAdaptedWord.isCartanRealRootOf`, `TauCeti.IsSourceAdaptedWord.isSignCoherent`,
  `TauCeti.IsSourceAdaptedWord.isSignCoherentStepSeq`,
  `TauCeti.IsSourceAdaptedWord.framedCMatrix_eq_cMatrix`,
  `TauCeti.IsSourceAdaptedWord.isAcyclicDiagram`,
  `TauCeti.IsSourceAdaptedWord.cartanCounterpart_matrixAtWord`,
  `TauCeti.IsSourceAdaptedWord.canonicalYSeedCompanion_eq`,
  `TauCeti.IsSourceAdaptedWord.isAdmissibleQuasiCartanCompanion`,
  `TauCeti.hasRealRootYSeedPattern_of_card_le_two`,
  `TauCeti.hasSignCoherentYSeedPattern_of_card_le_two`,
  `TauCeti.isAdmissibleQuasiCartanCompanion_canonicalYSeedCompanion_of_card_le_two`.
-/

@[expose] public section

open Matrix
open scoped Matrix

namespace TauCeti

/-! ### 1. Dual `c`-Vectors, Canonical Integer Companion, and Cartan Duality -/

section OneRowHelper

variable {I : Type*} [DecidableEq I]

private theorem one_row_eq_single (i : I) : (1 : Matrix I I ℤ) i = Pi.single i 1 := by
  ext j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]

end OneRowHelper

section DualCVectors

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem cVectorSign_one_row (i : I) : cVectorSign ((1 : Matrix I I ℤ) i) = 1 := by
  rw [one_row_eq_single]; exact cVectorSign_single_one i

/-- Single-step dual `c`-matrix mutation in direction `k`: row `k` is negated and row `i ≠ k` gains
`(-cVectorSign (C k) * B i k)⁺ • C_dual k`. -/
def dualCMatrixMutation (C_dual C B : Matrix I I ℤ) (k : I) : Matrix I I ℤ :=
  Matrix.of fun i p ↦
    if i = k then -C_dual k p else C_dual i p + (-cVectorSign (C k) * B i k)⁺ * C_dual k p

theorem dualCMatrixMutation_def (C_dual C B : Matrix I I ℤ) (k : I) :
    dualCMatrixMutation C_dual C B k = Matrix.of fun i p ↦
      if i = k then -C_dual k p else C_dual i p + (-cVectorSign (C k) * B i k)⁺ * C_dual k p := rfl

@[simp, grind =] theorem dualCMatrixMutation_apply (C_dual C B : Matrix I I ℤ) (k i p : I) :
    dualCMatrixMutation C_dual C B k i p =
      if i = k then -C_dual k p else C_dual i p + (-cVectorSign (C k) * B i k)⁺ * C_dual k p := rfl

@[simp, grind =] theorem dualCMatrixMutation_apply_same (C_dual C B : Matrix I I ℤ) (k : I) :
    dualCMatrixMutation C_dual C B k k = -C_dual k := by ext p; simp

/-- Entrywise formula for `TauCeti.dualCMatrixMutation` away from pivot row `k`. -/
theorem dualCMatrixMutation_apply_of_ne {C_dual C B : Matrix I I ℤ} {k i : I} (hi : i ≠ k)
    (p : I) : dualCMatrixMutation C_dual C B k i p =
      C_dual i p + (-cVectorSign (C k) * B i k)⁺ * C_dual k p := by simp [hi]

private theorem foldl_mutate_dualCMatrixMutation_fst (S : TropicalYSeed I) (D : Matrix I I ℤ)
    (w : List I) :
    (w.foldl (fun p k ↦ (p.1.mutate k, dualCMatrixMutation p.2 p.1.cMatrix p.1.exchange k))
      (S, D)).1 = w.foldl TropicalYSeed.mutate S := by
  induction w generalizing S D with | nil => rfl | cons _ _ ih => exact ih _ _

/-- The dual `c`-vector matrix obtained by folding `dualCMatrixMutation` along `w` from
`cartanCounterpart B₀` alongside `ySeedAtWord B₀`. -/
def dualCVector (B₀ : Matrix I I ℤ) (w : List I) : Matrix I I ℤ :=
  (w.foldl (fun p k ↦ (p.1.mutate k, dualCMatrixMutation p.2 p.1.cMatrix p.1.exchange k))
    (initialYSeed B₀, cartanCounterpart B₀)).2

theorem dualCVector_def (B₀ : Matrix I I ℤ) (w : List I) : dualCVector B₀ w =
    (w.foldl (fun p k ↦ (p.1.mutate k, dualCMatrixMutation p.2 p.1.cMatrix p.1.exchange k))
      (initialYSeed B₀, cartanCounterpart B₀)).2 := rfl

@[simp, grind =]
theorem dualCVector_nil (B₀ : Matrix I I ℤ) : dualCVector B₀ [] = cartanCounterpart B₀ := rfl

@[simp, grind =]
theorem dualCVector_append_singleton (B₀ : Matrix I I ℤ) (w : List I) (k : I) :
    dualCVector B₀ (w ++ [k]) =
      dualCMatrixMutation (dualCVector B₀ w) (ySeedAtWord B₀ w).cMatrix (matrixAtWord B₀ w) k := by
  rw [dualCVector_def, List.foldl_append, List.foldl_cons, List.foldl_nil,
    foldl_mutate_dualCMatrixMutation_fst, ← ySeedAtWord_def, ySeedAtWord_exchange,
    ← dualCVector_def]

/-- The canonical integer companion matrix associated to `B₀` at mutation word `w`, with
`(i, j)`-entry `dualCVector B₀ w i ⬝ᵥ (ySeedAtWord B₀ w).cMatrix j`. -/
def canonicalYSeedCompanion (B₀ : Matrix I I ℤ) (w : List I) : Matrix I I ℤ :=
  Matrix.of fun i j ↦ dualCVector B₀ w i ⬝ᵥ (ySeedAtWord B₀ w).cMatrix j

theorem canonicalYSeedCompanion_def (B₀ : Matrix I I ℤ) (w : List I) :
    canonicalYSeedCompanion B₀ w =
      Matrix.of fun i j ↦ dualCVector B₀ w i ⬝ᵥ (ySeedAtWord B₀ w).cMatrix j := rfl

@[simp, grind =]
theorem canonicalYSeedCompanion_apply (B₀ : Matrix I I ℤ) (w : List I) (i j : I) :
    canonicalYSeedCompanion B₀ w i j = dualCVector B₀ w i ⬝ᵥ (ySeedAtWord B₀ w).cMatrix j := rfl

@[simp, grind =]
theorem canonicalYSeedCompanion_nil (B₀ : Matrix I I ℤ) :
    canonicalYSeedCompanion B₀ [] = cartanCounterpart B₀ := by
  ext i j
  rw [canonicalYSeedCompanion_apply, dualCVector_nil, ySeedAtWord_nil, initialYSeed_cMatrix,
    one_row_eq_single]
  simp

/-- Unconditional Cartan duality between dual `c`-vectors and tropical `c`-vectors: for any
skew-symmetrizer `d` of `B₀` and any word `w`, `d i * dualCVector B₀ w i p` equals the pairing of
row `i` of `(ySeedAtWord B₀ w).cMatrix` with column `p` of the symmetrized Cartan counterpart. -/
theorem mul_dualCVector_eq_sum_cartanCounterpart {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) (i p : I) :
    d i * dualCVector B₀ w i p =
      ∑ q : I, (ySeedAtWord B₀ w).cMatrix i q * (d q * cartanCounterpart B₀ q p) := by
  induction w using List.reverseRecOn generalizing i p with
  | nil =>
    simp only [dualCVector_nil, ySeedAtWord_nil, initialYSeed_cMatrix]
    rw [Finset.sum_eq_single i (fun q _ hqi ↦ by simp [hqi.symm])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp
  | append_singleton u k ih =>
    rw [dualCVector_append_singleton, ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix,
      ySeedAtWord_exchange]
    by_cases hik : i = k
    · subst hik
      simp only [dualCMatrixMutation_apply_same, cMatrixMutation_apply_same, Pi.neg_apply,
        mul_neg, neg_mul, Finset.sum_neg_distrib, ih i p]
    · rw [dualCMatrixMutation_apply_of_ne hik]
      have hskew : d i * (-cVectorSign ((ySeedAtWord B₀ u).cMatrix k) * matrixAtWord B₀ u i k) =
          d k * (cVectorSign ((ySeedAtWord B₀ u).cMatrix k) * matrixAtWord B₀ u k i) := by
        linear_combination -cVectorSign ((ySeedAtWord B₀ u).cMatrix k) *
          (hB₀.matrixAtWord u).mul_apply k i
      have hpos : d i * (-cVectorSign ((ySeedAtWord B₀ u).cMatrix k) * matrixAtWord B₀ u i k)⁺ =
          (cVectorSign ((ySeedAtWord B₀ u).cMatrix k) * matrixAtWord B₀ u k i)⁺ * d k := by
        rw [mul_comm _ (d k), posPart_def, posPart_def, mul_max_of_nonneg _ _ (hB₀.pos i).le,
          mul_max_of_nonneg _ _ (hB₀.pos k).le, hskew, mul_zero, mul_zero]
      calc
        d i * (dualCVector B₀ u i p +
            (-cVectorSign ((ySeedAtWord B₀ u).cMatrix k) * matrixAtWord B₀ u i k)⁺ *
              dualCVector B₀ u k p)
          = d i * dualCVector B₀ u i p +
              (cVectorSign ((ySeedAtWord B₀ u).cMatrix k) * matrixAtWord B₀ u k i)⁺ *
                (d k * dualCVector B₀ u k p) := by
            linear_combination dualCVector B₀ u k p * hpos
        _ = ∑ q : I, (ySeedAtWord B₀ u).cMatrix i q * (d q * cartanCounterpart B₀ q p) +
              (cVectorSign ((ySeedAtWord B₀ u).cMatrix k) * matrixAtWord B₀ u k i)⁺ *
                ∑ q : I, (ySeedAtWord B₀ u).cMatrix k q * (d q * cartanCounterpart B₀ q p) := by
            rw [ih i p, ih k p]
        _ = ∑ q : I, cMatrixMutation (ySeedAtWord B₀ u).cMatrix (matrixAtWord B₀ u) k i q *
              (d q * cartanCounterpart B₀ q p) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [cMatrixMutation_apply_of_ne hik]; ring

/-- Unconditional identity expressing `d i * canonicalYSeedCompanion B₀ w i j` as the symmetrized
Cartan bilinear form evaluated on rows `i` and `j` of `(ySeedAtWord B₀ w).cMatrix`. -/
theorem mul_canonicalYSeedCompanion_eq_cartanBilinForm {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) (i j : I) :
    d i * canonicalYSeedCompanion B₀ w i j =
      cartanBilinForm (cartanCounterpart B₀) d ((ySeedAtWord B₀ w).cMatrix i)
        ((ySeedAtWord B₀ w).cMatrix j) := by
  rw [canonicalYSeedCompanion_apply, dotProduct, Finset.mul_sum, cartanBilinForm_def]
  calc
    ∑ p : I, d i * (dualCVector B₀ w i p * (ySeedAtWord B₀ w).cMatrix j p)
      = ∑ p : I, (∑ q : I, (ySeedAtWord B₀ w).cMatrix i q * (d q * cartanCounterpart B₀ q p)) *
          (ySeedAtWord B₀ w).cMatrix j p := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [← mul_assoc, mul_dualCVector_eq_sum_cartanCounterpart hB₀ w i p]
    _ = ∑ p : I, ∑ q : I, (ySeedAtWord B₀ w).cMatrix i q * (d q * cartanCounterpart B₀ q p) *
          (ySeedAtWord B₀ w).cMatrix j p := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_mul _ _ _
    _ = ∑ q : I, ∑ p : I, (ySeedAtWord B₀ w).cMatrix i q * (d q * cartanCounterpart B₀ q p) *
          (ySeedAtWord B₀ w).cMatrix j p := Finset.sum_comm

/-- Every skew-symmetrizer `d` of `B₀` unconditionally symmetrizes `canonicalYSeedCompanion B₀ w`
for every mutation word `w`. -/
theorem symmetrizes_canonicalYSeedCompanion {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) (i j : I) :
    d i * canonicalYSeedCompanion B₀ w i j = d j * canonicalYSeedCompanion B₀ w j i := by
  rw [mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀,
    mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀]
  exact cartanBilinForm_comm hB₀.symmetrizes_cartanCounterpart _ _

end DualCVectors

/-! ### 2. Sign Compatibility and Real-Root `Y`-Seed Patterns -/

section SignCompatibility

variable {I : Type*} [Fintype I]

private theorem abs_cVectorSign_mul (c : I → ℤ) (x : ℤ) : |cVectorSign c * x| = |x| := by
  rcases cVectorSign_eq_one_or_neg_one c with h | h <;> simp [h]

private theorem cVectorSign_mul_eq_abs_of_pos {c : I → ℤ} {x : ℤ} (h : 0 < cVectorSign c * x) :
    cVectorSign c * x = |x| := by rw [← abs_cVectorSign_mul c x, abs_of_pos h]

private theorem cVectorSign_mul_eq_neg_abs_of_nonpos {c : I → ℤ} {x : ℤ}
    (h : cVectorSign c * x ≤ 0) : cVectorSign c * x = -|x| := by
  have habs := abs_of_nonpos h; rw [abs_cVectorSign_mul] at habs; omega

private theorem cVectorSign_eq_neg_iff_ne (c₁ c₂ : I → ℤ) :
    cVectorSign c₁ = -cVectorSign c₂ ↔ cVectorSign c₁ ≠ cVectorSign c₂ := by
  rcases cVectorSign_eq_one_or_neg_one c₁ with h1 | h1 <;>
    rcases cVectorSign_eq_one_or_neg_one c₂ with h2 | h2 <;> simp [h1, h2]

/-- A matrix triple `(A, B, C)` is *sign-compatible* if for every `i ≠ j`, `A i j = -|B i j|` when
rows `i` and `j` of `C` have equal `cVectorSign` and `A i j = -cVectorSign (C i) * B i j` when
their tropical signs differ. -/
def IsSignCompatibleCompanion (A B C : Matrix I I ℤ) : Prop :=
  ∀ i j : I, i ≠ j →
    A i j = if cVectorSign (C i) = cVectorSign (C j) then -|B i j| else -cVectorSign (C i) * B i j

theorem isSignCompatibleCompanion_def (A B C : Matrix I I ℤ) :
    IsSignCompatibleCompanion A B C = ∀ i j : I, i ≠ j →
      A i j =
        if cVectorSign (C i) = cVectorSign (C j) then -|B i j| else -cVectorSign (C i) * B i j :=
  rfl

/-- Equivalence unfolding `IsSignCompatibleCompanion A B C`. -/
@[grind =] theorem isSignCompatibleCompanion_iff {A B C : Matrix I I ℤ} :
    IsSignCompatibleCompanion A B C ↔ ∀ i j : I, i ≠ j →
      A i j =
        if cVectorSign (C i) = cVectorSign (C j) then -|B i j| else -cVectorSign (C i) * B i j :=
  Iff.rfl

private theorem signCompatible_apply_of_pos {A B C : Matrix I I ℤ}
    (hcomp : IsSignCompatibleCompanion A B C) {k j : I} (hkj : k ≠ j)
    (hpos : 0 < cVectorSign (C k) * B k j) : A k j = -|B k j| := by
  rw [hcomp k j hkj]; split_ifs <;> [rfl; rw [neg_mul, cVectorSign_mul_eq_abs_of_pos hpos]]

/-- At the initial identity `c`-matrix `1`, `(cartanCounterpart B₀, B₀, 1)` is sign-compatible. -/
@[simp] theorem isSignCompatibleCompanion_cartanCounterpart_one [DecidableEq I]
    (B₀ : Matrix I I ℤ) : IsSignCompatibleCompanion (cartanCounterpart B₀) B₀ 1 := by
  intro i j hij
  rw [cVectorSign_one_row i, cVectorSign_one_row j, cartanCounterpart_apply_of_ne B₀ hij]; simp

end SignCompatibility

section RealRootYSeedPattern

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Real-root `Y`-seed validity of `(B₀, d)` at mutation word `w`: every `i`-th `c`-vector lies in
the Weyl orbit of `e_i` for `cartanCounterpart B₀`, `ySeedAtWord B₀ w` is sign-coherent,
`canonicalYSeedCompanion B₀ w` is a quasi-Cartan companion of `(matrixAtWord B₀ w, d)`, and
`(canonicalYSeedCompanion B₀ w, matrixAtWord B₀ w, (ySeedAtWord B₀ w).cMatrix)` is
sign-compatible. -/
@[mk_iff] structure IsRealRootYSeedAt (B₀ : Matrix I I ℤ) (d : I →
  ℤ) (w : List I) : Prop where
  /-- For each `i`, row `i` of `(ySeedAtWord B₀ w).cMatrix` belongs to `W(A(B₀)) · e_i`. -/
  isCartanRealRootOf :
    ∀ i : I, IsCartanRealRootOf (cartanCounterpart B₀) (cartanCounterpart_apply_self B₀) i
      ((ySeedAtWord B₀ w).cMatrix i)
  /-- Every row of `(ySeedAtWord B₀ w).cMatrix` is sign-coherent. -/
  isSignCoherent : (ySeedAtWord B₀ w).IsSignCoherent
  /-- `canonicalYSeedCompanion B₀ w` is a quasi-Cartan companion of `(matrixAtWord B₀ w, d)`. -/
  isQuasiCartanCompanion :
    IsQuasiCartanCompanion (matrixAtWord B₀ w) (canonicalYSeedCompanion B₀ w) d
  /-- `(canonicalYSeedCompanion B₀ w, matrixAtWord B₀ w, (ySeedAtWord B₀ w).cMatrix)` is
  sign-compatible. -/
  isSignCompatibleCompanion :
    IsSignCompatibleCompanion (canonicalYSeedCompanion B₀ w) (matrixAtWord B₀ w)
      (ySeedAtWord B₀ w).cMatrix

/-- Validity of `IsRealRootYSeedAt B₀ d w` at any word `w` implies `B₀.IsSkewSymmetrizer d`. -/
theorem IsRealRootYSeedAt.isSkewSymmetrizer {B₀ : Matrix I I ℤ} {d : I → ℤ} {w : List I}
    (hw : IsRealRootYSeedAt B₀ d w) : B₀.IsSkewSymmetrizer d := by
  simpa only [matrixAtWord_reverse_matrixAtWord] using
    hw.isQuasiCartanCompanion.isSkewSymmetrizer.matrixAtWord w.reverse

/-- At the empty word `[]`, every `d`-skew-symmetrizable matrix `B₀` satisfies
`IsRealRootYSeedAt B₀ d []`. -/
@[simp] theorem isRealRootYSeedAt_nil {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) : IsRealRootYSeedAt B₀ d [] where
  isCartanRealRootOf i := by
    rw [ySeedAtWord_nil, initialYSeed_cMatrix, one_row_eq_single]
    exact isCartanRealRootOf_single_self (cartanCounterpart B₀) (cartanCounterpart_apply_self B₀) i
  isSignCoherent := isSignCoherent_initialYSeed B₀
  isQuasiCartanCompanion := by
    rw [matrixAtWord_nil, canonicalYSeedCompanion_nil]
    exact isQuasiCartanCompanion_cartanCounterpart hB₀
  isSignCompatibleCompanion := by
    rw [canonicalYSeedCompanion_nil, matrixAtWord_nil, ySeedAtWord_nil, initialYSeed_cMatrix]
    exact isSignCompatibleCompanion_cartanCounterpart_one B₀

/-- A pair `(B₀, d)` has a *real-root `Y`-seed pattern* if `IsRealRootYSeedAt B₀ d w` holds for
every mutation word `w : List I`. -/
def HasRealRootYSeedPattern (B₀ : Matrix I I ℤ) (d : I → ℤ) : Prop :=
  ∀ w : List I, IsRealRootYSeedAt B₀ d w

theorem hasRealRootYSeedPattern_def (B₀ : Matrix I I ℤ) (d : I → ℤ) :
    HasRealRootYSeedPattern B₀ d = ∀ w : List I, IsRealRootYSeedAt B₀ d w := rfl

/-- Equivalence unfolding `HasRealRootYSeedPattern B₀ d` into `IsRealRootYSeedAt B₀ d w` for
all words `w`. -/
@[grind =] theorem hasRealRootYSeedPattern_iff {B₀ : Matrix I I ℤ} {d : I → ℤ} :
    HasRealRootYSeedPattern B₀ d ↔ ∀ w : List I, IsRealRootYSeedAt B₀ d w := Iff.rfl

/-- Every matrix with a real-root `Y`-seed pattern wrt `d` is `d`-skew-symmetrizable. -/
theorem HasRealRootYSeedPattern.isSkewSymmetrizer {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (h : HasRealRootYSeedPattern B₀ d) : B₀.IsSkewSymmetrizer d := (h []).isSkewSymmetrizer

/-- Every pair `(B₀, d)` with a real-root `Y`-seed pattern has a sign-coherent tropical `Y`-seed
pattern. -/
theorem HasRealRootYSeedPattern.hasSignCoherentYSeedPattern {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (h : HasRealRootYSeedPattern B₀ d) : HasSignCoherentYSeedPattern B₀ :=
  hasSignCoherentYSeedPattern_iff.mpr fun w _ ↦ (h w).isSignCoherent

end RealRootYSeedPattern

/-! ### 3. Root-Reflection Update and Incident Companion Step -/

section RootReflectionStep

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Explicit Kac–Moody root-reflection update of `c`-vectors from a seed satisfying
`IsRealRootYSeedAt B₀ d w`: there exists a reflection `r ∈ W(A(B₀))` in the real root
`γ_k = (ySeedAtWord B₀ w).cMatrix k` such that `c_{w ++ [k]; k} = r(γ_k)` and, for `i ≠ k`,
`c_{w ++ [k]; i}` equals `r(γ_i)` when `0 < cVectorSign γ_k * B_w k i` and `γ_i` otherwise. -/
theorem exists_rootReflection_cMatrix_append_singleton_of_isRealRootYSeedAt
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {w : List I} (hw : IsRealRootYSeedAt B₀ d w) (k : I) :
    ∃ r ∈ cartanWeylGroup (cartanCounterpart B₀) (cartanCounterpart_apply_self B₀),
      (∀ β : I → ℤ, ∀ m : ℤ,
        cartanBilinForm (cartanCounterpart B₀) d ((ySeedAtWord B₀ w).cMatrix k) β = d k * m →
          r β = β - m • (ySeedAtWord B₀ w).cMatrix k) ∧
      (ySeedAtWord B₀ (w ++ [k])).cMatrix k = r ((ySeedAtWord B₀ w).cMatrix k) ∧
      ∀ i : I, i ≠ k →
        (ySeedAtWord B₀ (w ++ [k])).cMatrix i =
          if 0 < cVectorSign ((ySeedAtWord B₀ w).cMatrix k) * matrixAtWord B₀ w k i then
            r ((ySeedAtWord B₀ w).cMatrix i)
          else (ySeedAtWord B₀ w).cMatrix i := by
  have hB₀ : B₀.IsSkewSymmetrizer d := hw.isSkewSymmetrizer
  obtain ⟨g, hg, hgk⟩ := (isCartanRealRootOf_iff _ _ k _).mp (hw.isCartanRealRootOf k)
  let r := g * simpleRootReflection (cartanCounterpart B₀) (cartanCounterpart_apply_self B₀) k * g⁻¹
  have hr_mem : r ∈ cartanWeylGroup (cartanCounterpart B₀) (cartanCounterpart_apply_self B₀) :=
    (rootReflection_mem_cartanWeylGroup (cartanCounterpart B₀) (cartanCounterpart_apply_self B₀)
      hB₀.symmetrizes_cartanCounterpart (hB₀.pos k) hg hgk.symm
      (by rw [cartanBilinForm_zero_right, mul_zero] :
        cartanBilinForm (cartanCounterpart B₀) d ((ySeedAtWord B₀ w).cMatrix k) 0 = d k * 0)).1
  have hr_act : ∀ β : I → ℤ, ∀ m : ℤ,
      cartanBilinForm (cartanCounterpart B₀) d ((ySeedAtWord B₀ w).cMatrix k) β = d k * m →
        r β = β - m • (ySeedAtWord B₀ w).cMatrix k := fun β m hβ ↦
    (rootReflection_mem_cartanWeylGroup (cartanCounterpart B₀) (cartanCounterpart_apply_self B₀)
      hB₀.symmetrizes_cartanCounterpart (hB₀.pos k) hg hgk.symm hβ).2
  have hr_row : ∀ i : I, r ((ySeedAtWord B₀ w).cMatrix i) =
      (ySeedAtWord B₀ w).cMatrix i -
        canonicalYSeedCompanion B₀ w k i • (ySeedAtWord B₀ w).cMatrix k := fun i ↦
    hr_act _ _ (mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀ w k i).symm
  refine ⟨r, hr_mem, hr_act, ?_, ?_⟩
  · rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, cMatrixMutation_apply_same,
      hr_row k, hw.isQuasiCartanCompanion.diag k]
    ext p; simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · intro i hik
    rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, ySeedAtWord_exchange]
    split_ifs with hpos
    · rw [hr_row i, signCompatible_apply_of_pos hw.isSignCompatibleCompanion hik.symm hpos,
        ← cVectorSign_mul_eq_abs_of_pos hpos]
      ext p; rw [cMatrixMutation_apply_of_ne hik, posPart_eq_self.mpr hpos.le]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    · ext p
      rw [cMatrixMutation_apply_of_ne hik, posPart_eq_zero.mpr (not_lt.mp hpos), zero_mul, add_zero]

/-- Mutating a seed satisfying `IsRealRootYSeedAt B₀ d w` in any direction `k` preserves Weyl-orbit
real-root membership `IsCartanRealRootOf` for every index `i`. -/
theorem isCartanRealRootOf_append_singleton_of_isRealRootYSeedAt
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {w : List I} (hw : IsRealRootYSeedAt B₀ d w) (k i : I) :
    IsCartanRealRootOf (cartanCounterpart B₀) (cartanCounterpart_apply_self B₀) i
      ((ySeedAtWord B₀ (w ++ [k])).cMatrix i) := by
  obtain ⟨r, hr_mem, -, hrk, hri⟩ :=
    exists_rootReflection_cMatrix_append_singleton_of_isRealRootYSeedAt hw k
  by_cases hik : i = k
  · subst hik; rw [hrk]; exact (hw.isCartanRealRootOf i).weylGroup_apply hr_mem
  · rw [hri i hik]; split_ifs
    · exact (hw.isCartanRealRootOf i).weylGroup_apply hr_mem
    · exact hw.isCartanRealRootOf i

/-- Mutating a seed satisfying `IsRealRootYSeedAt B₀ d w` in any direction `k` yields a
sign-coherent tropical `Y`-seed via Kac's real-root sign-coherence theorem. -/
theorem isSignCoherent_append_singleton_of_isRealRootYSeedAt
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {w : List I} (hw : IsRealRootYSeedAt B₀ d w) (k : I) :
    (ySeedAtWord B₀ (w ++ [k])).IsSignCoherent := by
  have hB₀ : B₀.IsSkewSymmetrizer d := hw.isSkewSymmetrizer
  rw [TropicalYSeed.isSignCoherent_iff]; intro i; rw [isSignCoherentVec_iff]
  exact nonneg_or_nonpos_of_isCartanRealRoot (cartanCounterpart_apply_self B₀)
    (fun _ _ hij ↦ cartanCounterpart_nonpos_of_ne B₀ hij)
    (fun _ _ ↦ hB₀.cartanCounterpart_eq_zero_iff)
    ⟨i, isCartanRealRootOf_append_singleton_of_isRealRootYSeedAt hw k i⟩

/-- Mutating a seed satisfying `IsRealRootYSeedAt B₀ d w` in any direction `k` preserves the
diagonal value `canonicalYSeedCompanion B₀ (w ++ [k]) i i = 2` for every `i`. -/
theorem canonicalYSeedCompanion_diag_append_singleton_of_isRealRootYSeedAt
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {w : List I} (hw : IsRealRootYSeedAt B₀ d w) (k i : I) :
    canonicalYSeedCompanion B₀ (w ++ [k]) i i = 2 := by
  have hB₀ : B₀.IsSkewSymmetrizer d := hw.isSkewSymmetrizer
  have hpair := mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀ (w ++ [k]) i i
  rw [cartanBilinForm_self_of_isCartanRealRootOf (cartanCounterpart B₀)
    (cartanCounterpart_apply_self B₀) hB₀.symmetrizes_cartanCounterpart
    (isCartanRealRootOf_append_singleton_of_isRealRootYSeedAt hw k i), mul_comm 2 (d i)] at hpair
  exact mul_left_cancel₀ (hB₀.pos i).ne' hpair

private theorem canonicalYSeedCompanion_append_singleton_row_of_ne
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {w : List I} (hw : IsRealRootYSeedAt B₀ d w)
    {k j : I} (hkj : k ≠ j) :
    |canonicalYSeedCompanion B₀ (w ++ [k]) k j| = |matrixAtWord B₀ (w ++ [k]) k j| ∧
      canonicalYSeedCompanion B₀ (w ++ [k]) k j =
        if cVectorSign ((ySeedAtWord B₀ (w ++ [k])).cMatrix k) =
            cVectorSign ((ySeedAtWord B₀ (w ++ [k])).cMatrix j) then
          -|matrixAtWord B₀ (w ++ [k]) k j|
        else
          -cVectorSign ((ySeedAtWord B₀ (w ++ [k])).cMatrix k) *
            matrixAtWord B₀ (w ++ [k]) k j := by
  have hB₀ : B₀.IsSkewSymmetrizer d := hw.isSkewSymmetrizer
  obtain ⟨r, hr_mem, -, hrk, hri⟩ :=
    exists_rootReflection_cMatrix_append_singleton_of_isRealRootYSeedAt hw k
  have hB'_kj : matrixAtWord B₀ (w ++ [k]) k j = -matrixAtWord B₀ w k j := by
    rw [matrixAtWord_append, matrixAtWord_singleton, squareMatrixMutation_apply_row]
  have habs_B' : |matrixAtWord B₀ (w ++ [k]) k j| = |matrixAtWord B₀ w k j| := by
    rw [hB'_kj, abs_neg]
  have hC'_k : (ySeedAtWord B₀ (w ++ [k])).cMatrix k = -(ySeedAtWord B₀ w).cMatrix k := by
    rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, cMatrixMutation_apply_same]
  have hsign_k : cVectorSign ((ySeedAtWord B₀ (w ++ [k])).cMatrix k) =
      -cVectorSign ((ySeedAtWord B₀ w).cMatrix k) := by
    rw [hC'_k]
    exact cVectorSign_neg_of_isSignCoherentVec (ySeedAtWord_cMatrix_ne_zero B₀ w k)
      (hw.isSignCoherent k)
  have hprod_eq : cVectorSign ((ySeedAtWord B₀ (w ++ [k])).cMatrix k) *
      matrixAtWord B₀ (w ++ [k]) k j =
        cVectorSign ((ySeedAtWord B₀ w).cMatrix k) * matrixAtWord B₀ w k j := by
    rw [hsign_k, hB'_kj, neg_mul_neg]
  by_cases hpos : 0 < cVectorSign ((ySeedAtWord B₀ w).cMatrix k) * matrixAtWord B₀ w k j
  · have hC'_j : (ySeedAtWord B₀ (w ++ [k])).cMatrix j = r ((ySeedAtWord B₀ w).cMatrix j) := by
      rw [hri j hkj.symm]; simp only [hpos, ↓reduceIte]
    have hA'_eq : canonicalYSeedCompanion B₀ (w ++ [k]) k j = canonicalYSeedCompanion B₀ w k j := by
      apply mul_left_cancel₀ (hB₀.pos k).ne'
      rw [mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀, hrk, hC'_j,
        cartanBilinForm_weylGroup (cartanCounterpart B₀) (cartanCounterpart_apply_self B₀)
          hB₀.symmetrizes_cartanCounterpart hr_mem,
        ← mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀]
    rw [hA'_eq, signCompatible_apply_of_pos hw.isSignCompatibleCompanion hkj hpos, habs_B']
    refine ⟨by rw [abs_neg, abs_abs], ?_⟩
    split_ifs <;> [rfl; rw [neg_mul, hprod_eq, cVectorSign_mul_eq_abs_of_pos hpos]]
  · have hle := not_lt.mp hpos
    have hC'_j : (ySeedAtWord B₀ (w ++ [k])).cMatrix j = (ySeedAtWord B₀ w).cMatrix j := by
      rw [hri j hkj.symm]; simp only [hpos, ↓reduceIte]
    have hA'_eq :
        canonicalYSeedCompanion B₀ (w ++ [k]) k j = -canonicalYSeedCompanion B₀ w k j := by
      apply mul_left_cancel₀ (hB₀.pos k).ne'
      rw [mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀, hC'_k, hC'_j,
        cartanBilinForm_neg_left, ← mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀, mul_neg]
    refine ⟨by rw [hA'_eq, abs_neg, habs_B', hw.isQuasiCartanCompanion.abs_offDiag k j hkj], ?_⟩
    rw [hA'_eq, habs_B', hw.isSignCompatibleCompanion k j hkj]
    split_ifs with h1 h2 h2
    · exfalso; rw [hC'_j, hsign_k] at h2
      exact ((cVectorSign_eq_neg_iff_ne _ _).mp (by omega)) h1
    · rw [neg_mul, hprod_eq, cVectorSign_mul_eq_neg_abs_of_nonpos hle]
    · rw [neg_mul, cVectorSign_mul_eq_neg_abs_of_nonpos hle, neg_neg]
    · exfalso; rw [hC'_j, hsign_k] at h2
      exact h2 (by have := (cVectorSign_eq_neg_iff_ne _ _).mpr h1; omega)

/-- For every `i ≠ j` with `i = k ∨ j = k`, mutating a seed satisfying `IsRealRootYSeedAt B₀ d w`
at `k` preserves the off-diagonal magnitude identity between `canonicalYSeedCompanion` and
`matrixAtWord`. -/
theorem abs_canonicalYSeedCompanion_append_singleton_of_mem
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {w : List I} (hw : IsRealRootYSeedAt B₀ d w)
    {k i j : I} (hij : i ≠ j) (hmem : i = k ∨ j = k) :
    |canonicalYSeedCompanion B₀ (w ++ [k]) i j| = |matrixAtWord B₀ (w ++ [k]) i j| := by
  have hB₀ : B₀.IsSkewSymmetrizer d := hw.isSkewSymmetrizer
  rcases hmem with rfl | rfl
  · exact (canonicalYSeedCompanion_append_singleton_row_of_ne hw hij).1
  · have hrow := (canonicalYSeedCompanion_append_singleton_row_of_ne hw hij.symm).1
    have hsymA := congrArg abs (symmetrizes_canonicalYSeedCompanion hB₀ (w ++ [j]) i j)
    have hsymB := congrArg abs ((hB₀.matrixAtWord (w ++ [j])).mul_apply i j)
    rw [abs_mul, abs_mul, abs_of_pos (hB₀.pos i), abs_of_pos (hB₀.pos j), hrow] at hsymA
    rw [abs_mul, abs_neg, abs_mul, abs_of_pos (hB₀.pos i), abs_of_pos (hB₀.pos j)] at hsymB
    exact mul_left_cancel₀ (hB₀.pos i).ne' (hsymA.trans hsymB.symm)

/-- For every `i ≠ j` with `i = k ∨ j = k`, mutating a seed satisfying `IsRealRootYSeedAt B₀ d w`
at `k` preserves the sign-compatibility identity at `(i, j)`. -/
theorem signCompatible_append_singleton_of_mem
    {B₀ : Matrix I I ℤ} {d : I → ℤ} {w : List I} (hw : IsRealRootYSeedAt B₀ d w)
    {k i j : I} (hij : i ≠ j) (hmem : i = k ∨ j = k) :
    canonicalYSeedCompanion B₀ (w ++ [k]) i j =
      if cVectorSign ((ySeedAtWord B₀ (w ++ [k])).cMatrix i) =
          cVectorSign ((ySeedAtWord B₀ (w ++ [k])).cMatrix j) then
        -|matrixAtWord B₀ (w ++ [k]) i j|
      else
        -cVectorSign ((ySeedAtWord B₀ (w ++ [k])).cMatrix i) * matrixAtWord B₀ (w ++ [k]) i j := by
  have hB₀ : B₀.IsSkewSymmetrizer d := hw.isSkewSymmetrizer
  rcases hmem with rfl | rfl
  · exact (canonicalYSeedCompanion_append_singleton_row_of_ne hw hij).2
  · have hrow := (canonicalYSeedCompanion_append_singleton_row_of_ne hw hij.symm).2
    have hB' := hB₀.matrixAtWord (w ++ [j])
    apply mul_left_cancel₀ (hB₀.pos i).ne'
    rw [symmetrizes_canonicalYSeedCompanion hB₀ (w ++ [j]) i j, hrow]
    split_ifs with h1 h2 h2
    · have hsymB := congrArg abs (hB'.mul_apply i j)
      rw [abs_mul, abs_neg, abs_mul, abs_of_pos (hB₀.pos i), abs_of_pos (hB₀.pos j)] at hsymB
      linear_combination hsymB
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [(cVectorSign_eq_neg_iff_ne _ _).mpr h1]
      linear_combination cVectorSign ((ySeedAtWord B₀ (w ++ [j])).cMatrix i) * hB'.mul_apply j i

end RootReflectionStep

/-! ### 4. Source-Adapted Acyclic Real-Root Sequences -/

section SourceAdapted

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A mutation word `w : List I` is *source-adapted* for `B₀` if it is obtained from `[]` by
successively appending directions `k` that are either diagram sources with positive `cVectorSign`
or diagram sinks with negative `cVectorSign`. -/
inductive IsSourceAdaptedWord (B₀ : Matrix I I ℤ) : List I → Prop where
  /-- The empty word is source-adapted. -/
  | nil : IsSourceAdaptedWord B₀ []
  /-- Appending `k` to a source-adapted word `u` when `k` is a positive-sign source or a
  negative-sign sink of `matrixAtWord B₀ u`. -/
  | append_singleton {u : List I} {k : I} :
      IsSourceAdaptedWord B₀ u →
      ((cVectorSign ((ySeedAtWord B₀ u).cMatrix k) = 1 ∧ IsDiagramSource (matrixAtWord B₀ u) k) ∨
        (cVectorSign ((ySeedAtWord B₀ u).cMatrix k) = -1 ∧ IsDiagramSink (matrixAtWord B₀ u) k)) →
      IsSourceAdaptedWord B₀ (u ++ [k])

@[simp] theorem isSourceAdaptedWord_nil (B₀ : Matrix I I ℤ) : IsSourceAdaptedWord B₀ [] := .nil

/-- The Weyl group element `g_w ∈ W(A(B₀))` obtained by multiplying the simple root reflections of
`cartanCounterpart B₀` from left to right along `w`. -/
noncomputable def sourceAdaptedWeylElem (B₀ : Matrix I I ℤ) (w : List I) :
    (I → ℤ) ≃ₗ[ℤ] (I → ℤ) :=
  w.foldl
    (fun g k ↦ g * simpleRootReflection (cartanCounterpart B₀) (cartanCounterpart_apply_self B₀) k)
    1

theorem sourceAdaptedWeylElem_def (B₀ : Matrix I I ℤ) (w : List I) :
    sourceAdaptedWeylElem B₀ w = w.foldl (fun g k ↦
      g * simpleRootReflection (cartanCounterpart B₀) (cartanCounterpart_apply_self B₀) k) 1 := rfl

@[simp, grind =]
theorem sourceAdaptedWeylElem_nil (B₀ : Matrix I I ℤ) : sourceAdaptedWeylElem B₀ [] = 1 := rfl

@[simp, grind =]
theorem sourceAdaptedWeylElem_append_singleton (B₀ : Matrix I I ℤ) (w : List I) (k : I) :
    sourceAdaptedWeylElem B₀ (w ++ [k]) =
      sourceAdaptedWeylElem B₀ w *
        simpleRootReflection (cartanCounterpart B₀) (cartanCounterpart_apply_self B₀) k := by
  rw [sourceAdaptedWeylElem_def, List.foldl_append, List.foldl_cons, List.foldl_nil,
    ← sourceAdaptedWeylElem_def]

/-- For every word `w`, `sourceAdaptedWeylElem B₀ w` belongs to the Cartan Weyl group of
`cartanCounterpart B₀`. -/
theorem sourceAdaptedWeylElem_mem_cartanWeylGroup (B₀ : Matrix I I ℤ) (w : List I) :
    sourceAdaptedWeylElem B₀ w ∈
      cartanWeylGroup (cartanCounterpart B₀) (cartanCounterpart_apply_self B₀) := by
  induction w using List.reverseRecOn with
  | nil => exact one_mem _
  | append_singleton u k ih =>
    rw [sourceAdaptedWeylElem_append_singleton]
    exact mul_mem ih (simpleRootReflection_mem_cartanWeylGroup _ _ k)

/-- Along any source-adapted word `w`, the Cartan counterpart of `matrixAtWord B₀ w` equals
`cartanCounterpart B₀`. -/
theorem IsSourceAdaptedWord.cartanCounterpart_matrixAtWord {B₀ : Matrix I I ℤ} {w : List I}
    (hw : IsSourceAdaptedWord B₀ w) :
    cartanCounterpart (matrixAtWord B₀ w) = cartanCounterpart B₀ := by
  induction hw with
  | nil => rfl
  | append_singleton _ hstep ih =>
    rw [matrixAtWord_append, matrixAtWord_singleton, squareMatrixMutation_def]
    rcases hstep with ⟨_, hsrc⟩ | ⟨_, hsnk⟩
    · rw [cartanCounterpart_matrixMutation_of_isDiagramSource hsrc, ih]
    · rw [cartanCounterpart_matrixMutation_of_isDiagramSink hsnk, ih]

/-- Source-adapted mutation words preserve diagram acyclicity of `B₀`. -/
theorem IsSourceAdaptedWord.isAcyclicDiagram {B₀ : Matrix I I ℤ} {w : List I}
    (hw : IsSourceAdaptedWord B₀ w) (hacyc : IsAcyclicDiagram B₀) :
    IsAcyclicDiagram (matrixAtWord B₀ w) := by
  induction hw with
  | nil => exact hacyc
  | append_singleton _ hstep ih =>
    rw [matrixAtWord_append, matrixAtWord_singleton, squareMatrixMutation_def]
    rcases hstep with ⟨_, hsrc⟩ | ⟨_, hsnk⟩
    · exact isAcyclicDiagram_matrixMutation_of_isDiagramSource hsrc ih
    · exact isAcyclicDiagram_matrixMutation_of_isDiagramSink hsnk ih

/-- Along any source-adapted word `w`, the `i`-th `c`-vector of `ySeedAtWord B₀ w` equals the image
`sourceAdaptedWeylElem B₀ w (Pi.single i 1)` of the `i`-th simple root. -/
theorem IsSourceAdaptedWord.cMatrix_eq_sourceAdaptedWeylElem {B₀ : Matrix I I ℤ} {w : List I}
    (hw : IsSourceAdaptedWord B₀ w) (i : I) :
    (ySeedAtWord B₀ w).cMatrix i = sourceAdaptedWeylElem B₀ w (Pi.single i 1) := by
  induction hw generalizing i with
  | nil =>
    rw [ySeedAtWord_nil, initialYSeed_cMatrix, one_row_eq_single, sourceAdaptedWeylElem_nil]; rfl
  | @append_singleton u k hu hstep ih =>
    by_cases hik : i = k
    · subst hik
      rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, cMatrixMutation_apply_same,
        ih i, sourceAdaptedWeylElem_append_singleton, mul_apply_eq_comp,
        simpleRootReflection_single_self, map_neg]
    · have hpos_abs :
          (cVectorSign ((ySeedAtWord B₀ u).cMatrix k) * matrixAtWord B₀ u k i)⁺ =
            |matrixAtWord B₀ u k i| := by
        rcases hstep with ⟨hsign, hsrc⟩ | ⟨hsign, hsnk⟩
        · have hge : 0 ≤ matrixAtWord B₀ u k i := ((isDiagramSource_iff _ _).mp hsrc).2 i
          rw [hsign, one_mul, posPart_eq_self.mpr hge, abs_of_nonneg hge]
        · have hle : matrixAtWord B₀ u k i ≤ 0 := ((isDiagramSink_iff _ _).mp hsnk).2 i
          rw [hsign, neg_one_mul, posPart_eq_self.mpr (neg_nonneg.mpr hle), abs_of_nonpos hle]
      have habs_cartan : |matrixAtWord B₀ u k i| = -cartanCounterpart B₀ k i := by
        rw [← hu.cartanCounterpart_matrixAtWord,
          cartanCounterpart_apply_of_ne (matrixAtWord B₀ u) (Ne.symm hik), neg_neg]
      have hrow : (ySeedAtWord B₀ (u ++ [k])).cMatrix i =
          (ySeedAtWord B₀ u).cMatrix i -
            cartanCounterpart B₀ k i • (ySeedAtWord B₀ u).cMatrix k := by
        ext p
        rw [ySeedAtWord_append_singleton, TropicalYSeed.mutate_cMatrix, ySeedAtWord_exchange,
          cMatrixMutation_apply_of_ne hik, hpos_abs, habs_cartan]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hrow, ih i, ih k, ← map_smul, ← map_sub, sourceAdaptedWeylElem_append_singleton,
        mul_apply_eq_comp, simpleRootReflection_single]

/-- Along any source-adapted word `w`, every `i`-th `c`-vector of `ySeedAtWord B₀ w` belongs to the
Weyl orbit `IsCartanRealRootOf` of the `i`-th simple root. -/
theorem IsSourceAdaptedWord.isCartanRealRootOf {B₀ : Matrix I I ℤ} {w : List I}
    (hw : IsSourceAdaptedWord B₀ w) (i : I) :
    IsCartanRealRootOf (cartanCounterpart B₀) (cartanCounterpart_apply_self B₀) i
      ((ySeedAtWord B₀ w).cMatrix i) :=
  (isCartanRealRootOf_iff _ _ _ _).mpr ⟨sourceAdaptedWeylElem B₀ w,
    sourceAdaptedWeylElem_mem_cartanWeylGroup B₀ w, (hw.cMatrix_eq_sourceAdaptedWeylElem i).symm⟩

/-- For any `d`-skew-symmetrizable matrix `B₀` and source-adapted word `w`, `ySeedAtWord B₀ w` is
sign-coherent. -/
theorem IsSourceAdaptedWord.isSignCoherent {B₀ : Matrix I I ℤ} {d : I → ℤ} {w : List I}
    (hw : IsSourceAdaptedWord B₀ w) (hB₀ : B₀.IsSkewSymmetrizer d) :
    (ySeedAtWord B₀ w).IsSignCoherent := by
  rw [TropicalYSeed.isSignCoherent_iff]; intro i; rw [isSignCoherentVec_iff]
  exact nonneg_or_nonpos_of_isCartanRealRoot (cartanCounterpart_apply_self B₀)
    (fun _ _ hij ↦ cartanCounterpart_nonpos_of_ne B₀ hij)
    (fun _ _ ↦ hB₀.cartanCounterpart_eq_zero_iff) ⟨i, hw.isCartanRealRootOf i⟩

/-- For any `d`-skew-symmetrizable matrix `B₀`, every source-adapted word `w` is a sign-coherent
step sequence for the principal extended matrix of `B₀`. -/
theorem IsSourceAdaptedWord.isSignCoherentStepSeq {B₀ : Matrix I I ℤ} {d : I → ℤ} {w : List I}
    (hw : IsSourceAdaptedWord B₀ w) (hB₀ : B₀.IsSkewSymmetrizer d) :
    IsSignCoherentStepSeq B₀ w := by
  induction hw with
  | nil => exact isSignCoherentStepSeq_nil B₀
  | @append_singleton u k hu _ ih =>
    rw [isSignCoherentStepSeq_append_singleton]
    refine ⟨ih, isGreenDirection_or_isRedDirection_iff.mpr ?_⟩
    rw [framedCMatrix_principalExtendedAtWord_eq_cMatrix_of_isSignCoherentStepSeq ih]
    exact hu.isSignCoherent hB₀ k

/-- For any `d`-skew-symmetrizable matrix `B₀` and source-adapted word `w`, the principal framed
`c`-matrix equals `(ySeedAtWord B₀ w).cMatrix`. -/
theorem IsSourceAdaptedWord.framedCMatrix_eq_cMatrix {B₀ : Matrix I I ℤ} {d : I → ℤ} {w : List I}
    (hw : IsSourceAdaptedWord B₀ w) (hB₀ : B₀.IsSkewSymmetrizer d) :
    framedCMatrix (principalExtendedAtWord B₀ w) = (ySeedAtWord B₀ w).cMatrix :=
  framedCMatrix_principalExtendedAtWord_eq_cMatrix_of_isSignCoherentStepSeq
    (hw.isSignCoherentStepSeq hB₀)

/-- For any `d`-skew-symmetrizable matrix `B₀` and source-adapted word `w`, the canonical integer
companion `canonicalYSeedCompanion B₀ w` equals `cartanCounterpart B₀`. -/
theorem IsSourceAdaptedWord.canonicalYSeedCompanion_eq {B₀ : Matrix I I ℤ} {d : I → ℤ} {w : List I}
    (hw : IsSourceAdaptedWord B₀ w) (hB₀ : B₀.IsSkewSymmetrizer d) :
    canonicalYSeedCompanion B₀ w = cartanCounterpart B₀ := by
  ext i j; apply mul_left_cancel₀ (hB₀.pos i).ne'
  rw [mul_canonicalYSeedCompanion_eq_cartanBilinForm hB₀, hw.cMatrix_eq_sourceAdaptedWeylElem i,
    hw.cMatrix_eq_sourceAdaptedWeylElem j,
    cartanBilinForm_weylGroup (cartanCounterpart B₀) (cartanCounterpart_apply_self B₀)
      hB₀.symmetrizes_cartanCounterpart (sourceAdaptedWeylElem_mem_cartanWeylGroup B₀ w),
    cartanBilinForm_single_single, one_mul, mul_one]

/-- For any acyclic `d`-skew-symmetrizable matrix `B₀` and source-adapted word `w`,
`canonicalYSeedCompanion B₀ w` is an admissible quasi-Cartan companion of
`(matrixAtWord B₀ w, d)`. -/
theorem IsSourceAdaptedWord.isAdmissibleQuasiCartanCompanion {B₀ : Matrix I I ℤ} {d : I → ℤ}
    {w : List I} (hw : IsSourceAdaptedWord B₀ w) (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) :
    IsAdmissibleQuasiCartanCompanion (matrixAtWord B₀ w) (canonicalYSeedCompanion B₀ w) d := by
  rw [hw.canonicalYSeedCompanion_eq hB₀, ← hw.cartanCounterpart_matrixAtWord]
  exact isAdmissibleQuasiCartanCompanion_cartanCounterpart (hB₀.matrixAtWord w)
    (hw.isAcyclicDiagram hacyc)

end SourceAdapted

/-! ### 5. Unconditional Rank-At-Most-Two Real-Root Theorem and Witnesses -/

section RankAtMostTwo

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Unconditional rank-$\le 2$ real-root theorem**: when `Fintype.card I ≤ 2`, every
`d`-skew-symmetrizable integer matrix `B₀` has a real-root `Y`-seed pattern. -/
theorem hasRealRootYSeedPattern_of_card_le_two (hcard : Fintype.card I ≤ 2)
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) :
    HasRealRootYSeedPattern B₀ d := by
  intro w; induction w using List.reverseRecOn with
  | nil => exact isRealRootYSeedAt_nil hB₀
  | append_singleton u k ih =>
    have hmem : ∀ {i j : I}, i ≠ j → i = k ∨ j = k := by
      intro i j hij; by_contra hnot; push Not at hnot
      have hcard3 : ({i, j, k} : Finset I).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hij, hnot.1]),
          Finset.card_insert_of_notMem (by simp [hnot.2]), Finset.card_singleton]
      have hle := Finset.card_le_univ ({i, j, k} : Finset I); omega
    exact
      { isCartanRealRootOf := fun i ↦
          isCartanRealRootOf_append_singleton_of_isRealRootYSeedAt ih k i
        isSignCoherent := isSignCoherent_append_singleton_of_isRealRootYSeedAt ih k
        isQuasiCartanCompanion :=
          { isSkewSymmetrizer := hB₀.matrixAtWord (u ++ [k])
            symmetrizes := symmetrizes_canonicalYSeedCompanion hB₀ (u ++ [k])
            diag := fun i ↦
              canonicalYSeedCompanion_diag_append_singleton_of_isRealRootYSeedAt ih k i
            abs_offDiag := fun i j hij ↦
              abs_canonicalYSeedCompanion_append_singleton_of_mem ih hij (hmem hij) }
        isSignCompatibleCompanion := fun i j hij ↦
          signCompatible_append_singleton_of_mem ih hij (hmem hij) }

/-- **Unconditional rank-$\le 2$ sign-coherence theorem**: when `Fintype.card I ≤ 2`, every
`d`-skew-symmetrizable integer matrix `B₀` has a sign-coherent tropical `Y`-seed pattern. -/
theorem hasSignCoherentYSeedPattern_of_card_le_two (hcard : Fintype.card I ≤ 2)
    {B₀ : Matrix I I ℤ} {d : I → ℤ} (hB₀ : B₀.IsSkewSymmetrizer d) :
    HasSignCoherentYSeedPattern B₀ :=
  (hasRealRootYSeedPattern_of_card_le_two hcard hB₀).hasSignCoherentYSeedPattern

/-- When `Fintype.card I ≤ 2`, for every `d`-skew-symmetrizable matrix `B₀` and every word `w`,
`canonicalYSeedCompanion B₀ w` is an admissible quasi-Cartan companion of
`(matrixAtWord B₀ w, d)`. -/
theorem isAdmissibleQuasiCartanCompanion_canonicalYSeedCompanion_of_card_le_two
    (hcard : Fintype.card I ≤ 2) {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (w : List I) :
    IsAdmissibleQuasiCartanCompanion (matrixAtWord B₀ w) (canonicalYSeedCompanion B₀ w) d :=
  isAdmissibleQuasiCartanCompanion_of_card_le_two hcard
    (hasRealRootYSeedPattern_of_card_le_two hcard hB₀ w).isQuasiCartanCompanion

end RankAtMostTwo

section Witnesses

private def b2RealRootWitnessMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -2 else 0

/-- Nontrivial positive witness on `Fin 2` (type $B_2$): a nonzero skew-symmetrizable matrix `B₀`
with `HasRealRootYSeedPattern B₀ d` and a length-`2` source-adapted word `[0, 1]` producing the
nonsimple positive real root `(1, 2)`. -/
theorem exists_nontrivial_hasRealRootYSeedPattern :
    ∃ (B₀ : Matrix (Fin 2) (Fin 2) ℤ) (d : Fin 2 → ℤ),
      B₀ ≠ 0 ∧ B₀.IsSkewSymmetrizer d ∧ HasRealRootYSeedPattern B₀ d ∧
        IsSourceAdaptedWord B₀ [0, 1] ∧
        (ySeedAtWord B₀ [0, 1]).cMatrix 0 0 = 1 ∧
        (ySeedAtWord B₀ [0, 1]).cMatrix 0 1 = 2 := by
  have hB₀ : b2RealRootWitnessMatrix.IsSkewSymmetrizer ![2, 1] := ⟨by decide, by decide⟩
  have hne : b2RealRootWitnessMatrix ≠ 0 := fun h ↦ by
    have h01 : b2RealRootWitnessMatrix 0 1 = 0 := by rw [h]; rfl
    simp [b2RealRootWitnessMatrix] at h01
  have hsrc0 : IsDiagramSource b2RealRootWitnessMatrix 0 := ⟨by decide, by decide⟩
  have hw0 : IsSourceAdaptedWord b2RealRootWitnessMatrix [0] :=
    IsSourceAdaptedWord.nil.append_singleton (Or.inl ⟨cVectorSign_one_row 0, hsrc0⟩)
  have hsrc1 : IsDiagramSource (matrixAtWord b2RealRootWitnessMatrix [0]) 1 := by
    rw [isDiagramSource_iff]; refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      (fin_cases i <;>
        simp [matrixAtWord_def, squareMatrixMutation_def, matrixMutation_apply,
          b2RealRootWitnessMatrix])
  have hC0_1 : (ySeedAtWord b2RealRootWitnessMatrix [0]).cMatrix 1 0 = 1 := by
    rw [hw0.cMatrix_eq_sourceAdaptedWeylElem 1]
    simp [sourceAdaptedWeylElem_def, b2RealRootWitnessMatrix]
  have hw01 : IsSourceAdaptedWord b2RealRootWitnessMatrix [0, 1] :=
    hw0.append_singleton (Or.inl ⟨cVectorSign_eq_one_iff.mpr ⟨0, by omega⟩, hsrc1⟩)
  refine ⟨b2RealRootWitnessMatrix, ![2, 1], hne, hB₀,
    hasRealRootYSeedPattern_of_card_le_two (by decide) hB₀, hw01, ?_, ?_⟩ <;>
  · rw [hw01.cMatrix_eq_sourceAdaptedWeylElem 0]
    simp [sourceAdaptedWeylElem_def, mul_apply_eq_comp, simpleRootReflection_single,
      b2RealRootWitnessMatrix]

/-- Nontrivial negative witness on `Fin 2`: a zero-diagonal integer matrix `B₀` failing
`HasRealRootYSeedPattern B₀ d` (and `IsRealRootYSeedAt B₀ d []`) for every `d : Fin 2 → ℤ`. -/
theorem exists_nontrivial_not_hasRealRootYSeedPattern :
    ∃ B₀ : Matrix (Fin 2) (Fin 2) ℤ,
      (∀ i : Fin 2, B₀ i i = 0) ∧
      (∀ d : Fin 2 → ℤ, ¬ IsRealRootYSeedAt B₀ d []) ∧
      ∀ d : Fin 2 → ℤ, ¬ HasRealRootYSeedPattern B₀ d := by
  obtain ⟨B₀, hdiag, hnot_skew, hnot_coh⟩ := exists_not_hasSignCoherentYSeedPattern (I := Fin 2)
  exact ⟨B₀, hdiag, fun d hd ↦ hnot_skew d hd.isSkewSymmetrizer,
    fun d hd ↦ hnot_coh hd.hasSignCoherentYSeedPattern⟩

/-- Nontrivial separation witness on `Fin 2`: a quasi-Cartan companion of type $B_2$ that fails
`IsSignCompatibleCompanion` at the initial `c`-matrix `1`. -/
theorem exists_nontrivial_not_isSignCompatibleCompanion :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℤ) (d : Fin 2 → ℤ),
      IsQuasiCartanCompanion B A d ∧ ¬ IsSignCompatibleCompanion A B 1 := by
  have hB : b2RealRootWitnessMatrix.IsSkewSymmetrizer ![2, 1] := ⟨by decide, by decide⟩
  let A := companionSignFlip (cartanCounterpart b2RealRootWitnessMatrix) 0
  refine ⟨A, b2RealRootWitnessMatrix, ![2, 1],
    (isQuasiCartanCompanion_cartanCounterpart hB).companionSignFlip 0, fun hcomp ↦ ?_⟩
  have h01 := hcomp 0 1 (by decide)
  rw [cVectorSign_one_row 0, cVectorSign_one_row 1] at h01; simp [A, b2RealRootWitnessMatrix] at h01

/-- Nontrivial negative witness on `Fin 2`: mutating the type-$B_2$ matrix initially at its sink
`1` (where `cVectorSign` is `+1`) is not a source-adapted word. -/
theorem exists_nontrivial_not_isSourceAdaptedWord :
    ∃ B₀ : Matrix (Fin 2) (Fin 2) ℤ,
      B₀.IsSkewSymmetrizer ![2, 1] ∧ ¬ IsSourceAdaptedWord B₀ [1] := by
  have hB : b2RealRootWitnessMatrix.IsSkewSymmetrizer ![2, 1] := ⟨by decide, by decide⟩
  refine ⟨b2RealRootWitnessMatrix, hB, fun hw ↦ ?_⟩
  generalize hw_eq : ([1] : List (Fin 2)) = w at hw
  cases hw with
  | nil => simp at hw_eq
  | @append_singleton u k _ hstep =>
    have hu : u = [] := by rcases u with _ | ⟨_, _ | _⟩ <;> simp at hw_eq ⊢
    subst hu
    have hk : k = 1 := by simpa using hw_eq.symm
    subst hk
    rcases hstep with ⟨_, hsrc⟩ | ⟨hsign, _⟩
    · have h01 := ((isDiagramSource_iff _ _).mp hsrc).1 0
      simp [b2RealRootWitnessMatrix] at h01
    · rw [ySeedAtWord_nil, initialYSeed_cMatrix, cVectorSign_one_row 1] at hsign; omega

end Witnesses

end TauCeti
