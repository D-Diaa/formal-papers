module

public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.MvPowerSeries.Rename

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formal-Torus Pullback and Invariant Derivations Along Unitary Doubling Embeddings

Explicit formal-torus coordinate pullback, cocharacter saturation, and invariant Serre-Tate
differential operator intertwining along the unitary doubling PEL Shimura embedding
`Sh(GU(r, s)) × Sh(GU(s, r)) ↪ Sh(GU(r + s, r + s))`, following B. Moonen (*Compos. Math.* 114,
1998, Section 4; *J. Algebraic Geom.* 7, 1998, Theorems 3.7 and 4.3), R. Noot (*J. Algebraic
Geom.* 5, 1996), and E. Eischen, M. Harris, J.-S. Li, and C. Skinner (*Forum Math. Pi* 8, e9,
2020, Section 3.2).

## Main definitions and results

* `DoublingRankPair`, `IsCanonicalRank`, `doublingIndexEquiv`, `doublingHermitianDiag`:
  canonical rank bounds (`16 ≤ (r + s) ^ 2`) and neutral Hermitian signature matrix.
* `doublingCocharIncl`, `doublingCharPullback`, `offDiagProj`, `IsDoublingSaturated`: split
  cocharacter/character exact sequence and `ℤ`-sublattice saturation.
* `diagTorusPullback`, `diagTorusSection`, `torusMulLaw`, `torusInvariantDeriv`,
  `iteratedTorusDeriv`, `mahlerOriginJet`, `torusCharSeries`, `DoublingJetTerm`: formal torus
  `MvPowerSeries` pullback, prime kernel, tangential derivation intertwining, normal jet
  extraction, character eigenvalues, and `(2, 2)` sharpness counterexamples.
-/

@[expose] public section

namespace AlgebraicGeometry.ShimuraVarieties.DiagonalPullbackTorus

/-! ### 1. Unitary Doubling PEL Index Decomposition, Rank Bounds, and Signature Matrix -/

/-- Arithmetic signature record `(r, s, δ)` for a unitary PEL doubling datum pairing `GU(r, s)`
and `GU(s, r)` inside `GU(r + s, r + s)` with skew-Hermitian discriminant scale `δ ∈ ℤ`. -/
structure DoublingRankPair where
  /-- Positive signature parameter `r` of the first unitary factor `GU(r, s)`. -/
  posRank : ℕ
  /-- Negative signature parameter `s` of `GU(r, s)` and positive parameter of `GU(s, r)`. -/
  negRank : ℕ
  /-- Positive arithmetic polarization discriminant scale `δ ∈ ℤ`. -/
  discScale : ℤ

/-- Extensionality for `DoublingRankPair` across all three arithmetic fields. -/
@[scoped ext] theorem doublingRankPair_ext {P Q : DoublingRankPair}
    (hpos : DoublingRankPair.posRank P = DoublingRankPair.posRank Q)
    (hneg : DoublingRankPair.negRank P = DoublingRankPair.negRank Q)
    (hdisc : DoublingRankPair.discScale P = DoublingRankPair.discScale Q) : P = Q := by
  cases P
  cases Q
  congr

/-- Canonical unitary signature admissibility requiring `2 ≤ r`, `2 ≤ s`, and `1 ≤ δ`. -/
def IsCanonicalRank (P : DoublingRankPair) : Prop :=
  2 ≤ DoublingRankPair.posRank P ∧ 2 ≤ DoublingRankPair.negRank P ∧
    1 ≤ DoublingRankPair.discScale P

/-- Ground canonical unitary doubling rank triple `(r, s, δ) = (2, 3, 5)`. -/
def canonRankPair : DoublingRankPair := ⟨2, 3, 5⟩

/-- Higher-rank ground canonical unitary doubling triple `(r, s, δ) = (3, 4, 7)`. -/
def higherRankPair : DoublingRankPair := ⟨3, 4, 7⟩

/-- Default inhabited instance on `DoublingRankPair` pointed at `canonRankPair`. -/
scoped instance instInhabitedPair : Inhabited DoublingRankPair := ⟨canonRankPair⟩

/-- Evaluation of `posRank` on `canonRankPair`. -/
@[scoped simp] theorem posRank_canonRankPair : DoublingRankPair.posRank canonRankPair = 2 := rfl

/-- The ground triple `canonRankPair` satisfies canonical signature admissibility. -/
theorem canonRankPair_admissible : IsCanonicalRank canonRankPair :=
  ⟨by decide, by decide, by decide⟩

/-- The higher-rank ground triple `higherRankPair` satisfies canonical signature admissibility. -/
theorem higherRankPair_admissible : IsCanonicalRank higherRankPair :=
  ⟨by decide, by decide, by decide⟩

/-- Strict separation of all three fields on `canonRankPair` and `higherRankPair`. -/
theorem ground_rankPairs_strict :
    DoublingRankPair.posRank canonRankPair < DoublingRankPair.negRank canonRankPair ∧
      (DoublingRankPair.negRank canonRankPair : ℤ) < DoublingRankPair.discScale canonRankPair ∧
      DoublingRankPair.posRank higherRankPair < DoublingRankPair.negRank higherRankPair ∧
      (DoublingRankPair.negRank higherRankPair : ℤ) <
        DoublingRankPair.discScale higherRankPair := by decide

/-- Total Serre-Tate formal torus rank `2 * (r * s)` of `Sh(GU(r, s)) × Sh(GU(s, r))`. -/
def blockTorusRank (r s : ℕ) : ℕ := 2 * (r * s)

/-- Normal codimension `r ^ 2 + s ^ 2` of the unitary doubling formal subtorus. -/
def offDiagRank (r s : ℕ) : ℕ := r ^ 2 + s ^ 2

/-- Ambient Serre-Tate formal torus rank `(r + s) ^ 2` of `Sh(GU(r + s, r + s))`. -/
def ambTorusRank (r s : ℕ) : ℕ := (r + s) ^ 2

/-- Quadratic rank decomposition `(r + s) ^ 2 = 2 * (r * s) + (r ^ 2 + s ^ 2)`. -/
theorem ambTorusRank_eq_add (r s : ℕ) :
    ambTorusRank r s = blockTorusRank r s + offDiagRank r s := by
  dsimp only [ambTorusRank, blockTorusRank, offDiagRank]
  ring

/-- Under canonical unitary signatures `2 ≤ r` and `2 ≤ s`, `8 ≤ blockTorusRank r s`. -/
theorem eight_le_blockTorusRank {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    8 ≤ blockTorusRank r s := by
  dsimp only [blockTorusRank]
  nlinarith

/-- Under canonical unitary signatures `2 ≤ r` and `2 ≤ s`, `8 ≤ offDiagRank r s`. -/
theorem eight_le_offDiagRank {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) : 8 ≤ offDiagRank r s := by
  dsimp only [offDiagRank]
  nlinarith

/-- Under canonical signatures `2 ≤ r` and `2 ≤ s`, `4 ≤ r * s` and `16 ≤ ambTorusRank r s`. -/
theorem sixteen_le_ambTorusRank {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    4 ≤ r * s ∧ 16 ≤ ambTorusRank r s := by
  dsimp only [ambTorusRank]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Every admissible `DoublingRankPair` has ambient rank `≥ 16` and block/normal ranks `≥ 8`. -/
theorem canonical_pair_rank_bounds {P : DoublingRankPair} (hP : IsCanonicalRank P) :
    16 ≤ ambTorusRank (DoublingRankPair.posRank P) (DoublingRankPair.negRank P) ∧
      8 ≤ blockTorusRank (DoublingRankPair.posRank P) (DoublingRankPair.negRank P) ∧
      8 ≤ offDiagRank (DoublingRankPair.posRank P) (DoublingRankPair.negRank P) ∧
      1 ≤ DoublingRankPair.discScale P := by
  rcases hP with ⟨hr, hs, hd⟩
  exact ⟨(sixteen_le_ambTorusRank hr hs).2, eight_le_blockTorusRank hr hs,
    eight_le_offDiagRank hr hs, hd⟩

/-- Concrete rank decompositions at `(2, 2)` (`16 = 8 + 8`) and `(2, 3)` (`25 = 12 + 13`). -/
theorem rank_decomp_small_signatures : ambTorusRank 2 2 = 16 ∧ blockTorusRank 2 2 = 8 ∧
      ambTorusRank 2 3 = 25 ∧ blockTorusRank 2 3 = 12 := by decide

/-- Embedding of the product Serre-Tate coordinate index `(Fin r × Fin s) ⊕ (Fin s × Fin r)`
into `(Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)`, mapping `inl (a, b) ↦ (inl a, inr b)` and `inr (b, a)
↦ (inr b, inl a)`. -/
def doublingBlockEmb (r s : ℕ) :
    ((Fin r × Fin s) ⊕ (Fin s × Fin r)) ↪ (Fin r ⊕ Fin s) × (Fin r ⊕ Fin s) where
  toFun
    | Sum.inl (a, b) => (Sum.inl a, Sum.inr b)
    | Sum.inr (b, a) => (Sum.inr b, Sum.inl a)
  inj' := by
    rintro (⟨a₁, b₁⟩ | ⟨b₁, a₁⟩) (⟨a₂, b₂⟩ | ⟨b₂, a₂⟩) h
    · cases h
      rfl
    · cases h
    · cases h
    · cases h
      rfl

/-- Evaluation of `doublingBlockEmb` on the first Serre-Tate block `inl (a, b)`. -/
@[scoped simp] theorem doublingBlockEmb_inl (r s : ℕ) (a : Fin r) (b : Fin s) :
    doublingBlockEmb r s (Sum.inl (a, b)) = (Sum.inl a, Sum.inr b) := rfl

/-- Evaluation of `doublingBlockEmb` on the second Serre-Tate block `inr (b, a)`. -/
@[scoped simp] theorem doublingBlockEmb_inr (r s : ℕ) (b : Fin s) (a : Fin r) :
    doublingBlockEmb r s (Sum.inr (b, a)) = (Sum.inr b, Sum.inl a) := rfl

/-- Injectivity of the diagonal-block coordinate embedding `doublingBlockEmb`. -/
theorem doublingBlockEmb_injective (r s : ℕ) : Function.Injective (doublingBlockEmb r s) :=
  (doublingBlockEmb r s).injective

/-- Embedding of the off-diagonal coordinate index `(Fin r × Fin r) ⊕ (Fin s × Fin s)` into
`(Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)` via `(inl a, inl a')` and `(inr b, inr b')`. -/
def offDiagEmb (r s : ℕ) :
    ((Fin r × Fin r) ⊕ (Fin s × Fin s)) ↪ (Fin r ⊕ Fin s) × (Fin r ⊕ Fin s) where
  toFun
    | Sum.inl (a, a') => (Sum.inl a, Sum.inl a')
    | Sum.inr (b, b') => (Sum.inr b, Sum.inr b')
  inj' := by
    rintro (⟨a₁, a₁'⟩ | ⟨b₁, b₁'⟩) (⟨a₂, a₂'⟩ | ⟨b₂, b₂'⟩) h
    · cases h
      rfl
    · cases h
    · cases h
    · cases h
      rfl

/-- Evaluation of `offDiagEmb` on the `r × r` off-diagonal block `inl (a, a')`. -/
@[scoped simp] theorem offDiagEmb_inl (r s : ℕ) (a a' : Fin r) :
    offDiagEmb r s (Sum.inl (a, a')) = (Sum.inl a, Sum.inl a') := rfl

/-- Evaluation of `offDiagEmb` on the `s × s` off-diagonal block `inr (b, b')`. -/
@[scoped simp] theorem offDiagEmb_inr (r s : ℕ) (b b' : Fin s) :
    offDiagEmb r s (Sum.inr (b, b')) = (Sum.inr b, Sum.inr b') := rfl

/-- Injectivity of the off-diagonal coordinate embedding `offDiagEmb`. -/
theorem offDiagEmb_injective (r s : ℕ) : Function.Injective (offDiagEmb r s) :=
  (offDiagEmb r s).injective

/-- Disjointness of preserved diagonal-block coordinates and normal off-diagonal coordinates. -/
theorem disjoint_range_block_offDiag (r s : ℕ) :
    Disjoint (Set.range (doublingBlockEmb r s)) (Set.range (offDiagEmb r s)) := by
  rw [Set.disjoint_iff]
  rintro p ⟨⟨⟨a, b⟩ | ⟨b, a⟩, rfl⟩, ⟨⟨a₁, a₂⟩ | ⟨b₁, b₂⟩, h⟩⟩
  · cases h
  · cases h
  · cases h
  · cases h

private theorem offDiagEmb_notMem_range_block (r s : ℕ) (j : (Fin r × Fin r) ⊕ (Fin s × Fin s)) :
    offDiagEmb r s j ∉ Set.range (doublingBlockEmb r s) :=
  fun hj => Set.disjoint_left.mp (disjoint_range_block_offDiag r s) hj ⟨j, rfl⟩

/-- Explicit equivalence partitioning `(Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)` into the two diagonal
`r × s` and `s × r` blocks and the two complementary `r × r` and `s × s` off-diagonal blocks. -/
def doublingIndexEquiv (r s : ℕ) :
    (((Fin r × Fin s) ⊕ (Fin s × Fin r)) ⊕ ((Fin r × Fin r) ⊕ (Fin s × Fin s))) ≃
      (Fin r ⊕ Fin s) × (Fin r ⊕ Fin s) where
  toFun
    | Sum.inl i => doublingBlockEmb r s i
    | Sum.inr j => offDiagEmb r s j
  invFun
    | (Sum.inl a, Sum.inr b) => Sum.inl (Sum.inl (a, b))
    | (Sum.inr b, Sum.inl a) => Sum.inl (Sum.inr (b, a))
    | (Sum.inl a, Sum.inl a') => Sum.inr (Sum.inl (a, a'))
    | (Sum.inr b, Sum.inr b') => Sum.inr (Sum.inr (b, b'))
  left_inv := by
    rintro ((⟨a, b⟩ | ⟨b, a⟩) | (⟨a, a'⟩ | ⟨b, b'⟩))
    · rfl
    · rfl
    · rfl
    · rfl
  right_inv := by
    rintro ⟨a | b, a' | b'⟩
    · rfl
    · rfl
    · rfl
    · rfl

/-- Evaluation of `doublingIndexEquiv` on tangential block indices `inl i`. -/
@[scoped simp] theorem doublingIndexEquiv_inl (r s : ℕ)
    (i : (Fin r × Fin s) ⊕ (Fin s × Fin r)) :
    doublingIndexEquiv r s (Sum.inl i) = doublingBlockEmb r s i := rfl

/-- Evaluation of `doublingIndexEquiv` on normal off-diagonal indices `inr j`. -/
@[scoped simp] theorem doublingIndexEquiv_inr (r s : ℕ)
    (j : (Fin r × Fin r) ⊕ (Fin s × Fin s)) :
    doublingIndexEquiv r s (Sum.inr j) = offDiagEmb r s j := rfl

/-- Bijectivity of `doublingIndexEquiv`. -/
theorem doublingIndexEquiv_bijective (r s : ℕ) : Function.Bijective (doublingIndexEquiv r s) :=
  (doublingIndexEquiv r s).bijective

/-- Exhaustive partition of `(Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)` into block and normal indices. -/
theorem range_block_union_offDiag (r s : ℕ) :
    Set.range (doublingBlockEmb r s) ∪ Set.range (offDiagEmb r s) = Set.univ := by
  ext ⟨a | b, a' | b'⟩
  · exact iff_of_true (Or.inr ⟨Sum.inl (a, a'), rfl⟩) trivial
  · exact iff_of_true (Or.inl ⟨Sum.inl (a, b'), rfl⟩) trivial
  · exact iff_of_true (Or.inl ⟨Sum.inr (b, a'), rfl⟩) trivial
  · exact iff_of_true (Or.inr ⟨Sum.inr (b, b'), rfl⟩) trivial

/-- Finite cardinalities of the diagonal, off-diagonal, and ambient coordinate index types. -/
theorem card_doubling_indices (r s : ℕ) :
    Fintype.card ((Fin r × Fin s) ⊕ (Fin s × Fin r)) = blockTorusRank r s ∧
      Fintype.card ((Fin r × Fin r) ⊕ (Fin s × Fin s)) = offDiagRank r s ∧
      Fintype.card ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) = ambTorusRank r s ∧
      Fintype.card ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) =
        Fintype.card ((Fin r × Fin s) ⊕ (Fin s × Fin r)) +
          Fintype.card ((Fin r × Fin r) ⊕ (Fin s × Fin s)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, blockTorusRank]
    ring
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, offDiagRank]
    ring
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, ambTorusRank]
    ring
  · rw [← Fintype.card_sum]
    exact (Fintype.card_congr (doublingIndexEquiv r s)).symm

/-- Under `2 ≤ r` and `2 ≤ s`, ambient index card is `≥ 16` and block/normal cards are `≥ 8`. -/
theorem sixteen_le_card_amb_index {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) :
    16 ≤ Fintype.card ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) ∧
      8 ≤ Fintype.card ((Fin r × Fin s) ⊕ (Fin s × Fin r)) ∧
      8 ≤ Fintype.card ((Fin r × Fin r) ⊕ (Fin s × Fin s)) := by
  have hc := card_doubling_indices r s
  rw [hc.1, hc.2.1, hc.2.2.1]
  exact ⟨(sixteen_le_ambTorusRank hr hs).2, eight_le_blockTorusRank hr hs,
    eight_le_offDiagRank hr hs⟩

/-- Diagonal sign vector on `(Fin r ⊕ Fin s) ⊕ (Fin s ⊕ Fin r)` realizing the direct sum of
Hermitian signatures `(r, s) ⊕ (s, r)` of neutral total signature `(r + s, r + s)`. -/
def doublingSignVec (r s : ℕ) : (Fin r ⊕ Fin s) ⊕ (Fin s ⊕ Fin r) → ℤ
  | Sum.inl (Sum.inl _) => 1
  | Sum.inl (Sum.inr _) => -1
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => -1

/-- Every entry of `doublingSignVec` squares to `1` in `ℤ`. -/
@[scoped simp] theorem doublingSignVec_sq (r s : ℕ) (idx : (Fin r ⊕ Fin s) ⊕ (Fin s ⊕ Fin r)) :
    doublingSignVec r s idx * doublingSignVec r s idx = 1 := by
  rcases idx with (a | b) | (b | a)
  · rfl
  · rfl
  · rfl
  · rfl

/-- Every entry of `doublingSignVec` is a unit in `ℤ`. -/
theorem isUnit_doublingSignVec (r s : ℕ) (idx : (Fin r ⊕ Fin s) ⊕ (Fin s ⊕ Fin r)) :
    IsUnit (doublingSignVec r s idx) :=
  IsUnit.of_mul_eq_one (doublingSignVec r s idx) (doublingSignVec_sq r s idx)

/-- Hermitian signature matrix on `(Fin r ⊕ Fin s) ⊕ (Fin s ⊕ Fin r)` for unitary doubling. -/
def doublingHermitianDiag (r s : ℕ) (R : Type*) [CommRing R] :
    Matrix ((Fin r ⊕ Fin s) ⊕ (Fin s ⊕ Fin r)) ((Fin r ⊕ Fin s) ⊕ (Fin s ⊕ Fin r)) R :=
  Matrix.diagonal (fun idx => (doublingSignVec r s idx : R))

/-- The doubling Hermitian signature matrix is symmetric and involutive (`J * J = 1`). -/
theorem doublingHermitianDiag_mul_self (r s : ℕ) (R : Type*) [CommRing R] :
    doublingHermitianDiag r s R * doublingHermitianDiag r s R = 1 ∧
      Matrix.transpose (doublingHermitianDiag r s R) = doublingHermitianDiag r s R := by
  constructor
  · dsimp only [doublingHermitianDiag]
    rw [Matrix.diagonal_mul_diagonal]
    ext idx jdx
    by_cases h : idx = jdx
    · subst h
      rcases idx with (a | b) | (b | a)
      · simp [doublingSignVec]
      · simp [doublingSignVec]
      · simp [doublingSignVec]
      · simp [doublingSignVec]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  · exact Matrix.diagonal_transpose _

/-- Exact determinant `(-1) ^ (r + s)` and neutral zero trace of `doublingHermitianDiag`. -/
theorem det_trace_doublingHermitianDiag (r s : ℕ) (R : Type*) [CommRing R] :
    Matrix.det (doublingHermitianDiag r s R) = (-1 : R) ^ (r + s) ∧
      Matrix.trace (doublingHermitianDiag r s ℤ) = 0 := by
  constructor
  · dsimp only [doublingHermitianDiag]
    rw [Matrix.det_diagonal]
    simp only [Fintype.prod_sum_type, doublingSignVec, Int.cast_one, Int.cast_neg,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow, one_mul]
    rw [← pow_add, add_comm]
  · dsimp only [doublingHermitianDiag, Matrix.trace, Matrix.diag]
    simp only [Matrix.diagonal_apply_eq, Fintype.sum_sum_type, doublingSignVec,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring

/-- Invertibility and unit determinant of `doublingHermitianDiag r s R` over any `CommRing R`. -/
theorem isUnit_det_doublingHermitianDiag (r s : ℕ) (R : Type*) [CommRing R] :
    IsUnit (Matrix.det (doublingHermitianDiag r s R)) ∧
      IsUnit (doublingHermitianDiag r s R) := by
  refine ⟨?_, IsUnit.of_mul_eq_one _ (doublingHermitianDiag_mul_self r s R).1⟩
  rw [(det_trace_doublingHermitianDiag r s R).1]
  exact IsUnit.pow (r + s) isUnit_neg_one

/-! ### 2. Cocharacter Inclusion, Character Restriction, and Sublattice Saturation -/

/-- Linear cocharacter inclusion `ι_*` from `((Fin r × Fin s) ⊕ (Fin s × Fin r)) → R` into
`((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) → R`, placing `0` on the `r × r` and `s × s` blocks. -/
def doublingCocharIncl (r s : ℕ) (R : Type*) [Semiring R] :
    (((Fin r × Fin s) ⊕ (Fin s × Fin r)) → R) →ₗ[R]
      (((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) → R) where
  toFun v p := Sum.elim v (fun _ => (0 : R)) ((doublingIndexEquiv r s).symm p)
  map_add' u v := funext fun p => by
    dsimp only [Pi.add_apply]
    rcases (doublingIndexEquiv r s).symm p with i | j
    · rfl
    · simp
  map_smul' c v := funext fun p => by
    dsimp only [RingHom.id_apply, Pi.smul_apply]
    rcases (doublingIndexEquiv r s).symm p with i | j
    · rfl
    · simp

/-- Dual linear character restriction `ι^*` pulling back characters along `doublingBlockEmb`. -/
def doublingCharPullback (r s : ℕ) (R : Type*) [Semiring R] :
    (((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) → R) →ₗ[R]
      (((Fin r × Fin s) ⊕ (Fin s × Fin r)) → R) where
  toFun χ i := χ (doublingBlockEmb r s i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Complementary linear inclusion of normal off-diagonal vectors into the ambient module. -/
def offDiagIncl (r s : ℕ) (R : Type*) [Semiring R] :
    (((Fin r × Fin r) ⊕ (Fin s × Fin s)) → R) →ₗ[R]
      (((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) → R) where
  toFun u p := Sum.elim (fun _ => (0 : R)) u ((doublingIndexEquiv r s).symm p)
  map_add' u v := funext fun p => by
    dsimp only [Pi.add_apply]
    rcases (doublingIndexEquiv r s).symm p with i | j
    · simp
    · rfl
  map_smul' c u := funext fun p => by
    dsimp only [RingHom.id_apply, Pi.smul_apply]
    rcases (doublingIndexEquiv r s).symm p with i | j
    · simp
    · rfl

/-- Linear off-diagonal character projection restricting ambient vectors along `offDiagEmb`. -/
def offDiagProj (r s : ℕ) (R : Type*) [Semiring R] :
    (((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) → R) →ₗ[R]
      (((Fin r × Fin r) ⊕ (Fin s × Fin s)) → R) where
  toFun χ j := χ (offDiagEmb r s j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `doublingCocharIncl` on a block coordinate `doublingBlockEmb r s i`. -/
@[scoped simp] theorem doublingCocharIncl_block (r s : ℕ) (R : Type*) [Semiring R]
    (v : ((Fin r × Fin s) ⊕ (Fin s × Fin r)) → R) (i : (Fin r × Fin s) ⊕ (Fin s × Fin r)) :
    doublingCocharIncl r s R v (doublingBlockEmb r s i) = v i := by
  change Sum.elim v (fun _ => (0 : R))
    ((doublingIndexEquiv r s).symm (doublingIndexEquiv r s (Sum.inl i))) = v i
  rw [Equiv.symm_apply_apply]
  rfl

/-- Evaluation of `doublingCocharIncl` on any off-diagonal coordinate vanishes identically. -/
@[scoped simp] theorem doublingCocharIncl_offDiag (r s : ℕ) (R : Type*) [Semiring R]
    (v : ((Fin r × Fin s) ⊕ (Fin s × Fin r)) → R) (j : (Fin r × Fin r) ⊕ (Fin s × Fin s)) :
    doublingCocharIncl r s R v (offDiagEmb r s j) = 0 := by
  change Sum.elim v (fun _ => (0 : R))
    ((doublingIndexEquiv r s).symm (doublingIndexEquiv r s (Sum.inr j))) = 0
  rw [Equiv.symm_apply_apply]
  rfl

/-- Left-inverse splitting `doublingCharPullback ∘ₗ doublingCocharIncl = LinearMap.id`. -/
@[scoped simp] theorem charPullback_comp_cocharIncl (r s : ℕ) (R : Type*) [Semiring R] :
    (doublingCharPullback r s R).comp (doublingCocharIncl r s R) = LinearMap.id :=
  LinearMap.ext fun v => funext fun i => doublingCocharIncl_block r s R v i

/-- Orthogonality `offDiagProj ∘ₗ doublingCocharIncl = 0`. -/
@[scoped simp] theorem offDiagProj_comp_cocharIncl (r s : ℕ) (R : Type*) [Semiring R] :
    (offDiagProj r s R).comp (doublingCocharIncl r s R) = 0 :=
  LinearMap.ext fun v => funext fun j => doublingCocharIncl_offDiag r s R v j

/-- Left-inverse splitting `offDiagProj ∘ₗ offDiagIncl = LinearMap.id` on the normal block. -/
@[scoped simp] theorem offDiagProj_comp_offDiagIncl (r s : ℕ) (R : Type*) [Semiring R] :
    (offDiagProj r s R).comp (offDiagIncl r s R) = LinearMap.id := by
  refine LinearMap.ext fun u => funext fun j => ?_
  change Sum.elim (fun _ => (0 : R)) u
    ((doublingIndexEquiv r s).symm (doublingIndexEquiv r s (Sum.inr j))) = u j
  rw [Equiv.symm_apply_apply]
  rfl

/-- Orthogonality `doublingCharPullback ∘ₗ offDiagIncl = 0`. -/
@[scoped simp] theorem charPullback_comp_offDiagIncl (r s : ℕ) (R : Type*) [Semiring R] :
    (doublingCharPullback r s R).comp (offDiagIncl r s R) = 0 := by
  refine LinearMap.ext fun u => funext fun i => ?_
  change Sum.elim (fun _ => (0 : R)) u
    ((doublingIndexEquiv r s).symm (doublingIndexEquiv r s (Sum.inl i))) = 0
  rw [Equiv.symm_apply_apply]
  rfl

/-- Injectivity of the cocharacter inclusion `doublingCocharIncl`. -/
theorem doublingCocharIncl_injective (r s : ℕ) (R : Type*) [Semiring R] :
    Function.Injective (doublingCocharIncl r s R) := fun u v huv =>
  funext fun i => by
    rw [← doublingCocharIncl_block r s R u i, huv, doublingCocharIncl_block r s R v i]

/-- Surjectivity of the character pullback `doublingCharPullback`. -/
theorem doublingCharPullback_surjective (r s : ℕ) (R : Type*) [Semiring R] :
    Function.Surjective (doublingCharPullback r s R) :=
  fun v => ⟨doublingCocharIncl r s R v, funext fun i => doublingCocharIncl_block r s R v i⟩

/-- Injectivity of the normal off-diagonal inclusion `offDiagIncl`. -/
theorem offDiagIncl_injective (r s : ℕ) (R : Type*) [Semiring R] :
    Function.Injective (offDiagIncl r s R) := by
  intro u v huv
  have hu : offDiagProj r s R (offDiagIncl r s R u) = u :=
    LinearMap.congr_fun (offDiagProj_comp_offDiagIncl r s R) u
  have hv : offDiagProj r s R (offDiagIncl r s R v) = v :=
    LinearMap.congr_fun (offDiagProj_comp_offDiagIncl r s R) v
  rw [← hu, ← hv, huv]

/-- Surjectivity of the normal off-diagonal character projection `offDiagProj`. -/
theorem offDiagProj_surjective (r s : ℕ) (R : Type*) [Semiring R] :
    Function.Surjective (offDiagProj r s R) :=
  fun u => ⟨offDiagIncl r s R u, LinearMap.congr_fun (offDiagProj_comp_offDiagIncl r s R) u⟩

/-- Canonical direct-sum decomposition of every ambient cocharacter vector. -/
theorem amb_cochar_decomp (r s : ℕ) (R : Type*) [Semiring R]
    (w : ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) → R) :
    doublingCocharIncl r s R (doublingCharPullback r s R w) +
        offDiagIncl r s R (offDiagProj r s R w) = w := by
  funext ⟨x, y⟩
  rcases x with a | b
  · rcases y with a' | b'
    · exact zero_add (w (Sum.inl a, Sum.inl a'))
    · exact add_zero (w (Sum.inl a, Sum.inr b'))
  · rcases y with a' | b'
    · exact add_zero (w (Sum.inr b, Sum.inl a'))
    · exact zero_add (w (Sum.inr b, Sum.inr b'))

/-- Exactness `LinearMap.range (doublingCocharIncl r s R) = LinearMap.ker (offDiagProj r s R)`. -/
theorem range_cochar_eq_ker_offDiag (r s : ℕ) (R : Type*) [Semiring R] :
    LinearMap.range (doublingCocharIncl r s R) = LinearMap.ker (offDiagProj r s R) := by
  ext w
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨v, rfl⟩
    exact funext fun j => doublingCocharIncl_offDiag r s R v j
  · intro hw
    refine ⟨doublingCharPullback r s R w, ?_⟩
    have hsum := amb_cochar_decomp r s R w
    rw [hw, map_zero, add_zero] at hsum
    exact hsum

/-- Exactness identifying `range (offDiagIncl r s R)` with `ker (doublingCharPullback r s R)`. -/
theorem range_offDiag_eq_ker_charPullback (r s : ℕ) (R : Type*) [Semiring R] :
    LinearMap.range (offDiagIncl r s R) = LinearMap.ker (doublingCharPullback r s R) := by
  ext w
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨u, rfl⟩
    exact LinearMap.congr_fun (charPullback_comp_offDiagIncl r s R) u
  · intro hw
    refine ⟨offDiagProj r s R w, ?_⟩
    have hsum := amb_cochar_decomp r s R w
    rw [hw, map_zero, zero_add] at hsum
    exact hsum

/-- Direct-sum decomposition `IsCompl` between tangential and normal cocharacter submodules. -/
theorem isCompl_cochar_offDiag (r s : ℕ) (R : Type*) [Ring R] :
    IsCompl (LinearMap.range (doublingCocharIncl r s R))
      (LinearMap.range (offDiagIncl r s R)) := by
  refine ⟨Submodule.disjoint_def.mpr fun w hw₁ hw₂ => ?_, codisjoint_iff_le_sup.mpr fun w _ => ?_⟩
  · rw [range_cochar_eq_ker_offDiag, LinearMap.mem_ker] at hw₁
    rw [range_offDiag_eq_ker_charPullback, LinearMap.mem_ker] at hw₂
    have hsum := amb_cochar_decomp r s R w
    rw [hw₁, hw₂, map_zero, map_zero, add_zero] at hsum
    exact hsum.symm
  · rw [← amb_cochar_decomp r s R w]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)

/-- Saturation predicate for a `ℤ`-sublattice `L ⊆ (ι → ℤ)` requiring torsion-free quotient:
whenever `n ≠ 0` and `n • w ∈ L`, one already has `w ∈ L` (Moonen 1998, §4.2). -/
def IsDoublingSaturated {ι : Type*} (L : Submodule ℤ (ι → ℤ)) : Prop :=
  ∀ (n : ℤ) (w : ι → ℤ), n ≠ 0 → n • w ∈ L → w ∈ L

/-- Moonen saturation theorem: `LinearMap.range (doublingCocharIncl r s ℤ)` is saturated in
`((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) → ℤ`, cutting out a connected formal subtorus. -/
theorem range_cochar_saturated (r s : ℕ) :
    IsDoublingSaturated (LinearMap.range (doublingCocharIncl r s ℤ)) := by
  intro n w hn hnw
  rw [range_cochar_eq_ker_offDiag, LinearMap.mem_ker] at hnw ⊢
  rw [map_smul] at hnw
  funext j
  rcases mul_eq_zero.mp (congrFun hnw j : n * offDiagProj r s ℤ w j = 0) with hzero | hwj
  · exact absurd hzero hn
  · exact hwj

/-! ### 3. Formal Torus Coordinate Ring Pullback on Multivariate Power Series -/

/-- Predicate asserting an ambient multi-index `e` vanishes on all off-diagonal coordinates. -/
def IsBlockSupported {r s : ℕ} (e : ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) →₀ ℕ) : Prop :=
  ∀ j : (Fin r × Fin r) ⊕ (Fin s × Fin s), e (offDiagEmb r s j) = 0

/-- Restriction of an ambient multi-index `e` to `((Fin r × Fin s) ⊕ (Fin s × Fin r)) →₀ ℕ`. -/
noncomputable def blockExpPullback (r s : ℕ) (e : ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) →₀ ℕ) :
    ((Fin r × Fin s) ⊕ (Fin s × Fin r)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => e (doublingBlockEmb r s i))

/-- Evaluation of `blockExpPullback` at any diagonal-block coordinate `i`. -/
@[scoped simp] theorem blockExpPullback_apply (r s : ℕ)
    (e : ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) →₀ ℕ) (i : (Fin r × Fin s) ⊕ (Fin s × Fin r)) :
    blockExpPullback r s e i = e (doublingBlockEmb r s i) := rfl

/-- Left-inverse identity `blockExpPullback r s (embDomain (doublingBlockEmb r s) m) = m`. -/
@[scoped simp] theorem blockExpPullback_embDomain (r s : ℕ)
    (m : ((Fin r × Fin s) ⊕ (Fin s × Fin r)) →₀ ℕ) :
    blockExpPullback r s (Finsupp.embDomain (doublingBlockEmb r s) m) = m := by
  ext i
  simp [blockExpPullback_apply, Finsupp.embDomain_apply_self]

/-- Surjectivity of `blockExpPullback`. -/
theorem blockExpPullback_surjective (r s : ℕ) : Function.Surjective (blockExpPullback r s) :=
  fun m => ⟨Finsupp.embDomain (doublingBlockEmb r s) m, blockExpPullback_embDomain r s m⟩

/-- Every multi-index in `Set.range (Finsupp.embDomain (doublingBlockEmb r s))` is
block-supported. -/
theorem embDomain_isBlockSupported (r s : ℕ) (m : ((Fin r × Fin s) ⊕ (Fin s × Fin r)) →₀ ℕ) :
    IsBlockSupported (Finsupp.embDomain (doublingBlockEmb r s) m) :=
  fun j => Finsupp.embDomain_of_notMem_range (doublingBlockEmb r s) m _
    (offDiagEmb_notMem_range_block r s j)

/-- Characterization of `Set.range (Finsupp.embDomain (doublingBlockEmb r s))` via
`IsBlockSupported`. -/
theorem mem_range_emb_iff_blockSupported {r s : ℕ}
    (e : ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) →₀ ℕ) :
    e ∈ Set.range (Finsupp.embDomain (doublingBlockEmb r s)) ↔ IsBlockSupported e := by
  refine ⟨?_, fun he => ⟨blockExpPullback r s e, ?_⟩⟩
  · rintro ⟨m, rfl⟩
    exact embDomain_isBlockSupported r s m
  · refine Finsupp.ext fun p => ?_
    rcases (doublingIndexEquiv r s).surjective p with ⟨i | j, rfl⟩
    · rw [doublingIndexEquiv_inl, Finsupp.embDomain_apply_self, blockExpPullback_apply]
    · rw [doublingIndexEquiv_inr, he j]
      exact Finsupp.embDomain_of_notMem_range (doublingBlockEmb r s) _ _
        (offDiagEmb_notMem_range_block r s j)

/-- Formal-torus coordinate pullback `ι^* : R⟦T_amb⟧ →ₐ[R] R⟦T^(1), T^(2)⟧` along unitary
doubling. -/
noncomputable def diagTorusPullback (r s : ℕ) {R : Type*} [CommRing R] :
    MvPowerSeries ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) R →ₐ[R]
      MvPowerSeries ((Fin r × Fin s) ⊕ (Fin s × Fin r)) R :=
  MvPowerSeries.killCompl (doublingBlockEmb r s)

/-- Canonical `R`-algebra section `R⟦T^(1), T^(2)⟧ →ₐ[R] R⟦T_amb⟧` extending by zero off-block. -/
noncomputable def diagTorusSection (r s : ℕ) {R : Type*} [CommRing R] :
    MvPowerSeries ((Fin r × Fin s) ⊕ (Fin s × Fin r)) R →ₐ[R]
      MvPowerSeries ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) R :=
  MvPowerSeries.rename (doublingBlockEmb r s)

/-- Explicit coefficient formula for `diagTorusPullback` via `Finsupp.embDomain`. -/
@[scoped simp] theorem coeff_diagTorusPullback (r s : ℕ) {R : Type*} [CommRing R]
    (f : MvPowerSeries ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) R)
    (m : ((Fin r × Fin s) ⊕ (Fin s × Fin r)) →₀ ℕ) :
    MvPowerSeries.coeff m (diagTorusPullback r s f) =
      MvPowerSeries.coeff (Finsupp.embDomain (doublingBlockEmb r s) m) f :=
  MvPowerSeries.coeff_killCompl f m

/-- Constant coefficient preservation at `T = 0` under `diagTorusPullback`. -/
@[scoped simp] theorem constantCoeff_diagTorusPullback (r s : ℕ) {R : Type*} [CommRing R]
    (f : MvPowerSeries ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) R) :
    MvPowerSeries.constantCoeff (diagTorusPullback r s f) = MvPowerSeries.constantCoeff f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_diagTorusPullback,
    Finsupp.embDomain_zero]

/-- Pullback of any block coordinate variable `X (doublingBlockEmb r s i)` gives `X i`. -/
@[scoped simp] theorem diagTorusPullback_X_blockEmb (r s : ℕ) {R : Type*} [CommRing R]
    (i : (Fin r × Fin s) ⊕ (Fin s × Fin r)) : diagTorusPullback r s
      (MvPowerSeries.X (doublingBlockEmb r s i) :
        MvPowerSeries ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) R) = MvPowerSeries.X i :=
  MvPowerSeries.killCompl_X (e := doublingBlockEmb r s) i

/-- Pullback of the first Serre-Tate block variable `X (inl a, inr b)` gives `X (inl (a, b))`. -/
@[scoped simp] theorem diagTorusPullback_X_first (r s : ℕ) {R : Type*} [CommRing R]
    (a : Fin r) (b : Fin s) : diagTorusPullback r s (MvPowerSeries.X (Sum.inl a, Sum.inr b) :
        MvPowerSeries ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) R) =
      MvPowerSeries.X (Sum.inl (a, b)) := diagTorusPullback_X_blockEmb r s (Sum.inl (a, b))

/-- Pullback of the second Serre-Tate block variable `X (inr b, inl a)` gives `X (inr (b, a))`. -/
@[scoped simp] theorem diagTorusPullback_X_second (r s : ℕ) {R : Type*} [CommRing R]
    (b : Fin s) (a : Fin r) : diagTorusPullback r s (MvPowerSeries.X (Sum.inr b, Sum.inl a) :
        MvPowerSeries ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) R) =
      MvPowerSeries.X (Sum.inr (b, a)) := diagTorusPullback_X_blockEmb r s (Sum.inr (b, a))

/-- Every off-diagonal coordinate variable `X (offDiagEmb r s j)` is killed by
`diagTorusPullback`. -/
@[scoped simp] theorem diagTorusPullback_X_offDiag (r s : ℕ) {R : Type*} [CommRing R]
    (j : (Fin r × Fin r) ⊕ (Fin s × Fin s)) : diagTorusPullback r s
      (MvPowerSeries.X (offDiagEmb r s j) :
        MvPowerSeries ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) R) = 0 :=
  MvPowerSeries.killCompl_X_eq_zero (offDiagEmb_notMem_range_block r s j)

/-- Algebra-level splitting `(diagTorusPullback r s).comp (diagTorusSection r s) = AlgHom.id`. -/
@[scoped simp] theorem diagTorusPullback_comp_section (r s : ℕ) {R : Type*} [CommRing R] :
    (diagTorusPullback r s (R := R)).comp (diagTorusSection r s) = AlgHom.id R _ :=
  MvPowerSeries.killCompl_comp_rename

/-- Pointwise section identity `diagTorusPullback r s (diagTorusSection r s g) = g`. -/
@[scoped simp] theorem diagTorusPullback_section_apply (r s : ℕ) {R : Type*} [CommRing R]
    (g : MvPowerSeries ((Fin r × Fin s) ⊕ (Fin s × Fin r)) R) :
    diagTorusPullback r s (diagTorusSection r s g) = g := MvPowerSeries.killCompl_rename_app g

/-- Surjectivity of `diagTorusPullback` as a closed formal immersion of formal tori. -/
theorem diagTorusPullback_surjective (r s : ℕ) {R : Type*} [CommRing R] :
    Function.Surjective (diagTorusPullback r s (R := R)) :=
  fun g => ⟨diagTorusSection r s g, diagTorusPullback_section_apply r s g⟩

/-- Injectivity of the `R`-algebra section `diagTorusSection`. -/
theorem diagTorusSection_injective (r s : ℕ) {R : Type*} [CommRing R] :
    Function.Injective (diagTorusSection r s (R := R)) :=
  MvPowerSeries.rename_injective (doublingBlockEmb r s)

/-- Coefficient characterization of `RingHom.ker (diagTorusPullback r s)` via
`IsBlockSupported`. -/
theorem mem_ker_diagTorusPullback_iff (r s : ℕ) {R : Type*} [CommRing R]
    (f : MvPowerSeries ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) R) :
    f ∈ RingHom.ker (diagTorusPullback r s (R := R)).toRingHom ↔
      ∀ e : ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) →₀ ℕ,
        IsBlockSupported e → MvPowerSeries.coeff e f = 0 := by
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPowerSeries.eq_zero_iff_forall_coeff_zero]
  refine ⟨fun hf e he => ?_, fun hf m => ?_⟩
  · rcases (mem_range_emb_iff_blockSupported e).mpr he with ⟨m, rfl⟩
    rw [← coeff_diagTorusPullback]
    exact hf m
  · rw [coeff_diagTorusPullback]
    exact hf _ (embDomain_isBlockSupported r s m)

/-- Over any domain `R`, `RingHom.ker (diagTorusPullback r s)` is a prime ideal (Moonen 1998,
§4). -/
theorem ker_diagTorusPullback_isPrime (r s : ℕ) {R : Type*} [CommRing R] [IsDomain R] :
    (RingHom.ker (diagTorusPullback r s (R := R)).toRingHom).IsPrime := RingHom.ker_isPrime _

/-- Multiplicative formal group law `f + g + f * g` of `Ĝ_m` in shifted coordinate `T = q - 1`. -/
noncomputable def torusMulLaw {σ : Type*} {R : Type*} [CommRing R]
    (f g : MvPowerSeries σ R) : MvPowerSeries σ R := f + g + f * g

/-- Identity `1 + torusMulLaw f g = (1 + f) * (1 + g)` and compatibility with
`diagTorusPullback`. -/
theorem diagTorusPullback_torusMulLaw (r s : ℕ) {R : Type*} [CommRing R]
    (f g : MvPowerSeries ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) R) :
    1 + torusMulLaw f g = (1 + f) * (1 + g) ∧ diagTorusPullback r s (torusMulLaw f g) =
        torusMulLaw (diagTorusPullback r s f) (diagTorusPullback r s g) := by
  refine ⟨?_, by simp [torusMulLaw]⟩
  dsimp only [torusMulLaw]
  ring

/-- For any coordinates `X i` and `X j`, `1 + torusMulLaw (X i) (X j)` is a unit in
`MvPowerSeries`. -/
theorem isUnit_one_add_torusMulLaw_X {σ : Type*} {R : Type*} [CommRing R] (i j : σ) :
    IsUnit (1 + torusMulLaw (MvPowerSeries.X i : MvPowerSeries σ R) (MvPowerSeries.X j)) := by
  have hmul :
      (1 : MvPowerSeries σ R) + torusMulLaw (MvPowerSeries.X i) (MvPowerSeries.X j) =
        (1 + MvPowerSeries.X i) * (1 + MvPowerSeries.X j) := by
    dsimp only [torusMulLaw]
    ring
  rw [MvPowerSeries.isUnit_iff_constantCoeff, hmul]
  simp

/-! ### 4. Invariant Serre-Tate Differential Operators and Pullback Intertwining -/

/-- Invariant Katz-Serre-Tate `R`-derivation `(1 + X_idx) • ∂/∂X_idx` on `MvPowerSeries σ R`. -/
noncomputable def torusDeriv (R : Type*) [CommRing R] {σ : Type*} (idx : σ) :
    Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) :=
  ((1 : MvPowerSeries σ R) + MvPowerSeries.X idx) • MvPowerSeries.pderiv idx

/-- `R`-linear invariant differential operator `θ_idx = (1 + T_idx) ∂/∂T_idx` on `MvPowerSeries
σ R`. -/
noncomputable def torusInvariantDeriv {R : Type*} [CommRing R] {σ : Type*} (idx : σ) :
    MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R := (torusDeriv R idx).toLinearMap

/-- Agreement between `torusInvariantDeriv` and application of `torusDeriv`. -/
@[scoped simp] theorem torusInvariantDeriv_eq_torusDeriv {R : Type*} [CommRing R] {σ : Type*}
    (idx : σ) (f : MvPowerSeries σ R) : torusInvariantDeriv idx f = torusDeriv R idx f := rfl

/-- Leibniz product rule for `torusInvariantDeriv`. -/
theorem torusInvariantDeriv_mul {R : Type*} [CommRing R] {σ : Type*} (idx : σ)
    (f g : MvPowerSeries σ R) : torusInvariantDeriv idx (f * g) =
      torusInvariantDeriv idx f * g + f * torusInvariantDeriv idx g := by
  have h := (torusDeriv R idx).leibniz f g
  simp only [smul_eq_mul] at h
  rw [torusInvariantDeriv_eq_torusDeriv, torusInvariantDeriv_eq_torusDeriv,
    torusInvariantDeriv_eq_torusDeriv, h]
  ring

/-- The invariant Serre-Tate operator kills constant power series `C c`. -/
@[scoped simp] theorem torusInvariantDeriv_C {R : Type*} [CommRing R] {σ : Type*}
    (idx : σ) (c : R) : torusInvariantDeriv idx (MvPowerSeries.C c) = 0 := by
  simp [torusInvariantDeriv, torusDeriv]

/-- Evaluation of `torusInvariantDeriv idx` on `1` vanishes. -/
@[scoped simp] theorem torusInvariantDeriv_one {R : Type*} [CommRing R] {σ : Type*} (idx : σ) :
    torusInvariantDeriv idx (1 : MvPowerSeries σ R) = 0 := (torusDeriv R idx).map_one_eq_zero

/-- Action of `torusInvariantDeriv idx` on its own coordinate `X idx` yields `1 + X idx`. -/
@[scoped simp] theorem torusInvariantDeriv_X_self {R : Type*} [CommRing R] {σ : Type*}
    (idx : σ) : torusInvariantDeriv idx (MvPowerSeries.X idx : MvPowerSeries σ R) =
      1 + MvPowerSeries.X idx := by simp [torusInvariantDeriv, torusDeriv]

/-- Action of `torusInvariantDeriv idx` on any distinct coordinate `X j` (`j ≠ idx`) vanishes. -/
@[scoped simp] theorem torusInvariantDeriv_X_of_ne {R : Type*} [CommRing R] {σ : Type*}
    {idx j : σ} (h : j ≠ idx) :
    torusInvariantDeriv idx (MvPowerSeries.X j : MvPowerSeries σ R) = 0 := by
  simp [torusInvariantDeriv, torusDeriv, MvPowerSeries.pderiv_X_of_ne h]

/-- Both `torusDeriv R idx (X idx)` and `torusInvariantDeriv idx (X idx)` are power-series
units. -/
theorem isUnit_torusDeriv_X_self {R : Type*} [CommRing R] {σ : Type*} (idx : σ) :
    IsUnit (torusDeriv R idx (MvPowerSeries.X idx)) ∧
      IsUnit (torusInvariantDeriv idx (MvPowerSeries.X idx : MvPowerSeries σ R)) := by
  have hu : IsUnit (1 + (MvPowerSeries.X idx : MvPowerSeries σ R)) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    simp
  refine ⟨?_, ?_⟩
  · rwa [← torusInvariantDeriv_eq_torusDeriv, torusInvariantDeriv_X_self]
  · rwa [torusInvariantDeriv_X_self]

/-- Exact subtraction-free Taylor coefficient formula for `torusInvariantDeriv`: `coeff m (θ_idx
f) = coeff (m + e_idx) f * (m_idx + 1) + coeff m f * m_idx`. -/
theorem coeff_torusInvariantDeriv {R : Type*} [CommRing R] {σ : Type*} (idx : σ)
    (f : MvPowerSeries σ R) (m : σ →₀ ℕ) : MvPowerSeries.coeff m (torusInvariantDeriv idx f) =
      MvPowerSeries.coeff (m + Finsupp.single idx 1) f * ((m idx : R) + 1) +
        MvPowerSeries.coeff m f * (m idx : R) := by
  classical
  have hdef :
      torusInvariantDeriv idx f =
        MvPowerSeries.pderiv idx f + MvPowerSeries.X idx * MvPowerSeries.pderiv idx f := by
    change (((1 : MvPowerSeries σ R) + MvPowerSeries.X idx) • MvPowerSeries.pderiv idx) f = _
    simp only [smul_apply, smul_eq_mul, add_mul, one_mul]
  rw [hdef, map_add, MvPowerSeries.coeff_pderiv]
  congr 1
  rcases Nat.eq_zero_or_pos (m idx) with hzero | hpos
  · rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
    have hnotle : ¬ Finsupp.single idx 1 ≤ m := fun hle => by
      have h1 : 1 ≤ m idx := by simpa using hle idx
      omega
    rw [ite_eq_right hnotle, hzero, Nat.cast_zero, mul_zero]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
    have hm_eq : Finsupp.single idx 1 + m.update idx k = m := by
      ext j
      by_cases hj : j = idx
      · subst hj
        simp [hk, add_comm]
      · simp [hj]
    rw [← hm_eq, MvPowerSeries.X_def, MvPowerSeries.coeff_add_monomial_mul, one_mul,
      MvPowerSeries.coeff_pderiv]
    have hsum : m.update idx k + Finsupp.single idx 1 = m := by
      rw [add_comm]
      exact hm_eq
    rw [hsum, hm_eq, hk]
    simp only [Finsupp.coe_update, Function.update_self, Nat.cast_succ]

/-- Constant coefficient of `torusInvariantDeriv idx f` extracts `coeff (single idx 1) f`. -/
@[scoped simp] theorem constantCoeff_torusInvariantDeriv {R : Type*} [CommRing R] {σ : Type*}
    (idx : σ) (f : MvPowerSeries σ R) :
    MvPowerSeries.constantCoeff (torusInvariantDeriv idx f) =
      MvPowerSeries.coeff (Finsupp.single idx 1) f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_torusInvariantDeriv]
  simp

/-- Eigenvalue action of `torusInvariantDeriv idx` on `(1 + X idx) ^ n`. -/
theorem torusInvariantDeriv_one_add_X_pow {R : Type*} [CommRing R] {σ : Type*} (idx : σ)
    (n : ℕ) : torusInvariantDeriv idx ((1 + MvPowerSeries.X idx : MvPowerSeries σ R) ^ n) =
      (n : R) • (1 + MvPowerSeries.X idx) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, torusInvariantDeriv_mul, ih]
    have hbase :
        torusInvariantDeriv idx (1 + MvPowerSeries.X idx : MvPowerSeries σ R) =
          1 + MvPowerSeries.X idx := by
      rw [map_add, torusInvariantDeriv_one, torusInvariantDeriv_X_self, zero_add]
    rw [hbase, MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul, Nat.cast_add,
      Nat.cast_one, map_add, map_one]
    ring

private theorem torusInvariantDeriv_one_add_X_pow_of_ne {R : Type*} [CommRing R] {σ : Type*}
    {idx j : σ} (h : j ≠ idx) (n : ℕ) :
    torusInvariantDeriv idx ((1 + MvPowerSeries.X j : MvPowerSeries σ R) ^ n) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, torusInvariantDeriv_mul, ih, zero_mul, zero_add]
    have hbase :
        torusInvariantDeriv idx (1 + MvPowerSeries.X j : MvPowerSeries σ R) = 0 := by
      rw [map_add, torusInvariantDeriv_one, torusInvariantDeriv_X_of_ne h, add_zero]
    rw [hbase, mul_zero]

/-- Pairwise commutativity `θ_i (θ_j f) = θ_j (θ_i f)` of invariant Serre-Tate derivations. -/
theorem torusInvariantDeriv_comm {R : Type*} [CommRing R] {σ : Type*} (i j : σ)
    (f : MvPowerSeries σ R) : torusInvariantDeriv i (torusInvariantDeriv j f) =
      torusInvariantDeriv j (torusInvariantDeriv i f) := by
  classical
  by_cases hij : i = j
  · subst hij
    rfl
  · ext m
    have hji : j ≠ i := Ne.symm hij
    simp only [coeff_torusInvariantDeriv, Finsupp.add_apply,
      Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hji, add_zero]
    have hadd : m + Finsupp.single j 1 + Finsupp.single i 1 =
        m + Finsupp.single i 1 + Finsupp.single j 1 := by
      rw [add_assoc, add_assoc, add_comm (Finsupp.single j 1)]
    rw [hadd]
    ring

private theorem commute_torusInvariantDeriv {R : Type*} [CommRing R] {σ : Type*} (i j : σ) :
    Commute (torusInvariantDeriv (R := R) i) (torusInvariantDeriv (R := R) j) := by
  rw [commute_iff_eq]
  exact LinearMap.ext fun f => torusInvariantDeriv_comm i j f

/-- Vanishing Lie bracket `⁅θ_i, θ_j⁆ = 0` in `Derivation R (MvPowerSeries σ R) (MvPowerSeries σ
R)`. -/
theorem torusDeriv_lie_eq_zero (R : Type*) [CommRing R] {σ : Type*} (i j : σ) :
    ⁅torusDeriv R i, torusDeriv R j⁆ = 0 := by
  ext f
  rw [Derivation.commutator_apply, ← torusInvariantDeriv_eq_torusDeriv,
    ← torusInvariantDeriv_eq_torusDeriv, ← torusInvariantDeriv_eq_torusDeriv,
    ← torusInvariantDeriv_eq_torusDeriv, torusInvariantDeriv_comm, sub_self]
  rfl

/-- Tangential intertwining (Moonen 1998, §4; EHLS 2020, §3.2): for every block index `i`,
`diagTorusPullback` commutes identically with `torusInvariantDeriv`. -/
theorem diagPullback_invariantDeriv_block (r s : ℕ) {R : Type*} [CommRing R]
    (i : (Fin r × Fin s) ⊕ (Fin s × Fin r))
    (f : MvPowerSeries ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) R) :
    diagTorusPullback r s (torusInvariantDeriv (doublingBlockEmb r s i) f) =
      torusInvariantDeriv i (diagTorusPullback r s f) := by
  ext m
  rw [coeff_diagTorusPullback, coeff_torusInvariantDeriv, coeff_torusInvariantDeriv,
    coeff_diagTorusPullback, coeff_diagTorusPullback]
  have hsingle :
      Finsupp.embDomain (doublingBlockEmb r s) m + Finsupp.single (doublingBlockEmb r s i) 1 =
        Finsupp.embDomain (doublingBlockEmb r s) (m + Finsupp.single i 1) := by
    rw [Finsupp.embDomain_add, Finsupp.embDomain_single]
  rw [hsingle, Finsupp.embDomain_apply_self]

/-- Explicit intertwining on both Serre-Tate blocks `(inl a, inr b)` and `(inr b, inl a)`. -/
theorem diagTorusPullback_deriv_blocks (r s : ℕ) {R : Type*} [CommRing R]
    (a : Fin r) (b : Fin s) (f : MvPowerSeries ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) R) :
    diagTorusPullback r s (torusInvariantDeriv (Sum.inl a, Sum.inr b) f) =
        torusInvariantDeriv (Sum.inl (a, b)) (diagTorusPullback r s f) ∧
      diagTorusPullback r s (torusInvariantDeriv (Sum.inr b, Sum.inl a) f) =
        torusInvariantDeriv (Sum.inr (b, a)) (diagTorusPullback r s f) :=
  ⟨diagPullback_invariantDeriv_block r s (Sum.inl (a, b)) f,
    diagPullback_invariantDeriv_block r s (Sum.inr (b, a)) f⟩

/-- Stability of `RingHom.ker (diagTorusPullback r s)` under tangential invariant derivations. -/
theorem ker_pullback_tangential_stable (r s : ℕ) {R : Type*} [CommRing R]
    (i : (Fin r × Fin s) ⊕ (Fin s × Fin r))
    {f : MvPowerSeries ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) R}
    (hf : f ∈ RingHom.ker (diagTorusPullback r s (R := R)).toRingHom) :
    torusInvariantDeriv (doublingBlockEmb r s i) f ∈
      RingHom.ker (diagTorusPullback r s (R := R)).toRingHom := by
  have hf' : diagTorusPullback r s f = 0 := hf
  rw [RingHom.mem_ker]
  change diagTorusPullback r s (torusInvariantDeriv (doublingBlockEmb r s i) f) = 0
  rw [diagPullback_invariantDeriv_block, hf', map_zero]

/-- Normal-jet extraction: pulling back `torusInvariantDeriv (offDiagEmb r s j) f` extracts
the linear normal Taylor coefficient along `Finsupp.single (offDiagEmb r s j) 1`. -/
theorem coeff_pullback_offDiag_deriv (r s : ℕ) {R : Type*} [CommRing R]
    (j : (Fin r × Fin r) ⊕ (Fin s × Fin s))
    (f : MvPowerSeries ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) R)
    (m : ((Fin r × Fin s) ⊕ (Fin s × Fin r)) →₀ ℕ) : MvPowerSeries.coeff m
        (diagTorusPullback r s (torusInvariantDeriv (offDiagEmb r s j) f)) = MvPowerSeries.coeff
        (Finsupp.embDomain (doublingBlockEmb r s) m +
          Finsupp.single (offDiagEmb r s j) 1) f := by
  rw [coeff_diagTorusPullback, coeff_torusInvariantDeriv, embDomain_isBlockSupported r s m j,
    Nat.cast_zero, zero_add, mul_one, mul_zero, add_zero]

/-- Normal off-diagonal jet evaluation on `X (offDiagEmb r s j)` equals `1` after pullback. -/
theorem diagTorusPullback_deriv_offDiag_X (r s : ℕ) {R : Type*} [CommRing R]
    (j : (Fin r × Fin r) ⊕ (Fin s × Fin s)) : diagTorusPullback r s
      (torusInvariantDeriv (offDiagEmb r s j) (MvPowerSeries.X (offDiagEmb r s j) :
          MvPowerSeries ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) R)) = 1 := by
  rw [torusInvariantDeriv_X_self, map_add, map_one, diagTorusPullback_X_offDiag, add_zero]

/-! ### 5. Iterated Katz-Mahler Operators, Torus Characters, and Doubling Jet Terms -/

/-- Pairwise commutativity of powers `(torusInvariantDeriv i) ^ (κ i)` on `Finset.univ`. -/
theorem pairwise_commute_deriv_pow {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    (κ : σ →₀ ℕ) : (↑(Finset.univ : Finset σ) : Set σ).Pairwise
      (Function.onFun Commute (fun i => (torusInvariantDeriv (R := R) i) ^ (κ i))) :=
  fun i _ j _ _ => (commute_torusInvariantDeriv i j).pow_pow (κ i) (κ j)

/-- Iterated Katz-Mahler operator `θ^κ = ∏_i θ_i^{κ_i}` on `MvPowerSeries σ R` for `κ : σ →₀ ℕ`. -/
noncomputable def iteratedTorusDeriv {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    (κ : σ →₀ ℕ) : MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R :=
  Finset.univ.noncommProd (fun i => (torusInvariantDeriv (R := R) i) ^ (κ i))
    (pairwise_commute_deriv_pow κ)

/-- Zeroth-order iterated Serre-Tate operator `iteratedTorusDeriv 0` is `LinearMap.id`. -/
@[scoped simp] theorem iteratedTorusDeriv_zero {R : Type*} [CommRing R] {σ : Type*}
    [Fintype σ] : iteratedTorusDeriv (0 : σ →₀ ℕ) =
      (LinearMap.id : MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R) := by
  unfold iteratedTorusDeriv
  rw [Finset.noncommProd_eq_pow_card _ _ _ 1]
  · exact one_pow _
  · intro i _
    simp

/-- Multi-order composition law `θ^{κ₁ + κ₂} = θ^{κ₁} ∘ₗ θ^{κ₂}` for `iteratedTorusDeriv`. -/
theorem iteratedTorusDeriv_add {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    (κ₁ κ₂ : σ →₀ ℕ) : iteratedTorusDeriv (κ₁ + κ₂) =
      (iteratedTorusDeriv (R := R) κ₁).comp (iteratedTorusDeriv κ₂) := by
  unfold iteratedTorusDeriv
  have hfg :
      ∀ x ∈ (Finset.univ : Finset σ), (torusInvariantDeriv (R := R) x) ^ ((κ₁ + κ₂) x) =
          ((fun i => (torusInvariantDeriv (R := R) i) ^ (κ₁ i)) *
            (fun i => (torusInvariantDeriv (R := R) i) ^ (κ₂ i))) x := by
    intro x _
    simp [pow_add]
  rw [Finset.noncommProd_congr rfl hfg]
  have hcomm_gf :
      (↑(Finset.univ : Finset σ) : Set σ).Pairwise fun x y =>
        Commute ((torusInvariantDeriv (R := R) x) ^ (κ₂ x))
          ((torusInvariantDeriv (R := R) y) ^ (κ₁ y)) :=
    fun x _ y _ _ => (commute_torusInvariantDeriv x y).pow_pow (κ₂ x) (κ₁ y)
  rw [Finset.noncommProd_mul_distrib _ _ (pairwise_commute_deriv_pow κ₁)
    (pairwise_commute_deriv_pow κ₂) hcomm_gf]
  rfl

/-- Single-index evaluation `iteratedTorusDeriv (single idx k) = (torusInvariantDeriv idx) ^ k`. -/
@[scoped simp] theorem iteratedTorusDeriv_single {R : Type*} [CommRing R] {σ : Type*}
    [Fintype σ] (idx : σ) (k : ℕ) :
    iteratedTorusDeriv (Finsupp.single idx k) = (torusInvariantDeriv (R := R) idx) ^ k := by
  classical
  unfold iteratedTorusDeriv
  rw [← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ idx)]
  have hcomm_erase :
      (↑(Finset.univ.erase idx) : Set σ).Pairwise
        (Function.onFun Commute
          (fun i => (torusInvariantDeriv (R := R) i) ^ (Finsupp.single idx k i))) :=
    fun x hx y hy hxy => pairwise_commute_deriv_pow (Finsupp.single idx k)
        (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy
  have herase :
      (Finset.univ.erase idx).noncommProd
          (fun i => (torusInvariantDeriv (R := R) i) ^ (Finsupp.single idx k i))
          hcomm_erase = 1 := by
    rw [Finset.noncommProd_eq_pow_card _ _ _ 1]
    · exact one_pow _
    · intro j hj
      simp [Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1]
  rw [herase, mul_one, Finsupp.single_eq_same]

/-- Surjectivity of `iteratedTorusDeriv 0` as a positive operator-level producer. -/
theorem iteratedTorusDeriv_zero_surjective {R : Type*} [CommRing R] {σ : Type*} [Fintype σ] :
    Function.Surjective (iteratedTorusDeriv (R := R) (0 : σ →₀ ℕ)) := by
  rw [iteratedTorusDeriv_zero]
  exact Function.surjective_id

/-- Single-coordinate `k`-fold intertwining helper for `diagTorusPullback`. -/
private theorem diagTorusPullback_deriv_pow_block (r s : ℕ) {R : Type*} [CommRing R]
    (i : (Fin r × Fin s) ⊕ (Fin s × Fin r)) (k : ℕ)
    (f : MvPowerSeries ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) R) :
    diagTorusPullback r s (((torusInvariantDeriv (doublingBlockEmb r s i)) ^ k) f) =
      ((torusInvariantDeriv i) ^ k) (diagTorusPullback r s f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, diagPullback_invariantDeriv_block, ih,
      pow_succ', mul_apply_eq_comp]

/-- Iterated Katz-Mahler intertwining (EHLS 2020, §3.2): pulling back `θ^{ι_* κ}` along
`diagTorusPullback` equals applying `θ^κ` after pullback. -/
theorem diagPullback_iteratedTorusDeriv (r s : ℕ) {R : Type*} [CommRing R]
    (κ : ((Fin r × Fin s) ⊕ (Fin s × Fin r)) →₀ ℕ)
    (f : MvPowerSeries ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) R) : diagTorusPullback r s
        (iteratedTorusDeriv (Finsupp.embDomain (doublingBlockEmb r s) κ) f) =
      iteratedTorusDeriv κ (diagTorusPullback r s f) := by
  classical
  induction κ using Finsupp.induction generalizing f with
  | zero => simp
  | single_add i k κ' _ _ ih =>
    rw [Finsupp.embDomain_add, Finsupp.embDomain_single, iteratedTorusDeriv_add,
      iteratedTorusDeriv_add, LinearMap.comp_apply, LinearMap.comp_apply,
      iteratedTorusDeriv_single, iteratedTorusDeriv_single,
      diagTorusPullback_deriv_pow_block, ih]

/-- Origin Mahler-Taylor functional `f ↦ constantCoeff (iteratedTorusDeriv κ f)` at `T = 0`. -/
noncomputable def mahlerOriginJet {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
    (κ : σ →₀ ℕ) : MvPowerSeries σ R →ₗ[R] R :=
  (MvPowerSeries.coeff (R := R) 0).comp (iteratedTorusDeriv κ)

/-- Unfolding `mahlerOriginJet κ f` as `constantCoeff (iteratedTorusDeriv κ f)`. -/
@[scoped simp] theorem mahlerOriginJet_apply {R : Type*} [CommRing R] {σ : Type*}
    [Fintype σ] (κ : σ →₀ ℕ) (f : MvPowerSeries σ R) :
    mahlerOriginJet κ f = MvPowerSeries.constantCoeff (iteratedTorusDeriv κ f) := rfl

/-- Surjectivity of `mahlerOriginJet 0` onto `R`. -/
theorem mahlerOriginJet_zero_surjective {R : Type*} [CommRing R] {σ : Type*} [Fintype σ] :
    Function.Surjective (mahlerOriginJet (R := R) (0 : σ →₀ ℕ)) :=
  fun r => ⟨MvPowerSeries.C r, by simp⟩

/-- Doubling Eisenstein origin-jet restriction theorem (Eischen-Harris-Li-Skinner 2020, §3.2):
evaluating `θ^{ι_*(κ)} f` at `T_amb = 0` equals evaluating `θ^κ (ι^* f)` at `(T^(1), T^(2)) =
0`. -/
theorem mahlerOriginJet_doubling_pullback (r s : ℕ) {R : Type*} [CommRing R]
    (κ : ((Fin r × Fin s) ⊕ (Fin s × Fin r)) →₀ ℕ)
    (f : MvPowerSeries ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) R) :
    mahlerOriginJet (Finsupp.embDomain (doublingBlockEmb r s) κ) f =
      mahlerOriginJet κ (diagTorusPullback r s f) := by
  rw [mahlerOriginJet_apply, mahlerOriginJet_apply, ← constantCoeff_diagTorusPullback r s,
    diagPullback_iteratedTorusDeriv]

/-- Multivariate formal torus character power series `χ_ν(T) = ∏_i (1 + X_i)^{ν_i}`. -/
noncomputable def torusCharSeries {R : Type*} [CommRing R] {σ : Type*} (ν : σ →₀ ℕ) :
    MvPowerSeries σ R := ν.prod (fun idx n => (1 + MvPowerSeries.X idx) ^ n)

/-- Trivial character weight `0` yields `torusCharSeries 0 = 1`. -/
@[scoped simp] theorem torusCharSeries_zero {R : Type*} [CommRing R] {σ : Type*} :
    torusCharSeries (0 : σ →₀ ℕ) = (1 : MvPowerSeries σ R) := Finsupp.prod_zero_index

/-- Single-coordinate character weight `single idx n` yields `(1 + X idx) ^ n`. -/
@[scoped simp] theorem torusCharSeries_single {R : Type*} [CommRing R] {σ : Type*}
    (idx : σ) (n : ℕ) : torusCharSeries (Finsupp.single idx n) =
      (1 + MvPowerSeries.X idx : MvPowerSeries σ R) ^ n :=
  Finsupp.prod_single_index (pow_zero _)

/-- Multiplicativity `χ_{ν₁ + ν₂} = χ_{ν₁} * χ_{ν₂}` of `torusCharSeries`. -/
theorem torusCharSeries_add {R : Type*} [CommRing R] {σ : Type*} (ν₁ ν₂ : σ →₀ ℕ) :
    torusCharSeries (R := R) (ν₁ + ν₂) = torusCharSeries ν₁ * torusCharSeries ν₂ :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

/-- Constant coefficient of `torusCharSeries ν` is `1`, hence `torusCharSeries ν` is a unit. -/
theorem constCoeff_isUnit_torusCharSeries {R : Type*} [CommRing R] {σ : Type*} (ν : σ →₀ ℕ) :
    MvPowerSeries.constantCoeff (torusCharSeries (R := R) ν) = 1 ∧
      IsUnit (torusCharSeries (R := R) ν) := by
  classical
  have hc : MvPowerSeries.constantCoeff (torusCharSeries (R := R) ν) = 1 := by
    induction ν using Finsupp.induction with
    | zero => simp
    | single_add idx n ν' _ _ ih =>
      rw [torusCharSeries_add, torusCharSeries_single, map_mul, ih, mul_one, map_pow]
      simp
  exact ⟨hc, (MvPowerSeries.isUnit_iff_constantCoeff).mpr (hc ▸ isUnit_one)⟩

/-- Pullback of `torusCharSeries ν` along `diagTorusPullback` is `torusCharSeries (ι^* ν)`. -/
theorem diagTorusPullback_torusCharSeries (r s : ℕ) {R : Type*} [CommRing R]
    (ν : ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) →₀ ℕ) :
    diagTorusPullback r s (torusCharSeries (R := R) ν) =
      torusCharSeries (blockExpPullback r s ν) := by
  classical
  have hadd : ∀ e₁ e₂ : ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) →₀ ℕ,
      blockExpPullback r s (e₁ + e₂) = blockExpPullback r s e₁ + blockExpPullback r s e₂ :=
    fun _ _ => Finsupp.ext fun _ => rfl
  induction ν using Finsupp.induction with
  | zero =>
    have h0 : blockExpPullback r s 0 = 0 := Finsupp.ext fun _ => rfl
    rw [h0, torusCharSeries_zero, torusCharSeries_zero, map_one]
  | single_add p n ν' _ _ ih =>
    rw [hadd, torusCharSeries_add, torusCharSeries_add, map_mul, ih]
    congr 1
    rw [torusCharSeries_single, map_pow, map_add, map_one]
    rcases (doublingIndexEquiv r s).surjective p with ⟨i | j, rfl⟩
    · rw [doublingIndexEquiv_inl, diagTorusPullback_X_blockEmb, ← Finsupp.embDomain_single,
        blockExpPullback_embDomain, torusCharSeries_single]
    · have h0 : blockExpPullback r s (Finsupp.single (offDiagEmb r s j) n) = 0 := by
        refine Finsupp.ext fun i => ?_
        rw [blockExpPullback_apply, Finsupp.zero_apply]
        exact Finsupp.single_eq_of_ne
          (fun h => offDiagEmb_notMem_range_block r s j ⟨i, h⟩)
      rw [doublingIndexEquiv_inr, diagTorusPullback_X_offDiag, add_zero, one_pow, h0,
        torusCharSeries_zero]

/-- Eigenfunction law `torusInvariantDeriv idx (torusCharSeries ν) = ν idx • torusCharSeries ν`. -/
theorem invariantDeriv_torusCharSeries {R : Type*} [CommRing R] {σ : Type*}
    (idx : σ) (ν : σ →₀ ℕ) : torusInvariantDeriv idx (torusCharSeries (R := R) ν) =
      (ν idx : R) • torusCharSeries ν := by
  classical
  induction ν using Finsupp.induction with
  | zero => simp
  | single_add j n ν' hj _ ih =>
    have hνj : ν' j = 0 := Finsupp.notMem_support_iff.mp hj
    rw [torusCharSeries_add, torusCharSeries_single, torusInvariantDeriv_mul, ih]
    by_cases hji : j = idx
    · subst hji
      rw [torusInvariantDeriv_one_add_X_pow, hνj, Nat.cast_zero, zero_smul, mul_zero,
        add_zero, Finsupp.add_apply, Finsupp.single_eq_same, hνj, add_zero, smul_mul_assoc]
    · rw [torusInvariantDeriv_one_add_X_pow_of_ne hji, zero_mul, zero_add,
        Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hji), zero_add, mul_smul_comm]

/-- Iterated Katz-Mahler spectral formula on `torusCharSeries ν` and origin evaluation via
`mahlerOriginJet κ` at `T = 0`. -/
theorem iteratedDeriv_jet_torusCharSeries {R : Type*} [CommRing R] {σ : Type*}
    [Fintype σ] (κ ν : σ →₀ ℕ) : iteratedTorusDeriv κ (torusCharSeries (R := R) ν) =
        (κ.prod (fun idx k => (ν idx : R) ^ k)) • torusCharSeries ν ∧
      mahlerOriginJet κ (torusCharSeries (R := R) ν) =
        κ.prod (fun idx k => (ν idx : R) ^ k) := by
  classical
  have hiter :
      iteratedTorusDeriv κ (torusCharSeries (R := R) ν) =
        (κ.prod (fun idx k => (ν idx : R) ^ k)) • torusCharSeries ν := by
    induction κ using Finsupp.induction with
    | zero => simp
    | single_add idx k κ' _ _ ih =>
      rw [iteratedTorusDeriv_add, LinearMap.comp_apply, ih, map_smul, iteratedTorusDeriv_single,
        Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (h := fun x m => (ν x : R) ^ m) (pow_zero _)]
      have hpow :
          ∀ m : ℕ, ((torusInvariantDeriv idx) ^ m) (torusCharSeries (R := R) ν) =
              ((ν idx : R) ^ m) • torusCharSeries ν := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm => rw [pow_succ', mul_apply_eq_comp, ihm, map_smul,
            invariantDeriv_torusCharSeries, smul_smul, pow_succ]
      rw [hpow k, smul_comm, smul_smul]
  refine ⟨hiter, ?_⟩
  rw [mahlerOriginJet_apply, hiter, MvPowerSeries.constantCoeff_smul,
    (constCoeff_isUnit_torusCharSeries ν).1, smul_eq_mul, mul_one]

/-- Differential jet specification `(κ^(1), κ^(2), w)` on `Sh(GU(r, s)) × Sh(GU(s, r))` pairing
derivation orders on both diagonal blocks with an integer Eisenstein weight shift `w ∈ ℤ`
(Eischen-Harris-Li-Skinner 2020, §3.2). -/
structure DoublingJetTerm (r s : ℕ) where
  /-- Tangential derivation orders `κ^(1)_{a,b}` on the first `r × s` Serre-Tate block. -/
  firstOrder : Fin r × Fin s → ℕ
  /-- Tangential derivation orders `κ^(2)_{b,a}` on the second `s × r` Serre-Tate block. -/
  secondOrder : Fin s × Fin r → ℕ
  /-- Arithmetic automorphic weight shift `w ∈ ℤ`. -/
  weightShift : ℤ

/-- Extensionality for `DoublingJetTerm` across both block order maps and `weightShift`. -/
@[scoped ext] theorem doublingJetTerm_ext {r s : ℕ} {J₁ J₂ : DoublingJetTerm r s}
    (h₁ : DoublingJetTerm.firstOrder J₁ = DoublingJetTerm.firstOrder J₂)
    (h₂ : DoublingJetTerm.secondOrder J₁ = DoublingJetTerm.secondOrder J₂)
    (hw : DoublingJetTerm.weightShift J₁ = DoublingJetTerm.weightShift J₂) : J₁ = J₂ := by
  cases J₁
  cases J₂
  congr

/-- Conversion of `DoublingJetTerm r s` into `((Fin r × Fin s) ⊕ (Fin s × Fin r)) →₀ ℕ`. -/
noncomputable def jetExpMap {r s : ℕ} (J : DoublingJetTerm r s) :
    ((Fin r × Fin s) ⊕ (Fin s × Fin r)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun
    | Sum.inl p => DoublingJetTerm.firstOrder J p
    | Sum.inr q => DoublingJetTerm.secondOrder J q

/-- Evaluation of `jetExpMap` on the first Serre-Tate block `inl p`. -/
@[scoped simp] theorem jetExpMap_inl {r s : ℕ} (J : DoublingJetTerm r s) (p : Fin r × Fin s) :
    jetExpMap J (Sum.inl p) = DoublingJetTerm.firstOrder J p := rfl

/-- Evaluation of `jetExpMap` on the second Serre-Tate block `inr q`. -/
@[scoped simp] theorem jetExpMap_inr {r s : ℕ} (J : DoublingJetTerm r s) (q : Fin s × Fin r) :
    jetExpMap J (Sum.inr q) = DoublingJetTerm.secondOrder J q := rfl

/-- Total differential order `∑ κ^(1)_{a,b} + ∑ κ^(2)_{b,a}` of a `DoublingJetTerm`. -/
def jetTotalOrder {r s : ℕ} (J : DoublingJetTerm r s) : ℕ :=
  (∑ p : Fin r × Fin s, DoublingJetTerm.firstOrder J p) +
    (∑ q : Fin s × Fin r, DoublingJetTerm.secondOrder J q)

/-- Nondegeneracy predicate on `DoublingJetTerm` requiring non-constant blocks and `1 ≤
weightShift`. -/
def IsNondegenJet {r s : ℕ} (J : DoublingJetTerm r s) : Prop :=
  (∃ p₁ p₂ : Fin r × Fin s, DoublingJetTerm.firstOrder J p₁ ≠ DoublingJetTerm.firstOrder J p₂) ∧
    (∃ q₁ q₂ : Fin s × Fin r,
      DoublingJetTerm.secondOrder J q₁ ≠ DoublingJetTerm.secondOrder J q₂) ∧
    1 ≤ DoublingJetTerm.weightShift J

/-- Primary non-constant ground `DoublingJetTerm` at canonical signature `(r, s) = (2, 3)`. -/
def primaryJetTerm : DoublingJetTerm 2 3 :=
  ⟨fun p => p.1.val + 2 * p.2.val + 1, fun q => 3 * q.1.val + q.2.val + 2, 4⟩

/-- Shifted non-constant ground `DoublingJetTerm` at canonical signature `(r, s) = (2, 3)`. -/
def shiftedJetTerm : DoublingJetTerm 2 3 :=
  ⟨fun p => 2 * p.1.val + p.2.val + 4, fun q => q.1.val + 4 * q.2.val + 1, 9⟩

/-- Default inhabited instance on `DoublingJetTerm 2 3` pointed at `primaryJetTerm`. -/
scoped instance instInhabitedJet : Inhabited (DoublingJetTerm 2 3) := ⟨primaryJetTerm⟩

/-- The ground differential datum `primaryJetTerm` satisfies `IsNondegenJet`. -/
theorem primaryJetTerm_nondegen : IsNondegenJet primaryJetTerm :=
  ⟨⟨(0, 0), (0, 1), by decide⟩, ⟨(0, 0), (1, 0), by decide⟩, by decide⟩

/-- The shifted ground differential datum `shiftedJetTerm` satisfies `IsNondegenJet`. -/
theorem shiftedJetTerm_nondegen : IsNondegenJet shiftedJetTerm :=
  ⟨⟨(0, 0), (1, 0), by decide⟩, ⟨(0, 0), (0, 1), by decide⟩, by decide⟩

/-- Positivity and distinctness of all fields and orders on `primaryJetTerm` and
`shiftedJetTerm`. -/
theorem ground_jetTerms_strict_bounds : 0 < DoublingJetTerm.firstOrder primaryJetTerm (0, 0) ∧
      0 < DoublingJetTerm.secondOrder primaryJetTerm (0, 0) ∧
      DoublingJetTerm.weightShift primaryJetTerm < DoublingJetTerm.weightShift shiftedJetTerm ∧
      jetTotalOrder primaryJetTerm < jetTotalOrder shiftedJetTerm := by decide

/-- Nonemptiness of the multi-index support of `jetExpMap primaryJetTerm`. -/
theorem primaryJetTerm_support_nonempty : (jetExpMap primaryJetTerm).support.Nonempty := by
  refine ⟨Sum.inl (0, 0), ?_⟩
  rw [Finsupp.mem_support_iff, jetExpMap_inl]
  decide

/-- Doubling Eisenstein jet pullback identity specialized to any `DoublingJetTerm r s`. -/
theorem doublingJetTerm_pullback_eq (r s : ℕ) {R : Type*} [CommRing R] (J : DoublingJetTerm r s)
    (f : MvPowerSeries ((Fin r ⊕ Fin s) × (Fin r ⊕ Fin s)) R) :
    mahlerOriginJet (Finsupp.embDomain (doublingBlockEmb r s) (jetExpMap J)) f =
      mahlerOriginJet (jetExpMap J) (diagTorusPullback r s f) :=
  mahlerOriginJet_doubling_pullback r s (jetExpMap J) f

/-! ### 6. Sharpness of Tangentiality, Prime Subtorus Kernel, and Cocharacter Saturation -/

/-- Off-diagonal coordinate series `X (inl 0, inl 1)` on the ambient `(2, 2)` doubling formal
torus over `ℚ` demonstrating non-commutativity of normal derivations with `diagTorusPullback`. -/
noncomputable def offDiagCoord : MvPowerSeries ((Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)) ℚ :=
  MvPowerSeries.X (Sum.inl 0, Sum.inl 1)

/-- The shifted series `1 + offDiagCoord` is a unit in the ambient `(2, 2)` power series ring. -/
theorem isUnit_one_add_offDiagCoord : IsUnit (1 + offDiagCoord) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  simp [offDiagCoord]

/-- Sharpness of tangentiality in `diagPullback_invariantDeriv_block` at `(2, 2)` over `ℚ`:
`offDiagCoord` pulls back to `0`, while normal derivation before pullback gives `1 ≠ 0`. -/
theorem offDiag_deriv_pullback_noncomm : diagTorusPullback 2 2 offDiagCoord = 0 ∧
      diagTorusPullback 2 2 (torusInvariantDeriv (Sum.inl 0, Sum.inl 1) offDiagCoord) = 1 ∧
      diagTorusPullback 2 2 (torusInvariantDeriv (Sum.inl 0, Sum.inl 1) offDiagCoord) ≠ 0 := by
  have h1 :
      diagTorusPullback 2 2
        (torusInvariantDeriv (Sum.inl 0, Sum.inl 1) offDiagCoord) = 1 :=
    diagTorusPullback_deriv_offDiag_X 2 2 (Sum.inl (0, 1))
  refine ⟨diagTorusPullback_X_offDiag 2 2 (Sum.inl (0, 1)), h1, ?_⟩
  rw [h1]
  exact one_ne_zero

/-- Principal ideal in the ambient `(2, 2)` power series ring over `ℚ` generated by the product
`X (inl 0, inr 0) * X (inr 0, inl 0)` of two distinct block coordinates. -/
noncomputable def crossBlockIdeal :
    Ideal (MvPowerSeries ((Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)) ℚ) :=
  Ideal.span
    {MvPowerSeries.X (Sum.inl 0, Sum.inr 0) * MvPowerSeries.X (Sum.inr 0, Sum.inl 0)}

/-- Membership of the defining product generator in `crossBlockIdeal`. -/
theorem generator_mem_crossBlockIdeal : (MvPowerSeries.X (Sum.inl 0, Sum.inr 0) *
      MvPowerSeries.X (Sum.inr 0, Sum.inl 0) :
        MvPowerSeries ((Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)) ℚ) ∈ crossBlockIdeal :=
  Ideal.subset_span (Set.mem_singleton _)

/-- Sharpness of subtorus irreducibility: unlike `RingHom.ker (diagTorusPullback 2 2)` which is
prime over `ℚ`, the reducible cross-block product ideal `crossBlockIdeal` is not prime. -/
theorem crossBlockIdeal_not_prime :
    (RingHom.ker (diagTorusPullback 2 2 (R := ℚ)).toRingHom).IsPrime ∧
      ¬ crossBlockIdeal.IsPrime := by
  refine ⟨ker_diagTorusPullback_isPrime 2 2, fun hprime => ?_⟩
  let u : (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2) := (Sum.inl 0, Sum.inr 0)
  let v : (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2) := (Sum.inr 0, Sum.inl 0)
  have huv : u ≠ v := by decide
  rcases hprime.mem_or_mem generator_mem_crossBlockIdeal with hu | hv
  · rw [crossBlockIdeal, Ideal.mem_span_singleton] at hu
    rcases hu with ⟨h, hh⟩
    have hcoeff := congrArg (MvPowerSeries.coeff (Finsupp.single u 1)) hh
    rw [MvPowerSeries.coeff_index_single_self_X] at hcoeff
    have hrhs : MvPowerSeries.X u * MvPowerSeries.X v * h =
        MvPowerSeries.X v * (MvPowerSeries.X u * h) := by ring
    rw [hrhs, MvPowerSeries.X_def v, MvPowerSeries.coeff_monomial_mul] at hcoeff
    have hnotle : ¬ Finsupp.single v 1 ≤ Finsupp.single u 1 := fun hle => by
      have h1 : 1 ≤ (Finsupp.single u 1) v := by simpa using hle v
      rw [Finsupp.single_eq_of_ne huv.symm] at h1
      omega
    rw [ite_eq_right hnotle] at hcoeff
    exact one_ne_zero hcoeff
  · rw [crossBlockIdeal, Ideal.mem_span_singleton] at hv
    rcases hv with ⟨h, hh⟩
    have hcoeff := congrArg (MvPowerSeries.coeff (Finsupp.single v 1)) hh
    rw [MvPowerSeries.coeff_index_single_self_X] at hcoeff
    have hrhs : MvPowerSeries.X u * MvPowerSeries.X v * h =
        MvPowerSeries.X u * (MvPowerSeries.X v * h) := by ring
    rw [hrhs, MvPowerSeries.X_def u, MvPowerSeries.coeff_monomial_mul] at hcoeff
    have hnotle : ¬ Finsupp.single u 1 ≤ Finsupp.single v 1 := fun hle => by
      have h1 : 1 ≤ (Finsupp.single v 1) u := by simpa using hle u
      rw [Finsupp.single_eq_of_ne huv] at h1
      omega
    rw [ite_eq_right hnotle] at hcoeff
    exact one_ne_zero hcoeff

/-- Primitive non-constant cocharacter in `range (doublingCocharIncl 2 2 ℤ)` with `(0, 0)`-entry
`1`. -/
def primBlockVec : ((Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)) → ℤ :=
  doublingCocharIncl 2 2 ℤ fun
    | Sum.inl p => (p.1.val : ℤ) + 2 * (p.2.val : ℤ) + 1
    | Sum.inr q => 3 * (q.1.val : ℤ) + (q.2.val : ℤ) + 2

/-- Membership of `primBlockVec` in `LinearMap.range (doublingCocharIncl 2 2 ℤ)`. -/
theorem primBlockVec_mem_cochar_range :
    primBlockVec ∈ LinearMap.range (doublingCocharIncl 2 2 ℤ) := LinearMap.mem_range_self _ _

/-- Index-two scaled doubling cocharacter sublattice `range ((2 : ℤ) • doublingCocharIncl 2 2
ℤ)`. -/
def scaledCocharSubmod : Submodule ℤ (((Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2)) → ℤ) :=
  LinearMap.range ((2 : ℤ) • doublingCocharIncl 2 2 ℤ)

/-- Membership of `(2 : ℤ) • primBlockVec` in `scaledCocharSubmod`. -/
theorem two_smul_primBlockVec_mem_scaled : (2 : ℤ) • primBlockVec ∈ scaledCocharSubmod :=
  ⟨fun
    | Sum.inl p => (p.1.val : ℤ) + 2 * (p.2.val : ℤ) + 1
    | Sum.inr q => 3 * (q.1.val : ℤ) + (q.2.val : ℤ) + 2, rfl⟩

/-- Sharpness of Moonen saturation: scaling the rank-`8` doubling sublattice by `2` destroys
`IsDoublingSaturated` via `(2 : ℤ) • primBlockVec ∈ scaledCocharSubmod`. -/
theorem scaledCocharSubmod_not_saturated : primBlockVec ∉ scaledCocharSubmod ∧
      ¬ IsDoublingSaturated scaledCocharSubmod := by
  have hnotmem : primBlockVec ∉ scaledCocharSubmod := by
    rintro ⟨v, hv⟩
    have hentry := congrFun hv (Sum.inl 0, Sum.inr 0)
    have hprim : primBlockVec (Sum.inl 0, Sum.inr 0) = 1 := rfl
    change 2 * doublingCocharIncl 2 2 ℤ v (Sum.inl 0, Sum.inr 0) =
      primBlockVec (Sum.inl 0, Sum.inr 0) at hentry
    rw [hprim] at hentry
    change 2 * v (Sum.inl (0, 0)) = 1 at hentry
    omega
  exact ⟨hnotmem, fun hsat =>
    hnotmem (hsat 2 primBlockVec (by decide) two_smul_primBlockVec_mem_scaled)⟩

end AlgebraicGeometry.ShimuraVarieties.DiagonalPullbackTorus
