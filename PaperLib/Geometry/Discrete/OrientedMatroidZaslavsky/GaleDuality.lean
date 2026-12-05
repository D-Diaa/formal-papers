module

public import PaperLib.Combinatorics.OrientedMatroid.Chirotope
public import PaperLib.Combinatorics.OrientedMatroid.VectorMatroid
public import PaperLib.Geometry.Discrete.OrientedMatroidZaslavsky.CovectorOrthogonality

import PaperLib.Combinatorics.OrientedMatroid.GaleFan
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Combinatorics.Matroid.Basic
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Init
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gale Duality and Realizable Covector–Circuit Duality

This module develops oriented-matroid Gale duality under standard Lean axioms over canonical
`Mathlib` and `PaperLib` carriers:
(1) primal–dual subspace duality (`rowSpanSubspace`, `kerSubspace`), rank complementarity, matrix
circuits, positive circuits, and cocircuits (`IsMatrixCircuit`, `IsMatrixPosCircuit`,
`IsMatrixCocircuit`), and existence of positive matrix circuits inside nonnegative kernel vectors
(`exists_isMatrixPosCircuit_support_subset`);
(2) signed-circuit/cocircuit characterizations (`sign_mulVec_of_isVectorSignedCircuit`,
`vectorSignedMatroid_isCircuit_iff_exists_matrix_isCircuit`,
`isSignedCocircuit_vectorSignedMatroid_iff`), realizable covector–orthogonal-covector equality
(`subspaceCovectors_rowSpanSubspace_eq_orthogonalCovectors`), and Gale-dual covector, signed
circuit/cocircuit, and chirotope sign duality (`galeTransform_covector_circuit_duality`);
(3) a concrete `Fin 3` positive witness instantiating `galeTransform_covector_circuit_duality`
over `ℚ` (`exists_galeTransform_covector_circuit_duality_finThree`).
-/

public section

namespace Combinatorics.ZaslavskyWhitneyEdmonds

open Matrix
open PaperLib (CovectorComplex)

/-! ### 1. Primal–Dual Subspaces and Matrix Circuits / Cocircuits -/

section SubspaceDuality

/-- The row-span subspace of a matrix `A : Matrix (Fin r) (Fin m) K` in `Fin m → K`. -/
def rowSpanSubspace {K : Type*} [Semiring K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) : Submodule K (Fin m → K) :=
  Submodule.span K (Set.range A.row)

theorem rowSpanSubspace_def {K : Type*} [Semiring K] {r m : ℕ} (A : Matrix (Fin r) (Fin m) K) :
    rowSpanSubspace A = Submodule.span K (Set.range A.row) := by rfl

@[simp] theorem mem_rowSpanSubspace_iff {K : Type*} [Semiring K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (v : Fin m → K) :
    v ∈ rowSpanSubspace A ↔ v ∈ Submodule.span K (Set.range A.row) := by rfl

/-- Membership in `rowSpanSubspace A` characterized via `Aᵀ *ᵥ y`. -/
theorem mem_rowSpanSubspace_iff_exists_transpose_mulVec {K : Type*} [CommSemiring K]
    {r m : ℕ} (A : Matrix (Fin r) (Fin m) K) (v : Fin m → K) :
    v ∈ rowSpanSubspace A ↔ ∃ y : Fin r → K, Aᵀ *ᵥ y = v := by
  rw [mem_rowSpanSubspace_iff, Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun y ↦ ?_
  have heq : Aᵀ *ᵥ y = ∑ i : Fin r, y i • A.row i := by
    ext j
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, Matrix.row_apply,
      smul_eq_mul, mul_comm]
  rw [heq]

/-- The kernel subspace `LinearMap.ker A.mulVecLin` of a matrix `A : Matrix (Fin r) (Fin m) K`. -/
def kerSubspace {K : Type*} [CommSemiring K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) : Submodule K (Fin m → K) :=
  LinearMap.ker A.mulVecLin

theorem kerSubspace_def {K : Type*} [CommSemiring K] {r m : ℕ} (A : Matrix (Fin r) (Fin m) K) :
    kerSubspace A = LinearMap.ker A.mulVecLin := by rfl

@[simp] theorem mem_kerSubspace_iff {K : Type*} [CommSemiring K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (v : Fin m → K) :
    v ∈ kerSubspace A ↔ A *ᵥ v = 0 := by
  rw [kerSubspace_def, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- Under `IsGaleTransform A B` (`r + n = m`), `rowSpanSubspace B = kerSubspace A`. -/
theorem IsGaleTransform.rowSpanSubspace_eq_kerSubspace {K : Type*} [Field K] {r n m : ℕ}
    (hm : r + n = m) {A : Matrix (Fin r) (Fin m) K} {B : Matrix (Fin n) (Fin m) K}
    (hAB : OrientedMatroid.IsGaleTransform A B) : rowSpanSubspace B = kerSubspace A :=
  ((OrientedMatroid.isGaleTransform_iff_span_row_eq_ker hm hAB.1 B).mp hAB).2

/-- Symmetric Gale-dual subspace equality: `rowSpanSubspace A = kerSubspace B`. -/
theorem IsGaleTransform.rowSpanSubspace_left_eq_kerSubspace {K : Type*} [Field K] {r n m : ℕ}
    (hm : r + n = m) {A : Matrix (Fin r) (Fin m) K} {B : Matrix (Fin n) (Fin m) K}
    (hAB : OrientedMatroid.IsGaleTransform A B) : rowSpanSubspace A = kerSubspace B :=
  IsGaleTransform.rowSpanSubspace_eq_kerSubspace (by omega : n + r = m) hAB.symm

/-- Dimension of `rowSpanSubspace A` under `IsGaleTransform A B`. -/
theorem IsGaleTransform.finrank_rowSpanSubspace_left {K : Type*} [Field K] {r n m : ℕ}
    {A : Matrix (Fin r) (Fin m) K} {B : Matrix (Fin n) (Fin m) K}
    (hAB : OrientedMatroid.IsGaleTransform A B) : Module.finrank K (rowSpanSubspace A) = r := by
  rw [rowSpanSubspace_def, ← A.rank_eq_finrank_span_row, hAB.1]

/-- Dimension of `rowSpanSubspace B` under `IsGaleTransform A B`. -/
theorem IsGaleTransform.finrank_rowSpanSubspace_right {K : Type*} [Field K] {r n m : ℕ}
    {A : Matrix (Fin r) (Fin m) K} {B : Matrix (Fin n) (Fin m) K}
    (hAB : OrientedMatroid.IsGaleTransform A B) : Module.finrank K (rowSpanSubspace B) = n :=
  IsGaleTransform.finrank_rowSpanSubspace_left hAB.symm

/-- Rank complementarity `finrank (rowSpanSubspace A) + finrank (rowSpanSubspace B) = m`. -/
theorem IsGaleTransform.finrank_rowSpanSubspace_add {K : Type*} [Field K] {r n m : ℕ}
    (hm : r + n = m) {A : Matrix (Fin r) (Fin m) K} {B : Matrix (Fin n) (Fin m) K}
    (hAB : OrientedMatroid.IsGaleTransform A B) :
    Module.finrank K (rowSpanSubspace A) + Module.finrank K (rowSpanSubspace B) = m := by
  rw [IsGaleTransform.finrank_rowSpanSubspace_left hAB,
    IsGaleTransform.finrank_rowSpanSubspace_right hAB, hm]

/-- Full dimension complementarity triple for `rowSpanSubspace A` and `rowSpanSubspace B`. -/
theorem IsGaleTransform.finrank_rowSpanSubspace {K : Type*} [Field K] {r n m : ℕ}
    (hm : r + n = m) {A : Matrix (Fin r) (Fin m) K} {B : Matrix (Fin n) (Fin m) K}
    (hAB : OrientedMatroid.IsGaleTransform A B) :
    Module.finrank K (rowSpanSubspace A) = r ∧
      Module.finrank K (rowSpanSubspace B) = n ∧
      Module.finrank K (rowSpanSubspace A) + Module.finrank K (rowSpanSubspace B) = m :=
  ⟨IsGaleTransform.finrank_rowSpanSubspace_left hAB,
    IsGaleTransform.finrank_rowSpanSubspace_right hAB,
    IsGaleTransform.finrank_rowSpanSubspace_add hm hAB⟩

/-- Construct an `OrientedMatroid.SignedSet E` from a sign vector `X : E → SignType`. -/
def ofSignVec {E : Type*} (X : E → SignType) : OrientedMatroid.SignedSet E :=
  ⟨{e | X e = 1}, {e | X e = -1}, Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [Set.mem_ofPred_eq] at h1 h2; rw [h1] at h2; cases h2⟩

theorem ofSignVec_def {E : Type*} (X : E → SignType) :
    ofSignVec X = ⟨{e | X e = 1}, {e | X e = -1}, Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Set.mem_ofPred_eq] at h1 h2; rw [h1] at h2; cases h2⟩ := by rfl

@[simp] theorem ofSignVec_pos {E : Type*} (X : E → SignType) :
    (ofSignVec X).pos = {e | X e = 1} := by rfl

@[simp] theorem ofSignVec_neg {E : Type*} (X : E → SignType) :
    (ofSignVec X).neg = {e | X e = -1} := by rfl

@[simp] theorem ofSignVec_support {E : Type*} (X : E → SignType) :
    (ofSignVec X).support = CovectorComplex.support X := by
  ext e
  simp only [OrientedMatroid.SignedSet.mem_support_iff, ofSignVec_pos, ofSignVec_neg,
    Set.mem_ofPred_eq, CovectorComplex.mem_support]
  cases X e <;> decide

@[simp] theorem toSignVec_ofSignVec {E : Type*} (X : E → SignType) :
    toSignVec (ofSignVec X) = X := by
  ext e; cases h : X e
  · exact toSignVec_apply_notMem (by rw [ofSignVec_support, CovectorComplex.mem_support, h]; simp)
  · exact toSignVec_apply_neg h
  · exact toSignVec_apply_pos h

@[simp] theorem ofSignVec_toSignVec {E : Type*} (S : OrientedMatroid.SignedSet E) :
    ofSignVec (toSignVec S) = S := by
  ext e
  · refine ⟨fun h ↦ by_contra fun hp ↦ ?_, toSignVec_apply_pos⟩
    by_cases hn : e ∈ S.neg
    · rw [ofSignVec_pos, Set.mem_ofPred_eq, toSignVec_apply_neg hn] at h; cases h
    · rw [ofSignVec_pos, Set.mem_ofPred_eq, toSignVec_apply_notMem (fun hx ↦ hx.elim hp hn)] at h
      cases h
  · refine ⟨fun h ↦ by_contra fun hn ↦ ?_, toSignVec_apply_neg⟩
    by_cases hp : e ∈ S.pos
    · rw [ofSignVec_neg, Set.mem_ofPred_eq, toSignVec_apply_pos hp] at h; cases h
    · rw [ofSignVec_neg, Set.mem_ofPred_eq, toSignVec_apply_notMem (fun hx ↦ hx.elim hp hn)] at h
      cases h

/-- A nonzero kernel vector `c` of `A` with inclusion-minimal support. -/
def IsMatrixCircuit {K : Type*} [Semiring K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (c : Fin m → K) : Prop :=
  c ≠ 0 ∧ A *ᵥ c = 0 ∧ ∀ c' : Fin m → K, c' ≠ 0 → A *ᵥ c' = 0 →
    Function.support c' ⊆ Function.support c → Function.support c' = Function.support c

theorem isMatrixCircuit_def {K : Type*} [Semiring K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (c : Fin m → K) :
    IsMatrixCircuit A c = (c ≠ 0 ∧ A *ᵥ c = 0 ∧ ∀ c' : Fin m → K, c' ≠ 0 → A *ᵥ c' = 0 →
      Function.support c' ⊆ Function.support c → Function.support c' = Function.support c) := by rfl

theorem isMatrixCircuit_iff {K : Type*} [Semiring K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (c : Fin m → K) :
    IsMatrixCircuit A c ↔ c ≠ 0 ∧ A *ᵥ c = 0 ∧ ∀ c' : Fin m → K, c' ≠ 0 → A *ᵥ c' = 0 →
      Function.support c' ⊆ Function.support c → Function.support c' = Function.support c := by rfl

/-- A positive matrix circuit: a matrix circuit with entrywise nonnegative coordinates. -/
def IsMatrixPosCircuit {K : Type*} [Semiring K] [PartialOrder K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (c : Fin m → K) : Prop :=
  (∀ i : Fin m, 0 ≤ c i) ∧ IsMatrixCircuit A c

theorem isMatrixPosCircuit_def {K : Type*} [Semiring K] [PartialOrder K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (c : Fin m → K) :
    IsMatrixPosCircuit A c = ((∀ i : Fin m, 0 ≤ c i) ∧ IsMatrixCircuit A c) := by rfl

theorem isMatrixPosCircuit_iff {K : Type*} [Semiring K] [PartialOrder K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (c : Fin m → K) :
    IsMatrixPosCircuit A c ↔ (∀ i : Fin m, 0 ≤ c i) ∧ IsMatrixCircuit A c := by rfl

/-- A nonzero row-span vector `v` of `A` with inclusion-minimal support. -/
def IsMatrixCocircuit {K : Type*} [Semiring K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (v : Fin m → K) : Prop :=
  v ≠ 0 ∧ v ∈ rowSpanSubspace A ∧ ∀ v' : Fin m → K, v' ≠ 0 → v' ∈ rowSpanSubspace A →
    Function.support v' ⊆ Function.support v → Function.support v' = Function.support v

theorem isMatrixCocircuit_def {K : Type*} [Semiring K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (v : Fin m → K) :
    IsMatrixCocircuit A v = (v ≠ 0 ∧ v ∈ rowSpanSubspace A ∧ ∀ v' : Fin m → K, v' ≠ 0 →
      v' ∈ rowSpanSubspace A → Function.support v' ⊆ Function.support v →
        Function.support v' = Function.support v) := by rfl

theorem isMatrixCocircuit_iff {K : Type*} [Semiring K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (v : Fin m → K) :
    IsMatrixCocircuit A v ↔ v ≠ 0 ∧ v ∈ rowSpanSubspace A ∧ ∀ v' : Fin m → K, v' ≠ 0 →
      v' ∈ rowSpanSubspace A → Function.support v' ⊆ Function.support v →
        Function.support v' = Function.support v := by rfl

/-- Under `IsGaleTransform A B` (`r + n = m`), matrix circuits of `A` coincide with matrix
cocircuits of `B`. -/
theorem galeTransform_isCircuit_iff_isCocircuit {K : Type*} [Field K] {r n m : ℕ}
    (hm : r + n = m) {A : Matrix (Fin r) (Fin m) K} {B : Matrix (Fin n) (Fin m) K}
    (hAB : OrientedMatroid.IsGaleTransform A B) (c : Fin m → K) :
    IsMatrixCircuit A c ↔ IsMatrixCocircuit B c := by
  have hsub : ∀ x : Fin m → K, x ∈ rowSpanSubspace B ↔ A *ᵥ x = 0 := fun x ↦ by
    rw [IsGaleTransform.rowSpanSubspace_eq_kerSubspace hm hAB, mem_kerSubspace_iff]
  simp only [isMatrixCircuit_iff, isMatrixCocircuit_iff, hsub]

private lemma exists_circuit_nonneg_on_of_ker {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {r m : ℕ} {A : Matrix (Fin r) (Fin m) K} {S : Set (Fin m)}
    {c : Fin m → K} (hAc : A *ᵥ c = 0) (hnn : ∀ i ∈ S, 0 ≤ c i) (hpos : ∃ e ∈ S, 0 < c e) :
    ∃ c' : Fin m → K, IsMatrixCircuit A c' ∧ (∀ i ∈ S, 0 ≤ c' i) ∧
      (∃ e ∈ S, 0 < c' e) ∧ Function.support c' ⊆ Function.support c := by
  classical
  suffices h : ∀ k : ℕ, ∀ c : Fin m → K, (Function.support c).ncard = k →
      A *ᵥ c = 0 → (∀ i ∈ S, 0 ≤ c i) → (∃ e ∈ S, 0 < c e) →
      ∃ c' : Fin m → K, IsMatrixCircuit A c' ∧ (∀ i ∈ S, 0 ≤ c' i) ∧
        (∃ e ∈ S, 0 < c' e) ∧ Function.support c' ⊆ Function.support c from
    h (Function.support c).ncard c rfl hAc hnn hpos
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
    intro c hk hAc hnn ⟨e₀, he₀S, he₀_pos⟩
    by_cases hcirc : IsMatrixCircuit A c
    · exact ⟨c, hcirc, hnn, ⟨e₀, he₀S, he₀_pos⟩, Set.Subset.rfl⟩
    · rw [isMatrixCircuit_iff] at hcirc; push Not at hcirc
      obtain ⟨d, hd0, hAd, hd_sub, hd_ne⟩ := hcirc (fun h0 ↦ he₀_pos.ne' (congr_fun h0 e₀)) hAc
      have hd_ssub : Function.support d ⊂ Function.support c :=
        Set.ssubset_iff_subset_ne.mpr ⟨hd_sub, hd_ne⟩
      have mk_ssub : ∀ (d' : Fin m → K) (t : K) (i₀ : Fin m),
          Function.support d' ⊆ Function.support c → c i₀ ≠ 0 → c i₀ - t * d' i₀ = 0 →
          Function.support (c - t • d') ⊂ Function.support c := fun d' t i₀ hsub hci0 hz ↦
        Set.ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ by_contra fun hic ↦ hi <| by
          simp [Function.notMem_support.mp hic,
            Function.notMem_support.mp fun hd ↦ hic (hsub hd)],
          fun heq ↦ (heq ▸ hci0 : i₀ ∈ Function.support (c - t • d')) (by simpa using hz)⟩
      by_cases hSzero : ∀ i ∈ S, d i = 0
      · obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hd0
        let t := c z₀ / d z₀; let c₁ := c - t • d
        have hssub := mk_ssub d t z₀ hd_sub (hd_sub hz₀) (by simp [t, div_mul_cancel₀ _ hz₀])
        have hAc₁ : A *ᵥ c₁ = 0 := by simp [c₁, Matrix.mulVec_sub, Matrix.mulVec_smul, hAc, hAd]
        have hc₁_eq : ∀ i ∈ S, c₁ i = c i := fun i hi ↦ by simp [c₁, hSzero i hi]
        obtain ⟨c', hc', hnn', hpos', hsub'⟩ := ih _
          (hk ▸ Set.ncard_lt_ncard hssub (Set.toFinite _)) c₁ rfl hAc₁
          (fun i hi ↦ (hc₁_eq i hi).symm ▸ hnn i hi) ⟨e₀, he₀S, (hc₁_eq e₀ he₀S).symm ▸ he₀_pos⟩
        exact ⟨c', hc', hnn', hpos', hsub'.trans hssub.1⟩
      · push Not at hSzero; obtain ⟨i₁, hi₁S, hi₁_ne⟩ := hSzero
        obtain ⟨d', _hd'0, hAd', hd'_ssub, i₂, hi₂S, hi₂_pos⟩ :
            ∃ d' : Fin m → K, d' ≠ 0 ∧ A *ᵥ d' = 0 ∧ Function.support d' ⊂ Function.support c ∧
              ∃ i ∈ S, 0 < d' i :=
          (lt_or_gt_of_ne hi₁_ne).elim
            (fun hlt ↦ ⟨-d, neg_ne_zero.mpr hd0, by simp [Matrix.mulVec_neg, hAd],
              by simpa [Function.support_neg] using hd_ssub, i₁, hi₁S, neg_pos.mpr hlt⟩)
            (fun hgt ↦ ⟨d, hd0, hAd, hd_ssub, i₁, hi₁S, hgt⟩)
        let P := Finset.univ.filter fun i ↦ i ∈ S ∧ 0 < d' i
        obtain ⟨i₀, hi₀P, hi₀_min⟩ := Finset.exists_min_image P (fun i ↦ c i / d' i)
          ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₂S, hi₂_pos⟩⟩
        have ⟨hi₀S, hi₀_dpos⟩ := (Finset.mem_filter.mp hi₀P).2
        have hi₀_cpos : 0 < c i₀ :=
          lt_of_le_of_ne (hnn i₀ hi₀S) (Ne.symm (hd'_ssub.1 hi₀_dpos.ne'))
        let t := c i₀ / d' i₀; have ht_pos : 0 < t := div_pos hi₀_cpos hi₀_dpos
        let c₁ := c - t • d'
        have hAc₁ : A *ᵥ c₁ = 0 := by simp [c₁, Matrix.mulVec_sub, Matrix.mulVec_smul, hAc, hAd']
        have hc₁_nn : ∀ i ∈ S, 0 ≤ c₁ i := fun i hi ↦ by
          simp only [c₁, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_nonneg]
          by_cases hdi : 0 < d' i
          · exact (le_div_iff₀ hdi).mp
              (hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hdi⟩))
          · exact (mul_nonpos_of_nonneg_of_nonpos ht_pos.le (not_lt.mp hdi)).trans (hnn i hi)
        have hssub := mk_ssub d' t i₀ hd'_ssub.1 hi₀_cpos.ne'
          (by simp [t, div_mul_cancel₀ _ hi₀_dpos.ne'])
        by_cases hc₁_pos : ∃ e ∈ S, 0 < c₁ e
        · obtain ⟨c', hc', hnn', hpos', hsub'⟩ := ih _
            (hk ▸ Set.ncard_lt_ncard hssub (Set.toFinite _)) c₁ rfl hAc₁ hc₁_nn hc₁_pos
          exact ⟨c', hc', hnn', hpos', hsub'.trans hssub.1⟩
        · have hc_eq : ∀ i ∈ S, c i = t * d' i := fun i hi ↦
            sub_eq_zero.mp (le_antisymm (not_lt.mp fun h ↦ hc₁_pos ⟨i, hi, h⟩) (hc₁_nn i hi))
          obtain ⟨c', hc', hnn', hpos', hsub'⟩ := ih _
            (hk ▸ Set.ncard_lt_ncard hd'_ssub (Set.toFinite _)) d' rfl hAd'
            (fun i hi ↦ nonneg_of_mul_nonneg_right (hc_eq i hi ▸ hnn i hi) ht_pos)
            ⟨e₀, he₀S, pos_of_mul_pos_right (hc_eq e₀ he₀S ▸ he₀_pos) ht_pos.le⟩
          exact ⟨c', hc', hnn', hpos', hsub'.trans hd'_ssub.1⟩

/-- Every nonzero entrywise nonnegative kernel vector of `A` contains the support of a positive
matrix circuit `IsMatrixPosCircuit A c'`. -/
theorem exists_isMatrixPosCircuit_support_subset {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {r m : ℕ} {A : Matrix (Fin r) (Fin m) K} {c : Fin m → K}
    (hnn : ∀ i : Fin m, 0 ≤ c i) (hc0 : c ≠ 0) (hAc : A *ᵥ c = 0) :
    ∃ c' : Fin m → K, IsMatrixPosCircuit A c' ∧ Function.support c' ⊆ Function.support c := by
  obtain ⟨e, he⟩ := Function.ne_iff.mp hc0
  obtain ⟨c', hcirc, hnn', -, hsub⟩ := exists_circuit_nonneg_on_of_ker (S := Set.univ) hAc
    (fun i _ ↦ hnn i) ⟨e, Set.mem_univ e, lt_of_le_of_ne (hnn e) he.symm⟩
  exact ⟨c', ⟨fun i ↦ hnn' i (Set.mem_univ i), hcirc⟩, hsub⟩

end SubspaceDuality

/-! ### 2. Realizable Covector–Circuit Duality and Gale Chirotope Duality -/

section RealizableCovectorDuality

/-- Every signed circuit `C` of `A.col` on `Set.univ` is realized by a kernel vector `c` of `A`
whose sign vector agrees with `toSignVec C` and whose signs match `C.pos`, `C.neg`, and
`C.supportᶜ`. -/
theorem sign_mulVec_of_isVectorSignedCircuit {K : Type*} [Field K] [LinearOrder K]
    {r m : ℕ} {A : Matrix (Fin r) (Fin m) K}
    {C : OrientedMatroid.SignedSet (Fin m)}
    (hC : OrientedMatroid.IsVectorSignedCircuit K A.col Set.univ C) :
    ∃ c : Fin m → K, A *ᵥ c = 0 ∧ (fun j ↦ SignType.sign (c j)) = toSignVec C ∧
      (∀ i ∈ C.pos, 0 < c i) ∧ (∀ i ∈ C.neg, c i < 0) ∧ (∀ i ∉ C.support, c i = 0) := by
  obtain ⟨_, _, c, hpos, hneg, hzero, hsum⟩ := hC
  refine ⟨c, ?_, ?_, hpos, hneg, hzero⟩
  · rw [finsum_eq_sum_of_fintype] at hsum; ext i
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, Matrix.col_apply,
      smul_eq_mul, mul_comm] using congr_fun hsum i
  · ext j
    by_cases hp : j ∈ C.pos
    · rw [toSignVec_apply_pos hp, sign_pos (hpos j hp)]
    · by_cases hn : j ∈ C.neg
      · rw [toSignVec_apply_neg hn, sign_neg (hneg j hn)]
      · have hnot : j ∉ C.support := fun h ↦ h.elim hp hn
        rw [toSignVec_apply_notMem hnot, hzero j hnot, sign_zero]

private lemma rowSpan_sign_mem_orthogonalCovectors {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {r m : ℕ} (A : Matrix (Fin r) (Fin m) K) {v : Fin m → K}
    (hv : v ∈ rowSpanSubspace A) :
    (fun j ↦ SignType.sign (v j)) ∈ orthogonalCovectors
      (OrientedMatroid.vectorSignedMatroid K A.col Set.univ Set.finite_univ) := by
  rw [mem_orthogonalCovectors_iff]; intro C hC
  rw [OrientedMatroid.vectorSignedMatroid_isCircuit_iff] at hC
  obtain ⟨c, hAc, hsign, -⟩ := sign_mulVec_of_isVectorSignedCircuit hC
  exact hsign ▸ (matrix_ker_rowSpan_orthogonal A ((mem_kerSubspace_iff A c).mpr hAc)
    ((mem_rowSpanSubspace_iff A v).mp hv)).2

private lemma exists_finset_linearDep_of_not_linearIndepOn {K : Type*} [CommRing K]
    {r m : ℕ} (A : Matrix (Fin r) (Fin m) K) {S : Set (Fin m)}
    (hdep : ¬ LinearIndepOn K A.col S) :
    ∃ c : Fin m → K, c ≠ 0 ∧ Function.support c ⊆ S ∧ A *ᵥ c = 0 := by
  classical
  rw [linearIndepOn_iff'] at hdep; push Not at hdep
  obtain ⟨t, g, htS, hsum, x₀, hx₀t, hx₀⟩ := hdep
  let c : Fin m → K := fun x ↦ if x ∈ t then g x else 0
  have hsupp : Function.support c ⊆ (t : Set (Fin m)) := fun x hx ↦
    Finset.mem_coe.mpr (by_contra fun hxt ↦ Function.mem_support.mp hx (by simp [c, hxt]))
  refine ⟨c, fun h ↦ hx₀ (by simpa [c, hx₀t] using congr_fun h x₀), hsupp.trans htS, ?_⟩
  ext i
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ t)
    (fun x _ hxt ↦ by simp [c, hxt])]
  have hi := congr_fun hsum i
  simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.zero_apply] at hi
  exact (Finset.sum_congr rfl fun x hx ↦ by simp [c, hx, mul_comm]).trans hi

private lemma not_linearIndepOn_of_mulVec_eq_zero {K : Type*} [CommRing K]
    {r m : ℕ} (A : Matrix (Fin r) (Fin m) K) {c : Fin m → K} {S : Set (Fin m)}
    (hc0 : c ≠ 0) (hsupp : Function.support c ⊆ S) (hAc : A *ᵥ c = 0) :
    ¬ LinearIndepOn K A.col S := by
  classical
  intro hli; obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hc0
  have hsum : ∑ x ∈ (Finset.univ.filter fun i ↦ i ∈ S), c x • A.col x = 0 := by
    ext i; have hi := congr_fun hAc i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Pi.zero_apply]
    rw [Finset.sum_filter]
    exact (Finset.sum_congr rfl fun x _ ↦ by
      by_cases hxS : x ∈ S
      · simp [hxS, mul_comm]
      · simp [hxS, Function.notMem_support.mp fun h ↦ hxS (hsupp h)]).trans hi
  exact hx₀ (linearIndepOn_iff'.mp hli _ c (fun x hx ↦ (Finset.mem_filter.mp hx).2) hsum x₀
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp hx₀⟩))

/-- Signed circuits of `vectorSignedMatroid K A.col Set.univ Set.finite_univ` are precisely
sign patterns of matrix circuits `IsMatrixCircuit A c`. -/
theorem vectorSignedMatroid_isCircuit_iff_exists_matrix_isCircuit {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {r m : ℕ} (A : Matrix (Fin r) (Fin m) K)
    (C : OrientedMatroid.SignedSet (Fin m)) :
    (OrientedMatroid.vectorSignedMatroid K A.col Set.univ Set.finite_univ).IsCircuit C ↔
      ∃ c : Fin m → K, IsMatrixCircuit A c ∧
        C = ofSignVec (fun i ↦ SignType.sign (c i)) := by
  constructor
  · intro hC; rw [OrientedMatroid.vectorSignedMatroid_isCircuit_iff] at hC
    obtain ⟨c, hAc, hsign, hpos, hneg, hzero⟩ := sign_mulVec_of_isVectorSignedCircuit hC
    obtain ⟨_, hmat, -⟩ := hC
    have hsupp_eq : Function.support c = C.support := by
      ext i
      exact ⟨fun hi ↦ by_contra fun hnot ↦ hi (hzero i hnot),
        fun hi ↦ hi.elim (fun hp ↦ (hpos i hp).ne') (fun hn ↦ (hneg i hn).ne)⟩
    have hc0 : c ≠ 0 := by
      obtain ⟨e, he⟩ := hmat.nonempty; exact fun h0 ↦ (hsupp_eq ▸ he) (by simp [h0])
    refine ⟨c, ⟨hc0, hAc, fun c' hc'0 hc'ker hc'sub ↦ ?_⟩, by rw [hsign, ofSignVec_toSignVec]⟩
    have hnot : ¬ (Matroid.vectorMatroid K A.col Set.univ).Indep (Function.support c') :=
      fun hI ↦ not_linearIndepOn_of_mulVec_eq_zero A hc'0 Set.Subset.rfl hc'ker hI.2
    rw [hmat.eq_of_not_indep_subset hnot (hsupp_eq ▸ hc'sub), hsupp_eq]
  · rintro ⟨c, hc, rfl⟩
    rw [OrientedMatroid.vectorSignedMatroid_isCircuit_iff,
      OrientedMatroid.isVectorSignedCircuit_iff]
    set C := ofSignVec (fun i ↦ SignType.sign (c i))
    have hsupp : C.support = Function.support c := by ext i; simp [C, CovectorComplex.mem_support]
    have hcirc : (Matroid.vectorMatroid K A.col Set.univ).IsCircuit C.support := by
      rw [Matroid.isCircuit_iff_minimal_not_indep (Set.subset_univ _)]
      refine ⟨fun hI ↦ not_linearIndepOn_of_mulVec_eq_zero A hc.1 hsupp.symm.le hc.2.1 hI.2,
        fun S hS hSC ↦ ?_⟩
      obtain ⟨c', hc'0, hc'sub, hc'ker⟩ := exists_finset_linearDep_of_not_linearIndepOn A
        fun hli ↦ hS ⟨Set.subset_univ _, hli⟩
      exact hsupp ▸ hc.2.2 c' hc'0 hc'ker (hc'sub.trans (hSC.trans hsupp.le)) ▸ hc'sub
    have hsum : ∑ᶠ x, c x • A.col x = 0 := by
      rw [finsum_eq_sum_of_fintype]; ext i
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, Matrix.col_apply,
        smul_eq_mul, mul_comm] using congr_fun hc.2.1 i
    exact ⟨Set.subset_univ _, hcirc, c, fun i hi ↦ sign_eq_one_iff.mp hi,
      fun i hi ↦ sign_eq_neg_one_iff.mp hi, fun i hi ↦ Function.notMem_support.mp (hsupp ▸ hi),
        hsum⟩

private lemma exists_linearMap_eq_zero_of_notMem {K W : Type*} [Field K]
    [AddCommGroup W] [Module K W] (U : Submodule K W) {x : W} (hx : x ∉ U) :
    ∃ φ : W →ₗ[K] K, (∀ u ∈ U, φ u = 0) ∧ φ x ≠ 0 := by
  let b := Module.Basis.ofVectorSpace K (W ⧸ U)
  have hqx : Submodule.mkQ U x ≠ 0 := (Submodule.Quotient.mk_eq_zero U).not.mpr hx
  have hrep : b.repr (Submodule.mkQ U x) ≠ 0 := fun h0 ↦
    hqx (b.repr.injective (by simpa using h0))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hrep
  refine ⟨(b.coord i).comp (Submodule.mkQ U), fun u hu ↦ ?_, ?_⟩
  · simp [show Submodule.mkQ U u = 0 from (Submodule.Quotient.mk_eq_zero U).mpr hu]
  · simpa [LinearMap.comp_apply, Module.Basis.coord_apply] using hi

private lemma minimalCovector_eq_or_eq_neg_of_support_eq {E : Type*} {L : Set (E → SignType)}
    (hL : IsOrientedMatroidCovectorSystem L) {X Y : E → SignType}
    (hX : MinimalCovector L X) (hY : Y ∈ L)
    (hsupp : CovectorComplex.support Y = CovectorComplex.support X) : Y = X ∨ Y = -X := by
  rw [minimalCovector_def] at hX
  by_contra h; push Not at h; obtain ⟨hYX, hYneg⟩ := h
  have hnz : ∀ g, X g ≠ 0 ↔ Y g ≠ 0 := fun g ↦ by
    simpa [CovectorComplex.mem_support] using (Set.ext_iff.mp hsupp g).symm
  have hz : ∀ g, X g = 0 → Y g = 0 := fun g h0 ↦
    not_not.mp ((not_iff_not.mpr (hnz g)).mp (not_not.mpr h0))
  obtain ⟨f, hf⟩ := Function.ne_iff.mp hYX
  have hf_sep : f ∈ CovectorComplex.separator X Y := by
    rw [CovectorComplex.mem_separator]
    have hXne : X f ≠ 0 := fun h0 ↦ hf ((hz f h0).trans h0.symm)
    have hYne : Y f ≠ 0 := (hnz f).mp hXne
    cases hXf : X f <;> cases hYf : Y f <;> simp_all
  obtain ⟨e, he⟩ := Function.ne_iff.mp hYneg
  have he_Xne : X e ≠ 0 := fun h0 ↦ he (by simp [h0, hz e h0])
  have he_nsep : e ∉ CovectorComplex.separator X Y := fun hs ↦
    he (by simp [Pi.neg_apply, (CovectorComplex.mem_separator X Y e).mp hs |>.1])
  obtain ⟨Z, hZmem, hZf, hZeq⟩ := hL.strongElimination X hX.1 Y hY f hf_sep
  have hZe : Z e ≠ 0 := by
    rw [hZeq e he_nsep, CovectorComplex.comp_apply_of_ne_zero Y he_Xne]; exact he_Xne
  have hZsub : CovectorComplex.support Z ⊆ CovectorComplex.support X := fun g hg ↦
    by_contra fun h0 ↦ hg <| by
      have hXg : X g = 0 := not_not.mp h0
      have hgn : g ∉ CovectorComplex.separator X Y := fun hs ↦
        ((CovectorComplex.mem_separator X Y g).mp hs).2 hXg
      rw [hZeq g hgn, CovectorComplex.comp_apply_of_zero Y hXg, hz g hXg]
  have hfZ : f ∈ CovectorComplex.support Z :=
    hX.2.2 Z hZmem (fun h0 ↦ hZe (congr_fun h0 e)) hZsub ▸
      CovectorComplex.separator_subset_support_left X Y hf_sep
  exact hfZ hZf

private lemma notMem_span_zero_set_of_mem_orthogonalCovectors {K W : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup W] [Module K W]
    {m : ℕ} (w : Fin m → W) {X : Fin m → SignType}
    (hX : X ∈ orthogonalCovectors
      (OrientedMatroid.vectorSignedMatroid K w Set.univ Set.finite_univ))
    {e₀ : Fin m} (he₀ : X e₀ ≠ 0) :
    w e₀ ∉ Submodule.span K (w '' {j : Fin m | X j = 0}) := by
  intro hmem
  let M := OrientedMatroid.vectorSignedMatroid K w Set.univ Set.finite_univ
  let Z : Set (Fin m) := {j : Fin m | X j = 0}
  obtain ⟨I, hI⟩ := M.toMatroid.exists_isBasis Z (Set.subset_univ _)
  have hind_iff : ∀ S : Set (Fin m), M.toMatroid.Indep S ↔ LinearIndepOn K w S := fun S ↦ by
    rw [OrientedMatroid.vectorSignedMatroid_toMatroid_eq,
      Matroid.vectorMatroid_indep_iff_linearIndepOn]
    simp
  have hspan_le : Submodule.span K (w '' Z) ≤ Submodule.span K (w '' I) := by
    rw [Submodule.span_le]; rintro _ ⟨z, hz, rfl⟩
    by_cases hzI : z ∈ I
    · exact Submodule.subset_span ⟨z, hzI, rfl⟩
    · by_contra hnot
      have hind' : M.toMatroid.Indep (insert z I) :=
        (hind_iff _).mpr ((linearIndepOn_insert hzI).mpr ⟨(hind_iff I).mp hI.indep, hnot⟩)
      exact hzI ((hI.eq_of_subset_indep hind' (Set.subset_insert _ _)
        (Set.insert_subset hz hI.subset)) ▸ Set.mem_insert z I)
  have hdep : M.toMatroid.Dep (insert e₀ I) :=
    ⟨fun hind ↦ ((linearIndepOn_insert (fun h ↦ he₀ (hI.subset h))).mp
      ((hind_iff _).mp hind)).2 (hspan_le hmem), Set.subset_univ _⟩
  obtain ⟨S, hSsub, hScirc⟩ := hdep.exists_isCircuit_subset
  obtain ⟨C, hCcirc, hCsupp⟩ := M.toMatroid_isCircuit_iff.mp hScirc
  have he₀C : e₀ ∈ C.support := by_contra fun hnot ↦ hScirc.not_indep
    (hI.indep.subset fun x hx ↦ (hSsub hx).resolve_left fun h ↦ hnot (hCsupp.symm ▸ h ▸ hx))
  have hortho := (mem_orthogonalCovectors_iff M X).mp hX C hCcirc
  have hprod_ne : ∀ j : Fin m, j ≠ e₀ → X j * toSignVec C j = 0 := fun j hje ↦ by
    by_cases hjC : j ∈ C.support
    · rw [hI.subset ((hSsub (hCsupp ▸ hjC)).resolve_left hje), zero_mul]
    · rw [toSignVec_apply_notMem hjC, mul_zero]
  have hprod_e₀ : X e₀ * toSignVec C e₀ ≠ 0 :=
    mul_ne_zero he₀ (by rwa [← CovectorComplex.mem_support, toSignVec_support])
  rw [signedOrthogonal_def] at hortho
  cases h : X e₀ * toSignVec C e₀
  · exact hprod_e₀ h
  · obtain ⟨e, he1⟩ := hortho.mpr ⟨e₀, h⟩
    by_cases h' : e = e₀
    · subst h'; rw [h] at he1; cases he1
    · rw [hprod_ne e h'] at he1; cases he1
  · obtain ⟨f, hf1⟩ := hortho.mp ⟨e₀, h⟩
    by_cases h' : f = e₀
    · subst h'; rw [h] at hf1; cases hf1
    · rw [hprod_ne f h'] at hf1; cases hf1

private lemma exists_linearMap_sign_eq_of_isSignedCocircuit {K W : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup W] [Module K W]
    {m : ℕ} (w : Fin m → W) {D : OrientedMatroid.SignedSet (Fin m)}
    (hD : IsSignedCocircuit
      (OrientedMatroid.vectorSignedMatroid K w Set.univ Set.finite_univ) D) :
    ∃ φ : W →ₗ[K] K, (fun j ↦ SignType.sign (φ (w j))) = toSignVec D := by
  let M := OrientedMatroid.vectorSignedMatroid K w Set.univ Set.finite_univ
  have hDmin : MinimalCovector (orthogonalCovectors M) (toSignVec D) :=
    (isSignedCocircuit_def M D ▸ hD).1
  obtain ⟨e₀, he₀⟩ := Function.ne_iff.mp (minimalCovector_def _ _ ▸ hDmin).2.1
  obtain ⟨φ, hφU, hφe₀⟩ := exists_linearMap_eq_zero_of_notMem _
    (notMem_span_zero_set_of_mem_orthogonalCovectors w (minimalCovector_def _ _ ▸ hDmin).1 he₀)
  let V : Fin m → SignType := fun j ↦ SignType.sign (φ (w j))
  have hV_mem : V ∈ orthogonalCovectors M := by
    rw [mem_orthogonalCovectors_iff]; intro C hC
    rw [OrientedMatroid.vectorSignedMatroid_isCircuit_iff,
      OrientedMatroid.isVectorSignedCircuit_iff] at hC
    obtain ⟨_, _, c, hpos, hneg, hzero, hsum⟩ := hC
    rw [finsum_eq_sum_of_fintype] at hsum
    have hdot : c ⬝ᵥ (fun j ↦ φ (w j)) = 0 := by
      have h0 : φ (∑ j : Fin m, c j • w j) = 0 := by rw [hsum, map_zero]
      rw [map_sum] at h0; simpa [dotProduct, map_smul, smul_eq_mul] using h0
    have hsign_c : (fun j ↦ SignType.sign (c j)) = toSignVec C := by
      ext j
      by_cases hp : j ∈ C.pos
      · rw [toSignVec_apply_pos hp, sign_pos (hpos j hp)]
      · by_cases hn : j ∈ C.neg
        · rw [toSignVec_apply_neg hn, sign_neg (hneg j hn)]
        · have hnot' : j ∉ C.support := fun h ↦ h.elim hp hn
          rw [toSignVec_apply_notMem hnot', hzero j hnot', sign_zero]
    exact hsign_c ▸ signedOrthogonal_sign_of_dotProduct_eq_zero hdot
  have hV_sub : CovectorComplex.support V ⊆ CovectorComplex.support (toSignVec D) := fun j hj ↦
    by_contra fun hjD ↦ hj <| by
      simp [V, hφU (w j) (Submodule.subset_span ⟨j, by_contra fun h ↦ hjD h, rfl⟩)]
  have hV_supp := (minimalCovector_def _ _ ▸ hDmin).2.2 V hV_mem
    (fun h0 ↦ hφe₀ (sign_eq_zero_iff.mp (congr_fun h0 e₀))) hV_sub
  rcases minimalCovector_eq_or_eq_neg_of_support_eq
      (orthogonalCovectors_isOrientedMatroidCovectorSystem M
        (OrientedMatroid.vectorSignedMatroid_ground K w Set.univ _)) hDmin hV_mem hV_supp with
      h | h
  · exact ⟨φ, h⟩
  · refine ⟨-φ, funext fun j ↦ ?_⟩
    have hj := congr_fun h j; simp only [V, Pi.neg_apply] at hj
    simp only [LinearMap.neg_apply, Left.sign_neg, hj, neg_neg]

private lemma linearMap_fin_eq_transpose_mulVec {K : Type*} [CommSemiring K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (φ : (Fin r → K) →ₗ[K] K) :
    (fun j ↦ φ (A.col j)) = Aᵀ *ᵥ (fun k ↦ φ (Pi.single k 1)) := by
  ext j
  have hcol : A.col j = ∑ k : Fin r, A k j • Pi.single k (1 : K) := by
    ext k; simp [Pi.single_apply, Finset.sum_apply, Matrix.col_apply]
  conv_lhs => rw [hcol, map_sum]
  simp [Matrix.mulVec, dotProduct, map_smul, smul_eq_mul]

/-- Signed cocircuits (`IsSignedCocircuit`) of `vectorSignedMatroid K A.col Set.univ`
are precisely sign patterns of matrix cocircuits `IsMatrixCocircuit A v`. -/
theorem isSignedCocircuit_vectorSignedMatroid_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {r m : ℕ} (A : Matrix (Fin r) (Fin m) K)
    (D : OrientedMatroid.SignedSet (Fin m)) :
    IsSignedCocircuit
        (OrientedMatroid.vectorSignedMatroid K A.col Set.univ Set.finite_univ) D ↔
      ∃ v : Fin m → K, IsMatrixCocircuit A v ∧
        D = ofSignVec (fun i ↦ SignType.sign (v i)) := by
  let M := OrientedMatroid.vectorSignedMatroid K A.col Set.univ Set.finite_univ
  constructor
  · intro hD
    obtain ⟨φ, hφ⟩ := exists_linearMap_sign_eq_of_isSignedCocircuit A.col hD
    let v : Fin m → K := fun j ↦ φ (A.col j)
    have hv_row : v ∈ rowSpanSubspace A :=
      (mem_rowSpanSubspace_iff_exists_transpose_mulVec A v).mpr
        ⟨fun k ↦ φ (Pi.single k 1), (linearMap_fin_eq_transpose_mulVec A φ).symm⟩
    have hDmin : MinimalCovector (orthogonalCovectors M) (toSignVec D) :=
      (isSignedCocircuit_def M D ▸ hD).1
    have hv0 : v ≠ 0 := fun h0 ↦ (minimalCovector_def _ _ ▸ hDmin).2.1
      (by rw [← hφ]; ext j; simp [show φ (A.col j) = 0 from congr_fun h0 j])
    have hv_supp : Function.support v = CovectorComplex.support (toSignVec D) := by
      rw [← hφ]; ext j; simp [v, CovectorComplex.mem_support]
    refine ⟨v, ⟨hv0, hv_row, fun v' hv'0 hv'row hv'sub ↦ ?_⟩, by rw [hφ, ofSignVec_toSignVec]⟩
    have hV'supp : CovectorComplex.support (fun j ↦ SignType.sign (v' j)) = Function.support v' :=
      by ext j; simp [CovectorComplex.mem_support]
    have hEq := (minimalCovector_def _ _ ▸ hDmin).2.2 _
      (rowSpan_sign_mem_orthogonalCovectors A hv'row)
      (fun h0 ↦ hv'0 <| funext fun j ↦ sign_eq_zero_iff.mp (congr_fun h0 j))
      (hV'supp.symm ▸ hv'sub.trans hv_supp.le)
    rw [← hV'supp, hEq, ← hv_supp]
  · rintro ⟨v, hv, rfl⟩
    rw [isSignedCocircuit_def, minimalCovector_def, toSignVec_ofSignVec]
    refine ⟨⟨rowSpan_sign_mem_orthogonalCovectors A hv.2.1,
      fun h0 ↦ hv.1 (funext fun j ↦ sign_eq_zero_iff.mp (congr_fun h0 j)),
      fun X hXmem hXne hXsub ↦ ?_⟩, Set.subset_univ _⟩
    obtain ⟨e₀, he₀⟩ := Function.ne_iff.mp hXne
    obtain ⟨φ, hφU, hφe₀⟩ := exists_linearMap_eq_zero_of_notMem _
      (notMem_span_zero_set_of_mem_orthogonalCovectors A.col hXmem he₀)
    let v' : Fin m → K := fun j ↦ φ (A.col j)
    have hv'row : v' ∈ rowSpanSubspace A :=
      (mem_rowSpanSubspace_iff_exists_transpose_mulVec A v').mpr
        ⟨fun k ↦ φ (Pi.single k 1), (linearMap_fin_eq_transpose_mulVec A φ).symm⟩
    have hv'sub_X : Function.support v' ⊆ CovectorComplex.support X := fun j hj ↦
      by_contra fun hjX ↦ hj (hφU (A.col j) (Submodule.subset_span ⟨j, not_not.mp hjX, rfl⟩))
    have hv_supp : CovectorComplex.support (fun j ↦ SignType.sign (v j)) = Function.support v := by
      ext j; simp [CovectorComplex.mem_support]
    exact Set.Subset.antisymm hXsub (hv_supp.symm ▸
      hv.2.2 v' (fun h0 ↦ hφe₀ (congr_fun h0 e₀)) hv'row (hv'sub_X.trans (hv_supp ▸ hXsub)) ▸
      hv'sub_X)

/-- Over any linearly ordered field `K`, the sign vectors of `rowSpanSubspace A` coincide
with the orthogonal covectors of `vectorSignedMatroid K A.col Set.univ Set.finite_univ`. -/
theorem subspaceCovectors_rowSpanSubspace_eq_orthogonalCovectors {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {r m : ℕ} (A : Matrix (Fin r) (Fin m) K) :
    subspaceCovectors (rowSpanSubspace A) =
      orthogonalCovectors (OrientedMatroid.vectorSignedMatroid K A.col Set.univ Set.finite_univ)
        := by
  classical
  let M := OrientedMatroid.vectorSignedMatroid K A.col Set.univ Set.finite_univ
  ext X; rw [mem_subspaceCovectors_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact rowSpan_sign_mem_orthogonalCovectors A hv
  · intro hX
    let ε : Fin m → K := fun j ↦ if X j = -1 then -1 else 1
    have hε_sq : ∀ j, ε j * ε j = 1 := fun j ↦ by by_cases h : X j = -1 <;> simp [ε, h]
    have hε_ne : ∀ j, ε j ≠ 0 := fun j ↦ by by_cases h : X j = -1 <;> simp [ε, h]
    let A' : Matrix (Fin r) (Fin m) K := Matrix.of fun k j ↦ ε j * A k j
    let X' : Fin m → SignType := fun j ↦ if X j = 0 then 0 else 1
    have hX'_eq : ∀ j, X' j = SignType.sign (ε j) * X j := fun j ↦ by
      cases h : X j <;> simp [X', ε, h]
    have hX'_one : ∀ j, X' j ≠ 0 → X' j = 1 := fun j hj ↦ by
      by_cases h : X j = 0 <;> simp [X', h] at hj ⊢
    let M' := OrientedMatroid.vectorSignedMatroid K A'.col Set.univ Set.finite_univ
    have hX'_ortho : X' ∈ orthogonalCovectors M' := by
      have hmul : ∀ u : Fin m → K, A *ᵥ (fun j ↦ ε j * u j) = A' *ᵥ u := fun u ↦ by
        ext k; simp [A', Matrix.mulVec, dotProduct, mul_left_comm, mul_comm]
      have hmul' : ∀ u : Fin m → K, A' *ᵥ (fun j ↦ ε j * u j) = A *ᵥ u := fun u ↦ by
        ext k; simp only [A', Matrix.mulVec, dotProduct, Matrix.of_apply]
        exact Finset.sum_congr rfl fun j _ ↦ by
          calc ε j * A k j * (ε j * u j) = (ε j * ε j) * (A k j * u j) := by ring
            _ = A k j * u j := by rw [hε_sq j, one_mul]
      have hsp : ∀ u : Fin m → K, Function.support (fun j ↦ ε j * u j) = Function.support u :=
        fun u ↦ by ext j; simp [hε_ne j]
      have hne : ∀ u : Fin m → K, u ≠ 0 → (fun j ↦ ε j * u j) ≠ 0 := fun u hu h0 ↦ hu <|
        funext fun j ↦ (mul_eq_zero.mp (congr_fun h0 j)).resolve_left (hε_ne j)
      rw [mem_orthogonalCovectors_iff]; intro C' hC'
      obtain ⟨c', hc', hC'_eq⟩ :=
        (vectorSignedMatroid_isCircuit_iff_exists_matrix_isCircuit A' C').mp hC'
      have hc_circ : IsMatrixCircuit A (fun j ↦ ε j * c' j) :=
        ⟨hne c' hc'.1, (hmul c').trans hc'.2.1, fun d hd0 hAd hdsub ↦ by
          rw [← hsp d, hc'.2.2 _ (hne d hd0) ((hmul' d).trans hAd)
            (by rw [hsp d]; rw [hsp c'] at hdsub; exact hdsub), hsp c']⟩
      have hortho := (mem_orthogonalCovectors_iff M X).mp hX _
        ((vectorSignedMatroid_isCircuit_iff_exists_matrix_isCircuit A _).mpr ⟨_, hc_circ, rfl⟩)
      rw [signedOrthogonal_def] at hortho ⊢
      have hprod : ∀ j, X' j * toSignVec C' j =
          X j * toSignVec (ofSignVec (fun j ↦ SignType.sign (ε j * c' j))) j := fun j ↦ by
        rw [hC'_eq, toSignVec_ofSignVec, toSignVec_ofSignVec, hX'_eq j]
        cases h : X j <;> simp [ε, h, Left.sign_neg]
      simpa [hprod] using hortho
    let Z : Set (Fin m) := {j : Fin m | X' j = 0}
    let U : Submodule K (Fin r → K) := Submodule.span K (A'.col '' Z)
    let w : Fin m → ((Fin r → K) ⧸ U) := fun j ↦ Submodule.mkQ U (A'.col j)
    let MQ := OrientedMatroid.vectorSignedMatroid K w Set.univ Set.finite_univ
    have hstep : ∀ e₀ : Fin m, X' e₀ = 1 → ∃ y : Fin r → K,
        (∀ z ∈ Z, (A'ᵀ *ᵥ y) z = 0) ∧ (∀ j, 0 ≤ (A'ᵀ *ᵥ y) j) ∧ 0 < (A'ᵀ *ᵥ y) e₀ := by
      intro e₀ he₀
      rcases (signedMatroid_minty_farkas_dichotomy MQ
          (OrientedMatroid.vectorSignedMatroid_ground K w Set.univ _) e₀).1 with
        ⟨C, hC, he₀C, hCneg⟩ | ⟨D, hD, he₀D, hDneg⟩
      · exfalso
        rw [OrientedMatroid.vectorSignedMatroid_isCircuit_iff,
          OrientedMatroid.isVectorSignedCircuit_iff] at hC
        obtain ⟨_, _, c, hpos, _, hzero, hsum⟩ := hC; rw [finsum_eq_sum_of_fintype] at hsum
        have hmemU : (∑ j : Fin m, c j • A'.col j) ∈ U := by
          rw [← Submodule.Quotient.mk_eq_zero U]
          change Submodule.mkQ U (∑ j : Fin m, c j • A'.col j) = 0
          rw [map_sum]; simpa [w, map_smul] using hsum
        let Zf : Finset (Fin m) := Finset.univ.filter fun j ↦ X' j = 0
        have hZfin : A'.col '' Z = Set.range (fun z : Zf ↦ A'.col z.1) := by
          ext u; simp [Zf, Z, Set.mem_image, Set.mem_range]
        rw [show U = Submodule.span K (A'.col '' Z) from rfl, hZfin,
          Submodule.mem_span_range_iff_exists_fun] at hmemU
        obtain ⟨g, hg⟩ := hmemU
        let g' : Fin m → K := fun j ↦ if h : j ∈ Zf then g ⟨j, h⟩ else 0
        have hg' : ∑ j : Fin m, g' j • A'.col j = ∑ j : Fin m, c j • A'.col j := by
          rw [← Finset.sum_subset (Finset.subset_univ Zf) (fun j _ hj ↦ by simp [g', hj]),
            ← hg, ← Finset.sum_coe_sort Zf (fun j ↦ g' j • A'.col j)]
          exact Finset.sum_congr rfl fun z _ ↦ by simp [g', z.2]
        let c1 : Fin m → K := fun j ↦ c j - g' j
        have hAc1 : A' *ᵥ c1 = 0 := by
          ext k; have hk := congr_fun hg' k
          simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul] at hk
          simp only [Matrix.mulVec, dotProduct, c1, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply]
          have h1 : ∀ f : Fin m → K, ∑ j, A' k j * f j = ∑ j, f j * A' k j :=
            fun f ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
          rw [h1 c, h1 g', hk, sub_self]
        have hc_nn : ∀ j, 0 ≤ c j := fun j ↦ by
          by_cases hp : j ∈ C.pos
          · exact (hpos j hp).le
          · exact (hzero j (fun h ↦ h.elim hp (by rw [hCneg]; exact Set.notMem_empty j))).ge
        obtain ⟨c₀, hc₀_circ, hc₀_nn, ⟨e₁, he₁Zc, he₁_pos⟩, -⟩ :=
          exists_circuit_nonneg_on_of_ker (S := Zᶜ) hAc1
            (fun j hj ↦ by simp [c1, g', show j ∉ Zf by simpa [Zf, Z] using hj, hc_nn j])
            ⟨e₀, by simp [Z, he₀], by simp [c1, g', Zf, he₀, hpos e₀ he₀C]⟩
        have hortho := (mem_orthogonalCovectors_iff M' X').mp hX'_ortho _
          ((vectorSignedMatroid_isCircuit_iff_exists_matrix_isCircuit A' _).mpr ⟨c₀, hc₀_circ, rfl⟩)
        rw [signedOrthogonal_def] at hortho
        obtain ⟨f, hf⟩ := hortho.mp ⟨e₁, by
          rw [toSignVec_ofSignVec, hX'_one e₁ he₁Zc, sign_pos he₁_pos]; decide⟩
        rw [toSignVec_ofSignVec] at hf
        by_cases hfZ : f ∈ Z
        · rw [hfZ, zero_mul] at hf; cases hf
        · rw [hX'_one f hfZ, one_mul] at hf
          exact not_lt.mpr (hc₀_nn f hfZ) (sign_eq_neg_one_iff.mp hf)
      · obtain ⟨φ, hφ⟩ := exists_linearMap_sign_eq_of_isSignedCocircuit w hD
        let ψ : (Fin r → K) →ₗ[K] K := φ.comp (Submodule.mkQ U)
        let y : Fin r → K := fun k ↦ ψ (Pi.single k 1)
        have hAy : ∀ j, (A'ᵀ *ᵥ y) j = φ (w j) := fun j ↦
          (congr_fun (linearMap_fin_eq_transpose_mulVec A' ψ) j).symm
        refine ⟨y, fun z hz ↦ ?_, fun j ↦ ?_, ?_⟩
        · rw [hAy z, show w z = 0 from (Submodule.Quotient.mk_eq_zero U).mpr
            (Submodule.subset_span ⟨z, hz, rfl⟩), map_zero]
        · rw [hAy j]; by_contra hlt
          have hmem : j ∈ (ofSignVec (toSignVec D)).neg := by
            rw [ofSignVec_neg, Set.mem_ofPred_eq, ← hφ]; exact sign_neg (not_le.mp hlt)
          rw [ofSignVec_toSignVec, hDneg] at hmem; exact hmem
        · rw [hAy e₀]
          exact sign_eq_one_iff.mp (by rw [congr_fun hφ e₀, toSignVec_apply_pos he₀D])
    let Spos : Finset (Fin m) := Finset.univ.filter fun j ↦ X' j = 1
    let yfun : Fin m → (Fin r → K) := fun j ↦ if h : X' j = 1 then (hstep j h).choose else 0
    have hys : ∀ j, X' j = 1 → (∀ z ∈ Z, (A'ᵀ *ᵥ yfun j) z = 0) ∧
        (∀ i, 0 ≤ (A'ᵀ *ᵥ yfun j) i) ∧ 0 < (A'ᵀ *ᵥ yfun j) j := fun j h ↦ by
      simpa [yfun, h] using (hstep j h).choose_spec
    let y : Fin r → K := ∑ j ∈ Spos, yfun j
    have hv'_sign : (fun j ↦ SignType.sign ((A'ᵀ *ᵥ y) j)) = X' := by
      ext j
      by_cases hj : X' j = 0
      · rw [hj, show (A'ᵀ *ᵥ y) j = 0 from by
          simp only [y, Matrix.mulVec_sum, Finset.sum_apply]
          exact Finset.sum_eq_zero fun i hi ↦ (hys i (Finset.mem_filter.mp hi).2).1 j hj, sign_zero]
      · have hj1 := hX'_one j hj
        rw [hj1, sign_pos (by
          simp only [y, Matrix.mulVec_sum, Finset.sum_apply]
          exact Finset.sum_pos' (fun i hi ↦ (hys i (Finset.mem_filter.mp hi).2).2.1 j)
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj1⟩, (hys j hj1).2.2⟩)]
    refine ⟨Aᵀ *ᵥ y, (mem_rowSpanSubspace_iff_exists_transpose_mulVec A _).mpr ⟨y, rfl⟩, ?_⟩
    ext j
    have hv_eq : (Aᵀ *ᵥ y) j = ε j * (A'ᵀ *ᵥ y) j := by
      simp only [A', Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        calc A k j * y k = (ε j * ε j) * (A k j * y k) := by rw [hε_sq j, one_mul]
          _ = ε j * (ε j * A k j * y k) := by ring
    rw [hv_eq, sign_mul, congr_fun hv'_sign j, hX'_eq j]
    cases h : X j <;> simp [ε, h]

/-- Under `IsGaleTransform A B` (`r + n = m`), signed circuits of `A.col` are precisely signed
cocircuits (`IsSignedCocircuit`) of `B.col`. -/
theorem galeTransform_vectorSignedMatroid_isCircuit_iff_isSignedCocircuit {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {r n m : ℕ} (hm : r + n = m)
    {A : Matrix (Fin r) (Fin m) K} {B : Matrix (Fin n) (Fin m) K}
    (hAB : OrientedMatroid.IsGaleTransform A B) (C : OrientedMatroid.SignedSet (Fin m)) :
    (OrientedMatroid.vectorSignedMatroid K A.col Set.univ Set.finite_univ).IsCircuit C ↔
      IsSignedCocircuit
        (OrientedMatroid.vectorSignedMatroid K B.col Set.univ Set.finite_univ) C := by
  rw [vectorSignedMatroid_isCircuit_iff_exists_matrix_isCircuit A C,
    isSignedCocircuit_vectorSignedMatroid_iff B C]
  exact exists_congr fun c ↦ and_congr_left fun _ ↦
    galeTransform_isCircuit_iff_isCocircuit hm hAB c

/-- Dual chirotope sign identity: for `IsGaleTransform A B` (`r + n = m`), there exists a
nonzero sign `s : SignType` relating `vectorChirotope B` on `Iᶜ` to `vectorChirotope A` on `I`. -/
theorem galeTransform_vectorChirotope_compl_eq {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {r n m : ℕ} (hm : r + n = m)
    {A : Matrix (Fin r) (Fin m) K} {B : Matrix (Fin n) (Fin m) K}
    (hAB : OrientedMatroid.IsGaleTransform A B) :
    ∃ s : SignType, s ≠ 0 ∧ ∀ (I : Finset (Fin m)) (hI : I.card = r) (hIc : Iᶜ.card = n),
      OrientedMatroid.vectorChirotope B hAB.2.1 (Iᶜ.orderEmbOfFin hIc) =
        s * (-1 : SignType) ^ (∑ i ∈ I, (i : ℕ)) *
          OrientedMatroid.vectorChirotope A hAB.1 (I.orderEmbOfFin hI) := by
  obtain ⟨c, hc_ne, hdet⟩ := hAB.exists_det_orderedSubmatrix_compl_eq hm
  refine ⟨SignType.sign c, sign_ne_zero.mpr hc_ne, fun I hI hIc ↦ ?_⟩
  rw [OrientedMatroid.vectorChirotope_apply, OrientedMatroid.vectorChirotope_apply]
  change SignType.sign (OrientedMatroid.orderedSubmatrix B Iᶜ hIc).det =
    SignType.sign c * (-1 : SignType) ^ (∑ i ∈ I, (i : ℕ)) *
      SignType.sign (OrientedMatroid.orderedSubmatrix A I hI).det
  rw [hdet I hI hIc]; simp [sign_mul, sign_pow, sign_neg neg_one_lt_zero]

/-- **Gale-Dual Covector, Circuit, and Chirotope Duality** under `IsGaleTransform A B`. -/
theorem galeTransform_covector_circuit_duality {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {r n m : ℕ} (hm : r + n = m)
    {A : Matrix (Fin r) (Fin m) K} {B : Matrix (Fin n) (Fin m) K}
    (hAB : OrientedMatroid.IsGaleTransform A B) :
    subspaceCovectors (rowSpanSubspace B) = subspaceCovectors (kerSubspace A) ∧
      IsOrientedMatroidCovectorSystem (subspaceCovectors (rowSpanSubspace A)) ∧
      IsOrientedMatroidCovectorSystem (subspaceCovectors (rowSpanSubspace B)) ∧
      (∀ C : OrientedMatroid.SignedSet (Fin m),
        (OrientedMatroid.vectorSignedMatroid K A.col Set.univ Set.finite_univ).IsCircuit C ↔
          IsSignedCocircuit
            (OrientedMatroid.vectorSignedMatroid K B.col Set.univ Set.finite_univ) C) ∧
      (∀ D : OrientedMatroid.SignedSet (Fin m),
        (OrientedMatroid.vectorSignedMatroid K B.col Set.univ Set.finite_univ).IsCircuit D ↔
          IsSignedCocircuit
            (OrientedMatroid.vectorSignedMatroid K A.col Set.univ Set.finite_univ) D) ∧
      (∀ {I J : Finset (Fin m)} (hI : I.card = r) (hJ : J.card = r)
        (hIc : Iᶜ.card = n) (hJc : Jᶜ.card = n) {i j : Fin m},
        I \ J = {i} → J \ I = {j} →
        ((OrientedMatroid.vectorChirotope A hAB.1 (I.orderEmbOfFin hI) ≠ 0 ∧
          OrientedMatroid.vectorChirotope A hAB.1 (J.orderEmbOfFin hJ) ≠ 0 ∧
          OrientedMatroid.vectorChirotope A hAB.1 (I.orderEmbOfFin hI) *
            OrientedMatroid.vectorChirotope A hAB.1 (J.orderEmbOfFin hJ) =
            -((-1 : SignType) ^ (I.filter fun k ↦ min i j < k ∧ k < max i j).card)) ↔
        (OrientedMatroid.vectorChirotope B hAB.2.1 (Iᶜ.orderEmbOfFin hIc) ≠ 0 ∧
          OrientedMatroid.vectorChirotope B hAB.2.1 (Jᶜ.orderEmbOfFin hJc) ≠ 0 ∧
          OrientedMatroid.vectorChirotope B hAB.2.1 (Iᶜ.orderEmbOfFin hIc) *
            OrientedMatroid.vectorChirotope B hAB.2.1 (Jᶜ.orderEmbOfFin hJc) =
            (-1 : SignType) ^ (Iᶜ.filter fun k ↦ min i j < k ∧ k < max i j).card))) := by
  refine ⟨by rw [IsGaleTransform.rowSpanSubspace_eq_kerSubspace hm hAB],
    subspaceCovectors_isOrientedMatroidCovectorSystem (rowSpanSubspace A),
    subspaceCovectors_isOrientedMatroidCovectorSystem (rowSpanSubspace B),
    galeTransform_vectorSignedMatroid_isCircuit_iff_isSignedCocircuit hm hAB,
    galeTransform_vectorSignedMatroid_isCircuit_iff_isSignedCocircuit (by omega) hAB.symm,
    fun {I J} hI hJ hIc hJc {i j} hIJ hJI ↦ ?_⟩
  simp only [OrientedMatroid.vectorChirotope_apply]
  change ((SignType.sign (OrientedMatroid.orderedSubmatrix A I hI).det ≠ 0 ∧
      SignType.sign (OrientedMatroid.orderedSubmatrix A J hJ).det ≠ 0 ∧
      SignType.sign (OrientedMatroid.orderedSubmatrix A I hI).det *
        SignType.sign (OrientedMatroid.orderedSubmatrix A J hJ).det = _) ↔
    (SignType.sign (OrientedMatroid.orderedSubmatrix B Iᶜ hIc).det ≠ 0 ∧
      SignType.sign (OrientedMatroid.orderedSubmatrix B Jᶜ hJc).det ≠ 0 ∧
      SignType.sign (OrientedMatroid.orderedSubmatrix B Iᶜ hIc).det *
        SignType.sign (OrientedMatroid.orderedSubmatrix B Jᶜ hJc).det = _))
  simp only [ne_eq, sign_eq_zero_iff]
  exact hAB.sign_det_compl_mul_eq hm hI hJ hIc hJc hIJ hJI

end RealizableCovectorDuality

/-! ### 3. Concrete Positive Witness -/

section Witnesses

private lemma rank_eq_of_submatrix_det_ne_zero_gale {K : Type*} [Field K] {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) K) (f : Fin r → Fin m)
    (hdet : (A.submatrix id f).det ≠ 0) : A.rank = r :=
  le_antisymm (Matrix.rank_le_height _)
    (((Matrix.rank_of_det_ne_zero hdet).trans (Fintype.card_fin r)).symm.trans_le
      (Matrix.rank_submatrix_le A id f))

/-- Concrete `Fin 3` positive witness over `ℚ` instantiating
`galeTransform_covector_circuit_duality` on `A = ![![1, 0, -1], ![0, 1, -1]]` and
`B = ![![1, 1, 1]]`: establishes `IsGaleTransform A B`, covector-system duality, primal/dual
signed cocircuits `ofSignVec ![1, 1, 1]` and `ofSignVec ![1, -1, 0]`, and the ridge-flip
chirotope sign product duality on `{0, 1}` and `{0, 2}`. -/
theorem exists_galeTransform_covector_circuit_duality_finThree :
    let A : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![1, 0, -1], ![0, 1, -1]]
    let B : Matrix (Fin 1) (Fin 3) ℚ := Matrix.of ![![1, 1, 1]]
    let I : Finset (Fin 3) := {0, 1}
    let J : Finset (Fin 3) := {0, 2}
    ∃ (hAB : OrientedMatroid.IsGaleTransform A B) (hI : I.card = 2) (hJ : J.card = 2)
        (hIc : Iᶜ.card = 1) (hJc : Jᶜ.card = 1),
      subspaceCovectors (rowSpanSubspace B) = subspaceCovectors (kerSubspace A) ∧
      IsOrientedMatroidCovectorSystem (subspaceCovectors (rowSpanSubspace A)) ∧
      IsOrientedMatroidCovectorSystem (subspaceCovectors (rowSpanSubspace B)) ∧
      IsSignedCocircuit
        (OrientedMatroid.vectorSignedMatroid ℚ B.col Set.univ Set.finite_univ)
        (ofSignVec ![1, 1, 1]) ∧
      IsSignedCocircuit
        (OrientedMatroid.vectorSignedMatroid ℚ A.col Set.univ Set.finite_univ)
        (ofSignVec ![1, -1, 0]) ∧
      OrientedMatroid.vectorChirotope A hAB.1 (I.orderEmbOfFin hI) ≠ 0 ∧
      OrientedMatroid.vectorChirotope A hAB.1 (J.orderEmbOfFin hJ) ≠ 0 ∧
      OrientedMatroid.vectorChirotope A hAB.1 (I.orderEmbOfFin hI) *
        OrientedMatroid.vectorChirotope A hAB.1 (J.orderEmbOfFin hJ) = -1 ∧
      OrientedMatroid.vectorChirotope B hAB.2.1 (Iᶜ.orderEmbOfFin hIc) ≠ 0 ∧
      OrientedMatroid.vectorChirotope B hAB.2.1 (Jᶜ.orderEmbOfFin hJc) ≠ 0 ∧
      OrientedMatroid.vectorChirotope B hAB.2.1 (Iᶜ.orderEmbOfFin hIc) *
        OrientedMatroid.vectorChirotope B hAB.2.1 (Jᶜ.orderEmbOfFin hJc) = 1 := by
  let A : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![1, 0, -1], ![0, 1, -1]]
  let B : Matrix (Fin 1) (Fin 3) ℚ := Matrix.of ![![1, 1, 1]]
  let I : Finset (Fin 3) := {0, 1}
  let J : Finset (Fin 3) := {0, 2}
  have hAB : OrientedMatroid.IsGaleTransform A B :=
    ⟨rank_eq_of_submatrix_det_ne_zero_gale A ![0, 1] (by rw [Matrix.det_fin_two]; norm_num [A]),
      rank_eq_of_submatrix_det_ne_zero_gale B (fun _ ↦ 0) (by norm_num [B]),
      by ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_three]⟩
  have hI : I.card = 2 := by decide
  have hJ : J.card = 2 := by decide
  have hIc : Iᶜ.card = 1 := by decide
  have hJc : Jᶜ.card = 1 := by decide
  have hDual := galeTransform_covector_circuit_duality (by norm_num) hAB
  have hCA : IsMatrixCircuit A ![1, 1, 1] := by
    rw [isMatrixCircuit_iff]
    refine ⟨fun h0 ↦ by have := congr_fun h0 0; norm_num at this,
      by ext i; fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three],
      fun c' hc'0 hc'ker _ ↦ ?_⟩
    have hr0 := congr_fun hc'ker 0; have hr1 := congr_fun hc'ker 1
    norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hr0 hr1
    have h02 : c' 0 = c' 2 := add_neg_eq_zero.mp hr0
    have h12 : c' 1 = c' 2 := add_neg_eq_zero.mp hr1
    have hc2 : c' 2 ≠ 0 := fun h2 ↦ hc'0 <| by ext i; fin_cases i <;> simp [h02, h12, h2]
    ext i; fin_cases i <;> simp [Function.mem_support, h02, h12, hc2]
  have hCB : IsMatrixCircuit B ![1, -1, 0] := by
    rw [isMatrixCircuit_iff]
    refine ⟨fun h0 ↦ by have := congr_fun h0 0; norm_num at this,
      by ext i; fin_cases i; norm_num [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three],
      fun c' hc'0 hc'ker hc'sub ↦ ?_⟩
    have hc'2 : c' 2 = 0 := by_contra fun h2 ↦ by
      have hmem : (2 : Fin 3) ∈ Function.support (![1, -1, 0] : Fin 3 → ℚ) := hc'sub h2
      norm_num at hmem
    have hr0 := congr_fun hc'ker 0
    norm_num [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hc'2] at hr0
    have h01 : c' 1 = -c' 0 := eq_neg_of_add_eq_zero_right hr0
    have hc0 : c' 0 ≠ 0 := fun h0 ↦ hc'0 <| by ext i; fin_cases i <;> simp [h0, h01, hc'2]
    ext i; fin_cases i <;> simp [Function.mem_support, h01, hc0, hc'2]
  have hSignA : (fun i ↦ SignType.sign ((![1, 1, 1] : Fin 3 → ℚ) i)) = ![1, 1, 1] := by
    ext i; fin_cases i <;> norm_num
  have hSignB : (fun i ↦ SignType.sign ((![1, -1, 0] : Fin 3 → ℚ) i)) = ![1, -1, 0] := by
    ext i; fin_cases i <;> norm_num
  have hCocB : IsSignedCocircuit
      (OrientedMatroid.vectorSignedMatroid ℚ B.col Set.univ Set.finite_univ)
      (ofSignVec ![1, 1, 1]) :=
    (hDual.2.2.2.1 _).mp
      ((vectorSignedMatroid_isCircuit_iff_exists_matrix_isCircuit A _).mpr
        ⟨![1, 1, 1], hCA, by rw [hSignA]⟩)
  have hCocA : IsSignedCocircuit
      (OrientedMatroid.vectorSignedMatroid ℚ A.col Set.univ Set.finite_univ)
      (ofSignVec ![1, -1, 0]) :=
    (hDual.2.2.2.2.1 _).mp
      ((vectorSignedMatroid_isCircuit_iff_exists_matrix_isCircuit B _).mpr
        ⟨![1, -1, 0], hCB, by rw [hSignB]⟩)
  have heI0 : I.orderEmbOfFin hI 0 = 0 := by
    have h0 : I.orderEmbOfFin hI 0 ∈ I := Finset.orderEmbOfFin_mem I hI 0
    have h1 : I.orderEmbOfFin hI 1 ∈ I := Finset.orderEmbOfFin_mem I hI 1
    have hlt : I.orderEmbOfFin hI 0 < I.orderEmbOfFin hI 1 :=
      (I.orderEmbOfFin hI).strictMono (by decide : (0 : Fin 2) < 1)
    rcases Finset.mem_insert.mp h0 with h | h <;>
      rcases Finset.mem_insert.mp h1 with h' | h'
    · rw [h, h'] at hlt; exact absurd hlt (lt_irrefl _)
    · exact h
    · rw [Finset.mem_singleton.mp h, h'] at hlt; exact absurd hlt (by decide)
    · rw [Finset.mem_singleton.mp h, Finset.mem_singleton.mp h'] at hlt
      exact absurd hlt (lt_irrefl _)
  have heI1 : I.orderEmbOfFin hI 1 = 1 := by
    have h1 : I.orderEmbOfFin hI 1 ∈ I := Finset.orderEmbOfFin_mem I hI 1
    have hlt : I.orderEmbOfFin hI 0 < I.orderEmbOfFin hI 1 :=
      (I.orderEmbOfFin hI).strictMono (by decide : (0 : Fin 2) < 1)
    rcases Finset.mem_insert.mp h1 with h' | h'
    · rw [heI0, h'] at hlt; exact absurd hlt (lt_irrefl _)
    · exact Finset.mem_singleton.mp h'
  have heJ0 : J.orderEmbOfFin hJ 0 = 0 := by
    have h0 : J.orderEmbOfFin hJ 0 ∈ J := Finset.orderEmbOfFin_mem J hJ 0
    have h1 : J.orderEmbOfFin hJ 1 ∈ J := Finset.orderEmbOfFin_mem J hJ 1
    have hlt : J.orderEmbOfFin hJ 0 < J.orderEmbOfFin hJ 1 :=
      (J.orderEmbOfFin hJ).strictMono (by decide : (0 : Fin 2) < 1)
    rcases Finset.mem_insert.mp h0 with h | h <;>
      rcases Finset.mem_insert.mp h1 with h' | h'
    · rw [h, h'] at hlt; exact absurd hlt (lt_irrefl _)
    · exact h
    · rw [Finset.mem_singleton.mp h, h'] at hlt; exact absurd hlt (by decide)
    · rw [Finset.mem_singleton.mp h, Finset.mem_singleton.mp h'] at hlt
      exact absurd hlt (lt_irrefl _)
  have heJ1 : J.orderEmbOfFin hJ 1 = 2 := by
    have h1 : J.orderEmbOfFin hJ 1 ∈ J := Finset.orderEmbOfFin_mem J hJ 1
    have hlt : J.orderEmbOfFin hJ 0 < J.orderEmbOfFin hJ 1 :=
      (J.orderEmbOfFin hJ).strictMono (by decide : (0 : Fin 2) < 1)
    rcases Finset.mem_insert.mp h1 with h' | h'
    · rw [heJ0, h'] at hlt; exact absurd hlt (by decide)
    · exact Finset.mem_singleton.mp h'
  have hχI : OrientedMatroid.vectorChirotope A hAB.1 (I.orderEmbOfFin hI) = 1 := by
    rw [OrientedMatroid.vectorChirotope_apply, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, id_eq, heI0, heI1]
    norm_num [A]
  have hχJ : OrientedMatroid.vectorChirotope A hAB.1 (J.orderEmbOfFin hJ) = -1 := by
    rw [OrientedMatroid.vectorChirotope_apply, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, id_eq, heJ0, heJ1]
    norm_num [A]
  have hχI_ne : OrientedMatroid.vectorChirotope A hAB.1 (I.orderEmbOfFin hI) ≠ 0 := by
    rw [hχI]; decide
  have hχJ_ne : OrientedMatroid.vectorChirotope A hAB.1 (J.orderEmbOfFin hJ) ≠ 0 := by
    rw [hχJ]; decide
  have hχprod : OrientedMatroid.vectorChirotope A hAB.1 (I.orderEmbOfFin hI) *
      OrientedMatroid.vectorChirotope A hAB.1 (J.orderEmbOfFin hJ) = -1 := by
    rw [hχI, hχJ]; decide
  have hDualχ := (hDual.2.2.2.2.2 hI hJ hIc hJc (by decide : I \ J = {1})
    (by decide : J \ I = {2})).mp ⟨hχI_ne, hχJ_ne, by
      rw [hχprod, show (I.filter fun k ↦ min (1 : Fin 3) 2 < k ∧ k < max 1 2) = ∅ by decide]
      simp⟩
  have hDualProd : OrientedMatroid.vectorChirotope B hAB.2.1 (Iᶜ.orderEmbOfFin hIc) *
      OrientedMatroid.vectorChirotope B hAB.2.1 (Jᶜ.orderEmbOfFin hJc) = 1 := by
    rw [hDualχ.2.2,
      show (Iᶜ.filter fun k ↦ min (1 : Fin 3) 2 < k ∧ k < max 1 2) = ∅ by decide]
    simp
  exact ⟨hAB, hI, hJ, hIc, hJc, hDual.1, hDual.2.1, hDual.2.2.1, hCocB, hCocA,
    hχI_ne, hχJ_ne, hχprod, hDualχ.1, hDualχ.2.1, hDualProd⟩

end Witnesses

end Combinatorics.ZaslavskyWhitneyEdmonds
