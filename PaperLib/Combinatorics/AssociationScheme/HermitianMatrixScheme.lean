module

public import PaperLib.Combinatorics.AssociationScheme.Delsarte
public import PaperLib.Combinatorics.AssociationScheme.HermitianRankCount
public import PaperLib.InformationTheory.Coding.RankMetric

import Mathlib.FieldTheory.Finite.GaloisField

/-!
# The Hermitian Matrix Association Scheme and Delsarte Bounds

This module constructs the symmetric, formally self-dual association scheme on the space
$H_n(E, \sigma) = \mathrm{hermitianAddSubgroup}\,\sigma\,(\mathrm{Fin}\,n)$ of $n \times n$
$\sigma$-Hermitian matrices over a finite field $E$ with quadratic involution $\sigma$, identifies
its eigenmatrices and valencies with `AssociationScheme.hermitianP` and
`AssociationScheme.hermitianValency` via
`PaperLib.Combinatorics.AssociationScheme.HermitianRankCount`, and establishes Delsarte's
one-relation and two-relation upper bounds for constant rank-distance sets and partial spread sets
in $H_n(E, \sigma)$:

1. **Adjacency matrices and symmetric association scheme**:
   - `AssociationScheme.hermitianMatrixSchemeAdj`: adjacency matrices
     `translationSchemeAdj (hermitianRankClass σ n)`.
   - `AssociationScheme.isSymmAssociationScheme_hermitianMatrixScheme`: proves that
     `hermitianMatrixSchemeAdj` is a symmetric association scheme via unit $\sigma$-congruence
     diagonalization (`Matrix.exists_sigmaCongruence_eq_canonicalHermitianProj`).
2. **Primitive idempotents, formal self-duality, eigenmatrices, and valencies**:
   - `AssociationScheme.hermitianMatrixSchemeIdempotent`,
     `AssociationScheme.isPrimitiveIdempotentBasis_hermitianMatrixScheme`,
     `AssociationScheme.isFormallySelfDual_hermitianMatrixScheme`,
     `AssociationScheme.firstEigenmatrix_hermitianMatrixScheme`,
     `AssociationScheme.secondEigenmatrix_hermitianMatrixScheme`,
     `AssociationScheme.valency_hermitianMatrixScheme_eq_hermitianValency`.
3. **Unconditional Hermitian Delsarte bounds** (without `U.Nonempty` or `U.Finite` hypotheses):
   - Constant rank-distance ratio bounds (direct and reciprocity-swapped).
   - Odd constant rank-distance bound $|U| \le q^k$.
   - Even constant rank-distance bound for $k \equiv 2 \pmod 4$:
     $|U| \le 1 + \prod_{i=1}^k (q^{n - i + 1} + (-1)^{n - i + 1})$.
   - Specialized $k = 2$ and partial spread set ($k = n$) bounds
     $|U| \le q^{2n - 1} + (-1)^{n - 1}(q^n - q^{n - 1})$.
   - Two-distance bound for odd $n \ge 3$ and pairwise rank distance $\le 2$:
     $|U| \le q^{2n - 1} + q^n - q^{n - 1}$, with equality forcing every translate
     $\{A - B \mid B \in U\}$ to be a constant rank-distance $2$ set.
4. **Concrete non-vacuity witness**: on `GaloisField 2 2` ($q = 2, n = 2$), witnessing
   `IsSymmAssociationScheme`, `IsFormallySelfDual`, valencies $k_1 = 5$ and $k_2 = 10$, and
   eigenvalue $P_{2, 2} = -2$.

## Main declarations

* `AssociationScheme.hermitianMatrixSchemeAdj`,
  `AssociationScheme.isSymmAssociationScheme_hermitianMatrixScheme`: adjacency matrices and
  symmetric association scheme structure on $H_n(E, \sigma)$.
* `AssociationScheme.hermitianMatrixSchemeIdempotent`,
  `AssociationScheme.isPrimitiveIdempotentBasis_hermitianMatrixScheme`,
  `AssociationScheme.isFormallySelfDual_hermitianMatrixScheme`,
  `AssociationScheme.firstEigenmatrix_hermitianMatrixScheme`,
  `AssociationScheme.secondEigenmatrix_hermitianMatrixScheme`,
  `AssociationScheme.valency_hermitianMatrixScheme_eq_hermitianValency`: primitive idempotent basis,
  formal self-duality, eigenmatrices, and valencies.
* `AssociationScheme.ncard_le_one_sub_div_of_constantRankDistDiffSet`,
  `AssociationScheme.ncard_le_one_sub_div_swap_of_constantRankDistDiffSet`,
  `AssociationScheme.ncard_le_pow_of_constantRankDistDiffSet_odd`,
  `AssociationScheme.ncard_le_one_add_prod_of_constantRankDistDiffSet_mod_four_eq_two`,
  `AssociationScheme.ncard_le_of_constantRankDistDiffSet_two`,
  `AssociationScheme.ncard_le_of_partialSpreadSet_two`,
  `AssociationScheme.ncard_le_and_eq_implies_rank_two_of_rank_le_two_odd`: unconditional Delsarte
  upper bounds for constant rank-distance sets, partial spread sets, and rank-$\le 2$ sets in
  $H_n(E, \sigma)$.
* `AssociationScheme.hermitianMatrixScheme_galoisField_two_two_witness`: concrete non-vacuity
  witness at $q = 2, n = 2$.
-/

@[expose] public section

open scoped Matrix BigOperators

namespace AssociationScheme

section SchemeAndIdempotents

variable {E : Type*} [Field E]

/-- Adjacency matrices of the Hermitian matrix association scheme on
`Matrix.hermitianAddSubgroup σ (Fin n)`: $(A_i)_{X, Y} = 1$ iff $\mathrm{rank}(Y - X) = i$. -/
noncomputable def hermitianMatrixSchemeAdj (σ : E →+* E) (n : ℕ) :
    Fin (n + 1) → Matrix (Matrix.hermitianAddSubgroup σ (Fin n))
      (Matrix.hermitianAddSubgroup σ (Fin n)) ℂ :=
  translationSchemeAdj (hermitianRankClass σ n)

/-- Definitional unfolding of `AssociationScheme.hermitianMatrixSchemeAdj`. -/
theorem hermitianMatrixSchemeAdj_def (σ : E →+* E) (n : ℕ) (i : Fin (n + 1)) :
    hermitianMatrixSchemeAdj σ n i = translationSchemeAdj (hermitianRankClass σ n) i := rfl

@[simp, grind =]
theorem hermitianMatrixSchemeAdj_apply (σ : E →+* E) (n : ℕ) (i : Fin (n + 1))
    (x y : Matrix.hermitianAddSubgroup σ (Fin n)) :
    hermitianMatrixSchemeAdj σ n i x y = if (y.1 - x.1).rank = i.val then 1 else 0 := by
  rw [hermitianMatrixSchemeAdj_def, translationSchemeAdj_apply]
  have hiff : hermitianRankClass σ n (y - x) = i ↔ (y.1 - x.1).rank = i.val := Fin.ext_iff
  by_cases h : (y.1 - x.1).rank = i.val
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

variable [Finite E]

/-- **Symmetric association scheme theorem for Hermitian matrices**: over any finite field $E$ with
quadratic involution $\sigma$, `hermitianMatrixSchemeAdj σ n` defines a symmetric association
scheme on $H_n(E, \sigma)$. -/
theorem isSymmAssociationScheme_hermitianMatrixScheme {σ : E →+* E}
    (hσ : FiniteField.IsQuadraticInvolution σ) (n : ℕ)
    [Fintype (Matrix.hermitianAddSubgroup σ (Fin n))]
    [DecidableEq (Matrix.hermitianAddSubgroup σ (Fin n))] :
    IsSymmAssociationScheme (0 : Fin (n + 1)) (hermitianMatrixSchemeAdj σ n) := by
  classical
  let H := Matrix.hermitianAddSubgroup σ (Fin n)
  let R : Fin (n + 1) → Set (H × H) := fun i ↦ {p : H × H | hermitianRankClass σ n (p.2 - p.1) = i}
  have hAdj : hermitianMatrixSchemeAdj σ n = fun i ↦ relAdjMatrix ℂ (R i) := rfl
  rw [hAdj, isSymmAssociationScheme_relAdjMatrix_iff, isSymmRelAssociationScheme_iff,
    isRelAssociationScheme_iff]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    obtain ⟨h, hh⟩ := hermitianRankClass_surjective σ n i
    exact ⟨(0, h), by change hermitianRankClass σ n (h - 0) = i; simpa using hh⟩
  · intro x y
    exact ⟨hermitianRankClass σ n (y - x), rfl, fun i hi ↦ hi.symm⟩
  · ext ⟨x, y⟩
    change hermitianRankClass σ n (y - x) = 0 ↔ x = y
    rw [hermitianRankClass_eq_zero_iff, sub_eq_zero, eq_comm]
  · intro i
    refine ⟨i, ?_⟩
    ext ⟨x, y⟩
    change hermitianRankClass σ n (x - y) = i ↔ hermitianRankClass σ n (y - x) = i
    rw [← hermitianRankClass_neg σ n (x - y), neg_sub]
  · intro i j k
    let Z₀ : H := ⟨Matrix.canonicalHermitianProj E n k.val,
      Matrix.isSigmaHermitian_canonicalHermitianProj σ n k.val⟩
    refine ⟨(Set.toFinite {z : H |
        hermitianRankClass σ n z = i ∧ hermitianRankClass σ n (Z₀ - z) = j}).toFinset.card,
      fun x y hxy ↦ ?_⟩
    have hrank : (y - x).1.rank = k.val := congr_arg Fin.val hxy
    obtain ⟨P, hP, hcong⟩ :=
      Matrix.exists_sigmaCongruence_eq_canonicalHermitianProj hσ.involutive hσ.ne_id (y - x).2
    let e := sigmaCongruenceAddEquiv hσ.involutive hP
    have he_yx : e (y - x) = Z₀ := by
      ext a b
      change (Matrix.sigmaCongruence σ P (y - x).1) a b =
        Matrix.canonicalHermitianProj E n k.val a b
      rw [Matrix.sigmaCongruence_def, hcong, hrank]
    have hbij : {z : H | (x, z) ∈ R i ∧ (z, y) ∈ R j} ≃
        {w : H | hermitianRankClass σ n w = i ∧ hermitianRankClass σ n (Z₀ - w) = j} :=
      { toFun := fun ⟨z, hz1, hz2⟩ ↦ ⟨e (z - x), by
          refine ⟨?_, ?_⟩
          · rw [hermitianRankClass_sigmaCongruenceAddEquiv]; exact hz1
          · rw [← he_yx, ← map_sub, (by abel : (y - x) - (z - x) = y - z),
              hermitianRankClass_sigmaCongruenceAddEquiv]
            exact hz2⟩
        invFun := fun ⟨w, hw1, hw2⟩ ↦ ⟨x + e.symm w, by
          refine ⟨?_, ?_⟩
          · change hermitianRankClass σ n (x + e.symm w - x) = i
            rw [add_sub_cancel_left]
            have h1 := hermitianRankClass_sigmaCongruenceAddEquiv hσ.involutive hP (e.symm w)
            rw [e.apply_symm_apply] at h1
            exact h1.symm.trans hw1
          · change hermitianRankClass σ n (y - (x + e.symm w)) = j
            rw [(by abel : y - (x + e.symm w) = (y - x) - e.symm w)]
            have h2 := hermitianRankClass_sigmaCongruenceAddEquiv hσ.involutive hP
              ((y - x) - e.symm w)
            rw [map_sub, he_yx, e.apply_symm_apply] at h2
            exact h2.symm.trans hw2⟩
        left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (by simp)
        right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (by simp) }
    rw [Set.Finite.card_toFinset, Set.Finite.card_toFinset]
    exact Fintype.card_congr hbij
  · intro i
    ext ⟨x, y⟩
    change hermitianRankClass σ n (x - y) = i ↔ hermitianRankClass σ n (y - x) = i
    rw [← hermitianRankClass_neg σ n (x - y), neg_sub]

/-- Primitive idempotents of the Hermitian matrix association scheme on $H_n(E, \sigma)$,
defined via the trace bicharacter `hermitianTraceBichar`. -/
noncomputable def hermitianMatrixSchemeIdempotent {n : ℕ} {σ : E →+* E}
    [Fintype (Matrix.hermitianAddSubgroup σ (Fin n))] :
    Fin (n + 1) → Matrix (Matrix.hermitianAddSubgroup σ (Fin n))
      (Matrix.hermitianAddSubgroup σ (Fin n)) ℂ :=
  translationSchemeIdempotent (hermitianRankClass σ n) hermitianTraceBichar

/-- Definitional unfolding of `AssociationScheme.hermitianMatrixSchemeIdempotent`. -/
theorem hermitianMatrixSchemeIdempotent_def {n : ℕ} {σ : E →+* E}
    [Fintype (Matrix.hermitianAddSubgroup σ (Fin n))] (j : Fin (n + 1)) :
    hermitianMatrixSchemeIdempotent (n := n) (σ := σ) j =
      translationSchemeIdempotent (hermitianRankClass σ n) hermitianTraceBichar j := rfl

private lemma hermitian_translation_spec {n : ℕ} {σ : E →+* E}
    (hσ : FiniteField.IsQuadraticInvolution σ)
    [Fintype (Matrix.hermitianAddSubgroup σ (Fin n))]
    [DecidableEq (Matrix.hermitianAddSubgroup σ (Fin n))] :
    (isSymmAssociationScheme_hermitianMatrixScheme hσ n).1.IsPrimitiveIdempotentBasis
        (0 : Fin (n + 1)) (hermitianMatrixSchemeIdempotent (n := n) (σ := σ)) ∧
    (∀ j i : Fin (n + 1), firstEigenmatrix (hermitianMatrixSchemeAdj σ n)
        (hermitianMatrixSchemeIdempotent (n := n) (σ := σ)) j i =
      (hermitianP (Matrix.fixedFieldCard σ : ℚ) n i.val j.val : ℂ)) ∧
    (∀ i j : Fin (n + 1), secondEigenmatrix (hermitianMatrixSchemeAdj σ n)
        (hermitianMatrixSchemeIdempotent (n := n) (σ := σ)) i j =
      (hermitianP (Matrix.fixedFieldCard σ : ℚ) n j.val i.val : ℂ)) := by
  classical
  have h := isPrimitiveIdempotentBasis_translationScheme
    (hsymScheme := isSymmAssociationScheme_hermitianMatrixScheme hσ n)
    (hc₀ := hermitianRankClass_eq_zero_iff σ n)
    (hcneg := hermitianRankClass_neg σ n)
    (hcsurj := hermitianRankClass_surjective σ n)
    (hzero := hermitianTraceBichar_zero_left)
    (hadd := hermitianTraceBichar_add_left)
    (hsym := hermitianTraceBichar_symm)
    (hconj := hermitianTraceBichar_conj)
    (hnondeg := hermitianTraceBichar_nondeg hσ)
    (P := fun j i ↦ (hermitianP (Matrix.fixedFieldCard σ : ℚ) n i.val j.val : ℂ))
    (hP := fun g i ↦ by
      have hfilt : Finset.univ.filter
            (fun h : Matrix.hermitianAddSubgroup σ (Fin n) ↦ hermitianRankClass σ n h = i) =
          Finset.univ.filter
            (fun h : Matrix.hermitianAddSubgroup σ (Fin n) ↦ h.1.rank = i.val) := by
        ext h; simp [Fin.ext_iff]
      rw [hfilt]
      have hsym_sum : ∑ h ∈ Finset.univ.filter
            (fun h : Matrix.hermitianAddSubgroup σ (Fin n) ↦ h.1.rank = i.val),
            hermitianTraceBichar g h =
          ∑ h ∈ Finset.univ.filter
            (fun h : Matrix.hermitianAddSubgroup σ (Fin n) ↦ h.1.rank = i.val),
            hermitianTraceBichar h g :=
        Finset.sum_congr rfl fun h _ ↦ hermitianTraceBichar_symm g h
      rw [hsym_sum, ← hermitianRankCharSum_eq_sum]
      exact hermitianRankCharSum_eq_hermitianP (Nat.le_of_lt_succ i.isLt) hσ g)
  exact ⟨h.1, h.2.1, fun i j ↦ h.2.2 j i⟩

/-- `hermitianMatrixSchemeIdempotent` forms a primitive idempotent basis of the Hermitian matrix
association scheme. -/
theorem isPrimitiveIdempotentBasis_hermitianMatrixScheme {n : ℕ} {σ : E →+* E}
    (hσ : FiniteField.IsQuadraticInvolution σ)
    [Fintype (Matrix.hermitianAddSubgroup σ (Fin n))]
    [DecidableEq (Matrix.hermitianAddSubgroup σ (Fin n))] :
    (isSymmAssociationScheme_hermitianMatrixScheme hσ n).1.IsPrimitiveIdempotentBasis
      (0 : Fin (n + 1)) (hermitianMatrixSchemeIdempotent (n := n) (σ := σ)) :=
  (hermitian_translation_spec hσ).1

/-- **Formal self-duality** of the Hermitian matrix association scheme ($P = Q$). -/
theorem isFormallySelfDual_hermitianMatrixScheme {n : ℕ} {σ : E →+* E}
    (hσ : FiniteField.IsQuadraticInvolution σ)
    [Fintype (Matrix.hermitianAddSubgroup σ (Fin n))]
    [DecidableEq (Matrix.hermitianAddSubgroup σ (Fin n))] :
    (isPrimitiveIdempotentBasis_hermitianMatrixScheme (n := n) hσ).IsFormallySelfDual := by
  ext j i
  rw [(hermitian_translation_spec hσ).2.1 j i, (hermitian_translation_spec hσ).2.2 j i]

/-- First eigenmatrix entry $P_{j, i} = \mathrm{hermitianP}(q, n, i, j)$ of the Hermitian matrix
association scheme. -/
theorem firstEigenmatrix_hermitianMatrixScheme {n : ℕ} {σ : E →+* E}
    (hσ : FiniteField.IsQuadraticInvolution σ)
    [Fintype (Matrix.hermitianAddSubgroup σ (Fin n))] (j i : Fin (n + 1)) :
    firstEigenmatrix (hermitianMatrixSchemeAdj σ n)
        (hermitianMatrixSchemeIdempotent (n := n) (σ := σ)) j i =
      (hermitianP (Matrix.fixedFieldCard σ : ℚ) n i.val j.val : ℂ) := by
  classical
  exact (hermitian_translation_spec hσ).2.1 j i

/-- Second eigenmatrix entry $Q_{i, j} = \mathrm{hermitianP}(q, n, j, i)$ of the Hermitian matrix
association scheme. -/
theorem secondEigenmatrix_hermitianMatrixScheme {n : ℕ} {σ : E →+* E}
    (hσ : FiniteField.IsQuadraticInvolution σ)
    [Fintype (Matrix.hermitianAddSubgroup σ (Fin n))] (i j : Fin (n + 1)) :
    secondEigenmatrix (hermitianMatrixSchemeAdj σ n)
        (hermitianMatrixSchemeIdempotent (n := n) (σ := σ)) i j =
      (hermitianP (Matrix.fixedFieldCard σ : ℚ) n j.val i.val : ℂ) := by
  classical
  exact (hermitian_translation_spec hσ).2.2 i j

/-- Valency of the $k$-th relation in the Hermitian matrix association scheme equals
`hermitianValency (Matrix.fixedFieldCard σ) n k`. -/
theorem valency_hermitianMatrixScheme_eq_hermitianValency {n : ℕ} {σ : E →+* E}
    (hσ : FiniteField.IsQuadraticInvolution σ)
    [Fintype (Matrix.hermitianAddSubgroup σ (Fin n))] (k : Fin (n + 1)) :
    (valency (hermitianMatrixSchemeAdj σ n) k : ℚ) =
      hermitianValency (Matrix.fixedFieldCard σ : ℚ) n k.val := by
  classical
  have hrow := (isSymmAssociationScheme_hermitianMatrixScheme hσ n).1.card_row_eq_valency k 0
  rw [← hrow]
  have hfilt : (Finset.univ.filter fun y : Matrix.hermitianAddSubgroup σ (Fin n) ↦
        hermitianMatrixSchemeAdj σ n k 0 y = 1) =
      Finset.univ.filter fun y : Matrix.hermitianAddSubgroup σ (Fin n) ↦ y.1.rank = k.val := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hermitianMatrixSchemeAdj_apply,
      ZeroMemClass.coe_zero, sub_zero]
    by_cases h : y.1.rank = k.val <;> simp [h]
  rw [hfilt]
  exact card_hermitianRankClass_eq_hermitianValency (Nat.le_of_lt_succ k.isLt) hσ

end SchemeAndIdempotents

section DelsarteBounds

variable {E : Type*} [Field E]

/-- Lifting a subset $U \subseteq H_n(E, \sigma)$ into the subtype
`Matrix.hermitianAddSubgroup σ (Fin n)` preserves `Set.ncard`. -/
private lemma ncard_preimage_hermitianSubgroup {n : ℕ} {σ : E →+* E}
    {U : Set (Matrix (Fin n) (Fin n) E)}
    (hU : U ⊆ (Matrix.hermitianAddSubgroup σ (Fin n) : Set (Matrix (Fin n) (Fin n) E))) :
    (Subtype.val ⁻¹' U : Set (Matrix.hermitianAddSubgroup σ (Fin n))).ncard = U.ncard := by
  have hrange : U ⊆ Set.range (Subtype.val : Matrix.hermitianAddSubgroup σ (Fin n) → _) :=
    fun x hx ↦ ⟨⟨x, hU hx⟩, rfl⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.image_preimage_eq_iff.mpr hrange]

/-- If $k > n$, any constant rank-distance $k$ difference set of $n \times n$ matrices has
cardinality at most $1$. -/
private lemma ncard_le_one_of_rank_gt {n k : ℕ} (hgt : n < k)
    {U : Set (Matrix (Fin n) (Fin n) E)} (hU : RankMetric.IsConstantRankDistDiffSet k U) :
    U.ncard ≤ 1 := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨A₀, hA₀⟩
  · simp
  · have hsub : U ⊆ {A₀} := fun B hB ↦ by
      rw [Set.mem_singleton_iff]
      by_contra hne
      have hr := hU B hB A₀ hA₀ hne
      have hle : (B - A₀).rank ≤ n := by simpa using Matrix.rank_le_width (B - A₀)
      omega
    exact (Set.ncard_le_ncard hsub).trans (by simp)

variable [Finite E]

/-- **Hermitian Delsarte constant-relation bound** (unconditional: no `U.Nonempty` or `k ≤ n`
hypothesis): for $k > 0$, $i \le n$, and $U \subseteq H_n(E, \sigma)$ with constant pairwise rank
distance $k$, if $P_i(q, n, k) < 0$, then
$|U| \le 1 - \mathrm{valency}_i / P_i(q, n, k)$. -/
theorem ncard_le_one_sub_div_of_constantRankDistDiffSet {n k i : ℕ} (hk : 0 < k) (hi : i ≤ n)
    {σ : E →+* E} (hσ : FiniteField.IsQuadraticInvolution σ)
    {U : Set (Matrix (Fin n) (Fin n) E)}
    (hHer : U ⊆ (Matrix.hermitianAddSubgroup σ (Fin n) : Set (Matrix (Fin n) (Fin n) E)))
    (hcd : RankMetric.IsConstantRankDistDiffSet k U)
    (hneg : hermitianP (Matrix.fixedFieldCard σ : ℚ) n i k < 0) :
    (U.ncard : ℝ) ≤
      1 - (hermitianValency (Matrix.fixedFieldCard σ : ℚ) n i : ℝ) /
        (hermitianP (Matrix.fixedFieldCard σ : ℚ) n i k : ℝ) := by
  classical
  have hq2 : 2 ≤ Matrix.fixedFieldCard σ :=
    FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  by_cases hkn : k ≤ n
  · let _ : Fintype (Matrix.hermitianAddSubgroup σ (Fin n)) := Fintype.ofFinite _
    let Y : Set (Matrix.hermitianAddSubgroup σ (Fin n)) := Subtype.val ⁻¹' U
    have hcard : Y.ncard = U.ncard := ncard_preimage_hermitianSubgroup hHer
    let kFin : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hkn⟩
    let iFin : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    have hk0 : kFin ≠ 0 := fun h ↦ by
      have hv : k = 0 := congr_arg Fin.val h
      omega
    have hconst : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → hermitianMatrixSchemeAdj σ n kFin x y = 1 :=
      fun x hx y hy hxy ↦ by
        rw [hermitianMatrixSchemeAdj_apply]
        have hr : (y.1 - x.1).rank = k := hcd y.1 hy x.1 hx (Subtype.coe_ne_coe.mpr hxy.symm)
        simp [kFin, hr]
    have hsd := isFormallySelfDual_hermitianMatrixScheme (n := n) hσ
    have hP : (firstEigenmatrix (hermitianMatrixSchemeAdj σ n)
        (hermitianMatrixSchemeIdempotent (n := n) (σ := σ)) kFin iFin).re =
        (hermitianP (Matrix.fixedFieldCard σ : ℚ) n i k : ℝ) := by
      rw [firstEigenmatrix_hermitianMatrixScheme hσ kFin iFin]
      simp [iFin, kFin]
    have hnegR : (firstEigenmatrix (hermitianMatrixSchemeAdj σ n)
        (hermitianMatrixSchemeIdempotent (n := n) (σ := σ)) kFin iFin).re < 0 := by
      rw [hP]; exact_mod_cast hneg
    have hbound := hsd.ncard_le_one_sub_div hk0 hconst hnegR
    rw [hcard, hP] at hbound
    have hval : (valency (hermitianMatrixSchemeAdj σ n) iFin : ℝ) =
        (hermitianValency (Matrix.fixedFieldCard σ : ℚ) n i : ℝ) := by
      exact_mod_cast valency_hermitianMatrixScheme_eq_hermitianValency hσ iFin
    rwa [hval] at hbound
  · have hle1 : (U.ncard : ℝ) ≤ 1 := by
      exact_mod_cast ncard_le_one_of_rank_gt (Nat.lt_of_not_ge hkn) hcd
    have hval_pos : (0 : ℝ) < (hermitianValency (Matrix.fixedFieldCard σ : ℚ) n i : ℝ) := by
      exact_mod_cast hermitianValency_pos hq2 hi
    have hnegR : (hermitianP (Matrix.fixedFieldCard σ : ℚ) n i k : ℝ) < 0 := by exact_mod_cast hneg
    have hdiv : (hermitianValency (Matrix.fixedFieldCard σ : ℚ) n i : ℝ) /
        (hermitianP (Matrix.fixedFieldCard σ : ℚ) n i k : ℝ) < 0 :=
      div_neg_of_pos_of_neg hval_pos hnegR
    linarith

/-- **Swapped Hermitian Delsarte constant-relation bound** (by formal self-duality reciprocity):
for $0 < k \le n$, $i \le n$, and $U \subseteq H_n(E, \sigma)$ with constant pairwise rank
distance $k$, if $P_k(q, n, i) < 0$, then $|U| \le 1 - \mathrm{valency}_k / P_k(q, n, i)$. -/
theorem ncard_le_one_sub_div_swap_of_constantRankDistDiffSet {n k i : ℕ} (hk : 0 < k)
    (hkn : k ≤ n) (hi : i ≤ n) {σ : E →+* E} (hσ : FiniteField.IsQuadraticInvolution σ)
    {U : Set (Matrix (Fin n) (Fin n) E)}
    (hHer : U ⊆ (Matrix.hermitianAddSubgroup σ (Fin n) : Set (Matrix (Fin n) (Fin n) E)))
    (hcd : RankMetric.IsConstantRankDistDiffSet k U)
    (hneg : hermitianP (Matrix.fixedFieldCard σ : ℚ) n k i < 0) :
    (U.ncard : ℝ) ≤
      1 - (hermitianValency (Matrix.fixedFieldCard σ : ℚ) n k : ℝ) /
        (hermitianP (Matrix.fixedFieldCard σ : ℚ) n k i : ℝ) := by
  classical
  let _ : Fintype (Matrix.hermitianAddSubgroup σ (Fin n)) := Fintype.ofFinite _
  let Y : Set (Matrix.hermitianAddSubgroup σ (Fin n)) := Subtype.val ⁻¹' U
  have hcard : Y.ncard = U.ncard := ncard_preimage_hermitianSubgroup hHer
  let kFin : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hkn⟩
  let iFin : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  have hk0 : kFin ≠ 0 := fun h ↦ by
    have hv : k = 0 := congr_arg Fin.val h
    omega
  have hconst : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → hermitianMatrixSchemeAdj σ n kFin x y = 1 :=
    fun x hx y hy hxy ↦ by
      rw [hermitianMatrixSchemeAdj_apply]
      have hr : (y.1 - x.1).rank = k := hcd y.1 hy x.1 hx (Subtype.coe_ne_coe.mpr hxy.symm)
      simp [kFin, hr]
  have hsd := isFormallySelfDual_hermitianMatrixScheme (n := n) hσ
  have hP : (firstEigenmatrix (hermitianMatrixSchemeAdj σ n)
      (hermitianMatrixSchemeIdempotent (n := n) (σ := σ)) iFin kFin).re =
      (hermitianP (Matrix.fixedFieldCard σ : ℚ) n k i : ℝ) := by
    rw [firstEigenmatrix_hermitianMatrixScheme hσ iFin kFin]
    simp [iFin, kFin]
  have hnegR : (firstEigenmatrix (hermitianMatrixSchemeAdj σ n)
      (hermitianMatrixSchemeIdempotent (n := n) (σ := σ)) iFin kFin).re < 0 := by
    rw [hP]; exact_mod_cast hneg
  have hbound := hsd.ncard_le_one_sub_div_swap hk0 hconst hnegR
  rw [hcard, hP] at hbound
  have hval : (valency (hermitianMatrixSchemeAdj σ n) kFin : ℝ) =
      (hermitianValency (Matrix.fixedFieldCard σ : ℚ) n k : ℝ) := by
    exact_mod_cast valency_hermitianMatrixScheme_eq_hermitianValency hσ kFin
  rwa [hval] at hbound

/-- **Odd constant rank-distance bound**: any subset $U \subseteq H_n(E, \sigma)$ with constant
odd pairwise rank distance $k$ satisfies $|U| \le q^k$ (for all $n, k \in \mathbb{N}$). -/
theorem ncard_le_pow_of_constantRankDistDiffSet_odd {n k : ℕ} (hodd : Odd k)
    {σ : E →+* E} (hσ : FiniteField.IsQuadraticInvolution σ)
    {U : Set (Matrix (Fin n) (Fin n) E)}
    (hHer : U ⊆ (Matrix.hermitianAddSubgroup σ (Fin n) : Set (Matrix (Fin n) (Fin n) E)))
    (hcd : RankMetric.IsConstantRankDistDiffSet k U) :
    U.ncard ≤ Matrix.fixedFieldCard σ ^ k := by
  have hq2 : 2 ≤ Matrix.fixedFieldCard σ :=
    FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  by_cases hkn : k ≤ n
  · have hkpos : 0 < k := by obtain ⟨m, rfl⟩ := hodd; omega
    have hneg : hermitianP (Matrix.fixedFieldCard σ : ℚ) n 1 k < 0 := by
      rw [hermitianP_one]
      exact hermitianP1_neg_of_odd hq2 hkn hodd
    have hbound := ncard_le_one_sub_div_of_constantRankDistDiffSet hkpos (by omega : 1 ≤ n)
      hσ hHer hcd hneg
    have hltQ : 1 - hermitianValency (Matrix.fixedFieldCard σ : ℚ) n 1 /
        hermitianP (Matrix.fixedFieldCard σ : ℚ) n 1 k < (Matrix.fixedFieldCard σ : ℚ) ^ k + 1 := by
      rw [hermitianP_one, ← hermitianP1_zero_eq_hermitianValency_one (by
        have hqR : (2 : ℚ) ≤ (Matrix.fixedFieldCard σ : ℚ) := by exact_mod_cast hq2
        linarith)]
      exact one_sub_hermitianP1_div_lt_of_odd hq2 hkn hodd
    have hltR : (U.ncard : ℝ) < ((Matrix.fixedFieldCard σ ^ k + 1 : ℕ) : ℝ) := by
      have hcast : 1 - (hermitianValency (Matrix.fixedFieldCard σ : ℚ) n 1 : ℝ) /
          (hermitianP (Matrix.fixedFieldCard σ : ℚ) n 1 k : ℝ) <
          ((Matrix.fixedFieldCard σ ^ k + 1 : ℕ) : ℝ) := by exact_mod_cast hltQ
      exact lt_of_le_of_lt hbound hcast
    exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hltR)
  · exact (ncard_le_one_of_rank_gt (Nat.lt_of_not_ge hkn) hcd).trans
      (Nat.one_le_pow k _ (by omega))

/-- **Constant rank-distance bound for $k \equiv 2 \pmod 4$**: any subset
$U \subseteq H_n(E, \sigma)$ with constant pairwise rank distance $k \equiv 2 \pmod 4$ satisfies
$|U| \le 1 + \prod_{i=1}^k (q^{n - i + 1} + (-1)^{n - i + 1})$ (for all $n, k \in \mathbb{N}$). -/
theorem ncard_le_one_add_prod_of_constantRankDistDiffSet_mod_four_eq_two {n k : ℕ}
    (hk : k % 4 = 2) {σ : E →+* E} (hσ : FiniteField.IsQuadraticInvolution σ)
    {U : Set (Matrix (Fin n) (Fin n) E)}
    (hHer : U ⊆ (Matrix.hermitianAddSubgroup σ (Fin n) : Set (Matrix (Fin n) (Fin n) E)))
    (hcd : RankMetric.IsConstantRankDistDiffSet k U) :
    (U.ncard : ℤ) ≤
      1 + ∏ i ∈ Finset.Icc 1 k,
        ((Matrix.fixedFieldCard σ : ℤ) ^ (n - i + 1) + (-1 : ℤ) ^ (n - i + 1)) := by
  have hq2 : 2 ≤ Matrix.fixedFieldCard σ :=
    FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  by_cases hkn : k ≤ n
  · have hneg := hermitianP_self_neg_of_mod_four_eq_two (n := n) hq2 hkn hk
    have hbound := ncard_le_one_sub_div_swap_of_constantRankDistDiffSet (by omega : 0 < k) hkn
      le_rfl hσ hHer hcd hneg
    have heqQ := one_sub_hermitianValency_div_hermitianP_self_of_mod_four_eq_two (n := n) hq2 hkn hk
    have hcast : 1 - (hermitianValency (Matrix.fixedFieldCard σ : ℚ) n k : ℝ) /
        (hermitianP (Matrix.fixedFieldCard σ : ℚ) n k n : ℝ) =
        ((1 + ∏ i ∈ Finset.Icc 1 k,
          ((Matrix.fixedFieldCard σ : ℤ) ^ (n - i + 1) + (-1 : ℤ) ^ (n - i + 1)) : ℤ) : ℝ) := by
      have h1 := congr_arg (Rat.cast (K := ℝ)) heqQ
      push_cast at h1 ⊢
      exact h1
    have hboundR : ((U.ncard : ℤ) : ℝ) ≤
        ((1 + ∏ i ∈ Finset.Icc 1 k,
          ((Matrix.fixedFieldCard σ : ℤ) ^ (n - i + 1) + (-1 : ℤ) ^ (n - i + 1)) : ℤ) : ℝ) := by
      rw [Int.cast_natCast, ← hcast]
      exact hbound
    exact Int.cast_le.mp hboundR
  · have hle1 : (U.ncard : ℤ) ≤ 1 := by
      exact_mod_cast ncard_le_one_of_rank_gt (Nat.lt_of_not_ge hkn) hcd
    have hprod_nn : (0 : ℤ) ≤ ∏ i ∈ Finset.Icc 1 k,
        ((Matrix.fixedFieldCard σ : ℤ) ^ (n - i + 1) + (-1 : ℤ) ^ (n - i + 1)) := by
      refine Finset.prod_nonneg fun i _ ↦ ?_
      have hpow_nat : 2 ≤ Matrix.fixedFieldCard σ ^ (n - i + 1) :=
        le_trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.succ_pos (n - i)))
          (Nat.pow_le_pow_left hq2 (n - i + 1))
      have hpow : (2 : ℤ) ≤ (Matrix.fixedFieldCard σ : ℤ) ^ (n - i + 1) := by
        exact_mod_cast hpow_nat
      rcases neg_one_pow_eq_or ℤ (n - i + 1) with h | h <;> rw [h] <;> omega
    omega

/-- **Specialized $k = 2$ bound**: for $n \ge 2$, any constant rank-distance $2$ difference set
$U \subseteq H_n(E, \sigma)$ satisfies $|U| \le q^{2n - 1} + (-1)^{n - 1}(q^n - q^{n - 1})$. -/
theorem ncard_le_of_constantRankDistDiffSet_two {n : ℕ} (hn : 2 ≤ n)
    {σ : E →+* E} (hσ : FiniteField.IsQuadraticInvolution σ)
    {U : Set (Matrix (Fin n) (Fin n) E)}
    (hHer : U ⊆ (Matrix.hermitianAddSubgroup σ (Fin n) : Set (Matrix (Fin n) (Fin n) E)))
    (hcd : RankMetric.IsConstantRankDistDiffSet 2 U) :
    (U.ncard : ℤ) ≤
      (Matrix.fixedFieldCard σ : ℤ) ^ (2 * n - 1) +
        (-1 : ℤ) ^ (n - 1) *
          ((Matrix.fixedFieldCard σ : ℤ) ^ n - (Matrix.fixedFieldCard σ : ℤ) ^ (n - 1)) := by
  have hb := ncard_le_one_add_prod_of_constantRankDistDiffSet_mod_four_eq_two (n := n) (k := 2)
    rfl hσ hHer hcd
  have heq : (1 : ℤ) + ∏ i ∈ Finset.Icc 1 2,
        ((Matrix.fixedFieldCard σ : ℤ) ^ (n - i + 1) + (-1 : ℤ) ^ (n - i + 1)) =
      (Matrix.fixedFieldCard σ : ℤ) ^ (2 * n - 1) +
        (-1 : ℤ) ^ (n - 1) *
          ((Matrix.fixedFieldCard σ : ℤ) ^ n - (Matrix.fixedFieldCard σ : ℤ) ^ (n - 1)) := by
    have hQ := one_add_prod_two_eq (Matrix.fixedFieldCard σ : ℚ) hn
    exact_mod_cast hQ
  linarith

/-- **Thas's bound for partial spread sets in $H_n(E, \sigma)$**: for $n \ge 2$, any constant
rank-distance $n$ difference set (in particular, any partial spread set)
$U \subseteq H_n(E, \sigma)$ satisfies
$|U| \le q^{2n - 1} + (-1)^{n - 1}(q^n - q^{n - 1})$. -/
theorem ncard_le_of_partialSpreadSet_two {n : ℕ} (hn : 2 ≤ n)
    {σ : E →+* E} (hσ : FiniteField.IsQuadraticInvolution σ)
    {U : Set (Matrix (Fin n) (Fin n) E)}
    (hHer : U ⊆ (Matrix.hermitianAddSubgroup σ (Fin n) : Set (Matrix (Fin n) (Fin n) E)))
    (hcd : RankMetric.IsConstantRankDistDiffSet n U) :
    (U.ncard : ℤ) ≤
      (Matrix.fixedFieldCard σ : ℤ) ^ (2 * n - 1) +
        (-1 : ℤ) ^ (n - 1) *
          ((Matrix.fixedFieldCard σ : ℤ) ^ n - (Matrix.fixedFieldCard σ : ℤ) ^ (n - 1)) := by
  have hq2 : 2 ≤ Matrix.fixedFieldCard σ :=
    FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  have hneg := hermitianP_self_neg_of_mod_four_eq_two (n := n) (k := 2) hq2 hn rfl
  have hbound := ncard_le_one_sub_div_of_constantRankDistDiffSet (by omega : 0 < n) hn hσ hHer hcd
    hneg
  have heqQ := one_sub_hermitianValency_div_hermitianP_self_two (n := n) hq2 hn
  have hcast : 1 - (hermitianValency (Matrix.fixedFieldCard σ : ℚ) n 2 : ℝ) /
      (hermitianP (Matrix.fixedFieldCard σ : ℚ) n 2 n : ℝ) =
      (((Matrix.fixedFieldCard σ : ℤ) ^ (2 * n - 1) +
        (-1 : ℤ) ^ (n - 1) *
          ((Matrix.fixedFieldCard σ : ℤ) ^ n - (Matrix.fixedFieldCard σ : ℤ) ^ (n - 1)) : ℤ) :
        ℝ) := by
    have h1 := congr_arg (Rat.cast (K := ℝ)) heqQ
    push_cast at h1 ⊢
    exact h1
  have hboundR : ((U.ncard : ℤ) : ℝ) ≤
      (((Matrix.fixedFieldCard σ : ℤ) ^ (2 * n - 1) +
        (-1 : ℤ) ^ (n - 1) *
          ((Matrix.fixedFieldCard σ : ℤ) ^ n - (Matrix.fixedFieldCard σ : ℤ) ^ (n - 1)) : ℤ) :
        ℝ) := by
    rw [Int.cast_natCast, ← hcast]
    exact hbound
  exact Int.cast_le.mp hboundR

/-- **Two-distance rank-$\le 2$ bound for odd $n \ge 3$**: if $n \ge 3$ is odd and
$U \subseteq H_n(E, \sigma)$ satisfies $\mathrm{rank}(x - y) \le 2$ for all $x, y \in U$, then
$|U| \le q^{2n - 1} + q^n - q^{n - 1}$; moreover, if equality holds, then for every $A \in U$ the
translate $\{A - B \mid B \in U\}$ is a constant rank-distance $2$ set. -/
theorem ncard_le_and_eq_implies_rank_two_of_rank_le_two_odd {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
    {σ : E →+* E} (hσ : FiniteField.IsQuadraticInvolution σ)
    {U : Set (Matrix (Fin n) (Fin n) E)}
    (hHer : U ⊆ (Matrix.hermitianAddSubgroup σ (Fin n) : Set (Matrix (Fin n) (Fin n) E)))
    (hle2 : ∀ x ∈ U, ∀ y ∈ U, (x - y).rank ≤ 2) :
    (U.ncard : ℤ) ≤
      (Matrix.fixedFieldCard σ : ℤ) ^ (2 * n - 1) +
        (Matrix.fixedFieldCard σ : ℤ) ^ n - (Matrix.fixedFieldCard σ : ℤ) ^ (n - 1) ∧
    ((U.ncard : ℤ) =
        (Matrix.fixedFieldCard σ : ℤ) ^ (2 * n - 1) +
          (Matrix.fixedFieldCard σ : ℤ) ^ n - (Matrix.fixedFieldCard σ : ℤ) ^ (n - 1) →
      ∀ A ∈ U, RankMetric.IsConstantRankDistSet 2 ((fun B ↦ A - B) '' U)) := by
  classical
  set q : ℕ := Matrix.fixedFieldCard σ
  have hq2 : 2 ≤ q := FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)
  let _ : Fintype (Matrix.hermitianAddSubgroup σ (Fin n)) := Fintype.ofFinite _
  let Y : Set (Matrix.hermitianAddSubgroup σ (Fin n)) := Subtype.val ⁻¹' U
  have hcard : Y.ncard = U.ncard := ncard_preimage_hermitianSubgroup hHer
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  let i2 : Fin (n + 1) := ⟨2, by omega⟩
  let iN : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hE := isPrimitiveIdempotentBasis_hermitianMatrixScheme (n := n) hσ
  have hsd := isFormallySelfDual_hermitianMatrixScheme (n := n) hσ
  have htwo : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y →
      hermitianMatrixSchemeAdj σ n i1 x y = 1 ∨ hermitianMatrixSchemeAdj σ n i2 x y = 1 := by
    intro x hx y hy hxy
    have hrle : (y.1 - x.1).rank ≤ 2 := hle2 y.1 hy x.1 hx
    have hr0 : (y.1 - x.1).rank ≠ 0 := fun h0 ↦ hxy <| by
      have hsub0 : y - x = 0 := (hermitianRankClass_eq_zero_iff σ n (y - x)).mp (Fin.ext h0)
      exact (sub_eq_zero.mp hsub0).symm
    rcases (by omega : (y.1 - x.1).rank = 1 ∨ (y.1 - x.1).rank = 2) with hr1 | hr2
    · left; rw [hermitianMatrixSchemeAdj_apply]; simp [i1, hr1]
    · right; rw [hermitianMatrixSchemeAdj_apply]; simp [i2, hr2]
  have hval_eq : ∀ r : Fin (n + 1), (valency (hermitianMatrixSchemeAdj σ n) r : ℝ) =
      (hermitianValency (q : ℚ) n r.val : ℝ) := fun r ↦ by
    exact_mod_cast valency_hermitianMatrixScheme_eq_hermitianValency hσ r
  have hmN : (multiplicity (hermitianMatrixSchemeIdempotent (n := n) (σ := σ) iN) : ℝ) =
      (hermitianValency (q : ℚ) n n : ℝ) := by
    rw [hsd.multiplicity_eq_valency iN, hval_eq iN]
  have hQ_eq : ∀ r : Fin (n + 1),
      (secondEigenmatrix (hermitianMatrixSchemeAdj σ n)
        (hermitianMatrixSchemeIdempotent (n := n) (σ := σ)) r iN).re /
          (hermitianValency (q : ℚ) n n : ℝ) =
        (hermitianP (q : ℚ) n r.val n / hermitianValency (q : ℚ) n r.val : ℝ) := fun r ↦ by
    have hrec := hsd.div_valency_symm r iN
    have hQ : secondEigenmatrix (hermitianMatrixSchemeAdj σ n)
        (hermitianMatrixSchemeIdempotent (n := n) (σ := σ)) r iN =
      firstEigenmatrix (hermitianMatrixSchemeAdj σ n)
        (hermitianMatrixSchemeIdempotent (n := n) (σ := σ)) r iN :=
      (congr_fun (congr_fun hsd r) iN).symm
    rw [hQ, ← hval_eq iN, ← hrec, hval_eq r, firstEigenmatrix_hermitianMatrixScheme hσ iN r]
    simp [iN, q]
  have hvalN_pos : (0 : ℝ) < (hermitianValency (q : ℚ) n n : ℝ) := by
    exact_mod_cast hermitianValency_pos hq2 le_rfl
  have hltQ : hermitianP (q : ℚ) n 1 n / hermitianValency (q : ℚ) n 1 <
      hermitianP (q : ℚ) n 2 n / hermitianValency (q : ℚ) n 2 :=
    hermitianP_self_one_div_lt_two_div hq2 hn hn3
  have hneg2Q : hermitianP (q : ℚ) n 2 n / hermitianValency (q : ℚ) n 2 < 0 :=
    hermitianP_self_two_div_neg hq2 (by omega)
  have hlt : (secondEigenmatrix (hermitianMatrixSchemeAdj σ n)
        (hermitianMatrixSchemeIdempotent (n := n) (σ := σ)) i1 iN).re <
      (secondEigenmatrix (hermitianMatrixSchemeAdj σ n)
        (hermitianMatrixSchemeIdempotent (n := n) (σ := σ)) i2 iN).re := by
    have h1 := hQ_eq i1
    have h2 := hQ_eq i2
    have hltR : (hermitianP (q : ℚ) n 1 n / hermitianValency (q : ℚ) n 1 : ℝ) <
        (hermitianP (q : ℚ) n 2 n / hermitianValency (q : ℚ) n 2 : ℝ) := by exact_mod_cast hltQ
    rw [div_eq_iff hvalN_pos.ne'] at h1 h2
    nlinarith
  have hneg2 : (secondEigenmatrix (hermitianMatrixSchemeAdj σ n)
        (hermitianMatrixSchemeIdempotent (n := n) (σ := σ)) i2 iN).re < 0 := by
    have h2 := hQ_eq i2
    have hnegR : (hermitianP (q : ℚ) n 2 n / hermitianValency (q : ℚ) n 2 : ℝ) < 0 := by
      exact_mod_cast hneg2Q
    rw [div_eq_iff hvalN_pos.ne'] at h2
    nlinarith
  have hrhs_eq : 1 - (multiplicity (hermitianMatrixSchemeIdempotent (n := n) (σ := σ) iN) : ℝ) /
        (secondEigenmatrix (hermitianMatrixSchemeAdj σ n)
          (hermitianMatrixSchemeIdempotent (n := n) (σ := σ)) i2 iN).re =
      (((q : ℤ) ^ (2 * n - 1) + (q : ℤ) ^ n - (q : ℤ) ^ (n - 1) : ℤ) : ℝ) := by
    rw [hmN]
    have h2 : (secondEigenmatrix (hermitianMatrixSchemeAdj σ n)
        (hermitianMatrixSchemeIdempotent (n := n) (σ := σ)) i2 iN).re /
          (hermitianValency (q : ℚ) n n : ℝ) =
        ((hermitianP (q : ℚ) n 2 n / hermitianValency (q : ℚ) n 2 : ℚ) : ℝ) := by
      simpa [i2] using hQ_eq i2
    have hratio : (hermitianValency (q : ℚ) n n : ℝ) /
        (secondEigenmatrix (hermitianMatrixSchemeAdj σ n)
          (hermitianMatrixSchemeIdempotent (n := n) (σ := σ)) i2 iN).re =
        1 / ((hermitianP (q : ℚ) n 2 n / hermitianValency (q : ℚ) n 2 : ℚ) : ℝ) := by
      rw [← h2, one_div_div]
    rw [hratio]
    have hQ := one_sub_inv_hermitianP_self_two_div hq2 hn hn3
    have hR := congr_arg (Rat.cast (K := ℝ)) hQ
    push_cast at hR ⊢
    exact hR
  have hi10 : i1 ≠ 0 := by intro h; have := congr_arg Fin.val h; simp [i1] at this
  have hi20 : i2 ≠ 0 := by intro h; have := congr_arg Fin.val h; simp [i2] at this
  have hi12 : i1 ≠ i2 := by intro h; have := congr_arg Fin.val h; simp [i1, i2] at this
  constructor
  · have hb := hE.ncard_le_two_rel hi10 hi20 hi12 htwo hlt.le hneg2
    rw [hcard, hrhs_eq] at hb
    exact (Int.cast_le (R := ℝ)).mp (by rw [Int.cast_natCast]; exact hb)
  · intro heq A hA
    have heqR : (Y.ncard : ℝ) =
        1 - (multiplicity (hermitianMatrixSchemeIdempotent (n := n) (σ := σ) iN) : ℝ) /
          (secondEigenmatrix (hermitianMatrixSchemeAdj σ n)
            (hermitianMatrixSchemeIdempotent (n := n) (σ := σ)) i2 iN).re := by
      rw [hcard, hrhs_eq]
      exact_mod_cast heq
    have hrel := hE.rel_second_of_two_rel_eq hi10 hi20 hi12 htwo hlt hneg2 heqR
    have hdiff : RankMetric.IsConstantRankDistDiffSet 2 U := by
      intro x hx y hy hxy
      have hne : (⟨y, hHer hy⟩ : Matrix.hermitianAddSubgroup σ (Fin n)) ≠ ⟨x, hHer hx⟩ :=
        fun h ↦ hxy (congr_arg Subtype.val h).symm
      have h1 := hrel ⟨y, hHer hy⟩ hy ⟨x, hHer hx⟩ hx hne
      rw [hermitianMatrixSchemeAdj_apply] at h1
      by_contra hne2
      simp [i2, hne2] at h1
    exact RankMetric.isConstantRankDistSet_translate_sub hdiff hA

end DelsarteBounds

section Witness

/-- **Concrete non-vacuity witness** on $\mathbb{F}_4 = \mathrm{GaloisField}\,2\,2$
($q = 2, n = 2$): `hermitianMatrixSchemeAdj` is a formally self-dual symmetric association scheme
with valencies $k_1 = 5$, $k_2 = 10$ and full-rank eigenvalue $P_{2, 2} = -2$. -/
theorem hermitianMatrixScheme_galoisField_two_two_witness :
    let σ := iterateFrobenius (GaloisField 2 2) 2 1
    let hσ : FiniteField.IsQuadraticInvolution σ :=
      FiniteField.isQuadraticInvolution_frobenius_galoisField_two_two
    ∃ (_ : Fintype (Matrix.hermitianAddSubgroup σ (Fin 2)))
      (_ : DecidableEq (Matrix.hermitianAddSubgroup σ (Fin 2))),
      IsSymmAssociationScheme (0 : Fin 3) (hermitianMatrixSchemeAdj σ 2) ∧
      (isPrimitiveIdempotentBasis_hermitianMatrixScheme (n := 2) hσ).IsFormallySelfDual ∧
      valency (hermitianMatrixSchemeAdj σ 2) 1 = 5 ∧
      valency (hermitianMatrixSchemeAdj σ 2) 2 = 10 ∧
      firstEigenmatrix (hermitianMatrixSchemeAdj σ 2)
        (hermitianMatrixSchemeIdempotent (n := 2) (σ := σ)) 2 2 = -2 := by
  classical
  let σ := iterateFrobenius (GaloisField 2 2) 2 1
  have hσ : FiniteField.IsQuadraticInvolution σ :=
    FiniteField.isQuadraticInvolution_frobenius_galoisField_two_two
  let _ : Fintype (Matrix.hermitianAddSubgroup σ (Fin 2)) := Fintype.ofFinite _
  have hq : Matrix.fixedFieldCard σ = 2 := by
    have hsq := hσ.natCard_eq_natCard_eqLocusField_sq
    rw [GaloisField.card 2 2 two_ne_zero] at hsq
    change Matrix.fixedFieldCard σ = 2
    nlinarith [FiniteField.IsQuadraticInvolution.one_lt_natCard_eqLocusField (σ := σ)]
  refine ⟨inferInstance, inferInstance, isSymmAssociationScheme_hermitianMatrixScheme hσ 2,
    isFormallySelfDual_hermitianMatrixScheme (n := 2) hσ, ?_, ?_, ?_⟩
  · have hv := valency_hermitianMatrixScheme_eq_hermitianValency (n := 2) hσ 1
    rw [hq] at hv
    have hv5 : hermitianValency (2 : ℚ) 2 1 = 5 := hermitianValency_two_two_one
    exact_mod_cast hv.trans hv5
  · have hv := valency_hermitianMatrixScheme_eq_hermitianValency (n := 2) hσ 2
    rw [hq] at hv
    have hv10 : hermitianValency (2 : ℚ) 2 2 = 10 := hermitianValency_two_two_two
    exact_mod_cast hv.trans hv10
  · rw [firstEigenmatrix_hermitianMatrixScheme (n := 2) hσ 2 2, hq]
    have hp : hermitianP (2 : ℚ) 2 2 2 = -2 := hermitianP_two_two_two_two
    exact_mod_cast hp

end Witness

end AssociationScheme
