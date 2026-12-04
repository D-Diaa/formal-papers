module

public import Mathlib.Algebra.CharP.Defs
public import PaperLib.Combinatorics.Matroid.Representable
public import PaperLib.Combinatorics.Matroid.UniformTutte
public import PaperLib.InformationTheory.Coding.MDSArc.BasisSet
public import PaperLib.InformationTheory.Coding.SingletonBound

import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Normal Rational Curves, Characteristic-`2` Hyperovals, and the MDS Conjecture Bridges

This module constructs the canonical extremal examples of MDS basis sets over finite fields and
establishes the equivalences between the MDS Conjecture
(`PaperLib.InformationTheory.MDSConjectureFor`), Maximum Distance Separable linear codes
(`IsMDS`), and `F`-representability of uniform matroids (`Matroid.unif`):

1. **Normal rational curves (`PaperLib.InformationTheory.normalRationalCurve`)**:
   In `Fin k → F` (`k ≥ 1`), the projective moment curve `{(1, t, ..., t^(k-1)) : t ∈ F}` union the
   point at infinity `(0, ..., 0, 1)` is an MDS basis set of cardinality `q + 1` whenever `2 ≤ k`.
2. **Characteristic-`2` regular and dual hyperovals
   (`PaperLib.InformationTheory.regularHyperoval`)**:
   Adjoining the nucleus `(0, 1, 0)` to `normalRationalCurve F 3` produces a `(q + 2)`-element set
   in `Fin 3 → F` that is an MDS basis set when `CharP F 2` (and fails when `ringChar F ≠ 2`), and
   by MDS duality yields a `(q + 2)`-element MDS basis set in `Fin (q - 1) → F` when `4 ≤ q`.
3. **The MDS Conjecture (`PaperLib.InformationTheory.MDSConjectureFor`,
   `PaperLib.InformationTheory.MDSConjecture`)**:
   Canonical `Prop` predicates for Segre's 1955 MDS Conjecture together with their sharp bridges to
   nontrivial MDS linear codes (`2 ≤ dim C ≤ q`) and uniform matroids `Matroid.unif r n`
   (`2 ≤ r`, `r + 2 ≤ n`).

## Main definitions

* `PaperLib.InformationTheory.momentVec`, `PaperLib.InformationTheory.inftyVec`,
  `PaperLib.InformationTheory.normalRationalCurve`: moment-curve vectors, point at infinity, and
  the projective normal rational curve.
* `PaperLib.InformationTheory.nucleusVec`, `PaperLib.InformationTheory.regularHyperoval`: conic
  nucleus and regular characteristic-`2` hyperoval.
* `PaperLib.InformationTheory.mdsMaxSize`, `PaperLib.InformationTheory.MDSConjectureFor`,
  `PaperLib.InformationTheory.MDSConjecture`: conjectured extremal arc size and Segre's MDS
  Conjecture.

## Main results

* `PaperLib.InformationTheory.card_normalRationalCurve`,
  `PaperLib.InformationTheory.isMDSBasisSet_normalRationalCurve`: cardinality and MDS basis-set
  property of the normal rational curve.
* `PaperLib.InformationTheory.card_regularHyperoval`,
  `PaperLib.InformationTheory.isMDSBasisSet_regularHyperoval`,
  `PaperLib.InformationTheory.not_isMDSBasisSet_regularHyperoval_of_ringChar_ne_two`,
  `PaperLib.InformationTheory.exists_dual_hyperoval`: cardinality, characteristic-`2` sharpness,
  and dual hyperoval construction.
* `PaperLib.InformationTheory.mdsConjectureFor_iff_forall_module`,
  `PaperLib.InformationTheory.MDSConjectureFor.card_le_of_isMDS`,
  `PaperLib.InformationTheory.isRepresentableOver_unif_of_le_mdsMaxSize`,
  `PaperLib.InformationTheory.MDSConjectureFor.isRepresentableOver_unif_iff`: coordinate-free
  formulation and bridges to MDS linear codes and uniform-matroid representability.

## References

* S. Ball, *On sets of vectors of a finite vector space in which every subset of basis size is a
  basis*, Journal of the European Mathematical Society **14** (2012), no. 3, 733–748,
  `doi:10.4171/jems/316`.
* B. Segre, *Ovals in a finite projective plane*, Canadian Journal of Mathematics (1955),
  `doi:10.4153/cjm-1955-045-x`.
* J. W. P. Hirschfeld, *Projective Geometries over Finite Fields*, 2nd ed., Oxford University
  Press, 1998, `doi:10.1093/oso/9780198502951.001.0001`, ISBN 978-0-19-850295-1.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library, vol. 16, North-Holland, Amsterdam, 1977, ISBN 0-444-85193-3.
-/

public section

noncomputable section

open Finset Function Matrix TauCeti

namespace PaperLib.InformationTheory

/-! ### 1. Projective Reed–Solomon normal rational curves -/

section NormalRationalCurve

/-- Moment curve vector `(1, t, t^2, ..., t^(k - 1))` in `Fin k → R`. -/
def momentVec (k : ℕ) {R : Type*} [Semiring R] (t : R) : Fin k → R :=
  fun i ↦ t ^ (i : ℕ)

private lemma getD_eq_getElem_of_lt {α : Type*} (L : List α) (d : α) {i : ℕ} (hi : i < L.length) :
    L.getD i d = L[i] := by
  simp [List.getD, hi]

/-- Coordinate `i` of `momentVec k t` equals `t ^ (i : ℕ)`. -/
@[simp]
theorem momentVec_apply (k : ℕ) {R : Type*} [Semiring R] (t : R) (i : Fin k) :
    momentVec k t i = t ^ (i : ℕ) := (rfl)

/-- Point at infinity `(0, ..., 0, 1)` on the degree-`(k - 1)` normal rational curve in
`Fin k → R`. -/
def inftyVec (R : Type*) [Zero R] [One R] (k : ℕ) : Fin k → R :=
  fun i ↦ if i.1 + 1 = k then 1 else 0

/-- Coordinate `i` of `inftyVec R k` is `1` at the last index `i + 1 = k` and `0` otherwise. -/
@[simp]
theorem inftyVec_apply (R : Type*) [Zero R] [One R] (k : ℕ) (i : Fin k) :
    inftyVec R k i = if i.1 + 1 = k then 1 else 0 := (rfl)

/-- The **normal rational curve** `normalRationalCurve F k ⊆ Fin k → F`, consisting of all moment
vectors `momentVec k t` (`t : F`) together with `inftyVec F k`. -/
def normalRationalCurve (F : Type*) [Semiring F] [Fintype F] [DecidableEq F] (k : ℕ) :
    Finset (Fin k → F) :=
  insert (inftyVec F k) (Finset.univ.image (momentVec k))

/-- Explicit definition of `normalRationalCurve`. -/
theorem normalRationalCurve_def (F : Type*) [Semiring F] [Fintype F] [DecidableEq F] (k : ℕ) :
    normalRationalCurve F k = insert (inftyVec F k) (Finset.univ.image (momentVec k)) := (rfl)

/-- For `2 ≤ k`, the moment-curve map `momentVec k : R → (Fin k → R)` is injective. -/
theorem momentVec_injective {k : ℕ} {R : Type*} [Semiring R] (hk : 2 ≤ k) :
    Function.Injective (momentVec (R := R) k) := by
  intro a b hab
  have h1 := congrFun hab ⟨1, by omega⟩
  simpa [momentVec_apply] using h1

/-- For `2 ≤ k`, the point at infinity `inftyVec F k` does not lie in the image of `momentVec k`. -/
theorem inftyVec_notMem_image_momentVec (F : Type*) [Semiring F] [Nontrivial F] [Fintype F]
    [DecidableEq F] {k : ℕ} (hk : 2 ≤ k) :
    inftyVec F k ∉ Finset.univ.image (momentVec (R := F) k) := by
  intro hmem
  obtain ⟨t, -, heq⟩ := Finset.mem_image.mp hmem
  have h0 := congrFun heq ⟨0, by omega⟩
  simp only [momentVec_apply, pow_zero, inftyVec_apply] at h0
  have hne : (0 : ℕ) + 1 ≠ k := by omega
  simp [hne] at h0

/-- For `2 ≤ k`, `normalRationalCurve F k` has exact cardinality `Fintype.card F + 1`. -/
theorem card_normalRationalCurve (F : Type*) [Semiring F] [Nontrivial F] [Fintype F]
    [DecidableEq F] {k : ℕ} (hk : 2 ≤ k) :
    #(normalRationalCurve F k) = Fintype.card F + 1 := by
  rw [normalRationalCurve_def,
    Finset.card_insert_of_notMem (inftyVec_notMem_image_momentVec F hk),
    Finset.card_image_of_injective _ (momentVec_injective hk), Finset.card_univ]

/-- For every `k : ℕ` and every finite field `F`, `normalRationalCurve F k` is an MDS basis set in
`Fin k → F`. -/
theorem isMDSBasisSet_normalRationalCurve (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (k : ℕ) :
    IsMDSBasisSet F (normalRationalCurve F k) := by
  rw [isMDSBasisSet_fin_iff_vecListDet_ne_zero]
  intro L hnd hlen hmem
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · rw [vecListDet_of_length_eq hlen]
    simp
  · by_cases hinf : inftyVec F k ∈ L
    · rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk_pos) with ⟨m, rfl⟩
      have hidx_lt : L.idxOf (inftyVec F (m + 1)) < L.length := List.idxOf_lt_length_iff.mpr hinf
      set idx := L.idxOf (inftyVec F (m + 1))
      have hsplit : L = L.take idx ++ inftyVec F (m + 1) :: L.drop (idx + 1) := by
        have htd := (List.take_append_drop idx L).symm
        rw [List.drop_eq_getElem_cons hidx_lt, List.getElem_idxOf hidx_lt] at htd
        exact htd
      let L' : List (Fin (m + 1) → F) := L.take idx ++ L.drop (idx + 1)
      have hL'_len : L'.length = m := by
        have := congrArg List.length hsplit
        simp only [List.length_append, List.length_cons] at this
        dsimp [L']
        rw [List.length_append]
        omega
      have hL'_nodup : L'.Nodup := by
        have hnd' : (L.take idx ++ inftyVec F (m + 1) :: L.drop (idx + 1)).Nodup := hsplit ▸ hnd
        exact hnd'.sublist (List.Sublist.append_left (List.sublist_cons_self _ _) _)
      have hinf_not_L' : inftyVec F (m + 1) ∉ L' := by
        have hnd' : (L.take idx ++ inftyVec F (m + 1) :: L.drop (idx + 1)).Nodup := hsplit ▸ hnd
        rw [List.nodup_append] at hnd'
        obtain ⟨_, hnd2, hdisj⟩ := hnd'
        rw [List.nodup_cons] at hnd2
        intro hmem'
        rcases List.mem_append.mp hmem' with h1 | h2
        · exact hdisj _ h1 _ List.mem_cons_self rfl
        · exact hnd2.1 h2
      have hL'_mem_img : ∀ v ∈ L', v ∈ Finset.univ.image (momentVec (R := F) (m + 1)) := by
        intro v hv
        have hvL : v ∈ L := by
          rw [hsplit]
          rcases List.mem_append.mp hv with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
        rcases Finset.mem_insert.mp (hmem v hvL) with rfl | himg
        · exact absurd hv hinf_not_L'
        · exact himg
      have hmove : vecListDet L =
          (-1 : F) ^ (L.drop (idx + 1)).length * vecListDet (L' ++ [inftyVec F (m + 1)]) := by
        conv_lhs => rw [hsplit]
        simpa [L', List.append_assoc] using
          vecListDet_move_right (L.take idx) (L.drop (idx + 1)) [] (inftyVec F (m + 1))
      rw [hmove]
      apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      have hcat_len : (L' ++ [inftyVec F (m + 1)]).length = m + 1 := by simp [hL'_len]
      rw [vecListDet_of_length_eq hcat_len]
      let β : Fin m → F := fun i ↦
        (Finset.mem_image.mp (hL'_mem_img (L'[i.1]'(by omega)) (List.getElem_mem _))).choose
      have hβ_spec : ∀ i : Fin m, momentVec (m + 1) (β i) = L'[i.1]'(by omega) := fun i ↦
        (Finset.mem_image.mp (hL'_mem_img (L'[i.1]'(by omega)) (List.getElem_mem _))).choose_spec.2
      have hβ_inj : Function.Injective β := by
        intro i₁ i₂ hβeq
        have hveq : L'[i₁.1]'(by omega) = L'[i₂.1]'(by omega) := by
          rw [← hβ_spec i₁, ← hβ_spec i₂, hβeq]
        have hinj := List.nodup_iff_injective_get.mp hL'_nodup
        have hidx_eq := @hinj (i₁.cast hL'_len.symm) (i₂.cast hL'_len.symm) (by simpa using hveq)
        exact Fin.ext (by simpa using congrArg Fin.val hidx_eq)
      rw [Matrix.det_succ_row _ (Fin.last m)]
      have hlast_row : ∀ j : Fin (m + 1),
          vecListMatrix (L' ++ [inftyVec F (m + 1)]) (Fin.last m) j =
            if j = Fin.last m then 1 else 0 := by
        intro j
        simp only [vecListMatrix_apply, Fin.val_last]
        have hget : (L' ++ [inftyVec F (m + 1)]).getD m 0 = inftyVec F (m + 1) := by
          rw [getD_eq_getElem_of_lt _ _ (by simp [hL'_len]),
            List.getElem_append_right (by omega)]
          simp [hL'_len]
        rw [hget, inftyVec_apply]
        by_cases hj : j = Fin.last m
        · subst hj; simp
        · have hjv : j.1 ≠ m := fun h ↦ hj (Fin.ext (by simpa [Fin.val_last] using h))
          simp [hj, hjv]
      rw [Finset.sum_eq_single (Fin.last m)]
      · simp only [hlast_row, ↓reduceIte, Fin.succAbove_last, mul_one]
        have hsub_vand :
            (vecListMatrix (L' ++ [inftyVec F (m + 1)])).submatrix Fin.castSucc Fin.castSucc =
              Matrix.vandermonde β := by
          ext i j
          simp only [Matrix.submatrix_apply, vecListMatrix_apply, Matrix.vandermonde_apply,
            Fin.val_castSucc]
          have hget : (L' ++ [inftyVec F (m + 1)]).getD i.1 0 = L'[i.1]'(by omega) := by
            rw [getD_eq_getElem_of_lt _ _ (by rw [List.length_append, hL'_len]; omega),
              List.getElem_append_left (by omega)]
          rw [hget, ← hβ_spec i, momentVec_apply, Fin.val_castSucc]
        rw [hsub_vand]
        exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
          (Matrix.det_vandermonde_ne_zero_iff.mpr hβ_inj)
      · intro j _ hj_ne
        simp only [hlast_row j, hj_ne, ↓reduceIte, zero_mul, mul_zero]
      · intro hmem_univ
        exact absurd (Finset.mem_univ _) hmem_univ
    · have hL_img : ∀ v ∈ L, v ∈ Finset.univ.image (momentVec (R := F) k) := by
        intro v hv
        rcases Finset.mem_insert.mp (hmem v hv) with rfl | himg
        · exact absurd hv hinf
        · exact himg
      rw [vecListDet_of_length_eq hlen]
      let α : Fin k → F := fun i ↦
        (Finset.mem_image.mp (hL_img (L[i.1]'(by omega)) (List.getElem_mem _))).choose
      have hα_spec : ∀ i : Fin k, momentVec k (α i) = L[i.1]'(by omega) := fun i ↦
        (Finset.mem_image.mp (hL_img (L[i.1]'(by omega)) (List.getElem_mem _))).choose_spec.2
      have hα_inj : Function.Injective α := by
        intro i₁ i₂ hαeq
        have hveq : L[i₁.1]'(by omega) = L[i₂.1]'(by omega) := by
          rw [← hα_spec i₁, ← hα_spec i₂, hαeq]
        have hinj := List.nodup_iff_injective_get.mp hnd
        have hidx_eq := @hinj (i₁.cast hlen.symm) (i₂.cast hlen.symm) (by simpa using hveq)
        exact Fin.ext (by simpa using congrArg Fin.val hidx_eq)
      have hvand : vecListMatrix L = Matrix.vandermonde α := by
        ext i j
        simp only [vecListMatrix_apply, Matrix.vandermonde_apply]
        have hget : L.getD i.1 0 = L[i.1]'(by omega) := getD_eq_getElem_of_lt L 0 (by omega)
        rw [hget, ← hα_spec i, momentVec_apply]
      rw [hvand]
      exact Matrix.det_vandermonde_ne_zero_iff.mpr hα_inj

end NormalRationalCurve

/-! ### 2. Characteristic-`2` regular and dual hyperovals -/

section Hyperoval

/-- Nucleus `(0, 1, 0)` of the conic `{(1, t, t^2)} ∪ {(0, 0, 1)}` in `Fin 3 → R`. -/
def nucleusVec (R : Type*) [Zero R] [One R] : Fin 3 → R :=
  ![0, 1, 0]

/-- Explicit definition of `nucleusVec`. -/
theorem nucleusVec_def (R : Type*) [Zero R] [One R] :
    nucleusVec R = ![0, 1, 0] := (rfl)

/-- The `(q + 2)`-point **regular hyperoval** `{(1, t, t^2) : t ∈ F} ∪ {(0, 0, 1), (0, 1, 0)}` in
`Fin 3 → F`. -/
def regularHyperoval (F : Type*) [Semiring F] [Fintype F] [DecidableEq F] :
    Finset (Fin 3 → F) :=
  insert (nucleusVec F) (normalRationalCurve F 3)

/-- Explicit definition of `regularHyperoval`. -/
theorem regularHyperoval_def (F : Type*) [Semiring F] [Fintype F] [DecidableEq F] :
    regularHyperoval F = insert (nucleusVec F) (normalRationalCurve F 3) := (rfl)

/-- The nucleus `(0, 1, 0)` does not belong to the planar normal rational conic
`normalRationalCurve F 3`. -/
theorem nucleusVec_notMem_normalRationalCurve (F : Type*) [Semiring F] [Nontrivial F] [Fintype F]
    [DecidableEq F] :
    nucleusVec F ∉ normalRationalCurve F 3 := by
  intro hmem
  rcases Finset.mem_insert.mp hmem with hinf | himg
  · have h1 := congrFun hinf 1
    simp [nucleusVec, inftyVec_apply] at h1
  · obtain ⟨t, -, ht⟩ := Finset.mem_image.mp himg
    have h0 := congrFun ht 0
    simp [nucleusVec, momentVec_apply] at h0

/-- Exact cardinality `#(regularHyperoval F) = Fintype.card F + 2`. -/
theorem card_regularHyperoval (F : Type*) [Semiring F] [Nontrivial F] [Fintype F] [DecidableEq F] :
    #(regularHyperoval F) = Fintype.card F + 2 := by
  rw [regularHyperoval_def, Finset.card_insert_of_notMem (nucleusVec_notMem_normalRationalCurve F),
    card_normalRationalCurve F (by omega)]

/-- In characteristic `2`, `regularHyperoval F` is an MDS basis set of size `q + 2` in
`Fin 3 → F`. -/
theorem isMDSBasisSet_regularHyperoval (F : Type*) [Field F] [CharP F 2] [Fintype F]
    [DecidableEq F] :
    IsMDSBasisSet F (regularHyperoval F) := by
  rw [isMDSBasisSet_fin_iff_vecListDet_ne_zero]
  intro L hnd hlen hmem
  by_cases hnuc : nucleusVec F ∈ L
  · have hidx_lt : L.idxOf (nucleusVec F) < L.length := List.idxOf_lt_length_iff.mpr hnuc
    set idx := L.idxOf (nucleusVec F)
    have hsplit : L = L.take idx ++ nucleusVec F :: L.drop (idx + 1) := by
      have htd := (List.take_append_drop idx L).symm
      rw [List.drop_eq_getElem_cons hidx_lt, List.getElem_idxOf hidx_lt] at htd
      exact htd
    let L' : List (Fin 3 → F) := L.take idx ++ L.drop (idx + 1)
    have hL'_len : L'.length = 2 := by
      have := congrArg List.length hsplit
      simp only [List.length_append, List.length_cons] at this
      dsimp [L']
      rw [List.length_append]
      omega
    have hL'_nodup : L'.Nodup := by
      have hnd' : (L.take idx ++ nucleusVec F :: L.drop (idx + 1)).Nodup := hsplit ▸ hnd
      exact hnd'.sublist (List.Sublist.append_left (List.sublist_cons_self _ _) _)
    have hnuc_not_L' : nucleusVec F ∉ L' := by
      have hnd' : (L.take idx ++ nucleusVec F :: L.drop (idx + 1)).Nodup := hsplit ▸ hnd
      rw [List.nodup_append] at hnd'
      obtain ⟨_, hnd2, hdisj⟩ := hnd'
      rw [List.nodup_cons] at hnd2
      intro hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact hdisj _ h1 _ List.mem_cons_self rfl
      · exact hnd2.1 h2
    have hL'_sub : ∀ w ∈ L', w ∈ L := by
      intro w hw
      rw [hsplit]
      rcases List.mem_append.mp hw with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
    have hmove : vecListDet (nucleusVec F :: L') =
        (-1 : F) ^ (L.take idx).length * vecListDet L := by
      have hm := vecListDet_move_right ([] : List (Fin 3 → F)) (L.take idx)
        (L.drop (idx + 1)) (nucleusVec F)
      simp only [List.nil_append] at hm
      rw [← hsplit] at hm
      simpa [L'] using hm
    intro hdet0
    rw [hdet0, mul_zero] at hmove
    rcases L' with _ | ⟨u, _ | ⟨v, _ | _⟩⟩
    · simp at hL'_len
    · simp at hL'_len
    · have huv_ne : u ≠ v :=
        fun h ↦ (List.nodup_cons.mp hL'_nodup).1 (h ▸ List.mem_cons_self)
      have hu_nrc : u ∈ normalRationalCurve F 3 := by
        rcases Finset.mem_insert.mp (hmem u (hL'_sub u List.mem_cons_self)) with rfl | h
        · exact absurd List.mem_cons_self hnuc_not_L'
        · exact h
      have hv_nrc : v ∈ normalRationalCurve F 3 := by
        have hv_in : v ∈ [u, v] := List.mem_cons_of_mem u List.mem_cons_self
        rcases Finset.mem_insert.mp (hmem v (hL'_sub v hv_in)) with rfl | h
        · exact absurd hv_in hnuc_not_L'
        · exact h
      have hdet3 : vecListDet [nucleusVec F, u, v] = -(u 0 * v 2 - u 2 * v 0) := by
        rw [vecListDet_of_length_eq rfl, Matrix.det_fin_three]
        simp [vecListMatrix_apply, nucleusVec, List.getD]
        ring
      rw [hdet3, neg_eq_zero, sub_eq_zero] at hmove
      rcases Finset.mem_insert.mp hu_nrc with rfl | hu_img
      · rcases Finset.mem_insert.mp hv_nrc with rfl | hv_img
        · exact huv_ne rfl
        · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hv_img
          simp [inftyVec_apply, momentVec_apply] at hmove
      · obtain ⟨t₁, -, rfl⟩ := Finset.mem_image.mp hu_img
        rcases Finset.mem_insert.mp hv_nrc with rfl | hv_img
        · simp [inftyVec_apply, momentVec_apply] at hmove
        · obtain ⟨t₂, -, rfl⟩ := Finset.mem_image.mp hv_img
          simp only [momentVec_apply, Fin.val_zero, Fin.val_two, pow_zero, one_mul,
            mul_one] at hmove
          have hsub_sq : (t₂ - t₁) ^ 2 = 0 := by
            rw [sub_eq_add_neg, add_pow_two, CharTwo.two_eq_zero (R := F)]
            simp [hmove, CharTwo.add_self_eq_zero]
          have ht_eq : t₂ = t₁ := sub_eq_zero.mp ((pow_eq_zero_iff (by omega)).mp hsub_sq)
          exact huv_ne (ht_eq ▸ rfl)
    · simp at hL'_len
  · refine (isMDSBasisSet_fin_iff_vecListDet_ne_zero (normalRationalCurve F 3)).mp
      (isMDSBasisSet_normalRationalCurve F 3) L hnd hlen fun v hv ↦ ?_
    rcases Finset.mem_insert.mp (hmem v hv) with rfl | h
    · exact absurd hv hnuc
    · exact h

/-- In any finite field `F` with `ringChar F ≠ 2`, `regularHyperoval F` is **not** an MDS basis set
because `(0, 1, 0)`, `(1, 1, 1)`, and `(1, -1, 1)` are three distinct vectors in
`regularHyperoval F`
spanning a `2`-dimensional plane. -/
theorem not_isMDSBasisSet_regularHyperoval_of_ringChar_ne_two (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (hchar : ringChar F ≠ 2) :
    ¬ IsMDSBasisSet F (regularHyperoval F) := by
  rw [isMDSBasisSet_fin_iff_vecListDet_ne_zero]
  intro h
  have h1_ne_neg1 : (1 : F) ≠ -1 := (Ring.neg_one_ne_one_of_char_ne_two hchar).symm
  let L : List (Fin 3 → F) := [nucleusVec F, momentVec 3 1, momentVec 3 (-1)]
  have hnd : L.Nodup := by
    rw [List.nodup_cons, List.nodup_cons]
    refine ⟨?_, ?_, List.nodup_singleton _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h0 | h0)
      · have := congrFun h0 0; simp [nucleusVec, momentVec_apply] at this
      · have := congrFun h0 0; simp [nucleusVec, momentVec_apply] at this
    · simp only [List.mem_singleton]
      intro heq
      exact h1_ne_neg1 (momentVec_injective (by omega) heq)
  have hmem : ∀ v ∈ L, v ∈ regularHyperoval F := by
    intro v hv
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ 1)))
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_univ (-1))))
  have hdet0 : vecListDet L = 0 := by
    rw [vecListDet_of_length_eq rfl, Matrix.det_fin_three]
    simp [L, vecListMatrix_apply, nucleusVec, momentVec_apply, List.getD]
  exact h L hnd rfl hmem hdet0

/-- **Dual hyperoval in characteristic `2`**: for any finite field `F` of characteristic `2` with
`4 ≤ Fintype.card F`, there exists an MDS basis set `S' ⊆ Fin (Fintype.card F - 1) → F` of
cardinality `Fintype.card F + 2`. -/
theorem exists_dual_hyperoval (F : Type*) [Field F] [CharP F 2] [Fintype F]
    (hq : 4 ≤ Fintype.card F) :
    ∃ S' : Finset (Fin (Fintype.card F - 1) → F),
      #S' = Fintype.card F + 2 ∧ IsMDSBasisSet F S' := by
  classical
  have hmds := isMDSBasisSet_regularHyperoval F
  have hcard := card_regularHyperoval F
  obtain ⟨S₀, hS₀_card, hS₀_mds⟩ := hmds.exists_dual_fin_fun
    (by simp : 1 ≤ Module.finrank F (Fin 3 → F))
    (by rw [Module.finrank_fin_fun, hcard]; omega)
  have hdim_eq : #(regularHyperoval F) - Module.finrank F (Fin 3 → F) = Fintype.card F - 1 := by
    rw [hcard, Module.finrank_fin_fun]
    omega
  let e : (Fin (#(regularHyperoval F) - Module.finrank F (Fin 3 → F)) → F) ≃ₗ[F]
      (Fin (Fintype.card F - 1) → F) := LinearEquiv.funCongrLeft F F (finCongr hdim_eq.symm)
  refine ⟨S₀.map e.toEmbedding, ?_, hS₀_mds.map_linearEquiv e⟩
  rw [Finset.card_map, hS₀_card, hcard]

end Hyperoval

/-! ### 3. Segre's MDS Conjecture and equivalences with MDS codes and uniform matroids -/

section MDSConjecture

/-- Conjectured maximum cardinality `mdsMaxSize q k` of an MDS basis set in `𝔽_q^k` (`k ≤ q`):
`q + 2` when `q` is even and `k = 3` or `k + 1 = q`, and `q + 1` otherwise. -/
def mdsMaxSize (q k : ℕ) : ℕ :=
  if Even q ∧ (k = 3 ∨ k + 1 = q) then q + 2 else q + 1

/-- Explicit definition of `mdsMaxSize`. -/
theorem mdsMaxSize_def (q k : ℕ) :
    mdsMaxSize q k = if Even q ∧ (k = 3 ∨ k + 1 = q) then q + 2 else q + 1 := (rfl)

/-- **The MDS Conjecture over a finite field `F`**: for every `k ≤ Fintype.card F`, every MDS
basis set `S ⊆ Fin k → F` satisfies `#S ≤ mdsMaxSize (Fintype.card F) k`. -/
def MDSConjectureFor (F : Type*) [Field F] [Fintype F] : Prop :=
  ∀ ⦃k : ℕ⦄, k ≤ Fintype.card F →
    ∀ S : Finset (Fin k → F), IsMDSBasisSet F S → #S ≤ mdsMaxSize (Fintype.card F) k

/-- Explicit definition of `MDSConjectureFor`. -/
theorem mdsConjectureFor_def (F : Type*) [Field F] [Fintype F] :
    MDSConjectureFor F ↔
      ∀ ⦃k : ℕ⦄, k ≤ Fintype.card F →
        ∀ S : Finset (Fin k → F), IsMDSBasisSet F S → #S ≤ mdsMaxSize (Fintype.card F) k :=
  (Iff.rfl)

/-- Global universe-zero **MDS Conjecture** across all finite fields `F : Type`. -/
def MDSConjecture : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], MDSConjectureFor F

/-- Explicit definition of `MDSConjecture`. -/
theorem mdsConjecture_def :
    MDSConjecture ↔ ∀ (F : Type) [Field F] [Fintype F], MDSConjectureFor F := (Iff.rfl)

/-- Coordinate-free characterization of `MDSConjectureFor F` across arbitrary finite-dimensional
`F`-vector spaces `V`. -/
theorem mdsConjectureFor_iff_forall_module.{u} (F : Type u) [Field F] [Fintype F] :
    MDSConjectureFor F ↔
      ∀ (V : Type u) [AddCommGroup V] [Module F V] [FiniteDimensional F V],
        Module.finrank F V ≤ Fintype.card F →
          ∀ S : Finset V, IsMDSBasisSet F S →
            #S ≤ mdsMaxSize (Fintype.card F) (Module.finrank F V) := by
  constructor
  · intro h V _ _ _ hk S hS
    let b : Module.Basis (Fin (Module.finrank F V)) F V := Module.finBasis F V
    have hmap := hS.map_linearEquiv b.equivFun
    simpa using h hk (S.map b.equivFun.toEmbedding) hmap
  · intro h k hk S hS
    have hbound := h (Fin k → F) (by rw [Module.finrank_fin_fun]; exact hk) S hS
    simpa [Module.finrank_fin_fun] using hbound

/-- **MDS Conjecture → nontrivial MDS linear code length bound**: if `MDSConjectureFor F` holds,
then every MDS linear code `C : LinearCode F ι` with `2 ≤ Module.finrank F C ≤ Fintype.card F` has
block length `Fintype.card ι ≤ mdsMaxSize (Fintype.card F) (Module.finrank F C)`. -/
theorem MDSConjectureFor.card_le_of_isMDS {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] (hconj : MDSConjectureFor F) {C : LinearCode F ι} (hmds : IsMDS C)
    (hk2 : 2 ≤ Module.finrank F C) (hkq : Module.finrank F C ≤ Fintype.card F) :
    Fintype.card ι ≤ mdsMaxSize (Fintype.card F) (Module.finrank F C) := by
  classical
  have hle_n : Module.finrank F C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  obtain ⟨G, hG, hli⟩ := LinearCode.exists_isGeneratorMatrix C
  have hcols :=
    (LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hmds.ne_bot hG hli).mp hmds
  obtain ⟨hcard_S, hmds_S⟩ := isMDSBasisSet_image_col_of_linearIndepOn G hk2 hle_n hcols
  rw [← hcard_S]
  exact hconj hkq _ hmds_S

private lemma isRepresentableOver_unif_of_mdsBasisSet {F : Type*} [Field F] {r n : ℕ}
    (hrn : r ≤ n) {S : Finset (Fin r → F)} (hS : IsMDSBasisSet F S) (hcard : n ≤ #S) :
    (Matroid.unif r n).IsRepresentableOver F := by
  obtain ⟨T, hTS, hT_card⟩ := Finset.exists_subset_card_eq hcard
  have hT_mds : IsMDSBasisSet F T := hS.subset hTS
  let eT : Fin n ≃ ↥T :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe T, hT_card])
  let v : Fin n → (Fin r → F) := fun i ↦ (eT i).1
  have hv_inj : Function.Injective v := fun i j h ↦ eT.injective (Subtype.ext h)
  refine Matroid.IsRepresentableOver.of_vectorMatroid (v := v)
    (Matroid.ext_indep rfl fun I _ ↦ ?_)
  rw [Matroid.unif_ground, Matroid.unif_indep_iff, Matroid.vectorMatroid_indep_iff_linearIndepOn,
    and_iff_right (Set.subset_univ I)]
  constructor
  · intro hI_encard
    classical
    let I_fin : Finset (Fin n) := I.toFinset
    have hIfin_card : #I_fin ≤ r := by
      have hnc : I.ncard ≤ r := ENat.toNat_le_of_le_natCast hI_encard
      rwa [Set.ncard_eq_toFinset_card'] at hnc
    let U : Finset (Fin r → F) := I_fin.image v
    have hU_sub : U ⊆ T := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      exact (eT i).2
    have hli_U : LinearIndependent F (Subtype.val : ↥U → (Fin r → F)) :=
      hT_mds.linearIndepOn_of_card_le hU_sub
        (by rw [Module.finrank_fin_fun, Finset.card_image_of_injective _ hv_inj]; exact hIfin_card)
        (by rw [Module.finrank_fin_fun]; omega)
    have hI_eq : I = (I_fin : Set (Fin n)) := (Set.coe_toFinset I).symm
    rw [hI_eq]
    change LinearIndependent F (fun i : ↥I_fin ↦ v i.1)
    let f : ↥I_fin → ↥U := fun i ↦ ⟨v i.1, Finset.mem_image_of_mem v i.2⟩
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
      have hv_eq : v i₁.1 = v i₂.1 := congrArg (Subtype.val : ↥U → _) h
      exact Subtype.ext (hv_inj hv_eq)
    exact hli_U.comp f hf_inj
  · intro hli
    classical
    let _ : Fintype I := Set.Finite.fintype (Set.toFinite I)
    have hcard_le : Fintype.card I ≤ r := by
      simpa [Module.finrank_fin_fun] using hli.fintype_card_le_finrank
    rw [← (Set.toFinite I).cast_ncard_eq, Set.ncard_eq_toFinset_card' I, Set.toFinset_card]
    exact Nat.cast_le.mpr hcard_le

/-- **Unconditional existence of `F`-representations of `Matroid.unif r n`** whenever `2 ≤ r`,
`r + 2 ≤ n`, and `n ≤ mdsMaxSize (Fintype.card F) r`, realized via normal rational curves and
characteristic-`2` regular / dual hyperovals. -/
theorem isRepresentableOver_unif_of_le_mdsMaxSize {F : Type*} [Field F] [Fintype F]
    {r n : ℕ} (hr2 : 2 ≤ r) (hrn : r + 2 ≤ n) (hle : n ≤ mdsMaxSize (Fintype.card F) r) :
    (Matroid.unif r n).IsRepresentableOver F := by
  classical
  set q := Fintype.card F
  have hr_le_n : r ≤ n := by omega
  by_cases hle_q1 : n ≤ q + 1
  · refine isRepresentableOver_unif_of_mdsBasisSet hr_le_n
      (isMDSBasisSet_normalRationalCurve F r) ?_
    rw [card_normalRationalCurve F hr2]
    exact hle_q1
  · dsimp [mdsMaxSize] at hle
    split_ifs at hle with hexc
    · have : n = q + 2 := by omega
      obtain ⟨heven, hr_cases⟩ := hexc
      have hchar2 : CharP F 2 := by
        obtain ⟨p, hchar⟩ := CharP.exists F
        have hp : p.Prime := CharP.char_is_prime F p
        have : Fact p.Prime := ⟨hp⟩
        obtain ⟨d, _, hcard_eq⟩ := FiniteField.card F p
        have hp_even : Even (p ^ (d : ℕ)) := by rwa [← hcard_eq]
        have hp2 : p = 2 := by
          rcases hp.eq_two_or_odd' with rfl | hodd
          · rfl
          · exact absurd hp_even (Nat.not_even_iff_odd.mpr hodd.pow)
        subst hp2
        exact hchar
      rcases hr_cases with rfl | hr_dual
      · refine isRepresentableOver_unif_of_mdsBasisSet hr_le_n
          (isMDSBasisSet_regularHyperoval F) ?_
        rw [card_regularHyperoval F]
        omega
      · have hq4 : 4 ≤ q := by
          obtain ⟨m, hm⟩ := heven
          omega
        obtain ⟨S', hS'_card, hS'_mds⟩ := exists_dual_hyperoval F hq4
        have hr_eq : q - 1 = r := by omega
        subst hr_eq
        exact isRepresentableOver_unif_of_mdsBasisSet hr_le_n hS'_mds (by omega)
    · omega

private lemma exists_mdsBasisSet_of_indep_fin {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {r n : ℕ} (hr2 : 2 ≤ r) (hrn : r + 2 ≤ n) (v : Fin n → V)
    (hindep_raw : ∀ I : Set (Fin n), I.ncard ≤ r ↔ LinearIndepOn F v I) :
    ∃ S : Finset (Fin r → F), #S = n ∧ IsMDSBasisSet F S := by
  classical
  let W : Submodule F V := Submodule.span F (Set.range v)
  let vW : Fin n → W := fun i ↦ ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hindep : ∀ I : Set (Fin n), I.ncard ≤ r ↔ LinearIndepOn F vW I := by
    intro I
    rw [hindep_raw I]
    have hcomp : (W.subtype ∘ fun x : I ↦ vW x.1) = (fun x : I ↦ v x.1) := rfl
    refine ⟨fun hv_li ↦ ?_, fun hvW_li ↦ ?_⟩
    · refine LinearIndependent.of_comp W.subtype ?_
      rw [hcomp]
      exact hv_li
    · rw [LinearIndepOn, ← hcomp]
      exact hvW_li.map' W.subtype W.ker_subtype
  have : Module.Finite F W := Module.Finite.span_of_finite F (Set.finite_range v)
  obtain ⟨I₀_fin, -, hI₀_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (n := r)
      (by rw [Finset.card_fin]; omega)
  have hI₀_li : LinearIndependent F (fun x : ↥I₀_fin ↦ vW x.1) :=
    (hindep (I₀_fin : Set (Fin n))).mp (by rw [Set.ncard_coe_finset, hI₀_card])
  have hW_finrank : Module.finrank F W = r := by
    apply le_antisymm
    · have hspan_top : Submodule.span F (Set.range fun x : ↥I₀_fin ↦ vW x.1) = ⊤ := by
        rw [eq_top_iff]
        have hrange_le : Set.range vW ⊆ Submodule.span F (vW '' (I₀_fin : Set (Fin n))) := by
          rintro _ ⟨j, rfl⟩
          by_cases hj : j ∈ I₀_fin
          · exact Submodule.subset_span ⟨j, hj, rfl⟩
          · by_contra hnot_mem
            have hins_li : LinearIndepOn F vW (insert j (I₀_fin : Set (Fin n))) :=
              (linearIndepOn_insert hj).mpr ⟨hI₀_li, hnot_mem⟩
            have hncard := (hindep (insert j (I₀_fin : Set (Fin n)))).mpr hins_li
            rw [Set.ncard_insert_of_notMem hj (Finset.finite_toSet I₀_fin),
              Set.ncard_coe_finset, hI₀_card] at hncard
            omega
        have hW_span : Submodule.map W.subtype (Submodule.span F (Set.range vW)) = W := by
          rw [Submodule.map_span, ← Set.range_comp]
          rfl
        have htop_span : Submodule.span F (Set.range vW) = ⊤ := by
          apply Submodule.map_injective_of_injective W.injective_subtype
          rw [hW_span, Submodule.map_top, Submodule.range_subtype]
        have hrng : (Set.range fun x : ↥I₀_fin ↦ vW x.1) = vW '' (I₀_fin : Set (Fin n)) := by
          ext y
          simp only [Set.mem_range, Set.mem_image, Subtype.exists, Finset.mem_coe]
          exact ⟨fun ⟨a, ha, heq⟩ ↦ ⟨a, ha, heq⟩, fun ⟨a, ha, heq⟩ ↦ ⟨a, ha, heq⟩⟩
        rw [hrng, ← htop_span, Submodule.span_le]
        exact hrange_le
      rw [← finrank_top, ← hspan_top, finrank_span_eq_card hI₀_li,
        Fintype.card_coe I₀_fin, hI₀_card]
    · have hle := Submodule.finrank_le
        (Submodule.span F (Set.range fun x : ↥I₀_fin ↦ vW x.1))
      rwa [finrank_span_eq_card hI₀_li, Fintype.card_coe I₀_fin, hI₀_card] at hle
  obtain ⟨eW⟩ : Nonempty (W ≃ₗ[F] (Fin r → F)) :=
    ⟨((Module.finBasis F W).reindex (finCongr hW_finrank)).equivFun⟩
  let G : Matrix (Fin r) (Fin n) F := Matrix.of fun i j ↦ eW (vW j) i
  have hG_cols : ∀ t : Set (Fin n), t.ncard = r → LinearIndepOn F G.col t := by
    intro t ht
    have hli_W : LinearIndepOn F vW t := (hindep t).mp (le_of_eq ht)
    have hcol_eq : G.col = (eW : W →ₗ[F] (Fin r → F)) ∘ vW := rfl
    rw [hcol_eq]
    exact hli_W.map' (eW : W →ₗ[F] (Fin r → F)) (LinearEquiv.ker eW)
  obtain ⟨hcard_S, hmds_S⟩ := isMDSBasisSet_image_col_of_linearIndepOn G hr2
    (by rw [Fintype.card_fin]; omega) hG_cols
  exact ⟨Finset.univ.image G.col, by rwa [Fintype.card_fin] at hcard_S, hmds_S⟩

/-- **MDS Conjecture → exact uniform-matroid representability criterion**: under
`MDSConjectureFor F`, for all `2 ≤ r` and `r + 2 ≤ n`, the uniform matroid `Matroid.unif r n` is
representable over `F` if and only if `n ≤ mdsMaxSize (Fintype.card F) r`. -/
theorem MDSConjectureFor.isRepresentableOver_unif_iff {F : Type*} [Field F] [Fintype F]
    (hconj : MDSConjectureFor F) {r n : ℕ} (hr2 : 2 ≤ r) (hrn : r + 2 ≤ n) :
    (Matroid.unif r n).IsRepresentableOver F ↔ n ≤ mdsMaxSize (Fintype.card F) r := by
  refine ⟨fun hrep ↦ ?_, isRepresentableOver_unif_of_le_mdsMaxSize hr2 hrn⟩
  classical
  obtain ⟨v, hM⟩ := hrep
  have hindep_raw : ∀ I : Set (Fin n), I.ncard ≤ r ↔ LinearIndepOn F v I := by
    intro I
    have h1 : (Matroid.unif r n).Indep I ↔
        (Matroid.vectorMatroid F v (Matroid.unif r n).E).Indep I := by rw [← hM]
    have hsubE : I ⊆ (Matroid.unif r n).E := by rw [Matroid.unif_ground]; exact Set.subset_univ I
    rw [Matroid.unif_indep_iff, Matroid.vectorMatroid_indep_iff_linearIndepOn,
      and_iff_right hsubE] at h1
    have hnc : I.ncard ≤ r ↔ I.encard ≤ r := by
      rw [← (Set.toFinite I).cast_ncard_eq, Nat.cast_le]
    rw [hnc, h1]
  obtain ⟨S, hcard_S, hmds_S⟩ := exists_mdsBasisSet_of_indep_fin hr2 hrn v hindep_raw
  by_cases hrq : r ≤ Fintype.card F
  · have hbound := hconj hrq S hmds_S
    rwa [hcard_S] at hbound
  · have hbush := hmds_S.card_le_finrank_add_one_of_card_le
      (by rw [Module.finrank_fin_fun]; omega)
    rw [hcard_S, Module.finrank_fin_fun] at hbush
    omega

end MDSConjecture

end PaperLib.InformationTheory
