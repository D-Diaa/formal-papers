module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.InformationTheory.Coding.SingletonBound
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# MDS Basis Sets, Ordered Vector-List Determinants, Bush's Theorem, and Duality

This module develops the foundational linear-algebraic and combinatorial theory of sets of vectors
`S ⊆ V` in a finite-dimensional vector space `V` over a field `F` in which every subset of size
`dim_F V` is a basis (`PaperLib.InformationTheory.IsMDSBasisSet`), corresponding to projective arcs
in `ℙ F V` and columns of generator matrices of Maximum Distance Separable (`IsMDS`) linear codes:

1. **Ordered vector-list determinants and Grassmann–Plücker / Laplace exchange**:
   `PaperLib.InformationTheory.vecListMatrix` and `PaperLib.InformationTheory.vecListDet` evaluate
   `k × k` determinants on concatenated lists of vectors in `Fin k → R` without dependent-index
   casts, satisfying adjacent-swap, block-shift, general-transposition, duplicate-vanishing,
   linear-independence characterizations, and the Laplace / Grassmann–Plücker exchange identity
   `PaperLib.InformationTheory.sum_vecListDet_eraseIdx_mul_eq`.
2. **MDS basis sets (`PaperLib.InformationTheory.IsMDSBasisSet`)**:
   Characterizations via `LinearIndepOn` and `vecListDet`, monotonicity, invariance under linear
   equivalences, column-set realization from full-column-independence matrices, and unconditional
   cardinality bounds in dimensions `0`, `1`, and `2` (`#S ≤ q + 1`).
3. **Bush's theorem (1952)**:
   When `Fintype.card F ≤ Module.finrank F V`, every MDS basis set satisfies
   `#S ≤ Module.finrank F V + 1`
   (`PaperLib.InformationTheory.IsMDSBasisSet.card_le_finrank_add_one_of_card_le`), with equality
   characterized by basis frames `insert (∑ i, (c i : F) • b i) (Finset.univ.image b)`
   (`PaperLib.InformationTheory.IsMDSBasisSet.card_eq_finrank_add_one_iff`).
4. **MDS basis-set duality**:
   Using parity-check duality of MDS linear codes (`PaperLib.InformationTheory.Coding`), any MDS
   basis set `S` of size `n ≥ k + 2` in a `k`-dimensional space (`k ≥ 1`) dualizes to an MDS basis
   set `S'` of size `n` in `Fin (n - k) → F`
   (`PaperLib.InformationTheory.IsMDSBasisSet.exists_dual_fin_fun`).

## Main definitions

* `PaperLib.InformationTheory.vecListMatrix`, `PaperLib.InformationTheory.vecListDet`,
  `PaperLib.InformationTheory.vecListDetConsLinear`: ordered vector-list matrices, determinants, and
  first-row linear functionals.
* `PaperLib.InformationTheory.IsMDSBasisSet`: predicate that every `dim_F V`-element subset of `S`
  is linearly independent and spans `V`.
* `PaperLib.InformationTheory.bushFrameFinset`: the `(k + 1)`-element projective frame
  `{b₀, ..., b_{k-1}, ∑ i, cᵢ • bᵢ}`.

## Main results

* `PaperLib.InformationTheory.vecListDet_swap_adjacent`,
  `PaperLib.InformationTheory.vecListDet_move_right`,
  `PaperLib.InformationTheory.vecListDet_swap_across`,
  `PaperLib.InformationTheory.vecListDet_eq_zero_of_not_nodup`,
  `PaperLib.InformationTheory.vecListDet_ne_zero_iff_linearIndependent`,
  `PaperLib.InformationTheory.sum_vecListDet_eraseIdx_mul_eq`: alternating sign rules and
  Grassmann–Plücker / Laplace determinant exchange.
* `PaperLib.InformationTheory.isMDSBasisSet_def`,
  `PaperLib.InformationTheory.isMDSBasisSet_iff_linearIndepOn`,
  `PaperLib.InformationTheory.isMDSBasisSet_fin_iff_vecListDet_ne_zero`,
  `PaperLib.InformationTheory.IsMDSBasisSet.image_linearEquiv`,
  `PaperLib.InformationTheory.IsMDSBasisSet.card_le_of_finrank_le_two`,
  `PaperLib.InformationTheory.isMDSBasisSet_image_col_of_linearIndepOn`: MDS basis-set API and
  low-dimensional bounds.
* `PaperLib.InformationTheory.isMDSBasisSet_bushFrameFinset`,
  `PaperLib.InformationTheory.IsMDSBasisSet.card_le_finrank_add_one_of_card_le`,
  `PaperLib.InformationTheory.IsMDSBasisSet.card_eq_finrank_add_one_iff`: Bush's bound and
  extremal frame characterization.
* `PaperLib.InformationTheory.IsMDSBasisSet.exists_dual_fin_fun`: parity-check MDS basis-set
  duality.

## References

* S. Ball, *On sets of vectors of a finite vector space in which every subset of basis size is a
  basis*, Journal of the European Mathematical Society **14** (2012), no. 3, 733–748,
  `doi:10.4171/jems/316`.
* K. A. Bush, *Orthogonal arrays of index unity*, The Annals of Mathematical Statistics **23**
  (1952), no. 3, 426–434, `doi:10.1214/aoms/1177729387`.
* J. W. P. Hirschfeld, *Projective Geometries over Finite Fields*, 2nd ed., Oxford University
  Press, 1998, `doi:10.1093/oso/9780198502951.001.0001`, ISBN 978-0-19-850295-1.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library, vol. 16, North-Holland, Amsterdam, 1977, ISBN 0-444-85193-3.
-/

public section

noncomputable section

open Finset Function Matrix TauCeti
open scoped LinearAlgebra.Projectivization

namespace PaperLib.InformationTheory

/-! ### 1. Ordered vector-list determinants and Laplace / Grassmann–Plücker exchange -/

section VecListDet

/-- The `k × k` matrix whose `i`-th row (`i : Fin k`) is `L.getD i.1 0`. -/
def vecListMatrix {k : ℕ} {R : Type*} [Zero R] (L : List (Fin k → R)) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j ↦ (L.getD i.1 0) j

/-- Explicit definition of `vecListMatrix`. -/
theorem vecListMatrix_def {k : ℕ} {R : Type*} [Zero R] (L : List (Fin k → R)) :
    vecListMatrix L = Matrix.of fun i j ↦ (L.getD i.1 0) j := (rfl)

/-- Entry `(i, j)` of `vecListMatrix L` equals the `j`-th coordinate of the `i`-th vector of `L`
(defaulting to `0` when `i ≥ L.length`). -/
@[simp]
theorem vecListMatrix_apply {k : ℕ} {R : Type*} [Zero R] (L : List (Fin k → R)) (i j : Fin k) :
    vecListMatrix L i j = (L.getD i.1 0) j := (rfl)

/-- Determinant `det(L)` of an ordered list `L` of vectors in `Fin k → R`, returning
`(vecListMatrix L).det` when `L.length = k` and `0` otherwise. -/
def vecListDet {k : ℕ} {R : Type*} [CommRing R] (L : List (Fin k → R)) : R :=
  if L.length = k then (vecListMatrix L).det else 0

/-- Explicit definition of `vecListDet`. -/
theorem vecListDet_def {k : ℕ} {R : Type*} [CommRing R] (L : List (Fin k → R)) :
    vecListDet L = if L.length = k then (vecListMatrix L).det else 0 := (rfl)

/-- When `L` has length `k`, `vecListDet L` equals `(vecListMatrix L).det`. -/
theorem vecListDet_of_length_eq {k : ℕ} {R : Type*} [CommRing R] {L : List (Fin k → R)}
    (h : L.length = k) : vecListDet L = (vecListMatrix L).det := by
  simp [vecListDet, h]

/-- When `L` does not have length `k`, `vecListDet L` vanishes. -/
theorem vecListDet_of_length_ne {k : ℕ} {R : Type*} [CommRing R] {L : List (Fin k → R)}
    (h : L.length ≠ k) : vecListDet L = 0 := by
  simp [vecListDet, h]

private lemma getD_eq_getElem_of_lt {α : Type*} (L : List α) (d : α) {i : ℕ} (hi : i < L.length) :
    L.getD i d = L[i] := by
  simp [List.getD, hi]

/-- Interchanging two adjacent vectors in a concatenated list negates `vecListDet`. -/
theorem vecListDet_swap_adjacent {k : ℕ} {R : Type*} [CommRing R]
    (L₁ L₂ : List (Fin k → R)) (u v : Fin k → R) :
    vecListDet (L₁ ++ v :: u :: L₂) = -vecListDet (L₁ ++ u :: v :: L₂) := by
  have hlen_eq : (L₁ ++ v :: u :: L₂).length = (L₁ ++ u :: v :: L₂).length := by simp
  by_cases hlen : (L₁ ++ u :: v :: L₂).length = k
  · rw [vecListDet_of_length_eq (hlen_eq.trans hlen), vecListDet_of_length_eq hlen]
    have hi₁ : L₁.length < k := by simp at hlen; omega
    have hi₂ : L₁.length + 1 < k := by simp at hlen; omega
    let i₁ : Fin k := ⟨L₁.length, hi₁⟩
    let i₂ : Fin k := ⟨L₁.length + 1, hi₂⟩
    have hij : i₁ ≠ i₂ := fun h ↦ absurd (congrArg Fin.val h) (by dsimp [i₁, i₂]; omega)
    have hsub : vecListMatrix (L₁ ++ v :: u :: L₂) =
        (vecListMatrix (L₁ ++ u :: v :: L₂)).submatrix (Equiv.swap i₁ i₂) id := by
      ext r c
      simp only [vecListMatrix_apply, Matrix.submatrix_apply, id_eq]
      by_cases hr1 : r = i₁
      · subst hr1
        rw [Equiv.swap_apply_left]
        have h1 : (L₁ ++ v :: u :: L₂).getD L₁.length 0 = v := by
          rw [getD_eq_getElem_of_lt _ _ (by simp)]
          simp
        have h2 : (L₁ ++ u :: v :: L₂).getD (L₁.length + 1) 0 = v := by
          rw [getD_eq_getElem_of_lt _ _ (by simp), List.getElem_append_right (by omega)]
          simp
        exact congrFun (h1.trans h2.symm) c
      · by_cases hr2 : r = i₂
        · subst hr2
          rw [Equiv.swap_apply_right]
          have h1 : (L₁ ++ v :: u :: L₂).getD (L₁.length + 1) 0 = u := by
            rw [getD_eq_getElem_of_lt _ _ (by simp), List.getElem_append_right (by omega)]
            simp
          have h2 : (L₁ ++ u :: v :: L₂).getD L₁.length 0 = u := by
            rw [getD_eq_getElem_of_lt _ _ (by simp)]
            simp
          exact congrFun (h1.trans h2.symm) c
        · rw [Equiv.swap_apply_of_ne_of_ne hr1 hr2]
          have hval1 : r.1 ≠ L₁.length := fun h ↦ hr1 (Fin.ext h)
          have hval2 : r.1 ≠ L₁.length + 1 := fun h ↦ hr2 (Fin.ext h)
          rcases lt_or_gt_of_ne hval1 with hlt | hgt
          · have h1 : (L₁ ++ v :: u :: L₂).getD r.1 0 = L₁[r.1] := by
              rw [getD_eq_getElem_of_lt _ _ (by simp; omega), List.getElem_append_left hlt]
            have h2 : (L₁ ++ u :: v :: L₂).getD r.1 0 = L₁[r.1] := by
              rw [getD_eq_getElem_of_lt _ _ (by simp; omega), List.getElem_append_left hlt]
            exact congrFun (h1.trans h2.symm) c
          · have hgt2 : L₁.length + 2 ≤ r.1 := by omega
            have hr_lt1 : r.1 < (L₁ ++ v :: u :: L₂).length := by rw [hlen_eq, hlen]; exact r.2
            have hr_lt2 : r.1 < (L₁ ++ u :: v :: L₂).length := by rw [hlen]; exact r.2
            have hr2_lt : r.1 - (L₁.length + 2) < L₂.length := by simp at hr_lt1; omega
            have h1 : (L₁ ++ v :: u :: L₂).getD r.1 0 = L₂[r.1 - (L₁.length + 2)] := by
              rw [getD_eq_getElem_of_lt _ _ hr_lt1, List.getElem_append_right (by omega)]
              rcases Nat.exists_eq_add_of_le hgt2 with ⟨d, hd⟩
              have hidx : L₁.length + 2 + d - L₁.length = d + 2 := by omega
              have hidx2 : L₁.length + 2 + d - (L₁.length + 2) = d := by omega
              simp [hd, hidx, hidx2]
            have h2 : (L₁ ++ u :: v :: L₂).getD r.1 0 = L₂[r.1 - (L₁.length + 2)] := by
              rw [getD_eq_getElem_of_lt _ _ hr_lt2, List.getElem_append_right (by omega)]
              rcases Nat.exists_eq_add_of_le hgt2 with ⟨d, hd⟩
              have hidx : L₁.length + 2 + d - L₁.length = d + 2 := by omega
              have hidx2 : L₁.length + 2 + d - (L₁.length + 2) = d := by omega
              simp [hd, hidx, hidx2]
            exact congrFun (h1.trans h2.symm) c
    rw [hsub, Matrix.det_permute, Equiv.Perm.sign_swap hij]
    simp
  · rw [vecListDet_of_length_ne (fun h ↦ hlen (hlen_eq.symm.trans h)),
      vecListDet_of_length_ne hlen, neg_zero]

/-- Moving a vector `x` rightwards past a block `M` multiplies `vecListDet` by `(-1) ^ M.length`. -/
theorem vecListDet_move_right {k : ℕ} {R : Type*} [CommRing R]
    (L₁ M L₂ : List (Fin k → R)) (x : Fin k → R) :
    vecListDet (L₁ ++ x :: (M ++ L₂)) = (-1) ^ M.length * vecListDet (L₁ ++ M ++ x :: L₂) := by
  induction M generalizing L₁ with
  | nil => simp
  | cons m M ih =>
    calc
      vecListDet (L₁ ++ x :: m :: (M ++ L₂))
        = -vecListDet (L₁ ++ m :: x :: (M ++ L₂)) := vecListDet_swap_adjacent L₁ (M ++ L₂) m x
      _ = -vecListDet ((L₁ ++ [m]) ++ x :: (M ++ L₂)) := by simp [List.append_assoc]
      _ = -((-1) ^ M.length * vecListDet ((L₁ ++ [m]) ++ M ++ x :: L₂)) := by rw [ih (L₁ ++ [m])]
      _ = (-1) ^ (m :: M).length * vecListDet (L₁ ++ (m :: M) ++ x :: L₂) := by
        simp only [List.length_cons, pow_succ, List.cons_append, List.append_assoc, List.nil_append]
        ring

/-- Interchanging two vectors `u` and `v` separated by an arbitrary block `M` negates
`vecListDet`. -/
theorem vecListDet_swap_across {k : ℕ} {R : Type*} [CommRing R]
    (L₁ M L₂ : List (Fin k → R)) (u v : Fin k → R) :
    vecListDet (L₁ ++ v :: (M ++ u :: L₂)) = -vecListDet (L₁ ++ u :: (M ++ v :: L₂)) := by
  rw [vecListDet_move_right L₁ M (u :: L₂) v, vecListDet_swap_adjacent (L₁ ++ M) L₂ u v,
    vecListDet_move_right L₁ M (v :: L₂) u, mul_neg]

/-- Any list `L` containing a repeated vector has `vecListDet L = 0`. -/
theorem vecListDet_eq_zero_of_not_nodup {k : ℕ} {R : Type*} [CommRing R]
    {L : List (Fin k → R)} (h : ¬ L.Nodup) : vecListDet L = 0 := by
  by_cases hlen : L.length = k
  · rw [vecListDet_of_length_eq hlen]
    have hnot_inj : ¬ Function.Injective L.get := fun hinj ↦
      h (List.nodup_iff_injective_get.mpr hinj)
    simp only [Function.Injective, not_forall] at hnot_inj
    obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot_inj
    let i' : Fin k := i.cast hlen
    let j' : Fin k := j.cast hlen
    have hij'_ne : i' ≠ j' := fun heq ↦
      hij_ne (Fin.ext (by simpa [i', j'] using congrArg Fin.val heq))
    apply Matrix.det_zero_of_row_eq hij'_ne
    ext c
    simp only [vecListMatrix_apply]
    have hi : L.getD i'.1 0 = L.get i := by
      simp only [i', Fin.val_cast, List.get_eq_getElem]
      exact getD_eq_getElem_of_lt L 0 i.2
    have hj : L.getD j'.1 0 = L.get j := by
      simp only [j', Fin.val_cast, List.get_eq_getElem]
      exact getD_eq_getElem_of_lt L 0 j.2
    rw [hi, hj, hij_eq]
  · exact vecListDet_of_length_ne hlen

/-- Over an integral domain `R`, a list `L` of `k` vectors in `Fin k → R` has `vecListDet L ≠ 0`
if and only if its `k` vectors are `R`-linearly independent. -/
theorem vecListDet_ne_zero_iff_linearIndependent {k : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    {L : List (Fin k → R)} (hlen : L.length = k) :
    vecListDet L ≠ 0 ↔ LinearIndependent R (fun i : Fin k ↦ L.get (i.cast hlen.symm)) := by
  rw [vecListDet_of_length_eq hlen]
  have hrow : (vecListMatrix L).row = fun i : Fin k ↦ L.get (i.cast hlen.symm) := by
    ext i j
    simp only [Matrix.row_apply, vecListMatrix_apply]
    have hget : L.getD i.1 0 = L[i.1]'(hlen.symm ▸ i.2) :=
      getD_eq_getElem_of_lt L 0 (hlen.symm ▸ i.2)
    rw [hget]
    rfl
  rw [← hrow]
  exact ⟨Matrix.linearIndependent_rows_of_det_ne_zero,
    fun hli ↦
      Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.Nonsingular.of_linearIndependent_row hli)⟩

/-- First-row `R`-linear map `y ↦ vecListDet (y :: Tail)` for any tail list `Tail`. -/
def vecListDetConsLinear {k : ℕ} {R : Type*} [CommRing R] (Tail : List (Fin k → R)) :
    (Fin k → R) →ₗ[R] R where
  toFun y := vecListDet (y :: Tail)
  map_add' u v := by
    by_cases hlen : (u :: Tail).length = k
    · have hlen_v : (v :: Tail).length = k := by simpa using hlen
      have hlen_uv : ((u + v) :: Tail).length = k := by simpa using hlen
      have hk : 0 < k := by simp at hlen; omega
      let i0 : Fin k := ⟨0, hk⟩
      rw [vecListDet_of_length_eq hlen_uv, vecListDet_of_length_eq hlen,
        vecListDet_of_length_eq hlen_v]
      have hupd : ∀ w : Fin k → R,
          vecListMatrix (w :: Tail) = (vecListMatrix (0 :: Tail)).updateRow i0 w := by
        intro w
        ext r c
        by_cases hr : r = i0
        · subst hr
          simp [i0, vecListMatrix_apply]
        · have hr0 : r.1 ≠ 0 := fun h ↦ hr (Fin.ext h)
          rcases Nat.exists_eq_succ_of_ne_zero hr0 with ⟨m, hm⟩
          simp [Matrix.updateRow_ne hr, vecListMatrix_apply, hm]
      rw [hupd (u + v), hupd u, hupd v, Matrix.det_updateRow_add]
    · have hlen_v : (v :: Tail).length ≠ k := by simpa using hlen
      have hlen_uv : ((u + v) :: Tail).length ≠ k := by simpa using hlen
      simp [vecListDet_of_length_ne hlen, vecListDet_of_length_ne hlen_v,
        vecListDet_of_length_ne hlen_uv]
  map_smul' c u := by
    by_cases hlen : (u :: Tail).length = k
    · have hlen_cu : ((c • u) :: Tail).length = k := by simpa using hlen
      have hk : 0 < k := by simp at hlen; omega
      let i0 : Fin k := ⟨0, hk⟩
      rw [vecListDet_of_length_eq hlen_cu, vecListDet_of_length_eq hlen, RingHom.id_apply,
        smul_eq_mul]
      have hupd : ∀ w : Fin k → R,
          vecListMatrix (w :: Tail) = (vecListMatrix (0 :: Tail)).updateRow i0 w := by
        intro w
        ext r d
        by_cases hr : r = i0
        · subst hr
          simp [i0, vecListMatrix_apply]
        · have hr0 : r.1 ≠ 0 := fun h ↦ hr (Fin.ext h)
          rcases Nat.exists_eq_succ_of_ne_zero hr0 with ⟨m, hm⟩
          simp [Matrix.updateRow_ne hr, vecListMatrix_apply, hm]
      rw [hupd (c • u), hupd u, Matrix.det_updateRow_smul]
    · have hlen_cu : ((c • u) :: Tail).length ≠ k := by simpa using hlen
      simp [vecListDet_of_length_ne hlen, vecListDet_of_length_ne hlen_cu]

/-- Evaluating `vecListDetConsLinear Tail` on `y` yields `vecListDet (y :: Tail)`. -/
@[simp]
theorem vecListDetConsLinear_apply {k : ℕ} {R : Type*} [CommRing R]
    (Tail : List (Fin k → R)) (y : Fin k → R) :
    vecListDetConsLinear Tail y = vecListDet (y :: Tail) := (rfl)

/-- **Grassmann–Plücker / Laplace determinant exchange identity**: if `W ++ L` is a list of `k`
vectors in `Fin k → F` with `vecListDet (W ++ L) ≠ 0` (so `W ++ L` forms a basis of `Fin k → F`)
and `W.length = n + 1`, then for every `X` and `y : Fin k → F`,
`∑ j : Fin (n + 1), (-1) ^ j.1 * vecListDet (y :: (W.eraseIdx j.1 ++ L)) *
  vecListDet (W[j] :: (X ++ L)) = vecListDet (W ++ L) * vecListDet (y :: (X ++ L))`. -/
theorem sum_vecListDet_eraseIdx_mul_eq {k n : ℕ} {F : Type*} [Field F]
    {W X L : List (Fin k → F)} (hW : W.length = n + 1)
    (hWL_len : (W ++ L).length = k) (hWL_det : vecListDet (W ++ L) ≠ 0) (y : Fin k → F) :
    (∑ j : Fin (n + 1),
        (-1 : F) ^ (j : ℕ) * vecListDet (y :: (W.eraseIdx j.1 ++ L)) *
          vecListDet (W[j.1]'(by omega) :: (X ++ L))) =
      vecListDet (W ++ L) * vecListDet (y :: (X ++ L)) := by
  let b : Fin k → (Fin k → F) := fun r ↦ (W ++ L)[r.1]'(by rw [hWL_len]; exact r.2)
  have hli : LinearIndependent F b := by
    have hb_eq : b = fun i : Fin k ↦ (W ++ L).get (i.cast hWL_len.symm) := by
      ext r c
      rfl
    rw [hb_eq]
    exact (vecListDet_ne_zero_iff_linearIndependent hWL_len).mp hWL_det
  have hspan_top : Submodule.span F (Set.range b) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun]
  let lhsLin : (Fin k → F) →ₗ[F] F :=
    ∑ j : Fin (n + 1),
      ((-1 : F) ^ (j : ℕ) * vecListDet (W[j.1]'(by omega) :: (X ++ L))) •
        vecListDetConsLinear (W.eraseIdx j.1 ++ L)
  let rhsLin : (Fin k → F) →ₗ[F] F :=
    vecListDet (W ++ L) • vecListDetConsLinear (X ++ L)
  suffices h_on_b : ∀ r : Fin k, lhsLin (b r) = rhsLin (b r) by
    have hy_mem : y ∈ Submodule.span F (Set.range b) := hspan_top.symm ▸ Submodule.mem_top
    have hy : lhsLin y = rhsLin y := by
      refine Submodule.span_induction (p := fun v _ ↦ lhsLin v = rhsLin v) ?_ ?_ ?_ ?_ hy_mem
      · rintro _ ⟨r, rfl⟩
        exact h_on_b r
      · simp
      · intro u v _ _ hu hv
        simp [hu, hv]
      · intro a u _ hu
        simp [hu]
    simpa [lhsLin, rhsLin, LinearMap.sum_apply, mul_assoc, mul_left_comm, mul_comm] using hy
  intro r
  dsimp only [b]
  rcases lt_or_ge r.1 (n + 1) with hrW | hrL
  · let i : Fin (n + 1) := ⟨r.1, hrW⟩
    have hgetW : (W ++ L)[r.1]'(by rw [hWL_len]; exact r.2) = W[i.1]'(by omega) :=
      List.getElem_append_left (by omega)
    rw [hgetW]
    simp only [lhsLin, rhsLin, LinearMap.sum_apply, LinearMap.smul_apply,
      vecListDetConsLinear_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · have hsplit : W = W.take i.1 ++ W[i.1]'(by omega) :: W.drop (i.1 + 1) := by
        have htd := (List.take_append_drop i.1 W).symm
        rw [List.drop_eq_getElem_cons (by omega)] at htd
        exact htd
      have herase : W.eraseIdx i.1 = W.take i.1 ++ W.drop (i.1 + 1) :=
        List.eraseIdx_eq_take_drop_succ W i.1
      have hmove : vecListDet (W[i.1]'(by omega) :: (W.eraseIdx i.1 ++ L)) =
          (-1 : F) ^ i.1 * vecListDet (W ++ L) := by
        rw [herase, List.append_assoc]
        have hm := vecListDet_move_right ([] : List (Fin k → F)) (W.take i.1)
          (W.drop (i.1 + 1) ++ L) (W[i.1]'(by omega))
        have hlen_take : (W.take i.1).length = i.1 := List.length_take_of_le (by omega)
        simp only [List.nil_append] at hm
        rw [hlen_take] at hm
        rw [hm]
        congr 2
        rw [← List.cons_append, ← List.append_assoc, ← hsplit]
      rw [hmove]
      have hpow : (-1 : F) ^ i.1 * (-1 : F) ^ i.1 = 1 := by rw [← mul_pow]; simp
      linear_combination
        vecListDet (W ++ L) * vecListDet (W[i.1]'(by omega) :: (X ++ L)) * hpow
    · intro j _ hji
      have hmem_erase : W[i.1]'(by omega) ∈ W.eraseIdx j.1 := by
        have hij_val : i.1 ≠ j.1 := fun h ↦ hji (Fin.ext h).symm
        rw [List.eraseIdx_eq_take_drop_succ]
        rcases lt_or_gt_of_ne hij_val with hlt | hgt
        · apply List.mem_append_left
          have hget_take : (W.take j.1)[i.1]'(by simp; omega) = W[i.1]'(by omega) := by simp
          rw [← hget_take]
          exact List.getElem_mem _
        · apply List.mem_append_right
          have hgt' : j.1 + 1 ≤ i.1 := by omega
          rcases Nat.exists_eq_add_of_le hgt' with ⟨d, hd⟩
          have hdrop : (W.drop (j.1 + 1))[d]'(by simp; omega) = W[i.1]'(by omega) := by
            simp [hd]
          rw [← hdrop]
          exact List.getElem_mem _
      have hnot_nodup : ¬ (W[i.1]'(by omega) :: (W.eraseIdx j.1 ++ L)).Nodup := by
        rw [List.nodup_cons]
        intro h
        exact h.1 (List.mem_append_left _ hmem_erase)
      rw [vecListDet_eq_zero_of_not_nodup hnot_nodup]
      ring
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · have hgetL : (W ++ L)[r.1]'(by rw [hWL_len]; exact r.2) =
        L[r.1 - (n + 1)]'(by simp [hW] at hWL_len; omega) := by
      rw [List.getElem_append_right (by omega)]
      simp [hW]
    rw [hgetL]
    set ℓ := L[r.1 - (n + 1)]'(by simp [hW] at hWL_len; omega)
    have hℓ_mem : ℓ ∈ L := List.getElem_mem _
    simp only [lhsLin, rhsLin, LinearMap.sum_apply, LinearMap.smul_apply,
      vecListDetConsLinear_apply, smul_eq_mul]
    have hrhs0 : vecListDet (ℓ :: (X ++ L)) = 0 :=
      vecListDet_eq_zero_of_not_nodup
        fun h ↦ (List.nodup_cons.mp h).1 (List.mem_append_right _ hℓ_mem)
    rw [hrhs0, mul_zero]
    apply Finset.sum_eq_zero
    intro j _
    have hlhs0 : vecListDet (ℓ :: (W.eraseIdx j.1 ++ L)) = 0 :=
      vecListDet_eq_zero_of_not_nodup
        fun h ↦ (List.nodup_cons.mp h).1 (List.mem_append_right _ hℓ_mem)
    rw [hlhs0]
    ring

end VecListDet

/-! ### 2. MDS basis sets and small-dimension bounds -/

section BasisSet

/-- A finite set `S` of vectors in an `F`-module `V` is an **MDS basis set** if every subset `T ⊆ S`
of cardinality `Module.finrank F V` is `F`-linearly independent and spans `V` (i.e. forms a basis
of `V`). -/
def IsMDSBasisSet (F : Type*) [DivisionRing F] {V : Type*} [AddCommGroup V] [Module F V]
    (S : Finset V) : Prop :=
  ∀ ⦃T : Finset V⦄, T ⊆ S → #T = Module.finrank F V →
    LinearIndepOn F id (T : Set V) ∧ Submodule.span F (T : Set V) = ⊤

/-- Explicit definition of `IsMDSBasisSet`. -/
theorem isMDSBasisSet_def (F : Type*) [DivisionRing F] {V : Type*} [AddCommGroup V] [Module F V]
    (S : Finset V) :
    IsMDSBasisSet F S ↔
      ∀ ⦃T : Finset V⦄, T ⊆ S → #T = Module.finrank F V →
        LinearIndepOn F id (T : Set V) ∧ Submodule.span F (T : Set V) = ⊤ := (Iff.rfl)

/-- Subset monotonicity of `IsMDSBasisSet`. -/
theorem IsMDSBasisSet.subset {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {S S' : Finset V} (hS : IsMDSBasisSet F S) (hsub : S' ⊆ S) :
    IsMDSBasisSet F S' :=
  fun _ hT hcard ↦ hS (hT.trans hsub) hcard

/-- Helper bridging `LinearIndepOn F id (T : Set V)` with `LinearIndependent F ((↑) : ↥T → V)`. -/
theorem linearIndepOn_id_coe_finset_iff {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] (T : Finset V) :
    LinearIndepOn F id (T : Set V) ↔ LinearIndependent F (Subtype.val : ↥T → V) :=
  Iff.rfl

/-- In a finite-dimensional vector space `V` over a division ring `F`, `IsMDSBasisSet F S` holds if
and only if every subset `T ⊆ S` of size `Module.finrank F V` is `F`-linearly independent. -/
theorem isMDSBasisSet_iff_linearIndepOn {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (S : Finset V) :
    IsMDSBasisSet F S ↔
      ∀ ⦃T : Finset V⦄, T ⊆ S → #T = Module.finrank F V → LinearIndepOn F id (T : Set V) := by
  refine ⟨fun h T hT hcard ↦ (h hT hcard).1, fun h T hT hcard ↦ ⟨h hT hcard, ?_⟩⟩
  have hli : LinearIndependent F (Subtype.val : ↥T → V) := h hT hcard
  apply Submodule.eq_top_of_finrank_eq
  have hspan_eq : Submodule.span F (Set.range (Subtype.val : ↥T → V)) =
      Submodule.span F (T : Set V) := by simp
  rw [← hspan_eq, finrank_span_eq_card hli, Fintype.card_coe T, hcard]

/-- When `Module.finrank F V ≤ #S`, every subset `T ⊆ S` of size at most `Module.finrank F V` is
linearly independent. -/
theorem IsMDSBasisSet.linearIndepOn_of_card_le {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {S T : Finset V} (hS : IsMDSBasisSet F S) (hT : T ⊆ S)
    (hcard_T : #T ≤ Module.finrank F V) (hcard_S : Module.finrank F V ≤ #S) :
    LinearIndepOn F id (T : Set V) := by
  classical
  have hrem : Module.finrank F V - #T ≤ #(S \ T) := by
    rw [Finset.card_sdiff_of_subset hT]
    omega
  obtain ⟨U, hUS, hcard_U⟩ := Finset.exists_subset_card_eq hrem
  let T' : Finset V := T ∪ U
  have hdisj : Disjoint T U :=
    Finset.disjoint_left.mpr fun x hxT hxU ↦ (Finset.mem_sdiff.mp (hUS hxU)).2 hxT
  have hT'_sub : T' ⊆ S :=
    Finset.union_subset hT (hUS.trans sdiff_subset)
  have hT'_card : #T' = Module.finrank F V := by
    rw [Finset.card_union_of_disjoint hdisj, hcard_U]
    omega
  exact (hS hT'_sub hT'_card).1.mono (Finset.coe_subset.mpr Finset.subset_union_left)

/-- If `1 ≤ Module.finrank F V ≤ #S`, then `0 ∉ S` for any MDS basis set `S`. -/
theorem IsMDSBasisSet.zero_notMem {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    {S : Finset V} (hS : IsMDSBasisSet F S)
    (hk : 1 ≤ Module.finrank F V) (hcard : Module.finrank F V ≤ #S) :
    (0 : V) ∉ S := by
  intro h0
  have hli := hS.linearIndepOn_of_card_le (Finset.singleton_subset_iff.mpr h0)
    (by simpa using hk) hcard
  have hne : id (0 : V) ≠ 0 := hli.ne_zero (by simp : (0 : V) ∈ (({0} : Finset V) : Set V))
  exact hne rfl

/-- Image transport of `IsMDSBasisSet` across an `F`-linear equivalence `e : V ≃ₗ[F] W`. -/
theorem IsMDSBasisSet.image_linearEquiv {F V W : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [DecidableEq W]
    {S : Finset V} (hS : IsMDSBasisSet F S) (e : V ≃ₗ[F] W) :
    IsMDSBasisSet F (S.image e) := by
  classical
  intro T hT hcard
  let T₀ : Finset V := T.image e.symm
  have hT₀_sub : T₀ ⊆ S := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp (hT hw)
    simpa using hv'
  have hT_eq : T₀.image e = T := by
    ext w
    simp [T₀]
  have hcard₀ : #T₀ = Module.finrank F V := by
    rw [LinearEquiv.finrank_eq e]
    simpa [T₀, Finset.card_image_of_injective _ e.symm.injective] using hcard
  obtain ⟨hli₀, hspan₀⟩ := hS hT₀_sub hcard₀
  have hcoe : (T : Set W) = (e : V →ₗ[F] W) '' (T₀ : Set V) := by
    rw [← hT_eq, Finset.coe_image]
    rfl
  refine ⟨?_, ?_⟩
  · rw [linearIndepOn_id_coe_finset_iff]
    have hli_map : LinearIndependent F (fun x : ↥T₀ ↦ e x.1) :=
      (LinearMap.linearIndependent_iff (e : V →ₗ[F] W) (LinearEquiv.ker e)).mpr hli₀
    let f : ↥T → ↥T₀ := fun y ↦ ⟨e.symm y.1, Finset.mem_image_of_mem e.symm y.2⟩
    have hf_inj : Function.Injective f := fun y₁ y₂ h ↦
      Subtype.ext (e.symm.injective (congrArg Subtype.val h))
    have hcomp := hli_map.comp f hf_inj
    have hfun : (fun y : ↥T ↦ e (f y).1) = (Subtype.val : ↥T → W) := by
      ext y
      simp [f]
    rwa [Function.comp_def, hfun] at hcomp
  · rw [hcoe, ← Submodule.map_span (e : V →ₗ[F] W), hspan₀, Submodule.map_top, LinearEquiv.range]

/-- Embedding transport of `IsMDSBasisSet` across an `F`-linear equivalence `e : V ≃ₗ[F] W`. -/
theorem IsMDSBasisSet.map_linearEquiv {F V W : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {S : Finset V} (hS : IsMDSBasisSet F S) (e : V ≃ₗ[F] W) :
    IsMDSBasisSet F (S.map e.toEmbedding) := by
  classical
  have himg : S.map e.toEmbedding = S.image e := by
    ext w
    simp only [Finset.mem_map, Finset.mem_image]
    rfl
  rw [himg]
  exact hS.image_linearEquiv e

/-- Determinant characterization of `IsMDSBasisSet` in `Fin k → F`: `S` is an MDS basis set if and
only if every duplicate-free list `L` of `k` elements from `S` satisfies `vecListDet L ≠ 0`. -/
theorem isMDSBasisSet_fin_iff_vecListDet_ne_zero {k : ℕ} {F : Type*} [Field F]
    (S : Finset (Fin k → F)) :
    IsMDSBasisSet F S ↔
      ∀ L : List (Fin k → F), L.Nodup → L.length = k → (∀ v ∈ L, v ∈ S) → vecListDet L ≠ 0 := by
  classical
  rw [isMDSBasisSet_iff_linearIndepOn, Module.finrank_fin_fun]
  constructor
  · intro h L hnd hlen hmem
    rw [vecListDet_ne_zero_iff_linearIndependent hlen]
    let T : Finset (Fin k → F) := L.toFinset
    have hT_sub : T ⊆ S := fun v hv ↦ hmem v (List.mem_toFinset.mp hv)
    have hT_card : #T = k := by rw [List.toFinset_card_of_nodup hnd, hlen]
    have hli_coe : LinearIndependent F (Subtype.val : ↥T → (Fin k → F)) := h hT_sub hT_card
    let f : Fin k → ↥T := fun i ↦
      ⟨L.get (i.cast hlen.symm), List.mem_toFinset.mpr (List.get_mem L _)⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hget : L.get (i.cast hlen.symm) = L.get (j.cast hlen.symm) := congrArg Subtype.val hij
      have hcast := (List.nodup_iff_injective_get.mp hnd) hget
      exact Fin.ext (by simpa using congrArg Fin.val hcast)
    exact hli_coe.comp f hf_inj
  · intro h T hT hcard
    rw [linearIndepOn_id_coe_finset_iff]
    let L : List (Fin k → F) := T.toList
    have hnd : L.Nodup := Finset.nodup_toList T
    have htoF : L.toFinset = T := Finset.toList_toFinset T
    have hlen : L.length = k := by
      rw [← List.toFinset_card_of_nodup hnd, htoF, hcard]
    have hdet := h L hnd hlen (fun v hv ↦ hT (htoF ▸ List.mem_toFinset.mpr hv))
    have hli := (vecListDet_ne_zero_iff_linearIndependent hlen).mp hdet
    let e : ↥T → Fin k := fun x ↦
      have hx : x.1 ∈ L := Finset.mem_toList.mpr x.2
      ⟨L.idxOf x.1, (List.idxOf_lt_length_iff.mpr hx).trans_eq hlen⟩
    have hleft : ∀ x : ↥T, L.get ((e x).cast hlen.symm) = x.1 := by
      intro x
      have hx : x.1 ∈ L := Finset.mem_toList.mpr x.2
      simp [e, List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hx)]
    have he_inj : Function.Injective e := by
      intro x y hxy
      apply Subtype.ext
      rw [← hleft x, ← hleft y, hxy]
    have hfn : ((fun i : Fin k ↦ L.get (i.cast hlen.symm)) ∘ e) =
        (Subtype.val : ↥T → (Fin k → F)) := funext hleft
    rw [← hfn]
    exact hli.comp e he_inj

/-- Unconditional MDS bound `#S ≤ q + 1` in dimensions `Module.finrank F V ≤ 2` over any finite
field `F`. -/
theorem IsMDSBasisSet.card_le_of_finrank_le_two {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {S : Finset V}
    (hS : IsMDSBasisSet F S) (hk : Module.finrank F V ≤ 2) :
    #S ≤ Fintype.card F + 1 := by
  classical
  have : Finite V := Module.finite_of_finite F
  let _ : Fintype V := Fintype.ofFinite V
  have hcases : Module.finrank F V = 0 ∨ Module.finrank F V = 1 ∨ Module.finrank F V = 2 := by
    omega
  rcases hcases with hk0 | hk1 | hk2
  · have hcard_V : Fintype.card V = 1 := by
      rw [Module.card_eq_pow_finrank (K := F) (V := V), hk0, pow_zero]
    have hle_V : #S ≤ Fintype.card V := Finset.card_le_univ S
    omega
  · by_cases hS_lt : #S < 1
    · omega
    · have h0 : (0 : V) ∉ S := hS.zero_notMem (by omega) (by omega)
      have hcard_V : Fintype.card V = Fintype.card F := by
        rw [Module.card_eq_pow_finrank (K := F) (V := V), hk1, pow_one]
      have hsub : S ⊆ Finset.univ.erase 0 := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hx0 ↦ h0 (hx0 ▸ hx), Finset.mem_univ x⟩
      calc
        #S ≤ #(Finset.univ.erase (0 : V)) := Finset.card_le_card hsub
        _ = Fintype.card V - 1 := Finset.card_erase_of_mem (Finset.mem_univ 0)
        _ ≤ Fintype.card F + 1 := by omega
  · by_cases hS_lt : #S < 2
    · omega
    · have hcard_le : Module.finrank F V ≤ #S := by omega
      have h0 : ∀ x ∈ S, x ≠ 0 := fun x hx hx0 ↦
        hS.zero_notMem (by omega) hcard_le (hx0 ▸ hx)
      let f : ↥S → ℙ F V := fun x ↦ Projectivization.mk F x.1 (h0 x.1 x.2)
      have hf_inj : Function.Injective f := by
        intro x y hxy
        by_contra hne
        have hval_ne : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
        obtain ⟨u, hu⟩ :=
          (Projectivization.mk_eq_mk_iff' F x.1 y.1 (h0 x.1 x.2) (h0 y.1 y.2)).mp hxy
        have hpair_sub : ({x.1, y.1} : Finset V) ⊆ S := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact x.2
          · exact Finset.mem_singleton.mp hz' ▸ y.2
        have hpair_card : #({x.1, y.1} : Finset V) = Module.finrank F V := by
          rw [Finset.card_pair hval_ne, hk2]
        have hli := (hS hpair_sub hpair_card).1
        have hdep : (-1 : F) • id x.1 + u • id y.1 = 0 := by
          simp [hu]
        have := linearIndepOn_iff'.mp hli ({x.1, y.1} : Finset V)
          (fun z ↦ if z = x.1 then (-1 : F) else u)
          (by intro z hz; exact hz)
          (by rw [Finset.sum_pair hval_ne]; simpa [hval_ne.symm] using hdep)
          x.1 (by simp)
        simp at this
      let _ : Fintype (ℙ F V) := Fintype.ofFinite (ℙ F V)
      have hcard_P : Fintype.card (ℙ F V) = Fintype.card F + 1 := by
        rw [Fintype.card_eq_nat_card, Projectivization.card_of_finrank F V hk2,
          Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
          ← Fintype.card_eq_nat_card, add_comm]
      have hle_P : Fintype.card ↥S ≤ Fintype.card (ℙ F V) :=
        Fintype.card_le_of_injective f hf_inj
      simpa [hcard_P] using hle_P

/-- Column-set realization of an MDS basis set: if `H : Matrix (Fin m) ι F`
(`2 ≤ m ≤ Fintype.card ι`)
has the property that every `m`-element subset of columns of `H` is linearly independent, then its
columns are pairwise distinct and `Finset.univ.image H.col` is an MDS basis set of cardinality
`Fintype.card ι` in `Fin m → F`. -/
theorem isMDSBasisSet_image_col_of_linearIndepOn {m : ℕ} {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] (H : Matrix (Fin m) ι F) (hm : 2 ≤ m) (hmn : m ≤ Fintype.card ι)
    (hcols : ∀ t : Set ι, t.ncard = m → LinearIndepOn F H.col t) :
    #(Finset.univ.image H.col) = Fintype.card ι ∧
      IsMDSBasisSet F (Finset.univ.image H.col) := by
  classical
  have hH_inj : Function.Injective H.col := by
    intro j₁ j₂ heq
    by_contra hj_ne
    let pair : Finset ι := {j₁, j₂}
    have hrem : m - #pair ≤ #(Finset.univ \ pair) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ pair), Finset.card_univ,
        Finset.card_pair hj_ne]
      omega
    obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hrem
    let t_fin : Finset ι := pair ∪ U
    have hdisj : Disjoint pair U :=
      Finset.disjoint_left.mpr fun x hxp hxU ↦ (Finset.mem_sdiff.mp (hU_sub hxU)).2 hxp
    have ht_card : #t_fin = m := by
      rw [Finset.card_union_of_disjoint hdisj, hU_card, Finset.card_pair hj_ne]
      omega
    have hli_t := hcols (t_fin : Set ι) (by rwa [Set.ncard_coe_finset])
    exact hj_ne (hli_t.injOn
      (Finset.subset_union_left (Finset.mem_insert_self j₁ {j₂}))
      (Finset.subset_union_left (Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂))) heq)
  refine ⟨by rw [Finset.card_image_of_injective _ hH_inj, Finset.card_univ], ?_⟩
  rw [isMDSBasisSet_iff_linearIndepOn, Module.finrank_fin_fun]
  intro T hT hT_card
  rw [linearIndepOn_id_coe_finset_iff]
  let t_fin : Finset ι := Finset.univ.filter (fun j ↦ H.col j ∈ T)
  have himg_t : t_fin.image H.col = T := by
    ext x
    simp only [t_fin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, hj, heq⟩ ↦ heq ▸ hj, fun hx ↦ ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (hT hx)
    exact ⟨j, hx, rfl⟩
  have ht_card : #t_fin = m := by
    have hcard_img := Finset.card_image_of_injective t_fin hH_inj
    rw [himg_t, hT_card] at hcard_img
    exact hcard_img.symm
  have hli_t : LinearIndependent F (fun j : ↥t_fin ↦ H.col j.1) :=
    hcols (t_fin : Set ι) (by rwa [Set.ncard_coe_finset])
  let e_t : ↥T → ↥t_fin := fun x ↦
    have hx : x.1 ∈ t_fin.image H.col := himg_t.symm ▸ x.2
    ⟨(Finset.mem_image.mp hx).choose, (Finset.mem_image.mp hx).choose_spec.1⟩
  have he_t_apply : ∀ x : ↥T, H.col (e_t x).1 = x.1 := fun x ↦ by
    have hx : x.1 ∈ t_fin.image H.col := himg_t.symm ▸ x.2
    exact (Finset.mem_image.mp hx).choose_spec.2
  have he_t_inj : Function.Injective e_t := fun x y hxy ↦
    Subtype.ext (by rw [← he_t_apply x, ← he_t_apply y, hxy])
  simpa [Function.comp_def, he_t_apply] using hli_t.comp e_t he_t_inj

end BasisSet

/-! ### 3. Bush's theorem (1952) and extremal basis frames -/

section BushTheorem

private lemma finrank_span_finset_le {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (U : Finset V) : Module.finrank F (Submodule.span F (U : Set V)) ≤ #U := by
  classical
  exact (finrank_span_le_card (R := F) (U : Set V)).trans_eq (by simp)

private lemma basis_repr_ne_zero_of_mem_sdiff {k : ℕ} {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [DecidableEq V]
    {S B : Finset V} (hS : IsMDSBasisSet F S) (hk : Module.finrank F V = k)
    (hBS : B ⊆ S) (hcard_B : #B = k) (b : Module.Basis (Fin k) F V)
    (hb_mem : ∀ i : Fin k, b i ∈ B) {u : V} (hu : u ∈ S \ B) (i : Fin k) :
    b.repr u i ≠ 0 := by
  intro hzero
  let T : Finset V := insert u (B.erase (b i))
  have hu_not_B : u ∉ B := (Finset.mem_sdiff.mp hu).2
  have hT_sub : T ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hxu | hx'
    · subst x; exact (Finset.mem_sdiff.mp hu).1
    · exact hBS (Finset.mem_of_mem_erase hx')
  have hk_pos : 1 ≤ k := Nat.one_le_of_lt i.2
  have hT_card : #T = Module.finrank F V := by
    rw [hk, Finset.card_insert_of_notMem (fun h ↦ hu_not_B (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem (hb_mem i), hcard_B]
    omega
  have hT_span := (hS hT_sub hT_card).2
  have hle_erase : Submodule.span F (T : Set V) ≤ Submodule.span F (B.erase (b i) : Set V) := by
    rw [Submodule.span_le]
    intro x hx
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with hxu | hx'
    · subst x
      rw [(b.sum_repr u).symm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hzero,
        zero_smul, zero_add]
      refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr
        ⟨fun hbij ↦ (Finset.mem_erase.mp hj).1 (b.injective hbij), hb_mem j⟩)
    · exact Submodule.subset_span (Finset.mem_coe.mpr hx')
  have hle_card := finrank_span_finset_le (F := F) (B.erase (b i))
  have herase_card : #(B.erase (b i)) = k - 1 := by
    rw [Finset.card_erase_of_mem (hb_mem i), hcard_B]
  have htop_le : k ≤ Module.finrank F (Submodule.span F (B.erase (b i) : Set V)) := by
    have := Submodule.finrank_mono hle_erase
    rwa [hT_span, finrank_top, hk] at this
  omega

/-- The `(k + 1)`-element Bush frame `{b₀, ..., b_{k-1}, ∑ i, cᵢ • bᵢ}` associated to a basis
`b : Module.Basis (Fin k) F V` and nonzero scalar weights `c : Fin k → Fˣ`. -/
def bushFrameFinset {k : ℕ} {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [DecidableEq V] (b : Module.Basis (Fin k) F V) (c : Fin k → Fˣ) : Finset V :=
  insert (∑ i : Fin k, (c i : F) • b i) (Finset.univ.image b)

/-- Explicit definition of `bushFrameFinset`. -/
theorem bushFrameFinset_def {k : ℕ} {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [DecidableEq V] (b : Module.Basis (Fin k) F V) (c : Fin k → Fˣ) :
    bushFrameFinset b c = insert (∑ i : Fin k, (c i : F) • b i) (Finset.univ.image b) := (rfl)

/-- Every Bush frame `bushFrameFinset b c` is an MDS basis set. -/
theorem isMDSBasisSet_bushFrameFinset {k : ℕ} {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [DecidableEq V] (b : Module.Basis (Fin k) F V) (c : Fin k → Fˣ) :
    IsMDSBasisSet F (bushFrameFinset b c) := by
  have : Module.Finite F V := Module.Finite.of_basis b
  have hfinrank : Module.finrank F V = k := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  rw [isMDSBasisSet_iff_linearIndepOn, hfinrank]
  intro T hT hcard
  set s := ∑ i : Fin k, (c i : F) • b i
  by_cases hs : s ∈ T
  · have hT_erase_sub : T.erase s ⊆ Finset.univ.image b := by
      intro x hx
      obtain ⟨hx_ne, hxT⟩ := Finset.mem_erase.mp hx
      rcases Finset.mem_insert.mp (hT hxT) with hxs | hmem
      · exact absurd hxs hx_ne
      · exact hmem
    have hcard_image : #(Finset.univ.image b) = k := by
      rw [Finset.card_image_of_injective _ b.injective, Finset.card_fin]
    have hcard_erase : #(T.erase s) = k - 1 := by
      rw [Finset.card_erase_of_mem hs, hcard]
    have hk_pos : 1 ≤ k := by
      have := Finset.card_pos.mpr ⟨s, hs⟩
      omega
    have hcard_sdiff : #(Finset.univ.image b \ T.erase s) = 1 := by
      rw [Finset.card_sdiff_of_subset hT_erase_sub, hcard_image, hcard_erase]
      omega
    obtain ⟨v_miss, hv_miss⟩ := Finset.card_eq_one.mp hcard_sdiff
    have hv_mem_sdiff : v_miss ∈ Finset.univ.image b \ T.erase s :=
      hv_miss ▸ Finset.mem_singleton_self _
    obtain ⟨j₀, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hv_mem_sdiff).1
    have hT_eq : T = insert s ((Finset.univ.erase j₀).image b) := by
      have herase_eq : T.erase s = (Finset.univ.erase j₀).image b := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hT_erase_sub hx)
          refine Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ i⟩, rfl⟩
          intro hij₀
          subst hij₀
          exact (Finset.mem_sdiff.mp hv_mem_sdiff).2 hx
        · rw [Finset.card_image_of_injective _ b.injective,
            Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin, hcard_erase]
      rw [← Finset.insert_erase hs, herase_eq]
    suffices hspan : Submodule.span F (T : Set V) = ⊤ by
      rw [linearIndepOn_id_coe_finset_iff, linearIndependent_iff_card_eq_finrank_span]
      have hspan_coe : Submodule.span F (Set.range (Subtype.val : ↥T → V)) =
          Submodule.span F (T : Set V) := by simp
      rw [Set.finrank, hspan_coe, hspan, finrank_top, hfinrank, Fintype.card_coe T, hcard]
    rw [eq_top_iff]
    suffices hbasis_mem : ∀ i : Fin k, b i ∈ Submodule.span F (T : Set V) by
      rw [← b.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hbasis_mem i
    intro i
    by_cases hij : i = j₀
    · subst hij
      have hs_mem : s ∈ Submodule.span F (T : Set V) :=
        Submodule.subset_span (Finset.mem_coe.mpr hs)
      have hrest_mem : (∑ j ∈ Finset.univ.erase i, (c j : F) • b j) ∈
          Submodule.span F (T : Set V) := by
        refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        rw [hT_eq]
        exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hj, rfl⟩))
      have hsub_mem : (c i : F) • b i ∈ Submodule.span F (T : Set V) := by
        have hsplit : (c i : F) • b i = s - ∑ j ∈ Finset.univ.erase i, (c j : F) • b j := by
          dsimp [s]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          abel
        rw [hsplit]
        exact Submodule.sub_mem _ hs_mem hrest_mem
      simpa using Submodule.smul_mem _ (c i : F)⁻¹ hsub_mem
    · refine Submodule.subset_span ?_
      rw [hT_eq]
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩, rfl⟩))
  · have hT_sub : T ⊆ Finset.univ.image b := by
      intro x hx
      rcases Finset.mem_insert.mp (hT hx) with hxs | hmem
      · subst x
        exact absurd hx hs
      · exact hmem
    have hli_all : LinearIndepOn F id (Set.range b) := by
      let eqv : Fin k ≃ ↥(Set.range b) := Equiv.ofInjective b b.injective
      change LinearIndependent F (Subtype.val : ↥(Set.range b) → V)
      simpa [eqv] using b.linearIndependent.comp eqv.symm eqv.symm.injective
    refine hli_all.mono fun x hx ↦ ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (hT_sub hx)
    exact ⟨i, rfl⟩

/-- Cardinality of `bushFrameFinset b c` when `2 ≤ k`: the sum `∑ i, (c i : F) • b i` is distinct
from all `k` basis vectors `b i`. -/
theorem card_bushFrameFinset {k : ℕ} {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [DecidableEq V] (b : Module.Basis (Fin k) F V) (c : Fin k → Fˣ) (hk : 2 ≤ k) :
    #(bushFrameFinset b c) = k + 1 := by
  rw [bushFrameFinset_def, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective _ b.injective, Finset.card_fin]
  intro hmem
  obtain ⟨i₀, -, heq⟩ := Finset.mem_image.mp hmem
  obtain ⟨j₀, hj₀_ne⟩ : ∃ j : Fin k, j ≠ i₀ := by
    let j1 : Fin k := ⟨0, by omega⟩
    let j2 : Fin k := ⟨1, by omega⟩
    by_cases h1 : j1 = i₀
    · exact ⟨j2, fun h2 ↦ absurd (h1.trans h2.symm) (by intro h; injection h with h'; omega)⟩
    · exact ⟨j1, h1⟩
  have hcoord := congrArg (b.coord j₀) heq
  rw [map_sum, Finset.sum_eq_single j₀] at hcoord
  · simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hj₀_ne,
      Finsupp.single_eq_same, map_smul, smul_eq_mul, mul_one] at hcoord
    exact (c j₀).ne_zero hcoord.symm
  · intro i _ hij
    simp [Module.Basis.coord_apply, hij]
  · intro hj
    exact absurd (Finset.mem_univ j₀) hj

/-- Over a finite field `F` with `Fintype.card F ≤ Module.finrank F V`, every MDS basis set
`S ⊆ V` satisfies `#S ≤ Module.finrank F V + 1`. -/
theorem IsMDSBasisSet.card_le_finrank_add_one_of_card_le {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] {S : Finset V}
    (hS : IsMDSBasisSet F S) (hqk : Fintype.card F ≤ Module.finrank F V) :
    #S ≤ Module.finrank F V + 1 := by
  classical
  set k := Module.finrank F V
  have hq_ge : 2 ≤ Fintype.card F := Fintype.one_lt_card
  by_contra! hgt
  obtain ⟨B, hBS, hcard_B⟩ := Finset.exists_subset_card_eq (by omega : k ≤ #S)
  obtain ⟨hB_li, hB_span⟩ := hS hBS hcard_B
  let eB : Fin k ≃ ↥B :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe B, hcard_B])
  have hli_eB : LinearIndependent F (fun i : Fin k ↦ (eB i : V)) := by
    have hcoe : LinearIndependent F (Subtype.val : ↥B → V) := hB_li
    exact hcoe.comp eB eB.injective
  have hspan_eB : ⊤ ≤ Submodule.span F (Set.range fun i : Fin k ↦ (eB i : V)) := by
    have hrng : (Set.range fun i : Fin k ↦ (eB i : V)) = (B : Set V) := by
      ext x
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eB i).2, fun hx ↦ ⟨eB.symm ⟨x, hx⟩, by simp⟩⟩
    rw [hrng, hB_span]
  let b : Module.Basis (Fin k) F V := Module.Basis.mk hli_eB hspan_eB
  have hb_mem : ∀ i : Fin k, b i ∈ B := fun i ↦ by
    simp [b]
  have hcard_sdiff : 2 ≤ #(S \ B) := by
    rw [Finset.card_sdiff_of_subset hBS, hcard_B]
    omega
  obtain ⟨U, hUS_B, hcard_U⟩ := Finset.exists_subset_card_eq hcard_sdiff
  obtain ⟨v, w, hvw_ne, hU_eq⟩ := Finset.card_eq_two.mp hcard_U
  have hv_mem : v ∈ S \ B := hUS_B (hU_eq ▸ Finset.mem_insert_self v {w})
  have hw_mem : w ∈ S \ B :=
    hUS_B (hU_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
  have hcoord_ne_zero : ∀ u ∈ S \ B, ∀ i : Fin k, b.repr u i ≠ 0 :=
    fun u hu i ↦ basis_repr_ne_zero_of_mem_sdiff hS rfl hBS hcard_B b hb_mem hu i
  let ratio : Fin k → Fˣ := fun i ↦
    Units.mk0 (b.repr w i / b.repr v i)
      (div_ne_zero (hcoord_ne_zero w hw_mem i) (hcoord_ne_zero v hv_mem i))
  have hlt_units : Fintype.card Fˣ < Fintype.card (Fin k) := by
    rw [Fintype.card_units, Fintype.card_fin]
    omega
  obtain ⟨i₁, i₂, hi_ne, hratio_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt ratio hlt_units
  let r : F := (ratio i₁ : F)
  have hwi₁ : b.repr w i₁ = r * b.repr v i₁ := by
    have hv1 := hcoord_ne_zero v hv_mem i₁
    dsimp [r, ratio]
    exact (div_mul_cancel₀ _ hv1).symm
  have hwi₂ : b.repr w i₂ = r * b.repr v i₂ := by
    have hv2 := hcoord_ne_zero v hv_mem i₂
    have heq_val : (ratio i₁ : F) = (ratio i₂ : F) := congrArg Units.val hratio_eq
    dsimp [r]
    rw [heq_val]
    dsimp [ratio]
    exact (div_mul_cancel₀ _ hv2).symm
  let B'' : Finset V := (B.erase (b i₁)).erase (b i₂)
  let U₁ : Finset V := insert v B''
  let T₂ : Finset V := insert w U₁
  have hbi₂_mem_erase : b i₂ ∈ B.erase (b i₁) :=
    Finset.mem_erase.mpr ⟨fun h ↦ hi_ne (b.injective h).symm, hb_mem i₂⟩
  have hv_not_B'' : v ∉ B'' := fun h ↦
    (Finset.mem_sdiff.mp hv_mem).2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
  have hw_not_ins : w ∉ U₁ := by
    intro h
    rcases Finset.mem_insert.mp h with hwu | hwB''
    · exact hvw_ne hwu.symm
    · exact (Finset.mem_sdiff.mp hw_mem).2
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwB''))
  have hT₂_sub : T₂ ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hxw | hx1
    · subst x
      exact (Finset.mem_sdiff.mp hw_mem).1
    · rcases Finset.mem_insert.mp hx1 with hxv | hx2
      · subst x
        exact (Finset.mem_sdiff.mp hv_mem).1
      · exact hBS (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx2))
  have hU₁_card : #U₁ = k - 1 := by
    dsimp [U₁]
    rw [Finset.card_insert_of_notMem hv_not_B'', Finset.card_erase_of_mem hbi₂_mem_erase,
      Finset.card_erase_of_mem (hb_mem i₁), hcard_B]
    omega
  have hT₂_card : #T₂ = k := by
    dsimp [T₂]
    rw [Finset.card_insert_of_notMem hw_not_ins, hU₁_card]
    omega
  have hT₂_span := (hS hT₂_sub hT₂_card).2
  have hw_in_span : Submodule.span F (T₂ : Set V) ≤ Submodule.span F (U₁ : Set V) := by
    rw [Submodule.span_le]
    intro x hx
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with hxw | hx'
    · subst x
      have hdiff : w - r • v =
          ∑ j ∈ (Finset.univ.erase i₁).erase i₂, (b.repr w j - r * b.repr v j) • b j := by
        have hw_sum := (b.sum_repr w).symm
        have hv_sum := (b.sum_repr v).symm
        have h1 : w - r • v = ∑ j : Fin k, (b.repr w j - r * b.repr v j) • b j := by
          conv_lhs => rw [hw_sum, hv_sum]
          rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [sub_smul, smul_smul]
        rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁), hwi₁, sub_self, zero_smul,
          zero_add,
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i₂⟩),
          hwi₂, sub_self, zero_smul, zero_add]
      have hdiff_mem : w - r • v ∈ Submodule.span F (U₁ : Set V) := by
        rw [hdiff]
        refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem ?_)
        have hj₂ : j ≠ i₂ := (Finset.mem_erase.mp hj).1
        have hj₁ : j ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        exact Finset.mem_erase.mpr ⟨fun h ↦ hj₂ (b.injective h),
          Finset.mem_erase.mpr ⟨fun h ↦ hj₁ (b.injective h), hb_mem j⟩⟩
      have hrv_mem : r • v ∈ Submodule.span F (U₁ : Set V) :=
        Submodule.smul_mem _ r
          (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self v B'')))
      simpa using Submodule.add_mem _ hdiff_mem hrv_mem
    · exact Submodule.subset_span (Finset.mem_coe.mpr hx')
  have hfinrank_lt : Module.finrank F (Submodule.span F (U₁ : Set V)) < k := by
    have hle_card := finrank_span_finset_le (F := F) U₁
    omega
  have htop_le : k ≤ Module.finrank F (Submodule.span F (U₁ : Set V)) := by
    have := Submodule.finrank_mono hw_in_span
    rwa [hT₂_span, finrank_top] at this
  omega

/-- When `Fintype.card F ≤ Module.finrank F V`, a finite subset `S ⊆ V` is an MDS basis set of
cardinality `Module.finrank F V + 1` if and only if `S = bushFrameFinset b c` for some basis
`b : Module.Basis (Fin (Module.finrank F V)) F V` and unit weights
`c : Fin (Module.finrank F V) → Fˣ`. -/
theorem IsMDSBasisSet.card_eq_finrank_add_one_iff {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [DecidableEq V]
    (hqk : Fintype.card F ≤ Module.finrank F V) (S : Finset V) :
    (IsMDSBasisSet F S ∧ #S = Module.finrank F V + 1) ↔
      ∃ (b : Module.Basis (Fin (Module.finrank F V)) F V)
        (c : Fin (Module.finrank F V) → Fˣ), S = bushFrameFinset b c := by
  set k := Module.finrank F V
  have hk2 : 2 ≤ k := le_trans Fintype.one_lt_card hqk
  constructor
  · rintro ⟨hS, hcard_S⟩
    obtain ⟨B, hBS, hcard_B⟩ := Finset.exists_subset_card_eq (by omega : k ≤ #S)
    obtain ⟨hB_li, hB_span⟩ := hS hBS hcard_B
    let eB : Fin k ≃ ↥B :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe B, hcard_B])
    have hli_eB : LinearIndependent F (fun i : Fin k ↦ (eB i : V)) := by
      have hcoe : LinearIndependent F (Subtype.val : ↥B → V) := hB_li
      exact hcoe.comp eB eB.injective
    have hspan_eB : ⊤ ≤ Submodule.span F (Set.range fun i : Fin k ↦ (eB i : V)) := by
      have hrng : (Set.range fun i : Fin k ↦ (eB i : V)) = (B : Set V) := by
        ext x
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eB i).2, fun hx ↦ ⟨eB.symm ⟨x, hx⟩, by simp⟩⟩
      rw [hrng, hB_span]
    let b : Module.Basis (Fin k) F V := Module.Basis.mk hli_eB hspan_eB
    have hb_image : Finset.univ.image b = B := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, b, Module.Basis.coe_mk]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eB i).2, fun hx ↦ ⟨eB.symm ⟨x, hx⟩, by simp⟩⟩
    have hcard_sdiff : #(S \ B) = 1 := by
      rw [Finset.card_sdiff_of_subset hBS, hcard_S, hcard_B]
      omega
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
    have hv_mem : v ∈ S \ B := hv_eq ▸ Finset.mem_singleton_self v
    have hb_mem : ∀ i : Fin k, b i ∈ B := fun i ↦
      hb_image ▸ Finset.mem_image_of_mem b (Finset.mem_univ i)
    have hcoord_ne : ∀ i : Fin k, b.repr v i ≠ 0 :=
      fun i ↦ basis_repr_ne_zero_of_mem_sdiff hS rfl hBS hcard_B b hb_mem hv_mem i
    let c : Fin k → Fˣ := fun i ↦ Units.mk0 (b.repr v i) (hcoord_ne i)
    refine ⟨b, c, ?_⟩
    have hv_sum : v = ∑ i : Fin k, (c i : F) • b i := by
      simp [c]
    rw [bushFrameFinset_def, hb_image, ← hv_sum]
    ext x
    simp only [Finset.mem_insert]
    constructor
    · intro hxS
      by_cases hxB : x ∈ B
      · exact Or.inr hxB
      · have hx_sdiff : x ∈ S \ B := Finset.mem_sdiff.mpr ⟨hxS, hxB⟩
        rw [hv_eq] at hx_sdiff
        exact Or.inl (Finset.mem_singleton.mp hx_sdiff)
    · rintro (rfl | hxB)
      · exact (Finset.mem_sdiff.mp hv_mem).1
      · exact hBS hxB
  · rintro ⟨b, c, rfl⟩
    exact ⟨isMDSBasisSet_bushFrameFinset b c, card_bushFrameFinset b c hk2⟩

end BushTheorem

/-! ### 4. Parity-check MDS duality of basis sets -/

section Duality

private lemma exists_dual_of_fin_fun {k n : ℕ} {F : Type*} [Field F]
    {S : Finset (Fin k → F)} (hS : IsMDSBasisSet F S) (hk : 1 ≤ k) (hn : k + 2 ≤ n)
    (hcard : #S = n) :
    ∃ S' : Finset (Fin (n - k) → F), #S' = n ∧ IsMDSBasisSet F S' := by
  classical
  let eS : Fin n ≃ ↥S :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe S, hcard])
  let G : Matrix (Fin k) (Fin n) F := Matrix.of fun i j ↦ (eS j).1 i
  have hG_col : ∀ j : Fin n, G.col j = (eS j).1 := fun _ ↦ rfl
  have hG_inj : Function.Injective G.col := fun j₁ j₂ h ↦
    eS.injective (Subtype.ext (by rw [← hG_col j₁, ← hG_col j₂, h]))
  have hcols_li : ∀ s : Set (Fin n), s.ncard = k → LinearIndepOn F G.col s := by
    intro s hs
    let T_idx : Finset (Fin n) := s.toFinset
    have hT_idx_card : #T_idx = k := by rwa [← Set.ncard_eq_toFinset_card']
    let T : Finset (Fin k → F) := T_idx.image G.col
    have hT_sub : T ⊆ S := by
      intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      exact (eS j).2
    have hT_card : #T = Module.finrank F (Fin k → F) := by
      rw [Module.finrank_fin_fun, Finset.card_image_of_injective _ hG_inj, hT_idx_card]
    have hli_T : LinearIndependent F (Subtype.val : ↥T → (Fin k → F)) := (hS hT_sub hT_card).1
    have hs_eq : s = (T_idx : Set (Fin n)) := (Set.coe_toFinset s).symm
    rw [hs_eq]
    change LinearIndependent F (fun j : ↥T_idx ↦ G.col j.1)
    let f : ↥T_idx → ↥T := fun j ↦ ⟨G.col j.1, Finset.mem_image_of_mem G.col j.2⟩
    have hf_inj : Function.Injective f := fun j₁ j₂ h ↦
      Subtype.ext (hG_inj (congrArg (Subtype.val : ↥T → (Fin k → F)) h))
    exact hli_T.comp f hf_inj
  obtain ⟨s₀_fin, -, hs₀_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (n := k) (by rw [Finset.card_fin]; omega)
  have hs₀_li : LinearIndependent F (fun j : ↥s₀_fin ↦ G.col j.1) :=
    hcols_li (s₀_fin : Set (Fin n)) (by rwa [Set.ncard_coe_finset])
  have hG_rank : G.rank = k := by
    apply le_antisymm
    · exact le_trans G.rank_le_card_height (by simp)
    · rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row]
      have hspan_le : Submodule.span F (Set.range fun j : ↥s₀_fin ↦ G.col j.1) ≤
          Submodule.span F (Set.range Gᵀ.row) := by
        refine Submodule.span_mono ?_
        rintro _ ⟨j, rfl⟩
        exact ⟨j.1, rfl⟩
      have hfinrank_s₀ :
          Module.finrank F (Submodule.span F (Set.range fun j : ↥s₀_fin ↦ G.col j.1)) = k := by
        rw [finrank_span_eq_card hs₀_li, Fintype.card_coe s₀_fin, hs₀_card]
      calc
        k = Module.finrank F (Submodule.span F (Set.range fun j : ↥s₀_fin ↦ G.col j.1)) :=
          hfinrank_s₀.symm
        _ ≤ Module.finrank F (Submodule.span F (Set.range Gᵀ.row)) :=
          Submodule.finrank_mono hspan_le
  have hC_finrank : Module.finrank F G.generatedBy = k := by
    rw [Matrix.finrank_generatedBy, hG_rank]
  have hC_ne_bot : G.generatedBy ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hC_finrank
    omega
  have hrow_li : LinearIndependent F G.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← Matrix.rank_eq_finrank_span_row, hG_rank, Fintype.card_fin]
  have hC_mds : IsMDS G.generatedBy := by
    rw [LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hC_ne_bot
      (Matrix.isGeneratorMatrix_generatedBy G) hrow_li, hC_finrank]
    exact hcols_li
  obtain ⟨H_raw, hH_pc, -⟩ := LinearCode.exists_isParityCheckMatrix G.generatedBy
  have hH_raw_cols :=
    (LinearCode.isMDS_iff_linearIndepOn_col_of_isParityCheckMatrix hC_ne_bot hH_pc).mp hC_mds
  obtain ⟨hcard₀, hmds₀⟩ := isMDSBasisSet_image_col_of_linearIndepOn H_raw
    (by rw [Fintype.card_fin, hC_finrank]; omega)
    (by rw [Fintype.card_fin, hC_finrank]; omega) hH_raw_cols
  let e_dim : Fin (Fintype.card (Fin n) - Module.finrank F G.generatedBy) ≃ Fin (n - k) :=
    finCongr (by rw [Fintype.card_fin, hC_finrank])
  let e_vec : (Fin (Fintype.card (Fin n) - Module.finrank F G.generatedBy) → F) ≃ₗ[F]
      (Fin (n - k) → F) := LinearEquiv.funCongrLeft F F e_dim.symm
  refine ⟨(Finset.univ.image H_raw.col).map e_vec.toEmbedding, ?_, hmds₀.map_linearEquiv e_vec⟩
  rw [Finset.card_map, hcard₀, Fintype.card_fin]

/-- **MDS basis-set duality**: if `S ⊆ V` is an MDS basis set of cardinality `n` in a
`k`-dimensional `F`-vector space `V` with `1 ≤ k` and `k + 2 ≤ n`, then there exists an MDS basis
set `S' ⊆ Fin (n - k) → F` of cardinality `n`. -/
theorem IsMDSBasisSet.exists_dual_fin_fun {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {S : Finset V}
    (hS : IsMDSBasisSet F S) (hk : 1 ≤ Module.finrank F V)
    (hn : Module.finrank F V + 2 ≤ #S) :
    ∃ S' : Finset (Fin (#S - Module.finrank F V) → F),
      #S' = #S ∧ IsMDSBasisSet F S' := by
  classical
  let bV : Module.Basis (Fin (Module.finrank F V)) F V := Module.finBasis F V
  have hmap : IsMDSBasisSet F (S.map bV.equivFun.toEmbedding) := hS.map_linearEquiv bV.equivFun
  exact exists_dual_of_fin_fun hmap hk hn (Finset.card_map _)

end Duality

end PaperLib.InformationTheory
