/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Basic
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Maximum-Volume Submatrices and Cramer Bounded-Coefficient Interpolation

Given a matrix `M : Matrix ι κ K` over a linearly ordered field `K` and a finite subset of columns
`H : Finset κ`, a *maximum-volume column basis* `P ⊆ H` is a column subset of cardinality
`r = (M.submatrix id ((↑) : H → κ)).rank` maximizing the absolute determinant `|det(M_P^Q)|` over
all `r × r` submatrices with `P ⊆ H` and `Q ⊆ univ`. By Cramer's rule, every column of `M` indexed
by `H` can be expressed as a `K`-linear combination of the columns in `P` with every scalar
coefficient bounded in absolute value by `1`.

## Main definitions

- `PaperLib.Matrix.absFinsetMinor`: absolute `s × s` minor `|det(M_P^Q)|` of `M` on row finset `Q`
  and column finset `P` (zero when `#Q ≠ #P`), well-defined independently of row/column ordering.
- `PaperLib.Matrix.maxVolCols`: a maximum-volume column basis `P ⊆ H` of cardinality equal to the
  rank of `M` restricted to columns `H`.

## Main results

- `PaperLib.Matrix.absFinsetMinor_eq_abs_det`: for any equivalences `eQ : Fin s ≃ Q` and
  `eP : Fin s ≃ P`, `absFinsetMinor M Q P` equals `|(M.submatrix ((↑) ∘ eQ) ((↑) ∘ eP)).det|`.
- `PaperLib.Matrix.maxVolCols_subset`, `PaperLib.Matrix.card_maxVolCols`,
  `PaperLib.Matrix.card_maxVolCols_le_rank`: inclusion and rank-cardinality properties of
  `maxVolCols M H`.
- `PaperLib.Matrix.exists_maxVolRows`: existence of a row subset `Q : Finset ι` of cardinality
  `#(maxVolCols M H)` maximizing `absFinsetMinor M Q' P'` over all `P' ⊆ H` and `Q'` of that size,
  with strictly positive minor value.
- `PaperLib.Matrix.linearIndependent_cols_maxVolCols`: linear independence of the columns indexed
  by `maxVolCols M H`.
- `PaperLib.Matrix.exists_linComb_abs_le_one_of_maxVolCols`: every column `i ∈ H` is a linear
  combination of the columns in `maxVolCols M H` with coefficients in `[-1, 1]`.
- `PaperLib.Matrix.exists_linComb_abs_le_one_of_notMem_maxVolCols_insert`: if
  `i ∉ maxVolCols M (insert i H)`, then `M.col i` is a linear combination of the columns in `H`
  with coefficients in `[-1, 1]`.

## References

- S. A. Goreinov, E. E. Tyrtyshnikov, and N. L. Zamarashkin, *A theory of pseudoskeleton
  approximations*, Linear Algebra Appl. **261** (1997), 1–21, doi:10.1016/S0024-3795(96)00301-1.
- M. Gu and S. C. Eisenstat, *Efficient algorithms for computing a strong rank-revealing QR
  factorization*, SIAM J. Sci. Comput. **17** (1996), no. 4, 848–869, doi:10.1137/0917055.

## Tags

maximum-volume submatrix, Cramer's rule, column subset selection, CUR decomposition, matrix minor
-/

public section

open Finset Matrix
open scoped BigOperators

namespace PaperLib.Matrix

section Minor

variable {ι κ K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

private lemma abs_det_submatrix_comp_equiv {s : ℕ} (M : Matrix ι κ K)
    (r₁ r₂ : Fin s ↪ ι) (c₁ c₂ : Fin s ↪ κ)
    (hr : Set.range r₁ = Set.range r₂) (hc : Set.range c₁ = Set.range c₂) :
    |(M.submatrix r₁ c₁).det| = |(M.submatrix r₂ c₂).det| := by
  classical
  have hr_mem : ∀ k : Fin s, ∃ j : Fin s, r₂ j = r₁ k := fun k ↦ by
    have : r₁ k ∈ Set.range r₂ := hr ▸ Set.mem_range_self k
    exact this
  have hc_mem : ∀ k : Fin s, ∃ j : Fin s, c₂ j = c₁ k := fun k ↦ by
    have : c₁ k ∈ Set.range c₂ := hc ▸ Set.mem_range_self k
    exact this
  let σ_fun : Fin s → Fin s := fun k ↦ Classical.choose (hr_mem k)
  have hσ_spec : ∀ k : Fin s, r₂ (σ_fun k) = r₁ k := fun k ↦ Classical.choose_spec (hr_mem k)
  have hσ_inj : Function.Injective σ_fun := fun a b hab ↦
    r₁.injective ((hσ_spec a).symm.trans ((congrArg r₂ hab).trans (hσ_spec b)))
  let σ : Fin s ≃ Fin s := Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.1 hσ_inj)
  let τ_fun : Fin s → Fin s := fun k ↦ Classical.choose (hc_mem k)
  have hτ_spec : ∀ k : Fin s, c₂ (τ_fun k) = c₁ k := fun k ↦ Classical.choose_spec (hc_mem k)
  have hτ_inj : Function.Injective τ_fun := fun a b hab ↦
    c₁.injective ((hτ_spec a).symm.trans ((congrArg c₂ hab).trans (hτ_spec b)))
  let τ : Fin s ≃ Fin s := Equiv.ofBijective τ_fun (Finite.injective_iff_bijective.1 hτ_inj)
  have hsub : M.submatrix r₁ c₁ = ((M.submatrix r₂ c₂).submatrix σ id).submatrix id τ := by
    ext a b
    change M (r₁ a) (c₁ b) = M (r₂ (σ_fun a)) (c₂ (τ_fun b))
    rw [hσ_spec a, hτ_spec b]
  rw [hsub, Matrix.det_permute', Matrix.det_permute, abs_mul, abs_mul]
  have hs1 : |(↑(Equiv.Perm.sign τ) : K)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  have hs2 : |(↑(Equiv.Perm.sign σ) : K)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hs1, hs2, one_mul, one_mul]

/-- The absolute minor `|det(M_P^Q)|` of `M` on row subset `Q : Finset ι` and column subset
`P : Finset κ` when `#Q = #P`, and `0` when `#Q ≠ #P`. Because permuting rows or columns changes
the determinant only by `±1`, this value is independent of the enumeration of `Q` and `P`. -/
noncomputable def absFinsetMinor (M : Matrix ι κ K) (Q : Finset ι) (P : Finset κ) : K := by
  classical
  exact if h : #Q = #P then
    let eQ : Fin #P ≃ Q := (Q.equivFinOfCardEq h).symm
    let eP : Fin #P ≃ P := P.equivFin.symm
    |(M.submatrix (Subtype.val ∘ eQ) (Subtype.val ∘ eP)).det|
  else 0

/-- When `Q` and `P` are enumerated by `eQ : Fin s ≃ Q` and `eP : Fin s ≃ P`, `absFinsetMinor M Q P`
equals the absolute determinant `|(M.submatrix ((↑) ∘ eQ) ((↑) ∘ eP)).det|`. -/
theorem absFinsetMinor_eq_abs_det {s : ℕ} (M : Matrix ι κ K) (Q : Finset ι) (P : Finset κ)
    (eQ : Fin s ≃ Q) (eP : Fin s ≃ P) :
    absFinsetMinor M Q P = |(M.submatrix (Subtype.val ∘ eQ) (Subtype.val ∘ eP)).det| := by
  classical
  have hQ : #Q = s := by simpa [Fintype.card_coe] using Fintype.card_congr eQ.symm
  have hP : #P = s := by simpa [Fintype.card_coe] using Fintype.card_congr eP.symm
  have hQP : #Q = #P := hQ.trans hP.symm
  simp only [absFinsetMinor, hQP, ↓reduceDIte]
  let efin : Fin #P ≃ Fin s := finCongr hP
  let r₀ : Fin #P ↪ ι := (Q.equivFinOfCardEq hQP).symm.toEmbedding.trans
    ⟨Subtype.val, Subtype.val_injective⟩
  let c₀ : Fin #P ↪ κ := P.equivFin.symm.toEmbedding.trans
    ⟨Subtype.val, Subtype.val_injective⟩
  let r₁ : Fin #P ↪ ι := efin.toEmbedding.trans
    (eQ.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩)
  let c₁ : Fin #P ↪ κ := efin.toEmbedding.trans
    (eP.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩)
  have hcast : |(M.submatrix r₁ c₁).det| =
      |(M.submatrix (Subtype.val ∘ eQ) (Subtype.val ∘ eP)).det| := by
    have hsub : M.submatrix r₁ c₁ =
        (M.submatrix (Subtype.val ∘ eQ) (Subtype.val ∘ eP)).submatrix efin efin := rfl
    rw [hsub, Matrix.det_submatrix_equiv_self efin]
  rw [← hcast]
  refine abs_det_submatrix_comp_equiv M r₀ r₁ c₀ c₁ ?_ ?_
  · ext x
    simp only [r₀, r₁, Set.mem_range, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨efin.symm (eQ.symm ((Q.equivFinOfCardEq hQP).symm k)), by simp [hk]⟩,
      fun ⟨k, hk⟩ ↦ ⟨(Q.equivFinOfCardEq hQP) (eQ (efin k)), by simp [hk]⟩⟩
  · ext y
    simp only [c₀, c₁, Set.mem_range, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
    refine ⟨fun ⟨k, hk⟩ ↦ ⟨efin.symm (eP.symm (P.equivFin.symm k)), by simp [hk]⟩,
      fun ⟨k, hk⟩ ↦ ⟨P.equivFin (eP (efin k)), by simp [hk]⟩⟩

/-- `absFinsetMinor M Q P` is always nonnegative. -/
theorem absFinsetMinor_nonneg (M : Matrix ι κ K) (Q : Finset ι) (P : Finset κ) :
    0 ≤ absFinsetMinor M Q P := by
  classical
  unfold absFinsetMinor
  split_ifs with h
  · exact abs_nonneg _
  · exact le_rfl

end Minor

section MaxVol

variable {ι κ K : Type*} [Finite ι] [Field K] [LinearOrder K]

private noncomputable def maxVolPair (M : Matrix ι κ K) (H : Finset κ) :
    (Fin (M.submatrix id ((↑) : H → κ)).rank ↪ ι) ×
      (Fin (M.submatrix id ((↑) : H → κ)).rank ↪ H) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let r := (M.submatrix id ((↑) : H → κ)).rank
  have hex :=
    (Matrix.le_rank_iff_exists_det_submatrix_ne_zero
      (A := M.submatrix id ((↑) : H → κ)) (p := r)).1 le_rfl
  have huniv : (Finset.univ : Finset ((Fin r ↪ ι) × (Fin r ↪ H))).Nonempty :=
    ⟨(hex.choose, hex.choose_spec.choose), Finset.mem_univ _⟩
  exact Classical.choose (Finset.exists_max_image Finset.univ
    (fun p : (Fin r ↪ ι) × (Fin r ↪ H) ↦ |(M.submatrix p.1 (((↑) : H → κ) ∘ p.2)).det|) huniv)

private lemma maxVolPair_spec [IsStrictOrderedRing K] (M : Matrix ι κ K) (H : Finset κ) :
    (0 < |(M.submatrix (maxVolPair M H).1 (((↑) : H → κ) ∘ (maxVolPair M H).2)).det|) ∧
    ∀ (rEmb : Fin (M.submatrix id ((↑) : H → κ)).rank ↪ ι)
      (cEmb : Fin (M.submatrix id ((↑) : H → κ)).rank ↪ H),
      |(M.submatrix rEmb (((↑) : H → κ) ∘ cEmb)).det| ≤
        |(M.submatrix (maxVolPair M H).1 (((↑) : H → κ) ∘ (maxVolPair M H).2)).det| := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let r := (M.submatrix id ((↑) : H → κ)).rank
  have hex :=
    (Matrix.le_rank_iff_exists_det_submatrix_ne_zero
      (A := M.submatrix id ((↑) : H → κ)) (p := r)).1 le_rfl
  let r₀ := hex.choose
  let c₀ := hex.choose_spec.choose
  have hdet₀ : ((M.submatrix id ((↑) : H → κ)).submatrix r₀ c₀).det ≠ 0 :=
    hex.choose_spec.choose_spec
  have huniv : (Finset.univ : Finset ((Fin r ↪ ι) × (Fin r ↪ H))).Nonempty :=
    ⟨(r₀, c₀), Finset.mem_univ _⟩
  have hchoose := Classical.choose_spec (Finset.exists_max_image Finset.univ
    (fun p : (Fin r ↪ ι) × (Fin r ↪ H) ↦ |(M.submatrix p.1 (((↑) : H → κ) ∘ p.2)).det|) huniv)
  have hmax : ∀ (rEmb : Fin r ↪ ι) (cEmb : Fin r ↪ H),
      |(M.submatrix rEmb (((↑) : H → κ) ∘ cEmb)).det| ≤
        |(M.submatrix (maxVolPair M H).1 (((↑) : H → κ) ∘ (maxVolPair M H).2)).det| := by
    intro rEmb cEmb
    have h1 := hchoose.2 (rEmb, cEmb) (Finset.mem_univ _)
    exact h1
  exact ⟨(abs_pos.2 hdet₀).trans_le (hmax r₀ c₀), hmax⟩

/-- A maximum-volume column subset `P ⊆ H` of `M : Matrix ι κ K` of cardinality equal to
`(M.submatrix id ((↑) : H → κ)).rank`, maximizing `absFinsetMinor M Q P` over all `P ⊆ H` and
`Q : Finset ι` of that rank. -/
noncomputable def maxVolCols (M : Matrix ι κ K) (H : Finset κ) : Finset κ :=
  Finset.univ.map ((maxVolPair M H).2.trans ⟨Subtype.val, Subtype.val_injective⟩)

/-- `maxVolCols M H` is a subset of `H`. -/
theorem maxVolCols_subset (M : Matrix ι κ K) (H : Finset κ) :
    maxVolCols M H ⊆ H := by
  intro j hj
  rcases Finset.mem_map.1 hj with ⟨k, -, rfl⟩
  exact ((maxVolPair M H).2 k).2

/-- The cardinality of `maxVolCols M H` equals the rank of `M` restricted to the columns `H`. -/
@[simp]
theorem card_maxVolCols (M : Matrix ι κ K) (H : Finset κ) :
    #(maxVolCols M H) = (M.submatrix id ((↑) : H → κ)).rank := by
  simp [maxVolCols]

/-- The cardinality of `maxVolCols M H` is at most `M.rank`. -/
theorem card_maxVolCols_le_rank [Fintype κ] (M : Matrix ι κ K) (H : Finset κ) :
    #(maxVolCols M H) ≤ M.rank := by
  rw [card_maxVolCols]
  exact Matrix.rank_submatrix_le M id ((↑) : H → κ)

/-- The cardinality of `maxVolCols M H` is at most `#H`. -/
theorem card_maxVolCols_le_card (M : Matrix ι κ K) (H : Finset κ) :
    #(maxVolCols M H) ≤ #H := by
  classical
  exact Finset.card_le_card (maxVolCols_subset M H)

private noncomputable def equivMapUniv {α : Type*} {s : ℕ} (f : Fin s ↪ α) :
    Fin s ≃ (Finset.univ.map f : Finset α) :=
  Equiv.ofBijective
    (fun k : Fin s ↦ ⟨f k, Finset.mem_map.2 ⟨k, Finset.mem_univ k, rfl⟩⟩)
    ⟨fun a b h ↦ f.injective (congrArg Subtype.val h),
      fun ⟨x, hx⟩ ↦ by
        rcases Finset.mem_map.1 hx with ⟨k, -, rfl⟩
        exact ⟨k, rfl⟩⟩

section StrictOrdered

variable [IsStrictOrderedRing K]

/-- There exists a row subset `Q : Finset ι` of cardinality `#(maxVolCols M H)` such that
`absFinsetMinor M Q (maxVolCols M H) > 0` and `absFinsetMinor M Q (maxVolCols M H)` dominates
`absFinsetMinor M Q' P'` for every `P' ⊆ H` and `Q' : Finset ι` of the same cardinality. -/
theorem exists_maxVolRows (M : Matrix ι κ K) (H : Finset κ) :
    ∃ Q : Finset ι,
      #Q = #(maxVolCols M H) ∧
      0 < absFinsetMinor M Q (maxVolCols M H) ∧
      ∀ (P' : Finset κ) (Q' : Finset ι),
        P' ⊆ H → #P' = #(maxVolCols M H) → #Q' = #(maxVolCols M H) →
          absFinsetMinor M Q' P' ≤ absFinsetMinor M Q (maxVolCols M H) := by
  classical
  set r := (M.submatrix id ((↑) : H → κ)).rank
  let p := maxVolPair M H
  obtain ⟨hpos, hmax⟩ := maxVolPair_spec M H
  let Q : Finset ι := Finset.univ.map p.1
  have hQcard : #Q = r := by simp [Q, r]
  let eQ : Fin r ≃ Q := equivMapUniv p.1
  let cFull : Fin r ↪ κ := p.2.trans ⟨Subtype.val, Subtype.val_injective⟩
  let eP : Fin r ≃ maxVolCols M H := equivMapUniv cFull
  have hminor_eq : absFinsetMinor M Q (maxVolCols M H) =
      |(M.submatrix p.1 (((↑) : H → κ) ∘ p.2)).det| := by
    rw [absFinsetMinor_eq_abs_det M Q (maxVolCols M H) eQ eP]
    rfl
  refine ⟨Q, hQcard.trans (card_maxVolCols M H).symm, hminor_eq.symm ▸ hpos, ?_⟩
  intro P' Q' hP'sub hP'card hQ'card
  rw [card_maxVolCols] at hP'card hQ'card
  let eQ' : Fin r ≃ Q' := (Q'.equivFinOfCardEq hQ'card).symm
  let eP' : Fin r ≃ P' := (P'.equivFinOfCardEq hP'card).symm
  rw [absFinsetMinor_eq_abs_det M Q' P' eQ' eP', hminor_eq]
  let r' : Fin r ↪ ι := eQ'.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let c' : Fin r ↪ H :=
    { toFun := fun k ↦ ⟨(eP' k).1, hP'sub (eP' k).2⟩
      inj' := fun a b hab ↦ eP'.injective (Subtype.ext (by simpa using hab)) }
  exact hmax r' c'

/-- The columns of `M` indexed by `maxVolCols M H` are linearly independent over `K`. -/
theorem linearIndependent_cols_maxVolCols (M : Matrix ι κ K) (H : Finset κ) :
    LinearIndependent K (fun p : maxVolCols M H ↦ M.col p.1) := by
  classical
  set r := (M.submatrix id ((↑) : H → κ)).rank
  let p := maxVolPair M H
  obtain ⟨hpos, _⟩ := maxVolPair_spec M H
  let cFull : Fin r ↪ κ := p.2.trans ⟨Subtype.val, Subtype.val_injective⟩
  let eP : Fin r ≃ maxVolCols M H := equivMapUniv cFull
  have hBdet : (M.submatrix p.1 (((↑) : H → κ) ∘ p.2)).det ≠ 0 := abs_pos.1 hpos
  have hcolB : LinearIndependent K (M.submatrix p.1 (((↑) : H → κ) ∘ p.2)).col :=
    Matrix.linearIndependent_cols_of_det_ne_zero hBdet
  have hcolL : LinearIndependent K (fun k : Fin r ↦ M.col (cFull k)) :=
    LinearIndependent.of_comp (LinearMap.funLeft K K p.1) hcolB
  have hcomp : (fun q : maxVolCols M H ↦ M.col q.1) ∘ eP = fun k : Fin r ↦ M.col (cFull k) := rfl
  exact (linearIndependent_equiv eP).1 (hcomp ▸ hcolL)

/-- **Maximum-volume Cramer interpolation**: every column `i ∈ H` of `M` is a `K`-linear
combination of the columns in `maxVolCols M H` with every coefficient satisfying `|α p| ≤ 1`. -/
theorem exists_linComb_abs_le_one_of_maxVolCols (M : Matrix ι κ K) {H : Finset κ} {i : κ}
    (hi : i ∈ H) :
    ∃ α : maxVolCols M H → K,
      (∀ p : maxVolCols M H, |α p| ≤ 1) ∧
      M.col i = ∑ p : maxVolCols M H, α p • M.col p.1 := by
  classical
  let MH : Matrix ι H K := M.submatrix id ((↑) : H → κ)
  let r := MH.rank
  let p := maxVolPair M H
  obtain ⟨hpos, hmax⟩ := maxVolPair_spec M H
  let B : Matrix (Fin r) (Fin r) K := M.submatrix p.1 (((↑) : H → κ) ∘ p.2)
  have hBdet_ne : B.det ≠ 0 := abs_pos.1 hpos
  let L : Matrix ι (Fin r) K := MH.submatrix id p.2
  -- Step 1: `L` and `MH` have the same column space because `L` contains the invertible `r × r`
  -- submatrix `B` and `MH` has rank `r`.
  let _ : Fintype ι := Fintype.ofFinite ι
  have hBrank : r ≤ L.rank :=
    (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := L) (p := r)).2
      ⟨p.1, Function.Embedding.refl (Fin r), hBdet_ne⟩
  have hLle : LinearMap.range L.mulVecLin ≤ LinearMap.range MH.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    refine ⟨fun h : H ↦ ∑ k : Fin r, if p.2 k = h then v k else 0, ?_⟩
    ext row
    simp only [mulVecLin_apply, mulVec, dotProduct, L, MH, submatrix_apply, id_eq]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_ite]
  have hLrank : L.rank = MH.rank :=
    le_antisymm (Submodule.finrank_mono hLle) hBrank
  have hrange : LinearMap.range L.mulVecLin = LinearMap.range MH.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq hLle hLrank
  have hmem_MH : M.col i ∈ LinearMap.range MH.mulVecLin := by
    refine ⟨Pi.single ⟨i, hi⟩ 1, ?_⟩
    ext row
    simp [MH, mulVec, dotProduct, Pi.single_apply]
  obtain ⟨β, hβ⟩ := hrange ▸ hmem_MH
  -- Step 2: Apply Cramer's rule to the `r × r` restriction `B *ᵥ β = M.col i ∘ p.1`.
  have hBβ : B *ᵥ β = M.col i ∘ p.1 := by
    ext a
    have ha := congrFun hβ (p.1 a)
    simpa [B, L, MH, mulVec, dotProduct] using ha
  have hcramer : B.cramer (M.col i ∘ p.1) = B.det • β := by
    rw [← hBβ, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  -- Step 3: Bound `|β k| ≤ 1` for every `k : Fin r` using determinant maximality of `B`.
  have hβ_bound : ∀ k : Fin r, |β k| ≤ 1 := by
    intro k
    have hk_eq : B.det * β k = (B.updateCol k (M.col i ∘ p.1)).det := by
      have h1 := congrFun hcramer k
      rw [cramer_apply, Pi.smul_apply, smul_eq_mul] at h1
      exact h1.symm
    have hdet_le : |(B.updateCol k (M.col i ∘ p.1)).det| ≤ |B.det| := by
      by_cases hdup : ∃ l : Fin r, l ≠ k ∧ p.2 l = ⟨i, hi⟩
      · rcases hdup with ⟨l, hlk, hl⟩
        have hzero : (B.updateCol k (M.col i ∘ p.1)).det = 0 := by
          refine Matrix.det_zero_of_column_eq hlk.symm ?_
          intro row
          rw [Matrix.updateCol_self, Matrix.updateCol_ne hlk]
          have hli : (p.2 l : κ) = i := congrArg Subtype.val hl
          simpa [B] using hli.symm ▸ rfl
        rw [hzero, abs_zero]
        exact abs_nonneg _
      · push Not at hdup
        let c' : Fin r ↪ H :=
          { toFun := Function.update p.2 k ⟨i, hi⟩
            inj' := by
              intro a b hab
              by_cases ha : a = k <;> by_cases hb : b = k
              · exact ha.trans hb.symm
              · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
                exact False.elim (hdup b hb hab.symm)
              · rw [hb, Function.update_self, Function.update_of_ne ha] at hab
                exact False.elim (hdup a ha hab)
              · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
                exact p.2.injective hab }
        have hupd : B.updateCol k (M.col i ∘ p.1) = M.submatrix p.1 (((↑) : H → κ) ∘ c') := by
          ext row col
          by_cases hcol : col = k
          · subst hcol
            change B.updateCol col (M.col i ∘ p.1) row col =
              M (p.1 row) (Function.update p.2 col ⟨i, hi⟩ col).1
            rw [Matrix.updateCol_self, Function.update_self]
            rfl
          · change B.updateCol k (M.col i ∘ p.1) row col =
              M (p.1 row) (Function.update p.2 k ⟨i, hi⟩ col).1
            rw [Matrix.updateCol_ne hcol, Function.update_of_ne hcol]
            rfl
        rw [hupd]
        exact hmax p.1 c'
    have hmul : |B.det| * |β k| ≤ |B.det| * 1 := by
      rw [← abs_mul, hk_eq, mul_one]
      exact hdet_le
    exact le_of_mul_le_mul_left hmul hpos
  -- Step 4: Reindex `β : Fin r → K` along the equivalence `Fin r ≃ maxVolCols M H`.
  let cFull : Fin r ↪ κ := p.2.trans ⟨Subtype.val, Subtype.val_injective⟩
  let eP : Fin r ≃ maxVolCols M H := equivMapUniv cFull
  refine ⟨fun q ↦ β (eP.symm q), fun q ↦ hβ_bound (eP.symm q), ?_⟩
  ext row
  have hrow := congrFun hβ row
  simp only [mulVecLin_apply, mulVec, dotProduct, L, MH, submatrix_apply, id_eq] at hrow
  rw [← hrow, Finset.sum_apply]
  simp only [Pi.smul_apply, col_apply, smul_eq_mul]
  rw [← eP.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Equiv.symm_apply_apply]
  change M row (cFull k) * β k = β k * M row ((eP k).1)
  exact mul_comm (M row (cFull k)) (β k)

/-- If `i ∉ maxVolCols M (insert i H)` (with `[DecidableEq κ]`), then `M.col i` is a `K`-linear
combination of the columns in `H` with every coefficient satisfying `|α j| ≤ 1`. -/
theorem exists_linComb_abs_le_one_of_notMem_maxVolCols_insert [DecidableEq κ]
    (M : Matrix ι κ K) (H : Finset κ) (i : κ)
    (hi : i ∉ maxVolCols M (insert i H)) :
    ∃ α : H → K,
      (∀ j : H, |α j| ≤ 1) ∧
      M.col i = ∑ j : H, α j • M.col j.1 := by
  obtain ⟨α₀, hα₀_le, hα₀_eq⟩ :=
    exists_linComb_abs_le_one_of_maxVolCols M (Finset.mem_insert_self i H)
  have hsub : maxVolCols M (insert i H) ⊆ H := by
    intro j hj
    rcases Finset.mem_insert.1 (maxVolCols_subset M (insert i H) hj) with rfl | hjH
    · exact False.elim (hi hj)
    · exact hjH
  refine ⟨fun j : H ↦ if hj : j.1 ∈ maxVolCols M (insert i H) then α₀ ⟨j.1, hj⟩ else 0,
    fun j ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with hj
    · exact hα₀_le ⟨j.1, hj⟩
    · simp
  · ext row
    rw [hα₀_eq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_apply]
    refine Fintype.sum_of_injective
      (e := fun p : maxVolCols M (insert i H) ↦ (⟨p.1, hsub p.2⟩ : H))
      (f := fun p : maxVolCols M (insert i H) ↦ α₀ p * M row p.1)
      (g := fun j : H ↦
        (if hj : j.1 ∈ maxVolCols M (insert i H) then α₀ ⟨j.1, hj⟩ else 0) * M row j.1)
      (fun a b h ↦ Subtype.ext (by simpa using h)) ?_ ?_
    · intro j hj_not_range
      have hj_not : j.1 ∉ maxVolCols M (insert i H) := fun hmem ↦
        hj_not_range ⟨⟨j.1, hmem⟩, Subtype.ext rfl⟩
      simp [hj_not]
    · intro p
      simp [p.2]

end StrictOrdered

end MaxVol

/-! ### Non-vacuity and sharpness sanity checks -/

private example :
    let M : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![1, 0, 1], ![0, 1, -1]]
    let U : Finset (Fin 3) := Finset.univ
    #(maxVolCols M U) = 2 ∧
      ∃ α : maxVolCols M U → ℚ,
        (∀ p, |α p| ≤ 1) ∧ M.col 2 = ∑ p, α p • M.col p.1 := by
  intro M U
  refine ⟨?_, exists_linComb_abs_le_one_of_maxVolCols M (Finset.mem_univ 2)⟩
  rw [card_maxVolCols]
  have hge : 2 ≤ (M.submatrix id ((↑) : U → Fin 3)).rank := by
    rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
    refine ⟨Function.Embedding.refl (Fin 2),
      ⟨fun k : Fin 2 ↦ ⟨⟨k.val, by omega⟩, Finset.mem_univ _⟩,
        fun a b h ↦ Fin.ext (congrArg (fun x : U ↦ x.1.val) h)⟩, ?_⟩
    rw [Matrix.det_fin_two]
    change ((1 : ℚ) * 1 - 0 * 0) ≠ 0
    norm_num
  have hle : (M.submatrix id ((↑) : U → Fin 3)).rank ≤ 2 :=
    (Matrix.rank_le_card_height _).trans (by simp)
  omega

end PaperLib.Matrix

end
