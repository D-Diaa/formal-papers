/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.GroupAction.QuotientCanonicalForm
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.Echelon.RowReduce

/-!
# Reduced Row Echelon Form as a `GL_m(F)`-Canonical Form

Uniqueness and left-`GL_m(F)` orbit classification of reduced row echelon form for arbitrary-rank
`m × n` matrices over any field `F`, together with the computable padded operator
`Matrix.rrefMatrix` realizing `MulAction.IsCanonicalForm`. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Matrix.rrefMatrix`: computable `m × n` reduced row echelon form obtained from
  `TauCeti.rowReduceMatrix (List.ofFn A)` by padding trailing rows with zero.

## Main results

- `Matrix.eq_of_isReducedRowEchelon_of_rowSpan_eq`: uniqueness of reduced row echelon form for
  arbitrary-rank matrices with equal row space.
- `Matrix.exists_generalLinearGroup_mul_eq_iff_rowSpan_eq`: characterization of left-`GL_m(F)`
  orbits by equality of row spaces.
- `Matrix.rrefMatrix_def`, `Matrix.rrefMatrix_apply`, `Matrix.rrefMatrix_row_of_lt`,
  `Matrix.rrefMatrix_row_of_le`: definitional, entrywise, and row-wise evaluation API for
  `Matrix.rrefMatrix`.
- `Matrix.isReducedRowEchelon_rrefMatrix`, `Matrix.rowSpan_rrefMatrix`,
  `Matrix.rrefMatrix_eq_iff_glOrbit`, `Matrix.rrefMatrix_isCanonicalForm`,
  `Matrix.rrefMatrix_generalLinearGroup_mul`, `Matrix.rrefMatrix_smul_generalLinearGroup`,
  `Matrix.rrefMatrix_eq_self_of_isReducedRowEchelon`, `Matrix.rrefMatrix_idempotent`,
  `Matrix.rank_rrefMatrix`, `Matrix.rrefMatrix_mul_of_linearIndependent`: canonical-form,
  `GL_m(F)`-invariance, fixed-point, idempotence, rank-preservation, and full-row-rank properties
  of `Matrix.rrefMatrix`.
- `Matrix.rrefMatrix_rankOne_witness`: concrete rank-1 `2 × 3` witness over `ℚ`.

## References

- K. Hoffman and R. Kunze, *Linear Algebra*, 2nd edition, Prentice-Hall, 1971, Ch. 1–2,
  ISBN 978-0-13-536797-1.
- M. Artin, *Algebra*, 2nd edition, Pearson, 2011, Ch. 1, ISBN 978-0-13-241377-0.
- G. H. Golub and C. F. Van Loan, *Matrix Computations*, 4th edition, Johns Hopkins University
  Press, Baltimore, 2012, `doi:10.56021/9781421407944`.
- S. Lang, *Algebra*, 3rd edition, Graduate Texts in Mathematics **211**, Springer, New York, 2002,
  `doi:10.1007/978-1-4613-0041-0`, ISBN 978-0-387-95385-4.

## Tags

matrix, reduced row echelon form, general linear group, canonical form, row space
-/

public section

namespace Matrix

open Submodule

/-! ### 1. Uniqueness of Reduced Row Echelon Form -/

section Uniqueness

variable {F : Type*} [Field F] {m n : ℕ}

private theorem isRowEchelon_strictMono_pivot {A : Matrix (Fin m) (Fin n) F}
    (hA : A.IsRowEchelon) {i₁ i₂ : Fin m} (hii : i₁ < i₂) {c₁ c₂ : Fin n}
    (hc₁ : A.IsLeadingEntry i₁ c₁) (hc₂ : A.IsLeadingEntry i₂ c₂) : c₁ < c₂ := by
  by_contra hle
  exact hc₂.2 (hA hii fun j hj ↦ hc₁.1 j (hj.trans_le (not_lt.mp hle)))

private theorem isRowEchelon_exists_isLeadingEntry_of_mem_span {A : Matrix (Fin m) (Fin n) F}
    (hA : A.IsRowEchelon) {v : Fin n → F} (hv : v ∈ Submodule.span F (Set.range A.row))
    (hne : v ≠ 0) :
    ∃ (i : Fin m) (c : Fin n), A.IsLeadingEntry i c ∧ (∀ j < c, v j = 0) ∧ v c ≠ 0 := by
  classical
  -- Step 1: Write `v = ∑ α_i A_i` and pick the first row `i₀` with `α_{i₀} A_{i₀} ≠ 0`.
  obtain ⟨α, hα⟩ := (mem_span_range_iff_exists_fun F).mp hv
  let S : Finset (Fin m) := Finset.univ.filter fun i ↦ α i • A i ≠ 0
  have hS_zero : ∀ i, i ∉ S → α i • A i = 0 := fun i hi ↦ by
    by_contra hnz
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnz⟩)
  have hS : S.Nonempty := by
    by_contra hSempty
    rw [Finset.not_nonempty_iff_eq_empty] at hSempty
    exact hne (hα.symm.trans (Finset.sum_eq_zero fun i _ ↦ hS_zero i (by simp [hSempty])))
  let i₀ : Fin m := S.min' hS
  have hi₀_ne : α i₀ • A i₀ ≠ 0 := (Finset.mem_filter.mp (S.min'_mem hS)).2
  obtain ⟨c₀, hc₀⟩ :=
    row_ne_zero_iff_exists_isLeadingEntry.mp fun h : A i₀ = 0 ↦ hi₀_ne (by simp [h])
  -- Step 2: Check `v j = 0` for `j < c₀` and `v c₀ = α i₀ * A i₀ c₀ ≠ 0`.
  refine ⟨i₀, c₀, hc₀, fun j hj ↦ ?_, ?_⟩
  · rw [← hα, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · rcases (S.min'_le i hi).eq_or_lt with hi_eq | hlt
      · change α i * A i j = 0
        rw [← hi_eq]
        exact mul_eq_zero_of_right (α i₀) (hc₀.1 j hj)
      · simp [hA hlt fun j₁ hj₁ ↦ hc₀.1 j₁ (hj₁.trans hj)]
    · exact congrFun (hS_zero i hi) j
  · rw [← hα, Finset.sum_apply, Finset.sum_eq_single i₀]
    · simp [mul_ne_zero (fun h : α i₀ = 0 ↦ hi₀_ne (by simp [h])) hc₀.2]
    · intro i _ hne'
      by_cases hi : i ∈ S
      · simp [hA (lt_of_le_of_ne (S.min'_le i hi) hne'.symm) hc₀.1]
      · exact congrFun (hS_zero i hi) c₀
    · exact fun hi₀ ↦ absurd (Finset.mem_univ i₀) hi₀

private theorem isRowEchelon_pivot_set_eq_of_rowSpan_eq {A B : Matrix (Fin m) (Fin n) F}
    (hA : A.IsRowEchelon) (hB : B.IsRowEchelon)
    (hspan : Submodule.span F (Set.range A.row) = Submodule.span F (Set.range B.row)) :
    {c : Fin n | ∃ i, A.IsLeadingEntry i c} = {c : Fin n | ∃ i, B.IsLeadingEntry i c} := by
  have hsub : ∀ {X Y : Matrix (Fin m) (Fin n) F}, Y.IsRowEchelon →
      Submodule.span F (Set.range X.row) ≤ Submodule.span F (Set.range Y.row) →
      {c : Fin n | ∃ i, X.IsLeadingEntry i c} ⊆ {c : Fin n | ∃ i, Y.IsLeadingEntry i c} := by
    intro X Y hY hle c ⟨i, hic⟩
    obtain ⟨_, c', hc', hc'0, hc'ne⟩ := isRowEchelon_exists_isLeadingEntry_of_mem_span hY
      (hle (subset_span ⟨i, rfl⟩)) hic.row_ne_zero
    exact ⟨_, hic.unique ⟨hc'0, hc'ne⟩ ▸ hc'⟩
  exact Set.Subset.antisymm (hsub hB hspan.le) (hsub hA hspan.ge)

private theorem isRowEchelon_tail_pivots_subset {X Y : Matrix (Fin m) (Fin n) F}
    (hX : X.IsRowEchelon) (i : Fin m) {SX SY : Finset (Fin n)}
    (hSX : ∀ c, c ∈ SX ↔ ∃ k' : Fin m, i ≤ k' ∧ X.IsLeadingEntry k' c)
    (hSY : ∀ c, c ∈ SY ↔ ∃ k' : Fin m, i ≤ k' ∧ Y.IsLeadingEntry k' c)
    (hXY : {c | ∃ l, X.IsLeadingEntry l c} ⊆ {c | ∃ l, Y.IsLeadingEntry l c})
    (hlt : ∀ l : Fin m, l < i →
      (X l = 0 ∧ Y l = 0) ∨ ∃ c, X.IsLeadingEntry l c ∧ Y.IsLeadingEntry l c) :
    SX ⊆ SY := by
  intro c hc
  obtain ⟨k', hk', hk'c⟩ := (hSX c).mp hc
  obtain ⟨l, hlc⟩ := hXY ⟨k', hk'c⟩
  refine (hSY c).mpr ⟨l, ?_, hlc⟩
  by_contra hnot
  have hli : l < i := not_le.mp hnot
  obtain ⟨_, hY0⟩ | ⟨c', hc'X, hc'Y⟩ := hlt l hli
  · exact hlc.row_ne_zero hY0
  · rcases lt_trichotomy k' l with hkl | rfl | hlk
    · exact absurd (isRowEchelon_strictMono_pivot hX hkl hk'c (hlc.unique hc'Y ▸ hc'X))
        (lt_irrefl _)
    · exact absurd hk' (not_le.mpr hli)
    · exact absurd (isRowEchelon_strictMono_pivot hX hlk (hlc.unique hc'Y ▸ hc'X) hk'c)
        (lt_irrefl _)

private theorem isRowEchelon_row_ne_zero_of_tail_nonempty {X : Matrix (Fin m) (Fin n) F}
    (hX : X.IsRowEchelon) (i : Fin m) {SX : Finset (Fin n)}
    (hSX : ∀ c, c ∈ SX ↔ ∃ k' : Fin m, i ≤ k' ∧ X.IsLeadingEntry k' c)
    (hS : SX.Nonempty) : X i ≠ 0 := by
  intro h0
  obtain ⟨c, hc⟩ := hS
  obtain ⟨k', hk', hk'c⟩ := (hSX c).mp hc
  rcases hk'.eq_or_lt with rfl | hlt
  · exact hk'c.row_ne_zero h0
  · exact hk'c.row_ne_zero (hX.row_eq_zero_of_lt hlt h0)

private theorem isRowEchelon_leading_eq_min {X : Matrix (Fin m) (Fin n) F}
    (hX : X.IsRowEchelon) (i : Fin m) {SX : Finset (Fin n)}
    (hSX : ∀ c, c ∈ SX ↔ ∃ k' : Fin m, i ≤ k' ∧ X.IsLeadingEntry k' c)
    {cX : Fin n} (hcX : X.IsLeadingEntry i cX) (hS : SX.Nonempty) :
    cX = SX.min' hS := by
  refine le_antisymm ?_ (Finset.min'_le _ cX ((hSX cX).mpr ⟨i, le_rfl, hcX⟩))
  refine (Finset.le_min'_iff _ _).mpr fun c hc ↦ ?_
  obtain ⟨k', hk', hk'c⟩ := (hSX c).mp hc
  rcases hk'.eq_or_lt with rfl | hlt
  · exact (hcX.unique hk'c).le
  · exact (isRowEchelon_strictMono_pivot hX hlt hcX hk'c).le

private theorem isRowEchelon_isLeadingEntry_iff_of_rowSpan_eq {A B : Matrix (Fin m) (Fin n) F}
    (hA : A.IsRowEchelon) (hB : B.IsRowEchelon)
    (hspan : Submodule.span F (Set.range A.row) = Submodule.span F (Set.range B.row)) :
    ∀ i : Fin m, (A i = 0 ∧ B i = 0) ∨
      ∃ c : Fin n, A.IsLeadingEntry i c ∧ B.IsLeadingEntry i c := by
  classical
  have hpiv := isRowEchelon_pivot_set_eq_of_rowSpan_eq hA hB hspan
  have hind : ∀ k : ℕ, k < m → ∀ i : Fin m, (i : ℕ) = k →
      (A i = 0 ∧ B i = 0) ∨ ∃ c : Fin n, A.IsLeadingEntry i c ∧ B.IsLeadingEntry i c := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro _ i rfl
      let SA := Finset.univ.filter fun c ↦ ∃ k' : Fin m, i ≤ k' ∧ A.IsLeadingEntry k' c
      let SB := Finset.univ.filter fun c ↦ ∃ k' : Fin m, i ≤ k' ∧ B.IsLeadingEntry k' c
      have hSA_iff : ∀ c, c ∈ SA ↔ ∃ k' : Fin m, i ≤ k' ∧ A.IsLeadingEntry k' c := by
        simp [SA]
      have hSB_iff : ∀ c, c ∈ SB ↔ ∃ k' : Fin m, i ≤ k' ∧ B.IsLeadingEntry k' c := by
        simp [SB]
      have hlt_ih : ∀ l : Fin m, l < i → (A l = 0 ∧ B l = 0) ∨
          ∃ c, A.IsLeadingEntry l c ∧ B.IsLeadingEntry l c := fun l hli ↦
        ih l.val hli l.isLt l rfl
      have hSAB : SA = SB := Finset.Subset.antisymm
        (isRowEchelon_tail_pivots_subset hA i hSA_iff hSB_iff hpiv.subset hlt_ih)
        (isRowEchelon_tail_pivots_subset hB i hSB_iff hSA_iff hpiv.symm.subset fun l hli ↦
          (hlt_ih l hli).elim (fun h ↦ Or.inl h.symm) fun ⟨c, h1, h2⟩ ↦ Or.inr ⟨c, h2, h1⟩)
      by_cases hSA : SA.Nonempty
      · have hSB : SB.Nonempty := hSAB ▸ hSA
        obtain ⟨cA, hcA⟩ := row_ne_zero_iff_exists_isLeadingEntry.mp
          (isRowEchelon_row_ne_zero_of_tail_nonempty hA i hSA_iff hSA)
        obtain ⟨cB, hcB⟩ := row_ne_zero_iff_exists_isLeadingEntry.mp
          (isRowEchelon_row_ne_zero_of_tail_nonempty hB i hSB_iff hSB)
        refine Or.inr ⟨cA, hcA, ?_⟩
        rwa [isRowEchelon_leading_eq_min hA i hSA_iff hcA hSA, show SA.min' hSA = SB.min' hSB by
          congr 1, ← isRowEchelon_leading_eq_min hB i hSB_iff hcB hSB]
      · refine Or.inl ⟨by_contra fun hAi ↦ ?_, by_contra fun hBi ↦ ?_⟩
        · obtain ⟨c, hc⟩ := row_ne_zero_iff_exists_isLeadingEntry.mp hAi
          exact hSA ⟨c, (hSA_iff c).mpr ⟨i, le_rfl, hc⟩⟩
        · obtain ⟨c, hc⟩ := row_ne_zero_iff_exists_isLeadingEntry.mp hBi
          exact (hSAB ▸ hSA) ⟨c, (hSB_iff c).mpr ⟨i, le_rfl, hc⟩⟩
  exact fun i ↦ hind i.val i.isLt i rfl

/-- **Uniqueness of reduced row echelon form** (arbitrary rank `0 ≤ r ≤ m`): if `A` and `B` are
both in reduced row echelon form and have the same row space, then `A = B`. -/
theorem eq_of_isReducedRowEchelon_of_rowSpan_eq {A B : Matrix (Fin m) (Fin n) F}
    (hA : A.IsReducedRowEchelon) (hB : B.IsReducedRowEchelon)
    (hspan : Submodule.span F (Set.range A.row) = Submodule.span F (Set.range B.row)) :
    A = B := by
  -- Step 1: Show `A` and `B` share identical zero-row and pivot-column positions row by row.
  have hpiv := isRowEchelon_isLeadingEntry_iff_of_rowSpan_eq hA.isRowEchelon hB.isRowEchelon hspan
  -- Step 2: If `A i ≠ B i`, the leading entry of `A i - B i` sits at some pivot column `c`,
  -- contradicting that `(A i) c = (B i) c` by the RREF unit-pivot and column-clearing axioms.
  ext i j
  have hrow : A i = B i := by
    by_contra hne
    have hvmem : A i - B i ∈ Submodule.span F (Set.range B.row) :=
      sub_mem (hspan ▸ subset_span ⟨i, rfl⟩) (subset_span ⟨i, rfl⟩)
    obtain ⟨i', c, hcB, _, hvne⟩ :=
      isRowEchelon_exists_isLeadingEntry_of_mem_span hB.isRowEchelon hvmem (sub_ne_zero.mpr hne)
    have hcA : A.IsLeadingEntry i' c := by
      rcases hpiv i' with ⟨_, hB0⟩ | ⟨c', hc'A, hc'B⟩
      · exact absurd hB0 hcB.row_ne_zero
      · rwa [hcB.unique hc'B]
    refine hvne ?_
    rw [Pi.sub_apply]
    rcases eq_or_ne i i' with rfl | hii'
    · rw [hA.eq_one hcA, hB.eq_one hcB, sub_self]
    · rw [hA.eq_zero_of_ne_of_isLeadingEntry hii' hcA,
        hB.eq_zero_of_ne_of_isLeadingEntry hii' hcB, sub_self]
  exact congrFun hrow j

end Uniqueness

/-! ### 2. Left `GL_m(F)`-Orbit Characterization -/

section GLOrbit

variable {F : Type*} [Field F] {m n : ℕ}

private theorem inv_gl_mul_cancel (S : GeneralLinearGroup (Fin m) F)
    (A : Matrix (Fin m) (Fin n) F) :
    ((S⁻¹ : GeneralLinearGroup (Fin m) F) : Matrix (Fin m) (Fin m) F) *
      ((S : Matrix (Fin m) (Fin m) F) * A) = A := by
  rw [← Matrix.mul_assoc, ← GeneralLinearGroup.coe_mul, inv_mul_cancel,
    GeneralLinearGroup.coe_one, Matrix.one_mul]

private theorem rowSpan_eq_range_vecMulLinear (A : Matrix (Fin m) (Fin n) F) :
    Submodule.span F (Set.range A.row) = LinearMap.range A.vecMulLinear := by
  ext v
  rw [LinearMap.mem_range]
  constructor
  · intro hv
    obtain ⟨α, rfl⟩ := (mem_span_range_iff_exists_fun F).mp hv
    exact ⟨α, by rw [Matrix.vecMulLinear_apply, Matrix.vecMul_eq_sum]; rfl⟩
  · rintro ⟨α, rfl⟩
    rw [Matrix.vecMulLinear_apply, Matrix.vecMul_eq_sum]
    exact sum_mem fun i _ ↦ smul_mem _ _ (subset_span ⟨i, rfl⟩)

private noncomputable def complRangeEquiv {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (f : V →ₗ[F] W) (q : Submodule F V)
    (hq : IsCompl f.ker q) : q ≃ₗ[F] LinearMap.range f :=
  LinearEquiv.ofBijective (f.rangeRestrict.domRestrict q)
    ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ Subtype.ext <| sub_eq_zero.mp <| by
      have hmem : x - y ∈ f.ker ⊓ q :=
        ⟨LinearMap.mem_ker.mpr (by simpa [sub_eq_zero] using congrArg Subtype.val hxy),
         q.sub_mem hx hy⟩
      rwa [hq.inf_eq_bot] at hmem,
    fun ⟨_, x, hx⟩ ↦ by
      obtain ⟨u, hu, v, hv, rfl⟩ :=
        Submodule.mem_sup.mp (hq.sup_eq_top ▸ Submodule.mem_top : x ∈ _)
      exact ⟨⟨v, hv⟩, Subtype.ext (by simp [← hx, LinearMap.mem_ker.mp hu])⟩⟩

/-- **$\mathrm{GL}_m(F)$-orbit characterization** (arbitrary rank `0 ≤ r ≤ m`): two matrices
`A B : Matrix (Fin m) (Fin n) F` lie in the same left-$\mathrm{GL}_m(F)$ orbit iff they have the
same row space. -/
theorem exists_generalLinearGroup_mul_eq_iff_rowSpan_eq (A B : Matrix (Fin m) (Fin n) F) :
    (∃ S : GeneralLinearGroup (Fin m) F, (S : Matrix (Fin m) (Fin m) F) * A = B) ↔
      Submodule.span F (Set.range A.row) = Submodule.span F (Set.range B.row) := by
  -- Step 1: Forward direction via row-span monotonicity under left matrix multiplication.
  have hmul_rowSpan : ∀ (M : Matrix (Fin m) (Fin m) F) (X : Matrix (Fin m) (Fin n) F),
      Submodule.span F (Set.range (M * X).row) ≤ Submodule.span F (Set.range X.row) := by
    intro M X
    refine span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    change (M * X) i ∈ Submodule.span F (Set.range X.row)
    rw [Matrix.mul_apply_eq_vecMul, Matrix.vecMul_eq_sum]
    exact sum_mem fun k _ ↦ smul_mem _ _ (subset_span ⟨k, rfl⟩)
  constructor
  · rintro ⟨S, rfl⟩
    refine le_antisymm ?_ (hmul_rowSpan (S : Matrix (Fin m) (Fin m) F) A)
    simpa [inv_gl_mul_cancel S A] using hmul_rowSpan
      (S⁻¹ : GeneralLinearGroup (Fin m) F).1 ((S : Matrix (Fin m) (Fin m) F) * A)
  -- Step 2: Converse: split `F^m = ker(f_A) ⊕ q_A = ker(f_B) ⊕ q_B`, match kernels by
  -- rank-nullity and complements across the shared image, and convert the automorphism to `GL_m`.
  · intro hspan
    let fA := A.vecMulLinear
    let fB := B.vecMulLinear
    have hrange : LinearMap.range fA = LinearMap.range fB := by
      rw [← rowSpan_eq_range_vecMulLinear A, ← rowSpan_eq_range_vecMulLinear B, hspan]
    obtain ⟨qA, hqA⟩ := Submodule.exists_isCompl fA.ker
    obtain ⟨qB, hqB⟩ := Submodule.exists_isCompl fB.ker
    have hdim_ker : Module.finrank F fB.ker = Module.finrank F fA.ker := by
      have h1 := LinearMap.finrank_range_add_finrank_ker fA
      have h2 := LinearMap.finrank_range_add_finrank_ker fB
      rw [hrange] at h1
      omega
    let rA := complRangeEquiv fA qA hqA
    let rB := complRangeEquiv fB qB hqB
    let eKer := LinearEquiv.ofFinrankEq _ _ hdim_ker
    let eqRange := rB.trans ((LinearEquiv.ofEq _ _ hrange.symm).trans rA.symm)
    let e : (Fin m → F) ≃ₗ[F] (Fin m → F) :=
      (fB.ker.prodEquivOfIsCompl qB hqB).symm.trans
        ((eKer.prodCongr eqRange).trans (fA.ker.prodEquivOfIsCompl qA hqA))
    let Smat : Matrix (Fin m) (Fin m) F := (LinearMap.toMatrix' e.toLinearMap).transpose
    let Tmat : Matrix (Fin m) (Fin m) F := (LinearMap.toMatrix' e.symm.toLinearMap).transpose
    have hinv_fn (u v : (Fin m → F) ≃ₗ[F] (Fin m → F))
        (h : u.trans v = LinearEquiv.refl F _) :
        (LinearMap.toMatrix' u.toLinearMap).transpose *
          (LinearMap.toMatrix' v.toLinearMap).transpose = 1 := by
      rw [← Matrix.transpose_mul, ← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, h,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id, Matrix.transpose_one]
    refine ⟨⟨Smat, Tmat, hinv_fn e e.symm (LinearEquiv.self_trans_symm e),
      hinv_fn e.symm e (LinearEquiv.symm_trans_self e)⟩, ?_⟩
    ext i j
    have hrow : (Smat * A) i = fA (e (Pi.single i 1)) := by
      rw [Matrix.mul_apply_eq_vecMul]
      exact congrArg (fun v ↦ Matrix.vecMul v A)
        (funext fun k ↦ by simp [Smat, LinearMap.toMatrix'_apply])
    have he_single : fA (e (Pi.single i 1)) = fB (Pi.single i 1) := by
      obtain ⟨⟨k, q⟩, hkq⟩ := (fB.ker.prodEquivOfIsCompl qB hqB).surjective (Pi.single i 1)
      rw [← hkq]
      have hq_eq : fA (eqRange q : Fin m → F) = fB (q : Fin m → F) :=
        congrArg Subtype.val (rA.apply_symm_apply ((LinearEquiv.ofEq _ _ hrange.symm) (rB q)))
      change fA ((fA.ker.prodEquivOfIsCompl qA hqA) ((eKer.prodCongr eqRange)
        ((fB.ker.prodEquivOfIsCompl qB hqB).symm ((fB.ker.prodEquivOfIsCompl qB hqB) (k, q))))) = _
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.prodCongr_apply,
        Submodule.coe_prodEquivOfIsCompl', Submodule.coe_prodEquivOfIsCompl',
        map_add, map_add, LinearMap.mem_ker.mp (eKer k).2, LinearMap.mem_ker.mp k.2,
        zero_add, zero_add, hq_eq]
    simpa [fB, Matrix.vecMulLinear_apply, Matrix.single_vecMul]
      using congrFun (hrow.trans he_single) j

end GLOrbit

/-! ### 3. Computable Padded RREF and Canonical-Form Properties -/

section ComputableRREF

variable {F : Type*} [Field F] [DecidableEq F] {m n : ℕ}

/-- The `m × n` reduced row echelon form of `A : Matrix (Fin m) (Fin n) F`, computed via
`TauCeti.rowReduceMatrix (List.ofFn A)` and padded with zero rows below row
`(TauCeti.rowReduce (List.ofFn A)).length`. -/
@[expose]
def rrefMatrix (A : Matrix (Fin m) (Fin n) F) : Matrix (Fin m) (Fin n) F :=
  Matrix.of fun i : Fin m ↦
    if h : (i : ℕ) < (TauCeti.rowReduce (List.ofFn A)).length then
      TauCeti.rowReduceMatrix (List.ofFn A) ⟨i, h⟩
    else 0

/-- Definitional equation for `Matrix.rrefMatrix`. -/
theorem rrefMatrix_def (A : Matrix (Fin m) (Fin n) F) :
    A.rrefMatrix = Matrix.of fun i : Fin m ↦
      if h : (i : ℕ) < (TauCeti.rowReduce (List.ofFn A)).length then
        TauCeti.rowReduceMatrix (List.ofFn A) ⟨i, h⟩
      else 0 :=
  rfl

/-- Entrywise evaluation of `Matrix.rrefMatrix`. -/
@[simp, grind =]
theorem rrefMatrix_apply (A : Matrix (Fin m) (Fin n) F) (i : Fin m) (j : Fin n) :
    A.rrefMatrix i j =
      if h : (i : ℕ) < (TauCeti.rowReduce (List.ofFn A)).length then
        TauCeti.rowReduceMatrix (List.ofFn A) ⟨i, h⟩ j
      else 0 := by
  dsimp [rrefMatrix]
  split_ifs <;> rfl

/-- Below the rank (for `(i : ℕ) < (TauCeti.rowReduce (List.ofFn A)).length`), row `i` of
`Matrix.rrefMatrix A` agrees with row `i` of `TauCeti.rowReduceMatrix (List.ofFn A)`. -/
theorem rrefMatrix_row_of_lt (A : Matrix (Fin m) (Fin n) F) {i : Fin m}
    (hi : (i : ℕ) < (TauCeti.rowReduce (List.ofFn A)).length) :
    A.rrefMatrix i = TauCeti.rowReduceMatrix (List.ofFn A) ⟨i, hi⟩ := by
  ext j
  rw [rrefMatrix_apply]
  split_ifs
  rfl

/-- At or past `(TauCeti.rowReduce (List.ofFn A)).length`, row `i` of `Matrix.rrefMatrix A` is
zero. -/
theorem rrefMatrix_row_of_le (A : Matrix (Fin m) (Fin n) F) {i : Fin m}
    (hi : (TauCeti.rowReduce (List.ofFn A)).length ≤ (i : ℕ)) :
    A.rrefMatrix i = 0 := by
  ext j
  rw [rrefMatrix_apply]
  split_ifs with h
  · exact absurd h (not_lt.mpr hi)
  · rfl

/-- `Matrix.rrefMatrix A` is in reduced row echelon form. -/
theorem isReducedRowEchelon_rrefMatrix (A : Matrix (Fin m) (Fin n) F) :
    A.rrefMatrix.IsReducedRowEchelon := by
  have hrre := TauCeti.isReducedRowEchelon_rowReduceMatrix (List.ofFn A)
  have hlt_of_lead : ∀ {i : Fin m} {c : Fin n}, A.rrefMatrix.IsLeadingEntry i c →
      (i : ℕ) < (TauCeti.rowReduce (List.ofFn A)).length := fun {i _} hlead ↦ by
    by_contra hnot
    exact hlead.2 (by rw [rrefMatrix_row_of_le A (not_lt.mp hnot), Pi.zero_apply])
  have hlead_cast : ∀ {i : Fin m} {c : Fin n} (hi : (i : ℕ) < _),
      A.rrefMatrix.IsLeadingEntry i c →
        (TauCeti.rowReduceMatrix (List.ofFn A)).IsLeadingEntry ⟨i, hi⟩ c := fun hi hlead ↦
    ⟨fun j hj ↦ by rw [← rrefMatrix_row_of_lt A hi]; exact hlead.1 j hj,
      by rw [← rrefMatrix_row_of_lt A hi]; exact hlead.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i₁ i₂ hii j₂ hzero
    by_cases h₂ : (i₂ : ℕ) < (TauCeti.rowReduce (List.ofFn A)).length
    · have h₁ : (i₁ : ℕ) < (TauCeti.rowReduce (List.ofFn A)).length := lt_trans hii h₂
      rw [rrefMatrix_row_of_lt A h₂]
      exact hrre.isRowEchelon (i₁ := ⟨i₁, h₁⟩) (i₂ := ⟨i₂, h₂⟩) (Fin.mk_lt_mk.mpr hii)
        fun j₁ hj₁ ↦ by rw [← rrefMatrix_row_of_lt A h₁]; exact hzero j₁ hj₁
    · rw [rrefMatrix_row_of_le A (not_lt.mp h₂), Pi.zero_apply]
  · intro i c hlead
    have hi := hlt_of_lead hlead
    rw [rrefMatrix_row_of_lt A hi]
    exact hrre.eq_one (hlead_cast hi hlead)
  · intro i₁ i₂ c hii hlead
    have hi₂ := hlt_of_lead hlead
    have hi₁ : (i₁ : ℕ) < (TauCeti.rowReduce (List.ofFn A)).length := lt_trans hii hi₂
    rw [rrefMatrix_row_of_lt A hi₁]
    exact hrre.eq_zero (i₁ := ⟨i₁, hi₁⟩) (i₂ := ⟨i₂, hi₂⟩) (Fin.mk_lt_mk.mpr hii)
      (hlead_cast hi₂ hlead)

/-- `Matrix.rrefMatrix A` has the exact same row space as `A`. -/
theorem rowSpan_rrefMatrix (A : Matrix (Fin m) (Fin n) F) :
    Submodule.span F (Set.range A.rrefMatrix.row) = Submodule.span F (Set.range A.row) := by
  have hlen : (TauCeti.rowReduce (List.ofFn A)).length ≤ m := by
    rw [TauCeti.length_rowReduce_ofFn]
    exact A.rank_le_height
  have hsub₁ : Set.range (TauCeti.rowReduceMatrix (List.ofFn A)).row ⊆
      Set.range A.rrefMatrix.row := by
    rintro _ ⟨k, rfl⟩
    exact ⟨⟨k.1, lt_of_lt_of_le k.isLt hlen⟩, rrefMatrix_row_of_lt A k.isLt⟩
  have hsub₂ : Set.range A.rrefMatrix.row ⊆
      insert 0 (Set.range (TauCeti.rowReduceMatrix (List.ofFn A)).row) := by
    rintro _ ⟨i, rfl⟩
    by_cases hi : (i : ℕ) < (TauCeti.rowReduce (List.ofFn A)).length
    · exact Or.inr ⟨⟨i.1, hi⟩, (rrefMatrix_row_of_lt A hi).symm⟩
    · exact Or.inl (show A.rrefMatrix.row i = 0 from rrefMatrix_row_of_le A (not_lt.mp hi))
  have hspan_rr : Submodule.span F (Set.range A.rrefMatrix.row) =
      Submodule.span F (Set.range (TauCeti.rowReduceMatrix (List.ofFn A)).row) :=
    le_antisymm ((Submodule.span_mono hsub₂).trans_eq Submodule.span_insert_zero)
      (Submodule.span_mono hsub₁)
  rw [hspan_rr, TauCeti.range_row_rowReduceMatrix, TauCeti.span_rowReduce]
  congr 1
  ext v
  exact List.mem_ofFn' A v

/-- Two matrices have equal reduced row echelon forms iff they lie in the same left
`GeneralLinearGroup (Fin m) F`-orbit. -/
theorem rrefMatrix_eq_iff_glOrbit (A B : Matrix (Fin m) (Fin n) F) :
    A.rrefMatrix = B.rrefMatrix ↔
      ∃ S : GeneralLinearGroup (Fin m) F, (S : Matrix (Fin m) (Fin m) F) * A = B := by
  rw [exists_generalLinearGroup_mul_eq_iff_rowSpan_eq]
  constructor
  · intro heq
    rw [← rowSpan_rrefMatrix A, ← rowSpan_rrefMatrix B, heq]
  · intro hspan
    refine eq_of_isReducedRowEchelon_of_rowSpan_eq
      (isReducedRowEchelon_rrefMatrix A) (isReducedRowEchelon_rrefMatrix B) ?_
    rw [rowSpan_rrefMatrix, rowSpan_rrefMatrix, hspan]

/-- `Matrix.rrefMatrix` is a canonical form for the left action of `GeneralLinearGroup (Fin m) F`
on `Matrix (Fin m) (Fin n) F`. -/
instance rrefMatrix_isCanonicalForm :
    MulAction.IsCanonicalForm
      (MulAction.orbitRel (GeneralLinearGroup (Fin m) F) (Matrix (Fin m) (Fin n) F))
      rrefMatrix where
  equiv_self A := by
    change ∃ S : GeneralLinearGroup (Fin m) F,
      (S : Matrix (Fin m) (Fin m) F) * A = A.rrefMatrix
    rw [exists_generalLinearGroup_mul_eq_iff_rowSpan_eq]
    exact (rowSpan_rrefMatrix A).symm
  eq_iff A B := by
    rw [rrefMatrix_eq_iff_glOrbit]
    exact ⟨fun ⟨S, hS⟩ ↦ ⟨S⁻¹, hS ▸ inv_gl_mul_cancel S A⟩,
      fun ⟨S, hS⟩ ↦ ⟨S⁻¹, hS ▸ inv_gl_mul_cancel S B⟩⟩

/-- Matrix multiplication on the left by `S : GeneralLinearGroup (Fin m) F` preserves
`Matrix.rrefMatrix`. -/
@[simp]
theorem rrefMatrix_generalLinearGroup_mul (S : GeneralLinearGroup (Fin m) F)
    (A : Matrix (Fin m) (Fin n) F) :
    ((S : Matrix (Fin m) (Fin m) F) * A).rrefMatrix = A.rrefMatrix :=
  (rrefMatrix_eq_iff_glOrbit _ A).mpr ⟨S⁻¹, inv_gl_mul_cancel S A⟩

/-- Left multiplication by an element of `GeneralLinearGroup (Fin m) F` preserves
`Matrix.rrefMatrix`. -/
theorem rrefMatrix_smul_generalLinearGroup (S : GeneralLinearGroup (Fin m) F)
    (A : Matrix (Fin m) (Fin n) F) :
    (S • A).rrefMatrix = A.rrefMatrix := by
  simp

/-- Any matrix already in reduced row echelon form is fixed by `Matrix.rrefMatrix`. -/
theorem rrefMatrix_eq_self_of_isReducedRowEchelon {A : Matrix (Fin m) (Fin n) F}
    (hA : A.IsReducedRowEchelon) : A.rrefMatrix = A :=
  eq_of_isReducedRowEchelon_of_rowSpan_eq (isReducedRowEchelon_rrefMatrix A) hA
    (rowSpan_rrefMatrix A)

/-- `Matrix.rrefMatrix` is idempotent. -/
@[simp]
theorem rrefMatrix_idempotent (A : Matrix (Fin m) (Fin n) F) :
    A.rrefMatrix.rrefMatrix = A.rrefMatrix :=
  rrefMatrix_eq_self_of_isReducedRowEchelon (isReducedRowEchelon_rrefMatrix A)

/-- `Matrix.rrefMatrix A` has the same rank as `A`. -/
@[simp]
theorem rank_rrefMatrix (A : Matrix (Fin m) (Fin n) F) : A.rrefMatrix.rank = A.rank := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, rowSpan_rrefMatrix]

/-- When `A` has full row rank (`LinearIndependent F A.row`), `Matrix.rrefMatrix A` agrees
row-by-row with `TauCeti.rowReduceMatrix (List.ofFn A)` up to `finCongr`. -/
theorem rrefMatrix_mul_of_linearIndependent {A : Matrix (Fin m) (Fin n) F}
    (hA : LinearIndependent F A.row) (i : Fin m) :
    A.rrefMatrix i =
      TauCeti.rowReduceMatrix (List.ofFn A)
        (finCongr ((TauCeti.length_rowReduce_ofFn A).trans
          (hA.rank_matrix.trans (Fintype.card_fin m))).symm i) := by
  have hlen : (TauCeti.rowReduce (List.ofFn A)).length = m :=
    (TauCeti.length_rowReduce_ofFn A).trans (hA.rank_matrix.trans (Fintype.card_fin m))
  rw [rrefMatrix_row_of_lt A (hlen.symm ▸ i.isLt)]
  rfl

end ComputableRREF

/-! ### 4. Concrete Rank-Deficient Witness -/

section RREFWitnesses

private theorem isReducedRowEchelon_twoByThree_rankOne (b c : ℚ) :
    (Matrix.of ![![(1 : ℚ), b, c], ![0, 0, 0]] : Matrix (Fin 2) (Fin 3) ℚ).IsReducedRowEchelon := by
  refine ⟨?_, ?_, ?_⟩
  · intro i₁ i₂ hii j₂ _
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> simp_all
  · intro i col hc
    fin_cases i
    · fin_cases col <;> try exact absurd (hc.1 0 (by decide)) one_ne_zero
      rfl
    · fin_cases col <;> exact absurd rfl hc.2
  · intro i₁ i₂ col hii hc
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases col <;> simp_all [Matrix.IsLeadingEntry]

/-- Rank-deficient `2 × 3` witness over `ℚ`: two rank-1 matrices in the same `GL₂(ℚ)`-orbit have
equal `rrefMatrix`, while a matrix with different row space has distinct `rrefMatrix`. -/
theorem rrefMatrix_rankOne_witness :
    (Matrix.of ![![(1 : ℚ), 2, 3], ![2, 4, 6]] : Matrix (Fin 2) (Fin 3) ℚ).rrefMatrix =
        (Matrix.of ![![(1 : ℚ), 2, 3], ![0, 0, 0]] : Matrix (Fin 2) (Fin 3) ℚ) ∧
      (Matrix.of ![![(1 : ℚ), 2, 3], ![2, 4, 6]] : Matrix (Fin 2) (Fin 3) ℚ).rrefMatrix =
        (Matrix.of ![![(2 : ℚ), 4, 6], ![0, 0, 0]] : Matrix (Fin 2) (Fin 3) ℚ).rrefMatrix ∧
      (∃ S : GeneralLinearGroup (Fin 2) ℚ,
        (S : Matrix (Fin 2) (Fin 2) ℚ) *
            (Matrix.of ![![(1 : ℚ), 2, 3], ![2, 4, 6]] : Matrix (Fin 2) (Fin 3) ℚ) =
          (Matrix.of ![![(2 : ℚ), 4, 6], ![0, 0, 0]] : Matrix (Fin 2) (Fin 3) ℚ)) ∧
      (Matrix.of ![![(1 : ℚ), 2, 3], ![2, 4, 6]] : Matrix (Fin 2) (Fin 3) ℚ).rrefMatrix ≠
        (Matrix.of ![![(1 : ℚ), 0, 0], ![0, 0, 0]] : Matrix (Fin 2) (Fin 3) ℚ).rrefMatrix := by
  let A : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![1, 2, 3], ![2, 4, 6]]
  let B : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![2, 4, 6], ![0, 0, 0]]
  let R : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![1, 2, 3], ![0, 0, 0]]
  let C : Matrix (Fin 2) (Fin 3) ℚ := Matrix.of ![![1, 0, 0], ![0, 0, 0]]
  have hspan_scale : ∀ {X Y : Matrix (Fin 2) (Fin 3) ℚ} (c₁ c₂ : ℚ),
      c₁ ≠ 0 → X 0 = c₁ • Y 0 → X 1 = c₂ • Y 0 → Y 1 = 0 →
        Submodule.span ℚ (Set.range X.row) = Submodule.span ℚ (Set.range Y.row) := by
    intro X Y c₁ c₂ hc₁ h0 h1 hY1
    refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · change X 0 ∈ _
        rw [h0]
        exact smul_mem _ _ (subset_span ⟨0, rfl⟩)
      · change X 1 ∈ _
        rw [h1]
        exact smul_mem _ _ (subset_span ⟨0, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · have hY0 : Y 0 = c₁⁻¹ • X 0 := by rw [h0, smul_smul, inv_mul_cancel₀ hc₁, one_smul]
        change Y 0 ∈ _
        rw [hY0]
        exact smul_mem _ _ (subset_span ⟨0, rfl⟩)
      · change Y 1 ∈ _
        rw [hY1]
        exact zero_mem _
  have hAR : A.rrefMatrix = R := eq_of_isReducedRowEchelon_of_rowSpan_eq
    (isReducedRowEchelon_rrefMatrix A) (isReducedRowEchelon_twoByThree_rankOne 2 3)
    ((rowSpan_rrefMatrix A).trans (hspan_scale 1 2 one_ne_zero
      (by ext j; fin_cases j <;> norm_num [A, R])
      (by ext j; fin_cases j <;> norm_num [A, R]) (by ext j; fin_cases j <;> norm_num [R])))
  have hBR : B.rrefMatrix = R := eq_of_isReducedRowEchelon_of_rowSpan_eq
    (isReducedRowEchelon_rrefMatrix B) (isReducedRowEchelon_twoByThree_rankOne 2 3)
    ((rowSpan_rrefMatrix B).trans (hspan_scale 2 0 (by norm_num)
      (by ext j; fin_cases j <;> norm_num [B, R])
      (by ext j; fin_cases j <;> norm_num [B, R]) (by ext j; fin_cases j <;> norm_num [R])))
  have hC_self : C.rrefMatrix = C :=
    rrefMatrix_eq_self_of_isReducedRowEchelon (isReducedRowEchelon_twoByThree_rankOne 0 0)
  refine ⟨hAR, hAR.trans hBR.symm, (rrefMatrix_eq_iff_glOrbit A B).mp (hAR.trans hBR.symm), ?_⟩
  rw [hAR, hC_self]
  intro hRC
  have h01 := congrFun (congrFun hRC 0) 1
  norm_num [R, C] at h01

end RREFWitnesses

end Matrix
