module

public import PaperLib.Optimization.Complementarity.ComplementaryBasis

import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment
import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram

/-!
# Minimal-Support Independence, Basis Extension, and Nonsingular Basic Solutions

For a finite index type `ι`, this module proves existence of nonsingular complementary basic
solutions for solvable column-sufficient LCPs and feasible row-sufficient or sufficient LCPs:

1. **Minimal-support linear independence**: the complementary positive-support subset
   `Complementarity.posSupportPair` and linear independence of the basis-matrix columns indexed
   by a minimal-support solution (`Complementarity.linearIndependent_cols_of_minimal_support`).
2. **Column-sufficiency basis extension and existence**: extending any complementary subset with
   linearly independent columns in `lcpBasisMatrix M` to a nonsingular complementary basis
   (`Complementarity.exists_nonsingular_complementaryBasis_of_linearIndependent`), existence of a
   nonsingular complementary basic solution for solvable column-sufficient LCPs
   (`Complementarity.exists_nonsingular_basic_isLCPSolution_of_isColSufficient`), solvability
   of feasible row-sufficient LCPs via quadratic attainment and KKT necessity
   (`Complementarity.exists_isLCPSolution_of_feasible_of_isRowSufficient`), and the sufficient
   corollary (`Complementarity.exists_nonsingular_basic_isLCPSolution_of_feasible_of_isSufficient`).
3. **Concrete `Fin 2` witnesses**: degenerate minimal-support reduction and basis extension for
   `![![1, 0], ![0, 0]]`, and a feasible yet unsolvable column-sufficient LCP on
   `![![1, 0], ![1, 0]]`.

## Main declarations

- `Complementarity.posSupportPair`, `Complementarity.posSupportPair_def`,
  `Complementarity.mem_posSupportPair_iff`, `Complementarity.mem_posSupportPair_inl`,
  `Complementarity.mem_posSupportPair_inr`,
  `Complementarity.isComplementarySubset_posSupportPair_of_isLCPSolution`.
- `Complementarity.linearIndependent_cols_of_minimal_support`,
  `Complementarity.exists_nonsingular_complementaryBasis_of_linearIndependent`,
  `Complementarity.exists_nonsingular_basic_isLCPSolution_of_isColSufficient`,
  `Complementarity.exists_isLCPSolution_of_feasible_of_isRowSufficient`,
  `Complementarity.exists_nonsingular_basic_isLCPSolution_of_feasible_of_isSufficient`.
- `Complementarity.exists_degenerate_minimal_support_extension_witness_fin_two`,
  `Complementarity.exists_feasible_unsolvable_isColSufficient_fin_two`.
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace Complementarity

/-! ### Minimal-Support Independence, Basis Extension, and Nonsingular Basic Solutions -/

section MinimalSupportAndBasisExtension

variable {ι : Type*} [Fintype ι]

/-- The complementary positive-support subset `{inl i | w i > 0} ∪ {inr i | z i > 0}` in
`Finset (ι ⊕ ι)`. -/
noncomputable def posSupportPair (w z : ι → ℝ) : Finset (ι ⊕ ι) :=
  @Finset.filter (ι ⊕ ι) (fun j ↦ Sum.elim (fun i ↦ 0 < w i) (fun i ↦ 0 < z i) j)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `Complementarity.posSupportPair`. -/
theorem posSupportPair_def (w z : ι → ℝ) :
    posSupportPair w z =
      @Finset.filter (ι ⊕ ι) (fun j ↦ Sum.elim (fun i ↦ 0 < w i) (fun i ↦ 0 < z i) j)
        (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `Complementarity.posSupportPair`. -/
@[simp, grind =]
theorem mem_posSupportPair_iff {w z : ι → ℝ} {j : ι ⊕ ι} :
    j ∈ posSupportPair w z ↔ Sum.elim (fun i ↦ 0 < w i) (fun i ↦ 0 < z i) j := by
  classical
  simp [posSupportPair]

/-- Left-copy membership in `Complementarity.posSupportPair`. -/
theorem mem_posSupportPair_inl {w z : ι → ℝ} {i : ι} :
    Sum.inl i ∈ posSupportPair w z ↔ 0 < w i := by
  simp

/-- Right-copy membership in `Complementarity.posSupportPair`. -/
theorem mem_posSupportPair_inr {w z : ι → ℝ} {i : ι} :
    Sum.inr i ∈ posSupportPair w z ↔ 0 < z i := by
  simp

/-- For any solution `z` of `LCP(M, q)`, `posSupportPair (M *ᵥ z + q) z` is a complementary
subset. -/
theorem isComplementarySubset_posSupportPair_of_isLCPSolution {M : Matrix ι ι ℝ} {q z : ι → ℝ}
    (hz : IsLCPSolution M q z) :
    IsComplementarySubset (posSupportPair (M *ᵥ z + q) z) := by
  intro i ⟨h1, h2⟩
  rw [mem_posSupportPair_inl] at h1
  rw [mem_posSupportPair_inr] at h2
  have hmul : z i * (M *ᵥ z + q) i = 0 := hz.mul_eq_zero i
  have hpos : 0 < z i * (M *ᵥ z + q) i := mul_pos h2 h1
  exact hpos.ne' hmul

private lemma lcpBasisMatrix_sum_sub [DecidableEq ι] (M : Matrix ι ι ℝ)
    (S : Finset (ι ⊕ ι)) (c : ↥S → ℝ) :
    let u : ι → ℝ := fun i ↦ if hi : Sum.inl i ∈ S then c ⟨Sum.inl i, hi⟩ else 0
    let v : ι → ℝ := fun i ↦ if hi : Sum.inr i ∈ S then c ⟨Sum.inr i, hi⟩ else 0
    ∑ k : ↥S, c k • (lcpBasisMatrix M).col k.1 = u - M *ᵥ v := by
  classical
  intro u v
  let cExt : ι ⊕ ι → ℝ := fun k ↦ if hk : k ∈ S then c ⟨k, hk⟩ else 0
  have hc_sub : ∑ k : ↥S, c k • (lcpBasisMatrix M).col k.1 =
      ∑ k : ι ⊕ ι, cExt k • (lcpBasisMatrix M).col k := by
    have h1 : ∑ k : ↥S, c k • (lcpBasisMatrix M).col k.1 =
        ∑ k ∈ S, cExt k • (lcpBasisMatrix M).col k := by
      rw [← Finset.sum_coe_sort S (fun k ↦ cExt k • (lcpBasisMatrix M).col k)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [cExt, k.2]
    rw [h1]
    exact Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ by simp [cExt, hk]
  rw [hc_sub, Fintype.sum_sum_type]
  ext r
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply,
    lcpBasisMatrix_col_inl, lcpBasisMatrix_col_inr, Pi.neg_apply]
  have hu : ∑ i : ι, cExt (Sum.inl i) * (Pi.single i (1 : ℝ) : ι → ℝ) r = u r := by
    have heq : ∀ i : ι, cExt (Sum.inl i) * (Pi.single i (1 : ℝ) : ι → ℝ) r =
        if i = r then u r else 0 := fun i ↦ by
      by_cases hir : i = r
      · subst hir
        simp [cExt, u]
      · simp [cExt, u, hir]
    simp_rw [heq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hv : ∑ i : ι, cExt (Sum.inr i) * (-(M.col i r)) = -(M *ᵥ v) r := by
    simp only [mulVec, dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change cExt (Sum.inr i) * (-M r i) = -(M r i * v i)
    simp only [cExt, v]
    ring
  rw [hu, hv, ← sub_eq_add_neg]

/-- **Minimal-support linear independence**: if `z₀` solves `LCP(M, q)` and minimizes
`(posSupportPair (M *ᵥ z + q) z).card` among all solutions, then the columns of
`lcpBasisMatrix M` indexed by `posSupportPair (M *ᵥ z₀ + q) z₀` are linearly independent over
`ℝ`. -/
theorem linearIndependent_cols_of_minimal_support [DecidableEq ι] {M : Matrix ι ι ℝ}
    {q z₀ : ι → ℝ} (hz₀ : IsLCPSolution M q z₀)
    (hmin : ∀ z : ι → ℝ, IsLCPSolution M q z →
      (posSupportPair (M *ᵥ z₀ + q) z₀).card ≤ (posSupportPair (M *ᵥ z + q) z).card) :
    LinearIndependent ℝ fun k : ↥(posSupportPair (M *ᵥ z₀ + q) z₀) ↦
      (lcpBasisMatrix M).col k.1 := by
  classical
  set w₀ : ι → ℝ := M *ᵥ z₀ + q
  set S₀ : Finset (ι ⊕ ι) := posSupportPair w₀ z₀
  by_contra hdep
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨g, hg_sum, k₀, hk₀⟩ := hdep
  have hpos_coeff : ∃ c : ↥S₀ → ℝ,
      ∑ k : ↥S₀, c k • (lcpBasisMatrix M).col k.1 = 0 ∧ ∃ k₁ : ↥S₀, 0 < c k₁ := by
    rcases lt_or_gt_of_ne hk₀ with hneg | hpos
    · refine ⟨-g, ?_, k₀, neg_pos.mpr hneg⟩
      simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hg_sum, neg_zero]
    · exact ⟨g, hg_sum, k₀, hpos⟩
  obtain ⟨c, hc_sum, k₁, hk₁⟩ := hpos_coeff
  let u : ι → ℝ := fun i ↦ if hi : Sum.inl i ∈ S₀ then c ⟨Sum.inl i, hi⟩ else 0
  let v : ι → ℝ := fun i ↦ if hi : Sum.inr i ∈ S₀ then c ⟨Sum.inr i, hi⟩ else 0
  have huv_eq : u - M *ᵥ v = 0 := by
    rw [lcpBasisMatrix_sum_sub M S₀ c] at hc_sum
    exact hc_sum
  have hMv : M *ᵥ v = u := (sub_eq_zero.mp huv_eq).symm
  let val₀ : ↥S₀ → ℝ := fun k ↦ Sum.elim w₀ z₀ k.1
  have hval₀_pos : ∀ k : ↥S₀, 0 < val₀ k := fun k ↦ by
    rcases hk : k.1 with i | i
    · have hi : Sum.inl i ∈ S₀ := hk ▸ k.2
      simpa [val₀, hk, S₀, mem_posSupportPair_inl] using hi
    · have hi : Sum.inr i ∈ S₀ := hk ▸ k.2
      simpa [val₀, hk, S₀, mem_posSupportPair_inr] using hi
  let P₀ : Finset ↥S₀ := Finset.univ.filter fun k ↦ 0 < c k
  have hP₀_ne : P₀.Nonempty := ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, hk₁⟩⟩
  let ratio : ↥S₀ → ℝ := fun k ↦ val₀ k / c k
  obtain ⟨kMin, hkMin_mem, hkMin_eq⟩ := Finset.exists_mem_eq_inf' hP₀_ne ratio
  let t : ℝ := P₀.inf' hP₀_ne ratio
  have hcMin_pos : 0 < c kMin := (Finset.mem_filter.mp hkMin_mem).2
  have ht_pos : 0 < t := by
    dsimp [t]
    rw [hkMin_eq]
    exact div_pos (hval₀_pos kMin) hcMin_pos
  have ht_le : ∀ k : ↥S₀, 0 < c k → t ≤ val₀ k / c k := fun k hk ↦ by
    change P₀.inf' hP₀_ne ratio ≤ ratio k
    exact Finset.inf'_le ratio (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  let w' : ι → ℝ := w₀ - t • u
  let z' : ι → ℝ := z₀ - t • v
  have hMz' : M *ᵥ z' + q = w' := by
    simp only [z', w', mulVec_sub, mulVec_smul, hMv, w₀]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hw'_out : ∀ i : ι, Sum.inl i ∉ S₀ → w' i = 0 := fun i hi ↦ by
    have hwi0 : w₀ i = 0 := le_antisymm (not_lt.mp (by simpa [S₀] using hi)) (hz₀.map_nonneg i)
    simp [w', u, hi, hwi0]
  have hz'_out : ∀ i : ι, Sum.inr i ∉ S₀ → z' i = 0 := fun i hi ↦ by
    have hzi0 : z₀ i = 0 := le_antisymm (not_lt.mp (by simpa [S₀] using hi)) (hz₀.nonneg i)
    simp [z', v, hi, hzi0]
  have hw'_nn : ∀ i : ι, 0 ≤ w' i := fun i ↦ by
    by_cases hi : Sum.inl i ∈ S₀
    · let k : ↥S₀ := ⟨Sum.inl i, hi⟩
      have hui : u i = c k := dite_eq_left_of_eq_true (eq_true hi)
      rcases lt_or_ge 0 (c k) with hck | hck
      · have hle : t * c k ≤ w₀ i :=
          (le_div_iff₀ hck).mp (by simpa [val₀, k] using ht_le k hck)
        simp only [w', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hui]
        linarith
      · have hmul : t * c k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hck
        simp only [w', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hui]
        linarith [hz₀.map_nonneg i]
    · rw [hw'_out i hi]
  have hz'_nn : ∀ i : ι, 0 ≤ z' i := fun i ↦ by
    by_cases hi : Sum.inr i ∈ S₀
    · let k : ↥S₀ := ⟨Sum.inr i, hi⟩
      have hvi : v i = c k := dite_eq_left_of_eq_true (eq_true hi)
      rcases lt_or_ge 0 (c k) with hck | hck
      · have hle : t * c k ≤ z₀ i :=
          (le_div_iff₀ hck).mp (by simpa [val₀, k] using ht_le k hck)
        simp only [z', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hvi]
        linarith
      · have hmul : t * c k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hck
        simp only [z', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hvi]
        linarith [hz₀.nonneg i]
    · rw [hz'_out i hi]
  have hcomp' : ∀ i : ι, z' i * (M *ᵥ z' + q) i = 0 := fun i ↦ by
    rw [hMz']
    by_cases hiw : Sum.inl i ∈ S₀
    · by_cases hiz : Sum.inr i ∈ S₀
      · have hcomp0 : z₀ i * w₀ i = 0 := hz₀.mul_eq_zero i
        have hpos0 : 0 < z₀ i * w₀ i :=
          mul_pos (by simpa [S₀] using hiz) (by simpa [S₀] using hiw)
        exact False.elim (hpos0.ne' hcomp0)
      · rw [hz'_out i hiz, zero_mul]
    · rw [hw'_out i hiw, mul_zero]
  have hz' : IsLCPSolution M q z' :=
    isLCPSolution_iff.mpr ⟨hz'_nn, fun i ↦ hMz' ▸ hw'_nn i, hcomp'⟩
  have hsub : posSupportPair w' z' ⊆ S₀ := by
    intro j hj
    rcases j with i | i
    · by_contra hi
      have hpos : 0 < w' i := by simpa using hj
      rw [hw'_out i hi] at hpos
      exact lt_irrefl 0 hpos
    · by_contra hi
      have hpos : 0 < z' i := by simpa using hj
      rw [hz'_out i hi] at hpos
      exact lt_irrefl 0 hpos
  have hkMin_not_mem : kMin.1 ∉ posSupportPair w' z' := by
    have hkill : val₀ kMin - t * c kMin = 0 := by
      have ht_eq : t = ratio kMin := hkMin_eq
      rw [ht_eq]
      dsimp [ratio]
      rw [div_mul_cancel₀ _ hcMin_pos.ne']
      ring
    rcases hk : kMin.1 with i | i
    · have hi : Sum.inl i ∈ S₀ := hk ▸ kMin.2
      have hui : u i = c kMin := by
        dsimp [u]
        rw [dite_eq_left_of_eq_true (eq_true hi)]
        congr 1
        exact Subtype.ext hk.symm
      have hw0 : w' i = 0 := by
        simp only [w', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hui]
        simpa [val₀, hk] using hkill
      simp [hw0]
    · have hi : Sum.inr i ∈ S₀ := hk ▸ kMin.2
      have hvi : v i = c kMin := by
        dsimp [v]
        rw [dite_eq_left_of_eq_true (eq_true hi)]
        congr 1
        exact Subtype.ext hk.symm
      have hz0 : z' i = 0 := by
        simp only [z', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hvi]
        simpa [val₀, hk] using hkill
      simp [hz0]
  have hssub : posSupportPair w' z' ⊂ S₀ :=
    Finset.ssubset_iff_of_subset hsub |>.mpr ⟨kMin.1, kMin.2, hkMin_not_mem⟩
  have hlt : (posSupportPair (M *ᵥ z' + q) z').card < S₀.card := by
    rw [hMz']
    exact Finset.card_lt_card hssub
  exact not_lt_of_ge (hmin z' hz') hlt

omit [Fintype ι] in
private lemma linearCombination_eq_of_insert_not_linearIndependent [DecidableEq ι]
    (M : Matrix ι ι ℝ) {S : Finset (ι ⊕ ι)}
    (hS : LinearIndependent ℝ fun k : ↥S ↦ (lcpBasisMatrix M).col k.1)
    {x : ι ⊕ ι} (hx : x ∉ S)
    (hnot : ¬ LinearIndependent ℝ fun k : ↥(insert x S) ↦ (lcpBasisMatrix M).col k.1) :
    ∃ d : ↥S → ℝ, (lcpBasisMatrix M).col x = ∑ k : ↥S, d k • (lcpBasisMatrix M).col k.1 := by
  classical
  rw [Fintype.linearIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨g, hg_sum, k₀, hk₀⟩ := hnot
  have hgx_ne : g ⟨x, Finset.mem_insert_self x S⟩ ≠ 0 := by
    intro hgx0
    have hsumS : ∑ k : ↥S, g ⟨k.1, Finset.mem_insert_of_mem k.2⟩ •
        (lcpBasisMatrix M).col k.1 = 0 := by
      have hsplit : ∑ k : ↥(insert x S), g k • (lcpBasisMatrix M).col k.1 =
          g ⟨x, Finset.mem_insert_self x S⟩ • (lcpBasisMatrix M).col x +
            ∑ k : ↥S, g ⟨k.1, Finset.mem_insert_of_mem k.2⟩ • (lcpBasisMatrix M).col k.1 := by
        have hs1 : ∑ k : ↥(insert x S), g k • (lcpBasisMatrix M).col k.1 =
            ∑ y ∈ insert x S,
              if hy : y ∈ insert x S then g ⟨y, hy⟩ • (lcpBasisMatrix M).col y else 0 := by
          rw [← Finset.sum_coe_sort (insert x S)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [k.2]
        rw [hs1, Finset.sum_insert hx,
          dite_eq_left_of_eq_true (eq_true (Finset.mem_insert_self x S))]
        congr 1
        rw [← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [Finset.mem_insert_of_mem k.2]
      rw [hsplit, hgx0, zero_smul, zero_add] at hg_sum
      exact hg_sum
    have hgS := (Fintype.linearIndependent_iff.mp hS) _ hsumS
    rcases Finset.mem_insert.mp k₀.2 with hk₀x | hk₀S
    · apply hk₀
      have hk₀_eq : k₀ = ⟨x, Finset.mem_insert_self x S⟩ := Subtype.ext hk₀x
      rw [hk₀_eq]
      exact hgx0
    · exact hk₀ (by convert hgS ⟨k₀.1, hk₀S⟩)
  refine ⟨fun k ↦ -(g ⟨k.1, Finset.mem_insert_of_mem k.2⟩ / g ⟨x, Finset.mem_insert_self x S⟩),
    ?_⟩
  have hsplit : ∑ k : ↥(insert x S), g k • (lcpBasisMatrix M).col k.1 =
      g ⟨x, Finset.mem_insert_self x S⟩ • (lcpBasisMatrix M).col x +
        ∑ k : ↥S, g ⟨k.1, Finset.mem_insert_of_mem k.2⟩ • (lcpBasisMatrix M).col k.1 := by
    have hs1 : ∑ k : ↥(insert x S), g k • (lcpBasisMatrix M).col k.1 =
        ∑ y ∈ insert x S,
          if hy : y ∈ insert x S then g ⟨y, hy⟩ • (lcpBasisMatrix M).col y else 0 := by
      rw [← Finset.sum_coe_sort (insert x S)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [k.2]
    rw [hs1, Finset.sum_insert hx, dite_eq_left_of_eq_true (eq_true (Finset.mem_insert_self x S))]
    congr 1
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Finset.mem_insert_of_mem k.2]
  rw [hsplit] at hg_sum
  have hcol_smul : g ⟨x, Finset.mem_insert_self x S⟩ • (lcpBasisMatrix M).col x =
      -(∑ k : ↥S, g ⟨k.1, Finset.mem_insert_of_mem k.2⟩ • (lcpBasisMatrix M).col k.1) :=
    eq_neg_of_add_eq_zero_left hg_sum
  have hinv := congrArg ((g ⟨x, Finset.mem_insert_self x S⟩)⁻¹ • ·) hcol_smul
  rw [smul_smul, inv_mul_cancel₀ hgx_ne, one_smul, smul_neg, Finset.smul_sum] at hinv
  rw [hinv, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← neg_smul, smul_smul]
  congr 1
  ring

private lemma exists_complementaryBasis_linearIndependent_aux [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsColSufficient) :
    ∀ k : ℕ, ∀ S : Finset (ι ⊕ ι),
      IsComplementarySubset S →
      (LinearIndependent ℝ fun c : ↥S ↦ (lcpBasisMatrix M).col c.1) →
      Fintype.card ι - S.card ≤ k →
      ∃ B : Finset (ι ⊕ ι), S ⊆ B ∧ IsComplementaryBasis B ∧
        LinearIndependent ℝ fun c : ↥B ↦ (lcpBasisMatrix M).col c.1 := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hS_comp hS_indep hk
    have hle : S.card ≤ Fintype.card ι := hS_comp.card_le
    have heq : S.card = Fintype.card ι :=
      le_antisymm hle (Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hk))
    exact ⟨S, Finset.Subset.rfl,
      isComplementaryBasis_iff_isComplementarySubset_and_card.mpr ⟨hS_comp, heq⟩, hS_indep⟩
  | succ k ih =>
    intro S hS_comp hS_indep hk
    by_cases hfull : S.card = Fintype.card ι
    · exact ⟨S, Finset.Subset.rfl,
        isComplementaryBasis_iff_isComplementarySubset_and_card.mpr ⟨hS_comp, hfull⟩, hS_indep⟩
    · have hlt : S.card < Fintype.card ι := lt_of_le_of_ne hS_comp.card_le hfull
      have hex_i₀ : ∃ i₀ : ι, Sum.inl i₀ ∉ S ∧ Sum.inr i₀ ∉ S := by
        by_contra hno
        push Not at hno
        have hB : IsComplementaryBasis S := fun i ↦ by
          by_cases hi : Sum.inl i ∈ S
          · exact ⟨fun _ h2 ↦ hS_comp i ⟨hi, h2⟩, fun _ ↦ hi⟩
          · exact ⟨fun h1 ↦ absurd h1 hi, fun h2 ↦ False.elim (h2 (hno i hi))⟩
        exact hfull hB.card_eq
      obtain ⟨i₀, hi₀_inl, hi₀_inr⟩ := hex_i₀
      let S₁ := insert (Sum.inl i₀) S
      let S₂ := insert (Sum.inr i₀) S
      have hS₁_comp : IsComplementarySubset S₁ := hS_comp.insert_inl hi₀_inr
      have hS₂_comp : IsComplementarySubset S₂ := hS_comp.insert_inr hi₀_inl
      have hS₁_card : Fintype.card ι - S₁.card ≤ k := by
        rw [Finset.card_insert_of_notMem hi₀_inl]
        omega
      have hS₂_card : Fintype.card ι - S₂.card ≤ k := by
        rw [Finset.card_insert_of_notMem hi₀_inr]
        omega
      by_cases h1 : LinearIndependent ℝ fun c : ↥S₁ ↦ (lcpBasisMatrix M).col c.1
      · obtain ⟨B, hSB, hB, hBind⟩ := ih S₁ hS₁_comp h1 hS₁_card
        exact ⟨B, (Finset.subset_insert _ _).trans hSB, hB, hBind⟩
      · by_cases h2 : LinearIndependent ℝ fun c : ↥S₂ ↦ (lcpBasisMatrix M).col c.1
        · obtain ⟨B, hSB, hB, hBind⟩ := ih S₂ hS₂_comp h2 hS₂_card
          exact ⟨B, (Finset.subset_insert _ _).trans hSB, hB, hBind⟩
        · exfalso
          obtain ⟨d₁, hd₁⟩ :=
            linearCombination_eq_of_insert_not_linearIndependent M hS_indep hi₀_inl h1
          obtain ⟨d₂, hd₂⟩ :=
            linearCombination_eq_of_insert_not_linearIndependent M hS_indep hi₀_inr h2
          let u₁ : ι → ℝ := fun i ↦ if hi : Sum.inl i ∈ S then d₁ ⟨Sum.inl i, hi⟩ else 0
          let w₁ : ι → ℝ := fun i ↦ if hi : Sum.inr i ∈ S then d₁ ⟨Sum.inr i, hi⟩ else 0
          let u₂ : ι → ℝ := fun i ↦ if hi : Sum.inl i ∈ S then d₂ ⟨Sum.inl i, hi⟩ else 0
          let w₂ : ι → ℝ := fun i ↦ if hi : Sum.inr i ∈ S then d₂ ⟨Sum.inr i, hi⟩ else 0
          have heq₁ : Pi.single i₀ (1 : ℝ) = u₁ - M *ᵥ w₁ := by
            rw [← lcpBasisMatrix_col_inl M i₀, hd₁]
            exact lcpBasisMatrix_sum_sub M S d₁
          have heq₂ : -(M *ᵥ Pi.single i₀ (1 : ℝ)) = u₂ - M *ᵥ w₂ := by
            have hcol : (lcpBasisMatrix M).col (Sum.inr i₀) = -(M *ᵥ Pi.single i₀ (1 : ℝ)) := by
              rw [lcpBasisMatrix_col_inr M i₀]
              ext r
              simp
            rw [← hcol, hd₂]
            exact lcpBasisMatrix_sum_sub M S d₂
          have hMw₁ : M *ᵥ w₁ = u₁ - Pi.single i₀ (1 : ℝ) := by
            ext r
            have hr := congrFun heq₁ r
            simp only [Pi.sub_apply] at hr ⊢
            linarith
          have hMw₂ : M *ᵥ (w₂ - Pi.single i₀ (1 : ℝ)) = u₂ := by
            rw [mulVec_sub]
            ext r
            have hr := congrFun heq₂ r
            simp only [Pi.neg_apply, Pi.sub_apply] at hr ⊢
            linarith
          let x : ι → ℝ := w₁ - (w₂ - Pi.single i₀ (1 : ℝ))
          have hMx : M *ᵥ x = u₁ - u₂ - Pi.single i₀ (1 : ℝ) := by
            simp only [x, mulVec_sub, hMw₁, hMw₂]
            ext r
            simp only [Pi.sub_apply]
            ring
          have hx_le : ∀ j : ι, x j * (M *ᵥ x) j ≤ 0 := fun j ↦ by
            by_cases hj : j = i₀
            · subst hj
              have hw10 : w₁ j = 0 := by simp [w₁, hi₀_inr]
              have hw20 : w₂ j = 0 := by simp [w₂, hi₀_inr]
              have hu10 : u₁ j = 0 := by simp [u₁, hi₀_inl]
              have hu20 : u₂ j = 0 := by simp [u₂, hi₀_inl]
              simp only [x, hMx, Pi.sub_apply, hw10, hw20, hu10, hu20, Pi.single_eq_same]
              norm_num
            · by_cases hjr : Sum.inr j ∈ S
              · have hjl : Sum.inl j ∉ S := fun h ↦ hS_comp j ⟨h, hjr⟩
                have hu10 : u₁ j = 0 := by simp [u₁, hjl]
                have hu20 : u₂ j = 0 := by simp [u₂, hjl]
                simp only [hMx, Pi.sub_apply, hu10, hu20, Pi.single_eq_of_ne hj]
                norm_num
              · have hw10 : w₁ j = 0 := by simp [w₁, hjr]
                have hw20 : w₂ j = 0 := by simp [w₂, hjr]
                simp only [x, Pi.sub_apply, hw10, hw20, Pi.single_eq_of_ne hj]
                norm_num
          have hxi₀ := hM x hx_le i₀
          have hw10 : w₁ i₀ = 0 := by simp [w₁, hi₀_inr]
          have hw20 : w₂ i₀ = 0 := by simp [w₂, hi₀_inr]
          have hu10 : u₁ i₀ = 0 := by simp [u₁, hi₀_inl]
          have hu20 : u₂ i₀ = 0 := by simp [u₂, hi₀_inl]
          simp only [x, hMx, Pi.sub_apply, hw10, hw20, hu10, hu20, Pi.single_eq_same] at hxi₀
          norm_num at hxi₀

/-- **Column-sufficiency basis extension**: if `M` is column sufficient and `S : Finset (ι ⊕ ι)` is
a complementary subset whose columns in `lcpBasisMatrix M` are linearly independent over `ℝ`, then
`S` extends to an active `z`-index set `J : Finset ι` with `(complementarySubmatrix M J).det ≠ 0`.
-/
theorem exists_nonsingular_complementaryBasis_of_linearIndependent [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsColSufficient) {S : Finset (ι ⊕ ι)}
    (hS_comp : IsComplementarySubset S)
    (hS_indep : LinearIndependent ℝ fun k : ↥S ↦ (lcpBasisMatrix M).col k.1) :
    ∃ J : Finset ι, (∀ i, Sum.inl i ∈ S → i ∉ J) ∧ (∀ i, Sum.inr i ∈ S → i ∈ J) ∧
      (complementarySubmatrix M J).det ≠ 0 := by
  obtain ⟨B, hSB, hB, hB_indep⟩ := exists_complementaryBasis_linearIndependent_aux hM
    (Fintype.card ι - S.card) S hS_comp hS_indep le_rfl
  refine ⟨zIndexSet B, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · exact (hB.not_mem_zIndexSet_iff i).mpr (hSB hi)
  · exact mem_zIndexSet_iff.mpr (hSB hi)
  · let e : ι ≃ ↥B := canonicalBasisEquiv B hB
    have hcol : (complementarySubmatrix M (zIndexSet B)).col =
        fun c : ι ↦ (lcpBasisMatrix M).col (e c).1 := by
      ext c r
      simp [e, complementarySubmatrix_apply]
    have hli : LinearIndependent ℝ (complementarySubmatrix M (zIndexSet B)).col := by
      rw [hcol]
      exact hB_indep.comp e e.injective
    have hunit : IsUnit (complementarySubmatrix M (zIndexSet B)) :=
      Matrix.linearIndependent_col_iff_isUnit.mp hli
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero

/-- **Existence of a nonsingular complementary basic solution for solvable column-sufficient
LCPs**: if `M` is column sufficient and `LCP(M, q)` admits a solution, then `LCP(M, q)` admits a
nonsingular complementary basic solution `basicPairZ M q J` with `0 ≤ basicSolVec M q J`. -/
theorem exists_nonsingular_basic_isLCPSolution_of_isColSufficient [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsColSufficient) {q : ι → ℝ}
    (hsol : ∃ z : ι → ℝ, IsLCPSolution M q z) :
    ∃ J : Finset ι, (complementarySubmatrix M J).det ≠ 0 ∧
      IsLCPSolution M q (basicPairZ M q J) ∧ ∀ i, 0 ≤ basicSolVec M q J i := by
  classical
  let P : ℕ → Prop := fun k ↦
    ∃ z : ι → ℝ, IsLCPSolution M q z ∧ (posSupportPair (M *ᵥ z + q) z).card = k
  have hex : ∃ k : ℕ, P k := by
    obtain ⟨z, hz⟩ := hsol
    exact ⟨(posSupportPair (M *ᵥ z + q) z).card, z, hz, rfl⟩
  obtain ⟨z₀, hz₀, hk⟩ := Nat.find_spec hex
  have hmin : ∀ z : ι → ℝ, IsLCPSolution M q z →
      (posSupportPair (M *ᵥ z₀ + q) z₀).card ≤ (posSupportPair (M *ᵥ z + q) z).card := by
    intro z hz
    rw [hk]
    exact Nat.find_min' hex ⟨z, hz, rfl⟩
  let w₀ : ι → ℝ := M *ᵥ z₀ + q
  let S₀ : Finset (ι ⊕ ι) := posSupportPair w₀ z₀
  have hS₀_comp : IsComplementarySubset S₀ :=
    isComplementarySubset_posSupportPair_of_isLCPSolution hz₀
  have hS₀_indep : LinearIndependent ℝ fun k : ↥S₀ ↦ (lcpBasisMatrix M).col k.1 :=
    linearIndependent_cols_of_minimal_support hz₀ hmin
  obtain ⟨J, hJ_inl, hJ_inr, hdet⟩ :=
    exists_nonsingular_complementaryBasis_of_linearIndependent hM hS₀_comp hS₀_indep
  have hw₀_J : ∀ i ∈ J, w₀ i = 0 := fun i hi ↦ by
    have hnot : Sum.inl i ∉ S₀ := fun h ↦ hJ_inl i h hi
    exact le_antisymm (not_lt.mp (by simpa [S₀] using hnot)) (hz₀.map_nonneg i)
  have hz₀_J : ∀ i ∉ J, z₀ i = 0 := fun i hi ↦ by
    have hnot : Sum.inr i ∉ S₀ := fun h ↦ hi (hJ_inr i h)
    exact le_antisymm (not_lt.mp (by simpa [S₀] using hnot)) (hz₀.nonneg i)
  let u₀ : ι → ℝ := fun i ↦ if i ∈ J then z₀ i else w₀ i
  have hmul : (complementarySubmatrix M J) *ᵥ u₀ = q := by
    rw [complementarySubmatrix_mulVec_ite M J hw₀_J hz₀_J]
    ext i
    simp [w₀]
  have hu₀_eq : u₀ = basicSolVec M q J := by
    have h := congrArg ((complementarySubmatrix M J)⁻¹ *ᵥ ·) hmul
    rwa [mulVec_mulVec, nonsing_inv_mul _ hdet.isUnit, one_mulVec] at h
  have hu₀_nn : ∀ i, 0 ≤ basicSolVec M q J i := fun i ↦ by
    rw [← hu₀_eq]
    by_cases hi : i ∈ J
    · simp only [u₀, hi, ite_true]
      exact hz₀.nonneg i
    · simp only [u₀, hi, ite_false]
      exact hz₀.map_nonneg i
  have hz₀_eq : z₀ = basicPairZ M q J := by
    ext i
    by_cases hi : i ∈ J
    · simp only [basicPairZ_apply, hi, ite_true, ← hu₀_eq, u₀]
    · simp [basicPairZ_apply, hi, hz₀_J i hi]
  exact ⟨J, hdet, hz₀_eq ▸ hz₀, hu₀_nn⟩

/-- **Solvability of feasible row-sufficient LCPs**: if `M` is row sufficient and `LCP(M, q)` is
feasible, then `LCP(M, q)` admits a solution. -/
theorem exists_isLCPSolution_of_feasible_of_isRowSufficient {M : Matrix ι ι ℝ}
    (hM : M.IsRowSufficient) {q : ι → ℝ}
    (hfeas : ∃ z : ι → ℝ, (∀ i, 0 ≤ z i) ∧ ∀ i, 0 ≤ (M *ᵥ z + q) i) :
    ∃ z : ι → ℝ, IsLCPSolution M q z := by
  classical
  let H : Matrix ι ι ℝ := M + Mᵀ
  have hH_symm : H.IsSymm := by
    ext i j
    simp [H, add_comm]
  let A : Matrix (ι ⊕ ι) ι ℝ := Matrix.of (Sum.elim (-(1 : Matrix ι ι ℝ)) (-M))
  let b : ι ⊕ ι → ℝ := Sum.elim (0 : ι → ℝ) q
  have hfeas_iff : ∀ z : ι → ℝ,
      Optimization.IsQPFeasible A b z ↔ (∀ i, 0 ≤ z i) ∧ ∀ i, 0 ≤ (M *ᵥ z + q) i := by
    intro z
    rw [Optimization.isQPFeasible_iff]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have hi := h (Sum.inl i)
        have hAz : (A *ᵥ z) (Sum.inl i) = -z i := by
          change ((-(1 : Matrix ι ι ℝ)) *ᵥ z) i = -z i
          rw [neg_mulVec, one_mulVec, Pi.neg_apply]
        rw [hAz] at hi
        change -z i ≤ 0 at hi
        linarith
      · have hi := h (Sum.inr i)
        have hAz : (A *ᵥ z) (Sum.inr i) = -(M *ᵥ z) i := by
          change ((-M) *ᵥ z) i = -(M *ᵥ z) i
          rw [neg_mulVec, Pi.neg_apply]
        rw [hAz] at hi
        change -(M *ᵥ z) i ≤ q i at hi
        simp only [Pi.add_apply]
        linarith
    · rintro ⟨hz, hw⟩ (i | i)
      · have hAz : (A *ᵥ z) (Sum.inl i) = -z i := by
          change ((-(1 : Matrix ι ι ℝ)) *ᵥ z) i = -z i
          rw [neg_mulVec, one_mulVec, Pi.neg_apply]
        rw [hAz]
        change -z i ≤ 0
        linarith [hz i]
      · have hAz : (A *ᵥ z) (Sum.inr i) = -(M *ᵥ z) i := by
          change ((-M) *ᵥ z) i = -(M *ᵥ z) i
          rw [neg_mulVec, Pi.neg_apply]
        rw [hAz]
        change -(M *ᵥ z) i ≤ q i
        have hi := hw i
        simp only [Pi.add_apply] at hi
        linarith
  have hobj_eq : ∀ z : ι → ℝ, Optimization.qpObj H q z = z ⬝ᵥ (M *ᵥ z + q) := fun z ↦ by
    rw [Optimization.qpObj_def]
    have hquad : z ⬝ᵥ (H *ᵥ z) = 2 * (z ⬝ᵥ (M *ᵥ z)) := by
      rw [add_mulVec, dotProduct_add]
      have htr : z ⬝ᵥ (Mᵀ *ᵥ z) = z ⬝ᵥ (M *ᵥ z) := by
        rw [mulVec_transpose, dotProduct_mulVec, dotProduct_comm]
      rw [htr]
      ring
    rw [hquad, dotProduct_add, dotProduct_comm q z]
    ring
  have hfeas_qp : ∃ p₀ : ι → ℝ, Optimization.IsQPFeasible A b p₀ := by
    obtain ⟨z₀, hz₀⟩ := hfeas
    exact ⟨z₀, (hfeas_iff z₀).mpr hz₀⟩
  have hbdd : BddBelow (Optimization.qpObj H q '' Optimization.qpFeasibleSet A b) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hz_nn, hw_nn⟩ := (hfeas_iff z).mp hz
    rw [hobj_eq z]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hz_nn i) (hw_nn i)
  obtain ⟨zStar, hzStar_opt⟩ :=
    Optimization.exists_isQPPrimalOpt_of_bddBelow H q A b hfeas_qp hbdd
  obtain ⟨lam, hkkt⟩ := Optimization.exists_isQPKKT_of_isQPPrimalOpt hH_symm hzStar_opt
  obtain ⟨hzStar_nn, hwStar_nn⟩ := (hfeas_iff zStar).mp hkkt.feasible
  let wStar : ι → ℝ := M *ᵥ zStar + q
  let u : ι → ℝ := fun i ↦ lam (Sum.inl i)
  let v : ι → ℝ := fun i ↦ lam (Sum.inr i)
  have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ hkkt.lam_nonneg (Sum.inl i)
  have hv_nn : ∀ i, 0 ≤ v i := fun i ↦ hkkt.lam_nonneg (Sum.inr i)
  have hu_comp : ∀ i, u i * zStar i = 0 := fun i ↦ by
    have hcomp := hkkt.comp_slack (Sum.inl i)
    have hAz : (A *ᵥ zStar) (Sum.inl i) = -zStar i := by
      change ((-(1 : Matrix ι ι ℝ)) *ᵥ zStar) i = -zStar i
      rw [neg_mulVec, one_mulVec, Pi.neg_apply]
    have hbi : b (Sum.inl i) = 0 := rfl
    rw [hAz, hbi, sub_zero, mul_neg, neg_eq_zero] at hcomp
    exact hcomp
  have hv_comp : ∀ i, v i * wStar i = 0 := fun i ↦ by
    have hcomp := hkkt.comp_slack (Sum.inr i)
    have hAz : (A *ᵥ zStar) (Sum.inr i) = -(M *ᵥ zStar) i := by
      change ((-M) *ᵥ zStar) i = -(M *ᵥ zStar) i
      rw [neg_mulVec, Pi.neg_apply]
    have hbi : b (Sum.inr i) = q i := rfl
    rw [hAz, hbi] at hcomp
    have hsub : -(M *ᵥ zStar) i - q i = -wStar i := by
      simp only [wStar, Pi.add_apply]
      ring
    rw [hsub, mul_neg, neg_eq_zero] at hcomp
    exact hcomp
  have hAT : Aᵀ *ᵥ lam = -u - Mᵀ *ᵥ v := by
    ext j
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Pi.sub_apply, Pi.neg_apply]
    have h1 : ∑ i : ι, Aᵀ j (Sum.inl i) * lam (Sum.inl i) = -u j := by
      have heq : ∀ i : ι, Aᵀ j (Sum.inl i) * lam (Sum.inl i) =
          -(if i = j then u j else 0) := fun i ↦ by
        change (-(1 : Matrix ι ι ℝ) i j) * u i = _
        by_cases hij : i = j
        · subst hij
          simp
        · simp [hij]
      simp_rw [heq, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have h2 : ∑ i : ι, Aᵀ j (Sum.inr i) * lam (Sum.inr i) = -(∑ i : ι, Mᵀ j i * v i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (-M i j) * v i = -(M i j * v i)
      ring
    rw [h1, h2, ← sub_eq_add_neg]
  have hstat := hkkt.stationarity
  rw [hAT] at hstat
  have hMtx : Mᵀ *ᵥ (zStar - v) = u - wStar := by
    rw [mulVec_sub]
    ext i
    have hi := congrFun hstat i
    simp only [H, add_mulVec, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hi
    simp only [wStar, Pi.sub_apply, Pi.add_apply]
    linarith
  let x : ι → ℝ := zStar - v
  have hx_le : ∀ i : ι, x i * (Mᵀ *ᵥ x) i ≤ 0 := fun i ↦ by
    rw [hMtx]
    simp only [Pi.sub_apply]
    have hid : x i * (u i - wStar i) = -(zStar i * wStar i + v i * u i) := by
      dsimp [x]
      have h1 := hu_comp i
      have h2 := hv_comp i
      linear_combination h1 + h2
    rw [hid, neg_nonpos]
    exact add_nonneg (mul_nonneg (hzStar_nn i) (hwStar_nn i)) (mul_nonneg (hv_nn i) (hu_nn i))
  have hx_zero : ∀ i : ι, x i * (Mᵀ *ᵥ x) i = 0 :=
    (isRowSufficient_iff.mp hM) x hx_le
  refine ⟨zStar, isLCPSolution_iff.mpr ⟨hzStar_nn, hwStar_nn, fun i ↦ ?_⟩⟩
  have hi0 := hx_zero i
  rw [hMtx] at hi0
  simp only [Pi.sub_apply] at hi0
  have hid : x i * (u i - wStar i) = -(zStar i * wStar i + v i * u i) := by
    dsimp [x]
    have h1 := hu_comp i
    have h2 := hv_comp i
    linear_combination h1 + h2
  rw [hid, neg_eq_zero] at hi0
  have h1 : 0 ≤ zStar i * wStar i := mul_nonneg (hzStar_nn i) (hwStar_nn i)
  have h2 : 0 ≤ v i * u i := mul_nonneg (hv_nn i) (hu_nn i)
  change zStar i * wStar i = 0
  linarith

/-- **Existence of a nonsingular complementary basic solution for feasible sufficient LCPs**:
if `M` is sufficient and `LCP(M, q)` is feasible, then `LCP(M, q)` admits a nonsingular
complementary basic solution `basicPairZ M q J`. -/
theorem exists_nonsingular_basic_isLCPSolution_of_feasible_of_isSufficient [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSufficient) {q : ι → ℝ}
    (hfeas : ∃ z : ι → ℝ, (∀ i, 0 ≤ z i) ∧ ∀ i, 0 ≤ (M *ᵥ z + q) i) :
    ∃ J : Finset ι, (complementarySubmatrix M J).det ≠ 0 ∧
      IsLCPSolution M q (basicPairZ M q J) := by
  obtain ⟨z, hz⟩ := exists_isLCPSolution_of_feasible_of_isRowSufficient hM.rowSufficient hfeas
  obtain ⟨J, hdet, hsol, _⟩ :=
    exists_nonsingular_basic_isLCPSolution_of_isColSufficient hM.colSufficient ⟨z, hz⟩
  exact ⟨J, hdet, hsol⟩

end MinimalSupportAndBasisExtension

/-! ### Concrete `Fin 2` Witnesses -/

section Witnesses

/-- Degenerate minimal-support reduction and basis-extension witness on `Fin 2`: for the monotone
(hence sufficient) matrix `M = ![![1, 0], ![0, 0]]` and `q = ![-1, 0]`, `z = ![1, 5]` solves
`LCP(M, q)` with linearly dependent positive-support columns `{inr 0, inr 1}` (and `M.det = 0`),
while reducing to `z* = ![1, 0]` yields linearly independent columns `{inr 0}` extending
to the nonsingular complementary basis `J = {0}` with `(complementarySubmatrix M {0}).det = -1`
and `basicPairZ M q {0} = ![1, 0]`. -/
theorem exists_degenerate_minimal_support_extension_witness_fin_two :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (q z zStar : Fin 2 → ℝ),
      M.IsSufficient ∧ M.det = 0 ∧
      IsLCPSolution M q z ∧
      posSupportPair (M *ᵥ z + q) z = {Sum.inr 0, Sum.inr 1} ∧
      (¬ LinearIndependent ℝ fun k : ↥(posSupportPair (M *ᵥ z + q) z) ↦
        (lcpBasisMatrix M).col k.1) ∧
      IsLCPSolution M q zStar ∧
      posSupportPair (M *ᵥ zStar + q) zStar = {Sum.inr 0} ∧
      (LinearIndependent ℝ fun k : ↥(posSupportPair (M *ᵥ zStar + q) zStar) ↦
        (lcpBasisMatrix M).col k.1) ∧
      (complementarySubmatrix M {0}).det = -1 ∧
      basicPairZ M q {0} = zStar ∧
      IsLCPSolution M q (basicPairZ M q {0}) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
  let q : Fin 2 → ℝ := ![-1, 0]
  let z : Fin 2 → ℝ := ![1, 5]
  let zStar : Fin 2 → ℝ := ![1, 0]
  have hmon : IsMonotoneMatrix M := fun x ↦ by
    rw [show x ⬝ᵥ (M *ᵥ x) = x 0 ^ 2 by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, M, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring]
    exact sq_nonneg (x 0)
  have hdetM : M.det = 0 := by
    rw [Matrix.det_fin_two]
    norm_num [M]
  have hMz : M *ᵥ z + q = 0 := by
    ext i
    fin_cases i <;> simp [M, q, z]
  have hz : IsLCPSolution M q z := isLCPSolution_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [z],
     fun i ↦ by rw [hMz]; norm_num,
     fun i ↦ by rw [hMz]; simp⟩
  have hS : posSupportPair (M *ᵥ z + q) z = {Sum.inr 0, Sum.inr 1} := by
    rw [hMz]
    ext (i | i)
    · simp
    · fin_cases i <;> simp [z]
  have hdep : ¬ LinearIndependent ℝ fun k : ↥(posSupportPair (M *ᵥ z + q) z) ↦
      (lcpBasisMatrix M).col k.1 := by
    intro hli
    have hcol1 : (lcpBasisMatrix M).col (Sum.inr (1 : Fin 2)) = 0 := by
      ext r
      fin_cases r <;> simp [M]
    have hmem1 : Sum.inr (1 : Fin 2) ∈ posSupportPair (M *ᵥ z + q) z := by
      rw [hS]
      simp
    have hzero := hli.ne_zero ⟨Sum.inr 1, hmem1⟩
    exact hzero hcol1
  have hMzStar : M *ᵥ zStar + q = 0 := by
    ext i
    fin_cases i <;> simp [M, q, zStar]
  have hzStar : IsLCPSolution M q zStar := isLCPSolution_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [zStar],
     fun i ↦ by rw [hMzStar]; norm_num,
     fun i ↦ by rw [hMzStar]; simp⟩
  have hSStar : posSupportPair (M *ᵥ zStar + q) zStar = {Sum.inr 0} := by
    rw [hMzStar]
    ext (i | i)
    · simp
    · fin_cases i <;> simp [zStar]
  have hindep : LinearIndependent ℝ fun k : ↥(posSupportPair (M *ᵥ zStar + q) zStar) ↦
      (lcpBasisMatrix M).col k.1 := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    let k₀ : ↥(posSupportPair (M *ᵥ zStar + q) zStar) := ⟨Sum.inr 0, by simp [hSStar]⟩
    have hk_eq : k = k₀ := Subtype.ext (Finset.mem_singleton.mp (hSStar ▸ k.2))
    subst hk_eq
    have huniv : (Finset.univ : Finset ↥(posSupportPair (M *ᵥ zStar + q) zStar)) = {k₀} := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext (Finset.mem_singleton.mp (hSStar ▸ j.2))
    rw [huniv, Finset.sum_singleton] at hg
    have h0 := congrFun hg 0
    simp only [k₀, Pi.smul_apply, smul_eq_mul, lcpBasisMatrix_col_inr, Pi.neg_apply, col_apply,
      M, Matrix.of_apply, Matrix.cons_val_zero, Pi.zero_apply] at h0
    linarith
  have hdet0 : (complementarySubmatrix M {0}).det = -1 := by
    rw [det_complementarySubmatrix]
    simp [M]
  have hbasic : basicPairZ M q {0} = zStar := by
    let u : Fin 2 → ℝ := ![1, 0]
    have hmul : (complementarySubmatrix M {0}) *ᵥ u = q := by
      ext i
      fin_cases i <;>
        simp [complementarySubmatrix_apply, M, q, u, mulVec, dotProduct, Fin.sum_univ_two]
    have hu_eq : u = basicSolVec M q {0} := by
      have h := congrArg ((complementarySubmatrix M {0})⁻¹ *ᵥ ·) hmul
      have hne : (complementarySubmatrix M {0}).det ≠ 0 := by rw [hdet0]; norm_num
      rwa [mulVec_mulVec, nonsing_inv_mul _ hne.isUnit, one_mulVec] at h
    have hu0 : basicSolVec M q {0} = u := hu_eq.symm
    ext i
    fin_cases i
    · simp only [basicPairZ_apply, hu0, Finset.mem_singleton, u, zStar]
      rfl
    · simp [basicPairZ_apply, zStar]
  exact ⟨M, q, z, zStar, hmon.isSufficient, hdetM, hz, hS, hdep, hzStar, hSStar, hindep, hdet0,
    hbasic, hbasic ▸ hzStar⟩

/-- Sharpness witness on `Fin 2`: `M = ![![1, 0], ![1, 0]]` is column sufficient (not row
sufficient) and `LCP(M, ![0, -1])` is feasible at `![1, 0]`, yet has empty solution set. -/
theorem exists_feasible_unsolvable_isColSufficient_fin_two :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (q z : Fin 2 → ℝ),
      M.IsColSufficient ∧ ¬ M.IsRowSufficient ∧
      (∀ i, 0 ≤ z i) ∧ (∀ i, 0 ≤ (M *ᵥ z + q) i) ∧
      ¬ ∃ zStar : Fin 2 → ℝ, IsLCPSolution M q zStar := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![1, 0]]
  let q : Fin 2 → ℝ := ![0, -1]
  let z : Fin 2 → ℝ := ![1, 0]
  have hcol : M.IsColSufficient := by
    intro x hx i
    have h0 := hx 0
    simp only [mulVec, dotProduct, Fin.sum_univ_two, M, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      zero_mul, add_zero, one_mul] at h0
    have hx0 : x 0 = 0 := mul_self_eq_zero.mp (le_antisymm h0 (mul_self_nonneg (x 0)))
    fin_cases i <;> simp [M, mulVec, dotProduct, Fin.sum_univ_two, hx0]
  have hnotrow : ¬ M.IsRowSufficient := by
    rw [Matrix.isRowSufficient_iff, Matrix.isColSufficient_iff]
    intro h
    have h0 := h ![1, -2] (fun i ↦ by
      fin_cases i <;> simp [M, mulVec, dotProduct, Fin.sum_univ_two]) 0
    simp [M, mulVec, dotProduct, Fin.sum_univ_two] at h0
    norm_num at h0
  have hz_nn : ∀ i : Fin 2, 0 ≤ z i := fun i ↦ by fin_cases i <;> norm_num [z]
  have hw_nn : ∀ i : Fin 2, 0 ≤ (M *ᵥ z + q) i := fun i ↦ by
    fin_cases i <;> norm_num [M, q, z, mulVec, dotProduct, Fin.sum_univ_two]
  have hno : ¬ ∃ zStar : Fin 2 → ℝ, IsLCPSolution M q zStar := by
    rintro ⟨zStar, hzStar⟩
    have h1 := hzStar.map_nonneg 1
    simp only [M, q, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one,
      Pi.add_apply, one_mul, zero_mul, add_zero] at h1
    have h0 := hzStar.mul_eq_zero 0
    simp only [M, q, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.add_apply, one_mul, zero_mul, add_zero] at h0
    have hz0 : zStar 0 = 0 := mul_self_eq_zero.mp h0
    linarith
  exact ⟨M, q, z, hcol, hnotrow, hz_nn, hw_nn, hno⟩

end Witnesses

end Complementarity
