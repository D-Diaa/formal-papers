module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Multi-Index Sets and Dimensionally Decomposed Polynomial Subspaces

This module develops the multi-index combinatorics and graded polynomial subspaces underlying
generalized polynomial chaos expansion (GPCE) and dimensionally decomposed GPCE (DD-GPCE):

1. **Total-degree multi-index sets `PaperLib.Finsupp.totalDegFinset`**: for any finite coordinate
   index type `ι` of cardinality `N`, the set `{α : ι →₀ ℕ | α.degree ≤ m}` with exact
   cardinality formula `∑ l ≤ m, choose (N + l - 1) l = choose (N + m) m`.
2. **Dimensionally decomposed multi-index sets `PaperLib.Finsupp.ddMultiIndexFinset`**: the pruned
   subset `{α : ι →₀ ℕ | α.degree ≤ m ∧ α.support.card ≤ S}` retaining interactions of order at
   most `S`, inclusion and saturation when `card ι ≤ S` or `m ≤ S`, exact cardinality formula
   `1 + ∑ s ∈ Icc 1 S, choose N s * choose m s`, univariate (`N * m + 1`) and bivariate
   specializations, and Chu–Vandermonde identity.
3. **Canonical graded lexicographic enumeration `PaperLib.Finsupp.gradedEnum`**: a bijection
   `Fin s.card ≃ s` ordering any finite multi-index set `s` monotonically by total degree with `0`
   at index `0`.
4. **Polynomial spans `PaperLib.MvPolynomial.totalDegSubmodule` and
   `PaperLib.MvPolynomial.ddSubmodule`**: the submodules of `MvPolynomial ι ℝ` spanned by
   total-degree and dimensionally decomposed monomials, monotonicity, saturation, and exhaustion
   of `MvPolynomial ι ℝ`.

## Main definitions

* `PaperLib.Finsupp.totalDegFinset`, `PaperLib.Finsupp.ddMultiIndexFinset`,
  `PaperLib.Finsupp.gradedKey`, `PaperLib.Finsupp.gradedLe`, `PaperLib.Finsupp.gradedList`,
  `PaperLib.Finsupp.gradedEnum`.
* `PaperLib.MvPolynomial.totalDegSubmodule`, `PaperLib.MvPolynomial.ddSubmodule`.

## Main results

* `PaperLib.Finsupp.mem_totalDegFinset_iff`, `PaperLib.Finsupp.card_totalDegFinset_eq_sum`,
  `PaperLib.Finsupp.card_totalDegFinset_eq_choose`.
* `PaperLib.Finsupp.mem_ddMultiIndexFinset_iff`,
  `PaperLib.Finsupp.ddMultiIndexFinset_subset_totalDegFinset`,
  `PaperLib.Finsupp.ddMultiIndexFinset_eq_totalDegFinset_of_le`,
  `PaperLib.Finsupp.card_ddMultiIndexFinset_eq_sum`,
  `PaperLib.Finsupp.card_ddMultiIndexFinset_eq_one_add_sum`,
  `PaperLib.Finsupp.card_ddMultiIndexFinset_le_card_totalDegFinset`,
  `PaperLib.Finsupp.card_ddMultiIndexFinset_one`,
  `PaperLib.Finsupp.card_ddMultiIndexFinset_two`.
* `PaperLib.Finsupp.gradedEnum_zero`, `PaperLib.Finsupp.degree_gradedEnum_mono`,
  `PaperLib.Finsupp.gradedEnum_totalDegFinset_fin_one`.
* `PaperLib.MvPolynomial.mem_totalDegSubmodule_iff`, `PaperLib.MvPolynomial.mem_ddSubmodule_iff`,
  `PaperLib.MvPolynomial.iSup_totalDegSubmodule_eq_top`,
  `PaperLib.MvPolynomial.iSup_ddSubmodule_eq_top`,
  `PaperLib.MvPolynomial.linearIndependent_monomial_one`.

## References

* D. Xiu, *Numerical Methods for Stochastic Computations*, Princeton University Press, 2010,
  `doi:10.1515/9781400835348`.
* T. J. Sullivan, *Introduction to Uncertainty Quantification*, Texts in Applied Mathematics,
  Springer, 2015, `doi:10.1007/978-3-319-23395-6`.
* S. Janson, *Gaussian Hilbert Spaces*, Cambridge Tracts in Mathematics 129, Cambridge University
  Press, 1997, `doi:10.1017/cbo9780511526169`.
* D. Xiu and G. E. Karniadakis, *The Wiener–Askey Polynomial Chaos for Stochastic Differential
  Equations*, SIAM J. Sci. Comput. 24 (2002), 619–644, `doi:10.1137/s1064827501387826`.
* S. Rahman, *A polynomial chaos expansion in dependent random variables*, J. Math. Anal. Appl.
  464 (2018), 749–775, `doi:10.1016/j.jmaa.2018.04.032`.
* J. D. Jakeman, F. Franzelin, A. Narayan, M. Eldred, and D. Pflüger, *Polynomial chaos
  expansions for dependent random variables*, Comput. Methods Appl. Mech. Engrg. 351 (2019),
  643–666, `doi:10.1016/j.cma.2019.03.049`.
-/

public section

namespace PaperLib.Finsupp

section SupportDegree

/-- Every multi-index `α : ι →₀ ℕ` has at most `α.degree` nonzero coordinates. -/
theorem card_support_le_degree {ι : Type*} (α : ι →₀ ℕ) : α.support.card ≤ α.degree := by
  rw [_root_.Finsupp.degree_apply, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun i hi ↦ Nat.pos_of_ne_zero (_root_.Finsupp.mem_support_iff.mp hi)

end SupportDegree

section TotalDegreeAndDD

/-- The finite set of all `ι`-indexed multi-indices of total degree at most `m`. -/
@[expose]
def totalDegFinset (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) : Finset (ι →₀ ℕ) :=
  (Finset.range (m + 1)).biUnion fun l ↦ (Finset.univ : Finset ι).finsuppAntidiag l

/-- Definitional formula for `PaperLib.Finsupp.totalDegFinset`. -/
theorem totalDegFinset_def (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) :
    totalDegFinset ι m =
      (Finset.range (m + 1)).biUnion fun l ↦ (Finset.univ : Finset ι).finsuppAntidiag l :=
  rfl

/-- The **dimensionally decomposed (DD-GPCE) multi-index set**: all `ι`-indexed multi-indices of
total degree at most `m` having at most `S` nonzero coordinates. -/
@[expose]
def ddMultiIndexFinset (ι : Type*) [Fintype ι] [DecidableEq ι] (S m : ℕ) :
    Finset (ι →₀ ℕ) :=
  (totalDegFinset ι m).filter fun α ↦ α.support.card ≤ S

/-- Definitional formula for `PaperLib.Finsupp.ddMultiIndexFinset`. -/
theorem ddMultiIndexFinset_def (ι : Type*) [Fintype ι] [DecidableEq ι] (S m : ℕ) :
    ddMultiIndexFinset ι S m =
      (totalDegFinset ι m).filter fun α ↦ α.support.card ≤ S :=
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Membership characterization for `PaperLib.Finsupp.totalDegFinset`: `α` lies in
`totalDegFinset ι m` if and only if `α.degree ≤ m`. -/
@[simp, grind =]
theorem mem_totalDegFinset_iff {m : ℕ} {α : ι →₀ ℕ} :
    α ∈ totalDegFinset ι m ↔ α.degree ≤ m := by
  simp only [totalDegFinset_def, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_finsuppAntidiag', Finset.subset_univ, and_true, Nat.lt_succ_iff]
  constructor
  · rintro ⟨l, hl, hsum⟩
    change ∑ i ∈ α.support, α i = l at hsum
    rw [_root_.Finsupp.degree_apply, hsum]
    exact hl
  · intro hα
    exact ⟨α.degree, hα, rfl⟩

/-- The zero multi-index belongs to `totalDegFinset ι m` for every `m : ℕ`. -/
theorem zero_mem_totalDegFinset (m : ℕ) : (0 : ι →₀ ℕ) ∈ totalDegFinset ι m :=
  mem_totalDegFinset_iff.mpr (by simp)

/-- `totalDegFinset ι` is monotone in the total degree bound `m`. -/
theorem totalDegFinset_mono : Monotone (totalDegFinset ι) := fun _ _ hmn _ hα ↦
  mem_totalDegFinset_iff.mpr ((mem_totalDegFinset_iff.mp hα).trans hmn)

/-- At degree `0`, `totalDegFinset ι 0` is the singleton `{0}`. -/
@[simp]
theorem totalDegFinset_zero : totalDegFinset ι 0 = {0} := by
  ext α
  simp [mem_totalDegFinset_iff, _root_.Finsupp.degree_eq_zero_iff]

private lemma sum_range_add_sub_one_choose (N m : ℕ) :
    ∑ l ∈ Finset.range (m + 1), (N + l - 1).choose l = (N + m).choose m := by
  cases N with
  | zero =>
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, zero_add]
      have h0 : (0 + (k + 1) - 1).choose (k + 1) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      rw [h0, add_zero, zero_add]
      exact (Nat.choose_self k).trans (Nat.choose_self (k + 1)).symm
  | succ n =>
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hsimp : n + 1 + (k + 1) - 1 = n + 1 + k := by omega
      have hrec : (n + 1 + k).choose k + (n + 1 + k).choose (k + 1) =
          (n + 1 + k + 1).choose (k + 1) := by
        simpa [add_comm] using (Nat.choose_succ_succ (n + 1 + k) k).symm
      rw [hsimp]
      omega

/-- Exact level-sum cardinality formula for `PaperLib.Finsupp.totalDegFinset`:
`(totalDegFinset ι m).card = ∑ l ≤ m, (card ι + l - 1).choose l`. -/
theorem card_totalDegFinset_eq_sum (m : ℕ) :
    (totalDegFinset ι m).card =
      ∑ l ∈ Finset.range (m + 1), (Fintype.card ι + l - 1).choose l := by
  rw [totalDegFinset_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ]
  · intro l₁ _ l₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro α h1 h2
    rw [Finset.mem_finsuppAntidiag'] at h1 h2
    exact hne (h1.1.symm.trans h2.1)

/-- Closed-form binomial cardinality of `PaperLib.Finsupp.totalDegFinset`:
`(totalDegFinset ι m).card = (Fintype.card ι + m).choose m`. -/
theorem card_totalDegFinset_eq_choose (m : ℕ) :
    (totalDegFinset ι m).card = (Fintype.card ι + m).choose m :=
  (card_totalDegFinset_eq_sum m).trans (sum_range_add_sub_one_choose (Fintype.card ι) m)

/-- Specialization of `card_totalDegFinset_eq_choose` to `Fin N`. -/
theorem card_totalDegFinset_fin (N m : ℕ) :
    (totalDegFinset (Fin N) m).card = (N + m).choose m := by
  rw [card_totalDegFinset_eq_choose, Fintype.card_fin]

/-- Membership characterization for `PaperLib.Finsupp.ddMultiIndexFinset`: `α` lies in
`ddMultiIndexFinset ι S m` iff `α.degree ≤ m` and `α.support.card ≤ S`. -/
@[grind =]
theorem mem_ddMultiIndexFinset_iff {S m : ℕ} {α : ι →₀ ℕ} :
    α ∈ ddMultiIndexFinset ι S m ↔ α.degree ≤ m ∧ α.support.card ≤ S := by
  simp [ddMultiIndexFinset_def]

/-- The zero multi-index belongs to `ddMultiIndexFinset ι S m` for all `S, m : ℕ`. -/
theorem zero_mem_ddMultiIndexFinset (S m : ℕ) : (0 : ι →₀ ℕ) ∈ ddMultiIndexFinset ι S m :=
  mem_ddMultiIndexFinset_iff.mpr (by simp)

/-- Every DD-GPCE multi-index set is contained in the full total-degree multi-index set. -/
theorem ddMultiIndexFinset_subset_totalDegFinset (S m : ℕ) :
    ddMultiIndexFinset ι S m ⊆ totalDegFinset ι m :=
  Finset.filter_subset _ _

/-- `ddMultiIndexFinset ι S m` is monotone in the interaction truncation parameter `S`. -/
theorem ddMultiIndexFinset_mono_left {S₁ S₂ : ℕ} (hS : S₁ ≤ S₂) (m : ℕ) :
    ddMultiIndexFinset ι S₁ m ⊆ ddMultiIndexFinset ι S₂ m := fun _ hα ↦ by
  rw [mem_ddMultiIndexFinset_iff] at hα ⊢
  exact ⟨hα.1, hα.2.trans hS⟩

/-- `ddMultiIndexFinset ι S m` is monotone in the polynomial degree bound `m`. -/
theorem ddMultiIndexFinset_mono_right (S : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    ddMultiIndexFinset ι S m₁ ⊆ ddMultiIndexFinset ι S m₂ := fun _ hα ↦ by
  rw [mem_ddMultiIndexFinset_iff] at hα ⊢
  exact ⟨hα.1.trans hm, hα.2⟩

/-- At interaction order `S = 0`, `ddMultiIndexFinset ι 0 m` is `{0}`. -/
@[simp]
theorem ddMultiIndexFinset_zero_left (m : ℕ) : ddMultiIndexFinset ι 0 m = {0} := by
  ext α
  simp only [mem_ddMultiIndexFinset_iff, Finset.mem_singleton, Nat.le_zero,
    Finset.card_eq_zero, _root_.Finsupp.support_eq_empty]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simp [h], h⟩⟩

/-- When `Fintype.card ι ≤ S`, `ddMultiIndexFinset ι S m` coincides with `totalDegFinset ι m`. -/
theorem ddMultiIndexFinset_eq_totalDegFinset_of_card_le {S : ℕ} (hS : Fintype.card ι ≤ S)
    (m : ℕ) : ddMultiIndexFinset ι S m = totalDegFinset ι m := by
  ext α
  simp only [mem_ddMultiIndexFinset_iff, mem_totalDegFinset_iff, and_iff_left_iff_imp]
  intro _
  exact (Finset.card_le_univ α.support).trans (by simpa using hS)

/-- When `m ≤ S`, `ddMultiIndexFinset ι S m` coincides with `totalDegFinset ι m`. -/
theorem ddMultiIndexFinset_eq_totalDegFinset_of_le {S m : ℕ} (hmS : m ≤ S) :
    ddMultiIndexFinset ι S m = totalDegFinset ι m := by
  ext α
  simp only [mem_ddMultiIndexFinset_iff, mem_totalDegFinset_iff, and_iff_left_iff_imp]
  intro hdeg
  exact (card_support_le_degree α).trans (hdeg.trans hmS)

private lemma card_filter_support_eq (U : Finset ι) (m : ℕ) :
    ((totalDegFinset ι m).filter fun α ↦ α.support = U).card = m.choose U.card := by
  by_cases hmU : m < U.card
  · rw [Nat.choose_eq_zero_of_lt hmU, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro α hα hsupp
    have h1 := mem_totalDegFinset_iff.mp hα
    have h2 := card_support_le_degree α
    rw [hsupp] at h2
    omega
  · have hUm : U.card ≤ m := Nat.le_of_not_gt hmU
    let offset : ι →₀ ℕ := ∑ i ∈ U, _root_.Finsupp.single i 1
    have hoffset_apply (i : ι) : offset i = if i ∈ U then 1 else 0 := by
      dsimp only [offset]
      change (_root_.Finsupp.applyAddHom i) (∑ x ∈ U, _root_.Finsupp.single x 1) =
        if i ∈ U then 1 else 0
      rw [map_sum]
      simp [_root_.Finsupp.single_apply]
    have hoffset_deg : offset.degree = U.card := by
      dsimp only [offset]
      rw [_root_.Finsupp.degree_eq_weight_one, map_sum]
      simp [← _root_.Finsupp.degree_eq_weight_one]
    have hbij : ((totalDegFinset ι m).filter fun α ↦ α.support = U).card =
        (totalDegFinset U (m - U.card)).card := by
      refine Finset.card_bij
        (fun α _ ↦ (α - offset).subtypeDomain (· ∈ U)) ?_ ?_ ?_
      · intro α hα
        rw [Finset.mem_filter, mem_totalDegFinset_iff] at hα
        rw [mem_totalDegFinset_iff]
        have hle : offset ≤ α := fun i ↦ by
          rw [hoffset_apply]
          split_ifs with hi
          · exact Nat.pos_of_ne_zero (_root_.Finsupp.mem_support_iff.mp (hα.2 ▸ hi))
          · exact Nat.zero_le _
        have hsupp_sub : (α - offset).support ⊆ U := by
          intro i hi
          rw [_root_.Finsupp.mem_support_iff, _root_.Finsupp.tsub_apply] at hi
          by_contra hiU
          have hα0 : α i = 0 := _root_.Finsupp.notMem_support_iff.mp (hα.2 ▸ hiU)
          simp [hα0] at hi
        have hdeg_sub : ((α - offset).subtypeDomain (· ∈ U)).degree = (α - offset).degree := by
          rw [_root_.Finsupp.degree_apply, _root_.Finsupp.degree_apply]
          have hsub_supp : ((α - offset).subtypeDomain (· ∈ U)).support =
              (α - offset).support.subtype (· ∈ U) := by
            ext ⟨i, hi⟩
            simp [_root_.Finsupp.mem_support_iff]
          rw [hsub_supp]
          refine Finset.sum_bij (fun x _ ↦ x.1) (fun x hx ↦ Finset.mem_subtype.mp hx)
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun y hy ↦ ⟨⟨y, hsupp_sub hy⟩, Finset.mem_subtype.mpr hy, rfl⟩)
            (fun _ _ ↦ rfl)
        have hdeg_sum : (α - offset).degree + offset.degree = α.degree := by
          have hadd : ((α - offset) + offset).degree = (α - offset).degree + offset.degree := by
            simp only [_root_.Finsupp.degree_eq_weight_one, map_add]
          rw [← hadd, tsub_add_cancel_of_le hle]
        rw [hdeg_sub]
        omega
      · intro α₁ h₁ α₂ h₂ heq
        rw [Finset.mem_filter] at h₁ h₂
        have hle₁ : offset ≤ α₁ := fun i ↦ by
          rw [hoffset_apply]
          split_ifs with hi
          · exact Nat.pos_of_ne_zero (_root_.Finsupp.mem_support_iff.mp (h₁.2 ▸ hi))
          · exact Nat.zero_le _
        have hle₂ : offset ≤ α₂ := fun i ↦ by
          rw [hoffset_apply]
          split_ifs with hi
          · exact Nat.pos_of_ne_zero (_root_.Finsupp.mem_support_iff.mp (h₂.2 ▸ hi))
          · exact Nat.zero_le _
        have hdiff : α₁ - offset = α₂ - offset := by
          ext i
          by_cases hiU : i ∈ U
          · have h12 := congrFun (congrArg DFunLike.coe heq) ⟨i, hiU⟩
            simpa only [_root_.Finsupp.subtypeDomain_apply] using h12
          · have ha1 : α₁ i = 0 := _root_.Finsupp.notMem_support_iff.mp (h₁.2 ▸ hiU)
            have ha2 : α₂ i = 0 := _root_.Finsupp.notMem_support_iff.mp (h₂.2 ▸ hiU)
            simp [ha1, ha2]
        calc
          α₁ = (α₁ - offset) + offset := (tsub_add_cancel_of_le hle₁).symm
          _ = (α₂ - offset) + offset := by rw [hdiff]
          _ = α₂ := tsub_add_cancel_of_le hle₂
      · intro β hβ
        rw [mem_totalDegFinset_iff] at hβ
        refine ⟨β.extendDomain + offset, ?_, ?_⟩
        · rw [Finset.mem_filter, mem_totalDegFinset_iff]
          have hsupp : (β.extendDomain + offset).support = U := by
            ext i
            rw [_root_.Finsupp.mem_support_iff, _root_.Finsupp.add_apply, hoffset_apply,
              _root_.Finsupp.extendDomain_apply]
            by_cases hi : i ∈ U
            · simp [hi]
            · simp [hi]
          have hdeg_ext : β.extendDomain.degree = β.degree := by
            rw [_root_.Finsupp.extendDomain_eq_embDomain_subtype, _root_.Finsupp.degree_apply,
              _root_.Finsupp.degree_apply, _root_.Finsupp.support_embDomain, Finset.sum_map]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            exact _root_.Finsupp.embDomain_apply_self _ β x
          have hdeg : (β.extendDomain + offset).degree = β.degree + U.card := by
            simp only [_root_.Finsupp.degree_eq_weight_one, map_add]
            rw [← _root_.Finsupp.degree_eq_weight_one, ← _root_.Finsupp.degree_eq_weight_one,
              hdeg_ext, hoffset_deg]
          refine ⟨by omega, hsupp⟩
        · rw [add_tsub_cancel_right, _root_.Finsupp.subtypeDomain_extendDomain]
    rw [hbij, card_totalDegFinset_eq_choose, Fintype.card_coe]
    have hadd : U.card + (m - U.card) = m := Nat.add_sub_cancel' hUm
    rw [hadd, Nat.choose_symm hUm]

/-- Exact binomial cardinality formula for `PaperLib.Finsupp.ddMultiIndexFinset`:
`(ddMultiIndexFinset ι S m).card = ∑ s ∈ Finset.range (S + 1), (card ι).choose s * m.choose s`.
-/
theorem card_ddMultiIndexFinset_eq_sum (S m : ℕ) :
    (ddMultiIndexFinset ι S m).card =
      ∑ s ∈ Finset.range (S + 1), (Fintype.card ι).choose s * m.choose s := by
  have hpart : ddMultiIndexFinset ι S m =
      (Finset.range (S + 1)).biUnion fun s ↦
        ((Finset.univ : Finset ι).powersetCard s).biUnion fun U ↦
          (totalDegFinset ι m).filter fun α ↦ α.support = U := by
    ext α
    simp only [mem_ddMultiIndexFinset_iff, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_filter,
      mem_totalDegFinset_iff, Nat.lt_succ_iff]
    constructor
    · rintro ⟨hdeg, hcard⟩
      exact ⟨α.support.card, hcard, α.support, rfl, hdeg, rfl⟩
    · rintro ⟨s, hs, U, rfl, hdeg, rfl⟩
      exact ⟨hdeg, hs⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.card_biUnion]
    · have hsum :
          (∑ U ∈ (Finset.univ : Finset ι).powersetCard s,
            ((totalDegFinset ι m).filter fun α ↦ α.support = U).card) =
            ∑ _U ∈ (Finset.univ : Finset ι).powersetCard s, m.choose s :=
        Finset.sum_congr rfl fun U hU ↦ by
          rw [card_filter_support_eq, (Finset.mem_powersetCard.mp hU).2]
      rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
    · intro U₁ _ U₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro α h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  · intro s₁ _ s₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro α h1 h2
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨U₁, hU1, _, hsupp1⟩
    rcases h2 with ⟨U₂, hU2, _, hsupp2⟩
    have hc : U₁.card = U₂.card := by rw [← hsupp1, hsupp2]
    exact hne (hU1.2.symm.trans (hc.trans hU2.2))

/-- Shifted cardinality formula matching `1 + ∑ s ∈ Icc 1 S, (card ι).choose s * m.choose s`. -/
theorem card_ddMultiIndexFinset_eq_one_add_sum (S m : ℕ) :
    (ddMultiIndexFinset ι S m).card =
      1 + ∑ s ∈ Finset.Icc 1 S, (Fintype.card ι).choose s * m.choose s := by
  rw [card_ddMultiIndexFinset_eq_sum]
  have hsplit : Finset.range (S + 1) = insert 0 (Finset.Icc 1 S) := by
    ext s
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp

/-- The DD-GPCE multi-index count never exceeds the full GPCE multi-index count. -/
theorem card_ddMultiIndexFinset_le_card_totalDegFinset (S m : ℕ) :
    (ddMultiIndexFinset ι S m).card ≤ (totalDegFinset ι m).card :=
  Finset.card_le_card (ddMultiIndexFinset_subset_totalDegFinset S m)

/-- Univariate (`S = 1`) DD-GPCE basis count: `(ddMultiIndexFinset ι 1 m).card = card ι * m + 1`. -/
theorem card_ddMultiIndexFinset_one (m : ℕ) :
    (ddMultiIndexFinset ι 1 m).card = Fintype.card ι * m + 1 := by
  rw [card_ddMultiIndexFinset_eq_one_add_sum, Finset.Icc_self, Finset.sum_singleton]
  simp [add_comm]

/-- Bivariate (`S = 2`) DD-GPCE basis count:
`1 + card ι * m + (card ι).choose 2 * m.choose 2`. -/
theorem card_ddMultiIndexFinset_two (m : ℕ) :
    (ddMultiIndexFinset ι 2 m).card =
      1 + Fintype.card ι * m + (Fintype.card ι).choose 2 * m.choose 2 := by
  rw [card_ddMultiIndexFinset_eq_one_add_sum]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by norm_num)]
  simp only [Nat.choose_one_right]
  ring

/-- Chu–Vandermonde identity recovered from `ddMultiIndexFinset ι (card ι) m = totalDegFinset ι m`:
`∑ s ≤ N, N.choose s * m.choose s = (N + m).choose m`. -/
theorem sum_choose_mul_choose_eq (N m : ℕ) :
    ∑ s ∈ Finset.range (N + 1), N.choose s * m.choose s = (N + m).choose m := by
  have h := congrArg Finset.card (ddMultiIndexFinset_eq_totalDegFinset_of_card_le (ι := Fin N)
    (S := N) (by simp) m)
  rw [card_ddMultiIndexFinset_eq_sum, card_totalDegFinset_eq_choose, Fintype.card_fin] at h
  exact h

end TotalDegreeAndDD

section GradedKey

/-- Graded lexicographic comparison key `Lex (ℕ × Lex (ι →₀ ℕ))` for ordering multi-indices by
total degree first and lexicographically within each degree. -/
@[expose]
def gradedKey {ι : Type*} (α : ι →₀ ℕ) : Lex (ℕ × Lex (ι →₀ ℕ)) :=
  toLex (α.degree, toLex α)

/-- Definitional formula for `PaperLib.Finsupp.gradedKey`. -/
theorem gradedKey_def {ι : Type*} (α : ι →₀ ℕ) :
    gradedKey α = toLex (α.degree, toLex α) :=
  rfl

/-- `PaperLib.Finsupp.gradedKey` is injective. -/
theorem gradedKey_injective {ι : Type*} : Function.Injective (gradedKey (ι := ι)) := by
  intro α β h
  have h2 := congrArg (fun k ↦ ofLex (ofLex k).2) h
  simpa [gradedKey_def] using h2

end GradedKey

section GradedEnumeration

variable {ι : Type*} [LinearOrder ι]

/-- Total graded-lexicographic order `gradedLe α β` induced by `PaperLib.Finsupp.gradedKey`. -/
@[expose]
def gradedLe (α β : ι →₀ ℕ) : Prop :=
  gradedKey α ≤ gradedKey β

/-- Definitional formula for `PaperLib.Finsupp.gradedLe`. -/
theorem gradedLe_def (α β : ι →₀ ℕ) : gradedLe α β = (gradedKey α ≤ gradedKey β) :=
  rfl

/-- Decidable comparison for the graded-lexicographic order `PaperLib.Finsupp.gradedLe`. -/
instance : DecidableRel (gradedLe (ι := ι)) :=
  fun α β ↦ decidable_of_iff (gradedKey α ≤ gradedKey β) Iff.rfl

/-- Transitivity of the graded-lexicographic order `PaperLib.Finsupp.gradedLe`. -/
instance : IsTrans (ι →₀ ℕ) (gradedLe (ι := ι)) :=
  ⟨fun _ _ _ h₁ h₂ ↦ le_trans h₁ h₂⟩

/-- Antisymmetry of the graded-lexicographic order `PaperLib.Finsupp.gradedLe`. -/
instance : Std.Antisymm (gradedLe (ι := ι)) :=
  ⟨fun _ _ h₁ h₂ ↦ gradedKey_injective (le_antisymm h₁ h₂)⟩

/-- Totality of the graded-lexicographic order `PaperLib.Finsupp.gradedLe`. -/
instance : Std.Total (gradedLe (ι := ι)) :=
  ⟨fun α β ↦ le_total (gradedKey α) (gradedKey β)⟩

/-- `0` is the minimum element under `PaperLib.Finsupp.gradedLe`. -/
theorem gradedLe_zero (α : ι →₀ ℕ) : gradedLe 0 α := by
  rw [gradedLe_def, gradedKey_def, gradedKey_def]
  rcases eq_or_ne α 0 with rfl | hα
  · exact le_rfl
  · left
    have hpos : 0 < α.degree := Nat.pos_of_ne_zero fun h0 ↦
      hα ((_root_.Finsupp.degree_eq_zero_iff α).mp h0)
    simpa using hpos

/-- Total degree is monotone along `PaperLib.Finsupp.gradedLe`. -/
theorem degree_le_of_gradedLe {α β : ι →₀ ℕ} (h : gradedLe α β) : α.degree ≤ β.degree := by
  rw [gradedLe_def, gradedKey_def, gradedKey_def, Prod.Lex.toLex_le_toLex] at h
  rcases h with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- Canonical graded-lexicographic sorted list of a finite set `s : Finset (ι →₀ ℕ)`. -/
@[expose]
def gradedList (s : Finset (ι →₀ ℕ)) : List (ι →₀ ℕ) :=
  s.sort (gradedLe (ι := ι))

/-- Definitional formula for `PaperLib.Finsupp.gradedList`. -/
theorem gradedList_def (s : Finset (ι →₀ ℕ)) : gradedList s = s.sort (gradedLe (ι := ι)) :=
  rfl

/-- Length of `PaperLib.Finsupp.gradedList s` equals `s.card`. -/
@[simp]
theorem length_gradedList (s : Finset (ι →₀ ℕ)) : (gradedList s).length = s.card := by
  rw [gradedList_def, Finset.length_sort]

/-- Membership in `PaperLib.Finsupp.gradedList s` coincides with membership in `s`. -/
@[simp]
theorem mem_gradedList_iff {s : Finset (ι →₀ ℕ)} {α : ι →₀ ℕ} :
    α ∈ gradedList s ↔ α ∈ s := by
  rw [gradedList_def, Finset.mem_sort]

/-- `PaperLib.Finsupp.gradedList s` has no duplicates. -/
theorem nodup_gradedList (s : Finset (ι →₀ ℕ)) : (gradedList s).Nodup := by
  rw [gradedList_def]
  exact Finset.sort_nodup _ _

/-- Canonical graded-lexicographic enumeration `Fin s.card ≃ s` of any finite multi-index set
`s : Finset (ι →₀ ℕ)`. -/
@[expose]
def gradedEnum (s : Finset (ι →₀ ℕ)) : Fin s.card ≃ s where
  toFun i :=
    ⟨(gradedList s)[i.1]'(by rw [length_gradedList]; exact i.2),
      mem_gradedList_iff.mp (List.getElem_mem _)⟩
  invFun α :=
    ⟨(gradedList s).idxOf α.1, by
      rw [← length_gradedList s]
      exact List.idxOf_lt_length_of_mem (mem_gradedList_iff.mpr α.2)⟩
  left_inv i := by
    ext
    have hlt : (gradedList s).idxOf (gradedList s)[i.1] < (gradedList s).length :=
      List.idxOf_lt_length_of_mem (List.getElem_mem _)
    exact (nodup_gradedList s).getElem_inj_iff.mp
      (List.getElem_idxOf (xs := gradedList s) (x := (gradedList s)[i.1]) hlt)
  right_inv α := by
    ext
    simp [List.getElem_idxOf]

/-- Definitional formula for `PaperLib.Finsupp.gradedEnum`. -/
theorem gradedEnum_def (s : Finset (ι →₀ ℕ)) :
    gradedEnum s =
      { toFun := fun i ↦
          ⟨(gradedList s)[i.1]'(by rw [length_gradedList]; exact i.2),
            mem_gradedList_iff.mp (List.getElem_mem _)⟩
        invFun := fun α ↦
          ⟨(gradedList s).idxOf α.1, by
            rw [← length_gradedList s]
            exact List.idxOf_lt_length_of_mem (mem_gradedList_iff.mpr α.2)⟩
        left_inv := (gradedEnum s).left_inv
        right_inv := (gradedEnum s).right_inv } :=
  rfl

/-- Forward evaluation of `PaperLib.Finsupp.gradedEnum` in `ι →₀ ℕ`. -/
@[simp]
theorem gradedEnum_apply (s : Finset (ι →₀ ℕ)) (i : Fin s.card) :
    (gradedEnum s i : ι →₀ ℕ) = (gradedList s)[i.1]'(by rw [length_gradedList]; exact i.2) :=
  rfl

/-- Inverse evaluation of `PaperLib.Finsupp.gradedEnum` in `ℕ`. -/
@[simp]
theorem gradedEnum_symm_apply (s : Finset (ι →₀ ℕ)) (α : s) :
    ((gradedEnum s).symm α : ℕ) = (gradedList s).idxOf α.1 :=
  rfl

/-- Whenever `0 ∈ s`, the first element (`i = 0`) of `PaperLib.Finsupp.gradedEnum s` is `0`. -/
theorem gradedEnum_zero {s : Finset (ι →₀ ℕ)} (h0 : (0 : ι →₀ ℕ) ∈ s)
    (hi : 0 < s.card := Finset.card_pos.mpr ⟨0, h0⟩) :
    (gradedEnum s ⟨0, hi⟩ : ι →₀ ℕ) = 0 := by
  have hsorted : (gradedList s).Pairwise (gradedLe (ι := ι)) := by
    rw [gradedList_def]
    exact Finset.pairwise_sort s (gradedLe (ι := ι))
  have hmem : (0 : ι →₀ ℕ) ∈ gradedList s := mem_gradedList_iff.mpr h0
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  have hlen : 0 < (gradedList s).length := by rw [length_gradedList]; exact hi
  have hle : gradedLe (gradedList s)[0] (gradedList s)[k] := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp hsorted) 0 k hlen hk hkpos
  rw [hget] at hle
  exact gradedKey_injective (le_antisymm hle (gradedLe_zero _))

/-- Total degree is monotone along `PaperLib.Finsupp.gradedEnum s`. -/
theorem degree_gradedEnum_mono (s : Finset (ι →₀ ℕ)) :
    Monotone fun i : Fin s.card ↦ ((gradedEnum s i : ι →₀ ℕ)).degree := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hsorted : (gradedList s).Pairwise (gradedLe (ι := ι)) := by
      rw [gradedList_def]
      exact Finset.pairwise_sort s (gradedLe (ι := ι))
    have hi : i.1 < (gradedList s).length := by rw [length_gradedList]; exact i.2
    have hj : j.1 < (gradedList s).length := by rw [length_gradedList]; exact j.2
    exact degree_le_of_gradedLe ((List.pairwise_iff_getElem.mp hsorted) i.1 j.1 hi hj hlt)

/-- In dimension `1`, the `i`-th element of
`PaperLib.Finsupp.gradedEnum (PaperLib.Finsupp.totalDegFinset (Fin 1) m)` satisfies
`(gradedEnum (totalDegFinset (Fin 1) m) i : Fin 1 →₀ ℕ) 0 = i.1`. -/
theorem gradedEnum_totalDegFinset_fin_one (m : ℕ)
    (i : Fin (totalDegFinset (Fin 1) m).card) :
    (gradedEnum (totalDegFinset (Fin 1) m) i : Fin 1 →₀ ℕ) 0 = i.1 := by
  have hs_card : (totalDegFinset (Fin 1) m).card = m + 1 := by
    rw [card_totalDegFinset_fin, add_comm 1 m, Nat.choose_succ_self_right]
  let deg : Fin (m + 1) → ℕ :=
    fun j ↦ (gradedEnum (totalDegFinset (Fin 1) m) (j.cast hs_card.symm) : Fin 1 →₀ ℕ) 0
  have hdeg_eq : ∀ α : Fin 1 →₀ ℕ, α.degree = α 0 := fun α ↦ by
    rw [_root_.Finsupp.degree_apply]
    exact (Finset.sum_subset (Finset.subset_univ _) fun d _ hd ↦ by
      simp [_root_.Finsupp.notMem_support_iff.mp hd]).trans (Fin.sum_univ_one α)
  have hdeg_le : ∀ j : Fin (m + 1), deg j ≤ m := fun j ↦ by
    have hmem := mem_totalDegFinset_iff.mp
      (gradedEnum (totalDegFinset (Fin 1) m) (j.cast hs_card.symm)).2
    dsimp only [deg]
    rwa [← hdeg_eq]
  have hdeg_strictMono : StrictMono deg := by
    intro j₁ j₂ hlt
    have hcast : j₁.cast hs_card.symm ≤ j₂.cast hs_card.symm := hlt.le
    have hmono : deg j₁ ≤ deg j₂ := by
      have hm := degree_gradedEnum_mono (totalDegFinset (Fin 1) m) hcast
      dsimp only at hm
      dsimp only [deg]
      rwa [hdeg_eq, hdeg_eq] at hm
    refine lt_of_le_of_ne hmono fun heq ↦ hlt.ne ?_
    have hfin : (gradedEnum (totalDegFinset (Fin 1) m) (j₁.cast hs_card.symm) : Fin 1 →₀ ℕ) =
        (gradedEnum (totalDegFinset (Fin 1) m) (j₂.cast hs_card.symm) : Fin 1 →₀ ℕ) :=
      _root_.Finsupp.ext fun d ↦ by
        fin_cases d
        exact heq
    have hcast_eq : j₁.cast hs_card.symm = j₂.cast hs_card.symm :=
      (gradedEnum (totalDegFinset (Fin 1) m)).injective (Subtype.ext hfin)
    exact Fin.ext (by simpa using congrArg Fin.val hcast_eq)
  have h_ge : ∀ j : Fin (m + 1), j.1 ≤ deg j := by
    intro j
    induction j using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk : deg k.castSucc < deg k.succ := hdeg_strictMono k.castSucc_lt_succ
      rw [Fin.val_succ]
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (by simpa using ih) hk)
  have h_le : ∀ j : Fin (m + 1), deg j ≤ j.1 := by
    intro j
    induction j using Fin.reverseInduction with
    | last => simpa [Fin.val_last] using hdeg_le (Fin.last m)
    | cast k ih =>
      have hk : deg k.castSucc < deg k.succ := hdeg_strictMono k.castSucc_lt_succ
      have hsucc : deg k.succ ≤ k.1 + 1 := by simpa [Fin.val_succ] using ih
      rw [Fin.val_castSucc]
      omega
  have hj : deg (i.cast hs_card) = (i.cast hs_card).1 :=
    le_antisymm (h_le _) (h_ge _)
  simpa [deg] using hj

end GradedEnumeration

end PaperLib.Finsupp

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

section PolySubmodules

/-- The `ℝ`-submodule of `MvPolynomial ι ℝ` spanned by monomials of total degree at most `m`. -/
@[expose]
noncomputable def totalDegSubmodule (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) :
    Submodule ℝ (_root_.MvPolynomial ι ℝ) :=
  Submodule.span ℝ ((fun α : ι →₀ ℕ ↦ monomial α (1 : ℝ)) ''
    (PaperLib.Finsupp.totalDegFinset ι m : Set (ι →₀ ℕ)))

/-- Definitional formula for `PaperLib.MvPolynomial.totalDegSubmodule`. -/
theorem totalDegSubmodule_def (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) :
    totalDegSubmodule ι m =
      Submodule.span ℝ ((fun α : ι →₀ ℕ ↦ monomial α (1 : ℝ)) ''
        (PaperLib.Finsupp.totalDegFinset ι m : Set (ι →₀ ℕ))) :=
  rfl

/-- The `ℝ`-submodule of `MvPolynomial ι ℝ` spanned by `S`-variate `m`-th-order DD-GPCE monomials.
-/
@[expose]
noncomputable def ddSubmodule (ι : Type*) [Fintype ι] [DecidableEq ι] (S m : ℕ) :
    Submodule ℝ (_root_.MvPolynomial ι ℝ) :=
  Submodule.span ℝ ((fun α : ι →₀ ℕ ↦ monomial α (1 : ℝ)) ''
    (PaperLib.Finsupp.ddMultiIndexFinset ι S m : Set (ι →₀ ℕ)))

/-- Definitional formula for `PaperLib.MvPolynomial.ddSubmodule`. -/
theorem ddSubmodule_def (ι : Type*) [Fintype ι] [DecidableEq ι] (S m : ℕ) :
    ddSubmodule ι S m =
      Submodule.span ℝ ((fun α : ι →₀ ℕ ↦ monomial α (1 : ℝ)) ''
        (PaperLib.Finsupp.ddMultiIndexFinset ι S m : Set (ι →₀ ℕ))) :=
  rfl

private lemma mem_span_monomial_finset_iff {ι : Type*} (s : Finset (ι →₀ ℕ))
    (p : _root_.MvPolynomial ι ℝ) :
    p ∈ Submodule.span ℝ ((fun α : ι →₀ ℕ ↦ monomial α (1 : ℝ)) '' (s : Set (ι →₀ ℕ))) ↔
      ∀ α ∈ p.support, α ∈ s := by
  classical
  constructor
  · intro hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨α, hα, rfl⟩
      intro β hβ
      rw [mem_support_iff, coeff_monomial] at hβ
      split_ifs at hβ with heq
      · exact heq ▸ hα
      · exact absurd rfl hβ
    | zero => simp
    | add x y _ _ ihx ihy =>
      intro α hα
      rcases Finset.mem_union.mp (support_add hα) with hx | hy
      · exact ihx α hx
      · exact ihy α hy
    | smul c x _ ihx =>
      intro α hα
      exact ihx α (_root_.Finsupp.support_smul hα)
  · intro hp
    rw [← p.support_sum_monomial_coeff]
    refine Submodule.sum_mem _ fun α hα ↦ ?_
    have hsmul : monomial α (p.coeff α) = p.coeff α • monomial α (1 : ℝ) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, hp α hα, rfl⟩)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Membership in `PaperLib.MvPolynomial.totalDegSubmodule ι m` holds iff `p.totalDegree ≤ m`. -/
@[simp, grind =]
theorem mem_totalDegSubmodule_iff {m : ℕ} {p : _root_.MvPolynomial ι ℝ} :
    p ∈ totalDegSubmodule ι m ↔ p.totalDegree ≤ m := by
  rw [totalDegSubmodule_def, mem_span_monomial_finset_iff, totalDegree]
  simp only [PaperLib.Finsupp.mem_totalDegFinset_iff, Finset.sup_le_iff]
  exact ⟨fun h α hα ↦ h α hα, fun h α hα ↦ h α hα⟩

/-- Membership in `PaperLib.MvPolynomial.ddSubmodule ι S m` holds iff every monomial in the
support of `p` has total degree at most `m` and at most `S` active variables. -/
@[grind =]
theorem mem_ddSubmodule_iff {S m : ℕ} {p : _root_.MvPolynomial ι ℝ} :
    p ∈ ddSubmodule ι S m ↔ ∀ α ∈ p.support, α.degree ≤ m ∧ α.support.card ≤ S := by
  rw [ddSubmodule_def, mem_span_monomial_finset_iff]
  simp only [PaperLib.Finsupp.mem_ddMultiIndexFinset_iff]

/-- Every DD-GPCE polynomial submodule is contained in the corresponding total-degree submodule. -/
theorem ddSubmodule_le_totalDegSubmodule (S m : ℕ) :
    ddSubmodule ι S m ≤ totalDegSubmodule ι m := fun _ hp ↦
  mem_totalDegSubmodule_iff.mpr (Finset.sup_le fun α hα ↦ (mem_ddSubmodule_iff.mp hp α hα).1)

/-- The total-degree submodules exhaust all of `MvPolynomial ι ℝ`. -/
theorem iSup_totalDegSubmodule_eq_top : ⨆ m : ℕ, totalDegSubmodule ι m = ⊤ := by
  rw [eq_top_iff]
  intro p _
  exact Submodule.mem_iSup_of_mem p.totalDegree (mem_totalDegSubmodule_iff.mpr le_rfl)

/-- When `m ≤ S`, `ddSubmodule ι S m` coincides with `totalDegSubmodule ι m`. -/
theorem ddSubmodule_eq_totalDegSubmodule_of_le {S m : ℕ} (hmS : m ≤ S) :
    ddSubmodule ι S m = totalDegSubmodule ι m := by
  rw [ddSubmodule_def, totalDegSubmodule_def,
    PaperLib.Finsupp.ddMultiIndexFinset_eq_totalDegFinset_of_le hmS]

/-- When `Fintype.card ι ≤ S`, `ddSubmodule ι S m` coincides with `totalDegSubmodule ι m`. -/
theorem ddSubmodule_eq_totalDegSubmodule_of_card_le {S : ℕ} (hS : Fintype.card ι ≤ S) (m : ℕ) :
    ddSubmodule ι S m = totalDegSubmodule ι m := by
  rw [ddSubmodule_def, totalDegSubmodule_def,
    PaperLib.Finsupp.ddMultiIndexFinset_eq_totalDegFinset_of_card_le hS m]

/-- The diagonal DD-GPCE submodules exhaust all of `MvPolynomial ι ℝ`. -/
theorem iSup_ddSubmodule_eq_top : ⨆ m : ℕ, ddSubmodule ι m m = ⊤ := by
  simp_rw [ddSubmodule_eq_totalDegSubmodule_of_le (ι := ι) le_rfl]
  exact iSup_totalDegSubmodule_eq_top

/-- Monomials indexed by distinct multi-indices `e : κ → ι →₀ ℕ` are linearly independent over
`ℝ`. -/
theorem linearIndependent_monomial_one {ι κ : Type*} (e : κ → ι →₀ ℕ)
    (he : Function.Injective e) :
    LinearIndependent ℝ (fun k : κ ↦ (monomial (e k) (1 : ℝ))) := by
  classical
  refine linearIndependent_iff'.mpr fun s g hsum k hk ↦ ?_
  have hcoeff := congrArg (fun p : _root_.MvPolynomial ι ℝ ↦ p.coeff (e k)) hsum
  simp only [_root_.MvPolynomial.coeff_sum, _root_.MvPolynomial.coeff_smul, smul_eq_mul,
    _root_.MvPolynomial.coeff_monomial, mul_ite, mul_one, mul_zero] at hcoeff
  have hterm : (∑ i ∈ s, if e i = e k then g i else 0) = g k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      simp [he.ne hik]
    · exact fun hnk ↦ absurd hk hnk
  exact hterm ▸ hcoeff

end PolySubmodules

section Witnesses

/-- Concrete separation witness on `Fin 2`: `X₀ * X₁` lies in `totalDegSubmodule (Fin 2) 2`
but not in the univariate DD-GPCE submodule `ddSubmodule (Fin 2) 1 2`, and `ddMultiIndexFinset`
is strictly smaller (`5 < 6`). -/
private theorem ddMultiIndexFinset_fin_two_strict_witness :
    (PaperLib.Finsupp.ddMultiIndexFinset (Fin 2) 1 2).card = 5 ∧
      (PaperLib.Finsupp.totalDegFinset (Fin 2) 2).card = 6 ∧
      X (0 : Fin 2) * X 1 ∈ totalDegSubmodule (Fin 2) 2 ∧
      X (0 : Fin 2) * X 1 ∉ ddSubmodule (Fin 2) 1 2 := by
  have hdd : (PaperLib.Finsupp.ddMultiIndexFinset (Fin 2) 1 2).card = 5 := by
    rw [PaperLib.Finsupp.card_ddMultiIndexFinset_one, Fintype.card_fin]
  have htot : (PaperLib.Finsupp.totalDegFinset (Fin 2) 2).card = 6 := by
    rw [PaperLib.Finsupp.card_totalDegFinset_fin]
    decide
  have hprod : (X (0 : Fin 2) * X 1 : _root_.MvPolynomial (Fin 2) ℝ) =
      monomial (_root_.Finsupp.single 0 1 + _root_.Finsupp.single 1 1) 1 := by
    simp [X, monomial_mul_monomial]
  have hmem : X (0 : Fin 2) * X 1 ∈ totalDegSubmodule (Fin 2) 2 := by
    rw [hprod, mem_totalDegSubmodule_iff, totalDegree_monomial _ one_ne_zero]
    simp [_root_.Finsupp.sum_add_index']
  have hnot : X (0 : Fin 2) * X 1 ∉ ddSubmodule (Fin 2) 1 2 := by
    rw [hprod, mem_ddSubmodule_iff]
    intro h
    have hs := h (_root_.Finsupp.single 0 1 + _root_.Finsupp.single 1 1) (by simp)
    have hcard : (_root_.Finsupp.single (0 : Fin 2) 1 +
        _root_.Finsupp.single 1 1).support.card = 2 := by
      have hsup : (_root_.Finsupp.single (0 : Fin 2) 1 +
          _root_.Finsupp.single 1 1).support = {0, 1} := by
        ext i
        fin_cases i <;> simp [_root_.Finsupp.mem_support_iff]
      rw [hsup]
      decide
    omega
  exact ⟨hdd, htot, hmem, hnot⟩

end Witnesses

end PaperLib.MvPolynomial
