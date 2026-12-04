module

public import PaperLib.Combinatorics.DualEquivalence.Quasisymmetric
public import Mathlib.RingTheory.MvPowerSeries.Order

import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.Logic.Equiv.Fintype

/-!
# Locally Finite Formal Sums, Quasisymmetric Power Series, and Fundamental Series

This file develops coefficientwise locally finite formal sums in `MvPowerSeries σ R`, sequence
weights and bounded-degree formal power series on positive-integer indeterminates `ℕ+`, the
quasisymmetric and symmetric subalgebras `quasisymmetricSubalgebra R` and
`boundedSymmSubalgebra R`, the principal evaluation algebra homomorphism `zetaAlgHom R` at
`(1, 0, 0, …)`, and Gessel's fundamental quasisymmetric power series `fundamentalQSymSeries R n I`
and `fundamentalQSymComp R α`.

## Main declarations

- **Locally finite sums**: `PaperLib.MvPowerSeries.SummableFamily`,
  `PaperLib.MvPowerSeries.lsum`, `PaperLib.MvPowerSeries.summableFamily_def`,
  `PaperLib.MvPowerSeries.lsum_def`, `PaperLib.MvPowerSeries.coeff_lsum`,
  `PaperLib.MvPowerSeries.summableFamily_of_finite`, `PaperLib.MvPowerSeries.lsum_fintype`,
  `PaperLib.MvPowerSeries.lsum_empty`, `PaperLib.MvPowerSeries.summableFamily_equiv`,
  `PaperLib.MvPowerSeries.lsum_equiv`, `PaperLib.MvPowerSeries.SummableFamily.add`,
  `PaperLib.MvPowerSeries.lsum_add`, `PaperLib.MvPowerSeries.SummableFamily.smul`,
  `PaperLib.MvPowerSeries.lsum_smul`, `PaperLib.MvPowerSeries.SummableFamily.mul_left`,
  `PaperLib.MvPowerSeries.lsum_mul_left`, `PaperLib.MvPowerSeries.SummableFamily.mul_right`,
  `PaperLib.MvPowerSeries.lsum_mul_right`, `PaperLib.MvPowerSeries.summableFamily_sigma`,
  `PaperLib.MvPowerSeries.lsum_sigma`, `PaperLib.MvPowerSeries.lsum_comm`,
  `PaperLib.MvPowerSeries.prod_lsum`, `PaperLib.MvPowerSeries.SummableFamily.map`,
  `PaperLib.MvPowerSeries.map_lsum`.
- **Sequence weights and automatic summability**: `PaperLib.MvPowerSeries.pnatSeqWeight`,
  `PaperLib.MvPowerSeries.pnatSeqWeight_apply`, `PaperLib.MvPowerSeries.degree_pnatSeqWeight`,
  `PaperLib.MvPowerSeries.prod_X_eq_monomial_pnatSeqWeight`,
  `PaperLib.MvPowerSeries.finite_pnatSeqWeight_eq`,
  `PaperLib.MvPowerSeries.summableFamily_smul_prod_X`.
- **Homogeneity, bounded degree, and subalgebras**: `PaperLib.MvPowerSeries.HasBoundedDegree`,
  `PaperLib.MvPowerSeries.hasBoundedDegree_def`,
  `PaperLib.MvPowerSeries.IsHomogeneous.hasBoundedDegree`,
  `PaperLib.MvPowerSeries.IsQuasisymmetric`,
  `PaperLib.MvPowerSeries.isQuasisymmetric_iff_strictMono_monomial`,
  `PaperLib.MvPowerSeries.IsBoundedSymm`, `PaperLib.MvPowerSeries.isSymmetric_def`,
  `PaperLib.MvPowerSeries.IsBoundedSymm.isQuasisymmetric`,
  `PaperLib.MvPowerSeries.quasisymmetricSubalgebra`,
  `PaperLib.MvPowerSeries.boundedSymmSubalgebra`,
  `PaperLib.MvPowerSeries.symmetricSubalgebra_le_quasisymmetricSubalgebra`.
- **Compositions and Gessel's fundamental series**: `PaperLib.MvPowerSeries.compOfDescentSet`,
  `PaperLib.MvPowerSeries.compOfDescentSet_def`, `PaperLib.MvPowerSeries.DescentCompatiblePSeq`,
  `PaperLib.MvPowerSeries.fundamentalQSymSeries`,
  `PaperLib.MvPowerSeries.fundamentalQSymSeries_def`,
  `PaperLib.MvPowerSeries.fundamentalQSymComp`, `PaperLib.MvPowerSeries.fundamentalQSymComp_def`,
  `PaperLib.MvPowerSeries.fundamentalQSymComp_compOfDescentSet`.
- **Properties of fundamental series**:
  `PaperLib.MvPowerSeries.summableFamily_fundamentalQSymSeries`,
  `PaperLib.MvPowerSeries.fundamentalQSymSeries_zero`,
  `PaperLib.MvPowerSeries.isHomogeneous_fundamentalQSymSeries`,
  `PaperLib.MvPowerSeries.isQuasisymmetric_fundamentalQSymSeries`,
  `PaperLib.MvPowerSeries.fundamentalQSymSeries_mem_quasisymmetricSubalgebra`,
  `PaperLib.MvPowerSeries.map_fundamentalQSymSeries`,
  `PaperLib.MvPowerSeries.coeff_fundamentalQSymSeries_fin`.
- **Principal specialization and witnesses**: `PaperLib.MvPowerSeries.zetaBounded`,
  `PaperLib.MvPowerSeries.zetaBounded_def`, `PaperLib.MvPowerSeries.zetaAlgHom`,
  `PaperLib.MvPowerSeries.zetaAlgHom_apply`,
  `PaperLib.MvPowerSeries.zetaAlgHom_fundamentalQSymSeries`,
  `PaperLib.MvPowerSeries.not_isSymmetric_fundamentalQSymSeries_three`,
  `PaperLib.MvPowerSeries.not_hasBoundedDegree_geometric`.
-/

public section

namespace PaperLib.MvPowerSeries

open _root_.MvPowerSeries
open Finset Finsupp

section LocallyFiniteSum

/-- A family `F : ι → MvPowerSeries σ R` is locally finite (`SummableFamily`) if for every
multi-index `m : σ →₀ ℕ`, only finitely many indices `i : ι` satisfy `F i m ≠ 0`. -/
@[expose]
def SummableFamily {ι σ R : Type*} [Zero R] (F : ι → MvPowerSeries σ R) : Prop :=
  ∀ m : σ →₀ ℕ, { i : ι | F i m ≠ 0 }.Finite

/-- Unfolding lemma for `PaperLib.MvPowerSeries.SummableFamily`. -/
theorem summableFamily_def {ι σ R : Type*} [Zero R] (F : ι → MvPowerSeries σ R) :
    SummableFamily F ↔ ∀ m : σ →₀ ℕ, { i : ι | F i m ≠ 0 }.Finite := Iff.rfl

/-- Coefficientwise formal sum `∑ᶠ i, F i m` of a family `F : ι → MvPowerSeries σ R`. -/
@[expose]
noncomputable def lsum {ι σ R : Type*} [AddCommMonoid R] (F : ι → MvPowerSeries σ R) :
    MvPowerSeries σ R := fun m ↦ ∑ᶠ i, F i m

/-- Unfolding lemma for `PaperLib.MvPowerSeries.lsum`. -/
theorem lsum_def {ι σ R : Type*} [AddCommMonoid R] (F : ι → MvPowerSeries σ R) :
    lsum F = fun m ↦ ∑ᶠ i, F i m := rfl

/-- Coefficient formula for a coefficientwise formal sum `lsum F`. -/
@[simp, grind =]
theorem coeff_lsum {ι σ R : Type*} [Semiring R] (F : ι → MvPowerSeries σ R)
    (m : σ →₀ ℕ) : coeff m (lsum F) = ∑ᶠ i, coeff m (F i) := rfl

/-- Every family indexed by a `Finite` type is a `SummableFamily`. -/
theorem summableFamily_of_finite {ι σ R : Type*} [Zero R] [Finite ι]
    (F : ι → MvPowerSeries σ R) : SummableFamily F := fun _ ↦ Set.toFinite _

/-- On a `Fintype`, `lsum` coincides with the ordinary `Finset.sum`. -/
theorem lsum_fintype {ι σ R : Type*} [AddCommMonoid R] [Fintype ι]
    (F : ι → MvPowerSeries σ R) : lsum F = ∑ i : ι, F i := by
  funext m; classical
  change ∑ᶠ i, F i m = (∑ i : ι, F i) m
  rw [finsum_eq_sum_of_fintype]
  exact (Finset.sum_apply m Finset.univ F).symm

/-- On an empty index type, `lsum F = 0`. -/
@[simp]
theorem lsum_empty {ι σ R : Type*} [AddCommMonoid R] [IsEmpty ι]
    (F : ι → MvPowerSeries σ R) : lsum F = 0 := by
  funext m
  change ∑ᶠ i, F i m = 0
  rw [finsum_of_isEmpty]

/-- Reindexing along an equivalence preserves `SummableFamily`. -/
theorem summableFamily_equiv {ι κ σ R : Type*} [Zero R] (e : ι ≃ κ)
    {F : κ → MvPowerSeries σ R} : SummableFamily (F ∘ e) ↔ SummableFamily F := by
  refine ⟨fun h m ↦ ?_, fun h m ↦ ?_⟩
  · have hsub : { k : κ | F k m ≠ 0 } = e '' { i : ι | F (e i) m ≠ 0 } := by
      ext k; simp only [Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun hk ↦ ⟨e.symm k, by simpa using hk, e.apply_symm_apply k⟩,
        fun ⟨i, hi, hik⟩ ↦ hik ▸ hi⟩
    rw [hsub]; exact (h m).image e
  · exact (h m).preimage e.injective.injOn

/-- Reindexing a formal sum along an equivalence preserves `lsum`. -/
theorem lsum_equiv {ι κ σ R : Type*} [AddCommMonoid R] (e : ι ≃ κ)
    (F : κ → MvPowerSeries σ R) : lsum (fun i ↦ F (e i)) = lsum F := by
  funext m
  exact finsum_comp_equiv (M := R) e (f := fun k ↦ F k m)

/-- Pointwise sum of two summable families is summable. -/
theorem SummableFamily.add {ι σ R : Type*} [AddCommMonoid R] {F G : ι → MvPowerSeries σ R}
    (hF : SummableFamily F) (hG : SummableFamily G) : SummableFamily (fun i ↦ F i + G i) := by
  intro m
  refine ((hF m).union (hG m)).subset fun i hi ↦ ?_
  simp only [Set.mem_union, Set.mem_ofPred_eq] at hi ⊢
  change F i m + G i m ≠ 0 at hi
  by_contra hnot
  push Not at hnot
  exact hi (by simp [hnot.1, hnot.2])

/-- Formal sum distributes over pointwise addition of summable families. -/
theorem lsum_add {ι σ R : Type*} [AddCommMonoid R] {F G : ι → MvPowerSeries σ R}
    (hF : SummableFamily F) (hG : SummableFamily G) :
    lsum (fun i ↦ F i + G i) = lsum F + lsum G := by
  funext m
  exact finsum_add_distrib (hF m) (hG m)

/-- Scalar multiple of a summable family is summable. -/
theorem SummableFamily.smul {ι σ R : Type*} [Semiring R] (c : R) {F : ι → MvPowerSeries σ R}
    (hF : SummableFamily F) : SummableFamily (fun i ↦ c • F i) := by
  intro m
  refine (hF m).subset fun i hi ↦ ?_
  simp only [Set.mem_ofPred_eq] at hi ⊢
  exact right_ne_zero_of_mul hi

/-- Scalar multiplication distributes over `lsum` for a summable family. -/
theorem lsum_smul {ι σ R : Type*} [Semiring R] (c : R) {F : ι → MvPowerSeries σ R}
    (hF : SummableFamily F) : lsum (fun i ↦ c • F i) = c • lsum F := by
  ext m
  change (∑ᶠ i, c * F i m) = c * ∑ᶠ i, F i m
  exact (smul_finsum' c (hF m)).symm

private theorem mul_left_coSupport_subset {ι σ R : Type*} [Semiring R] [DecidableEq σ]
    (P : MvPowerSeries σ R) (F : ι → MvPowerSeries σ R) (m : σ →₀ ℕ) :
    { i : ι | coeff m (P * F i) ≠ 0 } ⊆
      ⋃ p ∈ Finset.antidiagonal m, { i : ι | coeff p.2 (F i) ≠ 0 } := by
  intro i hi
  simp only [Set.mem_ofPred_eq, coeff_mul] at hi
  obtain ⟨p, hp, hpi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  exact Set.mem_biUnion hp (right_ne_zero_of_mul hpi)

/-- Left multiplication by a power series preserves `SummableFamily`. -/
theorem SummableFamily.mul_left {ι σ R : Type*} [Semiring R] (P : MvPowerSeries σ R)
    {F : ι → MvPowerSeries σ R} (hF : SummableFamily F) : SummableFamily (fun i ↦ P * F i) := by
  classical
  intro m
  exact ((Finset.antidiagonal m).finite_toSet.biUnion fun p _ ↦ hF p.2).subset
    (mul_left_coSupport_subset P F m)

/-- Left multiplication distributes over `lsum` of a summable family. -/
theorem lsum_mul_left {ι σ R : Type*} [Semiring R] (P : MvPowerSeries σ R)
    {F : ι → MvPowerSeries σ R} (hF : SummableFamily F) :
    P * lsum F = lsum (fun i ↦ P * F i) := by
  classical
  ext m
  let W : Finset ι :=
    ((Finset.antidiagonal m).finite_toSet.biUnion fun p _ ↦ hF p.2).toFinset
  have hW_F : ∀ p ∈ Finset.antidiagonal m, Function.support (fun i ↦ coeff p.2 (F i)) ⊆ W := by
    intro p hp i hi
    exact (Set.Finite.mem_toFinset _).mpr (Set.mem_biUnion hp hi)
  have hW_PF : Function.support (fun i ↦ coeff m (P * F i)) ⊆ W := by
    intro i hi
    exact (Set.Finite.mem_toFinset _).mpr (mul_left_coSupport_subset P F m hi)
  rw [coeff_mul, coeff_lsum, finsum_eq_sum_of_support_subset _ hW_PF]
  have hsum : (∑ p ∈ Finset.antidiagonal m, coeff p.1 P * coeff p.2 (lsum F)) =
      ∑ p ∈ Finset.antidiagonal m, coeff p.1 P * ∑ i ∈ W, coeff p.2 (F i) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [coeff_lsum, finsum_eq_sum_of_support_subset _ (hW_F p hp)]
  rw [hsum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_mul]

private theorem mul_right_coSupport_subset {ι σ R : Type*} [Semiring R] [DecidableEq σ]
    (P : MvPowerSeries σ R) (F : ι → MvPowerSeries σ R) (m : σ →₀ ℕ) :
    { i : ι | coeff m (F i * P) ≠ 0 } ⊆
      ⋃ p ∈ Finset.antidiagonal m, { i : ι | coeff p.1 (F i) ≠ 0 } := by
  intro i hi
  simp only [Set.mem_ofPred_eq, coeff_mul] at hi
  obtain ⟨p, hp, hpi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  exact Set.mem_biUnion hp (left_ne_zero_of_mul hpi)

/-- Right multiplication by a power series preserves `SummableFamily`. -/
theorem SummableFamily.mul_right {ι σ R : Type*} [Semiring R] (P : MvPowerSeries σ R)
    {F : ι → MvPowerSeries σ R} (hF : SummableFamily F) : SummableFamily (fun i ↦ F i * P) := by
  classical
  intro m
  exact ((Finset.antidiagonal m).finite_toSet.biUnion fun p _ ↦ hF p.1).subset
    (mul_right_coSupport_subset P F m)

/-- Right multiplication distributes over `lsum` of a summable family. -/
theorem lsum_mul_right {ι σ R : Type*} [Semiring R] (P : MvPowerSeries σ R)
    {F : ι → MvPowerSeries σ R} (hF : SummableFamily F) :
    lsum F * P = lsum (fun i ↦ F i * P) := by
  classical
  ext m
  let W : Finset ι :=
    ((Finset.antidiagonal m).finite_toSet.biUnion fun p _ ↦ hF p.1).toFinset
  have hW_F : ∀ p ∈ Finset.antidiagonal m, Function.support (fun i ↦ coeff p.1 (F i)) ⊆ W := by
    intro p hp i hi
    exact (Set.Finite.mem_toFinset _).mpr (Set.mem_biUnion hp hi)
  have hW_FP : Function.support (fun i ↦ coeff m (F i * P)) ⊆ W := by
    intro i hi
    exact (Set.Finite.mem_toFinset _).mpr (mul_right_coSupport_subset P F m hi)
  rw [coeff_mul, coeff_lsum, finsum_eq_sum_of_support_subset _ hW_FP]
  have hsum : (∑ p ∈ Finset.antidiagonal m, coeff p.1 (lsum F) * coeff p.2 P) =
      ∑ p ∈ Finset.antidiagonal m, (∑ i ∈ W, coeff p.1 (F i)) * coeff p.2 P := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [coeff_lsum, finsum_eq_sum_of_support_subset _ (hW_F p hp)]
  rw [hsum]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_mul]

private theorem sigma_mk_inj {ι : Type*} {κ : ι → Type*} (i : ι) :
    Function.Injective (fun j : κ i ↦ (⟨i, j⟩ : Σ x, κ x)) :=
  fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp h).2

/-- Dependent Fubini theorem for a summable family over a sigma type `Σ i, κ i`. -/
theorem summableFamily_sigma {ι σ R : Type*} {κ : ι → Type*} [AddCommMonoid R]
    {H : (Σ i, κ i) → MvPowerSeries σ R} (hH : SummableFamily H) :
    (∀ i, SummableFamily fun j ↦ H ⟨i, j⟩) ∧
      SummableFamily (fun i ↦ lsum fun j ↦ H ⟨i, j⟩) := by
  refine ⟨fun i m ↦ ((hH m).preimage (sigma_mk_inj i).injOn), fun m ↦ ?_⟩
  refine ((hH m).image Sigma.fst).subset fun i hi ↦ ?_
  simp only [Set.mem_ofPred_eq] at hi
  change (∑ᶠ j, H ⟨i, j⟩ m) ≠ 0 at hi
  by_contra hnot
  apply hi
  refine finsum_eq_zero_of_forall_eq_zero fun j ↦ ?_
  by_contra hj
  exact hnot ⟨⟨i, j⟩, hj, rfl⟩

/-- Dependent Fubini identity: summing over `Σ i, κ i` agrees with the iterated `lsum`. -/
theorem lsum_sigma {ι σ R : Type*} {κ : ι → Type*} [AddCommMonoid R]
    {H : (Σ i, κ i) → MvPowerSeries σ R} (hH : SummableFamily H) :
    lsum H = lsum fun i ↦ lsum fun j ↦ H ⟨i, j⟩ := by
  classical
  funext m
  let U : Finset (Σ i, κ i) := (hH m).toFinset
  have hU_sub : Function.support (fun p : Σ i, κ i ↦ H p m) ⊆ U :=
    fun _ hp ↦ (hH m).mem_toFinset.mpr hp
  have hslice_fin : ∀ i : ι, { j : κ i | H ⟨i, j⟩ m ≠ 0 }.Finite :=
    fun i ↦ (summableFamily_sigma hH).1 i m
  let sI : Finset ι := U.image Sigma.fst
  have houter_sub : Function.support (fun i : ι ↦ ∑ᶠ j : κ i, H ⟨i, j⟩ m) ⊆ sI := by
    intro i hi
    by_contra hnot
    apply hi
    refine finsum_eq_zero_of_forall_eq_zero fun j ↦ ?_
    by_contra hj
    exact hnot (Finset.mem_image_of_mem _ ((hH m).mem_toFinset.mpr hj))
  change (∑ᶠ p, H p m) = ∑ᶠ i, (∑ᶠ j, H ⟨i, j⟩ m)
  rw [finsum_eq_sum_of_support_subset _ hU_sub, finsum_eq_sum_of_support_subset _ houter_sub]
  have hfiber : ∀ i : ι, ∑ᶠ j : κ i, H ⟨i, j⟩ m = ∑ p ∈ U with p.1 = i, H p m := by
    intro i
    let T : Finset (κ i) := (hslice_fin i).toFinset
    have hT_sub : Function.support (fun j : κ i ↦ H ⟨i, j⟩ m) ⊆ T :=
      fun _ hj ↦ (hslice_fin i).mem_toFinset.mpr hj
    rw [finsum_eq_sum_of_support_subset _ hT_sub]
    refine Finset.sum_bij (fun j _ ↦ (⟨i, j⟩ : Σ i, κ i)) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_filter.mpr
        ⟨(hH m).mem_toFinset.mpr ((hslice_fin i).mem_toFinset.mp hj), rfl⟩
    · intro j₁ _ j₂ _ h; exact sigma_mk_inj i h
    · intro p hp
      rcases p with ⟨i', j⟩
      rcases Finset.mem_filter.mp hp with ⟨hpU, hi'⟩
      subst hi'
      exact ⟨j, (hslice_fin i').mem_toFinset.mpr ((hH m).mem_toFinset.mp hpU), rfl⟩
    · intro _ _; rfl
  simp_rw [hfiber]
  exact (Finset.sum_fiberwise_of_maps_to (s := U) (t := sI) (g := Sigma.fst)
    (fun p hp ↦ Finset.mem_image_of_mem _ hp) (fun p ↦ H p m)).symm

/-- Swapping order of summation for a summable doubly-indexed family. -/
theorem lsum_comm {ι κ σ R : Type*} [AddCommMonoid R]
    {H : ι → κ → MvPowerSeries σ R} (hH : SummableFamily (fun p : ι × κ ↦ H p.1 p.2)) :
    (lsum fun i ↦ lsum fun j ↦ H i j) = lsum fun j ↦ lsum fun i ↦ H i j := by
  let e₁ : (Σ _ : ι, κ) ≃ ι × κ := Equiv.sigmaEquivProd ι κ
  let e₂ : (Σ _ : κ, ι) ≃ ι × κ := (Equiv.sigmaEquivProd κ ι).trans (Equiv.prodComm κ ι)
  have h₁ : SummableFamily (fun p : Σ _ : ι, κ ↦ H p.1 p.2) :=
    (summableFamily_equiv e₁).mpr hH
  have h₂ : SummableFamily (fun p : Σ _ : κ, ι ↦ H p.2 p.1) :=
    (summableFamily_equiv e₂).mpr hH
  have hL : (lsum fun i ↦ lsum fun j ↦ H i j) = lsum (fun p : ι × κ ↦ H p.1 p.2) := by
    rw [← lsum_sigma h₁]; exact lsum_equiv e₁ (fun p : ι × κ ↦ H p.1 p.2)
  have hR : (lsum fun j ↦ lsum fun i ↦ H i j) = lsum (fun p : ι × κ ↦ H p.1 p.2) := by
    rw [← lsum_sigma h₂]; exact lsum_equiv e₂ (fun p : ι × κ ↦ H p.1 p.2)
  exact hL.trans hR.symm

/-- Applying a ring homomorphism coefficientwise preserves local finiteness (`SummableFamily`). -/
theorem SummableFamily.map {ι σ R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    {F : ι → MvPowerSeries σ R} (hF : SummableFamily F) :
    SummableFamily (fun i ↦ _root_.MvPowerSeries.map φ (F i)) := by
  intro m
  refine (hF m).subset fun i hi ↦ ?_
  simp only [Set.mem_ofPred_eq] at hi ⊢
  intro h0
  apply hi
  change coeff m (_root_.MvPowerSeries.map φ (F i)) = 0
  rw [coeff_map, show coeff m (F i) = 0 from h0, map_zero]

/-- Applying a ring homomorphism coefficientwise commutes with `lsum` for a summable family. -/
theorem map_lsum {ι σ R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    {F : ι → MvPowerSeries σ R} (hF : SummableFamily F) :
    _root_.MvPowerSeries.map φ (lsum F) = lsum (fun i ↦ _root_.MvPowerSeries.map φ (F i)) := by
  ext m
  simp only [coeff_map, coeff_lsum]
  exact map_finsum φ.toAddMonoidHom (hF m)

/-- Finite product of locally finite formal sums expands as a locally finite formal sum over the
dependent product of index types, together with summability of the expanded product family. -/
theorem prod_lsum {α σ R : Type*} [CommSemiring R] (s : Finset α)
    (ι : α → Type*) (F : ∀ a, ι a → MvPowerSeries σ R)
    (hF : ∀ a ∈ s, SummableFamily (F a)) :
    SummableFamily (fun g : (∀ a : s, ι a.1) ↦ ∏ a : s, F a.1 (g a)) ∧
      (∏ a ∈ s, lsum (F a)) = lsum (fun g : (∀ a : s, ι a.1) ↦ ∏ a : s, F a.1 (g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨summableFamily_of_finite _, ?_⟩
    rw [Finset.prod_empty, lsum_fintype]
    simp
  | @insert a₀ s ha₀ ih =>
    have hF₀ : SummableFamily (F a₀) := hF a₀ (Finset.mem_insert_self a₀ s)
    obtain ⟨hS_ih, hEq_ih⟩ := ih fun a ha ↦ hF a (Finset.mem_insert_of_mem ha)
    let e : (ι a₀ × (∀ a : s, ι a.1)) ≃ (∀ a : ↥(insert a₀ s), ι a.1) :=
      { toFun p b := if hb : b.1 = a₀ then cast (congrArg ι hb.symm) p.1 else
          p.2 ⟨b.1, (Finset.mem_insert.mp b.2).resolve_left hb⟩
        invFun g := (g ⟨a₀, Finset.mem_insert_self a₀ s⟩,
          fun b ↦ g ⟨b.1, Finset.mem_insert_of_mem b.2⟩)
        left_inv p := by
          rcases p with ⟨i₀, g⟩
          refine Prod.ext (by simp) (funext fun b ↦ ?_)
          have hne : b.1 ≠ a₀ := ne_of_mem_of_not_mem b.2 ha₀
          simp [hne]
        right_inv g := by
          funext b; rcases b with ⟨b, hb⟩
          by_cases h : b = a₀
          · subst h; simp
          · simp [h] }
    let H : (ι a₀ × (∀ a : s, ι a.1)) → MvPowerSeries σ R :=
      fun p ↦ F a₀ p.1 * ∏ b : s, F b.1 (p.2 b)
    have hH_prod : ∀ p, H p = ∏ b : ↥(insert a₀ s), F b.1 (e p b) := by
      intro ⟨i₀, g⟩
      have hsplit : (∏ b : ↥(insert a₀ s), F b.1 (e (i₀, g) b)) =
          F a₀ i₀ * ∏ b : s, F b.1 (g b) := by
        have hbij : (∏ b : ↥(insert a₀ s), F b.1 (e (i₀, g) b)) =
            ∏ b : Unit ⊕ s, Sum.elim (fun _ ↦ F a₀ i₀) (fun c ↦ F c.1 (g c)) b := by
          refine Fintype.prod_equiv
            { toFun := fun b ↦ if hb : b.1 = a₀ then Sum.inl () else
                Sum.inr ⟨b.1, (Finset.mem_insert.mp b.2).resolve_left hb⟩
              invFun := Sum.elim (fun _ ↦ ⟨a₀, Finset.mem_insert_self a₀ s⟩)
                (fun c ↦ ⟨c.1, Finset.mem_insert_of_mem c.2⟩)
              left_inv := fun b ↦ by
                rcases b with ⟨b, hb⟩
                by_cases h : b = a₀
                · subst h; simp
                · simp [h]
              right_inv := fun x ↦ by
                rcases x with ⟨⟩ | c
                · simp
                · have hne : c.1 ≠ a₀ := ne_of_mem_of_not_mem c.2 ha₀
                  simp [hne] } _ _ fun b ↦ ?_
          rcases b with ⟨b, hb⟩
          by_cases h : b = a₀
          · subst h; simp [e]
          · simp [e, h]
        rw [hbij, Fintype.prod_sum_type, Fintype.prod_unique]
        rfl
      exact hsplit.symm
    have hH_sig : SummableFamily (fun q : Σ i₀ : ι a₀, (∀ b : s, ι b.1) ↦
        F a₀ q.1 * ∏ b : s, F b.1 (q.2 b)) := by
      intro m
      let T_fst : Set (ι a₀) :=
        ⋃ uv ∈ Finset.antidiagonal m, { i₀ : ι a₀ | coeff uv.1 (F a₀ i₀) ≠ 0 }
      have hT_fst : T_fst.Finite :=
        (Finset.antidiagonal m).finite_toSet.biUnion fun uv _ ↦ hF₀ uv.1
      let T_snd : Set (∀ b : s, ι b.1) :=
        ⋃ uv ∈ Finset.antidiagonal m,
          { g : (∀ b : s, ι b.1) | coeff uv.2 (∏ b : s, F b.1 (g b)) ≠ 0 }
      have hT_snd : T_snd.Finite :=
        (Finset.antidiagonal m).finite_toSet.biUnion fun uv _ ↦ hS_ih uv.2
      refine ((hT_fst.prod hT_snd).preimage
        (Equiv.sigmaEquivProd (ι a₀) (∀ b : s, ι b.1)).injective.injOn).subset ?_
      rintro ⟨i₀, g⟩ hq
      change coeff m (F a₀ i₀ * ∏ b : s, F b.1 (g b)) ≠ 0 at hq
      exact ⟨mul_right_coSupport_subset _ (F a₀) m hq,
        mul_left_coSupport_subset (F a₀ i₀) _ m hq⟩
    have hH_sum : SummableFamily H := by
      rw [← summableFamily_equiv (Equiv.sigmaEquivProd (ι a₀) (∀ b : s, ι b.1))]
      intro m
      have hsub : { q : Σ i₀ : ι a₀, (∀ b : s, ι b.1) |
          (H ∘ (Equiv.sigmaEquivProd (ι a₀) (∀ b : s, ι b.1))) q m ≠ 0 } =
          { q : Σ i₀ : ι a₀, (∀ b : s, ι b.1) |
            (F a₀ q.1 * ∏ b : s, F b.1 (q.2 b)) m ≠ 0 } := by
        ext ⟨i₀, g⟩; rfl
      rw [hsub]
      exact hH_sig m
    have hG_sum : SummableFamily (fun g : (∀ a : ↥(insert a₀ s), ι a.1) ↦
        ∏ a : ↥(insert a₀ s), F a.1 (g a)) := by
      rw [← summableFamily_equiv e]
      intro m
      have hsub : { p : ι a₀ × (∀ b : s, ι b.1) |
          (∏ a : ↥(insert a₀ s), F a.1 (e p a)) m ≠ 0 } =
          { p : ι a₀ × (∀ b : s, ι b.1) | H p m ≠ 0 } := by
        ext p; simp only [Set.mem_ofPred_eq, hH_prod p]
      change { p | (∏ a : ↥(insert a₀ s), F a.1 (e p a)) m ≠ 0 }.Finite
      rw [hsub]
      exact hH_sum m
    refine ⟨hG_sum, ?_⟩
    rw [Finset.prod_insert ha₀, hEq_ih, lsum_mul_right _ hF₀]
    have hstep : (lsum fun i₀ ↦ F a₀ i₀ * lsum fun g : (∀ b : s, ι b.1) ↦ ∏ b : s, F b.1 (g b)) =
        lsum fun i₀ ↦ lsum fun g : (∀ b : s, ι b.1) ↦ F a₀ i₀ * ∏ b : s, F b.1 (g b) := by
      congr 1; funext i₀; exact lsum_mul_left (F a₀ i₀) hS_ih
    rw [hstep, ← lsum_sigma hH_sig,
      ← lsum_equiv (Equiv.sigmaEquivProd (ι a₀) (∀ b : s, ι b.1)).symm, ← lsum_equiv e]
    congr 1; funext p; exact hH_prod p

end LocallyFiniteSum

section PNatWeightAndDegree

/-- Exponent vector `ℕ+ →₀ ℕ` recording fiber cardinalities of `f : V → ℕ+`. -/
@[expose]
noncomputable def pnatSeqWeight {V : Type*} [Fintype V] (f : V → ℕ+) : ℕ+ →₀ ℕ :=
  Finsupp.onFinset (Finset.univ.image f) (fun j ↦ (Finset.univ.filter fun v ↦ f v = j).card)
    fun j hj ↦ by
      rw [Finset.mem_image]
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hj)
      exact ⟨v, Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩

/-- Evaluation formula for `pnatSeqWeight`. -/
@[simp, grind =]
theorem pnatSeqWeight_apply {V : Type*} [Fintype V] (f : V → ℕ+) (j : ℕ+) :
    pnatSeqWeight f j = (Finset.univ.filter fun v ↦ f v = j).card := rfl

/-- Total degree of `pnatSeqWeight f` equals `Fintype.card V`. -/
theorem degree_pnatSeqWeight {V : Type*} [Fintype V] (f : V → ℕ+) :
    (pnatSeqWeight f).degree = Fintype.card V := by
  rw [Finsupp.degree_apply]
  have hpart := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
    (t := Finset.univ.image f) fun v _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ v)
  rw [Finset.card_univ] at hpart
  rw [hpart]
  refine Finset.sum_subset (Finsupp.support_onFinset_subset) fun j hj hj_not ↦ ?_
  simpa [Finsupp.mem_support_iff, pnatSeqWeight_apply] using hj_not

/-- Product of indeterminates `∏ v, X (f v)` equals `monomial (pnatSeqWeight f) 1`. -/
theorem prod_X_eq_monomial_pnatSeqWeight (R : Type*) [CommSemiring R] {V : Type*} [Fintype V]
    (f : V → ℕ+) :
    (∏ v : V, (X (f v) : MvPowerSeries ℕ+ R)) = monomial (pnatSeqWeight f) 1 := by
  classical
  have hsupp : ∀ v : V, f v ∈ (pnatSeqWeight f).support := fun v ↦ by
    rw [Finsupp.mem_support_iff, pnatSeqWeight_apply, Finset.card_ne_zero]
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := (pnatSeqWeight f).support)
    (fun v _ ↦ hsupp v)]
  have hprod : (∏ j ∈ (pnatSeqWeight f).support, ∏ v ∈ Finset.univ with f v = j,
      (X (f v) : MvPowerSeries ℕ+ R)) =
      ∏ j ∈ (pnatSeqWeight f).support, monomial (Finsupp.single j (pnatSeqWeight f j)) (1 : R) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hcon : (∏ v ∈ Finset.univ with f v = j, (X (f v) : MvPowerSeries ℕ+ R)) =
        ∏ v ∈ Finset.univ with f v = j, (X j : MvPowerSeries ℕ+ R) :=
      Finset.prod_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
    rw [hcon, Finset.prod_const, pnatSeqWeight_apply, X_pow_eq]
  rw [hprod, prod_monomial]
  have hsum : (∑ j ∈ (pnatSeqWeight f).support, Finsupp.single j (pnatSeqWeight f j)) =
      pnatSeqWeight f := Finsupp.sum_single (pnatSeqWeight f)
  rw [hsum, Finset.prod_const_one]

/-- Only finitely many functions `f : V → ℕ+` share a given `pnatSeqWeight`. -/
theorem finite_pnatSeqWeight_eq (V : Type*) [Fintype V] (m : ℕ+ →₀ ℕ) :
    { f : V → ℕ+ | pnatSeqWeight f = m }.Finite := by
  let S : Set (V → m.support) := Set.univ
  have hfin : S.Finite := Set.toFinite S
  refine (hfin.image fun g : V → m.support ↦ fun v ↦ (g v).1).subset ?_
  intro f hf
  have hmem : ∀ v : V, f v ∈ m.support := fun v ↦ by
    rw [Set.mem_ofPred_eq] at hf
    rw [← hf, Finsupp.mem_support_iff, pnatSeqWeight_apply, Finset.card_ne_zero]
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
  exact ⟨fun v ↦ ⟨f v, hmem v⟩, Set.mem_univ _, rfl⟩

/-- Any injective parametrization of monomials `g : ι ↪ (V → ℕ+)` with scalar coefficients `c`
yields a locally finite family in `MvPowerSeries ℕ+ R`. -/
theorem summableFamily_smul_prod_X {R : Type*} [CommSemiring R] {V : Type*} [Fintype V]
    {ι : Type*} (g : ι → (V → ℕ+)) (hg : Function.Injective g) (c : ι → R) :
    SummableFamily (fun i : ι ↦ c i • ∏ v : V, (X (g i v) : MvPowerSeries ℕ+ R)) := by
  classical
  intro m
  refine ((finite_pnatSeqWeight_eq V m).preimage hg.injOn).subset fun i hi ↦ ?_
  simp only [Set.mem_ofPred_eq] at hi
  change coeff m (c i • ∏ v : V, (X (g i v) : MvPowerSeries ℕ+ R)) ≠ 0 at hi
  rw [prod_X_eq_monomial_pnatSeqWeight, coeff_smul, coeff_monomial] at hi
  by_contra hne
  exact hi (by rw [ite_eq_right (Ne.symm hne), mul_zero])

/-- A multivariate formal power series has bounded degree if there exists `N : ℕ` above which all
coefficients vanish. -/
@[expose]
def HasBoundedDegree {σ R : Type*} [Zero R] (f : MvPowerSeries σ R) : Prop :=
  ∃ N : ℕ, ∀ m : σ →₀ ℕ, N < m.degree → f m = 0

/-- Unfolding lemma for `PaperLib.MvPowerSeries.HasBoundedDegree`. -/
theorem hasBoundedDegree_def {σ R : Type*} [Zero R] (f : MvPowerSeries σ R) :
    HasBoundedDegree f ↔ ∃ N : ℕ, ∀ m : σ →₀ ℕ, N < m.degree → f m = 0 := Iff.rfl

/-- A homogeneous power series of degree `n` has bounded degree. -/
theorem IsHomogeneous.hasBoundedDegree {σ R : Type*} [Semiring R] {n : ℕ}
    {f : MvPowerSeries σ R} (hf : IsHomogeneous f n) : HasBoundedDegree f :=
  ⟨n, fun _ hm ↦ hf.coeff_eq_zero hm.ne'⟩

end PNatWeightAndDegree

section Subalgebras

/-- A formal power series `f : MvPowerSeries ℕ+ R` is **quasisymmetric** if it has bounded degree
and `coeff (m.embDomain φ.toEmbedding) f = coeff m f` for every strictly order-preserving embedding
`φ : ℕ+ ↪o ℕ+` and every multi-index `m : ℕ+ →₀ ℕ`. -/
@[expose]
def IsQuasisymmetric {R : Type*} [Semiring R] (f : MvPowerSeries ℕ+ R) : Prop :=
  HasBoundedDegree f ∧
    ∀ (φ : ℕ+ ↪o ℕ+) (m : ℕ+ →₀ ℕ), coeff (m.embDomain φ.toEmbedding) f = coeff m f

/-- Unfolding lemma for `PaperLib.MvPowerSeries.IsQuasisymmetric`. -/
theorem isQuasisymmetric_def {R : Type*} [Semiring R] (f : MvPowerSeries ℕ+ R) :
    IsQuasisymmetric f ↔ HasBoundedDegree f ∧
      ∀ (φ : ℕ+ ↪o ℕ+) (m : ℕ+ →₀ ℕ), coeff (m.embDomain φ.toEmbedding) f = coeff m f := Iff.rfl

private noncomputable def extendStrictMonoPNat {k : ℕ} (i : Fin k ↪o ℕ+) : ℕ+ ↪o ℕ+ :=
  let maxVal : ℕ+ := match k with
    | 0 => 1
    | m + 1 => i ⟨m, by omega⟩
  let g : ℕ+ → ℕ+ := fun t ↦
    if ht : (t : ℕ) ≤ k then i ⟨(t : ℕ) - 1, by have := t.pos; omega⟩
    else ⟨(maxVal : ℕ) + ((t : ℕ) - k), by have := maxVal.pos; omega⟩
  OrderEmbedding.ofStrictMono g (fun a b hab ↦ by
    have ha_pos : 0 < (a : ℕ) := a.pos
    have hb_pos : 0 < (b : ℕ) := b.pos
    have hlt : (a : ℕ) < (b : ℕ) := hab
    by_cases ha : (a : ℕ) ≤ k <;> by_cases hb : (b : ℕ) ≤ k
    · have hga : g a = i ⟨(a : ℕ) - 1, by omega⟩ := dite_eq_left ha
      have hgb : g b = i ⟨(b : ℕ) - 1, by omega⟩ := dite_eq_left hb
      rw [hga, hgb]
      exact i.strictMono (Fin.mk_lt_mk.mpr (by omega))
    · have hk_pos : 0 < k := Nat.lt_of_lt_of_le ha_pos ha
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk_pos
      have hga : g a = i ⟨(a : ℕ) - 1, by omega⟩ := dite_eq_left ha
      have hgb : g b = ⟨(maxVal : ℕ) + ((b : ℕ) - (m + 1)), by
          have := maxVal.pos; omega⟩ := dite_eq_right hb
      rw [hga, hgb]
      have hle : i ⟨(a : ℕ) - 1, by omega⟩ ≤ i ⟨m, by omega⟩ :=
        i.monotone (Fin.mk_le_mk.mpr (by omega))
      have hle' : (i ⟨(a : ℕ) - 1, by omega⟩ : ℕ) ≤ (maxVal : ℕ) := by
        simpa [maxVal] using hle
      change (i ⟨(a : ℕ) - 1, by omega⟩ : ℕ) < (maxVal : ℕ) + ((b : ℕ) - (m + 1))
      omega
    · exfalso; omega
    · have hga : g a = ⟨(maxVal : ℕ) + ((a : ℕ) - k), by have := maxVal.pos; omega⟩ :=
        dite_eq_right ha
      have hgb : g b = ⟨(maxVal : ℕ) + ((b : ℕ) - k), by have := maxVal.pos; omega⟩ :=
        dite_eq_right hb
      rw [hga, hgb]
      change (maxVal : ℕ) + ((a : ℕ) - k) < (maxVal : ℕ) + ((b : ℕ) - k)
      omega)

private theorem extendStrictMonoPNat_apply {k : ℕ} (i : Fin k ↪o ℕ+) (r : Fin k) :
    extendStrictMonoPNat i r.1.succPNat = i r := by
  have hr : r.1 < k := r.2
  have hle : (r.1.succPNat : ℕ) ≤ k := hr
  have happ : extendStrictMonoPNat i r.1.succPNat =
      i ⟨(r.1.succPNat : ℕ) - 1, by simp⟩ := by
    dsimp [extendStrictMonoPNat]
    exact dite_eq_left hle
  rw [happ]
  congr 1

/-- Classical monomial characterization of quasisymmetry: `f` is quasisymmetric iff it has
bounded degree and equal coefficients on `∏ r : Fin k, X (i r) ^ α r` for all strictly increasing
`i j : Fin k ↪o ℕ+` and exponent tuples `α : Fin k → ℕ`. -/
theorem isQuasisymmetric_iff_strictMono_monomial {R : Type*} [CommSemiring R]
    (f : MvPowerSeries ℕ+ R) :
    IsQuasisymmetric f ↔ HasBoundedDegree f ∧
      ∀ (k : ℕ) (α : Fin k → ℕ) (i j : Fin k ↪o ℕ+),
        coeff (∑ r : Fin k, Finsupp.single (i r) (α r)) f =
          coeff (∑ r : Fin k, Finsupp.single (j r) (α r)) f := by
  constructor
  · rintro ⟨hbdd, hinv⟩
    refine ⟨hbdd, fun k α i j ↦ ?_⟩
    let m₀ : ℕ+ →₀ ℕ := ∑ r : Fin k, Finsupp.single r.1.succPNat (α r)
    have hmap : ∀ (u : Fin k ↪o ℕ+),
        m₀.embDomain (extendStrictMonoPNat u).toEmbedding =
          ∑ r : Fin k, Finsupp.single (u r) (α r) :=
      fun u ↦ by
        simp only [m₀, embDomain_eq_mapDomain, mapDomain_finsetSum, RelEmbedding.coe_toEmbedding]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [mapDomain_single]
        exact congrArg (Finsupp.single · (α r)) (extendStrictMonoPNat_apply u r)
    rw [← hmap i, ← hmap j, hinv (extendStrictMonoPNat i) m₀, hinv (extendStrictMonoPNat j) m₀]
  · rintro ⟨hbdd, hmon⟩
    refine ⟨hbdd, fun φ m ↦ ?_⟩
    classical
    let k : ℕ := m.support.card
    let i : Fin k ↪o ℕ+ := m.support.orderEmbOfFin rfl
    let α : Fin k → ℕ := fun r ↦ m (i r)
    have hm : m = ∑ r : Fin k, Finsupp.single (i r) (α r) := by
      have hsub : m = ∑ s ∈ m.support, Finsupp.single s (m s) := (Finsupp.sum_single m).symm
      rw [hsub]
      refine (Finset.sum_bij (fun (r : Fin k) _ ↦ i r) ?_ ?_ ?_ ?_).symm
      · intro r _; exact Finset.orderEmbOfFin_mem m.support rfl r
      · intro r₁ _ r₂ _ h; exact i.injective h
      · intro s hs
        obtain ⟨r, hr⟩ := (m.support.orderIsoOfFin rfl).surjective ⟨s, hs⟩
        exact ⟨r, Finset.mem_univ r, congrArg Subtype.val hr⟩
      · intro r _; rfl
    have hφm : m.embDomain φ.toEmbedding = ∑ r : Fin k, Finsupp.single (i.trans φ r) (α r) := by
      conv_lhs => rw [hm]
      simp only [embDomain_eq_mapDomain, mapDomain_finsetSum, mapDomain_single]
      rfl
    rw [hφm, hm]
    exact hmon k α (i.trans φ) i

/-- A formal power series `f : MvPowerSeries ℕ+ R` is **bounded-degree symmetric** if it has bounded
degree and `coeff (m.embDomain σ.toEmbedding) f = coeff m f` for every permutation
`σ : Equiv.Perm ℕ+` and every multi-index `m : ℕ+ →₀ ℕ`. -/
@[expose]
def IsBoundedSymm {R : Type*} [Semiring R] (f : MvPowerSeries ℕ+ R) : Prop :=
  HasBoundedDegree f ∧
    ∀ (σ : Equiv.Perm ℕ+) (m : ℕ+ →₀ ℕ), coeff (m.embDomain σ.toEmbedding) f = coeff m f

/-- Unfolding lemma for `PaperLib.MvPowerSeries.IsBoundedSymm`. -/
theorem isSymmetric_def {R : Type*} [Semiring R] (f : MvPowerSeries ℕ+ R) :
    IsBoundedSymm f ↔ HasBoundedDegree f ∧
      ∀ (σ : Equiv.Perm ℕ+) (m : ℕ+ →₀ ℕ), coeff (m.embDomain σ.toEmbedding) f = coeff m f :=
  Iff.rfl

/-- Every bounded-degree symmetric power series in `MvPowerSeries ℕ+ R` is quasisymmetric. -/
theorem IsBoundedSymm.isQuasisymmetric {R : Type*} [Semiring R] {f : MvPowerSeries ℕ+ R}
    (hf : IsBoundedSymm f) : IsQuasisymmetric f := by
  classical
  refine ⟨hf.1, fun φ m ↦ ?_⟩
  let S : Finset ℕ+ := m.support
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun s : S ↦ (s : ℕ+)) (fun s : S ↦ φ s)
    Subtype.val_injective (φ.injective.comp Subtype.val_injective)
  have heq : m.embDomain φ.toEmbedding = m.embDomain σ.toEmbedding := by
    rw [embDomain_eq_mapDomain, embDomain_eq_mapDomain]
    refine Finsupp.mapDomain_congr fun s hs ↦ ?_
    exact (hσ ⟨s, hs⟩).symm
  rw [heq]
  exact hf.2 σ m

/-- Every constant power series `C r` has bounded degree (`0`). -/
theorem hasBoundedDegree_C {R : Type*} [Semiring R] (r : R) :
    HasBoundedDegree (C r : MvPowerSeries ℕ+ R) :=
  ⟨0, fun m hm ↦ coeff_C_of_ne_zero (by rintro rfl; simp at hm) r⟩

/-- Bounded-degree formal power series are closed under addition. -/
theorem hasBoundedDegree_add {σ R : Type*} [Semiring R] {f g : MvPowerSeries σ R}
    (hf : HasBoundedDegree f) (hg : HasBoundedDegree g) : HasBoundedDegree (f + g) := by
  obtain ⟨N₁, hN₁⟩ := hf
  obtain ⟨N₂, hN₂⟩ := hg
  exact ⟨max N₁ N₂, fun m hm ↦ by
    change coeff m (f + g) = 0
    rw [map_add, show coeff m f = 0 from hN₁ m (lt_of_le_of_lt (le_max_left _ _) hm),
      show coeff m g = 0 from hN₂ m (lt_of_le_of_lt (le_max_right _ _) hm), add_zero]⟩

/-- Bounded-degree formal power series are closed under Cauchy multiplication. -/
theorem hasBoundedDegree_mul {σ R : Type*} [Semiring R] {f g : MvPowerSeries σ R}
    (hf : HasBoundedDegree f) (hg : HasBoundedDegree g) : HasBoundedDegree (f * g) := by
  classical
  obtain ⟨N₁, hN₁⟩ := hf
  obtain ⟨N₂, hN₂⟩ := hg
  refine ⟨N₁ + N₂, fun m hm ↦ ?_⟩
  change coeff m (f * g) = 0
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hsum : p.1.degree + p.2.degree = m.degree := by
    rw [← map_add, Finset.mem_antidiagonal.mp hp]
  by_cases h1 : N₁ < p.1.degree
  · rw [show coeff p.1 f = 0 from hN₁ p.1 h1, zero_mul]
  · have h2 : N₂ < p.2.degree := by omega
    rw [show coeff p.2 g = 0 from hN₂ p.2 h2, mul_zero]

private theorem embDomain_inv_coeff_C {R : Type*} [Semiring R] (e : ℕ+ ↪ ℕ+)
    (m : ℕ+ →₀ ℕ) (r : R) : coeff (m.embDomain e) (C r : MvPowerSeries ℕ+ R) = coeff m (C r) := by
  classical
  rw [coeff_C, coeff_C]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 (embDomain_eq_zero.mp h1))
  · exact False.elim (h1 (by rw [h2, embDomain_zero]))
  · rfl

/-- Invariance of coefficients under `Finsupp.embDomain e` is preserved by multiplication. -/
theorem embDomain_inv_coeff_mul {R : Type*} [CommSemiring R] (e : ℕ+ ↪ ℕ+)
    {f g : MvPowerSeries ℕ+ R}
    (hf : ∀ m : ℕ+ →₀ ℕ, coeff (m.embDomain e) f = coeff m f)
    (hg : ∀ m : ℕ+ →₀ ℕ, coeff (m.embDomain e) g = coeff m g)
    (m : ℕ+ →₀ ℕ) : coeff (m.embDomain e) (f * g) = coeff m (f * g) := by
  classical
  rw [coeff_mul, coeff_mul, ← Finsupp.image_prodMap_embDomain_antidiagonal e m,
    Finset.sum_image (Prod.map_injective.mpr ⟨embDomain_injective e, embDomain_injective e⟩).injOn]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  dsimp only [Prod.map]
  rw [hf p.1, hg p.2]

/-- The `R`-subalgebra `QSym_R` of quasisymmetric formal power series in `MvPowerSeries ℕ+ R`. -/
@[expose]
def quasisymmetricSubalgebra (R : Type*) [CommSemiring R] : Subalgebra R (MvPowerSeries ℕ+ R) where
  carrier := { f : MvPowerSeries ℕ+ R | IsQuasisymmetric f }
  mul_mem' {a b} ha hb := ⟨hasBoundedDegree_mul ha.1 hb.1,
    fun φ m ↦ embDomain_inv_coeff_mul φ.toEmbedding (ha.2 φ) (hb.2 φ) m⟩
  add_mem' {a b} ha hb := ⟨hasBoundedDegree_add ha.1 hb.1,
    fun φ m ↦ by simp only [map_add, ha.2 φ m, hb.2 φ m]⟩
  algebraMap_mem' r := by
    rw [← c_eq_algebraMap]
    exact ⟨hasBoundedDegree_C r, fun φ m ↦ embDomain_inv_coeff_C φ.toEmbedding m r⟩

@[simp]
theorem mem_quasisymmetricSubalgebra_iff {R : Type*} [CommSemiring R] (f : MvPowerSeries ℕ+ R) :
    f ∈ quasisymmetricSubalgebra R ↔ IsQuasisymmetric f := Iff.rfl

/-- The `R`-subalgebra `Λ_R` of bounded-degree symmetric formal power series in
`MvPowerSeries ℕ+ R`. -/
@[expose]
def boundedSymmSubalgebra (R : Type*) [CommSemiring R] : Subalgebra R (MvPowerSeries ℕ+ R) where
  carrier := { f : MvPowerSeries ℕ+ R | IsBoundedSymm f }
  mul_mem' {a b} ha hb := ⟨hasBoundedDegree_mul ha.1 hb.1,
    fun σ m ↦ embDomain_inv_coeff_mul σ.toEmbedding (ha.2 σ) (hb.2 σ) m⟩
  add_mem' {a b} ha hb := ⟨hasBoundedDegree_add ha.1 hb.1,
    fun σ m ↦ by simp only [map_add, ha.2 σ m, hb.2 σ m]⟩
  algebraMap_mem' r := by
    rw [← c_eq_algebraMap]
    exact ⟨hasBoundedDegree_C r, fun σ m ↦ embDomain_inv_coeff_C σ.toEmbedding m r⟩

@[simp]
theorem mem_symmetricSubalgebra_iff {R : Type*} [CommSemiring R] (f : MvPowerSeries ℕ+ R) :
    f ∈ boundedSymmSubalgebra R ↔ IsBoundedSymm f := Iff.rfl

/-- Every bounded-degree symmetric power series is quasisymmetric:
`boundedSymmSubalgebra R ≤ quasisymmetricSubalgebra R`. -/
theorem symmetricSubalgebra_le_quasisymmetricSubalgebra (R : Type*) [CommSemiring R] :
    boundedSymmSubalgebra R ≤ quasisymmetricSubalgebra R :=
  fun _ hf ↦ IsBoundedSymm.isQuasisymmetric hf

end Subalgebras

section FundamentalSeries

/-- Canonical bijection between descent subsets `I : Finset (Fin (n - 1))` and compositions of
`n`. -/
@[expose]
def compOfDescentSet (n : ℕ) : Finset (Fin (n - 1)) ≃ Composition n :=
  (compositionAsSetEquiv n).symm.trans (compositionEquiv n).symm

/-- Unfolding lemma for `PaperLib.MvPowerSeries.compOfDescentSet`. -/
theorem compOfDescentSet_def (n : ℕ) :
    compOfDescentSet n = (compositionAsSetEquiv n).symm.trans (compositionEquiv n).symm := rfl

/-- Predicate on `i : Fin n → ℕ+` expressing weak monotonicity with strict increase at every
descent position `p ∈ I`. -/
@[expose]
def DescentCompatiblePSeq (n : ℕ) (I : Finset (Fin (n - 1))) (i : Fin n → ℕ+) : Prop :=
  Monotone i ∧ ∀ p ∈ I, i ⟨p.1, by omega⟩ < i ⟨p.1 + 1, by omega⟩

@[grind =]
theorem descentCompatiblePSeq_iff {n : ℕ} {I : Finset (Fin (n - 1))} {i : Fin n → ℕ+} :
    DescentCompatiblePSeq n I i ↔
      Monotone i ∧ ∀ p ∈ I, i ⟨p.1, by omega⟩ < i ⟨p.1 + 1, by omega⟩ := Iff.rfl

/-- Gessel's fundamental quasisymmetric formal power series `L_{I, n}` indexed by `n : ℕ` and
descent set `I : Finset (Fin (n - 1))`. -/
@[expose]
noncomputable def fundamentalQSymSeries (R : Type*) [CommSemiring R] (n : ℕ)
    (I : Finset (Fin (n - 1))) : MvPowerSeries ℕ+ R :=
  lsum fun i : { i : Fin n → ℕ+ // DescentCompatiblePSeq n I i } ↦ ∏ k : Fin n, X (i.1 k)

/-- Unfolding lemma for `PaperLib.MvPowerSeries.fundamentalQSymSeries`. -/
theorem fundamentalQSymSeries_def (R : Type*) [CommSemiring R] (n : ℕ)
    (I : Finset (Fin (n - 1))) :
    fundamentalQSymSeries R n I =
      lsum fun i : { i : Fin n → ℕ+ // DescentCompatiblePSeq n I i } ↦
        ∏ k : Fin n, X (i.1 k) := rfl

/-- Gessel's fundamental quasisymmetric formal power series `L_α` indexed by a composition `α`
of `n`. -/
@[expose]
noncomputable def fundamentalQSymComp (R : Type*) [CommSemiring R] {n : ℕ} (α : Composition n) :
    MvPowerSeries ℕ+ R :=
  fundamentalQSymSeries R n ((compOfDescentSet n).symm α)

/-- Unfolding lemma for `PaperLib.MvPowerSeries.fundamentalQSymComp`. -/
theorem fundamentalQSymComp_def (R : Type*) [CommSemiring R] {n : ℕ} (α : Composition n) :
    fundamentalQSymComp R α = fundamentalQSymSeries R n ((compOfDescentSet n).symm α) := rfl

/-- Indexing Gessel's fundamental series by `compOfDescentSet n I` recovers `L_{I, n}`. -/
@[simp]
theorem fundamentalQSymComp_compOfDescentSet (R : Type*) [CommSemiring R] (n : ℕ)
    (I : Finset (Fin (n - 1))) :
    fundamentalQSymComp R (compOfDescentSet n I) = fundamentalQSymSeries R n I := by
  rw [fundamentalQSymComp_def, Equiv.symm_apply_apply]

/-- The monomial family defining `fundamentalQSymSeries R n I` is locally finite. -/
theorem summableFamily_fundamentalQSymSeries (R : Type*) [CommSemiring R] (n : ℕ)
    (I : Finset (Fin (n - 1))) :
    SummableFamily (fun i : { i : Fin n → ℕ+ // DescentCompatiblePSeq n I i } ↦
      ∏ k : Fin n, (X (i.1 k) : MvPowerSeries ℕ+ R)) := by
  simpa using summableFamily_smul_prod_X (R := R) (V := Fin n) Subtype.val Subtype.val_injective
    (fun _ ↦ (1 : R))

/-- In degree `0`, `fundamentalQSymSeries R 0 I = 1`. -/
@[simp]
theorem fundamentalQSymSeries_zero (R : Type*) [CommSemiring R] (I : Finset (Fin (0 - 1))) :
    fundamentalQSymSeries R 0 I = 1 := by
  have : Unique { i : Fin 0 → ℕ+ // DescentCompatiblePSeq 0 I i } :=
    ⟨⟨⟨Fin.elim0, fun a _ _ ↦ Fin.elim0 a, fun j _ ↦ Fin.elim0 j⟩⟩,
      fun ⟨_, _⟩ ↦ Subtype.ext (funext fun x ↦ Fin.elim0 x)⟩
  rw [fundamentalQSymSeries, lsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  simp

/-- `fundamentalQSymSeries R n I` is homogeneous of degree `n`. -/
theorem isHomogeneous_fundamentalQSymSeries (R : Type*) [CommSemiring R] (n : ℕ)
    (I : Finset (Fin (n - 1))) : IsHomogeneous (fundamentalQSymSeries R n I) n := by
  classical
  intro m hm
  rw [fundamentalQSymSeries, coeff_lsum] at hm
  by_contra hdeg
  apply hm
  refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
  rw [prod_X_eq_monomial_pnatSeqWeight, coeff_monomial, ite_eq_right]
  intro heq
  apply hdeg
  have hwt : Finsupp.weight (1 : ℕ+ → ℕ) m = m.degree := by
    rw [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]
    simp only [Pi.one_apply, smul_eq_mul, mul_one]
  rw [hwt, heq, degree_pnatSeqWeight, Fintype.card_fin]

private theorem coeff_fundamentalQSymSeries_eq_toFinset_card (R : Type*) [CommSemiring R] (n : ℕ)
    (I : Finset (Fin (n - 1))) (m : ℕ+ →₀ ℕ)
    (hfin : { i : { i : Fin n → ℕ+ // DescentCompatiblePSeq n I i } |
      pnatSeqWeight i.1 = m }.Finite) :
    coeff m (fundamentalQSymSeries R n I) = (hfin.toFinset.card : R) := by
  classical
  rw [fundamentalQSymSeries, coeff_lsum]
  have hsupp : Function.support
      (fun i : { i : Fin n → ℕ+ // DescentCompatiblePSeq n I i } ↦
        coeff m (∏ k : Fin n, (X (i.1 k) : MvPowerSeries ℕ+ R))) ⊆
      hfin.toFinset := by
    intro i hi
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    rw [Function.mem_support, prod_X_eq_monomial_pnatSeqWeight, coeff_monomial] at hi
    by_contra hne
    exact hi (ite_eq_right (Ne.symm hne))
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hterms : ∀ i ∈ hfin.toFinset,
      coeff m (∏ k : Fin n, (X (i.1 k) : MvPowerSeries ℕ+ R)) = (1 : R) := fun i hi ↦ by
    rw [Set.Finite.mem_toFinset] at hi
    rw [prod_X_eq_monomial_pnatSeqWeight, coeff_monomial, ite_eq_left hi.symm]
  rw [Finset.sum_congr rfl hterms, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Coefficient formula for `fundamentalQSymSeries R n I`. -/
theorem coeff_fundamentalQSymSeries (R : Type*) [CommSemiring R] (n : ℕ)
    (I : Finset (Fin (n - 1))) (m : ℕ+ →₀ ℕ) :
    coeff m (fundamentalQSymSeries R n I) =
      (({ i : { i : Fin n → ℕ+ // DescentCompatiblePSeq n I i } |
        pnatSeqWeight i.1 = m }).ncard : R) := by
  have hfin : { i : { i : Fin n → ℕ+ // DescentCompatiblePSeq n I i } |
      pnatSeqWeight i.1 = m }.Finite :=
    (finite_pnatSeqWeight_eq (Fin n) m).preimage Subtype.val_injective.injOn
  rw [coeff_fundamentalQSymSeries_eq_toFinset_card R n I m hfin, Set.ncard_eq_toFinset_card _ hfin]

/-- `fundamentalQSymSeries R n I` is quasisymmetric. -/
theorem isQuasisymmetric_fundamentalQSymSeries (R : Type*) [CommSemiring R] (n : ℕ)
    (I : Finset (Fin (n - 1))) : IsQuasisymmetric (fundamentalQSymSeries R n I) := by
  classical
  refine ⟨IsHomogeneous.hasBoundedDegree (isHomogeneous_fundamentalQSymSeries R n I),
    fun φ m ↦ ?_⟩
  have hfin₁ : { i : { i : Fin n → ℕ+ // DescentCompatiblePSeq n I i } |
      pnatSeqWeight i.1 = m.embDomain φ.toEmbedding }.Finite :=
    (finite_pnatSeqWeight_eq (Fin n) _).preimage Subtype.val_injective.injOn
  have hfin₂ : { i : { i : Fin n → ℕ+ // DescentCompatiblePSeq n I i } |
      pnatSeqWeight i.1 = m }.Finite :=
    (finite_pnatSeqWeight_eq (Fin n) _).preimage Subtype.val_injective.injOn
  rw [coeff_fundamentalQSymSeries_eq_toFinset_card R n I _ hfin₁,
    coeff_fundamentalQSymSeries_eq_toFinset_card R n I _ hfin₂]
  congr 1
  have hwt_comp : ∀ (f : Fin n → ℕ+),
      pnatSeqWeight (φ ∘ f) = (pnatSeqWeight f).embDomain φ.toEmbedding := fun f ↦ by
    ext t
    rw [pnatSeqWeight_apply, embDomain_apply]
    by_cases ht : ∃ a, φ.toEmbedding a = t
    · rw [dite_eq_left ht]
      have ha_eq : φ ht.choose = t := ht.choose_spec
      rw [pnatSeqWeight_apply]
      congr 1; ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      conv_lhs => rw [← ha_eq]
      exact φ.injective.eq_iff
    · rw [dite_eq_right ht]
      simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _ hv
      exact ht ⟨f v, hv⟩
  refine (Finset.card_bij (fun i _ ↦ ⟨φ ∘ i.1, fun a b hab ↦ φ.monotone (i.2.1 hab),
    fun p hp ↦ φ.lt_iff_lt.mpr (i.2.2 p hp)⟩) ?_ ?_ ?_).symm
  · intro i hi
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi ⊢
    rw [hwt_comp, hi]
  · intro i₁ _ i₂ _ h
    exact Subtype.ext (funext fun k ↦ φ.injective (congrFun (congrArg Subtype.val h) k))
  · intro j hj
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hj
    have hin : ∀ k : Fin n, j.1 k ∈ Set.range φ := fun k ↦ by
      have hpos : 0 < (pnatSeqWeight j.1) (j.1 k) := by
        rw [pnatSeqWeight_apply, Finset.card_pos]
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩⟩
      rw [hj] at hpos
      by_contra hnot
      rw [embDomain_of_notMem_range _ _ _ hnot] at hpos
      omega
    let f : Fin n → ℕ+ := fun k ↦ (hin k).choose
    have hf : φ ∘ f = j.1 := funext fun k ↦ (hin k).choose_spec
    have hf_des : DescentCompatiblePSeq n I f :=
      ⟨fun a b hab ↦ φ.le_iff_le.mp (by
        simpa only [← Function.comp_apply (f := φ), hf] using j.2.1 hab),
        fun p hp ↦ φ.lt_iff_lt.mp (by
          change φ (f ⟨p.1, by omega⟩) < φ (f ⟨p.1 + 1, by omega⟩)
          simpa only [← Function.comp_apply (f := φ), hf] using j.2.2 p hp)⟩
    refine ⟨⟨f, hf_des⟩, ?_, Subtype.ext hf⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rw [← embDomain_inj (f := φ.toEmbedding), ← hwt_comp f, hf, hj]

/-- `fundamentalQSymSeries R n I` belongs to `quasisymmetricSubalgebra R`. -/
theorem fundamentalQSymSeries_mem_quasisymmetricSubalgebra (R : Type*) [CommSemiring R] (n : ℕ)
    (I : Finset (Fin (n - 1))) :
    fundamentalQSymSeries R n I ∈ quasisymmetricSubalgebra R :=
  isQuasisymmetric_fundamentalQSymSeries R n I

/-- Semiring homomorphisms preserve `fundamentalQSymSeries`. -/
theorem map_fundamentalQSymSeries {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (n : ℕ) (I : Finset (Fin (n - 1))) :
    _root_.MvPowerSeries.map φ (fundamentalQSymSeries R n I) = fundamentalQSymSeries S n I := by
  rw [fundamentalQSymSeries, map_lsum φ (summableFamily_fundamentalQSymSeries R n I),
    fundamentalQSymSeries]
  congr 1; funext i
  rw [map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ map_X φ (i.1 k)

/-- Restricting `fundamentalQSymSeries R n I` to the first `d` variables matches
`DualEquivalence.fundamentalQSym R d n I`. -/
theorem coeff_fundamentalQSymSeries_fin (R : Type*) [CommSemiring R] (d n : ℕ)
    (I : Finset (Fin (n - 1))) (e : Fin d →₀ ℕ) :
    coeff (e.embDomain ⟨fun r : Fin d ↦ r.1.succPNat,
      fun _ _ h ↦ Fin.ext (Nat.succ.inj (congrArg PNat.val h))⟩)
      (fundamentalQSymSeries R n I) =
      (DualEquivalence.fundamentalQSym R d n I).coeff e := by
  classical
  let emb : Fin d ↪ ℕ+ := ⟨fun r : Fin d ↦ r.1.succPNat,
    fun _ _ h ↦ Fin.ext (Nat.succ.inj (congrArg PNat.val h))⟩
  have hemb_val : ∀ r : Fin d, (emb r : ℕ) = r.1 + 1 := fun _ ↦ rfl
  have hfin_e : { i : { i : Fin n → ℕ+ // DescentCompatiblePSeq n I i } |
      pnatSeqWeight i.1 = e.embDomain emb }.Finite :=
    (finite_pnatSeqWeight_eq (Fin n) (e.embDomain emb)).preimage Subtype.val_injective.injOn
  rw [coeff_fundamentalQSymSeries_eq_toFinset_card R n I (e.embDomain emb) hfin_e,
    DualEquivalence.coeff_fundamentalQSym]
  congr 1
  have hwt : ∀ f : Fin n → Fin d,
      pnatSeqWeight (emb ∘ f) = (DualEquivalence.seqWeight f).embDomain emb := fun f ↦ by
    ext j
    rw [pnatSeqWeight_apply, embDomain_apply]
    by_cases h : ∃ a, emb a = j
    · rw [dite_eq_left h]
      have ha_eq : emb h.choose = j := h.choose_spec
      rw [DualEquivalence.seqWeight_apply]
      congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      conv_lhs => rw [← ha_eq]
      exact emb.injective.eq_iff
    · rw [dite_eq_right h]
      simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ hk; exact h ⟨f k, hk⟩
  have hin_range : ∀ (i : { i : Fin n → ℕ+ // DescentCompatiblePSeq n I i }),
      pnatSeqWeight i.1 = e.embDomain emb → ∀ k : Fin n, (i.1 k : ℕ) ≤ d := by
    intro i hi k
    have hpos : 0 < e.embDomain emb (i.1 k) := by
      rw [← hi, pnatSeqWeight_apply, Finset.card_pos]
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩⟩
    by_contra hnot
    have hnot_rng : i.1 k ∉ Set.range emb := by
      rintro ⟨r, hr⟩
      have hr1 : (i.1 k : ℕ) = r.1 + 1 := (congrArg PNat.val hr.symm).trans (hemb_val r)
      omega
    rw [embDomain_of_notMem_range _ _ _ hnot_rng] at hpos
    omega
  refine Finset.card_bij (s := hfin_e.toFinset)
    (fun i hi ↦ fun k ↦ (⟨(i.1 k : ℕ) - 1, by
      have hk := hin_range i ((Set.Finite.mem_toFinset _).mp hi) k
      have hpos : 0 < (i.1 k : ℕ) := (i.1 k).pos
      omega⟩ : Fin d)) ?_ ?_ ?_
  · intro i hi
    have hi' : pnatSeqWeight i.1 = e.embDomain emb := (Set.Finite.mem_toFinset _).mp hi
    have hle : ∀ k : Fin n, (i.1 k : ℕ) ≤ d := hin_range i hi'
    have heq_emb : (emb ∘ fun k ↦ (⟨(i.1 k : ℕ) - 1, by
        have := hle k; have hpos : 0 < (i.1 k : ℕ) := (i.1 k).pos; omega⟩ : Fin d)) = i.1 := by
      funext k; apply PNat.eq
      rw [Function.comp_apply, hemb_val]
      have hpos : 0 < (i.1 k : ℕ) := (i.1 k).pos
      change ((i.1 k : ℕ) - 1) + 1 = (i.1 k : ℕ)
      omega
    rw [Finset.mem_filter, DualEquivalence.mem_descentCompatibleSeqs_iff]
    refine ⟨⟨fun a b hab ↦ Fin.le_def.mpr ?_, fun p hp ↦ Fin.lt_def.mpr ?_⟩, ?_⟩
    · have hmon : (i.1 a : ℕ) ≤ (i.1 b : ℕ) := i.2.1 hab
      change (i.1 a : ℕ) - 1 ≤ (i.1 b : ℕ) - 1
      omega
    · have hlt : (i.1 ⟨p.1, by omega⟩ : ℕ) < (i.1 ⟨p.1 + 1, by omega⟩ : ℕ) := i.2.2 p hp
      have h1 : 0 < (i.1 ⟨p.1, by omega⟩ : ℕ) := (i.1 ⟨p.1, by omega⟩).pos
      have h2 : 0 < (i.1 ⟨p.1 + 1, by omega⟩ : ℕ) := (i.1 ⟨p.1 + 1, by omega⟩).pos
      change (i.1 ⟨p.1, by omega⟩ : ℕ) - 1 < (i.1 ⟨p.1 + 1, by omega⟩ : ℕ) - 1
      omega
    · apply embDomain_injective emb
      rw [← hwt, heq_emb]
      exact hi'
  · intro i₁ _ i₂ _ h
    apply Subtype.ext; funext k; apply PNat.eq
    have h1 : 0 < (i₁.1 k : ℕ) := (i₁.1 k).pos
    have h2 : 0 < (i₂.1 k : ℕ) := (i₂.1 k).pos
    have hk : (i₁.1 k : ℕ) - 1 = (i₂.1 k : ℕ) - 1 := congrArg Fin.val (congrFun h k)
    omega
  · intro f hf
    rw [Finset.mem_filter, DualEquivalence.mem_descentCompatibleSeqs_iff] at hf
    have hf_des : DescentCompatiblePSeq n I (emb ∘ f) :=
      ⟨fun a b hab ↦ show ((f a).1.succPNat : ℕ) ≤ (f b).1.succPNat by
        simpa using Nat.succ_le_succ (Fin.le_def.mp (hf.1.1 hab)),
        fun p hp ↦ show ((f ⟨p.1, by omega⟩).1.succPNat : ℕ) <
          (f ⟨p.1 + 1, by omega⟩).1.succPNat by
          simpa using Nat.succ_lt_succ (Fin.lt_def.mp (hf.1.2 p hp))⟩
    refine ⟨⟨emb ∘ f, hf_des⟩, ?_, ?_⟩
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      rw [hwt, hf.2]
    · funext k; ext
      change (emb (f k) : ℕ) - 1 = (f k : ℕ)
      rw [hemb_val]; omega

end FundamentalSeries

section PrincipalEvalAndWitnesses

/-- Principal evaluation `ζ(f) = ∑ᶠ k, coeff (Finsupp.single 1 k) f` at `(1, 0, 0, …)` for
power series of bounded degree. -/
@[expose]
noncomputable def zetaBounded {R : Type*} [AddCommMonoid R] (f : MvPowerSeries ℕ+ R) : R :=
  ∑ᶠ k : ℕ, f (Finsupp.single 1 k)

/-- Unfolding lemma for `PaperLib.MvPowerSeries.zetaBounded`. -/
theorem zetaBounded_def {R : Type*} [AddCommMonoid R] (f : MvPowerSeries ℕ+ R) :
    zetaBounded f = ∑ᶠ k : ℕ, f (Finsupp.single 1 k) := rfl

private theorem finite_single_one_ne_zero {R : Type*} [Zero R] {f : MvPowerSeries ℕ+ R}
    (hf : HasBoundedDegree f) : { k : ℕ | f (Finsupp.single 1 k) ≠ 0 }.Finite := by
  obtain ⟨N, hN⟩ := hf
  refine (Set.finite_Iic N).subset fun k hk ↦ ?_
  rw [Set.mem_Iic]
  by_contra hlt
  push Not at hlt
  exact hk (hN (Finsupp.single 1 k) (by simpa using hlt))

/-- Principal evaluation `zetaBounded` is multiplicative on power series of bounded degree. -/
theorem zetaBounded_mul {R : Type*} [CommSemiring R] {f g : MvPowerSeries ℕ+ R}
    (hf : HasBoundedDegree f) (hg : HasBoundedDegree g) :
    zetaBounded (f * g) = zetaBounded f * zetaBounded g := by
  classical
  obtain ⟨N₁, hN₁⟩ := hf
  obtain ⟨N₂, hN₂⟩ := hg
  have hfg : ∀ m : ℕ+ →₀ ℕ, N₁ + N₂ < m.degree → coeff m (f * g) = 0 := by
    intro m hm
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hsum : p.1.degree + p.2.degree = m.degree := by
      rw [← map_add, Finset.mem_antidiagonal.mp hp]
    by_cases h1 : N₁ < p.1.degree
    · rw [show coeff p.1 f = 0 from hN₁ p.1 h1, zero_mul]
    · have h2 : N₂ < p.2.degree := by omega
      rw [show coeff p.2 g = 0 from hN₂ p.2 h2, mul_zero]
  have hsum_f : zetaBounded f = ∑ k ∈ Finset.range (N₁ + 1), coeff (Finsupp.single 1 k) f := by
    rw [zetaBounded]
    refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    exact hk (hN₁ (Finsupp.single 1 k) (by simp; omega))
  have hsum_g : zetaBounded g = ∑ k ∈ Finset.range (N₂ + 1), coeff (Finsupp.single 1 k) g := by
    rw [zetaBounded]
    refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    exact hk (hN₂ (Finsupp.single 1 k) (by simp; omega))
  have hsum_fg : zetaBounded (f * g) =
      ∑ k ∈ Finset.range (N₁ + N₂ + 1), coeff (Finsupp.single 1 k) (f * g) := by
    rw [zetaBounded]
    refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    exact hk (hfg (Finsupp.single 1 k) (by simp; omega))
  have hcoeff_single : ∀ k : ℕ, coeff (Finsupp.single (1 : ℕ+) k) (f * g) =
      ∑ p ∈ Finset.antidiagonal k,
        coeff (Finsupp.single 1 p.1) f * coeff (Finsupp.single 1 p.2) g := by
    intro k
    rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
    rfl
  rw [hsum_fg, hsum_f, hsum_g]
  simp_rw [hcoeff_single]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  let S : Finset (ℕ × ℕ) := Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1)
  have hL : (∑ k ∈ Finset.range (N₁ + N₂ + 1), ∑ p ∈ Finset.antidiagonal k,
      coeff (Finsupp.single 1 p.1) f * coeff (Finsupp.single 1 p.2) g) =
      ∑ p ∈ (Finset.range (N₁ + N₂ + 1)).sigma Finset.antidiagonal,
        coeff (Finsupp.single 1 p.2.1) f * coeff (Finsupp.single 1 p.2.2) g := by
    rw [Finset.sum_sigma']
  have hR : (∑ a ∈ Finset.range (N₁ + 1), ∑ b ∈ Finset.range (N₂ + 1),
      coeff (Finsupp.single 1 a) f * coeff (Finsupp.single 1 b) g) =
      ∑ p ∈ S, coeff (Finsupp.single 1 p.1) f * coeff (Finsupp.single 1 p.2) g :=
    (Finset.sum_product' (Finset.range (N₁ + 1)) (Finset.range (N₂ + 1)) _).symm
  rw [hL, hR]
  refine Finset.sum_bij_ne_zero (fun p _ _ ↦ p.2) ?_ ?_ ?_ ?_
  · rintro ⟨k, a, b⟩ _ hnz
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    dsimp only at hnz ⊢
    constructor <;> by_contra hge
    · exact hnz (by
        rw [show coeff (Finsupp.single 1 a) f = 0 from hN₁ _ (by simp; omega), zero_mul])
    · exact hnz (by
        rw [show coeff (Finsupp.single 1 b) g = 0 from hN₂ _ (by simp; omega), mul_zero])
  · rintro ⟨k₁, a₁, b₁⟩ h₁ _ ⟨k₂, a₂, b₂⟩ h₂ _ heq
    have hk₁ : a₁ + b₁ = k₁ := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp h₁).2
    have hk₂ : a₂ + b₂ = k₂ := Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp h₂).2
    rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
    have : k₁ = k₂ := hk₁.symm.trans hk₂
    subst this; rfl
  · rintro ⟨a, b⟩ hab hnz
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hab
    have hlt : a + b < N₁ + N₂ + 1 := by omega
    refine ⟨⟨a + b, (a, b)⟩, Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr hlt, Finset.mem_antidiagonal.mpr rfl⟩, hnz, rfl⟩
  · rintro ⟨_, _, _⟩ _ _; rfl

/-- Principal specialization algebra homomorphism `ζ : quasisymmetricSubalgebra R →ₐ[R] R`,
sending `f` to `f(1, 0, 0, …)`. -/
@[expose]
noncomputable def zetaAlgHom (R : Type*) [CommSemiring R] : quasisymmetricSubalgebra R →ₐ[R] R where
  toFun f := zetaBounded f.1
  map_one' := by
    change (∑ᶠ k : ℕ, coeff (Finsupp.single (1 : ℕ+) k) (1 : MvPowerSeries ℕ+ R)) = 1
    rw [finsum_eq_single _ 0]
    · simp only [Finsupp.single_zero, coeff_zero_one]
    · intro k hk
      classical rw [coeff_one, ite_eq_right]
      intro heq
      exact hk (by simpa using congrArg (fun m : ℕ+ →₀ ℕ ↦ m 1) heq)
  map_mul' f g := zetaBounded_mul f.2.1 g.2.1
  map_zero' := by
    change (∑ᶠ _ : ℕ, (0 : R)) = 0
    simp
  map_add' f g := by
    change (∑ᶠ k : ℕ, (f.1 (Finsupp.single 1 k) + g.1 (Finsupp.single 1 k))) =
      (∑ᶠ k : ℕ, f.1 (Finsupp.single 1 k)) + ∑ᶠ k : ℕ, g.1 (Finsupp.single 1 k)
    exact finsum_add_distrib (finite_single_one_ne_zero f.2.1) (finite_single_one_ne_zero g.2.1)
  commutes' r := by
    change (∑ᶠ k : ℕ, coeff (Finsupp.single (1 : ℕ+) k) (algebraMap R (MvPowerSeries ℕ+ R) r)) = r
    rw [← c_eq_algebraMap, finsum_eq_single _ 0]
    · simp only [Finsupp.single_zero, coeff_zero_C]
    · intro k hk
      exact coeff_C_of_ne_zero (fun heq ↦ hk (by
        have h1 := congrArg (fun m : ℕ+ →₀ ℕ ↦ m 1) heq
        simpa using h1)) r

/-- Evaluation of `zetaAlgHom` via `zetaBounded`. -/
theorem zetaAlgHom_apply {R : Type*} [CommSemiring R] (f : quasisymmetricSubalgebra R) :
    zetaAlgHom R f = zetaBounded f.1 := rfl

/-- Principal evaluation of Gessel's fundamental quasisymmetric series: `ζ(L_{I, n}) = 1` if
`I = ∅` and `0` otherwise. -/
@[simp]
theorem zetaAlgHom_fundamentalQSymSeries (R : Type*) [CommSemiring R] (n : ℕ)
    (I : Finset (Fin (n - 1))) :
    zetaAlgHom R ⟨fundamentalQSymSeries R n I,
      fundamentalQSymSeries_mem_quasisymmetricSubalgebra R n I⟩ =
      if I = ∅ then 1 else 0 := by
  classical
  rw [zetaAlgHom_apply, zetaBounded]
  rw [finsum_eq_single (fun k ↦ (fundamentalQSymSeries R n I) (Finsupp.single 1 k)) n]
  · change coeff (Finsupp.single 1 n) (fundamentalQSymSeries R n I) = if I = ∅ then 1 else 0
    have hfin_n : { i : { i : Fin n → ℕ+ // DescentCompatiblePSeq n I i } |
        pnatSeqWeight i.1 = Finsupp.single 1 n }.Finite :=
      (finite_pnatSeqWeight_eq (Fin n) (Finsupp.single 1 n)).preimage Subtype.val_injective.injOn
    rw [coeff_fundamentalQSymSeries_eq_toFinset_card R n I _ hfin_n]
    by_cases hI : I = ∅
    · subst hI
      rw [ite_eq_left rfl]
      have hcard : hfin_n.toFinset.card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨⟨fun _ ↦ 1, fun _ _ _ ↦ le_rfl, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩, ?_⟩
        ext i
        simp only [Finset.mem_singleton, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        constructor
        · intro hi
          ext k
          have h1 : pnatSeqWeight i.1 1 = n := by rw [hi, Finsupp.single_eq_same]
          have hcard1 :
              (Finset.univ.filter fun v : Fin n ↦ i.1 v = 1).card = Fintype.card (Fin n) := by
            simpa [pnatSeqWeight_apply] using h1
          have hall := Finset.eq_univ_of_card _ hcard1
          have hk := Finset.mem_univ k
          rw [← hall, Finset.mem_filter] at hk
          exact hk.2
        · intro hi
          subst hi
          ext j
          rw [pnatSeqWeight_apply, Finsupp.single_apply]
          by_cases hj : (1 : ℕ+) = j
          · subst hj; simp
          · simp [hj]
      rw [hcard, Nat.cast_one]
    · rw [ite_eq_right hI]
      have hcard : hfin_n.toFinset.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro i hi
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi
        obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hI
        have hlt := i.2.2 p hp
        have h1 : ∀ k : Fin n, i.1 k = 1 := fun k ↦ by
          have hcard1 : (Finset.univ.filter fun v : Fin n ↦ i.1 v = 1).card =
              Fintype.card (Fin n) := by
            have := congrArg (fun m : ℕ+ →₀ ℕ ↦ m 1) hi
            simpa [pnatSeqWeight_apply] using this
          have hall := Finset.eq_univ_of_card _ hcard1
          have hk := Finset.mem_univ k
          rw [← hall, Finset.mem_filter] at hk
          exact hk.2
        rw [h1 _, h1 _] at hlt
        exact lt_irrefl (1 : ℕ+) hlt
      rw [hcard, Nat.cast_zero]
  · intro k hk
    change coeff (Finsupp.single 1 k) (fundamentalQSymSeries R n I) = 0
    exact IsHomogeneous.coeff_eq_zero (isHomogeneous_fundamentalQSymSeries R n I)
      (by simpa using hk)

/-- Concrete separation witness: over any nontrivial `R`, `L_{\{0\}, 3}` is quasisymmetric but
not bounded-degree symmetric (`∉ boundedSymmSubalgebra R`). -/
theorem not_isSymmetric_fundamentalQSymSeries_three (R : Type*) [CommSemiring R] [Nontrivial R] :
    ¬ IsBoundedSymm (fundamentalQSymSeries R 3 {0}) := by
  intro hsym
  let τ : Equiv.Perm ℕ+ := Equiv.swap 1 2
  let m : ℕ+ →₀ ℕ := Finsupp.single 1 2 + Finsupp.single 2 1
  have hinv := hsym.2 τ m
  have hmτ : m.embDomain τ.toEmbedding = Finsupp.single 1 1 + Finsupp.single 2 2 := by
    simp only [m, embDomain_add, embDomain_single, Equiv.coe_toEmbedding, τ,
      Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
  rw [hmτ] at hinv
  have hc_one : coeff (Finsupp.single 1 1 + Finsupp.single 2 2) (fundamentalQSymSeries R 3 {0}) =
      (1 : R) := by
    have hfin12 : { i : { i : Fin 3 → ℕ+ // DescentCompatiblePSeq 3 {0} i } |
        pnatSeqWeight i.1 = Finsupp.single 1 1 + Finsupp.single 2 2 }.Finite :=
      (finite_pnatSeqWeight_eq (Fin 3) _).preimage Subtype.val_injective.injOn
    rw [coeff_fundamentalQSymSeries_eq_toFinset_card R 3 {0} _ hfin12]
    have hcard : hfin12.toFinset.card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨⟨![1, 2, 2], fun a b hab ↦ ?_, fun p hp ↦ ?_⟩, ?_⟩
      · fin_cases a <;> fin_cases b <;> simp_all [Matrix.cons_val_zero, Matrix.cons_val_one]
      · rw [Finset.mem_singleton] at hp; subst hp; simp
      · ext i
        simp only [Finset.mem_singleton, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        constructor
        · intro hi
          have h1 : (Finset.univ.filter fun v : Fin 3 ↦ i.1 v = 1).card = 1 := by
            have := congrArg (fun m : ℕ+ →₀ ℕ ↦ m 1) hi
            simpa [pnatSeqWeight_apply] using this
          have h01 : (i.1 0 : ℕ) < (i.1 1 : ℕ) := i.2.2 0 (Finset.mem_singleton_self 0)
          have h12 : (i.1 1 : ℕ) ≤ (i.1 2 : ℕ) := i.2.1 (by decide : (1 : Fin 3) ≤ 2)
          have hmem : ∀ v : Fin 3, i.1 v ∈ ({1, 2} : Finset ℕ+) := fun v ↦ by
            have hv : (pnatSeqWeight i.1) (i.1 v) ≠ 0 := by
              rw [pnatSeqWeight_apply, Finset.card_ne_zero]
              exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
            rw [hi] at hv
            by_contra hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            simp [Finsupp.add_apply, Ne.symm hnot.1, Ne.symm hnot.2] at hv
          have hi0 : i.1 0 = 1 := by
            rcases Finset.mem_insert.mp (hmem 0) with h | h
            · exact h
            · rw [Finset.mem_singleton] at h
              exfalso
              have h2 : (i.1 0 : ℕ) = 2 := congrArg PNat.val h
              have hge2 : ∀ v : Fin 3, 2 ≤ (i.1 v : ℕ) := fun v ↦ by
                have hle : (i.1 0 : ℕ) ≤ (i.1 v : ℕ) := i.2.1 (Fin.zero_le v)
                omega
              have he1 : (Finset.univ.filter fun v : Fin 3 ↦ i.1 v = 1) = ∅ :=
                Finset.filter_eq_empty_iff.mpr fun v _ hv ↦ by
                  have := hge2 v
                  have hv1 : (i.1 v : ℕ) = 1 := congrArg PNat.val hv
                  omega
              simp [he1] at h1
          have hi0v : (i.1 0 : ℕ) = 1 := congrArg PNat.val hi0
          have hi1 : i.1 1 = 2 := by
            rcases Finset.mem_insert.mp (hmem 1) with h | h
            · have h1' : (i.1 1 : ℕ) = 1 := congrArg PNat.val h
              omega
            · exact Finset.mem_singleton.mp h
          have hi2 : i.1 2 = 2 := by
            rcases Finset.mem_insert.mp (hmem 2) with h | h
            · have h2' : (i.1 2 : ℕ) = 1 := congrArg PNat.val h
              omega
            · exact Finset.mem_singleton.mp h
          ext v; fin_cases v <;> simp [hi0, hi1, hi2]
        · intro hi; subst hi
          ext j
          rw [pnatSeqWeight_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
          rcases eq_or_ne j 1 with rfl | hj1
          · rw [ite_eq_left rfl, ite_eq_right (by decide), add_zero]
            have hf1 :
                (Finset.univ.filter fun v : Fin 3 ↦ (![1, 2, 2] : Fin 3 → ℕ+) v = 1) = {0} := by
              ext v; fin_cases v <;> simp
            rw [hf1, Finset.card_singleton]
          · rcases eq_or_ne j 2 with rfl | hj2
            · rw [ite_eq_right (Ne.symm hj1), ite_eq_left rfl, zero_add]
              have hf2 :
                  (Finset.univ.filter fun v : Fin 3 ↦ (![1, 2, 2] : Fin 3 → ℕ+) v = 2) =
                    {1, 2} := by
                ext v; fin_cases v <;> simp
              rw [hf2]; decide
            · rw [ite_eq_right (Ne.symm hj1), ite_eq_right (Ne.symm hj2), add_zero,
                Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro v _; fin_cases v
              · exact Ne.symm hj1
              · exact Ne.symm hj2
              · exact Ne.symm hj2
    rw [hcard, Nat.cast_one]
  have hc_zero : coeff m (fundamentalQSymSeries R 3 {0}) = (0 : R) := by
    have hfin_m : { i : { i : Fin 3 → ℕ+ // DescentCompatiblePSeq 3 {0} i } |
        pnatSeqWeight i.1 = m }.Finite :=
      (finite_pnatSeqWeight_eq (Fin 3) m).preimage Subtype.val_injective.injOn
    rw [coeff_fundamentalQSymSeries_eq_toFinset_card R 3 {0} _ hfin_m]
    have hcard : hfin_m.toFinset.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi
      have h1 : (Finset.univ.filter fun v : Fin 3 ↦ i.1 v = 1).card = 2 := by
        have := congrArg (fun w : ℕ+ →₀ ℕ ↦ w 1) hi
        simpa [pnatSeqWeight_apply, m] using this
      have h01 : (i.1 0 : ℕ) < (i.1 1 : ℕ) := i.2.2 0 (Finset.mem_singleton_self 0)
      have h12 : (i.1 1 : ℕ) ≤ (i.1 2 : ℕ) := i.2.1 (by decide : (1 : Fin 3) ≤ 2)
      have hsub : (Finset.univ.filter fun v : Fin 3 ↦ i.1 v = 1) ⊆ {0} := by
        intro v hv
        rw [Finset.mem_filter] at hv
        rw [Finset.mem_singleton]
        have hv1 : (i.1 v : ℕ) = 1 := congrArg PNat.val hv.2
        have hpos0 : 0 < (i.1 0 : ℕ) := (i.1 0).pos
        fin_cases v
        · rfl
        · have h1v : (i.1 1 : ℕ) = 1 := hv1
          omega
        · have h2v : (i.1 2 : ℕ) = 1 := hv1
          omega
      have hle := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hle
      omega
    rw [hcard, Nat.cast_zero]
  rw [hc_one, hc_zero] at hinv
  exact one_ne_zero hinv

/-- Witness that the geometric series `∑_{n ≥ 0} X_1^n` does not have bounded degree when `R` is
nontrivial. -/
theorem not_hasBoundedDegree_geometric (R : Type*) [Semiring R] [Nontrivial R] :
    ¬ HasBoundedDegree (lsum fun n : ℕ ↦ (X 1 : MvPowerSeries ℕ+ R) ^ n) := by
  rintro ⟨N, hN⟩
  have hcoeff : coeff (Finsupp.single 1 (N + 1))
      (lsum fun n : ℕ ↦ (X 1 : MvPowerSeries ℕ+ R) ^ n) = 0 :=
    hN (Finsupp.single 1 (N + 1)) (by simp)
  rw [coeff_lsum, finsum_eq_single _ (N + 1)] at hcoeff
  · rw [X_pow_eq, coeff_monomial_same] at hcoeff
    exact one_ne_zero hcoeff
  · intro n hn
    rw [X_pow_eq, coeff_monomial, ite_eq_right]
    intro heq
    exact hn (by
      have := congrArg (fun m : ℕ+ →₀ ℕ ↦ m 1) heq
      simpa using this.symm)

end PrincipalEvalAndWitnesses

end PaperLib.MvPowerSeries
