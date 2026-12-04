/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.MutualInformation.SubmodularInformation.MultiSet

/-!
# Multivariate Information Measures: Dual Total Correlation and O-Information

Abstract polymatroid and discrete random-variable formulations of Watanabe's total correlation,
Han's dual total correlation, Rosas–Mediano–Gastpar–Jensen O-information, and McGill's 3-way
and conditional interaction information, together with the interaction-information telescoping
decomposition and cardinality bounds for O-information, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `InformationTheory.submodDualTotalCorr`, `InformationTheory.submodOInformation`,
  `InformationTheory.submodCondInteractionInfo`, `InformationTheory.submodInteractionInfo`:
  dual total correlation, O-information, conditional 3-way interaction information, and
  unconditional 3-way interaction information for real-valued set functions `Finset I → ℝ`.
* `InformationTheory.totalCorrReal`, `InformationTheory.dualTotalCorrReal`,
  `InformationTheory.oInformationReal`: specializations to probability measures on finite product
  spaces.
* `InformationTheory.totalCorrRVReal`, `InformationTheory.dualTotalCorrRVReal`,
  `InformationTheory.oInformationRVReal`, `InformationTheory.interactionInfoRVReal`,
  `InformationTheory.condInteractionInfoRVReal`: specializations to families of discrete random
  variables.

## Main results

* `InformationTheory.submodDualTotalCorr_eq`, `InformationTheory.submodDualTotalCorr_nonneg`,
  `InformationTheory.submodDualTotalCorr_le_of_monotone`: expanded formula, polymatroid
  nonnegativity, and monotone upper bound for dual total correlation.
* `InformationTheory.submodOInformation_eq`, `InformationTheory.submodOInformation_pair`:
  expanded entropy formula and vanishing of O-information on pairs.
* `InformationTheory.submodCondInteractionInfo_comm_left_right`,
  `InformationTheory.submodCondInteractionInfo_comm_mid_right`,
  `InformationTheory.submodCondInteractionInfo_bounds`,
  `InformationTheory.submodInteractionInfo_eq_sub`,
  `InformationTheory.submodInteractionInfo_union_right_sub`,
  `InformationTheory.submodInteractionInfo_bounds`: symmetry, chain rule, and polymatroid range
  bounds for 3-way interaction information.
* `InformationTheory.submodOInformation_fin_eq_sum_interactionInfo`,
  `InformationTheory.submodOInformation_bounds`: telescoping decomposition of O-information into
  sequential 3-way interaction informations and polymatroid range bounds.
* `InformationTheory.totalCorrReal_nonneg`, `InformationTheory.dualTotalCorrReal_nonneg`,
  `InformationTheory.oInformationReal_eq`, `InformationTheory.oInformationReal_bounds`,
  `InformationTheory.oInformationRVReal_eq`,
  `InformationTheory.oInformationRVReal_eq_oInformationReal_map`: nonnegativity, range bounds, and
  measurable pushforward bridge for measures and discrete random variables.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory* (2006), Wiley-Interscience,
  Hoboken, NJ, Ch. 2 and Ch. 17, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*
  (2011), Cambridge University Press, Ch. 1–3, ISBN 978-0-521-19681-9.
* S. Watanabe, *Information theoretical analysis of multivariate correlation*, IBM J. Res.
  Develop. **4** (1960), no. 1, 66–82.
* T. S. Han, *Nonnegative entropy measures of multivariate symmetric correlations*, Inform. and
  Control **36** (1978), no. 2, 133–156.
* W. J. McGill, *Multivariate information transmission*, Psychometrika **19** (1954), 97–116.
* S. Fujishige, *Polymatroidal dependence structure of a set of random variables*, Inform. and
  Control **39** (1978), no. 1, 55–72.
* F. E. Rosas, P. A. M. Mediano, M. Gastpar, and H. J. Jensen, *Quantifying high-order
  interdependencies via multivariate extensions of the mutual information*, Phys. Rev. E **100**
  (2019), 032305.

## Tags

multivariate information, total correlation, dual total correlation, O-information,
interaction information, polymatroid, Shannon entropy
-/

public section

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace InformationTheory

open PaperLib.InformationTheory

section SetFunctionMeasures

variable {I : Type*}

/-- Han's dual total correlation
$\mathrm{DTC}_f(S) = f(S) - \sum_{i \in S} (f(S) - f(S \setminus \{i\}))$
of a subset $S \subseteq I$ for a set function $f : \mathrm{Finset}\, I \to \mathbb{R}$. -/
@[expose] def submodDualTotalCorr [DecidableEq I] (f : Finset I → ℝ) (S : Finset I) : ℝ :=
  f S - ∑ i ∈ S, (f S - f (S.erase i))

/-- Definitional unfolding of `submodDualTotalCorr`. -/
lemma submodDualTotalCorr_def [DecidableEq I] (f : Finset I → ℝ) (S : Finset I) :
    submodDualTotalCorr f S = f S - ∑ i ∈ S, (f S - f (S.erase i)) := rfl

/-- Expanded form $\mathrm{DTC}_f(S) = (1 - |S|) f(S) + \sum_{i \in S} f(S \setminus \{i\})$. -/
theorem submodDualTotalCorr_eq [DecidableEq I] (f : Finset I → ℝ) (S : Finset I) :
    submodDualTotalCorr f S = (1 - (S.card : ℝ)) * f S + ∑ i ∈ S, f (S.erase i) := by
  rw [submodDualTotalCorr_def, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Dual total correlation of the empty set vanishes whenever `f ∅ = 0`. -/
@[simp, grind =] theorem submodDualTotalCorr_empty [DecidableEq I] {f : Finset I → ℝ}
    (hf : f ∅ = 0) : submodDualTotalCorr f ∅ = 0 := by
  simp [submodDualTotalCorr_def, hf]

/-- Dual total correlation of any singleton vanishes whenever `f ∅ = 0`. -/
@[simp, grind =] theorem submodDualTotalCorr_singleton [DecidableEq I] {f : Finset I → ℝ}
    (hf : f ∅ = 0) (i : I) : submodDualTotalCorr f {i} = 0 := by
  simp [submodDualTotalCorr_def, hf]

/-- Nonnegativity of dual total correlation for every polymatroid rank function. -/
theorem submodDualTotalCorr_nonneg [DecidableEq I] {f : Finset I → ℝ} (hf : IsPolymatroidRank f)
    (S : Finset I) : 0 ≤ submodDualTotalCorr f S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [hf.map_empty, submodDualTotalCorr_empty, le_refl]
  · have hpos : 1 ≤ S.card := hne.card_pos
    have hcard : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    have hle := hf.card_pred_mul_le_sum_erase S
    rw [hcard] at hle
    rw [submodDualTotalCorr_eq]
    linarith

/-- Upper bound $\mathrm{DTC}_f(S) \le f(S)$ for any monotone set function $f$. -/
theorem submodDualTotalCorr_le_of_monotone [DecidableEq I] {f : Finset I → ℝ} (hf : Monotone f)
    (S : Finset I) : submodDualTotalCorr f S ≤ f S := by
  rw [submodDualTotalCorr_def]
  have hnn : 0 ≤ ∑ i ∈ S, (f S - f (S.erase i)) :=
    Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hf (Finset.erase_subset i S))
  linarith

/-- Rosas–Mediano–Gastpar–Jensen O-information
$\Omega_f(S) = \mathrm{TC}_f(S) - \mathrm{DTC}_f(S)$ of a subset $S \subseteq I$. -/
@[expose] def submodOInformation [DecidableEq I] (f : Finset I → ℝ) (S : Finset I) : ℝ :=
  submodTotalCorr f S (fun i ↦ {i}) - submodDualTotalCorr f S

/-- Definitional unfolding of `submodOInformation`. -/
lemma submodOInformation_def [DecidableEq I] (f : Finset I → ℝ) (S : Finset I) :
    submodOInformation f S = submodTotalCorr f S (fun i ↦ {i}) - submodDualTotalCorr f S := rfl

/-- Expanded entropy formula
$\Omega_f(S) = (|S| - 2) f(S) + \sum_{i \in S} (f(\{i\}) - f(S \setminus \{i\}))$. -/
theorem submodOInformation_eq [DecidableEq I] (f : Finset I → ℝ) (S : Finset I) :
    submodOInformation f S =
      ((S.card : ℝ) - 2) * f S + ∑ i ∈ S, (f {i} - f (S.erase i)) := by
  rw [submodOInformation_def, submodTotalCorr_def, Finset.biUnion_singleton_eq_self,
    submodDualTotalCorr_eq, Finset.sum_sub_distrib]
  ring

/-- O-information of the empty set vanishes whenever `f ∅ = 0`. -/
@[simp, grind =] theorem submodOInformation_empty [DecidableEq I] {f : Finset I → ℝ}
    (hf : f ∅ = 0) : submodOInformation f ∅ = 0 := by
  simp [submodOInformation_def, hf]

/-- O-information of any singleton vanishes whenever `f ∅ = 0`. -/
@[simp, grind =] theorem submodOInformation_singleton [DecidableEq I] {f : Finset I → ℝ}
    (hf : f ∅ = 0) (i : I) : submodOInformation f {i} = 0 := by
  rw [submodOInformation_eq]
  simp only [Finset.card_singleton, Nat.cast_one, Finset.sum_singleton, Finset.erase_singleton, hf]
  ring

/-- O-information of any 2-element subset vanishes identically. -/
@[simp, grind =] theorem submodOInformation_pair [DecidableEq I] (f : Finset I → ℝ) {i j : I}
    (hij : i ≠ j) : submodOInformation f {i, j} = 0 := by
  have hi : ({i, j} : Finset I).erase i = {j} :=
    Finset.erase_insert (Finset.notMem_singleton.mpr hij)
  have hj : ({i, j} : Finset I).erase j = {i} := by
    rw [Finset.pair_comm]
    exact Finset.erase_insert (Finset.notMem_singleton.mpr hij.symm)
  rw [submodOInformation_eq, Finset.card_pair hij, Finset.sum_pair hij, hi, hj]
  norm_num

/-- McGill's 3-way conditional interaction information
$I_f(A; B; C \mid D) = I_f(A; B \mid D) - I_f(A; B \mid C \cup D)$ for a set function $f$. -/
@[expose] def submodCondInteractionInfo [DecidableEq I] (f : Finset I → ℝ) (A B C D : Finset I) :
    ℝ :=
  submodCondMutualInfo f A B D - submodCondMutualInfo f A B (C ∪ D)

/-- Definitional unfolding of `submodCondInteractionInfo`. -/
lemma submodCondInteractionInfo_def [DecidableEq I] (f : Finset I → ℝ) (A B C D : Finset I) :
    submodCondInteractionInfo f A B C D =
      submodCondMutualInfo f A B D - submodCondMutualInfo f A B (C ∪ D) := rfl

/-- Symmetry of conditional interaction information in its first two arguments. -/
theorem submodCondInteractionInfo_comm_left_right [DecidableEq I] (f : Finset I → ℝ)
    (A B C D : Finset I) :
    submodCondInteractionInfo f A B C D = submodCondInteractionInfo f B A C D := by
  rw [submodCondInteractionInfo_def, submodCondInteractionInfo_def,
    submodCondMutualInfo_comm f A B D, submodCondMutualInfo_comm f A B (C ∪ D)]

/-- Symmetry of conditional interaction information in its second and third arguments. -/
theorem submodCondInteractionInfo_comm_mid_right [DecidableEq I] (f : Finset I → ℝ)
    (A B C D : Finset I) :
    submodCondInteractionInfo f A B C D = submodCondInteractionInfo f A C B D := by
  rw [submodCondInteractionInfo_def, submodCondInteractionInfo_def,
    submodCondMutualInfo_eq, submodCondMutualInfo_eq,
    submodCondMutualInfo_eq, submodCondMutualInfo_eq]
  have h1 : A ∪ (C ∪ D) = A ∪ C ∪ D := by ac_rfl
  have h2 : B ∪ (C ∪ D) = B ∪ C ∪ D := by ac_rfl
  have h3 : A ∪ B ∪ (C ∪ D) = A ∪ C ∪ (B ∪ D) := by ac_rfl
  have h4 : A ∪ (B ∪ D) = A ∪ B ∪ D := by ac_rfl
  have h5 : C ∪ (B ∪ D) = B ∪ C ∪ D := by ac_rfl
  rw [h1, h2, h3, h4, h5]
  ring

/-- Range bounds $-f(A) \le I_f(A; B; C \mid D) \le f(A)$ for any polymatroid rank function $f$. -/
theorem submodCondInteractionInfo_bounds [DecidableEq I] {f : Finset I → ℝ}
    (hf : IsPolymatroidRank f) (A B C D : Finset I) :
    -f A ≤ submodCondInteractionInfo f A B C D ∧ submodCondInteractionInfo f A B C D ≤ f A := by
  have hle : ∀ E : Finset I, submodCondMutualInfo f A B E ≤ f A := fun E ↦ by
    rw [submodCondMutualInfo_eq]
    have hsub1 := hf.submodular A E
    have hnnAE := hf.nonneg (A ∩ E)
    have hmono : f (B ∪ E) ≤ f (A ∪ B ∪ E) :=
      hf.mono (Finset.union_subset
        (Finset.subset_union_right.trans Finset.subset_union_left)
        Finset.subset_union_right)
    linarith
  have hsubm := (PaperLib.InformationTheory.IsPolymatroidRank.isPolymatroidFn hf).submodular
  have hnn1 := submodCondMutualInfo_nonneg hsubm hf.mono A B D
  have hnn2 := submodCondMutualInfo_nonneg hsubm hf.mono A B (C ∪ D)
  rw [submodCondInteractionInfo_def]
  exact ⟨by linarith [hle (C ∪ D)], by linarith [hle D]⟩

/-- McGill's 3-way interaction information $I_f(A; B; C) = I_f(A; B; C \mid \emptyset)$. -/
@[expose] def submodInteractionInfo [DecidableEq I] (f : Finset I → ℝ) (A B C : Finset I) : ℝ :=
  submodCondInteractionInfo f A B C ∅

/-- Definitional unfolding of `submodInteractionInfo`. -/
lemma submodInteractionInfo_def [DecidableEq I] (f : Finset I → ℝ) (A B C : Finset I) :
    submodInteractionInfo f A B C = submodCondInteractionInfo f A B C ∅ := rfl

/-- Difference form $I_f(A; B; C) = I_f(A; B) - I_f(A; B \mid C)$. -/
theorem submodInteractionInfo_eq_sub [DecidableEq I] (f : Finset I → ℝ) (A B C : Finset I) :
    submodInteractionInfo f A B C = submodMutualInfo f A B - submodCondMutualInfo f A B C := by
  rw [submodInteractionInfo_def, submodCondInteractionInfo_def, submodMutualInfo_def,
    Finset.union_empty]

/-- Symmetry of 3-way interaction information in its first two arguments. -/
theorem submodInteractionInfo_comm_left_right [DecidableEq I] (f : Finset I → ℝ)
    (A B C : Finset I) : submodInteractionInfo f A B C = submodInteractionInfo f B A C :=
  submodCondInteractionInfo_comm_left_right f A B C ∅

/-- Symmetry of 3-way interaction information in its second and third arguments. -/
theorem submodInteractionInfo_comm_mid_right [DecidableEq I] (f : Finset I → ℝ)
    (A B C : Finset I) : submodInteractionInfo f A B C = submodInteractionInfo f A C B :=
  submodCondInteractionInfo_comm_mid_right f A B C ∅

/-- Chain rule $I_f(A; B \cup C; D) - I_f(A; C; D) = I_f(A; B; D \mid C)$ for 3-way interaction
information. -/
theorem submodInteractionInfo_union_right_sub [DecidableEq I] (f : Finset I → ℝ)
    (A B C D : Finset I) :
    submodInteractionInfo f A (B ∪ C) D - submodInteractionInfo f A C D =
      submodCondInteractionInfo f A B D C := by
  rw [submodInteractionInfo_eq_sub, submodInteractionInfo_eq_sub,
    submodCondInteractionInfo_def, Finset.union_comm B C]
  have h1 := submodMutualInfo_union_right_sub f A C B
  have hcond : submodCondMutualInfo f A (C ∪ B) D - submodCondMutualInfo f A C D =
      submodCondMutualInfo f A B (D ∪ C) := by
    rw [submodCondMutualInfo_eq, submodCondMutualInfo_eq, submodCondMutualInfo_eq]
    have ha : A ∪ (C ∪ B) ∪ D = A ∪ B ∪ (D ∪ C) := by ac_rfl
    have hb : C ∪ B ∪ D = B ∪ (D ∪ C) := by ac_rfl
    have hc : A ∪ (D ∪ C) = A ∪ C ∪ D := by ac_rfl
    simp only [ha, hb, hc, Finset.union_comm C D]
    ring
  linarith [h1, hcond, submodCondMutualInfo_comm f A B C,
    submodCondMutualInfo_comm f A B (D ∪ C)]

/-- Range bounds $-f(A) \le I_f(A; B; C) \le f(A)$ for any polymatroid rank function $f$. -/
theorem submodInteractionInfo_bounds [DecidableEq I] {f : Finset I → ℝ} (hf : IsPolymatroidRank f)
    (A B C : Finset I) :
    -f A ≤ submodInteractionInfo f A B C ∧ submodInteractionInfo f A B C ≤ f A :=
  submodCondInteractionInfo_bounds hf A B C ∅

private def finPrefixSet [DecidableEq I] {n : ℕ} (e : Fin n → I) (k : ℕ) : Finset I :=
  (Finset.univ.filter fun r : Fin n ↦ r.val < k).image e

private def finSuffixSet [DecidableEq I] {n : ℕ} (e : Fin n → I) (k : ℕ) : Finset I :=
  (Finset.univ.filter fun r : Fin n ↦ k ≤ r.val).image e

private lemma finPrefixSet_zero [DecidableEq I] {n : ℕ} (e : Fin n → I) :
    finPrefixSet e 0 = ∅ := by
  ext x; simp [finPrefixSet]

private lemma finSuffixSet_ge [DecidableEq I] {n : ℕ} (e : Fin n → I) {k : ℕ} (hk : n ≤ k) :
    finSuffixSet e k = ∅ := by
  ext x; simp only [finSuffixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_exists, not_and]
  intro r hr; omega

private lemma finPrefixSet_succ [DecidableEq I] {n : ℕ} (e : Fin n → I) {k : ℕ} (hk : k < n) :
    finPrefixSet e (k + 1) = insert (e ⟨k, hk⟩) (finPrefixSet e k) := by
  ext x
  simp only [finPrefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hr, rfl⟩
    by_cases h : r.val = k
    · left; congr 1; exact Fin.ext h
    · right; exact ⟨r, by omega, rfl⟩
  · rintro (rfl | ⟨r, hr, rfl⟩)
    · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩
    · exact ⟨r, Nat.lt_succ_of_lt hr, rfl⟩

private lemma finSuffixSet_eq_insert [DecidableEq I] {n : ℕ} (e : Fin n → I) {k : ℕ} (hk : k < n) :
    finSuffixSet e k = insert (e ⟨k, hk⟩) (finSuffixSet e (k + 1)) := by
  ext x
  simp only [finSuffixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hr, rfl⟩
    by_cases h : r.val = k
    · left; congr 1; exact Fin.ext h
    · right; exact ⟨r, by omega, rfl⟩
  · rintro (rfl | ⟨r, hr, rfl⟩)
    · exact ⟨⟨k, hk⟩, le_rfl, rfl⟩
    · exact ⟨r, Nat.le_of_succ_le hr, rfl⟩

private lemma finPrefixSet_union_finSuffixSet [DecidableEq I] {n : ℕ} (e : Fin n → I) (k : ℕ) :
    finPrefixSet e k ∪ finSuffixSet e k = Finset.univ.image e := by
  ext x
  simp only [finPrefixSet, finSuffixSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro (⟨r, _, rfl⟩ | ⟨r, _, rfl⟩) <;> exact ⟨r, rfl⟩
  · rintro ⟨r, rfl⟩
    by_cases h : r.val < k
    · left; exact ⟨r, h, rfl⟩
    · right; exact ⟨r, Nat.le_of_not_lt h, rfl⟩

private lemma finPrefixSet_union_finSuffixSet_succ [DecidableEq I] {n : ℕ} (e : Fin n → I)
    (he : Function.Injective e) {k : ℕ} (hk : k < n) :
    finPrefixSet e k ∪ finSuffixSet e (k + 1) = (Finset.univ.image e).erase (e ⟨k, hk⟩) := by
  ext x
  simp only [finPrefixSet, finSuffixSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_erase]
  refine ⟨?_, ?_⟩
  · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) <;>
      exact ⟨fun h ↦ by have hval : r.val = k := congrArg Fin.val (he h); omega, ⟨r, rfl⟩⟩
  · rintro ⟨hne, ⟨r, rfl⟩⟩
    have hrk : r.val ≠ k := fun h ↦ hne (congrArg e (Fin.ext h))
    by_cases h : r.val < k
    · left; exact ⟨r, h, rfl⟩
    · right; exact ⟨r, by omega, rfl⟩

private lemma finPrefixSet_one [DecidableEq I] {n : ℕ} (e : Fin n → I) (hn : 0 < n) :
    finPrefixSet e 1 = {e ⟨0, hn⟩} := by
  rw [finPrefixSet_succ e hn, finPrefixSet_zero]
  rfl

private lemma finSuffixSet_pred [DecidableEq I] {n : ℕ} (e : Fin n → I) (hn : 0 < n) :
    finSuffixSet e (n - 1) = {e ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩} := by
  have hk : n - 1 < n := Nat.sub_lt hn zero_lt_one
  have h := finSuffixSet_eq_insert e hk
  have hidx : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [hidx, finSuffixSet_ge e le_rfl] at h
  simpa using h

private lemma finPrefixSet_pred [DecidableEq I] {n : ℕ} (e : Fin n → I)
    (he : Function.Injective e) (hn : 0 < n) :
    finPrefixSet e (n - 1) =
      (Finset.univ.image e).erase (e ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := by
  have hk : n - 1 < n := Nat.sub_lt hn zero_lt_one
  have h := finPrefixSet_union_finSuffixSet_succ e he hk
  have hidx : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rwa [hidx, finSuffixSet_ge e le_rfl, Finset.union_empty] at h

private lemma finSuffixSet_one [DecidableEq I] {n : ℕ} (e : Fin n → I)
    (he : Function.Injective e) (hn : 0 < n) :
    finSuffixSet e 1 = (Finset.univ.image e).erase (e ⟨0, hn⟩) := by
  have h := finPrefixSet_union_finSuffixSet_succ e he hn
  rwa [finPrefixSet_zero, Finset.empty_union] at h

private lemma submodInteractionInfo_step [DecidableEq I] {f : Finset I → ℝ} (hf0 : f ∅ = 0)
    {n : ℕ} (e : Fin n → I) (he : Function.Injective e) {k : ℕ} (hk : k < n) :
    submodInteractionInfo f {e ⟨k, hk⟩} (finPrefixSet e k) (finSuffixSet e (k + 1)) =
      f (Finset.univ.image e) - f ((Finset.univ.image e).erase (e ⟨k, hk⟩)) +
        f {e ⟨k, hk⟩} +
        (f (finPrefixSet e k) - f (finPrefixSet e (k + 1))) +
        (f (finSuffixSet e (k + 1)) - f (finSuffixSet e k)) := by
  rw [submodInteractionInfo_eq_sub, submodMutualInfo_def,
    submodCondMutualInfo_eq, submodCondMutualInfo_eq,
    Finset.union_empty, Finset.union_empty, Finset.union_empty]
  have h1 : {e ⟨k, hk⟩} ∪ finPrefixSet e k = finPrefixSet e (k + 1) := by
    rw [finPrefixSet_succ e hk, Finset.singleton_union]
  have h2 : {e ⟨k, hk⟩} ∪ finSuffixSet e (k + 1) = finSuffixSet e k := by
    rw [finSuffixSet_eq_insert e hk, Finset.singleton_union]
  have h3 : finPrefixSet e (k + 1) ∪ finSuffixSet e (k + 1) = Finset.univ.image e :=
    finPrefixSet_union_finSuffixSet e (k + 1)
  have h4 : finPrefixSet e k ∪ finSuffixSet e (k + 1) =
      (Finset.univ.image e).erase (e ⟨k, hk⟩) :=
    finPrefixSet_union_finSuffixSet_succ e he hk
  rw [h1, h2, h3, h4, hf0]
  ring

private lemma sum_Ico_sub_prefix [DecidableEq I] (f : Finset I → ℝ) {n : ℕ} (e : Fin n → I)
    (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Ico 1 (n - 1), (f (finPrefixSet e k) - f (finPrefixSet e (k + 1))) =
      f (finPrefixSet e 1) - f (finPrefixSet e (n - 1)) := by
  have hsub : 1 ≤ n - 1 := by omega
  have h := Finset.sum_Ico_sub (fun k ↦ f (finPrefixSet e k)) hsub
  simp_rw [Finset.sum_sub_distrib] at h ⊢
  linarith

private lemma sum_Ico_sub_suffix [DecidableEq I] (f : Finset I → ℝ) {n : ℕ} (e : Fin n → I)
    (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Ico 1 (n - 1), (f (finSuffixSet e (k + 1)) - f (finSuffixSet e k)) =
      f (finSuffixSet e (n - 1)) - f (finSuffixSet e 1) := by
  have hsub : 1 ≤ n - 1 := by omega
  exact Finset.sum_Ico_sub (fun k ↦ f (finSuffixSet e k)) hsub

private lemma sum_fin_interior_eq_sum_Ico {n : ℕ} (g : ℕ → ℝ) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.val ∧ k.val + 1 < n), g k.val) =
      ∑ m ∈ Finset.Ico 1 (n - 1), g m := by
  refine Finset.sum_bij (fun (k : Fin n) _ ↦ k.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [Finset.mem_Ico]; omega
  · intro k₁ _ k₂ _ h; exact Fin.ext h
  · intro m hm
    simp only [Finset.mem_Ico] at hm
    refine ⟨⟨m, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

private lemma card_fin_interior_eq (n : ℕ) :
    (Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.val ∧ k.val + 1 < n)).card = n - 2 := by
  have hsum := sum_fin_interior_eq_sum_Ico (n := n) (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico, Nat.cast_inj] at hsum
  exact hsum.trans (Nat.sub_sub n 1 1)

private lemma sum_Ico_add_endpoints {n : ℕ} (hn : 2 ≤ n) (g : ℕ → ℝ) :
    (∑ m ∈ Finset.Ico 1 (n - 1), g m) + g 0 + g (n - 1) = ∑ r : Fin n, g r.val := by
  have hrange : Finset.range n = insert 0 (insert (n - 1) (Finset.Ico 1 (n - 1))) := by
    ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have h0_not : (0 : ℕ) ∉ insert (n - 1) (Finset.Ico 1 (n - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]; omega
  have hn1_not : n - 1 ∉ Finset.Ico 1 (n - 1) := by
    simp only [Finset.mem_Ico]; omega
  rw [Fin.sum_univ_eq_sum_range g n, hrange, Finset.sum_insert h0_not, Finset.sum_insert hn1_not]
  ring

/-- **Rosas et al. (2019) Interaction-Information Decomposition of O-Information**:
for any normalized set function `f` (`f ∅ = 0`), along any injective enumeration
`e : Fin n → I` of $S = \{e_0, \dots, e_{n-1}\}$ ($n \ge 2$),
$\Omega_f(S)$ equals the sum of $I_f(\{e_k\}; \{e_0, \dots, e_{k-1}\}; \{e_{k+1}, \dots, e_{n-1}\})$
over $1 \le k \le n - 2$. -/
theorem submodOInformation_fin_eq_sum_interactionInfo [DecidableEq I] {f : Finset I → ℝ}
    (hf0 : f ∅ = 0) {n : ℕ} (e : Fin n → I) (he : Function.Injective e) (hn : 2 ≤ n) :
    submodOInformation f (Finset.univ.image e) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.val ∧ k.val + 1 < n),
        submodInteractionInfo f {e k}
          ((Finset.univ.filter fun r : Fin n ↦ r.val < k.val).image e)
          ((Finset.univ.filter fun r : Fin n ↦ k.val + 1 ≤ r.val).image e) := by
  let S : Finset I := Finset.univ.image e
  have hcardS : S.card = n := by
    rw [Finset.card_image_of_injective _ he, Finset.card_fin]
  have hn0 : 0 < n := by omega
  -- Step 1: Reindex the interior `Fin n` sum onto `Finset.Ico 1 (n - 1)`.
  let stepTerm : ℕ → ℝ := fun m ↦
    if hm : m < n then
      submodInteractionInfo f {e ⟨m, hm⟩} (finPrefixSet e m) (finSuffixSet e (m + 1))
    else 0
  have hsum_ico :
      (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.val ∧ k.val + 1 < n),
        submodInteractionInfo f {e k}
          ((Finset.univ.filter fun r : Fin n ↦ r.val < k.val).image e)
          ((Finset.univ.filter fun r : Fin n ↦ k.val + 1 ≤ r.val).image e)) =
      ∑ m ∈ Finset.Ico 1 (n - 1), stepTerm m := by
    rw [← sum_fin_interior_eq_sum_Ico stepTerm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [stepTerm, finPrefixSet, finSuffixSet]
  rw [hsum_ico]
  -- Step 2: Expand each 3-way interaction term into bulk, singleton, prefix, and suffix pieces.
  have hterm : ∀ m ∈ Finset.Ico 1 (n - 1),
      stepTerm m =
      (if hm : m < n then f S - f (S.erase (e ⟨m, hm⟩)) + f {e ⟨m, hm⟩} else 0) +
      (f (finPrefixSet e m) - f (finPrefixSet e (m + 1))) +
      (f (finSuffixSet e (m + 1)) - f (finSuffixSet e m)) := by
    intro m hm
    have hmn : m < n := by simp only [Finset.mem_Ico] at hm; omega
    simp only [stepTerm, hmn, ↓reduceDIte]
    exact submodInteractionInfo_step hf0 e he hmn
  rw [Finset.sum_congr rfl hterm]
  simp_rw [Finset.sum_add_distrib]
  -- Step 3: Telescope the prefix and suffix sums and evaluate at endpoints `0` and `n - 1`.
  rw [sum_Ico_sub_prefix f e hn, sum_Ico_sub_suffix f e hn,
    finPrefixSet_one e hn0, finSuffixSet_pred e hn0,
    finPrefixSet_pred e he hn0, finSuffixSet_one e he hn0]
  -- Step 4: Recombine `(n - 2) * f S` with the boundary terms to match `submodOInformation_eq`.
  have hIco_card : (Finset.Ico 1 (n - 1)).card = n - 2 := by
    rw [Nat.card_Ico]; omega
  have hsum_const : ∑ _m ∈ Finset.Ico 1 (n - 1), f S = ((n : ℝ) - 2) * f S := by
    rw [Finset.sum_const, hIco_card, nsmul_eq_mul, Nat.cast_sub hn]
    norm_num
  let g : ℕ → ℝ := fun m ↦ if hm : m < n then f {e ⟨m, hm⟩} - f (S.erase (e ⟨m, hm⟩)) else 0
  have hsum_split :
      (∑ m ∈ Finset.Ico 1 (n - 1),
        if hm : m < n then f S - f (S.erase (e ⟨m, hm⟩)) + f {e ⟨m, hm⟩} else 0) =
      ((n : ℝ) - 2) * f S + ∑ m ∈ Finset.Ico 1 (n - 1), g m := by
    rw [← hsum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m < n := by simp only [Finset.mem_Ico] at hm; omega
    simp only [hmn, ↓reduceDIte, g]; ring
  have hsum_mid :
      (∑ m ∈ Finset.Ico 1 (n - 1), g m) +
      (f {e ⟨0, hn0⟩} - f (S.erase (e ⟨0, hn0⟩))) +
      (f {e ⟨n - 1, Nat.sub_lt hn0 zero_lt_one⟩} -
        f (S.erase (e ⟨n - 1, Nat.sub_lt hn0 zero_lt_one⟩))) =
      ∑ r : Fin n, (f {e r} - f (S.erase (e r))) := by
    have h0 : g 0 = f {e ⟨0, hn0⟩} - f (S.erase (e ⟨0, hn0⟩)) := by
      simp [g, hn0]
    have hn1 : g (n - 1) = f {e ⟨n - 1, Nat.sub_lt hn0 zero_lt_one⟩} -
        f (S.erase (e ⟨n - 1, Nat.sub_lt hn0 zero_lt_one⟩)) := by
      simp [g, Nat.sub_lt hn0 zero_lt_one]
    rw [← h0, ← hn1, sum_Ico_add_endpoints hn g]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [g]
  rw [submodOInformation_eq]
  change ((S.card : ℝ) - 2) * f S + ∑ i ∈ S, (f {i} - f (S.erase i)) = _
  rw [hcardS, Finset.sum_image (fun a _ b _ h ↦ he h), hsum_split]
  linarith [hsum_mid]

/-- Range bounds $-((|S| - 2)^+) B \le \Omega_f(S) \le ((|S| - 2)^+) B$ for any polymatroid rank
function $f$ whose singletons satisfy $f(\{i\}) \le B$ on $S$. -/
theorem submodOInformation_bounds [DecidableEq I] {f : Finset I → ℝ} (hf : IsPolymatroidRank f)
    {S : Finset I} {B : ℝ} (hB : ∀ i ∈ S, f {i} ≤ B) :
    -(((S.card - 2 : ℕ) : ℝ) * B) ≤ submodOInformation f S ∧
      submodOInformation f S ≤ ((S.card - 2 : ℕ) : ℝ) * B := by
  by_cases hlt : S.card < 2
  · interval_cases hcard : S.card
    · rw [Finset.card_eq_zero.mp hcard, submodOInformation_empty hf.map_empty]
      simp
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
      simp [hf.map_empty]
  · push Not at hlt
    let e : Fin S.card ≃ ↥S := (S.equivFin).symm
    let emb : Fin S.card → I := fun r ↦ (e r).1
    have hemb : Function.Injective emb := fun a b h ↦ e.injective (Subtype.ext h)
    have himg : Finset.univ.image emb = S := by
      ext x; simp only [emb, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (e r).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
    rw [← himg, submodOInformation_fin_eq_sum_interactionInfo hf.map_empty emb hemb hlt]
    let filt := Finset.univ.filter (fun k : Fin S.card ↦ 1 ≤ k.val ∧ k.val + 1 < S.card)
    have hfilt_card : (filt.card : ℝ) = ((S.card - 2 : ℕ) : ℝ) := by
      exact_mod_cast card_fin_interior_eq S.card
    have hterm_bounds : ∀ k ∈ filt,
        -B ≤ submodInteractionInfo f {emb k}
            ((Finset.univ.filter fun r : Fin S.card ↦ r.val < k.val).image emb)
            ((Finset.univ.filter fun r : Fin S.card ↦ k.val + 1 ≤ r.val).image emb) ∧
          submodInteractionInfo f {emb k}
            ((Finset.univ.filter fun r : Fin S.card ↦ r.val < k.val).image emb)
            ((Finset.univ.filter fun r : Fin S.card ↦ k.val + 1 ≤ r.val).image emb) ≤ B := by
      intro k _
      have hb := submodInteractionInfo_bounds hf {emb k}
        ((Finset.univ.filter fun r : Fin S.card ↦ r.val < k.val).image emb)
        ((Finset.univ.filter fun r : Fin S.card ↦ k.val + 1 ≤ r.val).image emb)
      have hsing := hB _ (e k).2
      exact ⟨by linarith, hb.2.trans hsing⟩
    have hupper := Finset.sum_le_sum fun k hk ↦ (hterm_bounds k hk).2
    have hlower := Finset.sum_le_sum fun k hk ↦ (hterm_bounds k hk).1
    rw [Finset.sum_const, nsmul_eq_mul, hfilt_card] at hupper hlower
    rw [himg]
    exact ⟨by linarith, hupper⟩

end SetFunctionMeasures

section MeasureAndRVMeasures

variable {Ω I : Type*} [MeasurableSpace Ω] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]

/-- Total correlation $\mathrm{TC}_\mu(S) = \sum_{i \in S} h_\mu(\{i\}) - h_\mu(S)$ of a coordinate
subset $S \subseteq I$ under a measure $\mu$ on $\prod_{i \in I} X_i$. -/
@[expose] def totalCorrReal [DecidableEq I] (μ : Measure (∀ i : I, X i)) (S : Finset I) : ℝ :=
  submodTotalCorr (subsetEntropyReal μ) S (fun i ↦ {i})

/-- Definitional unfolding of `totalCorrReal`. -/
lemma totalCorrReal_def [DecidableEq I] (μ : Measure (∀ i : I, X i)) (S : Finset I) :
    totalCorrReal μ S = submodTotalCorr (subsetEntropyReal μ) S (fun i ↦ {i}) := rfl

/-- Dual total correlation $\mathrm{DTC}_\mu(S)$ of a coordinate subset $S \subseteq I$ under
$\mu$. -/
@[expose] def dualTotalCorrReal [DecidableEq I] (μ : Measure (∀ i : I, X i)) (S : Finset I) : ℝ :=
  submodDualTotalCorr (subsetEntropyReal μ) S

/-- Definitional unfolding of `dualTotalCorrReal`. -/
lemma dualTotalCorrReal_def [DecidableEq I] (μ : Measure (∀ i : I, X i)) (S : Finset I) :
    dualTotalCorrReal μ S = submodDualTotalCorr (subsetEntropyReal μ) S := rfl

/-- O-information $\Omega_\mu(S) = \mathrm{TC}_\mu(S) - \mathrm{DTC}_\mu(S)$ of a coordinate
subset $S \subseteq I$ under $\mu$. -/
@[expose] def oInformationReal [DecidableEq I] (μ : Measure (∀ i : I, X i)) (S : Finset I) : ℝ :=
  submodOInformation (subsetEntropyReal μ) S

/-- Definitional unfolding of `oInformationReal`. -/
lemma oInformationReal_def [DecidableEq I] (μ : Measure (∀ i : I, X i)) (S : Finset I) :
    oInformationReal μ S = submodOInformation (subsetEntropyReal μ) S := rfl

/-- Expanded formula for `oInformationReal`. -/
theorem oInformationReal_eq [DecidableEq I] (μ : Measure (∀ i : I, X i)) (S : Finset I) :
    oInformationReal μ S =
      ((S.card : ℝ) - 2) * subsetEntropyReal μ S +
        ∑ i ∈ S, (subsetEntropyReal μ {i} - subsetEntropyReal μ (S.erase i)) :=
  submodOInformation_eq (subsetEntropyReal μ) S

/-- Nonnegativity of `totalCorrReal` for probability measures on finite singleton spaces. -/
theorem totalCorrReal_nonneg [DecidableEq I] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : I, X i)) [IsProbabilityMeasure μ] (S : Finset I) :
    0 ≤ totalCorrReal μ S := by
  have hf := isPolymatroidRank_subsetEntropyReal μ
  exact submodTotalCorr_nonneg
    (PaperLib.InformationTheory.IsPolymatroidRank.isPolymatroidFn hf).submodular
    hf.mono hf.map_empty S (fun i ↦ {i})

/-- Nonnegativity of `dualTotalCorrReal` for probability measures on finite singleton spaces. -/
theorem dualTotalCorrReal_nonneg [DecidableEq I] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : I, X i)) [IsProbabilityMeasure μ] (S : Finset I) :
    0 ≤ dualTotalCorrReal μ S :=
  submodDualTotalCorr_nonneg (isPolymatroidRank_subsetEntropyReal μ) S

/-- Range bounds for `oInformationReal` when all singletons on $S$ have entropy at most $B$. -/
theorem oInformationReal_bounds [DecidableEq I] [∀ i, MeasurableSingletonClass (X i)]
    (μ : Measure (∀ i : I, X i)) [IsProbabilityMeasure μ] {S : Finset I} {B : ℝ}
    (hB : ∀ i ∈ S, subsetEntropyReal μ {i} ≤ B) :
    -(((S.card - 2 : ℕ) : ℝ) * B) ≤ oInformationReal μ S ∧
      oInformationReal μ S ≤ ((S.card - 2 : ℕ) : ℝ) * B :=
  submodOInformation_bounds (isPolymatroidRank_subsetEntropyReal μ) hB

/-- Total correlation of a subset $S \subseteq I$ of discrete random variables `U`. -/
@[expose] def totalCorrRVReal [DecidableEq I] (U : ∀ i : I, Ω → X i) (P : Measure Ω)
    (S : Finset I) : ℝ :=
  submodTotalCorr (subsetEntropyRVReal U P) S (fun i ↦ {i})

/-- Definitional unfolding of `totalCorrRVReal`. -/
lemma totalCorrRVReal_def [DecidableEq I] (U : ∀ i : I, Ω → X i) (P : Measure Ω) (S : Finset I) :
    totalCorrRVReal U P S = submodTotalCorr (subsetEntropyRVReal U P) S (fun i ↦ {i}) := rfl

/-- Dual total correlation of a subset $S \subseteq I$ of discrete random variables `U`. -/
@[expose] def dualTotalCorrRVReal [DecidableEq I] (U : ∀ i : I, Ω → X i) (P : Measure Ω)
    (S : Finset I) : ℝ :=
  submodDualTotalCorr (subsetEntropyRVReal U P) S

/-- Definitional unfolding of `dualTotalCorrRVReal`. -/
lemma dualTotalCorrRVReal_def [DecidableEq I] (U : ∀ i : I, Ω → X i) (P : Measure Ω)
    (S : Finset I) :
    dualTotalCorrRVReal U P S = submodDualTotalCorr (subsetEntropyRVReal U P) S := rfl

/-- O-information of a subset $S \subseteq I$ of discrete random variables `U`. -/
@[expose] def oInformationRVReal [DecidableEq I] (U : ∀ i : I, Ω → X i) (P : Measure Ω)
    (S : Finset I) : ℝ :=
  submodOInformation (subsetEntropyRVReal U P) S

/-- Definitional unfolding of `oInformationRVReal`. -/
lemma oInformationRVReal_def [DecidableEq I] (U : ∀ i : I, Ω → X i) (P : Measure Ω)
    (S : Finset I) :
    oInformationRVReal U P S = submodOInformation (subsetEntropyRVReal U P) S := rfl

/-- Expanded formula for `oInformationRVReal`. -/
theorem oInformationRVReal_eq [DecidableEq I] (U : ∀ i : I, Ω → X i) (P : Measure Ω)
    (S : Finset I) :
    oInformationRVReal U P S =
      ((S.card : ℝ) - 2) * subsetEntropyRVReal U P S +
        ∑ i ∈ S, (subsetEntropyRVReal U P {i} - subsetEntropyRVReal U P (S.erase i)) :=
  submodOInformation_eq (subsetEntropyRVReal U P) S

/-- Measurable pushforward equivalence between `oInformationRVReal` and `oInformationReal`. -/
theorem oInformationRVReal_eq_oInformationReal_map [DecidableEq I] {U : ∀ i : I, Ω → X i}
    (hU : ∀ i, Measurable (U i)) (P : Measure Ω) (S : Finset I) :
    oInformationRVReal U P S = oInformationReal (P.map fun ω i ↦ U i ω) S := by
  rw [oInformationRVReal_def, oInformationReal_def, submodOInformation_def, submodOInformation_def]
  simp_rw [submodTotalCorr_def, submodDualTotalCorr_def,
    subsetEntropyRVReal_eq_subsetEntropyReal_map hU]

/-- McGill's 3-way interaction information $I_{P,\mathbb{R}}(U; V; W) = I_{P,\mathbb{R}}(U; V) -
I_{P,\mathbb{R}}(U; V \mid W)$ of three discrete random variables. -/
@[expose] def interactionInfoRVReal {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (U : Ω → α) (V : Ω → β) (W : Ω → γ) (P : Measure Ω) : ℝ :=
  condMutualInfoRVReal U V (fun _ : Ω ↦ ()) P - condMutualInfoRVReal U V W P

/-- Definitional unfolding of `interactionInfoRVReal`. -/
lemma interactionInfoRVReal_def {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (U : Ω → α) (V : Ω → β) (W : Ω → γ) (P : Measure Ω) :
    interactionInfoRVReal U V W P =
      condMutualInfoRVReal U V (fun _ : Ω ↦ ()) P - condMutualInfoRVReal U V W P := rfl

/-- Conditional 3-way interaction information $I_{P,\mathbb{R}}(U; V; W \mid Z) =
I_{P,\mathbb{R}}(U; V \mid Z) - I_{P,\mathbb{R}}(U; V \mid (W, Z))$. -/
@[expose] def condInteractionInfoRVReal {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (U : Ω → α) (V : Ω → β) (W : Ω → γ) (Z : Ω → δ) (P : Measure Ω) : ℝ :=
  condMutualInfoRVReal U V Z P - condMutualInfoRVReal U V (fun ω ↦ (W ω, Z ω)) P

/-- Definitional unfolding of `condInteractionInfoRVReal`. -/
lemma condInteractionInfoRVReal_def {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (U : Ω → α) (V : Ω → β) (W : Ω → γ) (Z : Ω → δ) (P : Measure Ω) :
    condInteractionInfoRVReal U V W Z P =
      condMutualInfoRVReal U V Z P - condMutualInfoRVReal U V (fun ω ↦ (W ω, Z ω)) P := rfl

end MeasureAndRVMeasures

end InformationTheory

end
