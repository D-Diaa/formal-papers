module

public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Topological Frontier Stratifications and Stratum-Constant Functions

This module develops topological frontier stratifications
`PaperLib.TopologicalSpace.IsFrontierStratification` with respect to the relative closure inside an
ambient subset `Y : Set X`, stratum-constructible subsets
`PaperLib.TopologicalSpace.IsConstructibleRel` and their Boolean algebra closure, stratum-constant
and supported stratum-constant functions, the finite-support stratum-indicator $R$-linear basis
isomorphism `PaperLib.TopologicalSpace.supportedStratumConstantLinearEquiv` over arbitrary index
types, and real sign-partition examples. All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.TopologicalSpace.IsFrontierStratification`: relative-closure frontier stratification of
  a subset `Y : Set X`.
* `PaperLib.TopologicalSpace.IsConstructibleRel`: subsets constructible relative to a family of
  strata `S : A → Set X`.
* `PaperLib.TopologicalSpace.realSignStrata`: three-stratum real sign partition of `ℝ`.
* `PaperLib.TopologicalSpace.IsStratumConstant`,
  `PaperLib.TopologicalSpace.IsSupportedStratumConstant`,
  `PaperLib.TopologicalSpace.stratumConstantSubmodule`,
  `PaperLib.TopologicalSpace.supportedStratumConstantSubmodule`,
  `PaperLib.TopologicalSpace.stratumConstantSubring`,
  `PaperLib.TopologicalSpace.stratumLinearComb`,
  `PaperLib.TopologicalSpace.supportedStratumConstantLinearEquiv`: stratum-constant and supported
  stratum-constant functions, substructures, finite-support indicator linear combinations, and the
  $R$-linear basis isomorphism.

## Main results

* `PaperLib.TopologicalSpace.isFrontierStratification_iff_inter_closure_subset`: unconditional
  equivalence between relative-closure frontier stratifications and the frontier-incidence law.
* `PaperLib.TopologicalSpace.IsConstructibleRel.empty`,
  `PaperLib.TopologicalSpace.IsConstructibleRel.union`,
  `PaperLib.TopologicalSpace.IsConstructibleRel.inter`,
  `PaperLib.TopologicalSpace.IsConstructibleRel.sdiff`,
  `PaperLib.TopologicalSpace.IsConstructibleRel.compl`,
  `PaperLib.TopologicalSpace.IsConstructibleRel.preimage`: Boolean algebra and preimage closure.
* `PaperLib.TopologicalSpace.isFrontierStratification_realSignStrata`,
  `PaperLib.TopologicalSpace.not_isFrontierStratification_Ioo_Ici`: real sign-partition
  stratification and relative-frontier counterexample on `(0, ∞)`.
* `PaperLib.TopologicalSpace.isSupportedStratumConstant_stratumLinearComb`,
  `PaperLib.TopologicalSpace.eq_stratumLinearComb_of_isSupportedStratumConstant`: characterization
  of supported stratum-constant functions as finite-support indicator linear combinations.

## References

* M. Goresky and R. MacPherson, *Stratified Morse Theory*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3), vol. 14, Springer-Verlag, Berlin, 1988. DOI: `10.1007/978-3-642-71714-7`.
* M. Kashiwara and P. Schapira, *Categories and Sheaves*, Grundlehren der mathematischen
  Wissenschaften, vol. 332, Springer-Verlag, Berlin, 2006. DOI: `10.1007/3-540-27950-4`.
* R. MacPherson, *Chern Classes for Singular Algebraic Varieties*, Annals of Mathematics 100
  (1974), no. 2, 423–432. DOI: `10.2307/1971080`.
-/

public section

section FrontierStratification

open Function Set

namespace PaperLib.TopologicalSpace

/-- A family `S : A → Set X` in a topological space `X` is a frontier stratification of
`Y : Set X` if `(S a)` covers `Y`, is pairwise disjoint, and every relative closure
`closure (S a) ∩ Y` is a union of strata in `S`. -/
def IsFrontierStratification {X A : Type*} [TopologicalSpace X] (Y : Set X) (S : A → Set X) :
    Prop :=
  (⋃ a, S a) = Y ∧ Pairwise (Disjoint on S) ∧ ∀ a, ∃ B : Set A, closure (S a) ∩ Y = ⋃ b ∈ B, S b

/-- Unfolding characterization of `IsFrontierStratification Y S` into covering, pairwise
disjointness, and relative frontier-closure union conditions. -/
@[grind =]
theorem isFrontierStratification_iff {X A : Type*} [TopologicalSpace X] {Y : Set X}
    {S : A → Set X} :
    IsFrontierStratification Y S ↔
      (⋃ a, S a) = Y ∧ Pairwise (Disjoint on S) ∧
        ∀ a, ∃ B : Set A, closure (S a) ∩ Y = ⋃ b ∈ B, S b :=
  Iff.rfl

/-- Total-union covering projection from `IsFrontierStratification Y S`. -/
theorem IsFrontierStratification.iUnion_eq {X A : Type*} [TopologicalSpace X] {Y : Set X}
    {S : A → Set X} (h : IsFrontierStratification Y S) : (⋃ a, S a) = Y :=
  h.left

/-- Pairwise disjointness projection from `IsFrontierStratification Y S`. -/
theorem IsFrontierStratification.pairwise_disjoint {X A : Type*} [TopologicalSpace X] {Y : Set X}
    {S : A → Set X} (h : IsFrontierStratification Y S) : Pairwise (Disjoint on S) :=
  h.right.left

/-- Relative-closure union projection from `IsFrontierStratification Y S`. -/
theorem IsFrontierStratification.exists_closure_inter_eq {X A : Type*} [TopologicalSpace X]
    {Y : Set X} {S : A → Set X} (h : IsFrontierStratification Y S) (a : A) :
    ∃ B : Set A, closure (S a) ∩ Y = ⋃ b ∈ B, S b :=
  h.right.right a

/-- Every stratum of a frontier stratification of `Y` is contained in `Y`. -/
theorem IsFrontierStratification.stratum_subset {X A : Type*} [TopologicalSpace X] {Y : Set X}
    {S : A → Set X} (h : IsFrontierStratification Y S) (a : A) : S a ⊆ Y :=
  (subset_iUnion S a).trans h.iUnion_eq.subset

/-- Frontier-incidence law: in any frontier stratification, `S a ∩ closure (S b)` nonempty implies
`S a ⊆ closure (S b)`. -/
theorem IsFrontierStratification.subset_closure_of_inter_nonempty {X A : Type*}
    [TopologicalSpace X] {Y : Set X} {S : A → Set X} (h : IsFrontierStratification Y S)
    {a b : A} (hne : (S a ∩ closure (S b)).Nonempty) : S a ⊆ closure (S b) := by
  rcases hne with ⟨x, hxa, hxb⟩
  obtain ⟨B, hB⟩ := h.exists_closure_inter_eq b
  have hxY : x ∈ closure (S b) ∩ Y := ⟨hxb, h.stratum_subset a hxa⟩
  rw [hB] at hxY
  rcases mem_iUnion₂.mp hxY with ⟨c, hcB, hxc⟩
  have hac : a = c := by
    by_contra hne_ac
    exact disjoint_left.mp (h.pairwise_disjoint hne_ac) hxa hxc
  have hsub : ⋃ d ∈ B, S d ⊆ closure (S b) := hB ▸ inter_subset_left
  exact (subset_biUnion_of_mem (hac ▸ hcB)).trans hsub

/-- Frontier-incidence equivalence for nonempty strata: when `S a` is nonempty, `S a ⊆ closure
(S b)` holds if and only if `S a ∩ closure (S b)` is nonempty. -/
theorem IsFrontierStratification.subset_closure_iff_inter_nonempty {X A : Type*}
    [TopologicalSpace X] {Y : Set X} {S : A → Set X} (h : IsFrontierStratification Y S)
    {a b : A} (ha : (S a).Nonempty) :
    S a ⊆ closure (S b) ↔ (S a ∩ closure (S b)).Nonempty :=
  ⟨fun hsub ↦ let ⟨x, hx⟩ := ha; ⟨x, hx, hsub hx⟩, h.subset_closure_of_inter_nonempty⟩

/-- When `Y` is closed in `X`, the closure of each stratum `S a` equals the union of all strata
contained in `closure (S a)`. -/
theorem IsFrontierStratification.closure_eq_of_isClosed {X A : Type*} [TopologicalSpace X]
    {Y : Set X} {S : A → Set X} (h : IsFrontierStratification Y S) (hY : IsClosed Y) (a : A) :
    closure (S a) = ⋃ b ∈ {b | S b ⊆ closure (S a)}, S b := by
  refine Subset.antisymm (fun x hx ↦ ?_) (iUnion₂_subset fun _ hb ↦ hb)
  have hxY : x ∈ Y := hY.closure_subset_iff.mpr (h.stratum_subset a) hx
  rcases mem_iUnion.mp (h.iUnion_eq.symm ▸ hxY) with ⟨b, hxb⟩
  exact mem_biUnion (h.subset_closure_of_inter_nonempty ⟨x, hxb, hx⟩) hxb

/-- For any subset `Y : Set X`, `IsFrontierStratification Y S` is equivalent to `(⋃ a, S a) = Y`,
pairwise disjointness, and `(S a ∩ closure (S b)).Nonempty → S a ⊆ closure (S b)`. -/
theorem isFrontierStratification_iff_inter_closure_subset {X A : Type*} [TopologicalSpace X]
    {Y : Set X} {S : A → Set X} :
    IsFrontierStratification Y S ↔
      (⋃ a, S a) = Y ∧ Pairwise (Disjoint on S) ∧
        ∀ a b, (S a ∩ closure (S b)).Nonempty → S a ⊆ closure (S b) := by
  refine ⟨fun h ↦ ⟨h.iUnion_eq, h.pairwise_disjoint, fun _ _ ↦ h.subset_closure_of_inter_nonempty⟩,
    fun ⟨hunion, hdisj, hinc⟩ ↦ isFrontierStratification_iff.mpr ⟨hunion, hdisj, fun b ↦ ?_⟩⟩
  refine ⟨{a | (S a ∩ closure (S b)).Nonempty}, Subset.antisymm (fun x ⟨hxb, hxY⟩ ↦ ?_)
    (iUnion₂_subset fun a ha x hx ↦ ⟨hinc a b ha hx, (subset_iUnion S a).trans hunion.subset hx⟩)⟩
  rcases mem_iUnion.mp (hunion.symm ▸ hxY) with ⟨a, hxa⟩
  exact mem_biUnion ⟨x, hxa, hxb⟩ hxa

/-- A subset `E : Set X` is constructible relative to `S : A → Set X` if `E = ⋃ b ∈ B, S b` for
some `B : Set A`. -/
def IsConstructibleRel {X A : Type*} (S : A → Set X) (E : Set X) : Prop :=
  ∃ B : Set A, E = ⋃ b ∈ B, S b

/-- Unfolding characterization of `IsConstructibleRel S E` as a union of strata indexed by a subset
`B : Set A`. -/
@[grind =]
theorem isConstructibleRel_iff {X A : Type*} {S : A → Set X} {E : Set X} :
    IsConstructibleRel S E ↔ ∃ B : Set A, E = ⋃ b ∈ B, S b :=
  Iff.rfl

/-- Each relative closure `closure (S a) ∩ Y` in a frontier stratification is constructible
relative to `S`. -/
theorem IsFrontierStratification.isConstructibleRel_closure_inter {X A : Type*}
    [TopologicalSpace X] {Y : Set X} {S : A → Set X} (h : IsFrontierStratification Y S)
    (a : A) : IsConstructibleRel S (closure (S a) ∩ Y) :=
  h.exists_closure_inter_eq a

/-- Empty set constructibility relative to `S`. -/
theorem IsConstructibleRel.empty {X A : Type*} (S : A → Set X) : IsConstructibleRel S ∅ :=
  ⟨∅, by simp⟩

/-- Single stratum constructibility relative to `S`. -/
theorem IsConstructibleRel.stratum {X A : Type*} (S : A → Set X) (a : A) :
    IsConstructibleRel S (S a) :=
  ⟨{a}, by simp⟩

/-- Arbitrary union closure of `IsConstructibleRel`. -/
theorem IsConstructibleRel.iUnion {X A ι : Type*} {S : A → Set X} {E : ι → Set X}
    (hE : ∀ i, IsConstructibleRel S (E i)) : IsConstructibleRel S (⋃ i, E i) := by
  choose B hB using hE
  refine ⟨⋃ i, B i, Set.ext fun x ↦ ?_⟩
  simp only [hB, mem_iUnion]
  exact ⟨fun ⟨i, b, hb, hx⟩ ↦ ⟨b, ⟨i, hb⟩, hx⟩, fun ⟨b, ⟨i, hb⟩, hx⟩ ↦ ⟨i, b, hb, hx⟩⟩

/-- Bounded union closure of `IsConstructibleRel`. -/
theorem IsConstructibleRel.biUnion {X A ι : Type*} {S : A → Set X} {I : Set ι} {E : ι → Set X}
    (hE : ∀ i ∈ I, IsConstructibleRel S (E i)) : IsConstructibleRel S (⋃ i ∈ I, E i) := by
  rw [biUnion_eq_iUnion]
  exact IsConstructibleRel.iUnion fun i ↦ hE i.1 i.2

/-- Total union `⋃ a, S a` constructibility relative to `S`. -/
theorem IsConstructibleRel.iUnion_stratum {X A : Type*} (S : A → Set X) :
    IsConstructibleRel S (⋃ a, S a) :=
  IsConstructibleRel.iUnion (IsConstructibleRel.stratum S)

/-- Binary union closure of `IsConstructibleRel`. -/
theorem IsConstructibleRel.union {X A : Type*} {S : A → Set X} {E₁ E₂ : Set X}
    (h₁ : IsConstructibleRel S E₁) (h₂ : IsConstructibleRel S E₂) :
    IsConstructibleRel S (E₁ ∪ E₂) := by
  rcases h₁ with ⟨B₁, rfl⟩
  rcases h₂ with ⟨B₂, rfl⟩
  exact ⟨B₁ ∪ B₂, (biUnion_union B₁ B₂ S).symm⟩

/-- Binary intersection closure of `IsConstructibleRel` along pairwise disjoint strata. -/
theorem IsConstructibleRel.inter {X A : Type*} {S : A → Set X}
    (hdisj : Pairwise (Disjoint on S)) {E₁ E₂ : Set X}
    (h₁ : IsConstructibleRel S E₁) (h₂ : IsConstructibleRel S E₂) :
    IsConstructibleRel S (E₁ ∩ E₂) := by
  rcases h₁ with ⟨B₁, rfl⟩
  rcases h₂ with ⟨B₂, rfl⟩
  refine ⟨B₁ ∩ B₂, Set.ext fun x ↦ ?_⟩
  simp only [mem_inter_iff, mem_iUnion]
  refine ⟨fun ⟨⟨a₁, ha₁, hx₁⟩, ⟨a₂, ha₂, hx₂⟩⟩ ↦ ?_,
    fun ⟨a, ⟨ha₁, ha₂⟩, hx⟩ ↦ ⟨⟨a, ha₁, hx⟩, ⟨a, ha₂, hx⟩⟩⟩
  have heq : a₁ = a₂ := by
    by_contra hne
    exact disjoint_left.mp (hdisj hne) hx₁ hx₂
  exact ⟨a₁, ⟨ha₁, heq ▸ ha₂⟩, hx₁⟩

/-- Set-difference closure of `IsConstructibleRel` along pairwise disjoint strata. -/
theorem IsConstructibleRel.sdiff {X A : Type*} {S : A → Set X}
    (hdisj : Pairwise (Disjoint on S)) {E₁ E₂ : Set X}
    (h₁ : IsConstructibleRel S E₁) (h₂ : IsConstructibleRel S E₂) :
    IsConstructibleRel S (E₁ \ E₂) := by
  rcases h₁ with ⟨B₁, rfl⟩
  rcases h₂ with ⟨B₂, rfl⟩
  refine ⟨B₁ \ B₂, Set.ext fun x ↦ ?_⟩
  simp only [mem_sdiff, mem_iUnion]
  refine ⟨fun ⟨⟨a, ha₁, hx⟩, hnot⟩ ↦ ⟨a, ⟨ha₁, fun ha₂ ↦ hnot ⟨a, ha₂, hx⟩⟩, hx⟩,
    fun ⟨a, ⟨ha₁, ha₂⟩, hx⟩ ↦ ⟨⟨a, ha₁, hx⟩, fun ⟨b, hb₂, hxb⟩ ↦ ?_⟩⟩
  have heq : a = b := by
    by_contra hne
    exact disjoint_left.mp (hdisj hne) hx hxb
  exact ha₂ (heq ▸ hb₂)

/-- Complement closure of `IsConstructibleRel` along pairwise disjoint strata covering `univ`. -/
theorem IsConstructibleRel.compl {X A : Type*} {S : A → Set X} (hunion : (⋃ a, S a) = univ)
    (hdisj : Pairwise (Disjoint on S)) {E : Set X} (hE : IsConstructibleRel S E) :
    IsConstructibleRel S Eᶜ := by
  rw [compl_eq_univ_sdiff, ← hunion]
  exact (IsConstructibleRel.iUnion_stratum S).sdiff hdisj hE

/-- Preimage stability of `IsConstructibleRel` along `f : X → Y`. -/
theorem IsConstructibleRel.preimage {X Y A : Type*} {S : A → Set Y} (f : X → Y) {E : Set Y}
    (hE : IsConstructibleRel S E) : IsConstructibleRel (fun a ↦ f ⁻¹' S a) (f ⁻¹' E) := by
  rcases hE with ⟨B, rfl⟩
  exact ⟨B, by simp [preimage_iUnion]⟩

/-- Three-stratum real sign partition `(-∞, 0) ⊔ {0} ⊔ (0, ∞)` of `ℝ`. -/
@[expose]
def realSignStrata : Fin 3 → Set ℝ
  | 0 => Iio 0
  | 1 => {0}
  | 2 => Ioi 0

/-- The negative ray stratum `(-∞, 0)` of `realSignStrata`. -/
@[simp, grind =]
theorem realSignStrata_zero : realSignStrata 0 = Iio 0 := by rfl

/-- The origin stratum `{0}` of `realSignStrata`. -/
@[simp, grind =]
theorem realSignStrata_one : realSignStrata 1 = {0} := by rfl

/-- The positive ray stratum `(0, ∞)` of `realSignStrata`. -/
@[simp, grind =]
theorem realSignStrata_two : realSignStrata 2 = Ioi 0 := by rfl

/-- The real sign partition `realSignStrata` is a frontier stratification of `ℝ`. -/
theorem isFrontierStratification_realSignStrata :
    IsFrontierStratification univ realSignStrata := by
  refine isFrontierStratification_iff.mpr ⟨Set.ext fun x ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp only [mem_iUnion, mem_univ, iff_true]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact ⟨0, hx⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, hx⟩
  · rw [Function.onFun, disjoint_left]
    intro x hx₁ hx₂
    fin_cases i <;> fin_cases j <;>
      first | exact hij rfl | (
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, realSignStrata_zero,
          realSignStrata_one, realSignStrata_two, mem_Iio, mem_singleton_iff,
          mem_Ioi] at hx₁ hx₂
        linarith)
  · fin_cases i
    · refine ⟨{0, 1}, ?_⟩
      ext x
      simp [closure_Iio, le_iff_lt_or_eq]
    · exact ⟨{1}, by simp⟩
    · refine ⟨{2, 1}, ?_⟩
      ext x
      simp [closure_Ioi, le_iff_lt_or_eq, eq_comm]

/-- On `ℝ`, the two-piece partition `(0, 1) ⊔ [1, ∞)` of `(0, ∞)` fails the relative frontier
axiom: `1 ∈ [1, ∞) ∩ closure (0, 1)` forces `[1, ∞) ⊆ closure (0, 1)`, whereas
`2 ∈ [1, ∞) \ closure (0, 1)`. -/
theorem not_isFrontierStratification_Ioo_Ici :
    ¬ IsFrontierStratification (Ioi (0 : ℝ))
      (fun i : Fin 2 ↦ if i = 0 then Ioo 0 1 else Ici 1) := fun h ↦ by
  let S : Fin 2 → Set ℝ := fun i ↦ if i = 0 then Ioo 0 1 else Ici 1
  have h1 : (1 : ℝ) ∈ S 1 ∩ closure (S 0) := by
    refine ⟨by simp [S], ?_⟩
    simp [S, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  have hsub : S 1 ⊆ closure (S 0) := h.subset_closure_of_inter_nonempty ⟨1, h1⟩
  have h2mem : (2 : ℝ) ∈ closure (S 0) := hsub (by simp [S])
  have h2cl : (2 : ℝ) ∈ Icc (0 : ℝ) 1 := by
    simp [S, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at h2mem
  norm_num at h2cl

example : IsFrontierStratification (Ioi (0 : ℝ)) (fun _ : Unit ↦ Ioi (0 : ℝ)) := by
  refine isFrontierStratification_iff.mpr ⟨iUnion_const _, fun a b hab ↦ ?_, fun _ ↦ ⟨{()}, ?_⟩⟩
  · exact (hab rfl).elim
  · ext x; simp [closure_Ioi]

example :
    IsFrontierStratification (Ioi (0 : ℝ))
      (fun i : Fin 3 ↦ match i with | 0 => Ioo 0 1 | 1 => {1} | 2 => Ioi 1) := by
  let S : Fin 3 → Set ℝ := fun i ↦ match i with | 0 => Ioo 0 1 | 1 => {1} | 2 => Ioi 1
  refine isFrontierStratification_iff.mpr ⟨Set.ext fun x ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp only [mem_iUnion, mem_Ioi]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hx ↦ ?_⟩
    · fin_cases i
      · exact (mem_Ioo.mp hi).left
      · rw [mem_singleton_iff.mp hi]; norm_num
      · exact lt_trans zero_lt_one (mem_Ioi.mp hi)
    · rcases lt_trichotomy x 1 with hlt | rfl | hgt
      · exact ⟨0, hx, hlt⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, hgt⟩
  · rw [Function.onFun, disjoint_left]
    intro x hx₁ hx₂
    fin_cases i <;> fin_cases j <;>
      first | exact hij rfl | (
        simp only [mem_Ioo, mem_singleton_iff, mem_Ioi] at hx₁ hx₂
        linarith)
  · fin_cases i
    · refine ⟨{0, 1}, Set.ext fun x ↦ ?_⟩
      simp only [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1), mem_inter_iff, mem_Icc, mem_Ioi,
        mem_iUnion, mem_insert_iff, mem_singleton_iff]
      refine ⟨fun ⟨⟨_, hx1⟩, hx0⟩ ↦ ?_, fun ⟨b, hb, hxb⟩ ↦ ?_⟩
      · rcases eq_or_lt_of_le hx1 with rfl | hlt
        · exact ⟨1, Or.inr rfl, rfl⟩
        · exact ⟨0, Or.inl rfl, hx0, hlt⟩
      · rcases hb with rfl | rfl
        · exact ⟨⟨hxb.left.le, hxb.right.le⟩, hxb.left⟩
        · rw [mem_singleton_iff.mp hxb]
          exact ⟨⟨zero_le_one, le_rfl⟩, zero_lt_one⟩
    · refine ⟨{1}, Set.ext fun x ↦ ?_⟩
      simp only [closure_singleton, mem_inter_iff, mem_singleton_iff, mem_Ioi, mem_iUnion]
      exact ⟨fun ⟨hx, _⟩ ↦ ⟨1, rfl, hx⟩, fun ⟨_, rfl, hx⟩ ↦ ⟨hx, hx ▸ zero_lt_one⟩⟩
    · refine ⟨{2, 1}, Set.ext fun x ↦ ?_⟩
      simp only [closure_Ioi, mem_inter_iff, mem_Ici, mem_Ioi, mem_iUnion, mem_insert_iff,
        mem_singleton_iff]
      refine ⟨fun ⟨hx1, _⟩ ↦ ?_, fun ⟨b, hb, hxb⟩ ↦ ?_⟩
      · rcases eq_or_lt_of_le hx1 with rfl | hgt
        · exact ⟨1, Or.inr rfl, rfl⟩
        · exact ⟨2, Or.inl rfl, hgt⟩
      · rcases hb with rfl | rfl
        · exact ⟨hxb.le, lt_trans zero_lt_one hxb⟩
        · rw [mem_singleton_iff.mp hxb]
          exact ⟨le_rfl, zero_lt_one⟩

example : IsConstructibleRel realSignStrata (Iic (0 : ℝ)) ∧
    ¬ IsConstructibleRel realSignStrata (Ioo (-1 : ℝ) 1) := by
  refine ⟨⟨{0, 1}, by ext x; simp [le_iff_lt_or_eq]⟩, fun ⟨B, hB⟩ ↦ ?_⟩
  have hmem : (-1 / 2 : ℝ) ∈ ⋃ b ∈ B, realSignStrata b :=
    hB ▸ mem_Ioo.mpr ⟨by norm_num, by norm_num⟩
  rcases mem_iUnion₂.mp hmem with ⟨b, hbB, hxb⟩
  have hb0 : b = 0 := by
    fin_cases b
    · rfl
    · simp at hxb
    · linarith [show (0 : ℝ) < -1 / 2 by simpa using hxb]
  have hneg2 : (-2 : ℝ) ∈ Ioo (-1) 1 :=
    hB.symm ▸ mem_biUnion (hb0 ▸ hbB) (by simp : (-2 : ℝ) ∈ realSignStrata 0)
  linarith [(mem_Ioo.mp hneg2).left]

/-- A function `f : X → M` is constant along `S : A → Set X` if `f x = f y` whenever `x, y ∈ S a`
for some `a : A`. -/
def IsStratumConstant {X A M : Type*} (S : A → Set X) (f : X → M) : Prop :=
  ∀ a : A, ∀ x ∈ S a, ∀ y ∈ S a, f x = f y

/-- Unfolding characterization of `IsStratumConstant S f` as constancy on each stratum `S a`. -/
@[grind =]
theorem isStratumConstant_iff {X A M : Type*} {S : A → Set X} {f : X → M} :
    IsStratumConstant S f ↔ ∀ a : A, ∀ x ∈ S a, ∀ y ∈ S a, f x = f y :=
  Iff.rfl

/-- A function `f : X → M` into a type with zero is supported and constant along `S` if `f` is
constant on each `S a` and vanishes outside `⋃ a, S a`. -/
def IsSupportedStratumConstant {X A M : Type*} [Zero M] (S : A → Set X) (f : X → M) : Prop :=
  IsStratumConstant S f ∧ ∀ x, (∀ a, x ∉ S a) → f x = 0

/-- Unfolding characterization of `IsSupportedStratumConstant S f`. -/
@[grind =]
theorem isSupportedStratumConstant_iff {X A M : Type*} [Zero M]
    {S : A → Set X} {f : X → M} :
    IsSupportedStratumConstant S f ↔
      IsStratumConstant S f ∧ ∀ x, (∀ a, x ∉ S a) → f x = 0 :=
  Iff.rfl

/-- Along pairwise disjoint strata `S`, each constant indicator `(S b).indicator fun _ ↦ m` is
supported and constant along `S`. -/
theorem isSupportedStratumConstant_indicator_const {X A M : Type*} [Zero M]
    {S : A → Set X} (hdisj : Pairwise (Disjoint on S)) (b : A) (m : M) :
    IsSupportedStratumConstant S ((S b).indicator fun _ ↦ m) := by
  refine ⟨fun a x hx y hy ↦ ?_, fun x hx ↦ Set.indicator_of_notMem (hx b) _⟩
  by_cases hab : a = b
  · subst hab
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem (disjoint_left.mp (hdisj hab) hx),
      Set.indicator_of_notMem (disjoint_left.mp (hdisj hab) hy)]

/-- The `R`-submodule of functions `X → M` constant along every stratum `S a`. -/
def stratumConstantSubmodule (R : Type*) [Semiring R] {X A : Type*} (S : A → Set X)
    (M : Type*) [AddCommMonoid M] [Module R M] : Submodule R (X → M) where
  carrier := {f | IsStratumConstant S f}
  zero_mem' _ _ _ _ _ := rfl
  add_mem' {f g} hf hg a x hx y hy := by simp [hf a x hx y hy, hg a x hx y hy]
  smul_mem' r {f} hf a x hx y hy := by simp [hf a x hx y hy]

/-- Membership characterization for `stratumConstantSubmodule R S M`. -/
@[simp, grind =]
theorem mem_stratumConstantSubmodule_iff {R : Type*} [Semiring R]
    {X A M : Type*} [AddCommMonoid M] [Module R M] {S : A → Set X} {f : X → M} :
    f ∈ stratumConstantSubmodule R S M ↔ IsStratumConstant S f :=
  Iff.rfl

/-- The `R`-submodule of functions `X → M` supported and constant along `S`. -/
def supportedStratumConstantSubmodule (R : Type*) [Semiring R] {X A : Type*} (S : A → Set X)
    (M : Type*) [AddCommMonoid M] [Module R M] : Submodule R (X → M) where
  carrier := {f | IsSupportedStratumConstant S f}
  zero_mem' := ⟨fun _ _ _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  add_mem' {f g} hf hg :=
    ⟨fun a x hx y hy ↦ by simp [hf.left a x hx y hy, hg.left a x hx y hy],
      fun x hx ↦ by simp [hf.right x hx, hg.right x hx]⟩
  smul_mem' r {f} hf :=
    ⟨fun a x hx y hy ↦ by simp [hf.left a x hx y hy],
      fun x hx ↦ by simp [hf.right x hx]⟩

/-- Membership characterization for `supportedStratumConstantSubmodule R S M`. -/
@[simp, grind =]
theorem mem_supportedStratumConstantSubmodule_iff {R : Type*} [Semiring R]
    {X A M : Type*} [AddCommMonoid M] [Module R M] {S : A → Set X} {f : X → M} :
    f ∈ supportedStratumConstantSubmodule R S M ↔ IsSupportedStratumConstant S f :=
  Iff.rfl

/-- Inclusion `supportedStratumConstantSubmodule R S M ≤ stratumConstantSubmodule R S M`. -/
theorem supportedStratumConstantSubmodule_le (R : Type*) [Semiring R] {X A : Type*}
    (S : A → Set X) (M : Type*) [AddCommMonoid M] [Module R M] :
    supportedStratumConstantSubmodule R S M ≤ stratumConstantSubmodule R S M :=
  fun _ hf ↦ hf.left

/-- The subring of functions `X → R` into a ring `R` constant on every stratum `S a`. -/
def stratumConstantSubring (R : Type*) [Ring R] {X A : Type*} (S : A → Set X) :
    Subring (X → R) where
  carrier := {f | IsStratumConstant S f}
  mul_mem' {f g} hf hg a x hx y hy := by simp [hf a x hx y hy, hg a x hx y hy]
  one_mem' _ _ _ _ _ := rfl
  add_mem' {f g} hf hg a x hx y hy := by simp [hf a x hx y hy, hg a x hx y hy]
  zero_mem' _ _ _ _ _ := rfl
  neg_mem' {f} hf a x hx y hy := by simp [hf a x hx y hy]

/-- Membership characterization for `stratumConstantSubring R S`. -/
@[simp, grind =]
theorem mem_stratumConstantSubring_iff {R : Type*} [Ring R] {X A : Type*}
    {S : A → Set X} {f : X → R} :
    f ∈ stratumConstantSubring R S ↔ IsStratumConstant S f :=
  Iff.rfl

/-- Over any ring `R` and pairwise disjoint strata `S`, each constant indicator
`(S b).indicator fun _ ↦ r` belongs to `stratumConstantSubring R S`. -/
theorem indicator_const_mem_stratumConstantSubring {R : Type*} [Ring R] {X A : Type*}
    {S : A → Set X} (hdisj : Pairwise (Disjoint on S)) (b : A) (r : R) :
    ((S b).indicator fun _ ↦ r) ∈ stratumConstantSubring R S :=
  (isSupportedStratumConstant_indicator_const hdisj b r).left

/-- Finite-support linear combination `∑ᶠ a : A, (S a).indicator (fun _ ↦ c a) x` over an
arbitrary index type `A`. -/
noncomputable def stratumLinearComb {X A M : Type*} [AddCommMonoid M] (S : A → Set X)
    (c : A → M) (x : X) : M :=
  ∑ᶠ a : A, (S a).indicator (fun _ ↦ c a) x

/-- Evaluating `stratumLinearComb` on the zero coefficient family yields `0`. -/
@[simp, grind =]
theorem stratumLinearComb_zero {X A M : Type*} [AddCommMonoid M] (S : A → Set X) (x : X) :
    stratumLinearComb S (0 : A → M) x = 0 := by
  simp [stratumLinearComb]

/-- Along pairwise disjoint strata, `stratumLinearComb S c` evaluates to `c a` on `S a`. -/
theorem stratumLinearComb_of_mem {X A M : Type*} [AddCommMonoid M]
    {S : A → Set X} (hdisj : Pairwise (Disjoint on S)) (c : A → M) {a : A} {x : X}
    (hx : x ∈ S a) : stratumLinearComb S c x = c a := by
  rw [stratumLinearComb, finsum_eq_single _ a]
  · exact Set.indicator_of_mem hx _
  · intro b hba
    exact Set.indicator_of_notMem (disjoint_left.mp (hdisj hba.symm) hx) _

/-- Outside `⋃ a, S a`, `stratumLinearComb S c` evaluates to `0`. -/
theorem stratumLinearComb_of_forall_notMem {X A M : Type*} [AddCommMonoid M]
    {S : A → Set X} (c : A → M) {x : X} (hx : ∀ a, x ∉ S a) :
    stratumLinearComb S c x = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun a ↦ Set.indicator_of_notMem (hx a) _

/-- Additivity of `stratumLinearComb` over a finite index type `A`. -/
theorem stratumLinearComb_add {X A M : Type*} [Finite A] [AddCommMonoid M]
    (S : A → Set X) (c₁ c₂ : A → M) (x : X) :
    stratumLinearComb S (c₁ + c₂) x = stratumLinearComb S c₁ x + stratumLinearComb S c₂ x := by
  simp only [stratumLinearComb, Pi.add_apply]
  rw [← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  congr 1
  ext a
  by_cases hx : x ∈ S a <;> simp [hx]

/-- Additivity of `stratumLinearComb` along pairwise disjoint strata (without finiteness on `A`). -/
theorem stratumLinearComb_add_of_pairwise_disjoint {X A M : Type*} [AddCommMonoid M]
    {S : A → Set X} (hdisj : Pairwise (Disjoint on S)) (c₁ c₂ : A → M) (x : X) :
    stratumLinearComb S (c₁ + c₂) x = stratumLinearComb S c₁ x + stratumLinearComb S c₂ x := by
  by_cases hex : ∃ a, x ∈ S a
  · obtain ⟨a, hxa⟩ := hex
    rw [stratumLinearComb_of_mem hdisj _ hxa, stratumLinearComb_of_mem hdisj _ hxa,
      stratumLinearComb_of_mem hdisj _ hxa, Pi.add_apply]
  · push Not at hex
    rw [stratumLinearComb_of_forall_notMem _ hex, stratumLinearComb_of_forall_notMem _ hex,
      stratumLinearComb_of_forall_notMem _ hex, add_zero]

/-- Scalar-multiplication compatibility of `stratumLinearComb` over a finite index type `A`. -/
theorem stratumLinearComb_smul {R X A M : Type*} [Semiring R] [Finite A] [AddCommMonoid M]
    [Module R M] (S : A → Set X) (r : R) (c : A → M) (x : X) :
    stratumLinearComb S (r • c) x = r • stratumLinearComb S c x := by
  simp only [stratumLinearComb, Pi.smul_apply]
  rw [smul_finsum' r (Set.toFinite _)]
  congr 1
  ext a
  by_cases hx : x ∈ S a <;> simp [hx]

/-- Scalar-multiplication compatibility of `stratumLinearComb` along pairwise disjoint strata
(without finiteness on `A`). -/
theorem stratumLinearComb_smul_of_pairwise_disjoint {R X A M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] {S : A → Set X} (hdisj : Pairwise (Disjoint on S))
    (r : R) (c : A → M) (x : X) :
    stratumLinearComb S (r • c) x = r • stratumLinearComb S c x := by
  by_cases hex : ∃ a, x ∈ S a
  · obtain ⟨a, hxa⟩ := hex
    rw [stratumLinearComb_of_mem hdisj _ hxa, stratumLinearComb_of_mem hdisj _ hxa, Pi.smul_apply]
  · push Not at hex
    rw [stratumLinearComb_of_forall_notMem _ hex, stratumLinearComb_of_forall_notMem _ hex,
      smul_zero]

/-- Finite-sum expansion of `stratumLinearComb S c x` when `[Fintype A]`. -/
theorem stratumLinearComb_eq_sum {X A M : Type*} [Fintype A] [AddCommMonoid M]
    (S : A → Set X) (c : A → M) (x : X) :
    stratumLinearComb S c x = ∑ a : A, (S a).indicator (fun _ ↦ c a) x :=
  finsum_eq_sum_of_fintype _

/-- Over a semiring `R` and `[Fintype A]`, `stratumLinearComb S c x` expands in the indicator
basis `(S a).indicator fun _ ↦ (1 : R)`. -/
theorem stratumLinearComb_eq_sum_indicator {R X A : Type*} [Semiring R] [Fintype A]
    (S : A → Set X) (c : A → R) (x : X) :
    stratumLinearComb S c x = ∑ a : A, c a * (S a).indicator (fun _ ↦ (1 : R)) x := by
  rw [stratumLinearComb_eq_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases hx : x ∈ S a <;> simp [hx]

/-- Along pairwise disjoint strata, `stratumLinearComb S c` is supported and constant along `S`. -/
theorem isSupportedStratumConstant_stratumLinearComb {X A M : Type*} [AddCommMonoid M]
    {S : A → Set X} (hdisj : Pairwise (Disjoint on S)) (c : A → M) :
    IsSupportedStratumConstant S (stratumLinearComb S c) :=
  ⟨fun _ x hx y hy ↦ by
      rw [stratumLinearComb_of_mem hdisj c hx, stratumLinearComb_of_mem hdisj c hy],
    fun _ hx ↦ stratumLinearComb_of_forall_notMem c hx⟩

/-- Every supported stratum-constant function along pairwise disjoint strata equals
`stratumLinearComb` evaluated at any choice of stratum reference points. -/
theorem eq_stratumLinearComb_of_isSupportedStratumConstant {X A M : Type*} [AddCommMonoid M]
    {S : A → Set X} (hdisj : Pairwise (Disjoint on S))
    {p : A → X} (hp : ∀ a, p a ∈ S a) {f : X → M} (hf : IsSupportedStratumConstant S f) :
    f = stratumLinearComb S (fun a ↦ f (p a)) := by
  ext x
  by_cases hex : ∃ a, x ∈ S a
  · obtain ⟨a, hxa⟩ := hex
    rw [stratumLinearComb_of_mem hdisj _ hxa]
    exact hf.left a x hxa (p a) (hp a)
  · push Not at hex
    rw [hf.right x hex, stratumLinearComb_of_forall_notMem _ hex]

/-- Canonical `R`-linear isomorphism `(A → M) ≃ₗ[R] supportedStratumConstantSubmodule R S M`
along pairwise disjoint strata `S : A → Set X` (with arbitrary index type `A`) and reference
points `p a ∈ S a`. -/
noncomputable def supportedStratumConstantLinearEquiv (R : Type*) [Semiring R] {X A : Type*}
    {S : A → Set X} (M : Type*) [AddCommMonoid M] [Module R M]
    (hdisj : Pairwise (Disjoint on S)) (p : A → X) (hp : ∀ a, p a ∈ S a) :
    (A → M) ≃ₗ[R] supportedStratumConstantSubmodule R S M where
  toFun c := ⟨stratumLinearComb S c, isSupportedStratumConstant_stratumLinearComb hdisj c⟩
  map_add' c₁ c₂ :=
    Subtype.ext (funext (stratumLinearComb_add_of_pairwise_disjoint hdisj c₁ c₂))
  map_smul' r c :=
    Subtype.ext (funext (stratumLinearComb_smul_of_pairwise_disjoint hdisj r c))
  invFun f a := (f : X → M) (p a)
  left_inv c := funext fun a ↦ stratumLinearComb_of_mem hdisj c (hp a)
  right_inv f := Subtype.ext (funext fun x ↦
    (congrFun (eq_stratumLinearComb_of_isSupportedStratumConstant hdisj hp f.property) x).symm)

/-- Forward evaluation of `supportedStratumConstantLinearEquiv` yields `stratumLinearComb S c x`. -/
@[simp, grind =]
theorem supportedStratumConstantLinearEquiv_apply (R : Type*) [Semiring R]
    {X A : Type*} {S : A → Set X} (M : Type*) [AddCommMonoid M] [Module R M]
    (hdisj : Pairwise (Disjoint on S)) (p : A → X) (hp : ∀ a, p a ∈ S a) (c : A → M) (x : X) :
    (supportedStratumConstantLinearEquiv R M hdisj p hp c : X → M) x =
      stratumLinearComb S c x := by rfl

/-- Inverse evaluation of `supportedStratumConstantLinearEquiv`: samples `f` at `p a ∈ S a`. -/
@[simp, grind =]
theorem supportedStratumConstantLinearEquiv_symm_apply (R : Type*) [Semiring R]
    {X A : Type*} {S : A → Set X} (M : Type*) [AddCommMonoid M] [Module R M]
    (hdisj : Pairwise (Disjoint on S)) (p : A → X) (hp : ∀ a, p a ∈ S a)
    (f : supportedStratumConstantSubmodule R S M) (a : A) :
    (supportedStratumConstantLinearEquiv R M hdisj p hp).symm f a = (f : X → M) (p a) := by rfl

example :
    let S : ℕ → Set ℝ := fun n ↦ Ico (n : ℝ) (n + 1)
    ∃ hdisj : Pairwise (Disjoint on S),
      let p : ℕ → ℝ := fun n ↦ n
      let hp : ∀ n, p n ∈ S n := fun n ↦ ⟨le_rfl, lt_add_one (n : ℝ)⟩
      let e := supportedStratumConstantLinearEquiv ℤ (S := S) ℤ hdisj p hp
      let c : ℕ → ℤ := fun n ↦ (n : ℤ) ^ 2
      (e c : ℝ → ℤ) (3 / 2 : ℝ) = 1 ∧ (e c : ℝ → ℤ) (-1 : ℝ) = 0 ∧ e.symm (e c) 5 = 25 := by
  intro S
  have hdisj : Pairwise (Disjoint on S) := by
    intro m n hmn
    wlog hlt : m < n generalizing m n
    · exact (this hmn.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hmn.symm)).symm
    rw [Function.onFun, disjoint_left]
    intro x hxm hxn
    have hm1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
    linarith [hxm.right, hxn.left]
  refine ⟨hdisj, ?_⟩
  intro p hp e c
  refine ⟨?_, ?_, ?_⟩
  · have h32 : (3 / 2 : ℝ) ∈ S 1 := by simp only [S, Nat.cast_one]; norm_num
    simpa [e, c] using stratumLinearComb_of_mem hdisj c h32
  · have hneg1 : ∀ n : ℕ, (-1 : ℝ) ∉ S n := fun n hmem ↦ by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith [hmem.left]
    simpa [e] using stratumLinearComb_of_forall_notMem c hneg1
  · simp [e, stratumLinearComb_of_mem hdisj c (hp 5), c]

end PaperLib.TopologicalSpace

end FrontierStratification
