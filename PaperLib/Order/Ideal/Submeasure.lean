/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Ideal.Basic

/-!
# Submeasures, Lower Semicontinuous Submeasures, and Exhaustive $P$-Ideals

This module develops submeasures on power sets (`Order.Submeasure`), lower semicontinuous
submeasures (lscsms) on `ℕ` (`Order.Submeasure.IsLsc`), their exhaustive ideals
(`Order.Submeasure.exhIdeal`), countable subadditivity of every lscsm, the $P$-ideal property and
$\boldsymbol{\Pi}^0_3$ ($F_{\sigma\delta}$) analyticity of `φ.exhIdeal`, explicit lscsm
realizations of `Order.Ideal.finite ℕ`, `Order.Ideal.densityZero`, and
`Order.Ideal.summableIdeal s`, and the resulting class `Order.Ideal.IsLscExhIdeal` of exhaustive
ideals of lower semicontinuous submeasures on `ℕ`. All results are proved in PaperLib under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `Order.Submeasure`: submeasures `φ : Set α → ℝ≥0∞` vanishing on `∅`, monotone, finitely
  subadditive, and finite on singletons, with `FunLike`, `@[ext]`, and finite-union API.
- `Order.Submeasure.IsLsc`: lower semicontinuous submeasures on `ℕ`.
- `Order.Submeasure.exhIdeal`: the exhaustive ideal `Exh(φ)` on `Set ℕ`.
- `Order.Submeasure.finSubmeasure`, `Order.Submeasure.cardSubmeasure`,
  `Order.Submeasure.densitySubmeasure`, `Order.Submeasure.summableSubmeasure`: explicit lscsm
  realizations of the finite, density-zero, and summable ideals on `ℕ`.
- `Order.Ideal.IsLscExhIdeal`: ideals on `ℕ` realized as exhaustive ideals of lscsms.

## Main results

- `Order.Submeasure.IsLsc.iUnion_le`: countable subadditivity of lower semicontinuous submeasures.
- `Order.Submeasure.IsLsc.isPIdeal_exhIdeal`: every `φ.exhIdeal` for an lscsm `φ` is a $P$-ideal.
- `Order.Submeasure.IsLsc.isBoldfacePi0_three_cantorSet_exhIdeal`,
  `Order.Submeasure.IsLsc.isAnalytic_exhIdeal`: $\boldsymbol{\Pi}^0_3$ Cantor-space Borel
  complexity and analyticity of `φ.exhIdeal`.
- `Order.Ideal.isLscExhIdeal_finite`, `Order.Ideal.isLscExhIdeal_densityZero`,
  `Order.Ideal.isLscExhIdeal_summableIdeal`,
  `Order.Ideal.not_isLscExhIdeal_of_isAdmissible_isMaximal`: positive realizations and exclusion of
  maximal admissible ideals.

## References

- S. Solecki, *Analytic ideals and their applications*, Annals of Pure and Applied Logic **99**
  (1999), 51–72. doi:10.1016/S0168-0072(98)00051-7
- I. Farah, *Analytic quotients: theory of liftings for quotients over analytic ideals on the
  integers*, Memoirs of the American Mathematical Society **148** (2000), no. 702.
  doi:10.1090/memo/0702
- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics **156**,
  Springer, 1995. doi:10.1007/978-1-4612-4190-4
- P. R. Halmos, *Measure Theory*, Springer, 1950. doi:10.1007/978-1-4684-9440-2
-/

public section

open scoped ENNReal NNReal Topology

namespace Order

/-- A *submeasure* on a type `α`: a `[0, ∞]`-valued set function vanishing on `∅`, monotone under
set inclusion, finitely subadditive on binary unions, and finite on every singleton. -/
structure Submeasure (α : Type*) where
  /-- Underlying `[0, ∞]`-valued set function. -/
  toFun : Set α → ℝ≥0∞
  /-- A submeasure assigns `0` to the empty set. -/
  empty' : toFun ∅ = 0
  /-- Monotonicity of a submeasure under set inclusion. -/
  mono' : ∀ ⦃A B : Set α⦄, A ⊆ B → toFun A ≤ toFun B
  /-- Finite subadditivity of a submeasure under binary union. -/
  union_le' : ∀ A B : Set α, toFun (A ∪ B) ≤ toFun A + toFun B
  /-- Every singleton has finite submeasure. -/
  singleton_lt_top' : ∀ a : α, toFun {a} < ⊤

namespace Submeasure

section BasicAPI

variable {α : Type*}

/-- Function-like coercion from `Order.Submeasure α` to `Set α → ℝ≥0∞`. -/
instance instFunLike : FunLike (Submeasure α) (Set α) ℝ≥0∞ where
  coe φ := φ.toFun
  coe_injective φ ψ h := by
    cases φ
    cases ψ
    congr

/-- Simplification of a bundled `Submeasure.mk` coercion to its underlying function. -/
@[simp, grind =]
lemma coe_mk (toFun : Set α → ℝ≥0∞) (h0 : toFun ∅ = 0)
    (hmono : ∀ ⦃A B : Set α⦄, A ⊆ B → toFun A ≤ toFun B)
    (hunion : ∀ A B : Set α, toFun (A ∪ B) ≤ toFun A + toFun B)
    (hsing : ∀ a : α, toFun {a} < ⊤) :
    ((⟨toFun, h0, hmono, hunion, hsing⟩ : Submeasure α) : Set α → ℝ≥0∞) = toFun :=
  rfl

/-- Extensionality for submeasures on `α`. -/
@[ext]
theorem ext {φ ψ : Submeasure α} (h : ∀ A : Set α, φ A = ψ A) : φ = ψ :=
  DFunLike.ext φ ψ h

/-- A submeasure evaluates to `0` on `∅`. -/
@[simp]
theorem empty (φ : Submeasure α) : φ ∅ = 0 :=
  φ.empty'

/-- Monotonicity of a submeasure under set inclusion `A ⊆ B`. -/
theorem mono (φ : Submeasure α) {A B : Set α} (h : A ⊆ B) : φ A ≤ φ B :=
  φ.mono' h

/-- Monotonicity of a submeasure viewed as an order-preserving function `Set α → ℝ≥0∞`. -/
theorem monotone (φ : Submeasure α) : Monotone φ :=
  fun _ _ h ↦ φ.mono h

/-- Finite subadditivity of a submeasure under binary union `A ∪ B`. -/
theorem union_le (φ : Submeasure α) (A B : Set α) : φ (A ∪ B) ≤ φ A + φ B :=
  φ.union_le' A B

/-- Every singleton has strictly finite submeasure `< ⊤`. -/
theorem singleton_lt_top (φ : Submeasure α) (a : α) : φ {a} < ⊤ :=
  φ.singleton_lt_top' a

/-- Every singleton has finite submeasure `≠ ⊤`. -/
theorem singleton_ne_top (φ : Submeasure α) (a : α) : φ {a} ≠ ⊤ :=
  (φ.singleton_lt_top a).ne

/-- Every finite subset of `α` has finite submeasure `< ⊤`. -/
theorem finite_lt_top (φ : Submeasure α) {F : Set α} (hF : F.Finite) : φ F < ⊤ := by
  induction F, hF using Set.Finite.induction_on with
  | empty => simp
  | @insert a s _ _ ih =>
    rw [Set.insert_eq]
    exact (φ.union_le {a} s).trans_lt (ENNReal.add_lt_top.mpr ⟨φ.singleton_lt_top a, ih⟩)

/-- Finite subadditivity of a submeasure over any `Finset`-indexed union. -/
theorem biUnion_le {ι : Type*} (φ : Submeasure α) (s : Finset ι) (f : ι → Set α) :
    φ (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (φ.union_le (f a) (⋃ i ∈ s, f i)).trans (add_le_add_right ih (φ (f a)))

end BasicAPI

section LowerSemicontinuous

private lemma iic_eq_iio_succ (t : ℕ) : Set.Iic t = Set.Iio (t + 1) := by
  ext n
  simp

private lemma monotone_inter_Iio (φ : Submeasure ℕ) (A : Set ℕ) :
    Monotone (fun t : ℕ ↦ φ (A ∩ Set.Iio t)) := fun _ _ hmn ↦
  φ.mono (Set.inter_subset_inter_right A (Set.Iio_subset_Iio hmn))

private lemma comp_inter_Iic_eq (φ : Submeasure ℕ) (A : Set ℕ) :
    (fun t : ℕ ↦ φ (A ∩ Set.Iic t)) = fun t : ℕ ↦ φ (A ∩ Set.Iio (t + 1)) := by
  ext t
  rw [iic_eq_iio_succ t]

/-- A submeasure `φ : Submeasure ℕ` is *lower semicontinuous* (abbreviated *lscsm*) if for every
`A : Set ℕ`, `φ (A ∩ Set.Iio t)` converges to `φ A` as `t → ∞`. -/
@[mk_iff]
class IsLsc (φ : Submeasure ℕ) : Prop where
  /-- Lower semicontinuity along the initial-segment exhaustion `A ∩ Set.Iio t`. -/
  tendsto' : ∀ A : Set ℕ, Filter.Tendsto (fun t : ℕ ↦ φ (A ∩ Set.Iio t)) Filter.atTop (𝓝 (φ A))

/-- For a lower semicontinuous submeasure `φ` on `ℕ`, `φ (A ∩ Set.Iio t) → φ A` as `t → ∞`. -/
theorem IsLsc.tendsto (φ : Submeasure ℕ) [φ.IsLsc] (A : Set ℕ) :
    Filter.Tendsto (fun t : ℕ ↦ φ (A ∩ Set.Iio t)) Filter.atTop (𝓝 (φ A)) :=
  IsLsc.tendsto' A

/-- For a lower semicontinuous submeasure `φ` on `ℕ`, `φ A` equals `⨆ t : ℕ, φ (A ∩ Set.Iio t)`. -/
theorem IsLsc.iSup_eq (φ : Submeasure ℕ) [φ.IsLsc] (A : Set ℕ) :
    (⨆ t : ℕ, φ (A ∩ Set.Iio t)) = φ A :=
  tendsto_nhds_unique (tendsto_atTop_iSup (monotone_inter_Iio φ A)) (IsLsc.tendsto φ A)

/-- A submeasure `φ : Submeasure ℕ` is lower semicontinuous if and only if
`⨆ t : ℕ, φ (A ∩ Set.Iio t) = φ A` for every `A : Set ℕ`. -/
theorem isLsc_iff_iSup_eq {φ : Submeasure ℕ} :
    φ.IsLsc ↔ ∀ A : Set ℕ, (⨆ t : ℕ, φ (A ∩ Set.Iio t)) = φ A := by
  refine ⟨fun h A ↦ @IsLsc.iSup_eq φ h A, fun h ↦ ⟨fun A ↦ ?_⟩⟩
  rw [← h A]
  exact tendsto_atTop_iSup (monotone_inter_Iio φ A)

/-- A submeasure `φ : Submeasure ℕ` is lower semicontinuous if and only if every uniform upper
bound on `φ (A ∩ Set.Iio t)` extends to `φ A`. -/
theorem isLsc_iff_le_of_forall_Iio_le {φ : Submeasure ℕ} :
    φ.IsLsc ↔ ∀ (A : Set ℕ) (c : ℝ≥0∞), (∀ t : ℕ, φ (A ∩ Set.Iio t) ≤ c) → φ A ≤ c := by
  rw [isLsc_iff_iSup_eq]
  refine ⟨fun h A c hc ↦ ?_,
    fun h A ↦ le_antisymm (iSup_le fun t ↦ φ.mono Set.inter_subset_left) ?_⟩
  · rw [← h A]
    exact iSup_le hc
  · exact h A _ (fun t ↦ le_iSup (fun s : ℕ ↦ φ (A ∩ Set.Iio s)) t)

/-- For a lower semicontinuous submeasure `φ` on `ℕ`, `φ (A ∩ Set.Iic t) → φ A` as `t → ∞`. -/
theorem IsLsc.tendsto_Iic (φ : Submeasure ℕ) [φ.IsLsc] (A : Set ℕ) :
    Filter.Tendsto (fun t : ℕ ↦ φ (A ∩ Set.Iic t)) Filter.atTop (𝓝 (φ A)) := by
  rw [comp_inter_Iic_eq φ A]
  exact (Filter.tendsto_add_atTop_iff_nat 1).mpr (IsLsc.tendsto φ A)

/-- A submeasure `φ : Submeasure ℕ` is lower semicontinuous if and only if
`φ (A ∩ Set.Iic t) → φ A` as `t → ∞` for every `A : Set ℕ`. -/
theorem isLsc_iff_tendsto_Iic {φ : Submeasure ℕ} :
    φ.IsLsc ↔
      ∀ A : Set ℕ, Filter.Tendsto (fun t : ℕ ↦ φ (A ∩ Set.Iic t)) Filter.atTop (𝓝 (φ A)) := by
  refine ⟨fun h A ↦ @IsLsc.tendsto_Iic φ h A, fun h ↦ ⟨fun A ↦ ?_⟩⟩
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp (comp_inter_Iic_eq φ A ▸ h A)

/-- **Countable subadditivity of lower semicontinuous submeasures**: for every `φ : Submeasure ℕ`
with `φ.IsLsc` and every sequence `A : ℕ → Set ℕ`, `φ (⋃ n : ℕ, A n) ≤ ∑' n : ℕ, φ (A n)`. -/
theorem IsLsc.iUnion_le (φ : Submeasure ℕ) [φ.IsLsc] (A : ℕ → Set ℕ) :
    φ (⋃ n : ℕ, A n) ≤ ∑' n : ℕ, φ (A n) := by
  classical
  rw [← IsLsc.iSup_eq φ (⋃ n : ℕ, A n)]
  refine iSup_le fun t ↦ ?_
  have hfin : ((⋃ n : ℕ, A n) ∩ Set.Iio t).Finite :=
    (Set.finite_Iio t).subset Set.inter_subset_right
  choose idx hidx using fun x : ↥((⋃ n : ℕ, A n) ∩ Set.Iio t) ↦ Set.mem_iUnion.mp x.2.1
  let S : Finset ℕ := hfin.toFinset.attach.image (fun x ↦ idx ⟨x.1, hfin.mem_toFinset.mp x.2⟩)
  have hsub : (⋃ n : ℕ, A n) ∩ Set.Iio t ⊆ ⋃ n ∈ S, A n := by
    intro x hx
    have hmem : x ∈ hfin.toFinset := hfin.mem_toFinset.mpr hx
    refine Set.mem_iUnion₂.mpr ⟨idx ⟨x, hx⟩, Finset.mem_image.mpr ?_, hidx ⟨x, hx⟩⟩
    exact ⟨⟨x, hmem⟩, Finset.mem_attach _ _, rfl⟩
  calc
    φ ((⋃ n : ℕ, A n) ∩ Set.Iio t)
        ≤ φ (⋃ n ∈ S, A n) := φ.mono hsub
    _ ≤ ∑ n ∈ S, φ (A n) := φ.biUnion_le S A
    _ ≤ ∑' n : ℕ, φ (A n) := sum_le_tsum S

end LowerSemicontinuous

section ExhaustiveIdeal

/-- The *exhaustive ideal* `φ.exhIdeal` of a submeasure `φ : Submeasure ℕ`: the order ideal on
`Set ℕ` consisting of subsets `A ⊆ ℕ` whose tails `A \ Set.Iio t` satisfy `φ (A \ Set.Iio t) → 0`
as `t → ∞`. -/
@[expose] def exhIdeal (φ : Submeasure ℕ) : Order.Ideal (Set ℕ) where
  carrier := {A : Set ℕ | Filter.Tendsto (fun t : ℕ ↦ φ (A \ Set.Iio t)) Filter.atTop (𝓝 0)}
  lower' {A B} hAB (hB : Filter.Tendsto _ _ _) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB (fun _ ↦ zero_le)
      fun t ↦ φ.mono (Set.sdiff_subset_sdiff_left hAB)
  nonempty' := ⟨∅, by
    simpa only [Set.mem_ofPred_eq, Set.empty_sdiff, empty] using tendsto_const_nhds⟩
  directed' A (hA : Filter.Tendsto _ _ _) B (hB : Filter.Tendsto _ _ _) := by
    refine ⟨A ∪ B, ?_, Set.subset_union_left, Set.subset_union_right⟩
    change Filter.Tendsto (fun t : ℕ ↦ φ ((A ∪ B) \ Set.Iio t)) Filter.atTop (𝓝 0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hA.add hB) (fun _ ↦ zero_le) fun t ↦ ?_
    rw [Set.union_sdiff_distrib]
    exact φ.union_le (A \ Set.Iio t) (B \ Set.Iio t)

/-- Definitional equality unfolding `Order.Submeasure.exhIdeal`. -/
lemma exhIdeal_def (φ : Submeasure ℕ) :
    (φ.exhIdeal : Set (Set ℕ)) =
      {A : Set ℕ | Filter.Tendsto (fun t : ℕ ↦ φ (A \ Set.Iio t)) Filter.atTop (𝓝 0)} :=
  rfl

/-- Membership characterization for `Order.Submeasure.exhIdeal`. -/
@[simp, grind =]
lemma mem_exhIdeal_iff {φ : Submeasure ℕ} {A : Set ℕ} :
    A ∈ φ.exhIdeal ↔ Filter.Tendsto (fun t : ℕ ↦ φ (A \ Set.Iio t)) Filter.atTop (𝓝 0) :=
  Iff.rfl

private lemma antitone_sdiff_Iio (φ : Submeasure ℕ) (A : Set ℕ) :
    Antitone (fun t : ℕ ↦ φ (A \ Set.Iio t)) := fun _ _ hmn ↦
  φ.mono (Set.sdiff_subset_sdiff_right (Set.Iio_subset_Iio hmn))

private lemma sdiff_Iio_eq_empty_of_le {A : Set ℕ} {T t : ℕ}
    (hT : ∀ x ∈ A, x ≤ T) (ht : T + 1 ≤ t) : A \ Set.Iio t = ∅ :=
  Set.sdiff_eq_empty.mpr fun x hx ↦ lt_of_le_of_lt (hT x hx) (Nat.lt_of_succ_le ht)

/-- Infimum characterization of `φ.exhIdeal`: `A ∈ φ.exhIdeal` if and only if
`⨅ t : ℕ, φ (A \ Set.Iio t) = 0`. -/
theorem mem_exhIdeal_iff_iInf_eq_zero {φ : Submeasure ℕ} {A : Set ℕ} :
    A ∈ φ.exhIdeal ↔ (⨅ t : ℕ, φ (A \ Set.Iio t)) = 0 := by
  rw [mem_exhIdeal_iff]
  have hlim : Filter.Tendsto (fun t : ℕ ↦ φ (A \ Set.Iio t)) Filter.atTop
      (𝓝 (⨅ t : ℕ, φ (A \ Set.Iio t))) :=
    tendsto_atTop_iInf (antitone_sdiff_Iio φ A)
  exact ⟨fun h ↦ tendsto_nhds_unique hlim h, fun h ↦ h ▸ hlim⟩

/-- Positive-threshold characterization of `φ.exhIdeal`: `A ∈ φ.exhIdeal` if and only if for
every `ε > 0` there exists `t : ℕ` with `φ (A \ Set.Iio t) < ε`. -/
theorem mem_exhIdeal_iff_forall_pos {φ : Submeasure ℕ} {A : Set ℕ} :
    A ∈ φ.exhIdeal ↔ ∀ ε : ℝ≥0∞, 0 < ε → ∃ t : ℕ, φ (A \ Set.Iio t) < ε := by
  rw [mem_exhIdeal_iff_iInf_eq_zero]
  refine ⟨fun h ε hε ↦ ?_, fun h ↦ le_antisymm ?_ zero_le⟩
  · by_contra hno
    push Not at hno
    exact hε.not_ge (h ▸ le_iInf hno)
  · by_contra hpos
    push Not at hpos
    obtain ⟨t, ht⟩ := h (⨅ s : ℕ, φ (A \ Set.Iio s)) hpos
    exact ht.not_ge (iInf_le (fun s : ℕ ↦ φ (A \ Set.Iio s)) t)

/-- Closed-prefix characterization of `φ.exhIdeal`: `A ∈ φ.exhIdeal` if and only if
`φ (A \ Set.Iic t) → 0` as `t → ∞`. -/
theorem mem_exhIdeal_iff_Iic {φ : Submeasure ℕ} {A : Set ℕ} :
    A ∈ φ.exhIdeal ↔ Filter.Tendsto (fun t : ℕ ↦ φ (A \ Set.Iic t)) Filter.atTop (𝓝 0) := by
  rw [mem_exhIdeal_iff]
  have hfun : (fun t : ℕ ↦ φ (A \ Set.Iic t)) = fun t : ℕ ↦ φ (A \ Set.Iio (t + 1)) := by
    ext t
    rw [iic_eq_iio_succ t]
  rw [hfun]
  exact (Filter.tendsto_add_atTop_iff_nat 1).symm

/-- Every finite subset of `ℕ` belongs to `φ.exhIdeal` for every submeasure `φ`. -/
theorem finite_le_exhIdeal (φ : Submeasure ℕ) :
    PaperLib.Order.Ideal.finite ℕ ≤ φ.exhIdeal := by
  intro F hF
  rw [PaperLib.Order.Ideal.mem_finite] at hF
  rw [mem_exhIdeal_iff]
  rcases hF.bddAbove with ⟨T, hT⟩
  refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨T + 1, fun t ht ↦ ?_⟩)
  change (0 : ℝ≥0∞) = φ (F \ Set.Iio t)
  rw [sdiff_Iio_eq_empty_of_le (fun x hx ↦ hT hx) ht, φ.empty]

/-- The exhaustive ideal `φ.exhIdeal` is proper if and only if
`0 < ⨅ t : ℕ, φ (Set.Ici t)`. -/
theorem isProper_exhIdeal_iff (φ : Submeasure ℕ) :
    φ.exhIdeal.IsProper ↔ 0 < ⨅ t : ℕ, φ (Set.Ici t) := by
  rw [Order.Ideal.isProper_iff, ne_eq, Set.eq_univ_iff_forall]
  have hmem : (∀ A : Set ℕ, A ∈ (φ.exhIdeal : Set (Set ℕ))) ↔ (Set.univ : Set ℕ) ∈ φ.exhIdeal :=
    ⟨fun h ↦ h Set.univ, fun h A ↦ φ.exhIdeal.lower (Set.subset_univ A) h⟩
  have hset : ∀ t : ℕ, (Set.univ \ Set.Iio t : Set ℕ) = Set.Ici t := fun t ↦ by
    ext n
    simp
  rw [hmem]
  change (Set.univ : Set ℕ) ∉ φ.exhIdeal ↔ 0 < ⨅ t : ℕ, φ (Set.Ici t)
  simp only [mem_exhIdeal_iff_iInf_eq_zero, hset, pos_iff_ne_zero]

/-- The exhaustive ideal `φ.exhIdeal` is admissible if and only if
`0 < ⨅ t : ℕ, φ (Set.Ici t)`. -/
theorem isAdmissible_exhIdeal_iff (φ : Submeasure ℕ) :
    φ.exhIdeal.IsAdmissible ↔ 0 < ⨅ t : ℕ, φ (Set.Ici t) := by
  rw [Order.Ideal.isAdmissible_iff, isProper_exhIdeal_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, finite_le_exhIdeal φ⟩⟩

end ExhaustiveIdeal

section LscExhaustivePIdealAnalytic

private lemma geometric_half_tsum_tail (N : ℕ) :
    (∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (N + m + 1)) = (2⁻¹ : ℝ≥0∞) ^ N := by
  have hpow : (fun m : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (N + m + 1)) =
      fun m : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (N + 1) * (2⁻¹ : ℝ≥0∞) ^ m := by
    ext m
    rw [← pow_add]
    congr 1
    omega
  rw [hpow, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub_two : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
    (ENNReal.eq_sub_of_add_eq (by simp) ENNReal.inv_two_add_inv_two).symm
  rw [hsub_two, inv_inv, pow_succ, mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

/-- **Exhaustive $P$-ideal theorem**: for every lower semicontinuous submeasure `φ` on `ℕ`, the
exhaustive ideal `φ.exhIdeal` is a $P$-ideal. -/
theorem IsLsc.isPIdeal_exhIdeal (φ : Submeasure ℕ) [φ.IsLsc] : φ.exhIdeal.IsPIdeal := by
  classical
  rw [Order.Ideal.isPIdeal_iff]
  intro A hA
  -- Step 1: Choose tail cutoffs `t n` with `φ (A n \ [0, t n)) < 2⁻¹ ^ (n + 1)` and define `B`.
  have htwo_inv_pos : (0 : ℝ≥0∞) < 2⁻¹ := ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top
  have hchoose : ∀ n : ℕ, ∃ t : ℕ, φ (A n \ Set.Iio t) < (2⁻¹ : ℝ≥0∞) ^ (n + 1) := fun n ↦
    mem_exhIdeal_iff_forall_pos.mp (hA n) ((2⁻¹ : ℝ≥0∞) ^ (n + 1))
      (pow_ne_zero (n + 1) htwo_inv_pos.ne' |>.bot_lt)
  choose t ht using hchoose
  let B : Set ℕ := ⋃ n : ℕ, A n \ Set.Iio (t n)
  refine ⟨B, ?_, fun n ↦ ?_⟩
  · -- Step 2: Verify `B ∈ φ.exhIdeal` by splitting `B \ [0, T)` into finite head + tail.
    rw [mem_exhIdeal_iff_forall_pos]
    intro ε hε
    have hhalf_pos : 0 < ε / 2 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
    obtain ⟨N : ℕ, hN⟩ :=
      ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)).eventually
        (gt_mem_nhds hhalf_pos)).exists
    let δ : ℝ≥0∞ := min (ε / 2) 1
    have hδ_pos : 0 < δ := lt_min hhalf_pos one_pos
    have hN1_ne_top : (N : ℝ≥0∞) + 1 ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top N, ENNReal.one_ne_top⟩
    have hs_choose : ∀ n : Fin N, ∃ s : ℕ, φ (A n \ Set.Iio s) < δ / ((N : ℝ≥0∞) + 1) :=
      fun n ↦ mem_exhIdeal_iff_forall_pos.mp (hA n) (δ / ((N : ℝ≥0∞) + 1))
        (ENNReal.div_pos hδ_pos.ne' hN1_ne_top)
    choose s hs using hs_choose
    let T : ℕ := Finset.univ.sup s
    refine ⟨T, ?_⟩
    have hsub : B \ Set.Iio T ⊆
        (⋃ n : Fin N, A n \ Set.Iio T) ∪ ⋃ m : ℕ, A (N + m) \ Set.Iio (t (N + m)) := by
      intro x ⟨hxB, hxT⟩
      rcases Set.mem_iUnion.mp hxB with ⟨n, hxAn, hxtn⟩
      rcases lt_or_ge n N with hnN | hNn
      · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨n, hnN⟩, hxAn, hxT⟩)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hNn
        exact Or.inr (Set.mem_iUnion.mpr ⟨m, hxAn, hxtn⟩)
    -- Step 3: Bound the finite head union by `< ε / 2`.
    have hhead : φ (⋃ n : Fin N, A n \ Set.Iio T) ≤ (N : ℝ≥0∞) * (δ / ((N : ℝ≥0∞) + 1)) := by
      have hbi : (⋃ n : Fin N, A n \ Set.Iio T) = ⋃ n ∈ (Finset.univ : Finset (Fin N)),
          (A n \ Set.Iio T) := by
        ext x
        simp
      rw [hbi]
      refine (φ.biUnion_le Finset.univ (fun n : Fin N ↦ A n \ Set.Iio T)).trans ?_
      have hterm : ∀ n ∈ (Finset.univ : Finset (Fin N)),
          φ (A n \ Set.Iio T) ≤ δ / ((N : ℝ≥0∞) + 1) := fun n _ ↦ by
        have hsn : s n ≤ T := Finset.le_sup (f := s) (Finset.mem_univ n)
        exact (φ.mono (Set.sdiff_subset_sdiff_right (Set.Iio_subset_Iio hsn))).trans (hs n).le
      calc
        ∑ n ∈ (Finset.univ : Finset (Fin N)), φ (A n \ Set.Iio T)
            ≤ ∑ _n ∈ (Finset.univ : Finset (Fin N)), (δ / ((N : ℝ≥0∞) + 1)) :=
          Finset.sum_le_sum hterm
        _ = (N : ℝ≥0∞) * (δ / ((N : ℝ≥0∞) + 1)) := by simp
    have hhead_lt : (N : ℝ≥0∞) * (δ / ((N : ℝ≥0∞) + 1)) < ε / 2 := by
      have hN_lt : (N : ℝ≥0∞) < (N : ℝ≥0∞) + 1 :=
        ENNReal.lt_add_right (ENNReal.natCast_ne_top N) one_ne_zero
      have hδ_lt_top : δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
      have hmul : (N : ℝ≥0∞) * (δ / ((N : ℝ≥0∞) + 1)) =
          ((N : ℝ≥0∞) / ((N : ℝ≥0∞) + 1)) * δ := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm δ _, ← mul_assoc]
      have hfrac_lt : (N : ℝ≥0∞) / ((N : ℝ≥0∞) + 1) < 1 :=
        ENNReal.div_lt_of_lt_mul (by simpa only [one_mul] using hN_lt)
      calc
        (N : ℝ≥0∞) * (δ / ((N : ℝ≥0∞) + 1))
            = ((N : ℝ≥0∞) / ((N : ℝ≥0∞) + 1)) * δ := hmul
        _ < 1 * δ := ENNReal.mul_lt_mul_left hδ_pos.ne' hδ_lt_top hfrac_lt
        _ = δ := one_mul δ
        _ ≤ ε / 2 := min_le_left _ _
    -- Step 4: Bound the countable tail union via `IsLsc.iUnion_le` and combine.
    have htail : φ (⋃ m : ℕ, A (N + m) \ Set.Iio (t (N + m))) < ε / 2 := by
      have hle_sum : φ (⋃ m : ℕ, A (N + m) \ Set.Iio (t (N + m))) ≤
          ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (N + m + 1) :=
        (IsLsc.iUnion_le φ _).trans (tsum_le_tsum fun m ↦ (ht (N + m)).le)
      exact (hle_sum.trans_eq (geometric_half_tsum_tail N)).trans_lt hN
    calc
      φ (B \ Set.Iio T)
          ≤ φ ((⋃ n : Fin N, A n \ Set.Iio T) ∪ ⋃ m : ℕ, A (N + m) \ Set.Iio (t (N + m))) :=
        φ.mono hsub
      _ ≤ φ (⋃ n : Fin N, A n \ Set.Iio T) +
            φ (⋃ m : ℕ, A (N + m) \ Set.Iio (t (N + m))) := φ.union_le _ _
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add (hhead.trans_lt hhead_lt) htail
      _ = ε := ENNReal.add_halves ε
  · refine (Set.finite_Iio (t n)).subset fun x ⟨hxA, hxB⟩ ↦ ?_
    rw [Set.mem_Iio]
    by_contra hge
    have hnot : x ∉ Set.Iio (t n) := by simpa only [Set.mem_Iio] using hge
    exact hxB (Set.mem_iUnion.mpr ⟨n, hxA, hnot⟩)

/-- **$\boldsymbol{\Pi}^0_3$ Borel complexity of `φ.exhIdeal`**: for every lower semicontinuous
submeasure `φ` on `ℕ`, the Cantor-space indicator code
`{ω : ℕ → Bool | {n : ℕ | ω n = true} ∈ φ.exhIdeal}` belongs to
$\boldsymbol{\Pi}^0_3(\mathbb{N} \to \mathrm{Bool})$ ($F_{\sigma\delta}$). -/
theorem IsLsc.isBoldfacePi0_three_cantorSet_exhIdeal (φ : Submeasure ℕ) [φ.IsLsc] :
    PaperLib.Descriptive.IsBoldfacePi0 3 {ω : ℕ → Bool | {n : ℕ | ω n = true} ∈ φ.exhIdeal} := by
  -- Step 1: Express bounded-prefix submeasure conditions as closed cylinder preimages `F k t m`.
  let F : ℕ → ℕ → ℕ → Set (ℕ → Bool) := fun k t m ↦
    {ω : ℕ → Bool |
      φ (({n : ℕ | ω n = true} \ Set.Iio t) ∩ Set.Iio m) ≤ ((k : ℝ≥0∞) + 1)⁻¹}
  have hF_closed : ∀ k t m : ℕ, IsClosed (F k t m) := fun k t m ↦ by
    let p : (ℕ → Bool) → (Fin m → Bool) := fun ω i ↦ ω i.1
    let C : Set (Fin m → Bool) :=
      {v : Fin m → Bool |
        φ ({n : ℕ | ∃ h : n < m, t ≤ n ∧ v ⟨n, h⟩ = true}) ≤ ((k : ℝ≥0∞) + 1)⁻¹}
    have hF_eq : F k t m = p ⁻¹' C := by
      ext ω
      simp only [F, C, p, Set.mem_preimage, Set.mem_ofPred_eq]
      have hset : ({n : ℕ | ω n = true} \ Set.Iio t) ∩ Set.Iio m =
          {n : ℕ | ∃ _ : n < m, t ≤ n ∧ ω n = true} := by
        ext n
        simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_Iio, not_lt]
        exact ⟨fun ⟨⟨hω, htn⟩, hnm⟩ ↦ ⟨hnm, htn, hω⟩, fun ⟨hnm, htn, hω⟩ ↦ ⟨⟨hω, htn⟩, hnm⟩⟩
      rw [hset]
    rw [hF_eq]
    have hp_cont : Continuous p := continuous_pi fun i ↦ continuous_apply i.1
    exact (isClosed_discrete C).preimage hp_cont
  -- Step 2: Assemble `⋂ k ⋃ t ⋂ m F k t m` using lower semicontinuity.
  let K : ℕ → ℕ → Set (ℕ → Bool) := fun k t ↦ ⋂ m : ℕ, F k t m
  have hK_closed : ∀ k t : ℕ, IsClosed (K k t) := fun k t ↦ isClosed_iInter (hF_closed k t)
  have hE_sigma2 : ∀ k : ℕ, PaperLib.Descriptive.IsBoldfaceSigma0 2 (⋃ t : ℕ, K k t) := fun k ↦
    PaperLib.Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mpr ⟨K k, hK_closed k, rfl⟩
  rw [PaperLib.Descriptive.isBoldfacePi0_add_two_iff]
  refine ⟨fun k ↦ ⋃ t : ℕ, K k t, hE_sigma2, ?_⟩
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, K, F]
  have hK_iff : ∀ k t : ℕ,
      (∀ m : ℕ, φ (({n : ℕ | ω n = true} \ Set.Iio t) ∩ Set.Iio m) ≤ ((k : ℝ≥0∞) + 1)⁻¹) ↔
        φ ({n : ℕ | ω n = true} \ Set.Iio t) ≤ ((k : ℝ≥0∞) + 1)⁻¹ := fun k t ↦ by
    refine ⟨fun hm ↦ ?_, fun h m ↦ (φ.mono Set.inter_subset_left).trans h⟩
    exact (isLsc_iff_le_of_forall_Iio_le.mp (inferInstance : φ.IsLsc)) _ _ hm
  simp_rw [hK_iff]
  rw [mem_exhIdeal_iff_forall_pos]
  refine ⟨fun h k ↦ ?_, fun h ε hε ↦ ?_⟩
  · have hk_pos : (0 : ℝ≥0∞) < ((k : ℝ≥0∞) + 1)⁻¹ :=
      ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩)
    obtain ⟨t, ht⟩ := h (((k : ℝ≥0∞) + 1)⁻¹) hk_pos
    exact ⟨t, ht.le⟩
  · have hlim : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ≥0∞) + 1)⁻¹) Filter.atTop (𝓝 0) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (Filter.tendsto_add_atTop_iff_nat 1).mpr ENNReal.tendsto_inv_nat_nhds_zero
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    obtain ⟨t, ht⟩ := h k
    exact ⟨t, ht.trans_lt hk⟩

/-- Every exhaustive ideal `φ.exhIdeal` of a lower semicontinuous submeasure `φ` on `ℕ` is
analytic in Cantor space. -/
theorem IsLsc.isAnalytic_exhIdeal (φ : Submeasure ℕ) [φ.IsLsc] : φ.exhIdeal.IsAnalytic :=
  Order.Ideal.isAnalytic_of_isBoldfacePi0 (IsLsc.isBoldfacePi0_three_cantorSet_exhIdeal φ)

end LscExhaustivePIdealAnalytic

section ConcreteRealizations

/-- The discrete two-valued submeasure `finSubmeasure` on `ℕ`, equal to `0` on `∅` and `1` on
every nonempty subset. -/
@[expose] noncomputable def finSubmeasure : Submeasure ℕ where
  toFun A := ⨆ (_ : A.Nonempty), (1 : ℝ≥0∞)
  empty' := by simp
  mono' {A B} hAB := iSup_le fun hA ↦ le_iSup (fun _ : B.Nonempty ↦ (1 : ℝ≥0∞)) (hA.mono hAB)
  union_le' A B := iSup_le fun hAB ↦ by
    rcases hAB with ⟨x, hxA | hxB⟩
    · exact le_add_of_le_of_nonneg (le_iSup (fun _ : A.Nonempty ↦ (1 : ℝ≥0∞)) ⟨x, hxA⟩)
        zero_le
    · exact le_add_of_nonneg_of_le zero_le
        (le_iSup (fun _ : B.Nonempty ↦ (1 : ℝ≥0∞)) ⟨x, hxB⟩)
  singleton_lt_top' _ := by
    simpa only [Set.singleton_nonempty, ciSup_pos] using ENNReal.one_lt_top

/-- Evaluation of `finSubmeasure` on the empty set. -/
theorem finSubmeasure_empty : finSubmeasure ∅ = 0 :=
  finSubmeasure.empty

/-- Evaluation of `finSubmeasure` on any nonempty subset `A ⊆ ℕ`. -/
@[simp]
theorem finSubmeasure_of_nonempty {A : Set ℕ} (hA : A.Nonempty) : finSubmeasure A = 1 := by
  change (⨆ (_ : A.Nonempty), (1 : ℝ≥0∞)) = 1
  have : Nonempty A.Nonempty := ⟨hA⟩
  exact ciSup_const

/-- `finSubmeasure` is lower semicontinuous. -/
theorem isLsc_finSubmeasure : finSubmeasure.IsLsc := by
  rw [isLsc_iff_iSup_eq]
  intro A
  refine le_antisymm (iSup_le fun t ↦ finSubmeasure.mono Set.inter_subset_left) ?_
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · rw [finSubmeasure_of_nonempty ⟨a, ha⟩]
    refine le_iSup_of_le (a + 1) ?_
    have hne : (A ∩ Set.Iio (a + 1)).Nonempty := ⟨a, ha, Nat.lt_succ_self a⟩
    rw [finSubmeasure_of_nonempty hne]

/-- Typeclass instance witnessing lower semicontinuity of `finSubmeasure`. -/
@[expose] instance instIsLscFinSubmeasure : finSubmeasure.IsLsc :=
  isLsc_finSubmeasure

/-- `finSubmeasure.exhIdeal` coincides with `Order.Ideal.finite ℕ`. -/
theorem exhIdeal_finSubmeasure : finSubmeasure.exhIdeal = PaperLib.Order.Ideal.finite ℕ := by
  ext A
  change A ∈ finSubmeasure.exhIdeal ↔ A ∈ PaperLib.Order.Ideal.finite ℕ
  rw [mem_exhIdeal_iff_forall_pos, PaperLib.Order.Ideal.mem_finite]
  refine ⟨fun h ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨t, ht⟩ := h 1 one_pos
    refine (Set.finite_Iio t).subset fun x hx ↦ ?_
    by_contra hxt
    have hne : (A \ Set.Iio t).Nonempty := ⟨x, hx, hxt⟩
    rw [finSubmeasure_of_nonempty hne] at ht
    exact ht.false
  · rcases h.bddAbove with ⟨T, hT⟩
    refine ⟨T + 1, ?_⟩
    rw [sdiff_Iio_eq_empty_of_le (fun x hx ↦ hT hx) le_rfl, finSubmeasure.empty]
    exact hε

/-- Counting submeasure `cardSubmeasure` on `ℕ`, given by `A ↦ A.encard`. -/
@[expose] noncomputable def cardSubmeasure : Submeasure ℕ where
  toFun A := (A.encard : ℝ≥0∞)
  empty' := by simp
  mono' {_ _} h := ENat.toENNReal_mono (Set.encard_le_encard h)
  union_le' A B := by
    calc
      ((A ∪ B).encard : ℝ≥0∞) ≤ ((A.encard + B.encard : ℕ∞) : ℝ≥0∞) :=
        ENat.toENNReal_mono (Set.encard_union_le A B)
      _ = (A.encard : ℝ≥0∞) + (B.encard : ℝ≥0∞) := ENat.toENNReal_add _ _
  singleton_lt_top' a := by
    rw [Set.encard_singleton]
    exact ENat.toENNReal_lt.mpr ENat.one_lt_top

/-- Evaluation lemma for `cardSubmeasure`. -/
@[simp]
lemma cardSubmeasure_apply (A : Set ℕ) : cardSubmeasure A = (A.encard : ℝ≥0∞) :=
  rfl

/-- `cardSubmeasure` is lower semicontinuous. -/
theorem isLsc_cardSubmeasure : cardSubmeasure.IsLsc := by
  rw [isLsc_iff_le_of_forall_Iio_le]
  intro A c hc
  by_cases hfin : A.Finite
  · rcases hfin.bddAbove with ⟨T, hT⟩
    have hinter : A ∩ Set.Iio (T + 1) = A := Set.inter_eq_left.mpr fun x hx ↦
      Nat.lt_succ_of_le (hT hx)
    simpa only [hinter] using hc (T + 1)
  · have hinf : A.Infinite := hfin
    rw [cardSubmeasure_apply, hinf.encard_eq, ENat.toENNReal_top, top_le_iff]
    by_contra hc_top
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hc_top
    obtain ⟨S, hSA, hScard⟩ := hinf.exists_subset_card_eq (n + 1)
    let t : ℕ := S.sup id + 1
    have hS_sub : (S : Set ℕ) ⊆ A ∩ Set.Iio t := fun x hx ↦
      ⟨hSA hx, Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)⟩
    have hle : ((n + 1 : ℕ) : ℝ≥0∞) ≤ c := by
      calc
        ((n + 1 : ℕ) : ℝ≥0∞) = ((S : Set ℕ).encard : ℝ≥0∞) := by
          rw [Set.encard_coe_eq_coe_finsetCard, hScard]
          simp
        _ ≤ ((A ∩ Set.Iio t).encard : ℝ≥0∞) := ENat.toENNReal_mono (Set.encard_le_encard hS_sub)
        _ = cardSubmeasure (A ∩ Set.Iio t) := rfl
        _ ≤ c := hc t
    have hn_le : c < ((n + 1 : ℕ) : ℝ≥0∞) := hn.trans (by norm_cast; exact Nat.lt_succ_self n)
    exact (hle.trans_lt hn_le).false

/-- Typeclass instance witnessing lower semicontinuity of `cardSubmeasure`. -/
@[expose] instance instIsLscCardSubmeasure : cardSubmeasure.IsLsc :=
  isLsc_cardSubmeasure

/-- `cardSubmeasure.exhIdeal` coincides with `Order.Ideal.finite ℕ`. -/
theorem exhIdeal_cardSubmeasure : cardSubmeasure.exhIdeal = PaperLib.Order.Ideal.finite ℕ := by
  ext A
  change A ∈ cardSubmeasure.exhIdeal ↔ A ∈ PaperLib.Order.Ideal.finite ℕ
  rw [mem_exhIdeal_iff_forall_pos, PaperLib.Order.Ideal.mem_finite]
  refine ⟨fun h ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨t, ht⟩ := h 1 one_pos
    rw [cardSubmeasure_apply] at ht
    have hlt_top : (A \ Set.Iio t).encard < ⊤ := by
      by_contra htop
      rw [not_lt_top_iff] at htop
      rw [htop, ENat.toENNReal_top] at ht
      exact (lt_irrefl (⊤ : ℝ≥0∞)) (ht.trans ENNReal.one_lt_top)
    have hfin_diff : (A \ Set.Iio t).Finite := Set.encard_lt_top_iff.mp hlt_top
    have hsub : A ⊆ (A \ Set.Iio t) ∪ Set.Iio t := fun x hx ↦ by
      by_cases hxt : x ∈ Set.Iio t
      · exact Or.inr hxt
      · exact Or.inl ⟨hx, hxt⟩
    exact (hfin_diff.union (Set.finite_Iio t)).subset hsub
  · rcases h.bddAbove with ⟨T, hT⟩
    refine ⟨T + 1, ?_⟩
    rw [sdiff_Iio_eq_empty_of_le (fun x hx ↦ hT hx) le_rfl, cardSubmeasure.empty]
    exact hε

/-- The density submeasure `densitySubmeasure` on `ℕ`, defined by
`A ↦ ⨆ n : {n : ℕ // 1 ≤ n}, ENNReal.ofReal ((Dynamics.prefixCard A n : ℝ) / n)`. -/
@[expose] noncomputable def densitySubmeasure : Submeasure ℕ where
  toFun A := ⨆ n : {n : ℕ // 1 ≤ n}, ENNReal.ofReal ((Dynamics.prefixCard A n.1 : ℝ) / (n.1 : ℝ))
  empty' := by
    simp only [Dynamics.prefixCard_empty, CharP.cast_eq_zero, zero_div, ENNReal.ofReal_zero,
      iSup_const]
  mono' {A B} hAB := iSup_mono fun n ↦ ENNReal.ofReal_le_ofReal <|
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Dynamics.prefixCard_mono hAB n.1))
      (Nat.cast_nonneg n.1)
  union_le' A B := by
    refine iSup_le fun n ↦ ?_
    have hcard : Dynamics.prefixCard (A ∪ B) n.1 ≤
        Dynamics.prefixCard A n.1 + Dynamics.prefixCard B n.1 := by
      rw [Dynamics.prefixCard_def, Dynamics.prefixCard_def, Dynamics.prefixCard_def,
        Set.union_inter_distrib_right]
      exact Set.ncard_union_le _ _
    have hdiv : (Dynamics.prefixCard (A ∪ B) n.1 : ℝ) / (n.1 : ℝ) ≤
        (Dynamics.prefixCard A n.1 : ℝ) / (n.1 : ℝ) +
          (Dynamics.prefixCard B n.1 : ℝ) / (n.1 : ℝ) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg n.1)
    have hsum_le : ENNReal.ofReal
        ((Dynamics.prefixCard A n.1 : ℝ) / (n.1 : ℝ) +
          (Dynamics.prefixCard B n.1 : ℝ) / (n.1 : ℝ)) ≤
        (⨆ m : {m : ℕ // 1 ≤ m},
            ENNReal.ofReal ((Dynamics.prefixCard A m.1 : ℝ) / (m.1 : ℝ))) +
          (⨆ m : {m : ℕ // 1 ≤ m},
            ENNReal.ofReal ((Dynamics.prefixCard B m.1 : ℝ) / (m.1 : ℝ))) := by
      rw [ENNReal.ofReal_add (Dynamics.prefixCard_div_nonneg A n.1)
        (Dynamics.prefixCard_div_nonneg B n.1)]
      exact add_le_add
        (le_iSup (fun m : {m : ℕ // 1 ≤ m} ↦
          ENNReal.ofReal ((Dynamics.prefixCard A m.1 : ℝ) / (m.1 : ℝ))) n)
        (le_iSup (fun m : {m : ℕ // 1 ≤ m} ↦
          ENNReal.ofReal ((Dynamics.prefixCard B m.1 : ℝ) / (m.1 : ℝ))) n)
    exact (ENNReal.ofReal_le_ofReal hdiv).trans hsum_le
  singleton_lt_top' a := by
    have hle : (⨆ n : {n : ℕ // 1 ≤ n},
        ENNReal.ofReal ((Dynamics.prefixCard {a} n.1 : ℝ) / (n.1 : ℝ))) ≤ 1 :=
      iSup_le fun n ↦ ENNReal.ofReal_le_one.mpr (Dynamics.prefixCard_div_le_one {a} n.1)
    exact hle.trans_lt ENNReal.one_lt_top

/-- Definitional equality unfolding `Order.Submeasure.densitySubmeasure`. -/
lemma densitySubmeasure_def (A : Set ℕ) :
    densitySubmeasure A =
      ⨆ n : {n : ℕ // 1 ≤ n}, ENNReal.ofReal ((Dynamics.prefixCard A n.1 : ℝ) / (n.1 : ℝ)) :=
  rfl

/-- `densitySubmeasure` is bounded above by `1` on every subset `A ⊆ ℕ`. -/
theorem densitySubmeasure_le_one (A : Set ℕ) : densitySubmeasure A ≤ 1 := by
  rw [densitySubmeasure_def]
  exact iSup_le fun n ↦ ENNReal.ofReal_le_one.mpr (Dynamics.prefixCard_div_le_one A n.1)

/-- `densitySubmeasure` is lower semicontinuous. -/
theorem isLsc_densitySubmeasure : densitySubmeasure.IsLsc := by
  rw [isLsc_iff_iSup_eq]
  intro A
  refine le_antisymm (iSup_le fun t ↦ densitySubmeasure.mono Set.inter_subset_left) ?_
  rw [densitySubmeasure_def]
  refine iSup_le fun n ↦ ?_
  have hinter : Dynamics.prefixCard (A ∩ Set.Iio n.1) n.1 = Dynamics.prefixCard A n.1 := by
    rw [Dynamics.prefixCard_def, Dynamics.prefixCard_def, Set.inter_assoc, Set.inter_self]
  calc
    ENNReal.ofReal ((Dynamics.prefixCard A n.1 : ℝ) / (n.1 : ℝ))
        = ENNReal.ofReal ((Dynamics.prefixCard (A ∩ Set.Iio n.1) n.1 : ℝ) / (n.1 : ℝ)) := by
      rw [hinter]
    _ ≤ densitySubmeasure (A ∩ Set.Iio n.1) := by
      rw [densitySubmeasure_def]
      exact le_iSup (fun m : {m : ℕ // 1 ≤ m} ↦
        ENNReal.ofReal ((Dynamics.prefixCard (A ∩ Set.Iio n.1) m.1 : ℝ) / (m.1 : ℝ))) n
    _ ≤ ⨆ t : ℕ, densitySubmeasure (A ∩ Set.Iio t) :=
      le_iSup (fun t : ℕ ↦ densitySubmeasure (A ∩ Set.Iio t)) n.1

/-- Typeclass instance witnessing lower semicontinuity of `densitySubmeasure`. -/
@[expose] instance instIsLscDensitySubmeasure : densitySubmeasure.IsLsc :=
  isLsc_densitySubmeasure

/-- `densitySubmeasure.exhIdeal` coincides with `Order.Ideal.densityZero`. -/
theorem exhIdeal_densitySubmeasure : densitySubmeasure.exhIdeal = Order.Ideal.densityZero := by
  ext A
  change A ∈ densitySubmeasure.exhIdeal ↔ A ∈ Order.Ideal.densityZero
  rw [mem_exhIdeal_iff_forall_pos, Order.Ideal.mem_densityZero_iff]
  refine ⟨fun h ↦ le_antisymm ?_ (Dynamics.upperNaturalDensity_nonneg A), fun h ε hε ↦ ?_⟩
  · -- Step 1: Forward inclusion: small tail density submeasure yields upper natural density `0`.
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have hhalf_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) :=
      ENNReal.ofReal_pos.mpr (half_pos hε)
    obtain ⟨t, ht⟩ := h (ENNReal.ofReal (ε / 2)) hhalf_pos
    obtain ⟨M : ℕ, hM⟩ := exists_nat_gt ((t : ℝ) / (ε / 2))
    refine Dynamics.upperNaturalDensity_le_of_eventually_le_const ?_
    refine (Filter.eventually_ge_atTop (max M 1)).mono fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := le_trans (le_max_right M 1) hn
      exact_mod_cast this
    have hn_gt : (t : ℝ) / (ε / 2) < (n : ℝ) :=
      lt_of_lt_of_le hM (by exact_mod_cast le_trans (le_max_left M 1) hn)
    have ht_div : (t : ℝ) / (n : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hn_pos]
      rw [div_lt_iff₀ (half_pos hε), mul_comm] at hn_gt
      exact hn_gt
    have hsplit : A ∩ Set.Iio n ⊆ (A ∩ Set.Iio t) ∪ ((A \ Set.Iio t) ∩ Set.Iio n) :=
      fun x ⟨hxA, hxn⟩ ↦ by
        by_cases hxt : x ∈ Set.Iio t
        · exact Or.inl ⟨hxA, hxt⟩
        · exact Or.inr ⟨⟨hxA, hxt⟩, hxn⟩
    have hcard : Dynamics.prefixCard A n ≤ t + Dynamics.prefixCard (A \ Set.Iio t) n := by
      have hfin1 : (A ∩ Set.Iio t).Finite := (Set.finite_Iio t).subset Set.inter_subset_right
      have hfin2 : ((A \ Set.Iio t) ∩ Set.Iio n).Finite :=
        (Set.finite_Iio n).subset Set.inter_subset_right
      calc
        Dynamics.prefixCard A n = (A ∩ Set.Iio n).ncard := Dynamics.prefixCard_def A n
        _ ≤ ((A ∩ Set.Iio t) ∪ ((A \ Set.Iio t) ∩ Set.Iio n)).ncard :=
          Set.ncard_le_ncard hsplit (hfin1.union hfin2)
        _ ≤ (A ∩ Set.Iio t).ncard + ((A \ Set.Iio t) ∩ Set.Iio n).ncard :=
          Set.ncard_union_le _ _
        _ ≤ t + Dynamics.prefixCard (A \ Set.Iio t) n :=
          Nat.add_le_add (Dynamics.prefixCard_le A t) le_rfl
    have hn_sub : 1 ≤ n := le_trans (le_max_right M 1) hn
    have htail_real : (Dynamics.prefixCard (A \ Set.Iio t) n : ℝ) / (n : ℝ) < ε / 2 := by
      have hlt_enn : ENNReal.ofReal ((Dynamics.prefixCard (A \ Set.Iio t) n : ℝ) / (n : ℝ)) <
          ENNReal.ofReal (ε / 2) := by
        refine lt_of_le_of_lt ?_ ht
        rw [densitySubmeasure_def]
        exact le_iSup (fun m : {m : ℕ // 1 ≤ m} ↦
          ENNReal.ofReal ((Dynamics.prefixCard (A \ Set.Iio t) m.1 : ℝ) / (m.1 : ℝ))) ⟨n, hn_sub⟩
      exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mp hlt_enn
    calc
      (Dynamics.prefixCard A n : ℝ) / (n : ℝ)
          ≤ ((t : ℝ) + (Dynamics.prefixCard (A \ Set.Iio t) n : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard) hn_pos.le
      _ = (t : ℝ) / (n : ℝ) + (Dynamics.prefixCard (A \ Set.Iio t) n : ℝ) / (n : ℝ) :=
        add_div _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add ht_div.le htail_real.le
      _ = ε := add_halves ε
  · -- Step 2: Backward inclusion: upper density `0` bounds tail prefix densities for `n > T`.
    let r : ℝ := if ε = ⊤ then 1 / 2 else min (ε.toReal / 2) (1 / 2)
    have hr_pos : 0 < r := by
      by_cases hε_top : ε = ⊤
      · simp [r, hε_top]
      · simp only [r, hε_top, ↓reduceIte]
        exact lt_min (half_pos (ENNReal.toReal_pos hε.ne' hε_top)) (by norm_num)
    have hr_lt : ENNReal.ofReal r < ε := by
      by_cases hε_top : ε = ⊤
      · simp [hε_top]
      · have hr_lt_real : r < ε.toReal := by
          simp only [r, hε_top, ↓reduceIte]
          exact (min_le_left _ _).trans_lt (half_lt_self (ENNReal.toReal_pos hε.ne' hε_top))
        calc
          ENNReal.ofReal r < ENNReal.ofReal ε.toReal :=
            (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hε.ne' hε_top)).mpr hr_lt_real
          _ = ε := ENNReal.ofReal_toReal hε_top
    have hlim : Dynamics.upperNaturalDensity A < r := by
      rw [h]
      exact hr_pos
    rw [Dynamics.upperNaturalDensity_eq_limsup_prefixCard] at hlim
    obtain ⟨T : ℕ, hT⟩ := Filter.eventually_atTop.mp
      (Filter.eventually_lt_of_limsup_lt hlim (Dynamics.isBoundedUnder_prefixCard_div A))
    refine ⟨T, ?_⟩
    have hsup : densitySubmeasure (A \ Set.Iio T) ≤ ENNReal.ofReal r := by
      rw [densitySubmeasure_def]
      refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_
      rcases le_or_gt n.1 T with hnT | hTn
      · have hemp : (A \ Set.Iio T) ∩ Set.Iio n.1 = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_Iio, Set.mem_empty_iff_false,
            iff_false, not_and]
          exact fun ⟨_, hxt⟩ hxn ↦ hxt (lt_of_lt_of_le hxn hnT)
        rw [Dynamics.prefixCard_def, hemp, Set.ncard_empty]
        simpa using hr_pos.le
      · have hle_A : (Dynamics.prefixCard (A \ Set.Iio T) n.1 : ℝ) / (n.1 : ℝ) ≤
            (Dynamics.prefixCard A n.1 : ℝ) / (n.1 : ℝ) :=
          div_le_div_of_nonneg_right
            (Nat.cast_le.mpr (Dynamics.prefixCard_mono Set.sdiff_subset n.1))
            (Nat.cast_nonneg n.1)
        exact hle_A.trans (hT n.1 hTn.le).le
    exact hsup.trans_lt hr_lt

/-- The summable submeasure `summableSubmeasure s` on `ℕ` associated with `s : ℕ → ℝ`, given by
`A ↦ ∑' n : ↥A, ENNReal.ofReal |s n|`. -/
@[expose] noncomputable def summableSubmeasure (s : ℕ → ℝ) : Submeasure ℕ where
  toFun A := ∑' n : ↥A, ENNReal.ofReal |s n|
  empty' := by simp
  mono' {A B} hAB := by
    rw [tsum_subtype A (fun n ↦ ENNReal.ofReal |s n|),
      tsum_subtype B (fun n ↦ ENNReal.ofReal |s n|)]
    exact tsum_le_tsum (Set.indicator_le_indicator_of_subset hAB (fun _ ↦ zero_le))
  union_le' A B := tsum_union_le (fun n ↦ ENNReal.ofReal |s n|) A B
  singleton_lt_top' a := by
    rw [tsum_subtype ({a} : Set ℕ) (fun n ↦ ENNReal.ofReal |s n|), Set.indicator_singleton,
      tsum_pi_single]
    exact ENNReal.ofReal_lt_top

/-- Definitional equality unfolding `Order.Submeasure.summableSubmeasure`. -/
lemma summableSubmeasure_def (s : ℕ → ℝ) (A : Set ℕ) :
    summableSubmeasure s A = ∑' n : ↥A, ENNReal.ofReal |s n| :=
  rfl

/-- `summableSubmeasure s` is lower semicontinuous for every `s : ℕ → ℝ`. -/
theorem isLsc_summableSubmeasure (s : ℕ → ℝ) : (summableSubmeasure s).IsLsc := by
  rw [isLsc_iff_iSup_eq]
  intro A
  refine le_antisymm (iSup_le fun t ↦ (summableSubmeasure s).mono Set.inter_subset_left) ?_
  rw [summableSubmeasure_def, tsum_subtype A (fun n ↦ ENNReal.ofReal |s n|),
    ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun t ↦ ?_
  have hsum_le : ∑ i ∈ Finset.range t, A.indicator (fun n ↦ ENNReal.ofReal |s n|) i ≤
      ∑ i ∈ Finset.range t, (A ∩ Set.Iio t).indicator (fun n ↦ ENNReal.ofReal |s n|) i := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hit : i ∈ Set.Iio t := Finset.mem_range.mp hi
    by_cases hiA : i ∈ A
    · simp [hiA, hit]
    · simp [hiA]
  calc
    ∑ i ∈ Finset.range t, A.indicator (fun n ↦ ENNReal.ofReal |s n|) i
        ≤ ∑ i ∈ Finset.range t, (A ∩ Set.Iio t).indicator (fun n ↦ ENNReal.ofReal |s n|) i :=
      hsum_le
    _ ≤ ∑' i : ℕ, (A ∩ Set.Iio t).indicator (fun n ↦ ENNReal.ofReal |s n|) i :=
      sum_le_tsum (Finset.range t)
    _ = summableSubmeasure s (A ∩ Set.Iio t) := by
      rw [summableSubmeasure_def, tsum_subtype (A ∩ Set.Iio t) (fun n ↦ ENNReal.ofReal |s n|)]
    _ ≤ ⨆ m : ℕ, summableSubmeasure s (A ∩ Set.Iio m) :=
      le_iSup (fun m : ℕ ↦ summableSubmeasure s (A ∩ Set.Iio m)) t

/-- Typeclass instance witnessing lower semicontinuity of `summableSubmeasure s`. -/
@[expose] instance instIsLscSummableSubmeasure (s : ℕ → ℝ) : (summableSubmeasure s).IsLsc :=
  isLsc_summableSubmeasure s

/-- `(summableSubmeasure s).exhIdeal` coincides with `Order.Ideal.summableIdeal s` for every
`s : ℕ → ℝ`. -/
theorem exhIdeal_summableSubmeasure (s : ℕ → ℝ) :
    (summableSubmeasure s).exhIdeal = Order.Ideal.summableIdeal s := by
  ext A
  change A ∈ (summableSubmeasure s).exhIdeal ↔ A ∈ Order.Ideal.summableIdeal s
  rw [Order.Ideal.mem_summableIdeal_iff]
  -- Step 1: Identify `Summable (s ∘ Subtype.val)` with `summableSubmeasure s A < ⊤`.
  let g : ℕ → ℝ≥0 := fun n ↦ ⟨|s n|, abs_nonneg (s n)⟩
  have hsum_lt_top : Summable (fun n : ↥A ↦ s n) ↔ summableSubmeasure s A < ⊤ := by
    rw [← summable_abs_iff, summableSubmeasure_def]
    have hcongr : (fun n : ↥A ↦ ENNReal.ofReal |s n.1|) = fun n : ↥A ↦ (g n.1 : ℝ≥0∞) := by
      ext n
      change ENNReal.ofReal ((g n.1 : ℝ≥0) : ℝ) = (g n.1 : ℝ≥0∞)
      exact ENNReal.ofReal_coe_nnreal
    rw [hcongr, lt_top_iff_ne_top]
    exact (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := fun n : ↥A ↦ g n.1)).symm
  rw [hsum_lt_top, mem_exhIdeal_iff_forall_pos]
  refine ⟨fun h ↦ ?_, fun hlt ε hε ↦ ?_⟩
  · -- Step 2: Exhaustive tail bound `< 1` implies finite total mass `< ⊤`.
    obtain ⟨t, ht⟩ := h 1 one_pos
    have hsub : A ⊆ (A ∩ Set.Iio t) ∪ (A \ Set.Iio t) := fun x hx ↦ by
      by_cases hxt : x ∈ Set.Iio t
      · exact Or.inl ⟨hx, hxt⟩
      · exact Or.inr ⟨hx, hxt⟩
    have hlt_top : summableSubmeasure s A < ⊤ := by
      calc
        summableSubmeasure s A
            ≤ summableSubmeasure s ((A ∩ Set.Iio t) ∪ (A \ Set.Iio t)) :=
          (summableSubmeasure s).mono hsub
        _ ≤ summableSubmeasure s (A ∩ Set.Iio t) + summableSubmeasure s (A \ Set.Iio t) :=
          (summableSubmeasure s).union_le _ _
        _ < ⊤ := ENNReal.add_lt_top.mpr
          ⟨(summableSubmeasure s).finite_lt_top ((Set.finite_Iio t).subset Set.inter_subset_right),
            ht.trans ENNReal.one_lt_top⟩
    exact hlt_top
  · -- Step 3: Finite total mass implies tail sums `summableSubmeasure s (A \ [0, t)) → 0`.
    let f : ℕ → ℝ≥0∞ := A.indicator (fun n ↦ ENNReal.ofReal |s n|)
    have hf_sum : (∑' n : ℕ, f n) = summableSubmeasure s A := by
      rw [summableSubmeasure_def, tsum_subtype A (fun n ↦ ENNReal.ofReal |s n|)]
    have htail_eq : ∀ t : ℕ,
        summableSubmeasure s (A \ Set.Iio t) = summableSubmeasure s A - ∑ i ∈ Finset.range t, f i :=
      fun t ↦ by
        have hpart : ∑ i ∈ Finset.range t, f i + ∑' i : ℕ, f (i + t) = ∑' i : ℕ, f i :=
          Summable.sum_add_tsum_nat_add' (k := t) (f := f) CompleteLattice.summable
        have htail_shift :
            (∑' i : ℕ, f (i + t)) = summableSubmeasure s (A \ Set.Iio t) := by
          let f_tail : ℕ → ℝ≥0∞ := (A \ Set.Iio t).indicator (fun n ↦ ENNReal.ofReal |s n|)
          have hzero : ∀ i ∈ Finset.range t, f_tail i = 0 := fun i hi ↦ by
            have hit : i ∈ Set.Iio t := Finset.mem_range.mp hi
            simp [f_tail, hit]
          have hpart_diff :
              ∑ i ∈ Finset.range t, f_tail i + ∑' i : ℕ, f_tail (i + t) = ∑' i : ℕ, f_tail i :=
            Summable.sum_add_tsum_nat_add' (k := t) (f := f_tail) CompleteLattice.summable
          have hshift_eq : (fun i : ℕ ↦ f (i + t)) = fun i : ℕ ↦ f_tail (i + t) := by
            ext i
            have hnot : i + t ∉ Set.Iio t := by
              rw [Set.mem_Iio, not_lt]
              exact Nat.le_add_left t i
            by_cases hiA : i + t ∈ A
            · have hi_diff : i + t ∈ A \ Set.Iio t := ⟨hiA, hnot⟩
              dsimp only [f, f_tail]
              rw [Set.indicator_of_mem hiA, Set.indicator_of_mem hi_diff]
            · have hi_not_diff : i + t ∉ A \ Set.Iio t := fun h ↦ hiA h.1
              dsimp only [f, f_tail]
              rw [Set.indicator_of_notMem hiA, Set.indicator_of_notMem hi_not_diff]
          rw [Finset.sum_eq_zero hzero, zero_add] at hpart_diff
          have hf_tail_sum : (∑' i : ℕ, f_tail i) = summableSubmeasure s (A \ Set.Iio t) := by
            rw [summableSubmeasure_def, tsum_subtype (A \ Set.Iio t) (fun n ↦ ENNReal.ofReal |s n|)]
          rw [hshift_eq, hpart_diff, hf_tail_sum]
        rw [htail_shift, hf_sum] at hpart
        have hsum_fin_ne_top : ∑ i ∈ Finset.range t, f i ≠ ⊤ :=
          ne_top_of_le_ne_top hlt.ne (hpart ▸ le_self_add)
        exact ENNReal.eq_sub_of_add_eq hsum_fin_ne_top
          ((add_comm (summableSubmeasure s (A \ Set.Iio t)) (∑ i ∈ Finset.range t, f i)).trans
            hpart)
    have htend : Filter.Tendsto (fun t : ℕ ↦ summableSubmeasure s (A \ Set.Iio t))
        Filter.atTop (𝓝 0) := by
      have hhas : Filter.Tendsto (fun t : ℕ ↦ ∑ i ∈ Finset.range t, f i) Filter.atTop
          (𝓝 (summableSubmeasure s A)) := by
        rw [← hf_sum]
        exact (CompleteLattice.summable (f := f)).hasSum.tendsto_sum_nat
      have hsub : Filter.Tendsto (fun t : ℕ ↦ summableSubmeasure s A - ∑ i ∈ Finset.range t, f i)
          Filter.atTop (𝓝 0) := by
        simpa only [tsub_self] using
          ENNReal.Tendsto.sub tendsto_const_nhds hhas (Or.inl hlt.ne)
      exact hsub.congr fun t ↦ (htail_eq t).symm
    exact (htend.eventually (gt_mem_nhds hε)).exists

end ConcreteRealizations

end Submeasure

namespace Ideal

/-- An ideal `I : Order.Ideal (Set ℕ)` is an *lscsm exhaustive ideal* if there exists a lower
semicontinuous submeasure `φ : Submeasure ℕ` such that `I = φ.exhIdeal`. -/
@[expose] def IsLscExhIdeal (I : Order.Ideal (Set ℕ)) : Prop :=
  ∃ φ : Submeasure ℕ, φ.IsLsc ∧ I = φ.exhIdeal

/-- Definitional equality unfolding `Order.Ideal.IsLscExhIdeal`. -/
lemma isLscExhIdeal_def (I : Order.Ideal (Set ℕ)) :
    I.IsLscExhIdeal = ∃ φ : Submeasure ℕ, φ.IsLsc ∧ I = φ.exhIdeal :=
  rfl

/-- Logical equivalence unfolding `Order.Ideal.IsLscExhIdeal`. -/
@[simp, grind =]
lemma isLscExhIdeal_iff {I : Order.Ideal (Set ℕ)} :
    I.IsLscExhIdeal ↔ ∃ φ : Submeasure ℕ, φ.IsLsc ∧ I = φ.exhIdeal :=
  Iff.rfl

/-- Every exhaustive ideal of a lower semicontinuous submeasure on `ℕ` is a $P$-ideal. -/
theorem IsLscExhIdeal.isPIdeal {I : Order.Ideal (Set ℕ)} (hI : I.IsLscExhIdeal) : I.IsPIdeal := by
  rcases hI with ⟨φ, hφ, rfl⟩
  have : φ.IsLsc := hφ
  exact Submeasure.IsLsc.isPIdeal_exhIdeal φ

/-- The Cantor-space indicator code of every lscsm exhaustive ideal on `ℕ` lies in
$\boldsymbol{\Pi}^0_3(\mathbb{N} \to \mathrm{Bool})$. -/
theorem IsLscExhIdeal.isBoldfacePi0_three_cantorSet {I : Order.Ideal (Set ℕ)}
    (hI : I.IsLscExhIdeal) :
    PaperLib.Descriptive.IsBoldfacePi0 3 {ω : ℕ → Bool | {n : ℕ | ω n = true} ∈ I} := by
  rcases hI with ⟨φ, hφ, rfl⟩
  have : φ.IsLsc := hφ
  exact Submeasure.IsLsc.isBoldfacePi0_three_cantorSet_exhIdeal φ

/-- Every lscsm exhaustive ideal on `ℕ` is analytic in Cantor space. -/
theorem IsLscExhIdeal.isAnalytic {I : Order.Ideal (Set ℕ)} (hI : I.IsLscExhIdeal) :
    I.IsAnalytic := by
  rcases hI with ⟨φ, hφ, rfl⟩
  have : φ.IsLsc := hφ
  exact Submeasure.IsLsc.isAnalytic_exhIdeal φ

/-- Positive witness: `Order.Ideal.finite ℕ` is an lscsm exhaustive ideal. -/
theorem isLscExhIdeal_finite : (PaperLib.Order.Ideal.finite ℕ).IsLscExhIdeal :=
  ⟨Submeasure.finSubmeasure, Submeasure.isLsc_finSubmeasure, Submeasure.exhIdeal_finSubmeasure.symm⟩

/-- Positive witness: `Order.Ideal.densityZero` is an lscsm exhaustive ideal. -/
theorem isLscExhIdeal_densityZero : Order.Ideal.densityZero.IsLscExhIdeal :=
  ⟨Submeasure.densitySubmeasure, Submeasure.isLsc_densitySubmeasure,
    Submeasure.exhIdeal_densitySubmeasure.symm⟩

/-- Positive witness: every `Order.Ideal.summableIdeal s` on `ℕ` is an lscsm exhaustive ideal. -/
theorem isLscExhIdeal_summableIdeal (s : ℕ → ℝ) : (Order.Ideal.summableIdeal s).IsLscExhIdeal :=
  ⟨Submeasure.summableSubmeasure s, Submeasure.isLsc_summableSubmeasure s,
    (Submeasure.exhIdeal_summableSubmeasure s).symm⟩

/-- Negative witness: no maximal admissible ideal on `ℕ` is an lscsm exhaustive ideal. -/
theorem not_isLscExhIdeal_of_isAdmissible_isMaximal {I : Order.Ideal (Set ℕ)}
    (hadm : I.IsAdmissible) (hmax : I.IsMaximal) : ¬ I.IsLscExhIdeal :=
  fun hI ↦ not_isAnalytic_of_isAdmissible_isMaximal hadm hmax hI.isAnalytic

end Ideal

end Order
