/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import PaperLib.Probability.FunctionalLimit.ContinuousMapping

/-!
# Finite-Dimensional Distribution Convergence on Index Subsets

This module develops finite-dimensional distribution (FDD) convergence
`PaperLib.MeasureTheory.TendstoFDDOn` for stochastic processes indexed by a linearly ordered time
set `T` and taking values in a second-countable Borel topological space `E`, restricted to a
prescribed time subset `S ⊆ T` (with `PaperLib.MeasureTheory.TendstoFDD` as the specialization
`S = Set.univ`). All results are proved unconditionally under standard Lean axioms:

1. **Definition and boundary API**: `PaperLib.MeasureTheory.TendstoFDDOn` requires convergence in
   distribution of every strictly increasing finite-time vector
   `(X i (t 0), ..., X i (t (k - 1)))` with `Set.range t ⊆ S` to
   `(Z (t 0), ..., Z (t (k - 1)))` along `l`, with empty-set and singleton characterizations
   (`tendstoFDDOn_empty`, `tendstoFDDOn_singleton`).
2. **Coordinate extraction and arbitrary finite tuples**:
   `PaperLib.MeasureTheory.TendstoFDDOn.tendstoInDistribution_eval` extracts one-dimensional
   marginals at any `t₀ ∈ S`, `PaperLib.MeasureTheory.TendstoFDDOn.tendstoInDistribution_pair`
   extracts arbitrary pairs `(t₁, t₂) ∈ S × S` (even when `t₁ = t₂` or `t₂ < t₁`),
   `PaperLib.MeasureTheory.TendstoFDDOn.tendstoInDistribution_tuple` handles arbitrary unordered or
   repeated finite tuples `t : Fin k → T` with `Set.range t ⊆ S` via `Finset.orderIsoOfFin`, and
   `PaperLib.MeasureTheory.tendstoFDDOn_iff_forall_tuple` and
   `PaperLib.MeasureTheory.tendstoFDDOn_iff_forall_finset` characterize FDD convergence via all
   finite tuples and all finite subsets.
3. **Functoriality and continuous mapping**: constant and almost-sure criteria
   (`tendstoFDDOn_const`, `TendstoFDDOn.congr`, `tendstoFDDOn_of_ae_tendsto`), monotonicity in
   the time subset (`mono_set`), monotonicity in the index filter (`mono_filter`), index-filter
   pullback (`comp_tendsto`), continuous state-space post-composition (`comp_continuous`),
   Mann–Wald–Rubin almost-everywhere continuous state-space post-composition
   (`comp_of_ae_continuousAt` and `comp_of_ae_continuousAt_eval`), and time reindexing
   (`tendstoFDDOn_preimage_strictMono`, `tendstoFDDOn_preimage`).
4. **Boundary separation**: `PaperLib.MeasureTheory.tendstoFDDOn_Ioi_not_tendstoFDD_univ` exhibits a
   deterministic process converging in `TendstoFDDOn (Set.Ioi 0)` while failing `TendstoFDD` at
   `t = 0`.

## Main definitions

* `PaperLib.MeasureTheory.TendstoFDDOn`: finite-dimensional distribution convergence on a subset
  `S ⊆ T` of a linearly ordered time index.
* `PaperLib.MeasureTheory.TendstoFDD`: finite-dimensional distribution convergence on all of `T`.

## Main results

* `PaperLib.MeasureTheory.tendstoFDDOn_iff`, `PaperLib.MeasureTheory.tendstoFDD_iff`,
  `PaperLib.MeasureTheory.tendstoFDDOn_empty`, `PaperLib.MeasureTheory.tendstoFDDOn_singleton`:
  characterizations and boundary cases of `TendstoFDDOn` and `TendstoFDD`.
* `PaperLib.MeasureTheory.TendstoFDDOn.tendstoInDistribution`,
  `PaperLib.MeasureTheory.TendstoFDDOn.aemeasurable_eval`,
  `PaperLib.MeasureTheory.TendstoFDDOn.aemeasurable_limit_eval`,
  `PaperLib.MeasureTheory.TendstoFDDOn.tendstoInDistribution_eval`,
  `PaperLib.MeasureTheory.TendstoFDDOn.tendstoInDistribution_pair`,
  `PaperLib.MeasureTheory.TendstoFDDOn.tendstoInDistribution_tuple`,
  `PaperLib.MeasureTheory.TendstoFDDOn.tendstoInDistribution_finset`,
  `PaperLib.MeasureTheory.tendstoFDDOn_iff_forall_tuple`,
  `PaperLib.MeasureTheory.tendstoFDD_iff_forall_tuple`,
  `PaperLib.MeasureTheory.tendstoFDDOn_iff_forall_finset`,
  `PaperLib.MeasureTheory.tendstoFDD_iff_forall_finset`: extraction of marginals, measurability,
  and equivalence with arbitrary-tuple and finite-subset convergence.
* `PaperLib.MeasureTheory.tendstoFDDOn_const`, `PaperLib.MeasureTheory.TendstoFDDOn.congr`,
  `PaperLib.MeasureTheory.tendstoFDDOn_of_ae_tendsto`,
  `PaperLib.MeasureTheory.TendstoFDDOn.mono_set`, `PaperLib.MeasureTheory.TendstoFDDOn.mono_filter`,
  `PaperLib.MeasureTheory.TendstoFDDOn.comp_tendsto`,
  `PaperLib.MeasureTheory.TendstoFDDOn.comp_continuous`,
  `PaperLib.MeasureTheory.TendstoFDDOn.comp_of_ae_continuousAt`,
  `PaperLib.MeasureTheory.TendstoFDDOn.comp_of_ae_continuousAt_eval`,
  `PaperLib.MeasureTheory.tendstoFDDOn_preimage_strictMono`,
  `PaperLib.MeasureTheory.tendstoFDDOn_preimage`: invariance, functoriality, continuous and
  a.e.-continuous mapping theorems, and time reindexing.
* `PaperLib.MeasureTheory.tendstoFDDOn_Ioi_not_tendstoFDD_univ`: boundary separation between
  `TendstoFDDOn (Set.Ioi (0 : ℝ))` and `TendstoFDD` on `ℝ`.

## References

* [P. Billingsley, *Convergence of Probability Measures*][billingsley1999] (1999), John Wiley &
  Sons, Inc., New York, Ch. 1, §§2–3; Ch. 2, §7, doi:10.1002/9780470316962, ISBN 0-471-19745-9,
  MR1700749.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), Springer Nature
  Switzerland, Ch. 5; Ch. 23, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.

## Tags

finite-dimensional distributions, convergence in distribution, stochastic process,
continuous mapping, weak convergence
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace PaperLib.MeasureTheory

/-! ### Definition, boundary cases, and characterization API -/

section Definition

/-- Convergence of finite-dimensional distributions of stochastic processes `X i : T → Ω i → E`
to `Z : T → Ω' → E` along a filter `l` on a subset `S : Set T` of a linearly ordered index type:
every strictly increasing `k`-tuple `t : Fin k → T` taking values in `S` induces convergence in
distribution of the joint vector `(X i (t 0), ..., X i (t (k - 1)))` to
`(Z (t 0), ..., Z (t (k - 1)))`. -/
def TendstoFDDOn {T E ι Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'}
    [LinearOrder T] [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (S : Set T) (X : (i : ι) → T → Ω i → E) (l : Filter ι) (Z : T → Ω' → E)
    (μ : (i : ι) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (μ' : Measure Ω') [IsProbabilityMeasure μ'] : Prop :=
  ∀ (k : ℕ) (t : Fin k → T), StrictMono t → Set.range t ⊆ S →
    TendstoInDistribution (fun i ω j ↦ X i (t j) ω) l (fun ω' j ↦ Z (t j) ω') μ μ'

/-- Convergence of all finite-dimensional distributions on the full time index type `T`. -/
abbrev TendstoFDD {T E ι Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'}
    [LinearOrder T] [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (X : (i : ι) → T → Ω i → E) (l : Filter ι) (Z : T → Ω' → E)
    (μ : (i : ι) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (μ' : Measure Ω') [IsProbabilityMeasure μ'] : Prop :=
  TendstoFDDOn Set.univ X l Z μ μ'

private lemma tendstoInDistribution_fin_zero {T E ι Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'}
    [TopologicalSpace E] [MeasurableSpace E]
    {X : (i : ι) → T → Ω i → E} {l : Filter ι} {Z : T → Ω' → E}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] (t : Fin 0 → T) :
    TendstoInDistribution (fun i ω j ↦ X i (t j) ω) l (fun ω' j ↦ Z (t j) ω') μ μ' := by
  refine ⟨fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ Fin.elim0 j,
    aemeasurable_pi_iff.mpr fun j ↦ Fin.elim0 j, ?_⟩
  have hsub : Subsingleton (ProbabilityMeasure (Fin 0 → E)) :=
    ⟨fun ν₁ ν₂ ↦ ProbabilityMeasure.toMeasure_injective <| Measure.ext fun s _ ↦ by
      by_cases hs : (Fin.elim0 : Fin 0 → E) ∈ s
      · have hs_univ : s = Set.univ := Set.eq_univ_iff_forall.mpr fun f ↦ by
          convert hs
        simp [hs_univ]
      · have hs_empty : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun f hf ↦ hs (by
          convert hf)
        simp [hs_empty]⟩
  exact tendsto_const_nhds.congr fun i ↦ hsub.elim _ _

/-- Characterization of `PaperLib.MeasureTheory.TendstoFDDOn` over strictly monotone finite tuples
taking values in `S`. -/
theorem tendstoFDDOn_iff {T E ι Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'}
    [LinearOrder T] [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {S : Set T} {X : (i : ι) → T → Ω i → E} {l : Filter ι} {Z : T → Ω' → E}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] :
    TendstoFDDOn S X l Z μ μ' ↔
      ∀ (k : ℕ) (t : Fin k → T), StrictMono t → Set.range t ⊆ S →
        TendstoInDistribution (fun i ω j ↦ X i (t j) ω) l (fun ω' j ↦ Z (t j) ω') μ μ' :=
  Iff.rfl

/-- Characterization of `PaperLib.MeasureTheory.TendstoFDD` over all strictly monotone finite
tuples. -/
theorem tendstoFDD_iff {T E ι Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'}
    [LinearOrder T] [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {X : (i : ι) → T → Ω i → E} {l : Filter ι} {Z : T → Ω' → E}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] :
    TendstoFDD X l Z μ μ' ↔
      ∀ (k : ℕ) (t : Fin k → T), StrictMono t →
        TendstoInDistribution (fun i ω j ↦ X i (t j) ω) l (fun ω' j ↦ Z (t j) ω') μ μ' :=
  ⟨fun h k t ht ↦ h k t ht (Set.subset_univ _), fun h k t ht _ ↦ h k t ht⟩

/-- Finite-dimensional convergence on the empty index set `∅` holds for every process family. -/
@[simp]
theorem tendstoFDDOn_empty {T E ι Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'}
    [LinearOrder T] [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (X : (i : ι) → T → Ω i → E) (l : Filter ι) (Z : T → Ω' → E)
    (μ : (i : ι) → Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (μ' : Measure Ω') [IsProbabilityMeasure μ'] :
    TendstoFDDOn (∅ : Set T) X l Z μ μ' := by
  intro k t _ ht_range
  cases k with
  | zero => exact tendstoInDistribution_fin_zero t
  | succ n => exact False.elim (ht_range (mem_range_self 0))

end Definition

/-! ### Coordinate extraction, arbitrary finite tuples, and finite subsets -/

section ExtractionAndTuples

variable {T E ι Ω' : Type*} {Ω : ι → Type*}
  {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'}
  [LinearOrder T] [TopologicalSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
  {S : Set T} {X : (i : ι) → T → Ω i → E} {l : Filter ι} {Z : T → Ω' → E}
  {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {μ' : Measure Ω'} [IsProbabilityMeasure μ']

/-- Extract convergence in distribution along a strictly monotone tuple `t : Fin k → T` taking
values in `S` from `TendstoFDDOn`. -/
theorem TendstoFDDOn.tendstoInDistribution (h : TendstoFDDOn S X l Z μ μ')
    {k : ℕ} {t : Fin k → T} (ht_mono : StrictMono t) (ht_range : Set.range t ⊆ S) :
    TendstoInDistribution (fun i ω j ↦ X i (t j) ω) l (fun ω' j ↦ Z (t j) ω') μ μ' :=
  h k t ht_mono ht_range

/-- One-dimensional marginal convergence in distribution at any time `t₀ ∈ S`. -/
theorem TendstoFDDOn.tendstoInDistribution_eval (h : TendstoFDDOn S X l Z μ μ')
    {t₀ : T} (ht₀ : t₀ ∈ S) :
    TendstoInDistribution (fun i ω ↦ X i t₀ ω) l (fun ω' ↦ Z t₀ ω') μ μ' := by
  have h1 := h 1 (fun _ ↦ t₀) (Subsingleton.strictMono _) (by rintro _ ⟨_, rfl⟩; exact ht₀)
  exact h1.continuous_comp (g := fun v : Fin 1 → E ↦ v 0) (continuous_apply 0)

/-- Every marginal `X i t` for `t ∈ S` is a.e.-measurable under `μ i`. -/
theorem TendstoFDDOn.aemeasurable_eval (h : TendstoFDDOn S X l Z μ μ')
    (i : ι) {t : T} (ht : t ∈ S) :
    AEMeasurable (X i t) (μ i) :=
  (h.tendstoInDistribution_eval ht).forall_aemeasurable i

/-- Every limiting marginal `Z t` for `t ∈ S` is a.e.-measurable under `μ'`. -/
theorem TendstoFDDOn.aemeasurable_limit_eval (h : TendstoFDDOn S X l Z μ μ')
    {t : T} (ht : t ∈ S) :
    AEMeasurable (Z t) μ' :=
  (h.tendstoInDistribution_eval ht).aemeasurable_limit

/-- Finite-dimensional convergence on a singleton `{t₀}` is equivalent to marginal convergence in
distribution at `t₀`. -/
theorem tendstoFDDOn_singleton {t₀ : T} :
    TendstoFDDOn {t₀} X l Z μ μ' ↔
      TendstoInDistribution (fun i ω ↦ X i t₀ ω) l (fun ω' ↦ Z t₀ ω') μ μ' := by
  refine ⟨fun h ↦ h.tendstoInDistribution_eval (Set.mem_singleton t₀),
    fun h k t ht_mono ht_range ↦ ?_⟩
  match k with
  | 0 => exact tendstoInDistribution_fin_zero t
  | 1 =>
    have ht0 : t 0 = t₀ := Set.mem_singleton_iff.mp (ht_range (mem_range_self 0))
    have hconst : Continuous (fun (x : E) (_ : Fin 1) ↦ x) := continuous_pi fun _ ↦ continuous_id
    have h1 := h.continuous_comp hconst
    have ht_eq : ∀ j : Fin 1, t j = t₀ := fun j ↦ by
      fin_cases j
      exact ht0
    simpa only [Function.comp_def, ht_eq] using h1
  | n + 2 =>
    have h0 : t 0 = t₀ := Set.mem_singleton_iff.mp (ht_range (mem_range_self 0))
    have h1 : t 1 = t₀ := Set.mem_singleton_iff.mp (ht_range (mem_range_self 1))
    exact False.elim ((ht_mono (by simp : (0 : Fin (n + 2)) < 1)).ne (h0.trans h1.symm))

/-- Arbitrary finite-tuple convergence in distribution from `TendstoFDDOn`: the time tuple
`t : Fin k → T` need not be strictly monotone (allowing repeated or out-of-order times). -/
theorem TendstoFDDOn.tendstoInDistribution_tuple (h : TendstoFDDOn S X l Z μ μ')
    {k : ℕ} (t : Fin k → T) (ht : Set.range t ⊆ S) :
    TendstoInDistribution (fun i ω j ↦ X i (t j) ω) l (fun ω' j ↦ Z (t j) ω') μ μ' := by
  let A : Finset T := Finset.univ.image t
  let e : Fin A.card ≃o A := A.orderIsoOfFin rfl
  let s : Fin A.card → T := fun r ↦ (e r : T)
  have hs_mono : StrictMono s := fun _ _ hab ↦ e.strictMono hab
  have hs_range : Set.range s ⊆ S := by
    rintro x ⟨r, rfl⟩
    rcases Finset.mem_image.mp (e r).2 with ⟨j, _, hj⟩
    change (e r : T) ∈ S
    rw [← hj]
    exact ht (mem_range_self j)
  let idx (j : Fin k) : Fin A.card := e.symm ⟨t j, Finset.mem_image_of_mem t (Finset.mem_univ j)⟩
  have hst (j : Fin k) : s (idx j) = t j :=
    congrArg Subtype.val (e.apply_symm_apply _)
  let g : (Fin A.card → E) → (Fin k → E) := fun v j ↦ v (idx j)
  have hg : Continuous g := continuous_pi fun j ↦ continuous_apply (idx j)
  simpa only [Function.comp_def, g, hst] using (h A.card s hs_mono hs_range).continuous_comp hg

/-- Two-dimensional marginal convergence in distribution at any pair `(t₁, t₂) ∈ S × S`, with
no order assumption relating `t₁` and `t₂`. -/
theorem TendstoFDDOn.tendstoInDistribution_pair (h : TendstoFDDOn S X l Z μ μ')
    {t₁ t₂ : T} (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) :
    TendstoInDistribution (fun i ω ↦ (X i t₁ ω, X i t₂ ω)) l
      (fun ω' ↦ (Z t₁ ω', Z t₂ ω')) μ μ' := by
  let t : Fin 2 → T := ![t₁, t₂]
  have ht : Set.range t ⊆ S := by
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact ht₁
    · exact ht₂
  have h2 := h.tendstoInDistribution_tuple t ht
  have hg : Continuous (fun v : Fin 2 → E ↦ (v 0, v 1)) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  simpa only [Function.comp_def, t, Matrix.cons_val_zero, Matrix.cons_val_one] using
    h2.continuous_comp hg

/-- Finite-set marginal convergence in distribution for `I : Finset T` with `(↑I : Set T) ⊆ S`. -/
theorem TendstoFDDOn.tendstoInDistribution_finset (h : TendstoFDDOn S X l Z μ μ')
    (I : Finset T) (hI : (↑I : Set T) ⊆ S) :
    TendstoInDistribution (fun i ω (j : I) ↦ X i j ω) l (fun ω' (j : I) ↦ Z j ω') μ μ' := by
  let e : Fin I.card ≃o I := I.orderIsoOfFin rfl
  let t : Fin I.card → T := fun r ↦ (e r : T)
  have ht_mono : StrictMono t := fun _ _ hab ↦ e.strictMono hab
  have ht_range : Set.range t ⊆ S := by
    rintro _ ⟨r, rfl⟩
    exact hI (e r).2
  let g : (Fin I.card → E) → (I → E) := fun v j ↦ v (e.symm j)
  have hg : Continuous g := continuous_pi fun j ↦ continuous_apply (e.symm j)
  have hst (j : I) : t (e.symm j) = (j : T) :=
    congrArg Subtype.val (e.apply_symm_apply j)
  simpa only [Function.comp_def, g, hst] using (h I.card t ht_mono ht_range).continuous_comp hg

/-- Equivalence between `TendstoFDDOn` on strictly monotone tuples and convergence in distribution
along all arbitrary finite tuples taking values in `S`. -/
theorem tendstoFDDOn_iff_forall_tuple :
    TendstoFDDOn S X l Z μ μ' ↔
      ∀ (k : ℕ) (t : Fin k → T), Set.range t ⊆ S →
        TendstoInDistribution (fun i ω j ↦ X i (t j) ω) l (fun ω' j ↦ Z (t j) ω') μ μ' :=
  ⟨fun h _ t ht ↦ h.tendstoInDistribution_tuple t ht, fun h k t _ ht ↦ h k t ht⟩

/-- Equivalence between `TendstoFDD` and convergence in distribution along all arbitrary finite
tuples `t : Fin k → T`. -/
theorem tendstoFDD_iff_forall_tuple :
    TendstoFDD X l Z μ μ' ↔
      ∀ (k : ℕ) (t : Fin k → T),
        TendstoInDistribution (fun i ω j ↦ X i (t j) ω) l (fun ω' j ↦ Z (t j) ω') μ μ' :=
  ⟨fun h _ t ↦ h.tendstoInDistribution_tuple t (Set.subset_univ _),
    fun h k t _ _ ↦ h k t⟩

/-- Equivalence between `TendstoFDDOn` and convergence in distribution along all finite index
subsets `I : Finset T` with `(↑I : Set T) ⊆ S`. -/
theorem tendstoFDDOn_iff_forall_finset :
    TendstoFDDOn S X l Z μ μ' ↔
      ∀ (I : Finset T), (↑I : Set T) ⊆ S →
        TendstoInDistribution (fun i ω (j : I) ↦ X i j ω) l (fun ω' (j : I) ↦ Z j ω') μ μ' := by
  refine ⟨fun h I hI ↦ h.tendstoInDistribution_finset I hI, fun h k t _ ht_range ↦ ?_⟩
  let I : Finset T := Finset.univ.image t
  have hI : (↑I : Set T) ⊆ S := by
    rintro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨j, _, rfl⟩
    exact ht_range (mem_range_self j)
  let idx (j : Fin k) : I := ⟨t j, Finset.mem_image_of_mem t (Finset.mem_univ j)⟩
  let g : (I → E) → (Fin k → E) := fun v j ↦ v (idx j)
  have hg : Continuous g := continuous_pi fun j ↦ continuous_apply (idx j)
  simpa only [Function.comp_def, g, idx] using (h I hI).continuous_comp hg

/-- Equivalence between `TendstoFDD` and convergence in distribution along all finite index
subsets `I : Finset T`. -/
theorem tendstoFDD_iff_forall_finset :
    TendstoFDD X l Z μ μ' ↔
      ∀ (I : Finset T),
        TendstoInDistribution (fun i ω (j : I) ↦ X i j ω) l (fun ω' (j : I) ↦ Z j ω') μ μ' :=
  ⟨fun h I ↦ h.tendstoInDistribution_finset I (Set.subset_univ _),
    fun h ↦ tendstoFDDOn_iff_forall_finset.mpr fun I _ ↦ h I⟩

end ExtractionAndTuples

/-! ### Functoriality and continuous mapping theorems -/

section Functoriality

variable {T E ι Ω' : Type*} {Ω : ι → Type*}
  {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'}
  [LinearOrder T] [TopologicalSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]
  {S : Set T} {X : (i : ι) → T → Ω i → E} {l : Filter ι} {Z : T → Ω' → E}
  {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
  {μ' : Measure Ω'} [IsProbabilityMeasure μ']

/-- A constant stochastic process `fun _ ↦ Z` converges in finite-dimensional distributions on `S`
to `Z` provided each marginal `Z t` for `t ∈ S` is a.e.-measurable. -/
theorem tendstoFDDOn_const (l : Filter ι) (hZ : ∀ t ∈ S, AEMeasurable (Z t) μ') :
    TendstoFDDOn S (fun _ ↦ Z) l Z (fun _ ↦ μ') μ' := by
  intro k t _ ht_range
  exact tendstoInDistribution_const
    (aemeasurable_pi_iff.mpr fun j ↦ hZ (t j) (ht_range (mem_range_self j)))

/-- Congruence along a.e.-equal marginal processes on `S` for `TendstoFDDOn`. -/
theorem TendstoFDDOn.congr {Y : (i : ι) → T → Ω i → E} {W : T → Ω' → E}
    (h : TendstoFDDOn S X l Z μ μ')
    (hXY : ∀ i, ∀ t ∈ S, X i t =ᵐ[μ i] Y i t)
    (hZW : ∀ t ∈ S, Z t =ᵐ[μ'] W t) :
    TendstoFDDOn S Y l W μ μ' := by
  intro k t ht_mono ht_range
  have hk := h k t ht_mono ht_range
  refine hk.congr (fun i ↦ ?_) ?_
  · filter_upwards [ae_all_iff.mpr fun j ↦ hXY i (t j) (ht_range (mem_range_self j))]
      with ω hω
    exact funext hω
  · filter_upwards [ae_all_iff.mpr fun j ↦ hZW (t j) (ht_range (mem_range_self j))]
      with ω' hω'
    exact funext hω'

/-- Almost-sure pointwise convergence at every `t ∈ S` along a countably generated filter `l`
implies `TendstoFDDOn S`. -/
theorem tendstoFDDOn_of_ae_tendsto [l.IsCountablyGenerated] {X : ι → T → Ω' → E}
    (hX : ∀ i, ∀ t ∈ S, AEMeasurable (X i t) μ')
    (hZ : ∀ t ∈ S, AEMeasurable (Z t) μ')
    (hlim : ∀ t ∈ S, ∀ᵐ ω ∂μ', Tendsto (fun i ↦ X i t ω) l (𝓝 (Z t ω))) :
    TendstoFDDOn S X l Z (fun _ ↦ μ') μ' := by
  intro k t _ ht_range
  refine tendstoInDistribution_of_ae_tendsto
    (fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hX i (t j) (ht_range (mem_range_self j)))
    (aemeasurable_pi_iff.mpr fun j ↦ hZ (t j) (ht_range (mem_range_self j))) ?_
  filter_upwards [ae_all_iff.mpr fun j ↦ hlim (t j) (ht_range (mem_range_self j))]
    with ω hω
  exact tendsto_pi_nhds.mpr hω

/-- Shrinking the time subset `S₁ ⊆ S₂` preserves `TendstoFDDOn`. -/
theorem TendstoFDDOn.mono_set {S₁ S₂ : Set T} (h : TendstoFDDOn S₂ X l Z μ μ')
    (hS : S₁ ⊆ S₂) : TendstoFDDOn S₁ X l Z μ μ' :=
  fun k t ht_mono ht_range ↦ h k t ht_mono (ht_range.trans hS)

/-- Precomposing the index family along a filter map `u : κ → ι` with `Tendsto u l' l` preserves
`TendstoFDDOn`. -/
theorem TendstoFDDOn.comp_tendsto {κ : Type*} {l' : Filter κ} {u : κ → ι}
    (h : TendstoFDDOn S X l Z μ μ') (hu : Tendsto u l' l) :
    TendstoFDDOn S (fun k ↦ X (u k)) l' Z (fun k ↦ μ (u k)) μ' := by
  intro k t ht_mono ht_range
  have hk := h k t ht_mono ht_range
  exact
    { forall_aemeasurable := fun j ↦ hk.forall_aemeasurable (u j)
      aemeasurable_limit := hk.aemeasurable_limit
      tendsto := hk.tendsto.comp hu }

/-- `TendstoFDDOn` is antitone in the index filter. -/
theorem TendstoFDDOn.mono_filter {l₁ l₂ : Filter ι} (h : TendstoFDDOn S X l₂ Z μ μ')
    (hl : l₁ ≤ l₂) : TendstoFDDOn S X l₁ Z μ μ' :=
  h.comp_tendsto (tendsto_id'.2 hl)

/-- Continuous state-space mapping theorem for `TendstoFDDOn`: composing with a continuous map
`g : E → F` preserves finite-dimensional distribution convergence on `S`. -/
theorem TendstoFDDOn.comp_continuous {F : Type*}
    [TopologicalSpace F] [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F]
    {g : E → F} (hg : Continuous g) (h : TendstoFDDOn S X l Z μ μ') :
    TendstoFDDOn S (fun i t ω ↦ g (X i t ω)) l (fun t ω' ↦ g (Z t ω')) μ μ' := by
  intro k t ht_mono ht_range
  let G : (Fin k → E) → (Fin k → F) := fun v j ↦ g (v j)
  have hG : Continuous G := continuous_pi fun j ↦ hg.comp (continuous_apply j)
  exact (h k t ht_mono ht_range).continuous_comp hG

/-- Mann–Wald–Rubin almost-everywhere continuous mapping theorem for `TendstoFDDOn` stated via
the marginal limit laws `μ'.map (Z t)`. -/
theorem TendstoFDDOn.comp_of_ae_continuousAt [PseudoMetrizableSpace E] [l.IsCountablyGenerated]
    {F : Type*} [TopologicalSpace F] [SecondCountableTopology F] [PseudoMetrizableSpace F]
    [MeasurableSpace F] [BorelSpace F] {g : E → F} (hg : Measurable g)
    (h : TendstoFDDOn S X l Z μ μ')
    (hcont : ∀ t ∈ S, ∀ᵐ x ∂(μ'.map (Z t)), ContinuousAt g x) :
    TendstoFDDOn S (fun i t ω ↦ g (X i t ω)) l (fun t ω' ↦ g (Z t ω')) μ μ' := by
  intro k t ht_mono ht_range
  have hk := h k t ht_mono ht_range
  let G : (Fin k → E) → (Fin k → F) := fun v j ↦ g (v j)
  have hG_meas : Measurable G := measurable_pi_iff.mpr fun j ↦ hg.comp (measurable_pi_apply j)
  have hG_cont : ∀ᵐ v ∂(μ'.map (fun ω' j ↦ Z (t j) ω')), ContinuousAt G v := by
    have hcoord : ∀ j : Fin k, ∀ᵐ v ∂(μ'.map (fun ω' j ↦ Z (t j) ω')), ContinuousAt g (v j) := by
      intro j
      have hmap_eq : (μ'.map (fun ω' j ↦ Z (t j) ω')).map (fun v : Fin k → E ↦ v j) =
          μ'.map (Z (t j)) :=
        AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply j).aemeasurable
          hk.aemeasurable_limit
      have hj := hcont (t j) (ht_range (mem_range_self j))
      rw [← hmap_eq] at hj
      exact (ae_map_iff (measurable_pi_apply j).aemeasurable
        (IsGδ.setOfPred_continuousAt g).measurableSet).mp hj
    filter_upwards [ae_all_iff.mpr hcoord] with v hv
    exact continuousAt_pi.mpr fun j ↦
      ContinuousAt.comp (f := fun w : Fin k → E ↦ w j) (hv j) (continuous_apply j).continuousAt
  exact hk.comp_of_ae_continuousAt hG_meas hG_cont

/-- Mann–Wald–Rubin almost-everywhere continuous mapping theorem for `TendstoFDDOn` stated
pointwise on the limit sample space `Ω'`. -/
theorem TendstoFDDOn.comp_of_ae_continuousAt_eval
    [PseudoMetrizableSpace E] [l.IsCountablyGenerated]
    {F : Type*} [TopologicalSpace F] [SecondCountableTopology F] [PseudoMetrizableSpace F]
    [MeasurableSpace F] [BorelSpace F] {g : E → F} (hg : Measurable g)
    (h : TendstoFDDOn S X l Z μ μ')
    (hcont : ∀ t ∈ S, ∀ᵐ ω' ∂μ', ContinuousAt g (Z t ω')) :
    TendstoFDDOn S (fun i t ω ↦ g (X i t ω)) l (fun t ω' ↦ g (Z t ω')) μ μ' := by
  refine h.comp_of_ae_continuousAt hg fun t ht ↦ ?_
  have hZt : AEMeasurable (Z t) μ' := h.aemeasurable_limit_eval ht
  exact (ae_map_iff hZt (IsGδ.setOfPred_continuousAt g).measurableSet).mpr (hcont t ht)

/-- Reindexing time along a strictly monotone map `φ : T₀ → T` pulls back `TendstoFDDOn` on `S`
to any subset `S₀` with `φ '' S₀ ⊆ S`. -/
theorem tendstoFDDOn_preimage_strictMono {T₀ : Type*} [LinearOrder T₀]
    (h : TendstoFDDOn S X l Z μ μ') {φ : T₀ → T} (hφ : StrictMono φ)
    {S₀ : Set T₀} (hS : φ '' S₀ ⊆ S) :
    TendstoFDDOn S₀ (fun i t ω ↦ X i (φ t) ω) l (fun t ω' ↦ Z (φ t) ω') μ μ' := by
  intro k t ht_mono ht_range
  refine h k (φ ∘ t) (hφ.comp ht_mono) ?_
  rw [Set.range_comp]
  exact (Set.image_mono ht_range).trans hS

/-- Reindexing time along an arbitrary map `φ : T₀ → T` pulls back `TendstoFDDOn` on `S` to any
subset `S₀` with `φ '' S₀ ⊆ S`. -/
theorem tendstoFDDOn_preimage {T₀ : Type*} [LinearOrder T₀]
    (h : TendstoFDDOn S X l Z μ μ') {φ : T₀ → T}
    {S₀ : Set T₀} (hS : φ '' S₀ ⊆ S) :
    TendstoFDDOn S₀ (fun i t ω ↦ X i (φ t) ω) l (fun t ω' ↦ Z (φ t) ω') μ μ' := by
  intro k t _ ht_range
  refine h.tendstoInDistribution_tuple (φ ∘ t) ?_
  rw [Set.range_comp]
  exact (Set.image_mono ht_range).trans hS

end Functoriality

/-! ### Boundary separation and sanity examples -/

section Separation

/-- Boundary separation between subset and global finite-dimensional convergence: the deterministic
process `X n t _ := if t = 0 then (n : ℝ) else 0` converges in `TendstoFDDOn (Set.Ioi (0 : ℝ))` to
`0` while failing `TendstoFDD` on `ℝ` (at `t = 0`). -/
theorem tendstoFDDOn_Ioi_not_tendstoFDD_univ :
    TendstoFDDOn (Set.Ioi (0 : ℝ))
      (fun (n : ℕ) (t : ℝ) (_ : Unit) ↦ if t = 0 then (n : ℝ) else 0)
      atTop
      (fun (_ : ℝ) (_ : Unit) ↦ (0 : ℝ))
      (fun _ ↦ Measure.dirac ())
      (Measure.dirac ()) ∧
    ¬ TendstoFDD
      (fun (n : ℕ) (t : ℝ) (_ : Unit) ↦ if t = 0 then (n : ℝ) else 0)
      atTop
      (fun (_ : ℝ) (_ : Unit) ↦ (0 : ℝ))
      (fun _ ↦ Measure.dirac ())
      (Measure.dirac ()) := by
  constructor
  · intro k t _ ht_range
    have hEq : (fun (n : ℕ) (_ : Unit) (j : Fin k) ↦ if t j = 0 then (n : ℝ) else 0) =
        fun (_ : ℕ) (_ : Unit) (_ : Fin k) ↦ (0 : ℝ) := by
      funext _ _ j
      have hj_pos : (0 : ℝ) < t j := ht_range (mem_range_self j)
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hj_pos.ne'
    rw [hEq]
    exact tendstoInDistribution_const measurable_const.aemeasurable
  · intro h
    have h0 : TendstoInDistribution (fun (n : ℕ) (_ : Unit) ↦ (n : ℝ)) atTop
        (fun _ : Unit ↦ (0 : ℝ)) (fun _ ↦ Measure.dirac ()) (Measure.dirac ()) := by
      simpa only [↓reduceIte] using h.tendstoInDistribution_eval (Set.mem_univ (0 : ℝ))
    have hopen := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h0.tendsto
      (isOpen_Ioo (a := (-1 : ℝ)) (b := 1))
    simp only [ProbabilityMeasure.coe_mk] at hopen
    have hdirac_zero :
        ((Measure.dirac ()).map (fun _ : Unit ↦ (0 : ℝ))) (Set.Ioo (-1 : ℝ) 1) = 1 := by
      rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_apply' _ measurableSet_Ioo,
        Set.indicator_of_mem (by norm_num), Pi.one_apply]
    have hdirac_nat (n : ℕ) (hn : 1 ≤ n) :
        ((Measure.dirac ()).map (fun _ : Unit ↦ (n : ℝ))) (Set.Ioo (-1 : ℝ) 1) = 0 := by
      have hnot : (n : ℝ) ∉ Set.Ioo (-1 : ℝ) 1 := by
        simp only [Set.mem_Ioo, not_and, not_lt]
        intro _
        exact_mod_cast hn
      rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_apply' _ measurableSet_Ioo,
        Set.indicator_of_notMem hnot]
    rw [hdirac_zero] at hopen
    have hev : ∀ᶠ n : ℕ in atTop,
        ((Measure.dirac ()).map (fun _ : Unit ↦ (n : ℝ))) (Set.Ioo (-1 : ℝ) 1) = 0 :=
      (eventually_ge_atTop 1).mono fun n hn ↦ hdirac_nat n hn
    rw [liminf_congr hev, liminf_const] at hopen
    exact one_ne_zero (le_zero_iff.mp hopen)

-- Non-vacuity examples: deterministic process `X n t := t + 1 / (n + 1)` on `ℝ` and `(0, ∞)`.
example :
    TendstoFDD
        (fun (n : ℕ) (t : ℝ) (_ : Unit) ↦ t + 1 / (n + 1 : ℝ))
        atTop
        (fun (t : ℝ) (_ : Unit) ↦ t)
        (fun _ ↦ Measure.dirac ())
        (Measure.dirac ()) ∧
      TendstoFDDOn (Set.Ioi (0 : ℝ))
        (fun (n : ℕ) (t : ℝ) (_ : Unit) ↦ t + 1 / (n + 1 : ℝ))
        atTop
        (fun (t : ℝ) (_ : Unit) ↦ t)
        (fun _ ↦ Measure.dirac ())
        (Measure.dirac ()) := by
  have h :
      TendstoFDD
        (fun (n : ℕ) (t : ℝ) (_ : Unit) ↦ t + 1 / (n + 1 : ℝ))
        atTop
        (fun (t : ℝ) (_ : Unit) ↦ t)
        (fun _ ↦ Measure.dirac ())
        (Measure.dirac ()) := by
    refine tendstoFDDOn_of_ae_tendsto (fun _ _ _ ↦ measurable_const.aemeasurable)
      (fun _ _ ↦ measurable_const.aemeasurable) fun t _ ↦ .of_forall fun _ ↦ ?_
    simpa only [add_zero] using
      (tendsto_const_nhds (x := t)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact ⟨h, h.mono_set (Set.subset_univ _)⟩

end Separation

end PaperLib.MeasureTheory
