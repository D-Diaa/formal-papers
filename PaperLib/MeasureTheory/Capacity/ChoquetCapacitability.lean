/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.ChoquetCapacity
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Choquet's Capacitability Theorem, Projection Capacities, and Borel Outer Extensions

Develops Choquet's capacitability theorem for general `ℝ≥0∞`-valued Choquet capacities
(`MeasureTheory.IsChoquetCapacity`) under standard Lean axioms, together with projection Choquet
capacities and Borel outer extensions of set functions:

1. **Choquet's Capacitability Theorem for `IsChoquetCapacity`**:
   on any first-countable Hausdorff space `X`, every analytic set `E` contained in a compact set
   `S` satisfies `innerCompactCapacity C E = C E` for every Choquet capacity `C`
   (`IsChoquetCapacity.innerCompactCapacity_eq_of_analyticSet_subset_isCompact`). On `σ`-compact
   first-countable Hausdorff spaces (including compact first-countable Hausdorff spaces and
   `σ`-compact Polish Borel spaces), every analytic set and every Borel measurable set is
   inner-approximable in capacity by compact subsets.
2. **Projection Choquet Capacity** (Choquet 1954, Example 37.2; Dellacherie–Meyer 1978, III.44):
   for Hausdorff spaces `U, V` and an opens-measurable measure `μ` on `U` finite on compact sets,
   `MeasureTheory.projectionChoquetCapacity μ E = μ (Prod.fst '' E)` is a strongly subadditive
   Choquet capacity.
3. **Borel Outer Extension of a Set Function**:
   `MeasureTheory.borelOuterExtension V₀ A = ⨅ (B) (_ : MeasurableSet B) (_ : A ⊆ B), V₀ B`
   agrees with `V₀` on measurable sets, inherits upward continuity on arbitrary subsets from
   upward continuity of `V₀` on measurable sets, and defines a Choquet capacity on Hausdorff
   spaces with measurable opens.
4. **Concrete Positive and Sharpness Witnesses**:
   inner-compact capacity evaluation on the open diagonal of `[0, 1] × [0, 1]`, and a Cantor
   diagonal construction on Baire space `ℕ → ℕ` showing `innerCompactCapacity C Set.univ = 0 < 1 =
   C Set.univ` when `σ`-compactness / compact containment is omitted.

## Main definitions

* `MeasureTheory.projectionChoquetCapacity`: first-coordinate projection capacity
  `E ↦ μ (Prod.fst '' E)` on `U × V`.
* `MeasureTheory.borelOuterExtension`: measurable outer envelope of `V₀ : Set X → ℝ≥0∞`.

## Main results

All declarations live in `namespace MeasureTheory`:

* `AnalyticSet.inter_isClosed`
* `IsChoquetCapacity.innerCompactCapacity_eq_of_analyticSet_subset_isCompact`
* `IsChoquetCapacity.innerCompactCapacity_eq_of_analyticSet_of_sigmaCompact`
* `IsChoquetCapacity.innerCompactCapacity_eq_of_analyticSet_of_compactSpace`
* `IsChoquetCapacity.innerCompactCapacity_eq_of_measurableSet_of_sigmaCompact`
* `IsChoquetCapacity.innerCompactCapacity_eq_of_measurableSet_of_compactSpace`
* `projectionChoquetCapacity_def`, `projectionChoquetCapacity_apply`
* `isStronglySubadditiveCapacity_projectionChoquetCapacity`,
  `isSubadditiveCapacity_projectionChoquetCapacity`
* `isChoquetCapacity_projectionChoquetCapacity`, `isChoquetCapacity_projection`
* `innerCompactCapacity_projectionChoquetCapacity_eq_of_subset_isCompact`,
  `innerCompactCapacity_projectionChoquetCapacity_eq_of_sigmaCompact`
* `borelOuterExtension_def`, `borelOuterExtension_apply`,
  `borelOuterExtension_eq_of_measurableSet`, `borelOuterExtension_iUnion_of_monotone`,
  `isChoquetCapacity_borelOuterExtension`
* `innerCompactCapacity_projectionChoquetCapacity_openDiagonal_unitSquare`,
  `exists_choquetCapacity_nat_nat_innerCompactCapacity_lt`

## References

* Gustave Choquet, *Theory of capacities*, Ann. Inst. Fourier (Grenoble) **5** (1953–1954),
  131–295, doi:10.5802/aif.53.
* Claude Dellacherie and Paul-André Meyer, *Probabilities and Potential*, North-Holland Math.
  Stud. **29**, North-Holland, Amsterdam, 1978, Ch. III, ISBN 0-7204-0701-X.
* Alexander S. Kechris, *Classical Descriptive Set Theory*, Grad. Texts in Math. **156**,
  Springer-Verlag, New York, 1995, doi:10.1007/978-1-4612-4190-4.
* V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin, 2007,
  doi:10.1007/978-3-540-34514-5.
-/

public section
noncomputable section

open Filter Set TopologicalSpace
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### Choquet's Capacitability Theorem for `IsChoquetCapacity` -/

section Capacitability

/-- Intersecting an analytic subset of an arbitrary topological space with a closed set preserves
analyticity. -/
theorem AnalyticSet.inter_isClosed {X : Type*} [TopologicalSpace X] {E F : Set X}
    (hE : AnalyticSet E) (hF : IsClosed F) : AnalyticSet (E ∩ F) := by
  rcases analyticSet_iff_exists_polishSpace_range.mp hE with ⟨β, _, _, g, hg, rfl⟩
  exact image_preimage_eq_range_inter ▸ (hF.preimage hg).analyticSet.image_of_continuous hg

private lemma isCompact_pi_Iic (m : ℕ → ℕ) :
    IsCompact {x : ℕ → ℕ | ∀ i, x i ≤ m i} := by
  have heq : {x : ℕ → ℕ | ∀ i, x i ≤ m i} = Set.univ.pi (fun i ↦ Set.Iic (m i)) := by
    ext x; simp [Pi.le_def]
  exact heq ▸ isCompact_univ_pi fun i ↦ (Set.finite_Iic (m i)).isCompact

private lemma iInter_closure_image_prefix_subset {X : Type*} [TopologicalSpace X] [T2Space X]
    [FirstCountableTopology X] {f : (ℕ → ℕ) → X} (hf : Continuous f) (m : ℕ → ℕ) :
    (⋂ k : ℕ, closure (f '' {x : ℕ → ℕ | ∀ i < k, x i ≤ m i})) ⊆
      f '' {x : ℕ → ℕ | ∀ i, x i ≤ m i} := by
  intro y hy
  obtain ⟨U, hU⟩ := (𝓝 y).exists_antitone_basis
  have hex : ∀ k : ℕ, ∃ x : ℕ → ℕ, (∀ i < k, x i ≤ m i) ∧ f x ∈ U k := fun k ↦ by
    obtain ⟨_, ⟨hxU, x, hx_box, rfl⟩⟩ := mem_closure_iff_nhds.mp (mem_iInter.mp hy k) (U k)
      (hU.toHasBasis.mem_of_mem trivial)
    exact ⟨x, hx_box, hxU⟩
  choose x hx_box hfx_U using hex
  have hfx_tendsto : Tendsto (fun k ↦ f (x k)) atTop (𝓝 y) :=
    hU.toHasBasis.tendsto_right_iff.mpr fun k _ ↦
      eventually_atTop.mpr ⟨k, fun n hkn ↦ hU.antitone hkn (hfx_U n)⟩
  let z : ℕ → (ℕ → ℕ) := fun k i ↦ if i < k then x k i else 0
  have hz_mem : ∀ k : ℕ, z k ∈ {w : ℕ → ℕ | ∀ i, w i ≤ m i} := fun k i ↦ by
    dsimp only [z]; split_ifs with hik; exacts [hx_box k i hik, Nat.zero_le _]
  obtain ⟨z₀, hz₀_mem, ns, hns_mono, hz_tendsto⟩ := (isCompact_pi_Iic m).isSeqCompact hz_mem
  have hx_tendsto : Tendsto (fun j ↦ x (ns j)) atTop (𝓝 z₀) := by
    rw [tendsto_pi_nhds]; intro i
    refine ((tendsto_pi_nhds.mp hz_tendsto) i).congr' ?_
    filter_upwards [eventually_ge_atTop (i + 1)] with j hj
    have hi_lt : i < ns j := lt_of_lt_of_le (Nat.lt_succ_self i) (hj.trans (hns_mono.id_le j))
    simp [z, hi_lt]
  have hy_eq : y = f z₀ := tendsto_nhds_unique (hfx_tendsto.comp hns_mono.tendsto_atTop)
    (hf.continuousAt.tendsto.comp hx_tendsto)
  exact ⟨z₀, hz₀_mem, hy_eq.symm⟩

/-- **Choquet's Capacitability Theorem** on compact subsets: in any first-countable Hausdorff
space `X`, every analytic subset `E` contained in a compact set `S` satisfies
`innerCompactCapacity C E = C E` for every Choquet capacity `C`. -/
theorem IsChoquetCapacity.innerCompactCapacity_eq_of_analyticSet_subset_isCompact
    {X : Type*} [TopologicalSpace X] [T2Space X] [FirstCountableTopology X]
    {C : Set X → ℝ≥0∞} (hC : IsChoquetCapacity C) {E S : Set X}
    (hE : AnalyticSet E) (hS : IsCompact S) (hES : E ⊆ S) :
    innerCompactCapacity C E = C E := by
  refine le_antisymm (innerCompactCapacity_le hC.mono E) ?_
  by_contra! hlt
  obtain ⟨a, ha_gt, ha_lt⟩ := exists_between hlt
  -- Step 1: reduce a nonempty analytic set `E` to a continuous image of Baire space `ℕ → ℕ`.
  rcases analyticSet_iff_exists_polishSpace_range.mp hE with ⟨β, _, _, g, hg, rfl⟩
  rcases isEmpty_or_nonempty β with hβ | hβ
  · rw [range_eq_empty, hC.apply_empty] at ha_lt
    exact not_lt_zero ha_lt
  obtain ⟨π, hπ, hsurj⟩ := PolishSpace.exists_nat_nat_continuous_surjective β
  let f : (ℕ → ℕ) → X := g ∘ π
  have hf : Continuous f := hg.comp hπ
  rw [← hsurj.range_comp g] at ha_gt ha_lt hES
  -- Step 2: inductively choose bounding coordinates `m` preserving `a < C (f '' box k w)`.
  let box : ℕ → (ℕ → ℕ) → Set (ℕ → ℕ) := fun k w ↦ {x : ℕ → ℕ | ∀ i < k, x i ≤ w i}
  have hstep : ∀ (k : ℕ) (w : ℕ → ℕ), a < C (f '' box k w) →
      ∃ n : ℕ, a < C (f '' box (k + 1) (Function.update w k n)) := by
    intro k w hl
    have hmono_n : Monotone (fun n : ℕ ↦ f '' box (k + 1) (Function.update w k n)) := by
      intro n₁ n₂ hn; refine image_mono fun x hx i hi ↦ ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · simpa [Function.update_of_ne hi'.ne] using hx i (Nat.lt_succ_of_lt hi')
      · exact (hx i (Nat.lt_succ_self i)).trans (by simpa using hn)
    have hunion : f '' box k w = ⋃ n : ℕ, f '' box (k + 1) (Function.update w k n) := by
      rw [← image_iUnion]; congr 1; ext x; simp only [box, mem_ofPred_eq, mem_iUnion]
      refine ⟨fun hx ↦ ⟨x k, fun i hi ↦ ?_⟩, fun ⟨n, hn⟩ i hi ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · simpa [Function.update_of_ne hi'.ne] using hx i hi'
        · simp
      · simpa [Function.update_of_ne hi.ne] using hn i (Nat.lt_succ_of_lt hi)
    rwa [hunion, hC.iUnion_of_monotone hmono_n, lt_iSup_iff] at hl
  classical
  let seq : ∀ k : ℕ, {w : ℕ → ℕ // a < C (f '' box k w)} :=
    Nat.rec ⟨fun _ ↦ 0, by simpa [box] using ha_lt⟩ fun k ih ↦
      ⟨Function.update ih.1 k (Classical.choose (hstep k ih.1 ih.2)),
        Classical.choose_spec (hstep k ih.1 ih.2)⟩
  have hseq_eq : ∀ n k, k ≤ n → ∀ i < k, (seq n).1 i = (seq k).1 i := by
    intro n k hk i hi; induction hk with
    | refl => rfl
    | @step r hr ih => exact (Function.update_of_ne (hi.trans_le hr).ne _ _).trans ih
  let m : ℕ → ℕ := fun i ↦ (seq (i + 1)).1 i
  have hbox_eq : ∀ k, box k (seq k).1 = {x : ℕ → ℕ | ∀ i < k, x i ≤ m i} := fun k ↦ by
    ext x; simp only [box, mem_ofPred_eq]
    refine forall₂_congr fun i hi ↦ ?_
    rw [show m i = (seq k).1 i from (hseq_eq k (i + 1) hi i (Nat.lt_succ_self i)).symm]
  -- Step 3: take closures inside compact `S` and apply downward continuity of `C`.
  let K : ℕ → Set X := fun k ↦ closure (f '' {x : ℕ → ℕ | ∀ i < k, x i ≤ m i})
  have hK_anti : Antitone K := fun _ _ hk ↦
    closure_mono (image_mono fun x hx i hi ↦ hx i (hi.trans_le hk))
  have hK_comp : ∀ k, IsCompact (K k) := fun k ↦
    hS.of_isClosed_subset isClosed_closure
      (closure_minimal ((image_subset_range f _).trans hES) hS.isClosed)
  have ha_le_inter : a ≤ C (⋂ k, K k) := by
    rw [hC.iInter_of_antitone_isCompact hK_anti hK_comp]
    exact le_iInf fun k ↦ ((hbox_eq k ▸ (seq k).2).le).trans (hC.mono subset_closure)
  -- Step 4: show `⋂ k, K k` is contained in the compact image `f '' {x | ∀ i, x i ≤ m i}`.
  let L : Set (ℕ → ℕ) := {x : ℕ → ℕ | ∀ i, x i ≤ m i}
  exact not_le_of_gt ha_gt
    ((ha_le_inter.trans (hC.mono (iInter_closure_image_prefix_subset hf m))).trans
      (le_innerCompactCapacity (image_subset_range f L) ((isCompact_pi_Iic m).image hf)))

/-- **Choquet's Capacitability Theorem** on `σ`-compact first-countable Hausdorff spaces: every
analytic set `E` satisfies `innerCompactCapacity C E = C E` for every Choquet capacity `C`. -/
theorem IsChoquetCapacity.innerCompactCapacity_eq_of_analyticSet_of_sigmaCompact
    {X : Type*} [TopologicalSpace X] [T2Space X] [FirstCountableTopology X] [SigmaCompactSpace X]
    {C : Set X → ℝ≥0∞} (hC : IsChoquetCapacity C) {E : Set X} (hE : AnalyticSet E) :
    innerCompactCapacity C E = C E := by
  refine le_antisymm (innerCompactCapacity_le hC.mono E) ?_
  let S : ℕ → Set X := fun n ↦ ⋃ i ∈ Finset.range (n + 1), compactCovering X i
  have hS_comp : ∀ n, IsCompact (S n) := fun _ ↦
    Finset.isCompact_biUnion _ fun i _ ↦ isCompact_compactCovering X i
  have hS_mono : Monotone S := fun _ _ hmn ↦
    biUnion_subset_biUnion_left (Finset.range_mono (Nat.add_le_add_right hmn 1))
  have hES_union : (⋃ n, E ∩ S n) = E := by
    ext x; simp only [S, mem_iUnion, mem_inter_iff, Finset.mem_range]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp ((iUnion_compactCovering X).symm ▸ mem_univ x)
    exact ⟨i, hx, i, Nat.lt_succ_self i, hi⟩
  calc C E = C (⋃ n, E ∩ S n) := by rw [hES_union]
    _ = ⨆ n, C (E ∩ S n) :=
        hC.iUnion_of_monotone fun _ _ hmn ↦ inter_subset_inter_right E (hS_mono hmn)
    _ = ⨆ n, innerCompactCapacity C (E ∩ S n) := iSup_congr fun n ↦
        (hC.innerCompactCapacity_eq_of_analyticSet_subset_isCompact
          (hE.inter_isClosed (hS_comp n).isClosed) (hS_comp n) inter_subset_right).symm
    _ ≤ innerCompactCapacity C E := iSup_le fun _ ↦ innerCompactCapacity_mono inter_subset_left

/-- On a compact first-countable Hausdorff space, every analytic set `E` satisfies
`innerCompactCapacity C E = C E` for every Choquet capacity `C`. -/
theorem IsChoquetCapacity.innerCompactCapacity_eq_of_analyticSet_of_compactSpace
    {X : Type*} [TopologicalSpace X] [T2Space X] [FirstCountableTopology X] [CompactSpace X]
    {C : Set X → ℝ≥0∞} (hC : IsChoquetCapacity C) {E : Set X} (hE : AnalyticSet E) :
    innerCompactCapacity C E = C E :=
  hC.innerCompactCapacity_eq_of_analyticSet_subset_isCompact hE isCompact_univ (subset_univ E)

/-- On a `σ`-compact Polish Borel space, every Borel measurable set `E` satisfies
`innerCompactCapacity C E = C E` for every Choquet capacity `C`. -/
theorem IsChoquetCapacity.innerCompactCapacity_eq_of_measurableSet_of_sigmaCompact
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {C : Set X → ℝ≥0∞} (hC : IsChoquetCapacity C)
    {E : Set X} (hE : MeasurableSet E) :
    innerCompactCapacity C E = C E :=
  hC.innerCompactCapacity_eq_of_analyticSet_of_sigmaCompact hE.analyticSet

/-- On a compact Polish Borel space, every Borel measurable set `E` satisfies
`innerCompactCapacity C E = C E` for every Choquet capacity `C`. -/
theorem IsChoquetCapacity.innerCompactCapacity_eq_of_measurableSet_of_compactSpace
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {C : Set X → ℝ≥0∞} (hC : IsChoquetCapacity C)
    {E : Set X} (hE : MeasurableSet E) :
    innerCompactCapacity C E = C E :=
  hC.innerCompactCapacity_eq_of_analyticSet_of_compactSpace hE.analyticSet

end Capacitability

/-! ### Projection Choquet Capacity -/

section ProjectionCapacity

/-- Choquet's projection capacity `E ↦ μ (Prod.fst '' E)` on `U × V` induced by a measure `μ` on
`U` (evaluated via `μ`'s canonical regular outer measure on `Prod.fst '' E`). -/
@[expose] def projectionChoquetCapacity {U V : Type*} [MeasurableSpace U] (μ : Measure U)
    (E : Set (U × V)) : ℝ≥0∞ :=
  μ (Prod.fst '' E)

/-- Unapplied definitional equation for `projectionChoquetCapacity`. -/
theorem projectionChoquetCapacity_def {U V : Type*} [MeasurableSpace U] (μ : Measure U) :
    projectionChoquetCapacity (V := V) μ = fun E ↦ μ (Prod.fst '' E) := rfl

/-- Pointwise evaluation of `projectionChoquetCapacity`. -/
@[simp, grind =]
theorem projectionChoquetCapacity_apply {U V : Type*} [MeasurableSpace U] (μ : Measure U)
    (E : Set (U × V)) :
    projectionChoquetCapacity μ E = μ (Prod.fst '' E) := rfl

/-- Evaluating `projectionChoquetCapacity μ` on the empty set yields `0`. -/
theorem projectionChoquetCapacity_empty {U V : Type*} [MeasurableSpace U] (μ : Measure U) :
    projectionChoquetCapacity μ (∅ : Set (U × V)) = 0 := by simp

/-- Monotonicity of `projectionChoquetCapacity μ` with respect to set inclusion. -/
@[gcongr]
theorem projectionChoquetCapacity_mono {U V : Type*} [MeasurableSpace U] (μ : Measure U)
    {A B : Set (U × V)} (hAB : A ⊆ B) :
    projectionChoquetCapacity μ A ≤ projectionChoquetCapacity μ B :=
  measure_mono (image_mono hAB)

/-- For any measure `μ` on `U`, `projectionChoquetCapacity μ` is strongly subadditive
(two-alternating) on `Set (U × V)`. -/
theorem isStronglySubadditiveCapacity_projectionChoquetCapacity {U V : Type*} [MeasurableSpace U]
    (μ : Measure U) :
    IsStronglySubadditiveCapacity (projectionChoquetCapacity (V := V) μ) := fun A B ↦ by
  simp only [projectionChoquetCapacity_apply, image_union]
  calc μ (Prod.fst '' A ∪ Prod.fst '' B) + μ (Prod.fst '' (A ∩ B))
      ≤ μ (Prod.fst '' A ∪ Prod.fst '' B) + μ (Prod.fst '' A ∩ Prod.fst '' B) :=
        add_le_add le_rfl (measure_mono (image_inter_subset Prod.fst A B))
    _ ≤ μ (toMeasurable μ (Prod.fst '' A) ∪ toMeasurable μ (Prod.fst '' B)) +
          μ (toMeasurable μ (Prod.fst '' A) ∩ toMeasurable μ (Prod.fst '' B)) :=
        add_le_add
          (measure_mono (union_subset_union (subset_toMeasurable μ _) (subset_toMeasurable μ _)))
          (measure_mono (inter_subset_inter (subset_toMeasurable μ _) (subset_toMeasurable μ _)))
    _ = μ (Prod.fst '' A) + μ (Prod.fst '' B) :=
        (measure_union_add_inter _ (measurableSet_toMeasurable μ _)).trans
          (by rw [measure_toMeasurable, measure_toMeasurable])

/-- For any measure `μ` on `U`, `projectionChoquetCapacity μ` is binary subadditive. -/
theorem isSubadditiveCapacity_projectionChoquetCapacity {U V : Type*} [MeasurableSpace U]
    (μ : Measure U) :
    IsSubadditiveCapacity (projectionChoquetCapacity (V := V) μ) :=
  (isStronglySubadditiveCapacity_projectionChoquetCapacity μ).isSubadditiveCapacity

private lemma fst_image_iInter_of_antitone_isCompact {U V : Type*} [TopologicalSpace U]
    [T2Space U] [TopologicalSpace V] [T2Space V] {K : ℕ → Set (U × V)} (hK : Antitone K)
    (hK_comp : ∀ k, IsCompact (K k)) :
    Prod.fst '' (⋂ k, K k) = ⋂ k, Prod.fst '' (K k) := by
  refine Subset.antisymm (image_iInter_subset K Prod.fst) ?_
  intro u hu
  let F : ℕ → Set V := fun k ↦ Prod.mk u ⁻¹' K k
  have hF_anti : ∀ k, F (k + 1) ⊆ F k := fun k ↦ preimage_mono (hK (Nat.le_succ k))
  have hF_ne : ∀ k, (F k).Nonempty := fun k ↦ by
    obtain ⟨⟨_, v⟩, hmem, rfl⟩ := mem_iInter.mp hu k
    exact ⟨v, hmem⟩
  have hF_closed : ∀ k, IsClosed (F k) := fun k ↦
    (hK_comp k).isClosed.preimage (continuous_const.prodMk continuous_id)
  have hF0_eq : F 0 = Prod.snd '' (K 0 ∩ Prod.fst ⁻¹' {u}) := by
    ext v
    simp only [F, mem_preimage, mem_image, mem_inter_iff, mem_singleton_iff, Prod.exists]
    exact ⟨fun hv ↦ ⟨u, v, ⟨hv, rfl⟩, rfl⟩, fun ⟨_, _, ⟨hK0, rfl⟩, rfl⟩ ↦ hK0⟩
  have hF0_comp : IsCompact (F 0) := hF0_eq ▸
    ((hK_comp 0).inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    hF_anti hF_ne hF0_comp hF_closed
  exact ⟨(u, v), mem_iInter.mpr fun k ↦ mem_iInter.mp hv k, rfl⟩

/-- For Hausdorff spaces `U` and `V` and an opens-measurable measure `μ` on `U` finite on compact
sets, `projectionChoquetCapacity μ` is a Choquet capacity on `U × V`. -/
theorem isChoquetCapacity_projectionChoquetCapacity {U V : Type*} [TopologicalSpace U] [T2Space U]
    [MeasurableSpace U] [OpensMeasurableSpace U] [TopologicalSpace V] [T2Space V]
    (μ : Measure U) [IsFiniteMeasureOnCompacts μ] :
    IsChoquetCapacity (projectionChoquetCapacity (V := V) μ) := by
  refine ⟨projectionChoquetCapacity_empty μ, fun _ _ h ↦ projectionChoquetCapacity_mono μ h,
    fun A hA ↦ ?_, fun K hK hK_comp ↦ ?_⟩
  · simp only [projectionChoquetCapacity_apply, image_iUnion]
    have hproj_mono : Monotone (fun k ↦ Prod.fst '' A k) := fun _ _ h ↦ image_mono (hA h)
    exact hproj_mono.measure_iUnion
  · simp only [projectionChoquetCapacity_apply]
    rw [fst_image_iInter_of_antitone_isCompact hK hK_comp]
    have hproj_anti : Antitone (fun k ↦ Prod.fst '' K k) := fun _ _ h ↦ image_mono (hK h)
    exact hproj_anti.measure_iInter
      (fun k ↦ ((hK_comp k).image continuous_fst).isClosed.nullMeasurableSet)
      ⟨0, ((hK_comp 0).image continuous_fst).measure_lt_top.ne⟩

/-- Functional form of `isChoquetCapacity_projectionChoquetCapacity`: `fun E : Set (U × V) ↦
μ (Prod.fst '' E)` is a Choquet capacity whenever `U, V` are Hausdorff and `μ` is opens-measurable
and finite on compact sets. -/
theorem isChoquetCapacity_projection {U V : Type*} [TopologicalSpace U] [T2Space U]
    [MeasurableSpace U] [OpensMeasurableSpace U] [TopologicalSpace V] [T2Space V]
    (μ : Measure U) [IsFiniteMeasureOnCompacts μ] :
    IsChoquetCapacity (fun E : Set (U × V) ↦ μ (Prod.fst '' E)) :=
  projectionChoquetCapacity_def (V := V) μ ▸ isChoquetCapacity_projectionChoquetCapacity μ

/-- Inner compact approximation of `projectionChoquetCapacity μ E` for an analytic set `E`
contained in a compact subset `S ⊆ U × V`. -/
theorem innerCompactCapacity_projectionChoquetCapacity_eq_of_subset_isCompact
    {U V : Type*} [TopologicalSpace U] [T2Space U] [FirstCountableTopology U]
    [MeasurableSpace U] [OpensMeasurableSpace U]
    [TopologicalSpace V] [T2Space V] [FirstCountableTopology V]
    (μ : Measure U) [IsFiniteMeasureOnCompacts μ] {E S : Set (U × V)}
    (hE : AnalyticSet E) (hS : IsCompact S) (hES : E ⊆ S) :
    innerCompactCapacity (projectionChoquetCapacity μ) E = μ (Prod.fst '' E) :=
  (isChoquetCapacity_projectionChoquetCapacity (V := V) μ)
    |>.innerCompactCapacity_eq_of_analyticSet_subset_isCompact hE hS hES

/-- Inner compact approximation of `projectionChoquetCapacity μ E` for any analytic subset
`E ⊆ U × V` when `U` and `V` are `σ`-compact first-countable Hausdorff spaces. -/
theorem innerCompactCapacity_projectionChoquetCapacity_eq_of_sigmaCompact
    {U V : Type*} [TopologicalSpace U] [T2Space U] [FirstCountableTopology U] [SigmaCompactSpace U]
    [MeasurableSpace U] [OpensMeasurableSpace U]
    [TopologicalSpace V] [T2Space V] [FirstCountableTopology V] [SigmaCompactSpace V]
    (μ : Measure U) [IsFiniteMeasureOnCompacts μ] {E : Set (U × V)} (hE : AnalyticSet E) :
    innerCompactCapacity (projectionChoquetCapacity μ) E = μ (Prod.fst '' E) :=
  (isChoquetCapacity_projectionChoquetCapacity (V := V) μ)
    |>.innerCompactCapacity_eq_of_analyticSet_of_sigmaCompact hE

end ProjectionCapacity

/-! ### Borel Outer Extension of a Set Function -/

section BorelOuterExtension

/-- Measurable (Borel) outer envelope `V^*(A) = ⨅ (B) (_ : MeasurableSet B) (_ : A ⊆ B), V₀ B` of
a set function `V₀ : Set X → ℝ≥0∞`. -/
@[expose] def borelOuterExtension {X : Type*} [MeasurableSpace X] (V₀ : Set X → ℝ≥0∞)
    (A : Set X) : ℝ≥0∞ :=
  ⨅ (B : Set X) (_ : MeasurableSet B) (_ : A ⊆ B), V₀ B

/-- Unapplied definitional equation for `borelOuterExtension`. -/
theorem borelOuterExtension_def {X : Type*} [MeasurableSpace X] (V₀ : Set X → ℝ≥0∞) :
    borelOuterExtension V₀ = fun A ↦ ⨅ (B : Set X) (_ : MeasurableSet B) (_ : A ⊆ B), V₀ B := rfl

/-- Pointwise evaluation of `borelOuterExtension`. -/
@[grind =]
theorem borelOuterExtension_apply {X : Type*} [MeasurableSpace X] (V₀ : Set X → ℝ≥0∞)
    (A : Set X) :
    borelOuterExtension V₀ A = ⨅ (B : Set X) (_ : MeasurableSet B) (_ : A ⊆ B), V₀ B := rfl

/-- Any measurable superset `B ⊇ A` bounds `borelOuterExtension V₀ A` above by `V₀ B`. -/
theorem borelOuterExtension_le {X : Type*} [MeasurableSpace X] {V₀ : Set X → ℝ≥0∞}
    {A B : Set X} (hB : MeasurableSet B) (hAB : A ⊆ B) :
    borelOuterExtension V₀ A ≤ V₀ B := by
  rw [borelOuterExtension_apply]
  exact iInf₂_le_of_le B hB (iInf_le _ hAB)

/-- Lower-bound characterization of `borelOuterExtension V₀ A` over measurable supersets. -/
theorem le_borelOuterExtension_iff {X : Type*} [MeasurableSpace X] {V₀ : Set X → ℝ≥0∞}
    {A : Set X} {c : ℝ≥0∞} :
    c ≤ borelOuterExtension V₀ A ↔
      ∀ B : Set X, MeasurableSet B → A ⊆ B → c ≤ V₀ B := by
  simp [borelOuterExtension_apply]

/-- `borelOuterExtension V₀` is monotone under set inclusion for every set function `V₀`. -/
@[gcongr]
theorem borelOuterExtension_mono {X : Type*} [MeasurableSpace X] (V₀ : Set X → ℝ≥0∞)
    {A₁ A₂ : Set X} (hA : A₁ ⊆ A₂) :
    borelOuterExtension V₀ A₁ ≤ borelOuterExtension V₀ A₂ :=
  le_borelOuterExtension_iff.mpr fun _ hB hA₂B ↦ borelOuterExtension_le hB (hA.trans hA₂B)

/-- When `V₀` is monotone on measurable sets, `borelOuterExtension V₀` agrees with `V₀` on every
measurable set `A`. -/
theorem borelOuterExtension_eq_of_measurableSet {X : Type*} [MeasurableSpace X]
    {V₀ : Set X → ℝ≥0∞}
    (hmono : ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → V₀ A ≤ V₀ B)
    {A : Set X} (hA : MeasurableSet A) :
    borelOuterExtension V₀ A = V₀ A :=
  le_antisymm (borelOuterExtension_le hA Subset.rfl)
    (le_borelOuterExtension_iff.mpr fun _ hB hAB ↦ hmono hA hB hAB)

/-- If `V₀ ∅ = 0`, then `borelOuterExtension V₀ ∅ = 0`. -/
@[simp]
theorem borelOuterExtension_empty {X : Type*} [MeasurableSpace X] {V₀ : Set X → ℝ≥0∞}
    (h0 : V₀ ∅ = 0) :
    borelOuterExtension V₀ (∅ : Set X) = 0 :=
  nonpos_iff_eq_zero.mp ((borelOuterExtension_le MeasurableSet.empty Subset.rfl).trans_eq h0)

/-- Upward sequential continuity of `borelOuterExtension V₀` along arbitrary monotone sequences of
subsets whenever `V₀` is monotone and upward-continuous on measurable sets. -/
theorem borelOuterExtension_iUnion_of_monotone {X : Type*} [MeasurableSpace X]
    {V₀ : Set X → ℝ≥0∞}
    (hmono : ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → V₀ A ≤ V₀ B)
    (hup : ∀ C : ℕ → Set X,
      (∀ k, MeasurableSet (C k)) → Monotone C → V₀ (⋃ k, C k) = ⨆ k, V₀ (C k))
    {A : ℕ → Set X} (hA : Monotone A) :
    borelOuterExtension V₀ (⋃ k, A k) = ⨆ k, borelOuterExtension V₀ (A k) := by
  refine le_antisymm ?_ (iSup_le fun k ↦ borelOuterExtension_mono V₀ (subset_iUnion A k))
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
  have hex : ∀ n : ℕ, ∃ B : Set X, MeasurableSet B ∧ A n ⊆ B ∧
      V₀ B < (⨆ k, borelOuterExtension V₀ (A k)) + ε := fun n ↦ by
    have hlt : borelOuterExtension V₀ (A n) < (⨆ k, borelOuterExtension V₀ (A k)) + ε :=
      (le_iSup (fun k ↦ borelOuterExtension V₀ (A k)) n).trans_lt
        (ENNReal.lt_add_right htop.ne (ENNReal.coe_ne_zero.mpr hε.ne'))
    simpa only [borelOuterExtension_apply, iInf_lt_iff, exists_prop] using hlt
  choose B hB_meas hAB hVB using hex
  let C : ℕ → Set X := fun n ↦ ⋂ m ≥ n, B m
  have hC_meas : ∀ n, MeasurableSet (C n) := fun _ ↦
    MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ hB_meas m
  have hC_mono : Monotone C := fun _ _ hn _ hx ↦
    mem_iInter₂.mpr fun m hm ↦ mem_iInter₂.mp hx m (hn.trans hm)
  have hAC : ∀ n, A n ⊆ C n := fun _ _ hx ↦
    mem_iInter₂.mpr fun m hm ↦ hAB m (hA hm hx)
  calc borelOuterExtension V₀ (⋃ n, A n)
      ≤ V₀ (⋃ n, C n) := borelOuterExtension_le (MeasurableSet.iUnion hC_meas) (iUnion_mono hAC)
    _ = ⨆ n, V₀ (C n) := hup C hC_meas hC_mono
    _ ≤ ⨆ n, V₀ (B n) := iSup_mono fun n ↦
        hmono (hC_meas n) (hB_meas n) (fun _ hx ↦ mem_iInter₂.mp hx n le_rfl)
    _ ≤ (⨆ k, borelOuterExtension V₀ (A k)) + ε := iSup_le fun n ↦ (hVB n).le

/-- On any Hausdorff space with measurable open sets, `borelOuterExtension V₀` is a Choquet
capacity whenever `V₀ ∅ = 0`, `V₀` is monotone and upward-continuous on measurable sets, and `V₀`
is downward-continuous along decreasing sequences of compact sets. -/
theorem isChoquetCapacity_borelOuterExtension {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {V₀ : Set X → ℝ≥0∞}
    (h0 : V₀ ∅ = 0)
    (hmono : ∀ ⦃A B : Set X⦄, MeasurableSet A → MeasurableSet B → A ⊆ B → V₀ A ≤ V₀ B)
    (hup : ∀ A : ℕ → Set X,
      (∀ k, MeasurableSet (A k)) → Monotone A → V₀ (⋃ k, A k) = ⨆ k, V₀ (A k))
    (hdown : ∀ K : ℕ → Set X,
      Antitone K → (∀ k, IsCompact (K k)) → V₀ (⋂ k, K k) = ⨅ k, V₀ (K k)) :
    IsChoquetCapacity (borelOuterExtension V₀) := by
  refine ⟨borelOuterExtension_empty h0, fun _ _ h ↦ borelOuterExtension_mono V₀ h,
    fun _ hA ↦ borelOuterExtension_iUnion_of_monotone hmono hup hA, fun K hK hK_comp ↦ ?_⟩
  have hK_meas : ∀ k, MeasurableSet (K k) := fun k ↦ (hK_comp k).isClosed.measurableSet
  rw [borelOuterExtension_eq_of_measurableSet hmono (MeasurableSet.iInter hK_meas),
    hdown K hK hK_comp]
  exact iInf_congr fun k ↦ (borelOuterExtension_eq_of_measurableSet hmono (hK_meas k)).symm

end BorelOuterExtension

/-! ### Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive witness: on `ℝ × ℝ`, the open diagonal `{(x, x) | x ∈ (0, 1)}` inside the compact
unit square `[0, 1] × [0, 1]` is analytic, not compact, and satisfies
`innerCompactCapacity (projectionChoquetCapacity volume) Δ = 1`. -/
theorem innerCompactCapacity_projectionChoquetCapacity_openDiagonal_unitSquare :
    let Δ : Set (ℝ × ℝ) := (fun x : ℝ ↦ (x, x)) '' Set.Ioo (0 : ℝ) 1
    AnalyticSet Δ ∧ ¬ IsCompact Δ ∧
      innerCompactCapacity (projectionChoquetCapacity (V := ℝ) volume) Δ = 1 := by
  intro Δ
  have hΔ_analytic : AnalyticSet Δ :=
    isOpen_Ioo.analyticSet_image (continuous_id.prodMk continuous_id)
  have hfst_Δ : Prod.fst '' Δ = Set.Ioo (0 : ℝ) 1 := by ext x; simp [Δ]
  have hΔ_not_comp : ¬ IsCompact Δ := fun hcomp ↦ by
    have hIoo_comp : IsCompact (Set.Ioo (0 : ℝ) 1) := hfst_Δ ▸ hcomp.image continuous_fst
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [← hIoo_comp.isClosed.closure_eq, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact ⟨le_rfl, zero_le_one⟩
    exact lt_irrefl (0 : ℝ) h0_mem.1
  have hS_comp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hΔ_sub : Δ ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hx⟩
  have hcap : innerCompactCapacity (projectionChoquetCapacity (V := ℝ) volume) Δ = 1 := by
    rw [innerCompactCapacity_projectionChoquetCapacity_eq_of_subset_isCompact volume
      hΔ_analytic hS_comp hΔ_sub, hfst_Δ, Real.volume_Ioo]
    norm_num
  exact ⟨hΔ_analytic, hΔ_not_comp, hcap⟩

private def isContainedInSigmaCompact (A : Set (ℕ → ℕ)) : Prop :=
  ∃ K : ℕ → Set (ℕ → ℕ), (∀ n, IsCompact (K n)) ∧ A ⊆ ⋃ n, K n

private lemma not_isContainedInSigmaCompact_univ :
    ¬ isContainedInSigmaCompact (Set.univ : Set (ℕ → ℕ)) := by
  rintro ⟨K, hK_comp, huniv⟩
  have hbdd : ∀ n : ℕ, ∃ M : ℕ, ∀ x ∈ K n, x n ≤ M := fun n ↦ by
    have hfin : ((fun x : ℕ → ℕ ↦ x n) '' K n).Finite :=
      ((hK_comp n).image (continuous_apply n)).finite_of_discrete
    exact ⟨hfin.toFinset.sup id, fun x hx ↦
      Finset.le_sup (f := id) (hfin.mem_toFinset.mpr ⟨x, hx, rfl⟩)⟩
  choose M hM using hbdd
  let x₀ : ℕ → ℕ := fun n ↦ M n + 1
  obtain ⟨n, hn⟩ := mem_iUnion.mp (huniv (mem_univ x₀))
  exact Nat.not_succ_le_self (M n) (hM n x₀ hn)

/-- Sharpness witness on Baire space `ℕ → ℕ` (a Polish space that is not `σ`-compact): there exists
a Choquet capacity `C` on `ℕ → ℕ` such that `innerCompactCapacity C Set.univ = 0` while
`C Set.univ = 1`, showing that compact containment or `σ`-compactness in Choquet's capacitability
theorem for `IsChoquetCapacity` cannot be omitted. -/
theorem exists_choquetCapacity_nat_nat_innerCompactCapacity_lt :
    ∃ C : Set (ℕ → ℕ) → ℝ≥0∞,
      IsChoquetCapacity C ∧ AnalyticSet (Set.univ : Set (ℕ → ℕ)) ∧
        innerCompactCapacity C Set.univ = 0 ∧ C Set.univ = 1 := by
  classical
  let C : Set (ℕ → ℕ) → ℝ≥0∞ := fun A ↦ if isContainedInSigmaCompact A then 0 else 1
  have hC_zero {A : Set (ℕ → ℕ)} (hA : isContainedInSigmaCompact A) : C A = 0 := by simp [C, hA]
  have hC_one {A : Set (ℕ → ℕ)} (hA : ¬ isContainedInSigmaCompact A) : C A = 1 := by simp [C, hA]
  have hsigma_comp {K : Set (ℕ → ℕ)} (hK : IsCompact K) : isContainedInSigmaCompact K :=
    ⟨fun _ ↦ K, fun _ ↦ hK, subset_iUnion (fun _ : ℕ ↦ K) 0⟩
  have hC : IsChoquetCapacity C := by
    refine ⟨hC_zero (hsigma_comp isCompact_empty), fun A B hAB ↦ ?_,
      fun A _ ↦ ?_, fun K _ hK_comp ↦ ?_⟩
    · by_cases hB : isContainedInSigmaCompact B
      · rcases hB with ⟨L, hL, hBL⟩
        rw [hC_zero ⟨L, hL, hAB.trans hBL⟩, hC_zero ⟨L, hL, hBL⟩]
      · rw [hC_one hB]
        by_cases hA : isContainedInSigmaCompact A <;> simp [C, hA]
    · by_cases hall : ∀ k, isContainedInSigmaCompact (A k)
      · choose L hL_comp hAL using fun k ↦ hall k
        obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × ℕ)
        have hunion : isContainedInSigmaCompact (⋃ k, A k) := by
          refine ⟨fun m ↦ L (e m).1 (e m).2, fun m ↦ hL_comp (e m).1 (e m).2, ?_⟩
          intro x hx
          obtain ⟨k, hxk⟩ := mem_iUnion.mp hx
          obtain ⟨j, hxj⟩ := mem_iUnion.mp (hAL k hxk)
          obtain ⟨m, hm⟩ := he (k, j)
          exact mem_iUnion.mpr ⟨m, by simpa [hm] using hxj⟩
        rw [hC_zero hunion]
        simp [hC_zero (hall _)]
      · push Not at hall
        obtain ⟨k₀, hk₀⟩ := hall
        have hunion_not : ¬ isContainedInSigmaCompact (⋃ k, A k) := fun ⟨L, hL, hUL⟩ ↦
          hk₀ ⟨L, hL, (subset_iUnion A k₀).trans hUL⟩
        rw [hC_one hunion_not]
        refine le_antisymm ?_
          (iSup_le fun k ↦ by by_cases hk : isContainedInSigmaCompact (A k) <;> simp [C, hk])
        exact le_iSup_of_le k₀ (by rw [hC_one hk₀])
    · have hinter_comp : IsCompact (⋂ k, K k) :=
        (hK_comp 0).of_isClosed_subset (isClosed_iInter fun k ↦ (hK_comp k).isClosed)
          (iInter_subset K 0)
      rw [hC_zero (hsigma_comp hinter_comp)]
      simp [hC_zero (hsigma_comp (hK_comp _))]
  have huniv_analytic : AnalyticSet (Set.univ : Set (ℕ → ℕ)) := isClosed_univ.analyticSet
  have hinner : innerCompactCapacity C Set.univ = 0 :=
    nonpos_iff_eq_zero.mp (innerCompactCapacity_le_iff.mpr fun K _ hK ↦
      (hC_zero (hsigma_comp hK)).le)
  exact ⟨C, hC, huniv_analytic, hinner, hC_one not_isContainedInSigmaCompact_univ⟩

end Witnesses

end MeasureTheory
