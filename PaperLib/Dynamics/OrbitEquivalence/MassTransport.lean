module

public import PaperLib.Dynamics.Ergodic.RokhlinAlpern.Basic
public import PaperLib.Dynamics.OrbitEquivalence.BorelEquivalence
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Logic.ReverseMathematics.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.MeasurableSpace.CountablyGenerated

/-!
# Mass Transport Principle and Turbo-Rokhlin Coloring

This module develops, under standard Lean axioms, two core tools of measured countable Borel
equivalence relations and measured graphings:
1. **Mass Transport Principle**: expected outgoing equals incoming transport in `ℝ≥0∞`, `ℝ`, and
   `Finset.sum` (finite-class) forms for covered measure-preserving equivalence relations,
   partial-bijection graphings (`Setoid.ofPartialBorelFamily`), restricted group-action graphings
   (`Setoid.graphingRel`), and countable measure-preserving group actions (`MulAction.orbitRel`).
2. **Turbo-Rokhlin Coloring**: for any finite family of measure-preserving partial Borel bijections
   on a countably separated finite measure space `(X, ν)` and any `δ > 0`, a finite measurable
   partition `X = B ⊔ ⨆ j : Fin N, A j` with `ν B < δ` and
   `A j ∩ φ_i '' (A j ∩ (φ_i).source) = {x ∈ A j ∩ (φ_i).source | φ_i x = x}`, plus the
   group-action specialization to finite `S' : Finset G` on a finite-measure subset `X₀ ⊆ X`.

## Main declarations

- `Setoid.PartialBorelEquiv.IsMeasurePreserving`, `Setoid.isMeasurePreserving_of_countable_cover`,
  `Setoid.isCountableBorel_of_countable_cover`, `Setoid.lintegral_tsum_massTransport`,
  `Setoid.integral_tsum_massTransport`, `Setoid.integral_sum_massTransport_of_finite`.
- `Setoid.ofPartialBorelFamily`, `Setoid.exists_countable_cover_ofPartialBorelFamily`,
  `Setoid.lintegral_tsum_massTransport_ofPartialBorelFamily`,
  `Setoid.integral_tsum_massTransport_ofPartialBorelFamily`.
- `Setoid.PartialBorelEquiv.ofSMulRestrict`, `Setoid.graphingRel`,
  `Setoid.lintegral_tsum_massTransport_graphingRel`,
  `Setoid.integral_tsum_massTransport_graphingRel`, `Setoid.integral_sum_massTransport_graphingRel`,
  `Setoid.lintegral_tsum_massTransport_orbitRel`, `Setoid.integral_tsum_massTransport_orbitRel`.
- `Setoid.PartialBorelEquiv.inter_image_eq_fixed_iff`,
  `Setoid.exists_partition_turboRokhlin_single`, `Setoid.exists_partition_turboRokhlin`,
  `Setoid.exists_partition_smul_turboRokhlin`.

## Source correspondence

* D. Aldous and R. Lyons, *Processes on unimodular random networks*, Electron. J. Probab. 12
  (2007), 1454–1508; A. S. Kechris and B. D. Miller, *Topics in Orbit Equivalence*, Lecture Notes
  in Math. 1852, Springer, 2004.
-/

@[expose] public section

open Function MeasureTheory Set
open scoped ENNReal

namespace Setoid

private lemma measurable_indicator_of_subtype {X α : Type*} [MeasurableSpace X]
    [MeasurableSpace α] [Zero α] {s : Set X} (hs : MeasurableSet s) {f : X → α}
    (hf : Measurable (fun x : s ↦ f x.1)) : Measurable (s.indicator f) := by
  classical
  intro U hU
  have heq : s.indicator f ⁻¹' U =
      (Subtype.val '' ((fun x : s ↦ f x.1) ⁻¹' U)) ∪ (if (0 : α) ∈ U then sᶜ else ∅) := by
    ext x; by_cases hx : x ∈ s
    · simp only [mem_preimage, indicator_of_mem hx, mem_union, mem_image, Subtype.exists,
        exists_and_right, exists_eq_right, hx]; split_ifs <;> simp [hx]
    · simp only [mem_preimage, indicator_of_notMem hx, mem_union, mem_image, Subtype.exists,
        exists_and_right, exists_eq_right, hx]; split_ifs with h0 <;> simp [hx, h0]
  rw [heq]; refine ((MeasurableEmbedding.subtype_coe hs).measurableSet_image.2 (hf hU)).union ?_
  by_cases h0 : (0 : α) ∈ U
  · simpa [h0] using hs.compl
  · simp [h0]

private lemma PartialBorelEquiv.measurable_on_subset_source {X : Type*} [MeasurableSpace X]
    {E : Setoid X} (θ : PartialBorelEquiv E) {D : Set X} (hD : D ⊆ θ.source) :
    Measurable (fun x : D ↦ θ x.1) :=
  θ.measurable_toFun.comp (f := fun x : D ↦ (⟨x.1, hD x.2⟩ : θ.source))
    (Measurable.subtype_mk measurable_subtype_coe)

private lemma PartialBorelEquiv.measurable_inv_on_subset_target {X : Type*} [MeasurableSpace X]
    {E : Setoid X} (θ : PartialBorelEquiv E) {D : Set X} (hD : D ⊆ θ.target) :
    Measurable (fun y : D ↦ θ.symm y.1) :=
  θ.measurable_invFun.comp (f := fun y : D ↦ (⟨y.1, hD y.2⟩ : θ.target))
    (Measurable.subtype_mk measurable_subtype_coe)

private lemma measurableSet_source_inter_eq {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    {E₁ E₂ : Setoid X} (θ₁ : PartialBorelEquiv E₁) (θ₂ : PartialBorelEquiv E₂) :
    MeasurableSet {x : X | x ∈ θ₁.source ∧ x ∈ θ₂.source ∧ θ₁ x = θ₂ x} := by
  let S : Set X := θ₁.source ∩ θ₂.source
  have hS : MeasurableSet S := θ₁.measurableSet_source.inter θ₂.measurableSet_source
  have heq : {x : X | x ∈ θ₁.source ∧ x ∈ θ₂.source ∧ θ₁ x = θ₂ x} =
      Subtype.val '' {x : S | θ₁ x.1 = θ₂ x.1} := by
    ext x; simp only [mem_ofPred_eq, mem_image, Subtype.exists, exists_and_right, exists_eq_right,
      S, mem_inter_iff]; tauto
  rw [heq]; exact (MeasurableEmbedding.subtype_coe hS).measurableSet_image.2
    (measurableSet_eq_fun (θ₁.measurable_on_subset_source inter_subset_left)
      (θ₂.measurable_on_subset_source inter_subset_right))
namespace PartialBorelEquiv
section MeasurePreserving
variable {X : Type*} [MeasurableSpace X] {E : Setoid X}

/-- A partial Borel bijection `θ : PartialBorelEquiv E` preserves `μ` if `μ (θ '' C) = μ C` for
every measurable subset `C ⊆ θ.source`. -/
def IsMeasurePreserving (θ : PartialBorelEquiv E) (μ : Measure X) : Prop :=
  ∀ ⦃C : Set X⦄, MeasurableSet C → C ⊆ θ.source → μ (θ '' C) = μ C

theorem isMeasurePreserving_def (θ : PartialBorelEquiv E) (μ : Measure X) :
    θ.IsMeasurePreserving μ ↔ ∀ ⦃C : Set X⦄, MeasurableSet C → C ⊆ θ.source → μ (θ '' C) = μ C :=
  Iff.rfl

@[simp, grind =]
theorem isMeasurePreserving_iff {θ : PartialBorelEquiv E} {μ : Measure X} :
    θ.IsMeasurePreserving μ ↔ ∀ ⦃C : Set X⦄, MeasurableSet C → C ⊆ θ.source → μ (θ '' C) = μ C :=
  Iff.rfl

/-- A measure-preserving partial Borel bijection preserves the measure of measurable subsets of its
source. -/
theorem IsMeasurePreserving.measure_image_eq {θ : PartialBorelEquiv E} {μ : Measure X}
    (hθ : θ.IsMeasurePreserving μ) {C : Set X} (hC : MeasurableSet C) (hsub : C ⊆ θ.source) :
    μ (θ '' C) = μ C := hθ hC hsub

/-- The identity partial Borel bijection preserves every measure. -/
theorem isMeasurePreserving_refl (E : Setoid X) (μ : Measure X) :
    (PartialBorelEquiv.refl E).IsMeasurePreserving μ := fun _ _ _ ↦ by simp

/-- The inverse of a measure-preserving partial Borel bijection is measure-preserving. -/
theorem IsMeasurePreserving.symm {θ : PartialBorelEquiv E} {μ : Measure X}
    (hθ : θ.IsMeasurePreserving μ) : θ.symm.IsMeasurePreserving μ := fun D hD hsub ↦ by
  have himg : θ '' (θ.symm '' D) = D := by
    ext y; exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rwa [θ.right_inv (hsub hz)],
      fun hy ↦ ⟨θ.symm y, ⟨y, hy, rfl⟩, θ.right_inv (hsub hy)⟩⟩
  rw [← hθ (θ.symm.measurableSet_image_of_subset_source hD hsub)
    (by rintro _ ⟨y, hy, rfl⟩; exact θ.map_target (hsub hy)), himg]

/-- The composition of two measure-preserving partial Borel bijections is measure-preserving. -/
theorem IsMeasurePreserving.trans {θ₁ θ₂ : PartialBorelEquiv E} {μ : Measure X}
    (h₁ : θ₁.IsMeasurePreserving μ) (h₂ : θ₂.IsMeasurePreserving μ) :
    (θ₁.trans θ₂).IsMeasurePreserving μ := fun C hC hsub ↦ by
  have hsub₁ : C ⊆ θ₁.source := hsub.trans inter_subset_left
  have hcomp : (θ₁.trans θ₂) '' C = θ₂ '' (θ₁ '' C) := by
    ext z; simp only [mem_image, trans_apply]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨θ₁ x, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩⟩
  rw [hcomp, h₂ (θ₁.measurableSet_image_of_subset_source hC hsub₁)
    (by rintro _ ⟨x, hx, rfl⟩; exact (hsub hx).2), h₁ hC hsub₁]

/-- Restricting a measure-preserving partial Borel bijection to a measurable subset of its source
preserves the measure. -/
theorem IsMeasurePreserving.restrict {θ : PartialBorelEquiv E} {μ : Measure X}
    (hθ : θ.IsMeasurePreserving μ) {C : Set X} (hC : MeasurableSet C) (hsub : C ⊆ θ.source) :
    (θ.restrict hC hsub).IsMeasurePreserving μ := fun _ hD hDsub ↦ hθ hD (hDsub.trans hsub)

/-- Change of variables in `ℝ≥0∞` for a measure-preserving partial Borel bijection on a measurable
subset of its source. -/
theorem IsMeasurePreserving.lintegral_pair_eq {θ : PartialBorelEquiv E} {μ : Measure X}
    (hθ : θ.IsMeasurePreserving μ) {D : Set X} (hD : MeasurableSet D) (hDsub : D ⊆ θ.source)
    {K : X × X → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ x in D, K (x, θ x) ∂μ = ∫⁻ y in θ '' D, K (θ.symm y, y) ∂μ := by
  have hE : MeasurableSet (θ '' D) := θ.measurableSet_image_of_subset_source hD hDsub
  have hEtgt : θ '' D ⊆ θ.target := by rintro _ ⟨x, hx, rfl⟩; exact θ.map_source (hDsub hx)
  let emb : MeasurableEmbedding (Subtype.val : D → X) := MeasurableEmbedding.subtype_coe hD
  let μD : Measure D := μ.comap (Subtype.val : D → X)
  let f : D → X := fun x ↦ θ x.1
  have hf : Measurable f := θ.measurable_on_subset_source hDsub
  have hmap_val : μD.map Subtype.val = μ.restrict D := by rw [emb.map_comap μ, Subtype.range_coe]
  have hmap_f : μD.map f = μ.restrict (θ '' D) := by
    ext A hA; rw [Measure.map_apply hf hA, emb.comap_apply, Measure.restrict_apply hA]
    have himg : θ '' (Subtype.val '' (f ⁻¹' A)) = A ∩ θ '' D := by
      ext y; exact ⟨by rintro ⟨_, ⟨x, hxA, rfl⟩, rfl⟩; exact ⟨hxA, x.1, x.2, rfl⟩,
        by rintro ⟨hyA, x, hxD, rfl⟩; exact ⟨x, ⟨⟨x, hxD⟩, hyA, rfl⟩, rfl⟩⟩
    rw [← hθ (emb.measurableSet_image.2 (hf hA)) (by rintro _ ⟨x, _, rfl⟩; exact hDsub x.2), himg]
  let H₁ := D.indicator (fun x ↦ K (x, θ x))
  let H₂ := (θ '' D).indicator (fun y ↦ K (θ.symm y, y))
  have hH₁ : Measurable H₁ :=
    measurable_indicator_of_subtype hD (hK.comp (measurable_subtype_coe.prodMk hf))
  have hH₂ : Measurable H₂ := measurable_indicator_of_subtype hE
    (hK.comp ((θ.measurable_inv_on_subset_target hEtgt).prodMk measurable_subtype_coe))
  calc ∫⁻ x in D, K (x, θ x) ∂μ = ∫⁻ x in D, H₁ x ∂μ :=
        setLIntegral_congr_fun hD (fun _ hx ↦ (indicator_of_mem hx (fun z ↦ K (z, θ z))).symm)
    _ = ∫⁻ x : D, H₁ x.1 ∂μD := by rw [← hmap_val, lintegral_map hH₁ emb.measurable]
    _ = ∫⁻ x : D, H₂ (f x) ∂μD := lintegral_congr fun x ↦ by
        simp only [H₁, H₂, f, indicator_of_mem x.2, indicator_of_mem (mem_image_of_mem θ x.2),
          θ.left_inv (hDsub x.2)]
    _ = ∫⁻ y in θ '' D, H₂ y ∂μ := by rw [← lintegral_map hH₂ hf, hmap_f]
    _ = ∫⁻ y in θ '' D, K (θ.symm y, y) ∂μ :=
        setLIntegral_congr_fun hE (fun _ hy ↦ indicator_of_mem hy (fun z ↦ K (θ.symm z, z)))

end MeasurePreserving
end PartialBorelEquiv

section CoverCriteria
variable {X : Type*} [MeasurableSpace X]

/-- If a setoid `E` preserves `μ`, then every `θ : PartialBorelEquiv E` preserves `μ`. -/
theorem IsMeasurePreserving.partialBorelEquiv {E : Setoid X} {μ : Measure X}
    (hE : E.IsMeasurePreserving μ) (θ : PartialBorelEquiv E) : θ.IsMeasurePreserving μ :=
  fun _ hC hsub ↦ hE.measure_image_eq θ hC hsub

/-- On a space with measurable diagonal, if `E` is covered by a countable family of
`μ`-preserving partial Borel bijections, then `E` is `μ`-preserving. -/
theorem isMeasurePreserving_of_countable_cover [MeasurableEq X] {E : Setoid X} {μ : Measure X}
    (θ : ℕ → PartialBorelEquiv E)
    (hcov : ∀ x y, E x y ↔ ∃ n : ℕ, x ∈ (θ n).source ∧ θ n x = y)
    (hmp : ∀ n, (θ n).IsMeasurePreserving μ) : E.IsMeasurePreserving μ := by
  classical
  intro ψ C hC hsub
  let A : ℕ → Set X := fun n ↦
    {x : X | x ∈ (ψ.restrict hC hsub).source ∧ x ∈ (θ n).source ∧ ψ.restrict hC hsub x = θ n x}
  have hA_meas : ∀ n, MeasurableSet (A n) := fun n ↦
    measurableSet_source_inter_eq (ψ.restrict hC hsub) (θ n)
  let Cseq : ℕ → Set X := fun n ↦ A n \ ⋃ k : Fin n, A k.1
  have hCseq_meas : ∀ n, MeasurableSet (Cseq n) := fun n ↦
    (hA_meas n).diff (MeasurableSet.iUnion fun k ↦ hA_meas k.1)
  have hCseq_sub_C : ∀ n, Cseq n ⊆ C := fun n _ hx ↦ hx.1.1
  have hCseq_disj : Pairwise (Disjoint on Cseq) := fun i j hij ↦ Set.disjoint_left.2 fun x hxi hxj ↦
    (lt_or_gt_of_ne hij).elim (fun hlt ↦ hxj.2 (mem_iUnion.2 ⟨⟨i, hlt⟩, hxi.1⟩))
      (fun hgt ↦ hxi.2 (mem_iUnion.2 ⟨⟨j, hgt⟩, hxj.1⟩))
  have hCseq_union : ⋃ n, Cseq n = C := Subset.antisymm (iUnion_subset hCseq_sub_C) fun x hx ↦ by
    have hex : ∃ n : ℕ, x ∈ (θ n).source ∧ θ n x = ψ x := (hcov x (ψ x)).1 (ψ.rel_apply (hsub hx))
    refine mem_iUnion.2 ⟨Nat.find hex, ⟨hx, (Nat.find_spec hex).1, (Nat.find_spec hex).2.symm⟩, ?_⟩
    rintro hmem; obtain ⟨k, hk⟩ := mem_iUnion.1 hmem
    exact Nat.find_min hex k.2 ⟨hk.2.1, hk.2.2.symm⟩
  have himg_eq : ∀ n, ψ.toPartialEquiv '' Cseq n = θ n '' Cseq n := fun n ↦ by
    ext y; exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h ▸ hx.1.2.2.symm⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨x, hx, h ▸ hx.1.2.2⟩⟩
  have himg_disj : Pairwise (Disjoint on fun n ↦ ψ.toPartialEquiv '' Cseq n) := fun i j hij ↦
    Set.disjoint_left.2 fun _ ⟨x, hxi, hxy⟩ ⟨y, hyj, hxy'⟩ ↦ by
      obtain rfl : x = y := ψ.toPartialEquiv.injOn (hsub (hCseq_sub_C i hxi))
        (hsub (hCseq_sub_C j hyj)) (hxy.trans hxy'.symm)
      exact Set.disjoint_left.1 (hCseq_disj hij) hxi hyj
  calc μ (ψ.toPartialEquiv '' C) = μ (⋃ n, ψ.toPartialEquiv '' Cseq n) := by
        rw [← image_iUnion, hCseq_union]
    _ = ∑' n, μ (ψ.toPartialEquiv '' Cseq n) := measure_iUnion himg_disj fun n ↦
        ψ.measurableSet_image_of_subset_source (hCseq_meas n) ((hCseq_sub_C n).trans hsub)
    _ = ∑' n, μ (Cseq n) := tsum_congr fun n ↦ by
        rw [himg_eq n]; exact hmp n (hCseq_meas n) (fun _ hx ↦ hx.1.2.1)
    _ = μ C := by rw [← measure_iUnion hCseq_disj hCseq_meas, hCseq_union]

/-- On a space with measurable diagonal, any setoid covered by a countable family of partial Borel
bijections is a countable Borel equivalence relation. -/
theorem isCountableBorel_of_countable_cover [MeasurableEq X] {E : Setoid X}
    (θ : ℕ → PartialBorelEquiv E)
    (hcov : ∀ x y, E x y ↔ ∃ n : ℕ, x ∈ (θ n).source ∧ θ n x = y) : E.IsCountableBorel where
  measurableSet_graph := by
    have hgraph : {p : X × X | E p.1 p.2} = ⋃ n : ℕ, (θ n).source.graphOn (θ n) := by
      ext ⟨x, y⟩; simp only [mem_ofPred_eq, mem_iUnion, Set.mem_graphOn]; exact hcov x y
    rw [hgraph]
    exact MeasurableSet.iUnion fun n ↦ (θ n).measurableSet_source.graphOn (θ n).measurable_toFun
  countable_equivClass x := (countable_range fun n : ℕ ↦ θ n x).mono fun y hy ↦ by
    obtain ⟨n, _, h⟩ := (hcov x y).1 hy; exact ⟨n, h⟩
end CoverCriteria
private lemma tsum_equivClass_eq_finset_sum {X α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {E : Setoid X} (hfin : ∀ x : X, {y : X | E x y}.Finite) (x : X) (f : X → α) :
    ∑' y : {y : X // E x y}, f y.1 = ∑ y ∈ (hfin x).toFinset, f y := by
  have : Fintype {y : X // E x y} := (hfin x).fintype
  rw [tsum_fintype]
  exact Finset.sum_nbij (fun y ↦ y.1) (fun y _ ↦ (hfin x).mem_toFinset.2 y.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, (hfin x).mem_toFinset.1 hy⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma tsum_equivClass_left_eq_finset_sum {X α : Type*} [AddCommMonoid α]
    [TopologicalSpace α] {E : Setoid X} (hfin : ∀ x : X, {y : X | E x y}.Finite)
    (y : X) (f : X → α) :
    ∑' x : {x : X // E x y}, f x.1 = ∑ x ∈ (hfin y).toFinset, f x := by
  let e : {x : X // E x y} ≃ {x : X // E y x} :=
    Equiv.subtypeEquivRight fun _ ↦ ⟨fun h ↦ E.symm h, fun h ↦ E.symm h⟩
  rw [← e.symm.tsum_eq]; exact tsum_equivClass_eq_finset_sum hfin y f
section MassTransportCBER
variable {X : Type*} [MeasurableSpace X]
private def disjointSlice {E : Setoid X} (θ : ℕ → PartialBorelEquiv E) (n : ℕ) : Set X :=
  (θ n).source \ ⋃ m : Fin n, {x : X | x ∈ (θ n).source ∧ x ∈ (θ m.1).source ∧ θ n x = θ m.1 x}

private lemma measurableSet_disjointSlice [MeasurableEq X] {E : Setoid X}
    (θ : ℕ → PartialBorelEquiv E) (n : ℕ) : MeasurableSet (disjointSlice θ n) :=
  (θ n).measurableSet_source.diff
    (MeasurableSet.iUnion fun m : Fin n ↦ measurableSet_source_inter_eq (θ n) (θ m.1))

private lemma eq_of_mem_disjointSlice_eq {E : Setoid X} (θ : ℕ → PartialBorelEquiv E)
    {n₁ n₂ : ℕ} {x : X} (h₁ : x ∈ disjointSlice θ n₁) (h₂ : x ∈ disjointSlice θ n₂)
    (heq : θ n₁ x = θ n₂ x) : n₁ = n₂ := by
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h₂.2 (mem_iUnion.2 ⟨⟨n₁, hlt⟩, h₂.1, h₁.1, heq.symm⟩)
  · exact h₁.2 (mem_iUnion.2 ⟨⟨n₂, hgt⟩, h₁.1, h₂.1, heq⟩)

private lemma tsum_out_eq_tsum_indicator {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {E : Setoid X} (θ : ℕ → PartialBorelEquiv E)
    (hcov : ∀ x y, E x y ↔ ∃ n : ℕ, x ∈ (θ n).source ∧ θ n x = y) (K : X × X → α) (x : X) :
    ∑' y : {y : X // E x y}, K (x, y.1) =
      ∑' n : ℕ, (disjointSlice θ n).indicator (fun z ↦ K (z, θ n z)) x := by
  classical
  let s : Set ℕ := {n : ℕ | x ∈ disjointSlice θ n}
  let e : s ≃ {y : X // E x y} := Equiv.ofBijective (fun n ↦ ⟨θ n.1 x, (θ n.1).rel_apply n.2.1⟩)
    ⟨fun n₁ n₂ h ↦ Subtype.ext (eq_of_mem_disjointSlice_eq θ n₁.2 n₂.2 (congrArg Subtype.val h)),
      fun y ↦ by
        have hex : ∃ n : ℕ, x ∈ (θ n).source ∧ θ n x = y.1 := (hcov x y.1).1 y.2
        refine ⟨⟨Nat.find hex, (Nat.find_spec hex).1, fun hmem ↦ ?_⟩,
          Subtype.ext (Nat.find_spec hex).2⟩
        obtain ⟨m, hm⟩ := mem_iUnion.1 hmem
        exact Nat.find_min hex m.2 ⟨hm.2.1, hm.2.2.symm.trans (Nat.find_spec hex).2⟩⟩
  rw [← e.tsum_eq (fun y ↦ K (x, y.1))]; change ∑' n : s, K (x, θ n.1 x) = _
  rw [tsum_subtype s (fun n ↦ K (x, θ n x))]
  exact tsum_congr fun n ↦ by by_cases hx : x ∈ disjointSlice θ n <;> simp [s, hx]

private lemma tsum_in_eq_tsum_indicator {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {E : Setoid X} (θ : ℕ → PartialBorelEquiv E)
    (hcov : ∀ x y, E x y ↔ ∃ n : ℕ, x ∈ (θ n).source ∧ θ n x = y) (K : X × X → α) (y : X) :
    ∑' x : {x : X // E x y}, K (x.1, y) =
      ∑' n : ℕ, (θ n '' disjointSlice θ n).indicator (fun z ↦ K ((θ n).symm z, z)) y := by
  classical
  have hsym_eq : ∀ {n : ℕ} {x : X}, x ∈ disjointSlice θ n → θ n x = y → (θ n).symm y = x :=
    fun {n} {x} hx hxy ↦ by rw [← hxy, (θ n).left_inv hx.1]
  let s : Set ℕ := {n : ℕ | y ∈ θ n '' disjointSlice θ n}
  let e : s ≃ {x : X // E x y} := Equiv.ofBijective
    (fun n ↦ ⟨(θ n.1).symm y, by
      obtain ⟨x, hx, hxy⟩ := n.2; rw [hsym_eq hx hxy, ← hxy]; exact (θ n.1).rel_apply hx.1⟩)
    ⟨fun n₁ n₂ h ↦ by
        obtain ⟨x₁, hx₁, hxy₁⟩ := n₁.2; obtain ⟨x₂, hx₂, hxy₂⟩ := n₂.2
        obtain rfl : x₁ = x₂ :=
          (hsym_eq hx₁ hxy₁).symm.trans ((congrArg Subtype.val h).trans (hsym_eq hx₂ hxy₂))
        exact Subtype.ext (eq_of_mem_disjointSlice_eq θ hx₁ hx₂ (hxy₁.trans hxy₂.symm)),
      fun x ↦ by
        have hex : ∃ n : ℕ, x.1 ∈ (θ n).source ∧ θ n x.1 = y := (hcov x.1 y).1 x.2
        let n₀ : ℕ := Nat.find hex
        have hn₀ : x.1 ∈ disjointSlice θ n₀ := ⟨(Nat.find_spec hex).1, fun hmem ↦ by
          obtain ⟨m, hm⟩ := mem_iUnion.1 hmem
          exact Nat.find_min hex m.2 ⟨hm.2.1, hm.2.2.symm.trans (Nat.find_spec hex).2⟩⟩
        exact ⟨⟨n₀, ⟨x.1, hn₀, (Nat.find_spec hex).2⟩⟩,
          Subtype.ext (hsym_eq hn₀ (Nat.find_spec hex).2)⟩⟩
  rw [← e.tsum_eq (fun x ↦ K (x.1, y))]; change ∑' n : s, K ((θ n.1).symm y, y) = _
  rw [tsum_subtype s (fun n ↦ K ((θ n).symm y, y))]; refine tsum_congr fun n ↦ ?_
  by_cases hy : y ∈ θ n '' disjointSlice θ n
  · rw [indicator_of_mem (show n ∈ s from hy), indicator_of_mem hy]
  · rw [indicator_of_notMem (show n ∉ s from hy), indicator_of_notMem hy]

private lemma measurable_out_term [MeasurableEq X] {E : Setoid X} (θ : ℕ → PartialBorelEquiv E)
    {K : X × X → ℝ≥0∞} (hK : Measurable K) (n : ℕ) :
    Measurable (fun x ↦ (disjointSlice θ n).indicator (fun z ↦ K (z, θ n z)) x) :=
  measurable_indicator_of_subtype (measurableSet_disjointSlice θ n)
    (hK.comp (measurable_subtype_coe.prodMk ((θ n).measurable_on_subset_source sdiff_subset)))

private lemma measurable_in_term [MeasurableEq X] {E : Setoid X} (θ : ℕ → PartialBorelEquiv E)
    {K : X × X → ℝ≥0∞} (hK : Measurable K) (n : ℕ) :
    Measurable (fun y ↦ (θ n '' disjointSlice θ n).indicator (fun z ↦ K ((θ n).symm z, z)) y) :=
  measurable_indicator_of_subtype
    ((θ n).measurableSet_image_of_subset_source (measurableSet_disjointSlice θ n) sdiff_subset)
    (hK.comp (((θ n).measurable_inv_on_subset_target
      (by rintro _ ⟨x, hx, rfl⟩; exact (θ n).map_source hx.1)).prodMk measurable_subtype_coe))

/-- **Mass Transport Principle (`ℝ≥0∞` form)**: for a measure-preserving equivalence relation `E`
covered by a countable family of partial Borel bijections on a space with measurable diagonal, the
expected outgoing transport equals the expected incoming transport for every measurable kernel
`K : X × X → ℝ≥0∞`. -/
theorem lintegral_tsum_massTransport [MeasurableEq X] {E : Setoid X} {ν : Measure X}
    (hmp : E.IsMeasurePreserving ν) (θ : ℕ → PartialBorelEquiv E)
    (hcov : ∀ x y, E x y ↔ ∃ n : ℕ, x ∈ (θ n).source ∧ θ n x = y)
    {K : X × X → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ x, ∑' y : {y : X // E x y}, K (x, y.1) ∂ν =
      ∫⁻ y, ∑' x : {x : X // E x y}, K (x.1, y) ∂ν := by
  simp_rw [tsum_out_eq_tsum_indicator θ hcov K, tsum_in_eq_tsum_indicator θ hcov K]
  rw [lintegral_tsum (fun n ↦ (measurable_out_term θ hK n).aemeasurable),
    lintegral_tsum (fun n ↦ (measurable_in_term θ hK n).aemeasurable)]
  refine tsum_congr fun n ↦ ?_
  have hD := measurableSet_disjointSlice θ n
  rw [lintegral_indicator hD, lintegral_indicator
    ((θ n).measurableSet_image_of_subset_source hD sdiff_subset)]
  exact (hmp.partialBorelEquiv (θ n)).lintegral_pair_eq hD sdiff_subset hK

private lemma integral_tsum_nonneg_eq_toReal {ι : X → Type*} {ν : Measure X}
    {f : ∀ x, ι x → ℝ} (hf_nonneg : ∀ x i, 0 ≤ f x i)
    (hmeas : Measurable (fun x ↦ ∑' i : ι x, ENNReal.ofReal (f x i)))
    (hfin : ∫⁻ x, ∑' i : ι x, ENNReal.ofReal (f x i) ∂ν < ⊤) :
    Integrable (fun x ↦ ∑' i : ι x, f x i) ν ∧
      ∫ x, ∑' i : ι x, f x i ∂ν = (∫⁻ x, ∑' i : ι x, ENNReal.ofReal (f x i) ∂ν).toReal := by
  let g : X → ℝ≥0∞ := fun x ↦ ∑' i : ι x, ENNReal.ofReal (f x i)
  have hae_ne_top : ∀ᵐ x ∂ν, g x ≠ ⊤ := (ae_lt_top hmeas hfin.ne).mono fun _ hx ↦ hx.ne
  have hae_eq : (fun x ↦ ∑' i : ι x, f x i) =ᵐ[ν] fun x ↦ (g x).toReal := by
    filter_upwards [hae_ne_top] with x hx
    have hsum := (ENNReal.summable_toReal hx).congr fun i ↦ ENNReal.toReal_ofReal (hf_nonneg x i)
    dsimp only [g]; rw [← ENNReal.ofReal_tsum_of_nonneg (hf_nonneg x) hsum,
      ENNReal.toReal_ofReal (tsum_nonneg (hf_nonneg x))]
  have haesm := hmeas.ennreal_toReal.aestronglyMeasurable.congr hae_eq.symm
  have hnorm_ae : (fun x ↦ ‖∑' i : ι x, f x i‖ₑ) =ᵐ[ν] g := by
    filter_upwards [hae_eq, hae_ne_top] with x hxeq hxt
    rw [Real.eNorm_eq_ofReal (tsum_nonneg (hf_nonneg x)), hxeq, ENNReal.ofReal_toReal hxt]
  refine ⟨⟨haesm, by rw [HasFiniteIntegral, lintegral_congr_ae hnorm_ae]; exact hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ tsum_nonneg (hf_nonneg x)) haesm]
  congr 1; refine lintegral_congr_ae ?_
  filter_upwards [hae_eq, hae_ne_top] with x hxeq hxt; rw [hxeq, ENNReal.ofReal_toReal hxt]

private lemma integral_tsum_signed_eq {ι : X → Type*} {ν : Measure X} {f : ∀ x, ι x → ℝ}
    (hmeas_pos : Measurable (fun x ↦ ∑' i : ι x, ENNReal.ofReal (max (f x i) 0)))
    (hmeas_neg : Measurable (fun x ↦ ∑' i : ι x, ENNReal.ofReal (max (-f x i) 0)))
    (hfin : ∫⁻ x, ∑' i : ι x, ‖f x i‖ₑ ∂ν < ⊤) :
    ∫ x, ∑' i : ι x, f x i ∂ν =
      (∫⁻ x, ∑' i : ι x, ENNReal.ofReal (max (f x i) 0) ∂ν).toReal -
        (∫⁻ x, ∑' i : ι x, ENNReal.ofReal (max (-f x i) 0) ∂ν).toReal := by
  have hfin_pos : ∫⁻ x, ∑' i : ι x, ENNReal.ofReal (max (f x i) 0) ∂ν < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun x ↦ tsum_le_tsum fun i ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (max_le (le_abs_self _) (abs_nonneg _))) hfin
  have hfin_neg : ∫⁻ x, ∑' i : ι x, ENNReal.ofReal (max (-f x i) 0) ∂ν < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun x ↦ tsum_le_tsum fun i ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (max_le (neg_le_abs _) (abs_nonneg _))) hfin
  obtain ⟨hint_pos, heq_pos⟩ :=
    integral_tsum_nonneg_eq_toReal (fun _ _ ↦ le_max_right _ _) hmeas_pos hfin_pos
  obtain ⟨hint_neg, heq_neg⟩ :=
    integral_tsum_nonneg_eq_toReal (fun _ _ ↦ le_max_right _ _) hmeas_neg hfin_neg
  have hae_sub : (fun x ↦ ∑' i : ι x, f x i) =ᵐ[ν]
      fun x ↦ (∑' i : ι x, max (f x i) 0) - ∑' i : ι x, max (-f x i) 0 := by
    filter_upwards [ae_lt_top hmeas_pos hfin_pos.ne, ae_lt_top hmeas_neg hfin_neg.ne]
      with x hxp hxn
    have hspos := (ENNReal.summable_toReal hxp.ne).congr fun i ↦
      ENNReal.toReal_ofReal (le_max_right (f x i) 0)
    have hsneg := (ENNReal.summable_toReal hxn.ne).congr fun i ↦
      ENNReal.toReal_ofReal (le_max_right (-f x i) 0)
    rw [← hspos.tsum_sub hsneg]; exact tsum_congr fun i ↦ (le_total 0 (f x i)).elim
      (fun h0 ↦ by simp [max_eq_left h0, max_eq_right (neg_nonpos.2 h0)])
      (fun h0 ↦ by simp [max_eq_right h0, max_eq_left (neg_nonneg.2 h0)])
  rw [integral_congr_ae hae_sub, integral_sub hint_pos hint_neg, heq_pos, heq_neg]

/-- **Mass Transport Principle (`ℝ` Bochner form)**: for a measure-preserving equivalence relation
`E` covered by a countable family of partial Borel bijections and a measurable signed kernel
`K : X × X → ℝ` with finite total transport norm, both sides are integrable and equal. -/
theorem integral_tsum_massTransport [MeasurableEq X] {E : Setoid X} {ν : Measure X}
    (hmp : E.IsMeasurePreserving ν) (θ : ℕ → PartialBorelEquiv E)
    (hcov : ∀ x y, E x y ↔ ∃ n : ℕ, x ∈ (θ n).source ∧ θ n x = y)
    {K : X × X → ℝ} (hK : Measurable K)
    (hfin : ∫⁻ x, ∑' y : {y : X // E x y}, ‖K (x, y.1)‖ₑ ∂ν < ⊤) :
    ∫ x, ∑' y : {y : X // E x y}, K (x, y.1) ∂ν =
      ∫ y, ∑' x : {x : X // E x y}, K (x.1, y) ∂ν := by
  have hKpos : Measurable (fun p : X × X ↦ ENNReal.ofReal (max (K p) 0)) :=
    ENNReal.measurable_ofReal.comp (hK.max measurable_const)
  have hKneg : Measurable (fun p : X × X ↦ ENNReal.ofReal (max (-K p) 0)) :=
    ENNReal.measurable_ofReal.comp (hK.neg.max measurable_const)
  have hmeas_out : ∀ {F : X × X → ℝ≥0∞}, Measurable F →
      Measurable (fun x ↦ ∑' y : {y : X // E x y}, F (x, y.1)) := fun {F} hF ↦
    (funext (tsum_out_eq_tsum_indicator θ hcov F)).symm ▸
      Measurable.tsum fun n ↦ measurable_out_term θ hF n
  have hmeas_in : ∀ {F : X × X → ℝ≥0∞}, Measurable F →
      Measurable (fun y ↦ ∑' x : {x : X // E x y}, F (x.1, y)) := fun {F} hF ↦
    (funext (tsum_in_eq_tsum_indicator θ hcov F)).symm ▸
      Measurable.tsum fun n ↦ measurable_in_term θ hF n
  rw [integral_tsum_signed_eq (hmeas_out hKpos) (hmeas_out hKneg) hfin,
    integral_tsum_signed_eq (hmeas_in hKpos) (hmeas_in hKneg)
      ((lintegral_tsum_massTransport hmp θ hcov hK.eNorm) ▸ hfin),
    lintegral_tsum_massTransport hmp θ hcov hKpos, lintegral_tsum_massTransport hmp θ hcov hKneg]

/-- Nonnegative `ℝ`-valued Mass Transport Principle. -/
theorem integral_tsum_massTransport_nonneg [MeasurableEq X] {E : Setoid X} {ν : Measure X}
    (hmp : E.IsMeasurePreserving ν) (θ : ℕ → PartialBorelEquiv E)
    (hcov : ∀ x y, E x y ↔ ∃ n : ℕ, x ∈ (θ n).source ∧ θ n x = y)
    {K : X × X → ℝ} (hK : Measurable K) (hK_nonneg : ∀ p, 0 ≤ K p)
    (hfin : ∫⁻ x, ∑' y : {y : X // E x y}, ENNReal.ofReal (K (x, y.1)) ∂ν < ⊤) :
    ∫ x, ∑' y : {y : X // E x y}, K (x, y.1) ∂ν =
      ∫ y, ∑' x : {x : X // E x y}, K (x.1, y) ∂ν :=
  integral_tsum_massTransport hmp θ hcov hK
    (by simpa only [Real.eNorm_eq_ofReal (hK_nonneg _)] using hfin)

/-- **Finite-class Mass Transport Principle (`ℝ≥0∞` `Finset.sum` form)**. -/
theorem lintegral_sum_massTransport_of_finite [MeasurableEq X] {E : Setoid X} {ν : Measure X}
    (hmp : E.IsMeasurePreserving ν) (θ : ℕ → PartialBorelEquiv E)
    (hcov : ∀ x y, E x y ↔ ∃ n : ℕ, x ∈ (θ n).source ∧ θ n x = y)
    (hfin_class : ∀ x : X, {y : X | E x y}.Finite)
    {K : X × X → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ x, ∑ y ∈ (hfin_class x).toFinset, K (x, y) ∂ν =
      ∫⁻ y, ∑ x ∈ (hfin_class y).toFinset, K (x, y) ∂ν := by
  simp_rw [← tsum_equivClass_eq_finset_sum hfin_class _ (fun y ↦ K (_, y)),
    ← tsum_equivClass_left_eq_finset_sum hfin_class _ (fun x ↦ K (x, _))]
  exact lintegral_tsum_massTransport hmp θ hcov hK

/-- **Finite-class Mass Transport Principle (`ℝ` `Finset.sum` form)**. -/
theorem integral_sum_massTransport_of_finite [MeasurableEq X] {E : Setoid X} {ν : Measure X}
    (hmp : E.IsMeasurePreserving ν) (θ : ℕ → PartialBorelEquiv E)
    (hcov : ∀ x y, E x y ↔ ∃ n : ℕ, x ∈ (θ n).source ∧ θ n x = y)
    (hfin_class : ∀ x : X, {y : X | E x y}.Finite)
    {K : X × X → ℝ} (hK : Measurable K)
    (hfin : ∫⁻ x, ∑ y ∈ (hfin_class x).toFinset, ‖K (x, y)‖ₑ ∂ν < ⊤) :
    ∫ x, ∑ y ∈ (hfin_class x).toFinset, K (x, y) ∂ν =
      ∫ y, ∑ x ∈ (hfin_class y).toFinset, K (x, y) ∂ν := by
  simp_rw [← tsum_equivClass_eq_finset_sum hfin_class _ (fun y ↦ ‖K (_, y)‖ₑ)] at hfin
  simp_rw [← tsum_equivClass_eq_finset_sum hfin_class _ (fun y ↦ K (_, y)),
    ← tsum_equivClass_left_eq_finset_sum hfin_class _ (fun x ↦ K (x, _))]
  exact integral_tsum_massTransport hmp θ hcov hK hfin
end MassTransportCBER
private lemma eqvGen_iff_reflTransGen_of_symm {X : Type*} {r : X → X → Prop}
    (hsym : ∀ u v, r u v → r v u) (x y : X) :
    Relation.EqvGen r x y ↔ Relation.ReflTransGen r x y := by
  have hrev : ∀ a b, Relation.ReflTransGen r a b → Relation.ReflTransGen r b a := fun a b h ↦ by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (hsym _ _ hbc)).trans ih
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | rel _ _ huv => exact Relation.ReflTransGen.single huv
    | refl _ => exact Relation.ReflTransGen.refl
    | symm _ _ _ ih => exact hrev _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · induction h with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hbc ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hbc)
section GraphingFamily
variable {X I : Type*} [MeasurableSpace X]

/-- The equivalence relation generated by a family `φ : I → PartialBorelEquiv (⊤ : Setoid X)` of
partial Borel bijections on `X`. -/
def ofPartialBorelFamily (φ : I → PartialBorelEquiv (⊤ : Setoid X)) : Setoid X :=
  Relation.EqvGen.setoid (fun x y ↦ ∃ i : I, x ∈ (φ i).source ∧ φ i x = y)

theorem ofPartialBorelFamily_def (φ : I → PartialBorelEquiv (⊤ : Setoid X)) :
    ofPartialBorelFamily φ =
      Relation.EqvGen.setoid (fun x y ↦ ∃ i : I, x ∈ (φ i).source ∧ φ i x = y) := rfl

@[simp] theorem ofPartialBorelFamily_apply (φ : I → PartialBorelEquiv (⊤ : Setoid X)) (x y : X) :
    ofPartialBorelFamily φ x y ↔
      Relation.EqvGen (fun u v ↦ ∃ i : I, u ∈ (φ i).source ∧ φ i u = v) x y := Iff.rfl

/-- When a family of partial Borel bijections is symmetric, `ofPartialBorelFamily φ` coincides
with directed reachability (`Relation.ReflTransGen`). -/
theorem ofPartialBorelFamily_iff_reflTransGen (φ : I → PartialBorelEquiv (⊤ : Setoid X))
    (hsym : ∀ i x, x ∈ (φ i).target → ∃ j : I, x ∈ (φ j).source ∧ φ j x = (φ i).symm x)
    (x y : X) :
    ofPartialBorelFamily φ x y ↔
      Relation.ReflTransGen (fun u v ↦ ∃ i : I, u ∈ (φ i).source ∧ φ i u = v) x y :=
  eqvGen_iff_reflTransGen_of_symm (by
    rintro u v ⟨i, hu, rfl⟩; obtain ⟨j, hv, hj⟩ := hsym i (φ i u) ((φ i).map_source hu)
    exact ⟨j, hv, hj.trans ((φ i).left_inv hu)⟩) x y

private def stepEquiv (φ : I → PartialBorelEquiv (⊤ : Setoid X)) :
    I ⊕ I → PartialBorelEquiv (⊤ : Setoid X)
  | Sum.inl i => φ i
  | Sum.inr i => (φ i).symm

private def wordEquiv (φ : I → PartialBorelEquiv (⊤ : Setoid X)) :
    List (I ⊕ I) → PartialBorelEquiv (⊤ : Setoid X)
  | [] => PartialBorelEquiv.refl ⊤
  | a :: w => (stepEquiv φ a).trans (wordEquiv φ w)

private lemma wordEquiv_append (φ : I → PartialBorelEquiv (⊤ : Setoid X))
    (w₁ w₂ : List (I ⊕ I)) :
    (wordEquiv φ (w₁ ++ w₂)).source =
      (wordEquiv φ w₁).source ∩ (wordEquiv φ w₁) ⁻¹' (wordEquiv φ w₂).source ∧
    ∀ x, wordEquiv φ (w₁ ++ w₂) x = wordEquiv φ w₂ (wordEquiv φ w₁ x) := by
  induction w₁ with
  | nil => exact ⟨by ext x; simp [wordEquiv], fun _ ↦ rfl⟩
  | cons a w₁ ih =>
    refine ⟨by ext x; simp only [List.cons_append, wordEquiv, PartialBorelEquiv.source_trans,
      PartialBorelEquiv.trans_apply, mem_inter_iff, mem_preimage, ih.1]; tauto,
      fun x ↦ by simp only [List.cons_append, wordEquiv, PartialBorelEquiv.trans_apply, ih.2]⟩

private lemma wordEquiv_reverse_swap (φ : I → PartialBorelEquiv (⊤ : Setoid X))
    (w : List (I ⊕ I)) {x y : X} (hx : x ∈ (wordEquiv φ w).source) (hxy : wordEquiv φ w x = y) :
    y ∈ (wordEquiv φ (w.reverse.map Sum.swap)).source ∧
      wordEquiv φ (w.reverse.map Sum.swap) y = x := by
  induction w generalizing x y with
  | nil => simp only [wordEquiv, PartialBorelEquiv.refl_apply] at hxy; simp [wordEquiv, hxy]
  | cons a w ih =>
    simp only [wordEquiv, PartialBorelEquiv.source_trans, PartialBorelEquiv.trans_apply,
      mem_inter_iff, mem_preimage] at hx hxy
    obtain ⟨hyw, hwy⟩ := ih hx.2 hxy
    have hswap : stepEquiv φ a.swap = (stepEquiv φ a).symm := by cases a <;> rfl
    rw [show (a :: w).reverse.map Sum.swap = w.reverse.map Sum.swap ++ [a.swap] by simp,
      (wordEquiv_append φ _ _).1, (wordEquiv_append φ _ _).2]
    refine ⟨⟨hyw, ?_⟩, ?_⟩
    · simp only [mem_preimage, hwy, wordEquiv, PartialBorelEquiv.source_trans,
        PartialBorelEquiv.source_refl, hswap, PartialBorelEquiv.source_symm]
      exact ⟨(stepEquiv φ a).map_source hx.1, trivial⟩
    · simp only [hwy, wordEquiv, PartialBorelEquiv.trans_apply, PartialBorelEquiv.refl_apply, hswap]
      exact (stepEquiv φ a).left_inv hx.1

private lemma wordEquiv_rel (φ : I → PartialBorelEquiv (⊤ : Setoid X)) (w : List (I ⊕ I))
    {x : X} (hx : x ∈ (wordEquiv φ w).source) :
    ofPartialBorelFamily φ x (wordEquiv φ w x) := by
  induction w generalizing x with
  | nil => exact Relation.EqvGen.refl x
  | cons a w ih =>
    simp only [wordEquiv, PartialBorelEquiv.source_trans, PartialBorelEquiv.trans_apply,
      mem_inter_iff, mem_preimage] at hx ⊢
    have hstep : ofPartialBorelFamily φ x (stepEquiv φ a x) := by
      cases a with
      | inl i => exact Relation.EqvGen.rel x (φ i x) ⟨i, hx.1, rfl⟩
      | inr i => exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel ((φ i).symm x) x
          ⟨i, (φ i).map_target hx.1, (φ i).right_inv hx.1⟩)
    exact Relation.EqvGen.trans _ _ _ hstep (ih hx.2)

private lemma wordEquiv_isMeasurePreserving {ν : Measure X}
    (φ : I → PartialBorelEquiv (⊤ : Setoid X)) (hmp : ∀ i, (φ i).IsMeasurePreserving ν)
    (w : List (I ⊕ I)) : (wordEquiv φ w).IsMeasurePreserving ν := by
  induction w with
  | nil => exact PartialBorelEquiv.isMeasurePreserving_refl ⊤ ν
  | cons a _ ih =>
    cases a with
    | inl i => exact (hmp i).trans ih
    | inr i => exact (hmp i).symm.trans ih

/-- A countable family `φ : I → PartialBorelEquiv (⊤ : Setoid X)` yields a countable family of
partial Borel bijections covering `ofPartialBorelFamily φ` and preserving any measure preserved by
every `φ i`. -/
theorem exists_countable_cover_ofPartialBorelFamily [Countable I]
    (φ : I → PartialBorelEquiv (⊤ : Setoid X)) :
    ∃ θ : ℕ → PartialBorelEquiv (ofPartialBorelFamily φ),
      (∀ x y, ofPartialBorelFamily φ x y ↔ ∃ n : ℕ, x ∈ (θ n).source ∧ θ n x = y) ∧
      ∀ (ν : Measure X), (∀ i, (φ i).IsMeasurePreserving ν) →
        ∀ n, (θ n).IsMeasurePreserving ν := by
  obtain ⟨e, he⟩ := exists_surjective_nat (List (I ⊕ I))
  refine ⟨fun n ↦
    { (wordEquiv φ (e n)) with rel_toFun := fun _ hx ↦ wordEquiv_rel φ (e n) hx },
    fun x y ↦ ⟨fun hxy ↦ ?_, fun ⟨n, hxn, h⟩ ↦ h ▸ wordEquiv_rel φ (e n) hxn⟩,
    fun ν hmp n ↦ wordEquiv_isMeasurePreserving φ hmp (e n)⟩
  have hex : ∃ w : List (I ⊕ I), x ∈ (wordEquiv φ w).source ∧ wordEquiv φ w x = y := by
    induction hxy with
    | rel u v huv =>
      obtain ⟨i, hu, rfl⟩ := huv
      exact ⟨[Sum.inl i], by simp [wordEquiv, stepEquiv, hu], by simp [wordEquiv, stepEquiv]⟩
    | refl u => exact ⟨[], by simp [wordEquiv], by simp [wordEquiv]⟩
    | symm u v _ ih =>
      obtain ⟨w, hu, hwu⟩ := ih; exact ⟨w.reverse.map Sum.swap, wordEquiv_reverse_swap φ w hu hwu⟩
    | trans u v z _ _ ih₁ ih₂ =>
      obtain ⟨w₁, hu₁, hw₁⟩ := ih₁; obtain ⟨w₂, hv₂, hw₂⟩ := ih₂
      exact ⟨w₁ ++ w₂, (wordEquiv_append φ w₁ w₂).1 ▸ ⟨hu₁, by simpa [hw₁] using hv₂⟩,
        by rw [(wordEquiv_append φ w₁ w₂).2, hw₁, hw₂]⟩
  obtain ⟨w, hxw, hwy⟩ := hex; obtain ⟨n, rfl⟩ := he w; exact ⟨n, hxw, hwy⟩

/-- If every partial Borel bijection in a countable family preserves `ν`, then the generated
graphing equivalence relation is `ν`-preserving. -/
theorem isMeasurePreserving_ofPartialBorelFamily [Countable I] [MeasurableEq X] {ν : Measure X}
    (φ : I → PartialBorelEquiv (⊤ : Setoid X)) (hmp : ∀ i, (φ i).IsMeasurePreserving ν) :
    (ofPartialBorelFamily φ).IsMeasurePreserving ν :=
  let ⟨θ, hcov, hθmp⟩ := exists_countable_cover_ofPartialBorelFamily φ
  isMeasurePreserving_of_countable_cover θ hcov (hθmp ν hmp)

/-- The graphing equivalence relation generated by a countable family of partial Borel bijections on
a space with measurable diagonal is countable Borel. -/
theorem isCountableBorel_ofPartialBorelFamily [Countable I] [MeasurableEq X]
    (φ : I → PartialBorelEquiv (⊤ : Setoid X)) : (ofPartialBorelFamily φ).IsCountableBorel :=
  let ⟨θ, hcov, _⟩ := exists_countable_cover_ofPartialBorelFamily φ
  isCountableBorel_of_countable_cover θ hcov

/-- Mass Transport Principle (`ℝ≥0∞` form) for a graphing generated by a countable family of
measure-preserving partial Borel bijections. -/
theorem lintegral_tsum_massTransport_ofPartialBorelFamily [Countable I] [MeasurableEq X]
    {ν : Measure X} (φ : I → PartialBorelEquiv (⊤ : Setoid X))
    (hmp : ∀ i, (φ i).IsMeasurePreserving ν) {K : X × X → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ x, ∑' y : {y : X // ofPartialBorelFamily φ x y}, K (x, y.1) ∂ν =
      ∫⁻ y, ∑' x : {x : X // ofPartialBorelFamily φ x y}, K (x.1, y) ∂ν :=
  let ⟨θ, hcov, hθmp⟩ := exists_countable_cover_ofPartialBorelFamily φ
  lintegral_tsum_massTransport
    (isMeasurePreserving_of_countable_cover θ hcov (hθmp ν hmp)) θ hcov hK

/-- Mass Transport Principle (`ℝ` form) for a graphing generated by a countable family of
measure-preserving partial Borel bijections. -/
theorem integral_tsum_massTransport_ofPartialBorelFamily [Countable I] [MeasurableEq X]
    {ν : Measure X} (φ : I → PartialBorelEquiv (⊤ : Setoid X))
    (hmp : ∀ i, (φ i).IsMeasurePreserving ν) {K : X × X → ℝ} (hK : Measurable K)
    (hfin : ∫⁻ x, ∑' y : {y : X // ofPartialBorelFamily φ x y}, ‖K (x, y.1)‖ₑ ∂ν < ⊤) :
    ∫ x, ∑' y : {y : X // ofPartialBorelFamily φ x y}, K (x, y.1) ∂ν =
      ∫ y, ∑' x : {x : X // ofPartialBorelFamily φ x y}, K (x.1, y) ∂ν :=
  let ⟨θ, hcov, hθmp⟩ := exists_countable_cover_ofPartialBorelFamily φ
  integral_tsum_massTransport
    (isMeasurePreserving_of_countable_cover θ hcov (hθmp ν hmp)) θ hcov hK hfin

end GraphingFamily
section RestrictedGroupGraphing
section SMulGraphingRel
variable {G X : Type*} [SMul G X]

/-- The restricted graphing equivalence relation generated by steps in `S : Set G` staying inside
`P : Set X`: `x` and `y` are related iff they lie in the same connected component of the `S`-graph
induced on `P` (with points outside `P` forming singleton classes). -/
def graphingRel (S : Set G) (P : Set X) : Setoid X :=
  Relation.EqvGen.setoid (fun x y ↦ x ∈ P ∧ y ∈ P ∧ ∃ s ∈ S, s • x = y)

theorem graphingRel_def (S : Set G) (P : Set X) :
    graphingRel S P = Relation.EqvGen.setoid (fun x y ↦ x ∈ P ∧ y ∈ P ∧ ∃ s ∈ S, s • x = y) := rfl

@[simp] theorem graphingRel_apply (S : Set G) (P : Set X) (x y : X) :
    graphingRel S P x y ↔
      Relation.EqvGen (fun u v ↦ u ∈ P ∧ v ∈ P ∧ ∃ s ∈ S, s • u = v) x y := Iff.rfl

/-- If `x ∈ P` and `graphingRel S P x y`, then `y ∈ P`. -/
theorem graphingRel_mem_right_of_mem_left {S : Set G} {P : Set X} {x y : X}
    (hx : x ∈ P) (hxy : graphingRel S P x y) : y ∈ P := by
  have hiff : ∀ u v, graphingRel S P u v → (u ∈ P ↔ v ∈ P) := fun u v h ↦ by
    induction h with
    | rel _ _ hab => exact ⟨fun _ ↦ hab.2.1, fun _ ↦ hab.1⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (hiff x y hxy).1 hx

/-- Points outside `P` have singleton classes under `graphingRel S P`. -/
theorem graphingRel_iff_eq_of_notMem {S : Set G} {P : Set X} {x y : X} (hx : x ∉ P) :
    graphingRel S P x y ↔ x = y := by
  refine ⟨fun hxy ↦ ?_, fun h ↦ h ▸ (graphingRel S P).refl x⟩
  have hboth : ∀ u v, graphingRel S P u v → (u ∉ P → u = v) ∧ (v ∉ P → u = v) := fun u v h ↦ by
    induction h with
    | rel _ _ hab => exact ⟨fun ha ↦ absurd hab.1 ha, fun hb ↦ absurd hab.2.1 hb⟩
    | refl _ => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    | symm _ _ _ ih => exact ⟨fun ha ↦ (ih.2 ha).symm, fun hb ↦ (ih.1 hb).symm⟩
    | trans _ _ _ _ _ ih₁ ih₂ =>
      exact ⟨fun ha ↦ (ih₁.1 ha).trans (ih₂.1 ((ih₁.1 ha) ▸ ha)),
        fun hc ↦ (ih₁.2 ((ih₂.2 hc).symm ▸ hc)).trans (ih₂.2 hc)⟩
  exact (hboth x y hxy).1 hx

end SMulGraphingRel

/-- For a symmetric subset `S ⊆ G`, `graphingRel S P x y` holds iff there is a directed `S`-path
in `P` from `x` to `y`. -/
theorem graphingRel_iff_reflTransGen {G X : Type*} [Group G] [MulAction G X]
    {S : Set G} (hsym : ∀ s ∈ S, s⁻¹ ∈ S) (P : Set X) (x y : X) :
    graphingRel S P x y ↔
      Relation.ReflTransGen (fun u v ↦ u ∈ P ∧ v ∈ P ∧ ∃ s ∈ S, s • u = v) x y :=
  eqvGen_iff_reflTransGen_of_symm
    (by rintro u v ⟨hu, hv, s, hs, rfl⟩; exact ⟨hv, hu, s⁻¹, hsym s hs, inv_smul_smul s u⟩) x y

section MeasurableSMulGraphing

variable {G X : Type*} [Group G] [MeasurableSpace X] [MulAction G X] [MeasurableConstSMul G X]

/-- The partial Borel bijection obtained by restricting the action of `g : G` to points `x ∈ P`
such that `g • x ∈ P`. -/
def PartialBorelEquiv.ofSMulRestrict (g : G) {P : Set X} (hP : MeasurableSet P) :
    PartialBorelEquiv (⊤ : Setoid X) where
  toPartialEquiv :=
    { toFun := fun x ↦ g • x
      invFun := fun x ↦ g⁻¹ • x
      source := P ∩ (fun x ↦ g • x) ⁻¹' P
      target := P ∩ (fun x ↦ g⁻¹ • x) ⁻¹' P
      map_source' := fun _ ⟨hxP, hgxP⟩ ↦ ⟨hgxP, by simpa using hxP⟩
      map_target' := fun _ ⟨hyP, hgyP⟩ ↦ ⟨hgyP, by simpa using hyP⟩
      left_inv' := fun _ _ ↦ inv_smul_smul g _
      right_inv' := fun _ _ ↦ smul_inv_smul g _ }
  measurableSet_source := hP.inter (hP.preimage (measurable_const_smul g))
  measurableSet_target := hP.inter (hP.preimage (measurable_const_smul g⁻¹))
  measurable_toFun := (measurable_const_smul g).comp measurable_subtype_coe
  measurable_invFun := (measurable_const_smul g⁻¹).comp measurable_subtype_coe
  rel_toFun _ _ := trivial

@[simp, grind =] theorem PartialBorelEquiv.source_ofSMulRestrict (g : G) {P : Set X}
    (hP : MeasurableSet P) :
    (PartialBorelEquiv.ofSMulRestrict g hP).source = P ∩ (fun x ↦ g • x) ⁻¹' P := rfl

@[simp, grind =] theorem PartialBorelEquiv.target_ofSMulRestrict (g : G) {P : Set X}
    (hP : MeasurableSet P) :
    (PartialBorelEquiv.ofSMulRestrict g hP).target = P ∩ (fun x ↦ g⁻¹ • x) ⁻¹' P := rfl

@[simp, grind =] theorem PartialBorelEquiv.ofSMulRestrict_apply (g : G) {P : Set X}
    (hP : MeasurableSet P) (x : X) : PartialBorelEquiv.ofSMulRestrict g hP x = g • x := rfl

@[simp, grind =] theorem PartialBorelEquiv.symm_ofSMulRestrict_apply (g : G) {P : Set X}
    (hP : MeasurableSet P) (x : X) :
    (PartialBorelEquiv.ofSMulRestrict g hP).symm x = g⁻¹ • x := rfl

/-- `PartialBorelEquiv.ofSMulRestrict g hP` preserves any `G`-invariant measure `ν`. -/
theorem PartialBorelEquiv.isMeasurePreserving_ofSMulRestrict (ν : Measure X)
    [SMulInvariantMeasure G X ν] (g : G) {P : Set X} (hP : MeasurableSet P) :
    (PartialBorelEquiv.ofSMulRestrict g hP).IsMeasurePreserving ν := fun C _ _ ↦ by
  have himg : (fun x ↦ g • x) '' C = (fun x ↦ g⁻¹ • x) ⁻¹' C := by
    ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx,
      fun hy ↦ ⟨g⁻¹ • y, hy, smul_inv_smul g y⟩⟩
  change ν ((fun x ↦ g • x) '' C) = ν C; rw [himg, measure_preimage_smul]

/-- `PartialBorelEquiv.ofSMulRestrict g hP` preserves the restricted measure `ν.restrict P`. -/
theorem PartialBorelEquiv.isMeasurePreserving_ofSMulRestrict_restrict (ν : Measure X)
    [SMulInvariantMeasure G X ν] (g : G) {P : Set X} (hP : MeasurableSet P) :
    (PartialBorelEquiv.ofSMulRestrict g hP).IsMeasurePreserving (ν.restrict P) := fun C hC hsub ↦ by
  rw [Measure.restrict_apply
      ((PartialBorelEquiv.ofSMulRestrict g hP).measurableSet_image_of_subset_source hC hsub),
    inter_eq_left.2 (by rintro _ ⟨x, hx, rfl⟩; exact (hsub hx).2), Measure.restrict_apply hC,
    inter_eq_left.2 (hsub.trans inter_subset_left)]
  exact PartialBorelEquiv.isMeasurePreserving_ofSMulRestrict ν g hP hC hsub

/-- `graphingRel S P` equals `ofPartialBorelFamily` for `ofSMulRestrict s hP` (`s ∈ S`). -/
theorem graphingRel_eq_ofPartialBorelFamily (S : Set G) {P : Set X} (hP : MeasurableSet P) :
    graphingRel S P =
      ofPartialBorelFamily (fun s : S ↦ PartialBorelEquiv.ofSMulRestrict s.1 hP) := by
  ext x y
  have hr : (fun u v ↦ u ∈ P ∧ v ∈ P ∧ ∃ s ∈ S, s • u = v) =
      (fun u v ↦ ∃ s : S, u ∈ (PartialBorelEquiv.ofSMulRestrict s.1 hP).source ∧
        PartialBorelEquiv.ofSMulRestrict s.1 hP u = v) := by
    funext u v; apply propext
    simp only [PartialBorelEquiv.source_ofSMulRestrict, PartialBorelEquiv.ofSMulRestrict_apply,
      mem_inter_iff, mem_preimage, Subtype.exists]
    exact ⟨fun ⟨hu, hv, s, hs, hsu⟩ ↦ ⟨s, hs, ⟨hu, hsu ▸ hv⟩, hsu⟩,
      fun ⟨s, hs, ⟨hu, hsuP⟩, hsu⟩ ↦ ⟨hu, hsu ▸ hsuP, s, hs, hsu⟩⟩
  simp only [graphingRel_apply, ofPartialBorelFamily_apply, hr]

/-- For countable `S : Set G` and measurable `P : Set X`, `graphingRel S P` preserves `ν`. -/
theorem isMeasurePreserving_graphingRel [MeasurableEq X] (ν : Measure X)
    [SMulInvariantMeasure G X ν] {S : Set G} (hS : S.Countable) {P : Set X}
    (hP : MeasurableSet P) : (graphingRel S P).IsMeasurePreserving ν := by
  have : Countable S := hS.to_subtype; rw [graphingRel_eq_ofPartialBorelFamily S hP]
  exact isMeasurePreserving_ofPartialBorelFamily _ fun s ↦
    PartialBorelEquiv.isMeasurePreserving_ofSMulRestrict ν s.1 hP

/-- For countable `S : Set G` and measurable `P : Set X`, `graphingRel S P` preserves
`ν.restrict P`. -/
theorem isMeasurePreserving_graphingRel_restrict [MeasurableEq X] (ν : Measure X)
    [SMulInvariantMeasure G X ν] {S : Set G} (hS : S.Countable) {P : Set X}
    (hP : MeasurableSet P) : (graphingRel S P).IsMeasurePreserving (ν.restrict P) := by
  have : Countable S := hS.to_subtype; rw [graphingRel_eq_ofPartialBorelFamily S hP]
  exact isMeasurePreserving_ofPartialBorelFamily _ fun s ↦
    PartialBorelEquiv.isMeasurePreserving_ofSMulRestrict_restrict ν s.1 hP

/-- **Mass Transport Principle (`ℝ≥0∞` form) for restricted `S`-graphing on `P`**. -/
theorem lintegral_tsum_massTransport_graphingRel [MeasurableEq X] {ν : Measure X}
    [SMulInvariantMeasure G X ν] {S : Set G} (hS : S.Countable) {P : Set X}
    (hP : MeasurableSet P) {K : X × X → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ x in P, ∑' y : {y : X // graphingRel S P x y}, K (x, y.1) ∂ν =
      ∫⁻ y in P, ∑' x : {x : X // graphingRel S P x y}, K (x.1, y) ∂ν := by
  have : Countable S := hS.to_subtype; rw [graphingRel_eq_ofPartialBorelFamily S hP]
  exact lintegral_tsum_massTransport_ofPartialBorelFamily
    (fun s : S ↦ PartialBorelEquiv.ofSMulRestrict s.1 hP)
    (fun s ↦ PartialBorelEquiv.isMeasurePreserving_ofSMulRestrict_restrict ν s.1 hP) hK

/-- **Mass Transport Principle (`ℝ` form) for restricted `S`-graphing on `P`**. -/
theorem integral_tsum_massTransport_graphingRel [MeasurableEq X] {ν : Measure X}
    [SMulInvariantMeasure G X ν] {S : Set G} (hS : S.Countable) {P : Set X}
    (hP : MeasurableSet P) {K : X × X → ℝ} (hK : Measurable K)
    (hfin : ∫⁻ x in P, ∑' y : {y : X // graphingRel S P x y}, ‖K (x, y.1)‖ₑ ∂ν < ⊤) :
    ∫ x in P, ∑' y : {y : X // graphingRel S P x y}, K (x, y.1) ∂ν =
      ∫ y in P, ∑' x : {x : X // graphingRel S P x y}, K (x.1, y) ∂ν := by
  have : Countable S := hS.to_subtype; rw [graphingRel_eq_ofPartialBorelFamily S hP] at hfin ⊢
  exact integral_tsum_massTransport_ofPartialBorelFamily
    (fun s : S ↦ PartialBorelEquiv.ofSMulRestrict s.1 hP)
    (fun s ↦ PartialBorelEquiv.isMeasurePreserving_ofSMulRestrict_restrict ν s.1 hP) hK hfin

/-- **Finite-component Mass Transport Principle (`ℝ` `Finset.sum` form) for restricted `S`-graphing
on `P`**. -/
theorem integral_sum_massTransport_graphingRel [MeasurableEq X] {ν : Measure X}
    [SMulInvariantMeasure G X ν] {S : Set G} (hS : S.Countable) {P : Set X}
    (hP : MeasurableSet P) (hfin_class : ∀ x : X, {y : X | graphingRel S P x y}.Finite)
    {K : X × X → ℝ} (hK : Measurable K)
    (hfin : ∫⁻ x in P, ∑ y ∈ (hfin_class x).toFinset, ‖K (x, y)‖ₑ ∂ν < ⊤) :
    ∫ x in P, ∑ y ∈ (hfin_class x).toFinset, K (x, y) ∂ν =
      ∫ y in P, ∑ x ∈ (hfin_class y).toFinset, K (x, y) ∂ν := by
  simp_rw [← tsum_equivClass_eq_finset_sum hfin_class _ (fun y ↦ ‖K (_, y)‖ₑ)] at hfin
  simp_rw [← tsum_equivClass_eq_finset_sum hfin_class _ (fun y ↦ K (_, y)),
    ← tsum_equivClass_left_eq_finset_sum hfin_class _ (fun x ↦ K (x, _))]
  exact integral_tsum_massTransport_graphingRel hS hP hK hfin

private lemma exists_countable_cover_orbitRel [Countable G] :
    ∃ θ : ℕ → PartialBorelEquiv (MulAction.orbitRel G X),
      ∀ x y, MulAction.orbitRel G X x y ↔ ∃ n : ℕ, x ∈ (θ n).source ∧ θ n x = y := by
  obtain ⟨γ, hγ⟩ := exists_surjective_nat G
  refine ⟨fun n ↦
    { (PartialBorelEquiv.ofSMulRestrict (γ n) MeasurableSet.univ) with
      rel_toFun := fun x _ ↦ MulAction.mem_orbit_iff.2 ⟨(γ n)⁻¹, inv_smul_smul (γ n) x⟩ },
    fun x y ↦ ?_⟩
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ let ⟨n, hn⟩ := hγ g⁻¹; ⟨n, ⟨trivial, trivial⟩, by
      change γ n • x = y; rw [hn, ← hg, inv_smul_smul]⟩,
    fun ⟨n, _, hxy⟩ ↦ ⟨(γ n)⁻¹, by change γ n • x = y at hxy; rw [← hxy, inv_smul_smul]⟩⟩

/-- **Mass Transport Principle (`ℝ≥0∞` form) for countable group actions**. -/
theorem lintegral_tsum_massTransport_orbitRel [Countable G] [MeasurableEq X]
    {ν : Measure X} [SMulInvariantMeasure G X ν] {K : X × X → ℝ≥0∞} (hK : Measurable K) :
    ∫⁻ x, ∑' y : {y : X // MulAction.orbitRel G X x y}, K (x, y.1) ∂ν =
      ∫⁻ y, ∑' x : {x : X // MulAction.orbitRel G X x y}, K (x.1, y) ∂ν :=
  let ⟨θ, hcov⟩ := exists_countable_cover_orbitRel (G := G) (X := X)
  lintegral_tsum_massTransport (isMeasurePreserving_orbitRel ν) θ hcov hK

/-- **Mass Transport Principle (`ℝ` form) for countable group actions**. -/
theorem integral_tsum_massTransport_orbitRel [Countable G] [MeasurableEq X]
    {ν : Measure X} [SMulInvariantMeasure G X ν] {K : X × X → ℝ} (hK : Measurable K)
    (hfin : ∫⁻ x, ∑' y : {y : X // MulAction.orbitRel G X x y}, ‖K (x, y.1)‖ₑ ∂ν < ⊤) :
    ∫ x, ∑' y : {y : X // MulAction.orbitRel G X x y}, K (x, y.1) ∂ν =
      ∫ y, ∑' x : {x : X // MulAction.orbitRel G X x y}, K (x.1, y) ∂ν :=
  let ⟨θ, hcov⟩ := exists_countable_cover_orbitRel (G := G) (X := X)
  integral_tsum_massTransport (isMeasurePreserving_orbitRel ν) θ hcov hK hfin
end MeasurableSMulGraphing
end RestrictedGroupGraphing
section TurboRokhlin

/-- Characterization of the Turbo-Rokhlin separation condition for a partial Borel bijection:
`A ∩ φ '' (A ∩ φ.source) = {x ∈ A ∩ φ.source | φ x = x}` iff every `x ∈ A ∩ φ.source` with
`φ x ∈ A` is a fixed point of `φ`. -/
theorem PartialBorelEquiv.inter_image_eq_fixed_iff {X : Type*} [MeasurableSpace X] {E : Setoid X}
    (φ : PartialBorelEquiv E) (A : Set X) :
    A ∩ φ '' (A ∩ φ.source) = {x ∈ A ∩ φ.source | φ x = x} ↔
      ∀ x ∈ A ∩ φ.source, φ x ∈ A → φ x = x := by
  constructor
  · intro h x hx hφx
    have hmem : φ x ∈ A ∩ φ '' (A ∩ φ.source) := ⟨hφx, x, hx, rfl⟩
    rw [h] at hmem; exact φ.toPartialEquiv.injOn hmem.1.2 hx.2 hmem.2
  · intro h; ext y; constructor
    · rintro ⟨hyA, x, hx, rfl⟩; have hfix := h x hx hyA
      exact ⟨⟨hyA, hfix.symm ▸ hx.2⟩, by simp [hfix]⟩
    · rintro ⟨⟨hyA, hyS⟩, hfix⟩; exact ⟨hyA, y, ⟨hyA, hyS⟩, hfix⟩

private lemma measurableEmbedding_iterate {X : Type*} [MeasurableSpace X] {f : X → X}
    (hf : MeasurableEmbedding f) (n : ℕ) : MeasurableEmbedding f^[n] :=
  Nat.rec MeasurableEmbedding.id (fun _ ih ↦ by simpa only [iterate_succ] using ih.comp hf) n

private lemma pairwise_disjoint_sum_elim {X ι₁ ι₂ : Type*} {P₁ : ι₁ → Set X} {P₂ : ι₂ → Set X}
    {U₁ U₂ : Set X} (h₁ : Pairwise (Disjoint on P₁)) (h₂ : Pairwise (Disjoint on P₂))
    (hs₁ : ∀ i, P₁ i ⊆ U₁) (hs₂ : ∀ j, P₂ j ⊆ U₂) (hU : Disjoint U₁ U₂) :
    Pairwise (Disjoint on Sum.elim P₁ P₂) := by
  rintro (i₁ | j₁) (i₂ | j₂) hne
  · exact h₁ fun h ↦ hne (congrArg Sum.inl h)
  · exact hU.mono (hs₁ i₁) (hs₂ j₂)
  · exact hU.symm.mono (hs₂ j₁) (hs₁ i₂)
  · exact h₂ fun h ↦ hne (congrArg Sum.inr h)

private lemma iUnion_sum_elim {X ι₁ ι₂ : Type*} (P₁ : ι₁ → Set X) (P₂ : ι₂ → Set X) :
    (⋃ k : ι₁ ⊕ ι₂, Sum.elim P₁ P₂ k) = (⋃ i, P₁ i) ∪ (⋃ j, P₂ j) := by ext x; simp [Sum.exists]

private lemma measurable_cantorToIcc : Measurable cantorToIcc :=
  measurable_of_tendsto_metrizable
    (f := fun N b ↦ ∑ n ∈ Finset.range N, (if b n then (1 : ℝ) else 0) / (3 : ℝ) ^ (n + 1))
    (fun _ ↦ Finset.measurable_sum _ fun n _ ↦
      ((measurable_of_countable (fun c : Bool ↦ (if c then (1 : ℝ) else 0))).comp
        (measurable_pi_apply n)).div measurable_const)
    (tendsto_pi_nhds.2 fun b ↦ by
      simpa only [cantorToIcc_def] using (summable_cantorToIcc_term b).hasSum.tendsto_sum_nat)

private def cycleColor (p m : ℕ) : Fin 3 :=
  if m = p - 1 ∧ p % 2 = 1 then 2 else if m % 2 = 0 then 0 else 1

private lemma cycleColor_ne_next {p m : ℕ} (hp : 2 ≤ p) (hm : m < p) :
    cycleColor p m ≠ cycleColor p ((m + 1) % p) := by
  dsimp only [cycleColor]; by_cases hlast : m = p - 1
  · rw [show (m + 1) % p = 0 by rw [show m + 1 = p by omega, Nat.mod_self]]
    by_cases hodd : p % 2 = 1
    · simp [hlast, hodd, show (0 : ℕ) ≠ p - 1 by omega]
    · simp [hodd, show m % 2 = 1 by omega]
  · have hmod : (m + 1) % p = m + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]; split_ifs <;> first | decide | omega

private lemma exists_partition_periodic_three {Z : Type*} [MeasurableSpace Z]
    [MeasurableSpace.CountablySeparated Z] (T : Z ≃ᵐ Z) :
    ∃ A : Fin 3 → Set Z, (∀ c, MeasurableSet (A c)) ∧ Pairwise (Disjoint on A) ∧
      (⋃ c : Fin 3, A c) = Function.periodicPts T \ {z : Z | T z = z} ∧
      ∀ c, ∀ z ∈ A c, T z ∉ A c := by
  obtain ⟨f, hf_meas, hf_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated Z
  let ι : Z → ℝ := cantorToIcc ∘ f
  have hι_meas : Measurable ι := measurable_cantorToIcc.comp hf_meas
  have hι_inj : Injective ι := injective_cantorToIcc.comp hf_inj
  let Yp : ℕ → Set Z := fun p ↦ {z : Z | Function.minimalPeriod T z = p}
  have hYp_meas : ∀ p, 2 ≤ p → MeasurableSet (Yp p) := fun p hp ↦ by
    have heq : Yp p = {z : Z | (T : Z → Z)^[p] z = z} ∩
        ⋂ k : Fin p, ⋂ (_ : 1 ≤ k.1), {z : Z | (T : Z → Z)^[k.1] z ≠ z} := by
      ext z; simp only [Yp, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      refine ⟨fun hmp ↦ ⟨hmp ▸ Function.iterate_minimalPeriod, fun k hk1 ↦
        Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega) (hmp ▸ k.2)⟩,
        fun ⟨hper, hnot⟩ ↦ by_contra fun hne ↦ hnot ⟨Function.minimalPeriod T z, lt_of_le_of_ne
          (Function.IsPeriodicPt.minimalPeriod_le (by omega) hper) hne⟩
          (Function.minimalPeriod_pos_of_mem_periodicPts ⟨p, by omega, hper⟩)
          Function.iterate_minimalPeriod⟩
    rw [heq]; exact (measurableSet_eq_fun (T.measurable.iterate p) measurable_id).inter
      (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
        (measurableSet_eq_fun (T.measurable.iterate k.1) measurable_id).compl)
  let Mp : ℕ → Set Z := fun p ↦ Yp p ∩ ⋂ k : Fin p, {z : Z | ι z ≤ ι ((T : Z → Z)^[k.1] z)}
  have hMp_meas : ∀ p, 2 ≤ p → MeasurableSet (Mp p) := fun p hp ↦ (hYp_meas p hp).inter
    (MeasurableSet.iInter fun k ↦
      measurableSet_le hι_meas (hι_meas.comp (T.measurable.iterate k.1)))
  have hiter_mod : ∀ {p : ℕ} {z : Z}, z ∈ Yp p →
      ∀ n, (T : Z → Z)^[n] z = (T : Z → Z)^[n % p] z := fun {p} {z} hz n ↦ by
    have hmp : Function.minimalPeriod T z = p := hz
    simpa [hmp] using (Function.iterate_mod_minimalPeriod_eq (f := T) (x := z) (n := n)).symm
  have hYp_iter : ∀ {p : ℕ} {z : Z}, 2 ≤ p → z ∈ Yp p → ∀ n, (T : Z → Z)^[n] z ∈ Yp p :=
    fun {p} {z} hp hz n ↦ (Function.minimalPeriod_apply_iterate
      ⟨p, by omega, hz ▸ Function.iterate_minimalPeriod⟩ n).trans hz
  have hMp_disj : ∀ {p}, 2 ≤ p →
      Pairwise (Disjoint on fun k : Fin p ↦ (T : Z → Z)^[k.1] '' Mp p) := fun {p} hp k₁ k₂ hne ↦
    Set.disjoint_left.2 fun _ ⟨w₁, hw₁, h₁⟩ ⟨w₂, hw₂, h₂⟩ ↦ by
      suffices ∀ {a b : Fin p} {u v : Z}, u ∈ Mp p → v ∈ Mp p → a.1 ≤ b.1 →
          (T : Z → Z)^[a.1] u = (T : Z → Z)^[b.1] v → a = b from
        (le_total k₁.1 k₂.1).elim (fun h ↦ hne (this hw₁ hw₂ h (h₁.trans h₂.symm)))
          (fun h ↦ hne (this hw₂ hw₁ h (h₂.trans h₁.symm)).symm)
      intro a b u v hu hv hle hab
      rw [show b.1 = a.1 + (b.1 - a.1) by omega, iterate_add_apply] at hab
      have huv : u = (T : Z → Z)^[b.1 - a.1] v := (T.injective.iterate a.1) hab
      have hvu : v = (T : Z → Z)^[(p - (b.1 - a.1)) % p] u := by
        rw [← hiter_mod hu.1, huv, ← iterate_add_apply,
          show p - (b.1 - a.1) + (b.1 - a.1) = p by omega]
        exact (hv.1 ▸ Function.iterate_minimalPeriod).symm
      obtain rfl : u = v := hι_inj (le_antisymm
        (hvu ▸ mem_iInter.1 hu.2 ⟨(p - (b.1 - a.1)) % p, Nat.mod_lt _ (by omega)⟩)
        (huv ▸ mem_iInter.1 hv.2 ⟨b.1 - a.1, by omega⟩))
      by_contra hne_ab; exact Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (by omega)
        (by rw [hu.1]; omega) huv.symm
  have hYp_cov : ∀ {p}, 2 ≤ p → ⋃ k : Fin p, (T : Z → Z)^[k.1] '' Mp p = Yp p := fun {p} hp ↦ by
    refine Subset.antisymm (iUnion_subset fun k _ ⟨w, hw, h⟩ ↦ h ▸ hYp_iter hp hw.1 k.1)
      fun z hz ↦ ?_
    obtain ⟨k₀, _, hk₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin p))
      (fun k ↦ ι ((T : Z → Z)^[k.1] z)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hwM : (T : Z → Z)^[k₀.1] z ∈ Mp p := ⟨hYp_iter hp hz k₀.1, mem_iInter.2 fun j ↦ by
      change ι ((T : Z → Z)^[k₀.1] z) ≤ ι ((T : Z → Z)^[j.1] ((T : Z → Z)^[k₀.1] z))
      have h2 : (T : Z → Z)^[j.1] ((T : Z → Z)^[k₀.1] z) = (T : Z → Z)^[(j.1 + k₀.1) % p] z := by
        rw [← iterate_add_apply, hiter_mod hz]
      rw [h2]; exact hk₀_min ⟨(j.1 + k₀.1) % p, Nat.mod_lt _ (by omega)⟩ (Finset.mem_univ _)⟩
    refine mem_iUnion.2 ⟨⟨(p - k₀.1) % p, Nat.mod_lt _ (by omega)⟩, (T : Z → Z)^[k₀.1] z, hwM, ?_⟩
    change (T : Z → Z)^[(p - k₀.1) % p] ((T : Z → Z)^[k₀.1] z) = z
    rw [← hiter_mod (hYp_iter hp hz k₀.1), ← iterate_add_apply, show p - k₀.1 + k₀.1 = p by omega]
    exact hz ▸ Function.iterate_minimalPeriod
  let A : Fin 3 → Set Z := fun c ↦
    ⋃ p : ℕ, ⋃ (_ : 2 ≤ p), ⋃ k : Fin p, ⋃ (_ : cycleColor p k.1 = c), (T : Z → Z)^[k.1] '' Mp p
  have hA_disj : Pairwise (Disjoint on A) := fun c₁ c₂ hne ↦ Set.disjoint_left.2 fun z hz₁ hz₂ ↦ by
    simp only [A, mem_iUnion] at hz₁ hz₂
    obtain ⟨p₁, hp₁, k₁, hc₁, w₁, hw₁, rfl⟩ := hz₁; obtain ⟨p₂, hp₂, k₂, hc₂, w₂, hw₂, hEq⟩ := hz₂
    obtain rfl : p₁ = p₂ := (hYp_iter hp₁ hw₁.1 k₁.1).symm.trans (hEq ▸ hYp_iter hp₂ hw₂.1 k₂.1)
    obtain rfl : k₁ = k₂ := by_contra fun hkne ↦
      Set.disjoint_left.1 (hMp_disj hp₁ hkne) ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hEq⟩
    exact hne (hc₁.symm.trans hc₂)
  refine ⟨A, fun c ↦ MeasurableSet.iUnion fun p ↦ MeasurableSet.iUnion fun hp ↦
    MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
      (measurableEmbedding_iterate T.measurableEmbedding k.1).measurableSet_image.2 (hMp_meas p hp),
    hA_disj, ?_, fun c z hz hTz ↦ ?_⟩
  · ext z; simp only [A, mem_iUnion, mem_sdiff, mem_ofPred_eq]; constructor
    · rintro ⟨_, p, hp, k, _, w, hw, rfl⟩
      have hzYp : (T : Z → Z)^[k.1] w ∈ Yp p := hYp_iter hp hw.1 k.1
      have hper : (T : Z → Z)^[p] ((T : Z → Z)^[k.1] w) = (T : Z → Z)^[k.1] w := by
        have h := Function.iterate_minimalPeriod (f := T) (x := (T : Z → Z)^[k.1] w)
        rwa [hzYp] at h
      refine ⟨⟨p, by omega, hper⟩, fun hfix ↦ ?_⟩
      have hp1 : p = 1 :=
        hzYp.symm.trans (Function.minimalPeriod_eq_one_iff_isFixedPt.2 hfix)
      omega
    · rintro ⟨hz_per, hz_nfix⟩
      let p : ℕ := Function.minimalPeriod T z
      have hp_pos := Function.minimalPeriod_pos_of_mem_periodicPts hz_per
      have hp_ne1 : p ≠ 1 := fun hp1 ↦ hz_nfix (Function.minimalPeriod_eq_one_iff_isFixedPt.1 hp1)
      obtain ⟨k, hk⟩ := mem_iUnion.1 (show z ∈ ⋃ k : Fin p, (T : Z → Z)^[k.1] '' Mp p by
        rw [hYp_cov (by omega)]; rfl)
      exact ⟨cycleColor p k.1, p, by omega, k, rfl, hk⟩
  · simp only [A, mem_iUnion] at hz; obtain ⟨p, hp, k, hc, w, hw, rfl⟩ := hz
    let k' : Fin p := ⟨(k.1 + 1) % p, Nat.mod_lt _ (by omega)⟩
    have hTw : T ((T : Z → Z)^[k.1] w) = (T : Z → Z)^[k'.1] w := by
      rw [← iterate_succ_apply' (T : Z → Z) k.1 w, hiter_mod hw.1]
    exact Set.disjoint_left.1 (hA_disj (hc ▸ (cycleColor_ne_next hp k.2).symm))
      (by simp only [A, mem_iUnion]; exact ⟨p, hp, k', rfl, w, hw, hTw.symm⟩) hTz

private lemma exists_partition_aperiodic_two {Z : Type*} [MeasurableSpace Z]
    [MeasurableSpace.CountablySeparated Z] {μ : Measure Z} [IsFiniteMeasure μ]
    (T : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (B : Set Z) (C : Fin 2 → Set Z),
      MeasurableSet B ∧ (∀ j, MeasurableSet (C j)) ∧ (∀ j, Disjoint B (C j)) ∧
      Pairwise (Disjoint on C) ∧ B ∪ ⋃ j : Fin 2, C j = (Function.periodicPts T)ᶜ ∧
      μ B < δ ∧ ∀ j, ∀ z ∈ C j, T z ∉ C j := by
  let Zap : Set Z := (Function.periodicPts T)ᶜ
  have hZap_meas : MeasurableSet Zap := by
    have heq : Function.periodicPts T = ⋃ n : ℕ, {z : Z | (T : Z → Z)^[n + 1] z = z} := by
      ext z; simp only [Function.mem_periodicPts, Function.IsPeriodicPt, Function.IsFixedPt,
        mem_iUnion, mem_ofPred_eq]
      exact ⟨fun ⟨n, hn, h⟩ ↦ ⟨n - 1, by rwa [Nat.sub_add_cancel hn]⟩,
        fun ⟨n, h⟩ ↦ ⟨n + 1, Nat.succ_pos n, h⟩⟩
    exact (heq ▸ MeasurableSet.iUnion fun n ↦
      measurableSet_eq_fun (T.measurable.iterate (n + 1)) measurable_id).compl
  by_cases hZap0 : μ Zap = 0
  · exact ⟨Zap, fun _ ↦ ∅, hZap_meas, fun _ ↦ MeasurableSet.empty, fun _ ↦ disjoint_empty _,
      fun _ _ _ ↦ disjoint_empty _, by simp [Zap], hZap0 ▸ hδ, fun _ _ h ↦ h.elim⟩
  · have hZap_inv : ∀ z : Z, T z ∈ Zap ↔ z ∈ Zap := fun z ↦ by
      simp only [Zap, mem_compl_iff, not_iff_not, Function.mem_periodicPts, Function.IsPeriodicPt,
        Function.IsFixedPt]
      refine ⟨fun ⟨n, hn, hfix⟩ ↦ ⟨n, hn, T.injective ?_⟩, fun ⟨n, hn, hfix⟩ ↦ ⟨n, hn, ?_⟩⟩
      · rw [← iterate_succ_apply' (T : Z → Z) n z, iterate_succ_apply (T : Z → Z) n z]; exact hfix
      · rw [← iterate_succ_apply (T : Z → Z) n z, iterate_succ_apply' (T : Z → Z) n z, hfix]
    let Tap : Zap ≃ᵐ Zap :=
      { toFun := fun z ↦ ⟨T z.1, (hZap_inv z.1).2 z.2⟩
        invFun := fun z ↦ ⟨T.symm z.1, (hZap_inv (T.symm z.1)).1 (by simp [z.2])⟩
        left_inv := fun z ↦ Subtype.ext (T.symm_apply_apply z.1)
        right_inv := fun z ↦ Subtype.ext (T.apply_symm_apply z.1)
        measurable_toFun := Measurable.subtype_mk (T.measurable.comp measurable_subtype_coe)
        measurable_invFun := Measurable.subtype_mk (T.symm.measurable.comp measurable_subtype_coe) }
    have : MeasurableSpace.CountablySeparated Zap :=
      MeasurableSpace.CountablySeparated.of_injective measurable_subtype_coe Subtype.coe_injective
    let emb : MeasurableEmbedding (Subtype.val : Zap → Z) :=
      MeasurableEmbedding.subtype_coe hZap_meas
    let νap : Measure Zap := (μ Zap)⁻¹ • μ.comap (Subtype.val : Zap → Z)
    have : IsProbabilityMeasure νap := ⟨by
      simp only [νap, smul_apply, smul_eq_mul, emb.comap_apply, image_univ, Subtype.range_coe]
      exact ENNReal.inv_mul_cancel hZap0 (measure_ne_top μ Zap)⟩
    have hTap_mp : MeasurePreserving Tap νap νap := by
      refine MeasurePreserving.smul_measure ⟨Tap.measurable, Measure.ext fun S hS ↦ ?_⟩ (μ Zap)⁻¹
      rw [Measure.map_apply Tap.measurable hS, emb.comap_apply, emb.comap_apply]
      have hpre : Subtype.val '' (Tap ⁻¹' S) = T ⁻¹' (Subtype.val '' S) := by
        ext z; refine ⟨by rintro ⟨x, hxS, rfl⟩; exact ⟨Tap x, hxS, rfl⟩,
          by rintro ⟨y, hyS, hTz⟩; have hzZap : z ∈ Zap := (hZap_inv z).1 (hTz.symm ▸ y.2)
             refine ⟨⟨z, hzZap⟩, ?_, rfl⟩
             change Tap ⟨z, hzZap⟩ ∈ S; rwa [show Tap ⟨z, hzZap⟩ = y from Subtype.ext hTz.symm]⟩
      rw [hpre, hT.measure_preimage (emb.measurableSet_image.2 hS).nullMeasurableSet]
    have hTap_aper : IsAperiodic Tap νap :=
      IsAperiodic.of_periodicPts_eq_empty (eq_empty_iff_forall_notMem.2 fun z ⟨n, hn, hfix⟩ ↦ by
        have hiter : ∀ k, ((Tap : Zap → Zap)^[k] z).1 = (T : Z → Z)^[k] z.1 :=
          Nat.rec rfl fun k ih ↦ by rw [iterate_succ_apply', iterate_succ_apply', ← ih]; rfl
        exact z.2 ⟨n, hn, (hiter n).symm.trans (congrArg Subtype.val hfix)⟩)
    obtain ⟨D, hD_meas, hD_disj, hD_err⟩ := MeasureTheory.exists_rokhlin_tower (T := Tap) (μ := νap)
      hTap_mp (N := 2) (by omega) (ENNReal.div_pos hδ.ne' (measure_ne_top μ Zap))
    let C : Fin 2 → Set Z := fun j ↦ Subtype.val '' ((Tap : Zap → Zap)^[j.1] '' D)
    let B : Set Z := Subtype.val '' (univ \ ⋃ j : Fin 2, (Tap : Zap → Zap)^[j.1] '' D)
    have hC1_eq : C 1 = T '' C 0 := by
      rw [show C 0 = Subtype.val '' D by simp [C], show C 1 = Subtype.val '' (Tap '' D) by simp [C]]
      ext z; exact ⟨by rintro ⟨_, ⟨x, hxD, rfl⟩, rfl⟩; exact ⟨x.1, ⟨x, hxD, rfl⟩, rfl⟩,
        by rintro ⟨_, ⟨x, hxD, rfl⟩, rfl⟩; exact ⟨Tap x, ⟨x, hxD, rfl⟩, rfl⟩⟩
    have hC01 : Disjoint (C 0) (C 1) := Set.disjoint_image_of_injective Subtype.coe_injective
      (hD_disj (show (0 : Fin 2) ≠ 1 by decide))
    refine ⟨B, C, emb.measurableSet_image.2 (MeasurableSet.univ.diff (MeasurableSet.iUnion fun j ↦
      (measurableEmbedding_iterate Tap.measurableEmbedding j.1).measurableSet_image.2 hD_meas)),
      fun j ↦ emb.measurableSet_image.2
        ((measurableEmbedding_iterate Tap.measurableEmbedding j.1).measurableSet_image.2 hD_meas),
      fun j ↦ Set.disjoint_image_of_injective Subtype.coe_injective
        (Set.disjoint_left.2 fun _ hxB hxC ↦ hxB.2 (mem_iUnion.2 ⟨j, hxC⟩)),
      fun i j hij ↦ Set.disjoint_image_of_injective Subtype.coe_injective (hD_disj hij), ?_, ?_,
      fun j z hz hTz ↦ ?_⟩
    · ext z; constructor
      · rintro (⟨x, _, rfl⟩ | hU)
        · exact x.2
        · obtain ⟨j, x, _, rfl⟩ := mem_iUnion.1 hU; exact x.2
      · intro hz; by_cases hU : (⟨z, hz⟩ : Zap) ∈ ⋃ j : Fin 2, (Tap : Zap → Zap)^[j.1] '' D
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hU; exact Or.inr (mem_iUnion.2 ⟨j, ⟨z, hz⟩, hj, rfl⟩)
        · exact Or.inl ⟨⟨z, hz⟩, ⟨trivial, hU⟩, rfl⟩
    · have h1 : (μ Zap)⁻¹ * μ B < (μ Zap)⁻¹ * δ := by
        simpa only [νap, smul_apply, smul_eq_mul, emb.comap_apply, B, ENNReal.div_eq_inv_mul]
          using hD_err
      exact lt_of_not_ge fun hge ↦ h1.not_ge (mul_le_mul_right hge _)
    · fin_cases j
      · exact Set.disjoint_left.1 hC01 hTz (hC1_eq ▸ ⟨z, hz, rfl⟩)
      · have hC1_disj : Disjoint (C 1) (T '' C 1) := by
          rw [hC1_eq]; exact Set.disjoint_image_of_injective T.injective (hC1_eq ▸ hC01)
        exact Set.disjoint_left.1 hC1_disj hTz ⟨z, hz, rfl⟩

private lemma exists_partition_six_of_measurableEquiv {Z : Type*} [MeasurableSpace Z]
    [MeasurableSpace.CountablySeparated Z] {μ : Measure Z} [IsFiniteMeasure μ]
    (T : Z ≃ᵐ Z) (hT : MeasurePreserving T μ μ) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (B : Set Z) (A : Fin 6 → Set Z),
      MeasurableSet B ∧ (∀ j, MeasurableSet (A j)) ∧ (∀ j, Disjoint B (A j)) ∧
      Pairwise (Disjoint on A) ∧ B ∪ ⋃ j : Fin 6, A j = univ ∧ μ B < δ ∧
      ∀ j, ∀ z ∈ A j, T z ∈ A j → T z = z := by
  let Zfix : Set Z := {z : Z | T z = z}
  obtain ⟨Aper, hAper_meas, hAper_disj, hAper_union, hAper_sep⟩ := exists_partition_periodic_three T
  obtain ⟨B, Cap, hB_meas, hCap_meas, hBCap, hCap_disj, hZap_cov, hμB, hCap_sep⟩ :=
    exists_partition_aperiodic_two T hT hδ
  have hfix_sub_per : Zfix ⊆ Function.periodicPts T := fun z hz ↦
    ⟨1, Nat.one_pos, by change (T : Z → Z)^[1] z = z; exact hz⟩
  let Pper : Fin 1 ⊕ Fin 3 → Set Z := Sum.elim (fun _ ↦ Zfix) Aper
  have hPper_union : (⋃ k, Pper k) = Function.periodicPts T := by
    rw [iUnion_sum_elim, iUnion_const, hAper_union, union_sdiff_cancel hfix_sub_per]
  let Pall : (Fin 1 ⊕ Fin 3) ⊕ Fin 2 → Set Z := Sum.elim Pper Cap
  have hPall_disj : Pairwise (Disjoint on Pall) := pairwise_disjoint_sum_elim
    (pairwise_disjoint_sum_elim (fun i j h ↦ absurd (Subsingleton.elim i j) h) hAper_disj
      (fun _ ↦ Subset.rfl) (fun c ↦ (subset_iUnion Aper c).trans_eq hAper_union)
      disjoint_sdiff_self_right)
    hCap_disj (fun k ↦ (subset_iUnion Pper k).trans_eq hPper_union)
    (fun j ↦ (subset_iUnion Cap j).trans (subset_union_right.trans_eq hZap_cov))
    disjoint_compl_right
  let e : Fin 6 ≃ (Fin 1 ⊕ Fin 3) ⊕ Fin 2 :=
    (finSumFinEquiv (m := 4) (n := 2)).symm.trans
      (Equiv.sumCongr (finSumFinEquiv (m := 1) (n := 3)).symm (Equiv.refl _))
  refine ⟨B, fun j ↦ Pall (e j), hB_meas, fun j ↦ ?_, fun j ↦ ?_,
    fun j₁ j₂ h ↦ hPall_disj (e.injective.ne h), ?_, hμB, fun j z hz hTz ↦ ?_⟩
  · dsimp only [Pall, Pper]; rcases e j with (_ | c) | k
    · exact measurableSet_eq_fun T.measurable measurable_id
    · exact hAper_meas c
    · exact hCap_meas k
  · dsimp only [Pall, Pper]; rcases e j with (_ | c) | k
    · exact disjoint_compl_left.mono (subset_union_left.trans_eq hZap_cov) hfix_sub_per
    · exact disjoint_compl_left.mono (subset_union_left.trans_eq hZap_cov)
        (((subset_iUnion Aper c).trans_eq hAper_union).trans sdiff_subset)
    · exact hBCap k
  · rw [e.surjective.iUnion_comp Pall, iUnion_sum_elim, hPper_union, ← union_assoc, union_comm B,
      union_assoc, hZap_cov, union_compl_self]
  · dsimp only [Pall, Pper] at hz hTz; rcases h : e j with (_ | c) | k <;> rw [h] at hz hTz
    · exact hz
    · exact absurd hTz (hAper_sep c z hz)
    · exact absurd hTz (hCap_sep k z hz)

/-- **Single-map Turbo-Rokhlin Coloring Lemma**: for a single measure-preserving partial Borel
bijection `φ` on a countably separated finite measure space `(X, ν)` and any `δ > 0`, there exists
a measurable partition `X = B ⊔ ⨆ j : Fin 8, A j` with `ν B < δ` and
`A j ∩ φ '' (A j ∩ φ.source) = {x ∈ A j ∩ φ.source | φ x = x}` for all `j : Fin 8`. -/
theorem exists_partition_turboRokhlin_single {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {ν : Measure X} [IsFiniteMeasure ν]
    (φ : PartialBorelEquiv (⊤ : Setoid X)) (hφ : φ.IsMeasurePreserving ν)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (B : Set X) (A : Fin 8 → Set X),
      MeasurableSet B ∧ (∀ j, MeasurableSet (A j)) ∧
      (∀ j, Disjoint B (A j)) ∧ Pairwise (Disjoint on A) ∧
      B ∪ ⋃ j : Fin 8, A j = univ ∧ ν B < δ ∧
      ∀ j, A j ∩ φ '' (A j ∩ φ.source) = {x ∈ A j ∩ φ.source | φ x = x} := by
  let E : ℕ → Set X := Nat.rec φ.sourceᶜ (fun _ prev ↦ φ.source ∩ φ ⁻¹' prev)
  have hE_meas : ∀ n, MeasurableSet (E n) := Nat.rec φ.measurableSet_source.compl
    fun _ ih ↦ φ.measurableSet_source_inter_preimage ih
  have hE_disj : Pairwise (Disjoint on E) := by
    have haux : ∀ m n, m ≠ n → Disjoint (E m) (E n) := fun m ↦ by
      induction m with
      | zero =>
        rintro (_ | k) hn
        · exact absurd rfl hn
        · exact disjoint_compl_left.mono_right inter_subset_left
      | succ m ih =>
        rintro (_ | k) hn
        · exact (disjoint_compl_left.mono_right inter_subset_left).symm
        · exact Set.disjoint_left.2 fun _ hxm hxk ↦
            Set.disjoint_left.1 (ih k (fun h ↦ hn (congrArg Nat.succ h))) hxm.2 hxk.2
    exact fun m n h ↦ haux m n h
  let Afin : Fin 2 → Set X := fun j ↦ ⋃ n : ℕ, E (2 * n + j.1)
  have hAfin_disj : Pairwise (Disjoint on Afin) := fun i j hij ↦
    Set.disjoint_iUnion_left.2 fun n ↦ Set.disjoint_iUnion_right.2 fun m ↦
      hE_disj (by have := Fin.val_ne_of_ne hij; omega)
  have hAfin_union : (⋃ j : Fin 2, Afin j) = ⋃ n : ℕ, E n := by
    ext x; simp only [Afin, mem_iUnion]
    exact ⟨fun ⟨j, n, hn⟩ ↦ ⟨2 * n + j.1, hn⟩, fun ⟨n, hn⟩ ↦
      ⟨⟨n % 2, Nat.mod_lt _ (by omega)⟩, n / 2, by rwa [Nat.div_add_mod]⟩⟩
  have hAfin_sep : ∀ j : Fin 2, ∀ x ∈ Afin j ∩ φ.source, φ x ∉ Afin j := by
    rintro j x ⟨hxA, hxS⟩ hφx; obtain ⟨n, hxn⟩ := mem_iUnion.1 hxA; fin_cases j
    · cases n with
      | zero => exact hxn hxS
      | succ k =>
        rw [show 2 * (k + 1) + 0 = (2 * k + 1) + 1 by omega] at hxn
        exact Set.disjoint_left.1 (hAfin_disj (show (0 : Fin 2) ≠ 1 by decide))
          hφx (mem_iUnion.2 ⟨k, hxn.2⟩)
    · exact Set.disjoint_left.1 (hAfin_disj (show (0 : Fin 2) ≠ 1 by decide))
        (mem_iUnion.2 ⟨n, hxn.2⟩) hφx
  let Y : Set X := (⋃ n : ℕ, E n)ᶜ
  have hY_meas : MeasurableSet Y := (MeasurableSet.iUnion hE_meas).compl
  have hY_sub_src : Y ⊆ φ.source := fun _ hx ↦ by_contra fun hxS ↦ hx (mem_iUnion.2 ⟨0, hxS⟩)
  have hY_fwd : φ '' Y ⊆ Y := by
    rintro _ ⟨x, hxY, rfl⟩ hmem; obtain ⟨n, hn⟩ := mem_iUnion.1 hmem
    exact hxY (mem_iUnion.2 ⟨n + 1, hY_sub_src hxY, hn⟩)
  let Yseq : ℕ → Set X := Nat.rec Y (fun _ prev ↦ φ '' prev)
  have hYseq_sub : ∀ k, Yseq k ⊆ Y := Nat.rec Subset.rfl fun _ ih ↦ (image_mono ih).trans hY_fwd
  have hYseq_meas : ∀ k, MeasurableSet (Yseq k) := Nat.rec hY_meas fun k ih ↦
    φ.measurableSet_image_of_subset_source ih ((hYseq_sub k).trans hY_sub_src)
  have hYseq_anti : Antitone Yseq :=
    antitone_nat_of_succ_le (Nat.rec hY_fwd fun _ ih ↦ image_mono ih)
  have hYseq_μ : ∀ k, ν (Yseq k) = ν Y := Nat.rec rfl fun k ih ↦
    (hφ (hYseq_meas k) ((hYseq_sub k).trans hY_sub_src)).trans ih
  let Yinf : Set X := ⋂ k : ℕ, Yseq k
  have hYinf_meas : MeasurableSet Yinf := MeasurableSet.iInter hYseq_meas
  have hYinf_sub_Y : Yinf ⊆ Y := iInter_subset Yseq 0
  have hYinf_sub_src : Yinf ⊆ φ.source := hYinf_sub_Y.trans hY_sub_src
  have hYdiff_zero : ν (Y \ Yinf) = 0 := by
    rw [measure_sdiff hYinf_sub_Y hYinf_meas.nullMeasurableSet (measure_ne_top ν Yinf),
      hYseq_anti.measure_iInter (fun k ↦ (hYseq_meas k).nullMeasurableSet)
        ⟨0, measure_ne_top ν Y⟩]; simp [hYseq_μ]
  have hYinf_img : φ '' Yinf = Yinf := Subset.antisymm
    (by rintro _ ⟨x, hx, rfl⟩; refine mem_iInter.2 fun k ↦ ?_; cases k with
      | zero => exact hY_fwd ⟨x, mem_iInter.1 hx 0, rfl⟩
      | succ k => exact ⟨x, mem_iInter.1 hx k, rfl⟩)
    fun y hy ↦ by
      obtain ⟨x₀, hx₀Y, rfl⟩ := mem_iInter.1 hy 1
      refine ⟨x₀, mem_iInter.2 fun k ↦ ?_, rfl⟩
      obtain ⟨x', hx', hEq⟩ := mem_iInter.1 hy (k + 1)
      exact (φ.toPartialEquiv.injOn (hY_sub_src (hYseq_sub k hx')) (hY_sub_src hx₀Y) hEq) ▸ hx'
  have hYinf_sub_tgt : Yinf ⊆ φ.target := fun y hy ↦ by
    rw [← hYinf_img] at hy; obtain ⟨x, hx, rfl⟩ := hy; exact φ.map_source (hYinf_sub_src hx)
  have hYinf_symm : ∀ y : Yinf, φ.symm y.1 ∈ Yinf := fun y ↦ by
    obtain ⟨x, hx, hxy⟩ := hYinf_img.symm.subset y.2; rwa [← hxy, φ.left_inv (hYinf_sub_src hx)]
  let T : Yinf ≃ᵐ Yinf :=
    { toFun := fun x ↦ ⟨φ x.1, hYinf_img.subset ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨φ.symm y.1, hYinf_symm y⟩
      left_inv := fun x ↦ Subtype.ext (φ.left_inv (hYinf_sub_src x.2))
      right_inv := fun y ↦ Subtype.ext (φ.right_inv (hYinf_sub_tgt y.2))
      measurable_toFun := Measurable.subtype_mk (φ.measurable_on_subset_source hYinf_sub_src)
      measurable_invFun := Measurable.subtype_mk (φ.measurable_inv_on_subset_target hYinf_sub_tgt) }
  have : MeasurableSpace.CountablySeparated Yinf :=
    MeasurableSpace.CountablySeparated.of_injective measurable_subtype_coe Subtype.coe_injective
  let emb : MeasurableEmbedding (Subtype.val : Yinf → X) :=
    MeasurableEmbedding.subtype_coe hYinf_meas
  let νinf : Measure Yinf := ν.comap (Subtype.val : Yinf → X)
  have : IsFiniteMeasure νinf := ⟨by
    rw [emb.comap_apply, image_univ, Subtype.range_coe]; exact measure_lt_top ν Yinf⟩
  have hT_mp : MeasurePreserving T νinf νinf := ⟨T.measurable, Measure.ext fun S hS ↦ by
    rw [Measure.map_apply T.measurable hS, emb.comap_apply, emb.comap_apply]
    have hpre_img : φ '' (Subtype.val '' (T ⁻¹' S)) = Subtype.val '' S := by
      ext y; refine ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨T x, hx, rfl⟩,
        by rintro ⟨z, hz, rfl⟩; exact ⟨(T.symm z).1, ⟨T.symm z, by simpa using hz, rfl⟩,
          congrArg Subtype.val (T.apply_symm_apply z)⟩⟩
    rw [← hφ (emb.measurableSet_image.2 (T.measurable hS))
      (by rintro _ ⟨x, _, rfl⟩; exact hYinf_sub_src x.2), hpre_img]⟩
  obtain ⟨Binf, Ainf, hBinf_meas, hAinf_meas, hBAinf, hAAinf, hcov_inf, hνBinf, hsep_inf⟩ :=
    exists_partition_six_of_measurableEquiv T hT_mp hδ
  let B : Set X := (Y \ Yinf) ∪ Subtype.val '' Binf
  let P : Fin 2 ⊕ Fin 6 → Set X := Sum.elim Afin (fun k ↦ Subtype.val '' Ainf k)
  let e : Fin 8 ≃ Fin 2 ⊕ Fin 6 := (finSumFinEquiv (m := 2) (n := 6)).symm
  have hP_disj : Pairwise (Disjoint on P) := pairwise_disjoint_sum_elim hAfin_disj
    (fun i j hij ↦ Set.disjoint_image_of_injective Subtype.coe_injective (hAAinf hij))
    (fun j ↦ (subset_iUnion Afin j).trans_eq hAfin_union)
    (fun k _ ⟨x, _, h⟩ ↦ h ▸ hYinf_sub_Y x.2) disjoint_compl_right
  refine ⟨B, fun j ↦ P (e j),
    (hY_meas.diff hYinf_meas).union (emb.measurableSet_image.2 hBinf_meas),
    fun j ↦ ?_, fun j ↦ ?_, fun j₁ j₂ h ↦ hP_disj (e.injective.ne h), ?_, ?_,
    fun j ↦ (φ.inter_image_eq_fixed_iff _).2 ?_⟩
  · dsimp only [P]; rcases e j with i | k
    · exact MeasurableSet.iUnion fun n ↦ hE_meas _
    · exact emb.measurableSet_image.2 (hAinf_meas k)
  · dsimp only [P]; rcases e j with i | k
    · exact disjoint_compl_left.mono
        (union_subset sdiff_subset (fun _ ⟨x, _, h⟩ ↦ h ▸ hYinf_sub_Y x.2))
        ((subset_iUnion Afin i).trans_eq hAfin_union)
    · exact Disjoint.union_left (Set.disjoint_left.2 fun _ hx ⟨y, _, hy⟩ ↦ hx.2 (hy ▸ y.2))
        (Set.disjoint_image_of_injective Subtype.coe_injective (hBAinf k))
  · have hinf_cov : Subtype.val '' Binf ∪ ⋃ k : Fin 6, Subtype.val '' Ainf k = Yinf := by
      rw [← image_iUnion, ← image_union, hcov_inf, image_univ, Subtype.range_coe]
    rw [e.surjective.iUnion_comp P, iUnion_sum_elim, hAfin_union, union_comm (⋃ n, E n),
      ← union_assoc, union_assoc (Y \ Yinf), hinf_cov, sdiff_union_of_subset hYinf_sub_Y,
      compl_union_self]
  · calc ν B ≤ ν (Y \ Yinf) + ν (Subtype.val '' Binf) := measure_union_le _ _
      _ = νinf Binf := by rw [hYdiff_zero, zero_add, emb.comap_apply]
      _ < δ := hνBinf
  · dsimp only [P]; rcases e j with i | k
    · exact fun x hx hφx ↦ absurd hφx (hAfin_sep i x hx)
    · rintro _ ⟨⟨z, hzA, rfl⟩, _⟩ ⟨w, hwA, hEq⟩
      have hTz : T z ∈ Ainf k := by rwa [show T z = w from Subtype.ext hEq.symm]
      exact congrArg Subtype.val (hsep_inf k z hzA hTz)

private lemma finset_sum_lt_mul_of_lt {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ ⊤) (hf : ∀ i, f i < c) :
    ∑ i : ι, f i < (Fintype.card ι : ℝ≥0∞) * c := by
  have htop : ∀ i : ι, f i ≠ ⊤ := fun i ↦ (lt_of_lt_of_le (hf i) le_top).ne
  have hsum_eq : ∑ i : ι, f i = ((∑ i : ι, (f i).toNNReal : NNReal) : ℝ≥0∞) := by
    push_cast; exact Finset.sum_congr rfl fun i _ ↦ (ENNReal.coe_toNNReal (htop i)).symm
  have hrhs_eq : (Fintype.card ι : ℝ≥0∞) * c = ((∑ _i : ι, c.toNNReal : NNReal) : ℝ≥0∞) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.coe_mul, ENNReal.coe_natCast,
      ENNReal.coe_toNNReal hc]
  rw [hsum_eq, hrhs_eq, ENNReal.coe_lt_coe]
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
    (ENNReal.toNNReal_lt_toNNReal (htop i) hc).2 (hf i)

/-- **Turbo-Rokhlin Coloring Lemma**: for any finite family `(φ_i)_{i ∈ I}` of measure-preserving
partial Borel bijections on a countably separated finite measure space `(X, ν)` and any `δ > 0`,
there exists a finite measurable partition `X = B ⊔ ⨆ j : Fin N, A j` with `ν B < δ` and
`A j ∩ φ i '' (A j ∩ (φ i).source) = {x ∈ A j ∩ (φ i).source | φ i x = x}` for all `i` and `j`. -/
theorem exists_partition_turboRokhlin {X I : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] [Finite I] {ν : Measure X} [IsFiniteMeasure ν]
    (φ : I → PartialBorelEquiv (⊤ : Setoid X)) (hφ : ∀ i, (φ i).IsMeasurePreserving ν)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (N : ℕ) (B : Set X) (A : Fin N → Set X),
      MeasurableSet B ∧ (∀ j, MeasurableSet (A j)) ∧
      (∀ j, Disjoint B (A j)) ∧ Pairwise (Disjoint on A) ∧
      B ∪ ⋃ j : Fin N, A j = univ ∧ ν B < δ ∧
      ∀ i j, A j ∩ φ i '' (A j ∩ (φ i).source) = {x ∈ A j ∩ (φ i).source | φ i x = x} := by
  classical
  have : Fintype I := Fintype.ofFinite I
  by_cases hI : IsEmpty I
  · exact ⟨1, ∅, fun _ ↦ univ, MeasurableSet.empty, fun _ ↦ MeasurableSet.univ,
      fun _ ↦ empty_disjoint _, fun j₁ j₂ h ↦ absurd (Subsingleton.elim j₁ j₂) h,
      by simp [iUnion_const], by simpa using hδ, fun i ↦ isEmptyElim i⟩
  · have : Nonempty I := not_isEmpty_iff.1 hI
    let d : ℕ := Fintype.card I; have hd_pos : 0 < d := Fintype.card_pos
    let δ' : ℝ≥0∞ := if δ = ⊤ then 1 else δ / (d : ℝ≥0∞)
    have hδ' : 0 < δ' := by
      dsimp only [δ']; split_ifs
      · exact zero_lt_one
      · exact ENNReal.div_pos hδ.ne' (ENNReal.natCast_ne_top d)
    choose Bi Ai hBi_meas hAi_meas hBAi hAAi hcov_i hνBi hsep_i using
      fun i ↦ exists_partition_turboRokhlin_single (φ i) (hφ i) hδ'
    let B : Set X := ⋃ i : I, Bi i; let P : (I → Fin 8) → Set X := fun c ↦ ⋂ i : I, Ai i (c i)
    have hPP : Pairwise (Disjoint on P) := fun c₁ c₂ hne ↦ by
      have hex : ∃ i, c₁ i ≠ c₂ i := by by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i, hi⟩ := hex; exact (hAAi i hi).mono (iInter_subset _ i) (iInter_subset _ i)
    have hcov : B ∪ ⋃ c : I → Fin 8, P c = univ := eq_univ_of_forall fun x ↦ by
      by_cases hxB : x ∈ B
      · exact Or.inl hxB
      · choose c hc using fun i ↦ mem_iUnion.1 (((hcov_i i).symm ▸ mem_univ x).resolve_left
          fun hBi ↦ hxB (mem_iUnion.2 ⟨i, hBi⟩))
        exact Or.inr (mem_iUnion.2 ⟨c, mem_iInter.2 hc⟩)
    have hνB : ν B < δ := by
      by_cases htop : δ = ⊤
      · exact htop ▸ measure_lt_top ν B
      · have hδ'_eq : δ' = δ / (d : ℝ≥0∞) := ite_eq_right htop
        calc ν B ≤ ∑ i : I, ν (Bi i) := measure_iUnion_fintype_le ν Bi
          _ < (d : ℝ≥0∞) * (δ / (d : ℝ≥0∞)) := finset_sum_lt_mul_of_lt
              (ENNReal.div_ne_top htop (Nat.cast_ne_zero.2 hd_pos.ne')) (fun i ↦ hδ'_eq ▸ hνBi i)
          _ = δ := ENNReal.mul_div_cancel (Nat.cast_ne_zero.2 hd_pos.ne') (ENNReal.natCast_ne_top d)
    let N : ℕ := Fintype.card (I → Fin 8); let e : Fin N ≃ (I → Fin 8) := (Fintype.equivFin _).symm
    refine ⟨N, B, fun j ↦ P (e j), MeasurableSet.iUnion hBi_meas,
      fun j ↦ MeasurableSet.iInter fun i ↦ hAi_meas i (e j i),
      fun j ↦ Set.disjoint_iUnion_left.2 fun i ↦ (hBAi i (e j i)).mono_right (iInter_subset _ i),
      fun j₁ j₂ h ↦ hPP (e.injective.ne h), by rw [e.surjective.iUnion_comp P, hcov], hνB,
      fun i j ↦ ((φ i).inter_image_eq_fixed_iff _).2 fun x hx hφx ↦
        ((φ i).inter_image_eq_fixed_iff _).1 (hsep_i i (e j i)) x
          ⟨mem_iInter.1 hx.1 i, hx.2⟩ (mem_iInter.1 hφx i)⟩

/-- **Group-action Turbo-Rokhlin Coloring Lemma**: for a measurable measure-preserving group action
of `G` on a countably separated space `(X, ν)`, a measurable finite-measure subset `X₀ ⊆ X`, a
finite subset `S' : Finset G`, and any `δ > 0`, there is a finite measurable partition
`X₀ = B ⊔ ⨆ j : Fin N, A j` with `ν B < δ` and
`A j ∩ (s • ·) '' A j = {x ∈ A j | s • x = x}` for every `j : Fin N` and `s ∈ S'`. -/
theorem exists_partition_smul_turboRokhlin {G X : Type*} [Group G] [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] [MulAction G X] [MeasurableConstSMul G X]
    {ν : Measure X} [SMulInvariantMeasure G X ν] {X₀ : Set X} (hX₀_meas : MeasurableSet X₀)
    (hX₀_fin : ν X₀ < ⊤) (S' : Finset G) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (N : ℕ) (B : Set X) (A : Fin N → Set X),
      MeasurableSet B ∧ (∀ j, MeasurableSet (A j)) ∧
      B ⊆ X₀ ∧ (∀ j, A j ⊆ X₀) ∧
      (∀ j, Disjoint B (A j)) ∧ Pairwise (Disjoint on A) ∧
      B ∪ ⋃ j : Fin N, A j = X₀ ∧ ν B < δ ∧
      ∀ j, ∀ s ∈ S', A j ∩ (fun x ↦ s • x) '' A j = {x ∈ A j | s • x = x} := by
  have : IsFiniteMeasure (ν.restrict X₀) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact hX₀_fin⟩
  let φ : S' → PartialBorelEquiv (⊤ : Setoid X) :=
    fun s ↦ PartialBorelEquiv.ofSMulRestrict s.1 hX₀_meas
  obtain ⟨N, B', A', hB'_meas, hA'_meas, hBA', hAA', hcov', hνB', hsep'⟩ :=
    exists_partition_turboRokhlin φ
      (fun s ↦ PartialBorelEquiv.isMeasurePreserving_ofSMulRestrict_restrict ν s.1 hX₀_meas) hδ
  refine ⟨N, X₀ ∩ B', fun j ↦ X₀ ∩ A' j, hX₀_meas.inter hB'_meas,
    fun j ↦ hX₀_meas.inter (hA'_meas j), inter_subset_left, fun _ ↦ inter_subset_left,
    fun j ↦ (hBA' j).mono inter_subset_right inter_subset_right,
    fun j₁ j₂ h ↦ (hAA' h).mono inter_subset_right inter_subset_right,
    by rw [← inter_iUnion, ← inter_union_distrib_left, hcov', inter_univ],
    by rwa [inter_comm, ← Measure.restrict_apply hB'_meas], fun j s hs ↦ ?_⟩
  ext y; constructor
  · rintro ⟨hyA, x, hxA, rfl⟩
    have hfix : s • x = x := ((φ ⟨s, hs⟩).inter_image_eq_fixed_iff (A' j)).1 (hsep' ⟨s, hs⟩ j) x
      ⟨hxA.2, hxA.1, hyA.1⟩ hyA.2
    exact ⟨hyA, by dsimp only; rw [hfix, hfix]⟩
  · rintro ⟨hyA, hfix⟩; exact ⟨hyA, y, hyA, hfix⟩
end TurboRokhlin
section Witnesses
/-- Positive witness on `Bool`: the bit-flip partial Borel bijection preserves
`Measure.dirac false + Measure.dirac true`. -/
theorem isMeasurePreserving_boolSwap_add_dirac :
    (toPartialBorelEquiv ⟨MeasurableEquiv.ofInvolutive (!·) (fun b ↦ by cases b <;> rfl)
      (measurable_of_countable _), fun _ ↦ trivial⟩ :
      PartialBorelEquiv (⊤ : Setoid Bool)).IsMeasurePreserving
      (Measure.dirac false + Measure.dirac true) :=
  isMeasurePreserving_top_bool.partialBorelEquiv _

/-- Negative witness on `Bool`: the bit-flip partial Borel bijection does not preserve
`Measure.dirac true`. -/
theorem not_isMeasurePreserving_boolSwap_dirac_true :
    ¬ (toPartialBorelEquiv ⟨MeasurableEquiv.ofInvolutive (!·) (fun b ↦ by cases b <;> rfl)
        (measurable_of_countable _), fun _ ↦ trivial⟩ :
        PartialBorelEquiv (⊤ : Setoid Bool)).IsMeasurePreserving (Measure.dirac true) := fun h ↦ by
  have hmeas := h (measurableSet_singleton true) (subset_univ _)
  rw [show (toPartialBorelEquiv ⟨MeasurableEquiv.ofInvolutive (!·) (fun b ↦ by cases b <;> rfl)
        (measurable_of_countable _), fun _ ↦ trivial⟩ : PartialBorelEquiv (⊤ : Setoid Bool)) ''
      ({true} : Set Bool) = {false} by rw [image_singleton]; rfl,
    Measure.dirac_apply' _ (measurableSet_singleton false),
    Measure.dirac_apply' _ (measurableSet_singleton true)] at hmeas; simp at hmeas

/-- Positive and negative witness on `Fin 3`: in the restricted `Equiv.Perm (Fin 3)`-graphing on
`{0, 1}` generated by `Equiv.swap 0 1`, `0` and `1` are related while `0` and `2` are not. -/
theorem graphingRel_fin3_witness :
    graphingRel ({Equiv.swap (0 : Fin 3) 1} : Set (Equiv.Perm (Fin 3))) ({0, 1} : Set (Fin 3)) 0 1 ∧
      ¬ graphingRel ({Equiv.swap (0 : Fin 3) 1} : Set (Equiv.Perm (Fin 3)))
        ({0, 1} : Set (Fin 3)) 0 2 :=
  ⟨Relation.EqvGen.rel 0 1 ⟨by simp, by simp, Equiv.swap 0 1, mem_singleton _, by decide⟩,
    fun h ↦ by simpa using graphingRel_mem_right_of_mem_left (by simp) h⟩

/-- Nontrivial witness for `exists_partition_turboRokhlin_single` on `Bool` with bit-flip. -/
theorem exists_partition_turboRokhlin_bool_witness :
    let φ : PartialBorelEquiv (⊤ : Setoid Bool) :=
      toPartialBorelEquiv ⟨MeasurableEquiv.ofInvolutive (!·) (fun b ↦ by cases b <;> rfl)
        (measurable_of_countable _), fun _ ↦ trivial⟩
    ∃ (B : Set Bool) (A : Fin 8 → Set Bool),
      MeasurableSet B ∧ (∀ j, MeasurableSet (A j)) ∧ (∀ j, Disjoint B (A j)) ∧
      Pairwise (Disjoint on A) ∧ B ∪ ⋃ j : Fin 8, A j = univ ∧
      (Measure.dirac false + Measure.dirac true) B < 1 ∧
      ∀ j, A j ∩ φ '' (A j ∩ φ.source) = {x ∈ A j ∩ φ.source | φ x = x} :=
  exists_partition_turboRokhlin_single _ isMeasurePreserving_boolSwap_add_dirac zero_lt_one
end Witnesses
end Setoid
