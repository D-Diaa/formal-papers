module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.InfiniteDimensionalManifolds.CurtisDobrowolskiMogilski.Models

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import PaperLib.Topology.Manifold.TorunczykCharacterization
import PaperLib.Topology.Manifold.CurtisDobrowolskiMogilski.ConvexCapSet

/-!
# The Curtis–Dobrowolski–Mogilski Theorem on $\sigma$-Compact Convex Sets

This module proves the **Curtis–Dobrowolski–Mogilski theorem**
`TopologicalSpace.curtis_dobrowolski_mogilski` (Curtis, Dobrowolski, and Mogilski, 1984) as a
`@[megatheorem_corollary]` of Toruńczyk's $\ell_2$-characterization
(`PaperLib.TopologicalSpace.torunczyk_ell2_characterization`), classifying pairs
$(\overline{C}, C)$ for $\sigma$-compact convex subsets $C$ of completely metrizable locally convex
real topological vector spaces (Fréchet spaces) $E$. It builds on (and publicly re-exports) the
convex model sets proved under standard Lean axioms in
`PaperLib.Topology.InfiniteDimensionalManifolds.CurtisDobrowolskiMogilski.Models`, together with
the pure standard-Lean-axioms infrastructure in `CapSetUniqueness`, `ConvexDiscreteCells`, and
`ConvexCapSet`:

1. **Per-pair implication, hypothesis sharpness (under standard Lean axioms), and main theorem**:
   `SatisfiesCurtisDobrowolskiMogilskiFor`, Baire-category incompleteness of $\ell_2^f$
   (`not_isCompletelyMetrizableSpace_finiteSupportL2`), completeness sharpness on
   `incompleteModelConvexSet` in $\ell_2^f \times \mathbb{R}^{\mathbb{N}}$, non-local-compactness
   sharpness on `unitCubeSeq` in $\mathbb{R}^{\mathbb{N}}$, $\sigma$-compactness sharpness on
   $\overline{M} \subseteq \ell_2 \times \mathbb{R}^{\mathbb{N}}$ via
   `not_isSigmaCompact_univ_ell2Space`, and the main theorem `curtis_dobrowolski_mogilski`;
2. **Separable closed-subspace reduction (under standard Lean axioms) and unconditional
   `@[megatheorem_corollary]` corollaries**: closed $\mathbb{R}$-linear topological embedding from
   a `Type 0` separable completely metrizable real topological vector space
   (`exists_small_closedLinearEmbedding_of_isSigmaCompact`, preserving local convexity via
   `Topology.IsInducing.locallyConvexSpace`), cross-universe pair, subspace, dense-ambient, and
   infinite-dimensional corollaries, and concrete Fréchet-space corollaries on
   `eventuallyUnitIntervalSeq`.

## Main declarations

- `TopologicalSpace.SatisfiesCurtisDobrowolskiMogilskiFor`,
  `TopologicalSpace.not_isCompletelyMetrizableSpace_finiteSupportL2`,
  `TopologicalSpace.incompleteModelConvexSet`,
  `TopologicalSpace.not_isPairHomeomorphic_closure_incompleteModelConvexSet`,
  `TopologicalSpace.not_satisfiesCurtisDobrowolskiMogilskiFor_incompleteModelConvexSet`,
  `TopologicalSpace.unitCubeSeq_locallyCompact_sharpness`,
  `TopologicalSpace.not_isSigmaCompact_univ_ell2Space`,
  `TopologicalSpace.closureModelConvexSet_not_isSigmaCompact_sharpness`: per-pair implication and
  sharpness counterexamples (under standard Lean axioms) for completeness, non-local-compactness,
  and $\sigma$-compactness.
- `TopologicalSpace.curtis_dobrowolski_mogilski`: universe-polymorphic theorem classifying
  $(\overline{C}, C) \cong (\ell_2 \times Q, \ell_2^f \times Q)$ in Fréchet spaces, proved from
  `PaperLib.TopologicalSpace.torunczyk_ell2_characterization` via `CapSetUniqueness`,
  `ConvexDiscreteCells`, and `ConvexCapSet`.
- `TopologicalSpace.exists_small_closedLinearEmbedding_of_isSigmaCompact`: separable closed-subspace
  reduction from arbitrary universes to `Type 0` (under standard Lean axioms).
- `TopologicalSpace.isPairHomeomorphic_closure_of_isSigmaCompact_convex`,
  `TopologicalSpace.nonempty_subspace_homeomorph_finiteSupportL2_prod_hilbertCube`,
  `TopologicalSpace.isPairHomeomorphic_of_dense_isSigmaCompact_convex`,
  `TopologicalSpace.isPairHomeomorphic_of_not_finiteDimensional_dense_isSigmaCompact_convex`,
  `TopologicalSpace.isPairHomeomorphic_pi_nat_real_eventuallyUnitIntervalSeq`,
  `TopologicalSpace.nonempty_eventuallyUnitIntervalSeq_homeomorph`: unconditional
  `@[megatheorem_corollary]` consequences of `TopologicalSpace.curtis_dobrowolski_mogilski`.
-/

@[expose] public section

open Function Metric Set Topology

universe u

namespace TopologicalSpace

private lemma isSigmaCompact_prod_of_isCompact {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {s : Set X} {t : Set Y} (hs : IsSigmaCompact s) (ht : IsCompact t) :
    IsSigmaCompact (s ×ˢ t) := by
  obtain ⟨F, hFcomp, hFeq⟩ := hs
  refine ⟨fun n ↦ F n ×ˢ t, fun n ↦ (hFcomp n).prod ht, ?_⟩
  rw [← iUnion_prod_const, hFeq]

private lemma locallyCompactSpace_of_prod_left {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T1Space Y] (y₀ : Y) [LocallyCompactSpace (X × Y)] :
    LocallyCompactSpace X := by
  have hclosed : IsClosed ((Set.univ : Set X) ×ˢ ({y₀} : Set Y)) :=
    isClosed_univ.prod isClosed_singleton
  have : LocallyCompactSpace ↥((Set.univ : Set X) ×ˢ ({y₀} : Set Y)) :=
    hclosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let eslice : ↥((Set.univ : Set X) ×ˢ ({y₀} : Set Y)) ≃ₜ X :=
    { toFun := fun p ↦ p.1.1
      invFun := fun x ↦ ⟨(x, y₀), mem_univ x, rfl⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext rfl p.2.2.symm)
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_fst.comp continuous_subtype_val
      continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _ }
  exact eslice.locallyCompactSpace_iff.mp inferInstance

private lemma not_module_finite_vectorSpan_of_image {E₁ E₂ : Type*} [AddCommGroup E₁]
    [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂] (f : E₁ →ₗ[ℝ] E₂) {K₁ : Set E₁} {K₂ : Set E₂}
    (himg : f '' K₁ = K₂) (hinf : ¬ Module.Finite ℝ (vectorSpan ℝ K₂)) :
    ¬ Module.Finite ℝ (vectorSpan ℝ K₁) := by
  intro hfin
  have hmap : Submodule.map f (vectorSpan ℝ K₁) = vectorSpan ℝ K₂ :=
    (f.toAffineMap.map_vectorSpan (s := K₁)).trans (congrArg (vectorSpan ℝ) himg)
  have hfin₂ : Module.Finite ℝ (Submodule.map f (vectorSpan ℝ K₁)) := inferInstance
  rw [hmap] at hfin₂; exact hinf hfin₂

section PropertyAndSharpness

/-- Per-pair Curtis–Dobrowolski–Mogilski implication for $C \subseteq E$: whenever $E$ is locally
convex over $\mathbb{R}$, $C$ is $\sigma$-compact and convex over $\mathbb{R}$, $\overline{C}$ is
not locally compact, and $C$ contains a locally compact convex subset $K$ with infinite-dimensional
affine vector span, $(\overline{C}, C) \cong (\ell_2 \times Q, \ell_2^f \times Q)$. -/
def SatisfiesCurtisDobrowolskiMogilskiFor (E : Type u) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (C : Set E) : Prop :=
  LocallyConvexSpace ℝ E → IsSigmaCompact C → Convex ℝ C →
    ¬ LocallyCompactSpace ↥(closure C) →
    (∃ K : Set E, K ⊆ C ∧ Convex ℝ K ∧ LocallyCompactSpace ↥K ∧
      ¬ Module.Finite ℝ (vectorSpan ℝ K)) →
    IsPairHomeomorphic ↥(closure C) ((Subtype.val : ↥(closure C) → E) ⁻¹' C)
      (ell2Space × HilbertCube) ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ Set.univ)

/-- Definitional characterization of `TopologicalSpace.SatisfiesCurtisDobrowolskiMogilskiFor`. -/
@[grind =]
lemma satisfiesCurtisDobrowolskiMogilskiFor_iff (E : Type u) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (C : Set E) :
    SatisfiesCurtisDobrowolskiMogilskiFor E C ↔
      (LocallyConvexSpace ℝ E → IsSigmaCompact C → Convex ℝ C →
        ¬ LocallyCompactSpace ↥(closure C) →
        (∃ K : Set E, K ⊆ C ∧ Convex ℝ K ∧ LocallyCompactSpace ↥K ∧
          ¬ Module.Finite ℝ (vectorSpan ℝ K)) →
        IsPairHomeomorphic ↥(closure C) ((Subtype.val : ↥(closure C) → E) ⁻¹' C)
          (ell2Space × HilbertCube)
          ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ Set.univ)) := Iff.rfl

/-- Unconditional verification of `TopologicalSpace.SatisfiesCurtisDobrowolskiMogilskiFor` on
`TopologicalSpace.modelConvexSet` inside $\ell_2 \times \mathbb{R}^{\mathbb{N}}$. -/
@[simp]
theorem satisfiesCurtisDobrowolskiMogilskiFor_modelConvexSet :
    SatisfiesCurtisDobrowolskiMogilskiFor (ell2Space × (ℕ → ℝ)) modelConvexSet :=
  fun _ _ _ _ _ ↦ isPairHomeomorphic_closure_modelConvexSet

/-- Unconditional verification of `TopologicalSpace.SatisfiesCurtisDobrowolskiMogilskiFor` on
`TopologicalSpace.modelConvexSetProdUnitInterval` inside
$(\ell_2 \times \mathbb{R}^{\mathbb{N}}) \times \mathbb{R}$. -/
@[simp]
theorem satisfiesCurtisDobrowolskiMogilskiFor_modelConvexSetProdUnitInterval :
    SatisfiesCurtisDobrowolskiMogilskiFor ((ell2Space × (ℕ → ℝ)) × ℝ)
      modelConvexSetProdUnitInterval :=
  fun _ _ _ _ _ ↦ isPairHomeomorphic_closure_modelConvexSetProdUnitInterval

/-- Nontrivial positive witness for `TopologicalSpace.SatisfiesCurtisDobrowolskiMogilskiFor` on
$E = \ell_2 \times \mathbb{R}^{\mathbb{N}}$ and `TopologicalSpace.modelConvexSet`. -/
theorem exists_nontrivial_satisfiesCurtisDobrowolskiMogilskiFor :
    ∃ (E : Type) (instAdd : AddCommGroup E) (instMod : Module ℝ E)
      (tE : TopologicalSpace E) (C : Set E),
      IsTopologicalAddGroup E ∧ ContinuousSMul ℝ E ∧ LocallyConvexSpace ℝ E ∧
      IsCompletelyMetrizableSpace E ∧ Nontrivial E ∧ Nontrivial ↥C ∧
      IsSigmaCompact C ∧ Convex ℝ C ∧ IsAbsoluteRetractForMetrizable ↥(closure C) ∧
      ¬ LocallyCompactSpace ↥(closure C) ∧
      (∃ K : Set E, K ⊆ C ∧ Convex ℝ K ∧ LocallyCompactSpace ↥K ∧
        ¬ Module.Finite ℝ (vectorSpan ℝ K)) ∧
      @SatisfiesCurtisDobrowolskiMogilskiFor E instAdd instMod tE C := by
  obtain ⟨x₁, x₂, hx⟩ := nontrivial_finiteSupportL2
  have h0 : (0 : ℕ → ℝ) ∈ unitCubeSeq :=
    mem_unitCubeSeq_iff.mpr fun _ ↦ left_mem_Icc.mpr zero_le_one
  have hntE : Nontrivial (ell2Space × (ℕ → ℝ)) :=
    ⟨⟨(x₁.1, 0), (x₂.1, 0), fun h ↦ hx (Subtype.ext (congrArg Prod.fst h))⟩⟩
  have hntC : Nontrivial ↥modelConvexSet :=
    ⟨⟨⟨(x₁.1, 0), mem_modelConvexSet_iff.mpr ⟨x₁.2, h0⟩⟩,
      ⟨(x₂.1, 0), mem_modelConvexSet_iff.mpr ⟨x₂.2, h0⟩⟩,
      fun h ↦ hx (Subtype.ext (congrArg (Prod.fst ∘ Subtype.val) h))⟩⟩
  obtain ⟨K, hKC, hKconv, _, hKLC, hKinf⟩ :=
    exists_infiniteDimensional_locallyCompact_subset_modelConvexSet
  exact ⟨ell2Space × (ℕ → ℝ), inferInstance, inferInstance, inferInstance, modelConvexSet,
    inferInstance, inferInstance, inferInstance, inferInstance, hntE, hntC,
    isSigmaCompact_modelConvexSet, convex_modelConvexSet,
    isAbsoluteRetractForMetrizable_closure_modelConvexSet,
    not_locallyCompactSpace_closure_modelConvexSet, ⟨K, hKC, hKconv, hKLC, hKinf⟩,
    satisfiesCurtisDobrowolskiMogilskiFor_modelConvexSet⟩

/-- The product uniform space $\ell_2^f \times \mathbb{R}^{\mathbb{N}}$ is not complete. -/
theorem not_completeSpace_finiteSupportL2_prod_pi_nat_real :
    ¬ CompleteSpace (↥(TauCeti.finiteSupportL2 ℝ) × (ℕ → ℝ)) := by
  intro hcomp
  refine TauCeti.not_completeSpace_finiteSupportL2 ℝ ⟨fun {l} hl ↦ ?_⟩
  have hmap :
      Cauchy (Filter.map (fun x : ↥(TauCeti.finiteSupportL2 ℝ) ↦ (x, (0 : ℕ → ℝ))) l) :=
    hl.map (uniformContinuous_id.prodMk uniformContinuous_const)
  obtain ⟨p, hp⟩ := CompleteSpace.complete hmap
  have hfst : Filter.Tendsto id l (𝓝 p.1) := (continuous_fst.tendsto p).comp hp
  exact ⟨p.1, Filter.tendsto_id'.mp hfst⟩

/-- The product space $\ell_2^f \times \mathbb{R}^{\mathbb{N}}$ admits no complete compatible
metric. -/
theorem not_isCompletelyMetrizableSpace_finiteSupportL2_prod_pi_nat_real :
    ¬ IsCompletelyMetrizableSpace (↥(TauCeti.finiteSupportL2 ℝ) × (ℕ → ℝ)) := by
  intro hCM
  have hleft : Function.LeftInverse Prod.fst
      (fun x : ↥(TauCeti.finiteSupportL2 ℝ) ↦ (x, (0 : ℕ → ℝ))) := fun _ ↦ rfl
  have hclosed : Topology.IsClosedEmbedding
      (fun x : ↥(TauCeti.finiteSupportL2 ℝ) ↦ (x, (0 : ℕ → ℝ))) :=
    hleft.isClosedEmbedding continuous_fst (continuous_id.prodMk continuous_const)
  exact not_isCompletelyMetrizableSpace_finiteSupportL2 hclosed.IsCompletelyMetrizableSpace

/-- Concrete completeness-sharpness convex set $C = \ell_2^f \times [0, 1]^{\mathbb{N}}$ inside the
incomplete locally convex space $E = \ell_2^f \times \mathbb{R}^{\mathbb{N}}$. -/
def incompleteModelConvexSet : Set (↥(TauCeti.finiteSupportL2 ℝ) × (ℕ → ℝ)) :=
  Set.univ ×ˢ unitCubeSeq

/-- Definitional unfolding of `TopologicalSpace.incompleteModelConvexSet`. -/
lemma incompleteModelConvexSet_def : incompleteModelConvexSet = Set.univ ×ˢ unitCubeSeq := rfl

/-- Membership characterization for `TopologicalSpace.incompleteModelConvexSet`. -/
@[simp, grind =]
lemma mem_incompleteModelConvexSet_iff {p : ↥(TauCeti.finiteSupportL2 ℝ) × (ℕ → ℝ)} :
    p ∈ incompleteModelConvexSet ↔ p.2 ∈ unitCubeSeq :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨mem_univ p.1, h⟩⟩

/-- `incompleteModelConvexSet` is $\sigma$-compact in $\ell_2^f \times \mathbb{R}^{\mathbb{N}}$. -/
theorem isSigmaCompact_incompleteModelConvexSet : IsSigmaCompact incompleteModelConvexSet := by
  have hσ_univ : IsSigmaCompact (Set.univ : Set ↥(TauCeti.finiteSupportL2 ℝ)) := by
    obtain ⟨F, hFcomp, hFeq⟩ := isSigmaCompact_finiteSupportL2
    refine ⟨fun n ↦ (Subtype.val : ↥(TauCeti.finiteSupportL2 ℝ) → ell2Space) ⁻¹'
        (F n ∩ (TauCeti.finiteSupportL2 ℝ : Set ell2Space)), fun n ↦ ?_, ?_⟩
    · refine IsInducing.subtypeVal.isCompact_preimage' ?_ ?_
      · rw [inter_eq_left.mpr ((subset_iUnion F n).trans hFeq.subset)]; exact hFcomp n
      · rw [Subtype.range_coe]; exact inter_subset_right
    · ext x
      simp only [mem_iUnion, mem_preimage, mem_inter_iff, SetLike.mem_coe, mem_univ, iff_true]
      have hx : x.1 ∈ (TauCeti.finiteSupportL2 ℝ : Set ell2Space) := x.2
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hFeq.symm ▸ hx)
      exact ⟨n, hn, x.2⟩
  exact isSigmaCompact_prod_of_isCompact hσ_univ isCompact_unitCubeSeq

/-- `TopologicalSpace.incompleteModelConvexSet` is convex over $\mathbb{R}$. -/
theorem convex_incompleteModelConvexSet : Convex ℝ incompleteModelConvexSet :=
  convex_univ.prod convex_unitCubeSeq

/-- `incompleteModelConvexSet` is closed in $\ell_2^f \times \mathbb{R}^{\mathbb{N}}$, so its
closure equals itself. -/
theorem closure_incompleteModelConvexSet :
    closure incompleteModelConvexSet = incompleteModelConvexSet :=
  (isClosed_univ.prod isCompact_unitCubeSeq.isClosed).closure_eq

/-- The closure of `incompleteModelConvexSet` in $\ell_2^f \times \mathbb{R}^{\mathbb{N}}$ lies in
$\mathrm{AR}(\mathcal{M})$. -/
theorem isAbsoluteRetractForMetrizable_closure_incompleteModelConvexSet :
    IsAbsoluteRetractForMetrizable ↥(closure incompleteModelConvexSet) := by
  have h0 : (0 : ℕ → ℝ) ∈ unitCubeSeq :=
    mem_unitCubeSeq_iff.mpr fun _ ↦ left_mem_Icc.mpr zero_le_one
  exact isAbsoluteRetractForMetrizable_of_convex
    (closure_incompleteModelConvexSet.symm ▸ ⟨(0, 0), mem_incompleteModelConvexSet_iff.mpr h0⟩)
    (closure_incompleteModelConvexSet.symm ▸ convex_incompleteModelConvexSet)

/-- The closure of `incompleteModelConvexSet` in $\ell_2^f \times \mathbb{R}^{\mathbb{N}}$ is not
locally compact. -/
theorem not_locallyCompactSpace_closure_incompleteModelConvexSet :
    ¬ LocallyCompactSpace ↥(closure incompleteModelConvexSet) := by
  intro hlc
  have h0 : (0 : ℕ → ℝ) ∈ unitCubeSeq :=
    mem_unitCubeSeq_iff.mpr fun _ ↦ left_mem_Icc.mpr zero_le_one
  let e_cl : ↥(closure incompleteModelConvexSet) ≃ₜ
      ↥(TauCeti.finiteSupportL2 ℝ) × ↥unitCubeSeq :=
    ((Homeomorph.setCongr closure_incompleteModelConvexSet).trans
      (Homeomorph.Set.prod (Set.univ : Set ↥(TauCeti.finiteSupportL2 ℝ)) unitCubeSeq)).trans
      ((Homeomorph.Set.univ ↥(TauCeti.finiteSupportL2 ℝ)).prodCongr
        (Homeomorph.refl ↥unitCubeSeq))
  have : LocallyCompactSpace (↥(TauCeti.finiteSupportL2 ℝ) × ↥unitCubeSeq) :=
    e_cl.locallyCompactSpace_iff.mp hlc
  have : LocallyCompactSpace ↥(TauCeti.finiteSupportL2 ℝ) :=
    locallyCompactSpace_of_prod_left (⟨0, h0⟩ : ↥unitCubeSeq)
  exact not_module_finite_finiteSupportL2 (FiniteDimensional.of_locallyCompactSpace ℝ)

/-- Concrete slice $\{0\} \times [0, 1]^{\mathbb{N}}$ inside `incompleteModelConvexSet`: compact,
convex, and spanning an infinite-dimensional affine subspace over $\mathbb{R}$. -/
theorem incompleteModelSlice_properties :
    {(0 : ↥(TauCeti.finiteSupportL2 ℝ))} ×ˢ unitCubeSeq ⊆ incompleteModelConvexSet ∧
      Convex ℝ ({(0 : ↥(TauCeti.finiteSupportL2 ℝ))} ×ˢ unitCubeSeq) ∧
      IsCompact ({(0 : ↥(TauCeti.finiteSupportL2 ℝ))} ×ˢ unitCubeSeq) ∧
      ¬ Module.Finite ℝ
        (vectorSpan ℝ ({(0 : ↥(TauCeti.finiteSupportL2 ℝ))} ×ˢ unitCubeSeq)) := by
  refine ⟨Set.prod_mono (subset_univ _) Subset.rfl, (convex_singleton 0).prod convex_unitCubeSeq,
    isCompact_singleton.prod isCompact_unitCubeSeq,
    not_module_finite_vectorSpan_of_image (LinearMap.snd ℝ ↥(TauCeti.finiteSupportL2 ℝ) (ℕ → ℝ)) ?_
      not_module_finite_vectorSpan_unitCubeSeq⟩
  exact Set.ext fun y ↦ ⟨fun ⟨_, ⟨_, hy⟩, h⟩ ↦ h ▸ hy, fun hy ↦ ⟨(0, y), ⟨rfl, hy⟩, rfl⟩⟩

/-- `incompleteModelConvexSet` contains a compact convex subset with infinite-dimensional affine
vector span over $\mathbb{R}$. -/
theorem exists_infiniteDimensional_compact_subset_incompleteModelConvexSet :
    ∃ K : Set (↥(TauCeti.finiteSupportL2 ℝ) × (ℕ → ℝ)),
      K ⊆ incompleteModelConvexSet ∧ Convex ℝ K ∧ IsCompact K ∧
        ¬ Module.Finite ℝ (vectorSpan ℝ K) :=
  ⟨{(0 : ↥(TauCeti.finiteSupportL2 ℝ))} ×ˢ unitCubeSeq, incompleteModelSlice_properties⟩

/-- In $E = \ell_2^f \times \mathbb{R}^{\mathbb{N}}$, the closure pair $(\overline{C}^E, C)$ for
`incompleteModelConvexSet` is not pair-homeomorphic to $(\ell_2 \times Q, \ell_2^f \times Q)$. -/
theorem not_isPairHomeomorphic_closure_incompleteModelConvexSet :
    ¬ IsPairHomeomorphic ↥(closure incompleteModelConvexSet)
      ((Subtype.val : ↥(closure incompleteModelConvexSet) →
        ↥(TauCeti.finiteSupportL2 ℝ) × (ℕ → ℝ)) ⁻¹' incompleteModelConvexSet)
      (ell2Space × HilbertCube) ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ Set.univ) := by
  intro hpair
  obtain ⟨e_compl⟩ := hpair.compl.nonempty_subspace_homeomorph
  have hpt : (geometricHalfEll2, hilbertCubeZero) ∈
      ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ (Set.univ : Set HilbertCube))ᶜ :=
    fun hmem ↦ notMem_finiteSupportL2_geometricHalfEll2 hmem.1
  let q := e_compl.symm ⟨(geometricHalfEll2, hilbertCubeZero), hpt⟩
  let x₀ : ↥(TauCeti.finiteSupportL2 ℝ) × (ℕ → ℝ) := q.1.1
  have hcl_mem : x₀ ∈ closure incompleteModelConvexSet := q.1.2
  rw [closure_incompleteModelConvexSet] at hcl_mem
  exact q.2 hcl_mem

/-- Completeness sharpness: `incompleteModelConvexSet` inside $\ell_2^f \times
\mathbb{R}^{\mathbb{N}}$ fails `SatisfiesCurtisDobrowolskiMogilskiFor`. -/
theorem not_satisfiesCurtisDobrowolskiMogilskiFor_incompleteModelConvexSet :
    ¬ SatisfiesCurtisDobrowolskiMogilskiFor (↥(TauCeti.finiteSupportL2 ℝ) × (ℕ → ℝ))
      incompleteModelConvexSet := by
  rw [satisfiesCurtisDobrowolskiMogilskiFor_iff]
  intro hsat
  obtain ⟨hsubK, hconvK, hcompK, hinfK⟩ := incompleteModelSlice_properties
  have : CompactSpace ↥({(0 : ↥(TauCeti.finiteSupportL2 ℝ))} ×ˢ unitCubeSeq) :=
    isCompact_iff_compactSpace.mp hcompK
  exact not_isPairHomeomorphic_closure_incompleteModelConvexSet
    (hsat inferInstance isSigmaCompact_incompleteModelConvexSet convex_incompleteModelConvexSet
      not_locallyCompactSpace_closure_incompleteModelConvexSet
      ⟨_, hsubK, hconvK, inferInstance, hinfK⟩)

/-- Nontrivial negative witness for `SatisfiesCurtisDobrowolskiMogilskiFor`, derived directly from
the concrete completeness-sharpness model `incompleteModelConvexSet` in
$\ell_2^f \times \mathbb{R}^{\mathbb{N}}$. -/
theorem exists_nontrivial_not_satisfiesCurtisDobrowolskiMogilskiFor :
    ∃ (E : Type) (instAdd : AddCommGroup E) (instMod : Module ℝ E)
      (tE : TopologicalSpace E) (C : Set E),
      IsTopologicalAddGroup E ∧ ContinuousSMul ℝ E ∧
      LocallyConvexSpace ℝ E ∧ MetrizableSpace E ∧
      ¬ IsCompletelyMetrizableSpace E ∧ Nontrivial E ∧ Nontrivial ↥C ∧
      IsSigmaCompact C ∧ Convex ℝ C ∧ IsAbsoluteRetractForMetrizable ↥(closure C) ∧
      ¬ LocallyCompactSpace ↥(closure C) ∧
      (∃ K : Set E, K ⊆ C ∧ Convex ℝ K ∧ IsCompact K ∧ LocallyCompactSpace ↥K ∧
        ¬ Module.Finite ℝ (vectorSpan ℝ K)) ∧
      ¬ @SatisfiesCurtisDobrowolskiMogilskiFor E instAdd instMod tE C := by
  have h0 : (0 : ℕ → ℝ) ∈ unitCubeSeq :=
    mem_unitCubeSeq_iff.mpr fun _ ↦ left_mem_Icc.mpr zero_le_one
  have h1 : (fun _ : ℕ ↦ (1 : ℝ)) ∈ unitCubeSeq :=
    mem_unitCubeSeq_iff.mpr fun _ ↦ right_mem_Icc.mpr zero_le_one
  have hntE : Nontrivial (↥(TauCeti.finiteSupportL2 ℝ) × (ℕ → ℝ)) :=
    ⟨⟨(0, 0), (0, fun _ ↦ 1), fun h ↦ zero_ne_one (congrFun (congrArg Prod.snd h) 0)⟩⟩
  have hntC : Nontrivial ↥incompleteModelConvexSet :=
    ⟨⟨⟨(0, 0), mem_incompleteModelConvexSet_iff.mpr h0⟩,
      ⟨(0, fun _ ↦ 1), mem_incompleteModelConvexSet_iff.mpr h1⟩,
      fun h ↦ zero_ne_one (congrFun (congrArg (Prod.snd ∘ Subtype.val) h) 0)⟩⟩
  obtain ⟨hsubK, hconvK, hcompK, hinfK⟩ := incompleteModelSlice_properties
  have : CompactSpace ↥({(0 : ↥(TauCeti.finiteSupportL2 ℝ))} ×ˢ unitCubeSeq) :=
    isCompact_iff_compactSpace.mp hcompK
  exact ⟨↥(TauCeti.finiteSupportL2 ℝ) × (ℕ → ℝ), inferInstance, inferInstance, inferInstance,
    incompleteModelConvexSet, inferInstance, inferInstance, inferInstance, inferInstance,
    not_isCompletelyMetrizableSpace_finiteSupportL2_prod_pi_nat_real, hntE, hntC,
    isSigmaCompact_incompleteModelConvexSet, convex_incompleteModelConvexSet,
    isAbsoluteRetractForMetrizable_closure_incompleteModelConvexSet,
    not_locallyCompactSpace_closure_incompleteModelConvexSet,
    ⟨_, hsubK, hconvK, hcompK, inferInstance, hinfK⟩,
    not_satisfiesCurtisDobrowolskiMogilskiFor_incompleteModelConvexSet⟩

/-- Sharpness of non-local-compactness: in the completely metrizable space
$\mathbb{R}^{\mathbb{N}}$, the compact unit cube $Q_{\mathbb{R}} = [0, 1]^{\mathbb{N}}$ satisfies
every hypothesis of `TopologicalSpace.curtis_dobrowolski_mogilski` except
`¬ LocallyCompactSpace ↥(closure C)`, yet
$(\overline{Q_{\mathbb{R}}}, Q_{\mathbb{R}}) \not\cong (\ell_2 \times Q, \ell_2^f \times Q)$. -/
theorem unitCubeSeq_locallyCompact_sharpness :
    IsSigmaCompact unitCubeSeq ∧ Convex ℝ unitCubeSeq ∧
      IsAbsoluteRetractForMetrizable ↥(closure unitCubeSeq) ∧
      LocallyCompactSpace ↥(closure unitCubeSeq) ∧
      (∃ K : Set (ℕ → ℝ), K ⊆ unitCubeSeq ∧ Convex ℝ K ∧ LocallyCompactSpace ↥K ∧
        ¬ Module.Finite ℝ (vectorSpan ℝ K)) ∧
      ¬ IsPairHomeomorphic ↥(closure unitCubeSeq)
        ((Subtype.val : ↥(closure unitCubeSeq) → (ℕ → ℝ)) ⁻¹' unitCubeSeq)
        (ell2Space × HilbertCube)
        ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ Set.univ) := by
  have hcl : closure unitCubeSeq = unitCubeSeq := isCompact_unitCubeSeq.isClosed.closure_eq
  let e_cl : ↥(closure unitCubeSeq) ≃ₜ HilbertCube :=
    (Homeomorph.setCongr hcl).trans unitCubeSeqHomeomorphHilbertCube
  have hAR : IsAbsoluteRetractForMetrizable ↥(closure unitCubeSeq) :=
    isAbsoluteRetractForMetrizable_hilbertCube.of_homeomorph e_cl.symm
  have hLC : LocallyCompactSpace ↥(closure unitCubeSeq) :=
    e_cl.symm.locallyCompactSpace_iff.mp inferInstance
  have hnotPair :
      ¬ IsPairHomeomorphic ↥(closure unitCubeSeq)
        ((Subtype.val : ↥(closure unitCubeSeq) → (ℕ → ℝ)) ⁻¹' unitCubeSeq)
        (ell2Space × HilbertCube)
        ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ Set.univ) := by
    intro hpair
    obtain ⟨e⟩ := hpair.nonempty_ambient_homeomorph
    have : LocallyCompactSpace (ell2Space × HilbertCube) := e.locallyCompactSpace_iff.mp hLC
    have : LocallyCompactSpace ell2Space := locallyCompactSpace_of_prod_left hilbertCubeZero
    exact not_finiteDimensional_ell2Space (FiniteDimensional.of_locallyCompactSpace ℝ)
  exact ⟨isCompact_unitCubeSeq.isSigmaCompact, convex_unitCubeSeq, hAR, hLC,
    ⟨unitCubeSeq, Subset.rfl, convex_unitCubeSeq, locallyCompactSpace_unitCubeSeq,
      not_module_finite_vectorSpan_unitCubeSeq⟩, hnotPair⟩

/-- Baire-category obstruction: the infinite-dimensional Banach space `TopologicalSpace.ell2Space`
is not $\sigma$-compact. -/
theorem not_isSigmaCompact_univ_ell2Space : ¬ IsSigmaCompact (Set.univ : Set ell2Space) := by
  rintro ⟨F, hFcomp, hFunion⟩
  have hopen : ∀ n : ℕ, IsOpen (F n)ᶜ := fun n ↦ (hFcomp n).isClosed.isOpen_compl
  have hdense : ∀ n : ℕ, Dense (F n)ᶜ := fun n ↦ by
    rw [dense_iff_closure_eq, closure_compl, compl_univ_iff]
    ext x
    simp only [mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨r, hrpos, hrsub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hcb : Metric.closedBall x (r / 2) ⊆ F n :=
      (Metric.closedBall_subset_ball (by linarith)).trans (hrsub.trans interior_subset)
    have hcomp_cb : IsCompact (Metric.closedBall x (r / 2)) :=
      (hFcomp n).of_isClosed_subset Metric.isClosed_closedBall hcb
    exact not_finiteDimensional_ell2Space
      (FiniteDimensional.of_isCompact_closedBall ℝ (half_pos hrpos) hcomp_cb)
  have hd : Dense (⋂ n : ℕ, (F n)ᶜ) := dense_iInter_of_isOpen_nat hopen hdense
  have : Nonempty ell2Space := ⟨0⟩
  obtain ⟨x, hx⟩ := hd.nonempty
  have hmem : x ∈ ⋃ n : ℕ, F n := hFunion.symm ▸ mem_univ x
  obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
  exact mem_iInter.mp hx n hn

/-- Sharpness of $\sigma$-compactness: in the completely metrizable space
$\ell_2 \times \mathbb{R}^{\mathbb{N}}$, the closed convex set
$\overline{M} = \ell_2 \times [0, 1]^{\mathbb{N}}$ (`closure modelConvexSet`) satisfies every
hypothesis of `TopologicalSpace.curtis_dobrowolski_mogilski` except `IsSigmaCompact C`, yet
$(\overline{\overline{M}}, \overline{M}) \not\cong (\ell_2 \times Q, \ell_2^f \times Q)$. -/
theorem closureModelConvexSet_not_isSigmaCompact_sharpness :
    ¬ IsSigmaCompact (closure modelConvexSet) ∧
      Convex ℝ (closure modelConvexSet) ∧
      IsAbsoluteRetractForMetrizable ↥(closure (closure modelConvexSet)) ∧
      ¬ LocallyCompactSpace ↥(closure (closure modelConvexSet)) ∧
      (∃ K : Set (ell2Space × (ℕ → ℝ)), K ⊆ closure modelConvexSet ∧ Convex ℝ K ∧
        LocallyCompactSpace ↥K ∧ ¬ Module.Finite ℝ (vectorSpan ℝ K)) ∧
      ¬ IsPairHomeomorphic ↥(closure (closure modelConvexSet))
        ((Subtype.val : ↥(closure (closure modelConvexSet)) → ell2Space × (ℕ → ℝ)) ⁻¹'
          closure modelConvexSet)
        (ell2Space × HilbertCube)
        ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ Set.univ) := by
  have hnotSigma : ¬ IsSigmaCompact (closure modelConvexSet) := by
    rintro ⟨F, hFcomp, hFunion⟩
    refine not_isSigmaCompact_univ_ell2Space
      ⟨fun n ↦ Prod.fst '' F n, fun n ↦ (hFcomp n).image continuous_fst, ?_⟩
    rw [← image_iUnion, hFunion, closure_modelConvexSet]
    ext x
    have h0 : (0 : ℕ → ℝ) ∈ unitCubeSeq :=
      mem_unitCubeSeq_iff.mpr fun _ ↦ left_mem_Icc.mpr zero_le_one
    exact ⟨fun _ ↦ mem_univ x, fun _ ↦ ⟨(x, 0), ⟨mem_univ x, h0⟩, rfl⟩⟩
  have hAR : IsAbsoluteRetractForMetrizable ↥(closure (closure modelConvexSet)) := by
    rw [closure_closure]
    exact isAbsoluteRetractForMetrizable_closure_modelConvexSet
  have hnotLC : ¬ LocallyCompactSpace ↥(closure (closure modelConvexSet)) := by
    rw [closure_closure]
    exact not_locallyCompactSpace_closure_modelConvexSet
  obtain ⟨K, hKC, hKconv, _, hKLC, hKinf⟩ :=
    exists_infiniteDimensional_locallyCompact_subset_modelConvexSet
  have hnotPair :
      ¬ IsPairHomeomorphic ↥(closure (closure modelConvexSet))
        ((Subtype.val : ↥(closure (closure modelConvexSet)) → ell2Space × (ℕ → ℝ)) ⁻¹'
          closure modelConvexSet)
        (ell2Space × HilbertCube)
        ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ Set.univ) := by
    intro hpair
    obtain ⟨e_compl⟩ := hpair.compl.nonempty_subspace_homeomorph
    have hpt : (geometricHalfEll2, hilbertCubeZero) ∈
        ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ (Set.univ : Set HilbertCube))ᶜ :=
      fun hmem ↦ notMem_finiteSupportL2_geometricHalfEll2 hmem.1
    let q := e_compl.symm ⟨(geometricHalfEll2, hilbertCubeZero), hpt⟩
    let x₀ : ell2Space × (ℕ → ℝ) := q.1.1
    have hcl_mem : x₀ ∈ closure (closure modelConvexSet) := q.1.2
    rw [closure_closure] at hcl_mem
    exact q.2 hcl_mem
  exact ⟨hnotSigma, convex_modelConvexSet.closure, hAR, hnotLC,
    ⟨K, hKC.trans subset_closure, hKconv, hKLC, hKinf⟩, hnotPair⟩

/-- Unconditional joint non-vacuity witness in the Fréchet space $E = \mathbb{R}^{\mathbb{N}}$ via
`TopologicalSpace.eventuallyUnitIntervalSeq` and `TopologicalSpace.unitCubeSeq`. -/
theorem exists_nontrivial_curtisDobrowolskiMogilski_hypotheses :
    ∃ (E : Type) (instAdd : AddCommGroup E) (instMod : Module ℝ E)
      (tE : TopologicalSpace E) (C K : Set E),
      @IsTopologicalAddGroup E tE instAdd.toAddGroup ∧
      @ContinuousSMul ℝ E instMod.toSMul inferInstance tE ∧
      @LocallyConvexSpace ℝ E _ _ instAdd.toAddCommMonoid instMod tE ∧
      IsCompletelyMetrizableSpace E ∧ Nontrivial E ∧ Nontrivial ↥C ∧
      IsSigmaCompact C ∧ Convex ℝ C ∧ IsAbsoluteRetractForMetrizable ↥(closure C) ∧
      ¬ LocallyCompactSpace ↥(closure C) ∧ K ⊆ C ∧ Convex ℝ K ∧ IsCompact K ∧
      LocallyCompactSpace ↥K ∧ ¬ Module.Finite ℝ (vectorSpan ℝ K) := by
  let e_univ : ↥(closure eventuallyUnitIntervalSeq) ≃ₜ (ℕ → ℝ) :=
    (Homeomorph.setCongr closure_eventuallyUnitIntervalSeq).trans (Homeomorph.Set.univ (ℕ → ℝ))
  have hAR : IsAbsoluteRetractForMetrizable ↥(closure eventuallyUnitIntervalSeq) :=
    isAbsoluteRetractForMetrizable_pi_nat_real.of_homeomorph e_univ.symm
  have hnotLC : ¬ LocallyCompactSpace ↥(closure eventuallyUnitIntervalSeq) :=
    fun hlc ↦ not_locallyCompactSpace_pi_nat_real (e_univ.locallyCompactSpace_iff.mp hlc)
  have h0_seq : (0 : ℕ → ℝ) ∈ eventuallyUnitIntervalSeq :=
    unitCubeSeq_subset_eventuallyUnitIntervalSeq
      (mem_unitCubeSeq_iff.mpr fun _ ↦ left_mem_Icc.mpr zero_le_one)
  have h1_seq : (fun _ : ℕ ↦ (1 : ℝ)) ∈ eventuallyUnitIntervalSeq :=
    unitCubeSeq_subset_eventuallyUnitIntervalSeq
      (mem_unitCubeSeq_iff.mpr fun _ ↦ right_mem_Icc.mpr zero_le_one)
  have hntC : Nontrivial ↥eventuallyUnitIntervalSeq :=
    ⟨⟨⟨0, h0_seq⟩, ⟨fun _ ↦ 1, h1_seq⟩,
      fun h ↦ zero_ne_one (congrFun (congrArg Subtype.val h) 0)⟩⟩
  exact ⟨ℕ → ℝ, inferInstance, inferInstance, inferInstance, eventuallyUnitIntervalSeq, unitCubeSeq,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hntC,
    isSigmaCompact_eventuallyUnitIntervalSeq, convex_eventuallyUnitIntervalSeq, hAR, hnotLC,
    unitCubeSeq_subset_eventuallyUnitIntervalSeq, convex_unitCubeSeq, isCompact_unitCubeSeq,
    locallyCompactSpace_unitCubeSeq, not_module_finite_vectorSpan_unitCubeSeq⟩

private lemma separableSpace_subtype_of_isSigmaCompact_metrizable {E : Type u}
    [TopologicalSpace E] [MetrizableSpace E] {C : Set E} (hσ : IsSigmaCompact C) :
    SeparableSpace ↥C := by
  let : MetricSpace E := metrizableSpaceMetric E
  obtain ⟨F, hFcomp, hFeq⟩ := hσ
  have hsep : IsSeparable C := by
    rw [← hFeq]
    refine isSeparable_iUnion.mpr fun n ↦ ?_
    have : CompactSpace ↥(F n) := isCompact_iff_compactSpace.mp (hFcomp n)
    obtain ⟨dn, hdn_cnt, hdn_dense⟩ := exists_countable_dense ↥(F n)
    exact ⟨Subtype.val '' dn, hdn_cnt.image Subtype.val, fun x hx ↦
      image_closure_subset_closure_image continuous_subtype_val ⟨⟨x, hx⟩, hdn_dense ⟨x, hx⟩, rfl⟩⟩
  exact IsSeparable.separableSpace hsep

private lemma separableSpace_closure_of_isSigmaCompact_metrizable {E : Type u}
    [TopologicalSpace E] [MetrizableSpace E] {C : Set E} (hσ : IsSigmaCompact C) :
    SeparableSpace ↥(closure C) := by
  have : SeparableSpace ↥C := separableSpace_subtype_of_isSigmaCompact_metrizable hσ
  obtain ⟨d, hd_cnt, hd_dense⟩ := exists_countable_dense ↥C
  have hsepC : IsSeparable C := ⟨Subtype.val '' d, hd_cnt.image Subtype.val, fun x hx ↦
    image_closure_subset_closure_image continuous_subtype_val ⟨⟨x, hx⟩, hd_dense ⟨x, hx⟩, rfl⟩⟩
  exact hsepC.closure.separableSpace

/-- **The Curtis–Dobrowolski–Mogilski Theorem** (Curtis, Dobrowolski, and Mogilski, 1984,
*Trans. Amer. Math. Soc.* 284, 837–846, Theorem 3.1 / Corollary 3.3): for every completely
metrizable locally convex real topological vector space (Fréchet space) `E : Type u` and every
$\sigma$-compact convex subset $C \subseteq E$ whose closure $\overline{C}$ is not locally compact,
and such that $C$ contains a locally compact convex subset $K \subseteq C$ with
infinite-dimensional affine vector span over $\mathbb{R}$, the closure pair $(\overline{C}, C)$ is
pair-homeomorphic to $(\ell_2 \times Q, \ell_2^f \times Q)$.

Proved from Toruńczyk's $\ell_2$-characterization
(`PaperLib.TopologicalSpace.torunczyk_ell2_characterization`) by establishing the
Dobrowolski–Toruńczyk discrete-cells property for $\overline{C}$ and $\overline{M}$
(`ConvexDiscreteCells`), showing that the images of $C$ and $M$ in $\ell_2$ are compact-absorbing
sets (`ConvexCapSet`), and applying the Bessaga–Pełczyński uniqueness theorem for compact-absorbing
sets in $\ell_2$ (`CapSetUniqueness`).

Local convexity of $E$ (`LocallyConvexSpace ℝ E`) is essential: in a Fréchet space, Dugundji's
theorem yields both $\overline{C}, C \in \mathrm{AR}(\mathcal{M})$ and homotopy density of $C$ in
$\overline{C}$, whereas without local convexity Cauty's (1994) non-AR $\sigma$-compact metric
linear space obstructs $C \in \mathrm{AR}(\mathcal{M})$. -/
@[megatheorem_corollary]
theorem curtis_dobrowolski_mogilski
    (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [IsCompletelyMetrizableSpace E]
    (C : Set E) (hσ : IsSigmaCompact C) (hconv : Convex ℝ C)
    (hnotLC : ¬ LocallyCompactSpace ↥(closure C))
    (hK : ∃ K : Set E, K ⊆ C ∧ Convex ℝ K ∧ LocallyCompactSpace ↥K ∧
      ¬ Module.Finite ℝ (vectorSpan ℝ K)) :
    IsPairHomeomorphic ↥(closure C) ((Subtype.val : ↥(closure C) → E) ⁻¹' C)
      (ell2Space × HilbertCube)
      ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ Set.univ) := by
  open PaperLib.Topology.InfiniteDimensionalManifolds in
  obtain ⟨K, hKC, hKconv, hKLC, hKinf⟩ := hK
  obtain ⟨K₀, hK₀_sub, hK₀_comp, hK₀_conv, hK₀_inf⟩ :=
    exists_compact_convex_not_finite_of_locallyCompact hKconv hKLC hKinf
  have hK₀_ne : K₀.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h; subst h
    rw [vectorSpan_empty] at hK₀_inf; exact hK₀_inf inferInstance
  have hcl_ne : (closure C).Nonempty := hK₀_ne.mono ((hK₀_sub.trans hKC).trans subset_closure)
  have : IsCompletelyMetrizableSpace ↥(closure C) := isClosed_closure.isCompletelyMetrizableSpace
  have : SeparableSpace ↥(closure C) := separableSpace_closure_of_isSigmaCompact_metrizable hσ
  have : PolishSpace ↥(closure C) := inferInstance
  have hAR_C : IsAbsoluteRetractForMetrizable ↥(closure C) :=
    isAbsoluteRetractForMetrizable_of_convex hcl_ne hconv.closure
  have hDisc_C : HasTorunczykDiscreteCellsProperty ↥(closure C) :=
    hasTorunczykDiscreteCellsProperty_of_closed_convex E isClosed_closure hconv.closure hnotLC
  obtain ⟨φ_C⟩ := PaperLib.TopologicalSpace.torunczyk_ell2_characterization ↥(closure C) hAR_C
    hDisc_C
  have hcap_C := isCompactAbsorbingSet_image_of_sigmaCompact_convex hσ hconv (hK₀_sub.trans hKC)
    hK₀_comp hK₀_conv hK₀_inf φ_C
  have : IsCompletelyMetrizableSpace ↥(closure modelConvexSet) :=
    isClosed_closure.isCompletelyMetrizableSpace
  have : SeparableSpace ↥(closure modelConvexSet) :=
    separableSpace_closure_of_isSigmaCompact_metrizable isSigmaCompact_modelConvexSet
  have : PolishSpace ↥(closure modelConvexSet) := inferInstance
  have hDisc_M : HasTorunczykDiscreteCellsProperty ↥(closure modelConvexSet) :=
    hasTorunczykDiscreteCellsProperty_of_closed_convex (ell2Space × (ℕ → ℝ)) isClosed_closure
      convex_modelConvexSet.closure not_locallyCompactSpace_closure_modelConvexSet
  obtain ⟨φ_M⟩ := PaperLib.TopologicalSpace.torunczyk_ell2_characterization
    ↥(closure modelConvexSet) isAbsoluteRetractForMetrizable_closure_modelConvexSet hDisc_M
  obtain ⟨K_M, hK_M_sub, hK_M_conv, hK_M_comp, _, hK_M_inf⟩ :=
    exists_infiniteDimensional_locallyCompact_subset_modelConvexSet
  have hcap_M := isCompactAbsorbingSet_image_of_sigmaCompact_convex isSigmaCompact_modelConvexSet
    convex_modelConvexSet hK_M_sub hK_M_comp hK_M_conv hK_M_inf φ_M
  have hpair_ell2 := isPairHomeomorphic_of_isCompactAbsorbingSet hcap_C hcap_M
  have hpair_C : IsPairHomeomorphic ↥(closure C) ((Subtype.val : ↥(closure C) → E) ⁻¹' C)
      ell2Space (φ_C '' ((Subtype.val : ↥(closure C) → E) ⁻¹' C)) :=
    ⟨φ_C, rfl⟩
  have hpair_M : IsPairHomeomorphic ell2Space
      (φ_M '' ((Subtype.val : ↥(closure modelConvexSet) → ell2Space × (ℕ → ℝ)) ⁻¹'
        modelConvexSet))
      ↥(closure modelConvexSet)
      ((Subtype.val : ↥(closure modelConvexSet) → ell2Space × (ℕ → ℝ)) ⁻¹' modelConvexSet) :=
    IsPairHomeomorphic.symm ⟨φ_M, rfl⟩
  exact ((hpair_C.trans hpair_ell2).trans hpair_M).trans isPairHomeomorphic_closure_modelConvexSet

end PropertyAndSharpness

section ReductionAndCorollaries

private def ratLinearCombSet {E : Type u} [AddCommGroup E] [Module ℝ E] (D₀ : Set E) : Set E :=
  ⋃ n : ℕ, Set.range fun p : (Fin n → ℚ) × (Fin n → D₀) ↦ ∑ i : Fin n, (p.1 i : ℝ) • (p.2 i : E)

private lemma zero_mem_ratLinearCombSet {E : Type u} [AddCommGroup E] [Module ℝ E] (D₀ : Set E) :
    (0 : E) ∈ ratLinearCombSet D₀ :=
  mem_iUnion.mpr ⟨0, (Fin.elim0, Fin.elim0), Finset.sum_empty⟩

private lemma subset_ratLinearCombSet {E : Type u} [AddCommGroup E] [Module ℝ E] (D₀ : Set E) :
    D₀ ⊆ ratLinearCombSet D₀ := fun x hx ↦
  mem_iUnion.mpr ⟨1, (fun _ ↦ 1, fun _ ↦ ⟨x, hx⟩), by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Rat.cast_one, one_smul,
      Finset.sum_singleton]⟩

private lemma add_mem_ratLinearCombSet {E : Type u} [AddCommGroup E] [Module ℝ E] {D₀ : Set E}
    {x y : E} (hx : x ∈ ratLinearCombSet D₀) (hy : y ∈ ratLinearCombSet D₀) :
    x + y ∈ ratLinearCombSet D₀ := by
  obtain ⟨n, ⟨c₁, d₁⟩, rfl⟩ := mem_iUnion.mp hx
  obtain ⟨m, ⟨c₂, d₂⟩, rfl⟩ := mem_iUnion.mp hy
  refine mem_iUnion.mpr ⟨n + m, (Fin.addCases c₁ c₂, Fin.addCases d₁ d₂), ?_⟩
  dsimp only; rw [Fin.sum_univ_add]; simp only [Fin.addCases_left, Fin.addCases_right]

private lemma ratCast_smul_mem_ratLinearCombSet {E : Type u} [AddCommGroup E] [Module ℝ E]
    {D₀ : Set E} (q : ℚ) {x : E} (hx : x ∈ ratLinearCombSet D₀) :
    (q : ℝ) • x ∈ ratLinearCombSet D₀ := by
  obtain ⟨n, ⟨c, d⟩, rfl⟩ := mem_iUnion.mp hx
  refine mem_iUnion.mpr ⟨n, (fun i ↦ q * c i, d), ?_⟩
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Rat.cast_mul, mul_smul]

private lemma countable_ratLinearCombSet {E : Type u} [AddCommGroup E] [Module ℝ E] {D₀ : Set E}
    (hD₀ : D₀.Countable) : (ratLinearCombSet D₀).Countable := by
  have : Countable ↥D₀ := hD₀.to_subtype
  exact countable_iUnion fun _ ↦ countable_range _

private def closedRatLinearSubmodule {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (D₀ : Set E) :
    Submodule ℝ E where
  carrier := closure (ratLinearCombSet D₀)
  zero_mem' := subset_closure (zero_mem_ratLinearCombSet D₀)
  add_mem' {x y} hx hy := by
    have hprod : (x, y) ∈ closure (ratLinearCombSet D₀ ×ˢ ratLinearCombSet D₀) := by
      rw [closure_prod_eq]; exact ⟨hx, hy⟩
    have hsub : (fun p : E × E ↦ p.1 + p.2) '' (ratLinearCombSet D₀ ×ˢ ratLinearCombSet D₀) ⊆
        ratLinearCombSet D₀ := fun _ ⟨⟨_, _⟩, ⟨ha, hb⟩, h⟩ ↦ h ▸ add_mem_ratLinearCombSet ha hb
    exact (closure_mono hsub)
      (image_closure_subset_closure_image continuous_add ⟨(x, y), hprod, rfl⟩)
  smul_mem' r {x} hx := by
    have hprod : (r, x) ∈ closure (Set.range (Rat.cast : ℚ → ℝ) ×ˢ ratLinearCombSet D₀) := by
      rw [closure_prod_eq]; exact ⟨Rat.denseRange_cast r, hx⟩
    have hsub : (fun p : ℝ × E ↦ p.1 • p.2) ''
        (Set.range (Rat.cast : ℚ → ℝ) ×ˢ ratLinearCombSet D₀) ⊆ ratLinearCombSet D₀ := by
      rintro _ ⟨⟨_, y⟩, ⟨⟨q, rfl⟩, hy⟩, rfl⟩; exact ratCast_smul_mem_ratLinearCombSet q hy
    exact (closure_mono hsub)
      (image_closure_subset_closure_image continuous_smul ⟨(r, x), hprod, rfl⟩)

/-- **Separable closed-subspace reduction**: for every completely metrizable real topological vector
space `E : Type u` and $\sigma$-compact subset $C \subseteq E$, there exist a `Type 0` separable
completely metrizable real topological vector space $S$ and a closed $\mathbb{R}$-linear topological
embedding $j_L : S \to_{\mathbb{R}} E$ with $C \subseteq \mathrm{range}(j_L)$. -/
theorem exists_small_closedLinearEmbedding_of_isSigmaCompact
    {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [IsCompletelyMetrizableSpace E]
    {C : Set E} (hσ : IsSigmaCompact C) :
    ∃ (S : Type) (instAdd : AddCommGroup S) (instMod : Module ℝ S)
      (tS : TopologicalSpace S) (jL : S →ₗ[ℝ] E),
      @IsTopologicalAddGroup S tS instAdd.toAddGroup ∧
      @ContinuousSMul ℝ S instMod.toSMul inferInstance tS ∧
      IsCompletelyMetrizableSpace S ∧ SeparableSpace S ∧
      Topology.IsClosedEmbedding jL ∧ C ⊆ Set.range jL := by
  have : SeparableSpace ↥C := separableSpace_subtype_of_isSigmaCompact_metrizable hσ
  obtain ⟨d, hd_cnt, hd_dense⟩ := exists_countable_dense ↥C
  let D₀ : Set E := Subtype.val '' d
  let E₀ : Submodule ℝ E := closedRatLinearSubmodule D₀
  have hclosed : IsClosed (E₀ : Set E) := isClosed_closure
  have hC_sub : C ⊆ (E₀ : Set E) := fun x hx ↦
    (closure_mono (subset_ratLinearCombSet D₀))
      (image_closure_subset_closure_image continuous_subtype_val ⟨⟨x, hx⟩, hd_dense ⟨x, hx⟩, rfl⟩)
  have : SeparableSpace ↥E₀ := by
    let D' : Set ↥E₀ := (Subtype.val : ↥E₀ → E) ⁻¹' ratLinearCombSet D₀
    refine ⟨⟨D', (countable_ratLinearCombSet (hd_cnt.image Subtype.val)).preimage
      Subtype.coe_injective, fun y ↦ ?_⟩⟩
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    exact (closure_mono (t := Subtype.val '' D') fun x hx ↦
      ⟨(⟨x, subset_closure hx⟩ : ↥E₀), hx, rfl⟩) y.2
  have : IsCompletelyMetrizableSpace ↥E₀ := hclosed.isCompletelyMetrizableSpace
  have : PolishSpace ↥E₀ := inferInstance
  obtain ⟨emb, hemb⟩ := exists_isEmbedding_hilbertCube ↥E₀
  have : Small.{0} ↥E₀ := small_of_injective hemb.injective
  let f : Shrink.{0} ↥E₀ ≃ ↥E₀ := (equivShrink.{0} ↥E₀).symm
  let : AddCommGroup (Shrink.{0} ↥E₀) := f.addCommGroup
  let eAdd : Shrink.{0} ↥E₀ ≃+ ↥E₀ := f.addEquiv
  let : Module ℝ (Shrink.{0} ↥E₀) := eAdd.module ℝ
  let eL : Shrink.{0} ↥E₀ ≃ₗ[ℝ] ↥E₀ := eAdd.linearEquiv ℝ
  let tE₀ : TopologicalSpace ↥E₀ := inferInstance
  let : TopologicalSpace (Shrink.{0} ↥E₀) := tE₀.induced f
  let eT : Shrink.{0} ↥E₀ ≃ₜ ↥E₀ := f.toHomeomorphOfIsInducing ⟨rfl⟩
  have hpol : PolishSpace (Shrink.{0} ↥E₀) := f.polishSpace_induced
  have htag : IsTopologicalAddGroup (Shrink.{0} ↥E₀) := eT.isInducing.isTopologicalAddGroup eAdd
  have hcsmul : ContinuousSMul ℝ (Shrink.{0} ↥E₀) := by
    refine ⟨continuous_induced_rng.mpr ?_⟩
    have hfn : (f ∘ fun p : ℝ × Shrink.{0} ↥E₀ ↦ p.1 • p.2) = fun p ↦ p.1 • eT p.2 :=
      funext fun p ↦ eL.map_smul p.1 p.2
    rw [hfn]; exact continuous_fst.smul (eT.continuous.comp continuous_snd)
  let jL : Shrink.{0} ↥E₀ →ₗ[ℝ] E := E₀.subtype.comp eL.toLinearMap
  have hj_closed : Topology.IsClosedEmbedding jL :=
    hclosed.isClosedEmbedding_subtypeVal.comp eT.isClosedEmbedding
  have hrange : Set.range jL = (E₀ : Set E) := Set.ext fun x ↦
    ⟨fun ⟨s, hs⟩ ↦ hs ▸ (eL s).2,
     fun hx ↦ ⟨eL.symm ⟨x, hx⟩, congrArg Subtype.val (eL.apply_symm_apply ⟨x, hx⟩)⟩⟩
  exact ⟨Shrink.{0} ↥E₀, inferInstance, inferInstance, inferInstance, jL,
    htag, hcsmul, hpol.toIsCompletelyMetrizableSpace, inferInstance,
    hj_closed, hrange ▸ hC_sub⟩

private noncomputable def isEmbeddingSubspaceHomeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f)
    {A : Set X} {B : Set Y} (hAB : f '' A = B) : ↥A ≃ₜ ↥B :=
  (hf.comp IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr (by rw [Set.range_comp, Subtype.range_coe, hAB]))

private noncomputable def finiteSupportL2ProdUnivHomeomorph :
    ↥((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ (Set.univ : Set HilbertCube)) ≃ₜ
      ↥(TauCeti.finiteSupportL2 ℝ) × HilbertCube :=
  (Homeomorph.Set.prod (TauCeti.finiteSupportL2 ℝ : Set ell2Space)
    (Set.univ : Set HilbertCube)).trans
    ((Homeomorph.refl ↥(TauCeti.finiteSupportL2 ℝ)).prodCongr (Homeomorph.Set.univ HilbertCube))

/-- **Cross-universe closure-pair corollary**: for any completely metrizable locally convex real
topological vector space (Fréchet space) `E : Type u` and $\sigma$-compact convex subset
$C \subseteq E$ whose closure $\overline{C}$ is not locally compact and containing a locally
compact convex $K$ with infinite-dimensional affine vector span,
$(\overline{C}, C) \cong (\ell_2 \times Q, \ell_2^f \times Q)$. -/
@[megatheorem_corollary]
theorem isPairHomeomorphic_closure_of_isSigmaCompact_convex
    {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [IsCompletelyMetrizableSpace E]
    (C : Set E) (hσ : IsSigmaCompact C) (hconv : Convex ℝ C)
    (hnotLC : ¬ LocallyCompactSpace ↥(closure C))
    (hK : ∃ K : Set E, K ⊆ C ∧ Convex ℝ K ∧ LocallyCompactSpace ↥K ∧
      ¬ Module.Finite ℝ (vectorSpan ℝ K)) :
    IsPairHomeomorphic ↥(closure C) ((Subtype.val : ↥(closure C) → E) ⁻¹' C)
      (ell2Space × HilbertCube) ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ Set.univ) := by
  obtain ⟨S, _, _, _, jL, _, _, _, _, hj_closed, hC_range⟩ :=
    exists_small_closedLinearEmbedding_of_isSigmaCompact hσ
  have : LocallyConvexSpace ℝ S := hj_closed.isInducing.locallyConvexSpace
  obtain ⟨K, hKC, hKconv, hKLC, hKinf⟩ := hK
  let C_S : Set S := jL ⁻¹' C
  let K_S : Set S := jL ⁻¹' K
  have him_C : jL '' C_S = C := image_preimage_eq_of_subset hC_range
  have him_K : jL '' K_S = K := image_preimage_eq_of_subset (hKC.trans hC_range)
  have him_cl : jL '' closure C_S = closure C := by rw [← hj_closed.closure_image_eq C_S, him_C]
  let e_cl : ↥(closure C_S) ≃ₜ ↥(closure C) :=
    isEmbeddingSubspaceHomeomorph hj_closed.isEmbedding him_cl
  let e_K : ↥K_S ≃ₜ ↥K := isEmbeddingSubspaceHomeomorph hj_closed.isEmbedding him_K
  have hσ_S : IsSigmaCompact C_S := by
    obtain ⟨F, hFcomp, hFeq⟩ := hσ
    refine ⟨fun n ↦ jL ⁻¹' F n, fun n ↦ hj_closed.isCompact_preimage (hFcomp n), ?_⟩
    rw [← preimage_iUnion, hFeq]
  have hpair_S := curtis_dobrowolski_mogilski S C_S hσ_S
    (hconv.linear_preimage jL)
    (fun hlc ↦ hnotLC (e_cl.locallyCompactSpace_iff.mp hlc))
    ⟨K_S, preimage_mono hKC, hKconv.linear_preimage jL, e_K.locallyCompactSpace_iff.mpr hKLC,
      not_module_finite_vectorSpan_of_image jL him_K hKinf⟩
  have hpre : e_cl ⁻¹' ((Subtype.val : ↥(closure C) → E) ⁻¹' C) =
      (Subtype.val : ↥(closure C_S) → S) ⁻¹' C_S := rfl
  rw [← hpre] at hpair_S
  exact (isPairHomeomorphic_of_homeomorph_left e_cl
    ((Subtype.val : ↥(closure C) → E) ⁻¹' C)
    ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ Set.univ)).mp hpair_S

/-- **Cross-universe subspace-homeomorphism corollary**: under the hypotheses of
`TopologicalSpace.isPairHomeomorphic_closure_of_isSigmaCompact_convex`,
$C \simeq_t \ell_2^f \times Q$. -/
@[megatheorem_corollary]
theorem nonempty_subspace_homeomorph_finiteSupportL2_prod_hilbertCube
    {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [IsCompletelyMetrizableSpace E]
    (C : Set E) (hσ : IsSigmaCompact C) (hconv : Convex ℝ C)
    (hnotLC : ¬ LocallyCompactSpace ↥(closure C))
    (hK : ∃ K : Set E, K ⊆ C ∧ Convex ℝ K ∧ LocallyCompactSpace ↥K ∧
      ¬ Module.Finite ℝ (vectorSpan ℝ K)) :
    Nonempty (↥C ≃ₜ ↥(TauCeti.finiteSupportL2 ℝ) × HilbertCube) := by
  have hpair := isPairHomeomorphic_closure_of_isSigmaCompact_convex C hσ hconv hnotLC hK
  obtain ⟨e_sub⟩ := hpair.nonempty_subspace_homeomorph
  let e_left : ↥C ≃ₜ ↥((Subtype.val : ↥(closure C) → E) ⁻¹' C) :=
    { toFun := fun x ↦ ⟨⟨x.1, subset_closure x.2⟩, x.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (continuous_subtype_val.subtype_mk fun x ↦ subset_closure x.2).subtype_mk fun x ↦ x.2
      continuous_invFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun y ↦ y.2 }
  exact ⟨(e_left.trans e_sub).trans finiteSupportL2ProdUnivHomeomorph⟩

/-- **Dense-ambient corollary**: if `E : Type u` is a non-locally-compact completely metrizable
locally convex real topological vector space (Fréchet space) and $C \subseteq E$ is a dense
$\sigma$-compact convex subset containing a locally compact convex $K$ with infinite-dimensional
affine vector span, then $(E, C) \cong (\ell_2 \times Q, \ell_2^f \times Q)$. -/
@[megatheorem_corollary]
theorem isPairHomeomorphic_of_dense_isSigmaCompact_convex
    {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [IsCompletelyMetrizableSpace E]
    (C : Set E) (hDense : Dense C) (hσ : IsSigmaCompact C) (hconv : Convex ℝ C)
    (hnotLCE : ¬ LocallyCompactSpace E)
    (hK : ∃ K : Set E, K ⊆ C ∧ Convex ℝ K ∧ LocallyCompactSpace ↥K ∧
      ¬ Module.Finite ℝ (vectorSpan ℝ K)) :
    IsPairHomeomorphic E C (ell2Space × HilbertCube)
      ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ Set.univ) := by
  let e_univ : ↥(closure C) ≃ₜ E :=
    (Homeomorph.setCongr hDense.closure_eq).trans (Homeomorph.Set.univ E)
  have hpair := isPairHomeomorphic_closure_of_isSigmaCompact_convex C hσ hconv
    (fun hlc ↦ hnotLCE (e_univ.locallyCompactSpace_iff.mp hlc)) hK
  exact (isPairHomeomorphic_closure_univ_iff hDense.closure_eq
    ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ Set.univ)).mp hpair

/-- **Infinite-dimensional dense-ambient corollary**: if `E : Type u` is an infinite-dimensional
completely metrizable locally convex real topological vector space (Fréchet space) and
$C \subseteq E$ is a dense $\sigma$-compact convex subset containing a compact convex $K$ with
infinite-dimensional affine vector span, then
$(E, C) \cong (\ell_2 \times Q, \ell_2^f \times Q)$. -/
@[megatheorem_corollary]
theorem isPairHomeomorphic_of_not_finiteDimensional_dense_isSigmaCompact_convex
    {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [IsCompletelyMetrizableSpace E]
    (C : Set E) (hDense : Dense C) (hσ : IsSigmaCompact C) (hconv : Convex ℝ C)
    (hInfE : ¬ FiniteDimensional ℝ E)
    (hK : ∃ K : Set E, K ⊆ C ∧ Convex ℝ K ∧ IsCompact K ∧
      ¬ Module.Finite ℝ (vectorSpan ℝ K)) :
    IsPairHomeomorphic E C (ell2Space × HilbertCube)
      ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ Set.univ) := by
  have hnotLCE : ¬ LocallyCompactSpace E :=
    fun _ ↦ hInfE (FiniteDimensional.of_locallyCompactSpace ℝ)
  obtain ⟨K, hKC, hKconv, hKcomp, hKinf⟩ := hK
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hKcomp
  exact isPairHomeomorphic_of_dense_isSigmaCompact_convex C hDense hσ hconv
    hnotLCE ⟨K, hKC, hKconv, inferInstance, hKinf⟩

/-- Concrete Fréchet-space consequence of `TopologicalSpace.curtis_dobrowolski_mogilski`:
$(\mathbb{R}^{\mathbb{N}}, C_{\infty}) \cong (\ell_2 \times Q, \ell_2^f \times Q)$ for
`TopologicalSpace.eventuallyUnitIntervalSeq`. -/
@[megatheorem_corollary]
theorem isPairHomeomorphic_pi_nat_real_eventuallyUnitIntervalSeq :
    IsPairHomeomorphic (ℕ → ℝ) eventuallyUnitIntervalSeq (ell2Space × HilbertCube)
      ((TauCeti.finiteSupportL2 ℝ : Set ell2Space) ×ˢ Set.univ) :=
  isPairHomeomorphic_of_dense_isSigmaCompact_convex eventuallyUnitIntervalSeq
    dense_eventuallyUnitIntervalSeq isSigmaCompact_eventuallyUnitIntervalSeq
    convex_eventuallyUnitIntervalSeq not_locallyCompactSpace_pi_nat_real
    ⟨unitCubeSeq, unitCubeSeq_subset_eventuallyUnitIntervalSeq, convex_unitCubeSeq,
      locallyCompactSpace_unitCubeSeq, not_module_finite_vectorSpan_unitCubeSeq⟩

/-- Concrete subspace consequence of `TopologicalSpace.curtis_dobrowolski_mogilski`:
`TopologicalSpace.eventuallyUnitIntervalSeq` is homeomorphic to $\ell_2^f \times Q$. -/
@[megatheorem_corollary]
theorem nonempty_eventuallyUnitIntervalSeq_homeomorph :
    Nonempty (↥eventuallyUnitIntervalSeq ≃ₜ ↥(TauCeti.finiteSupportL2 ℝ) × HilbertCube) := by
  obtain ⟨e_sub⟩ :=
    isPairHomeomorphic_pi_nat_real_eventuallyUnitIntervalSeq.nonempty_subspace_homeomorph
  exact ⟨e_sub.trans finiteSupportL2ProdUnivHomeomorph⟩

end ReductionAndCorollaries

end TopologicalSpace
