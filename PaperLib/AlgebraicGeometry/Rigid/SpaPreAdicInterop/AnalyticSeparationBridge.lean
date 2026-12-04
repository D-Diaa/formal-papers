/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Lemmas
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Analytic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.SeparationQuotient

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Set.Image
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Topology.Sets.Opens
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Completion.Homeomorph
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.PadicInt
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basis
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Spectral
import TauCeti.RingTheory.Huber.AdicHom.Completion
import TauCeti.RingTheory.Huber.Normed

/-!
# Analytic Locus, Separation-Quotient, and Pre-Adic Space Bridge

This module develops the unified topological, algebraic, and categorical bridge connecting the
valuation-spectrum analytic locus `Spa(A, A⁺)ᵃ`, its passage to the separated quotient
`A / closure (0)` and completion `Â`, its rational-basis geometry in the spectral space
`Spa(A, A⁺)`, and the intrinsic analytic locus `X_a` of a pre-adic or adic space `X`.

All results are proved under standard Lean axioms.

## Main definitions

* `AlgebraicGeometry.SpaPreAdicInterop.spaAnalyticSubspace`: the analytic locus viewed as a subset
  of `spa Aplus`, i.e., `Subtype.val ⁻¹' spaAnalytic Aplus`.
* `AlgebraicGeometry.SpaPreAdicInterop.spaAnalyticOpens`: the analytic locus as an open subset of
  `spa Aplus` for a Huber ring `A`.
* `AlgebraicGeometry.SpaPreAdicInterop.spaAnalyticSeparationHomeomorph`: the canonical
  homeomorphism between the analytic locus subspace of `Spa(A / closure(0), A⁺ / ...)` and that of
  `Spa(A, A⁺)`.
* `AlgebraicGeometry.SpaPreAdicInterop.spaAnalyticCompletionHomeomorph`: the canonical
  homeomorphism between the analytic locus subspace of `Spa(Â, Â⁺)` and that of `Spa(A, A⁺)` for
  a Huber ring `A`.
* `AlgebraicGeometry.SpaPreAdicInterop.spaAnalyticComap`: the continuous map on analytic locus
  subspaces induced by an adic ring homomorphism.
* `AlgebraicGeometry.SpaPreAdicInterop.preAdicAnalyticLocusOpens`: the open set `X.analyticPoints`
  as an element of `TopologicalSpace.Opens X`.
* `AlgebraicGeometry.SpaPreAdicInterop.preAdicAnalyticLocusHomeomorph`: the
  canonical homeomorphism from the underlying space of `X.analyticLocus` to `↥X.analyticPoints`.
* `presentationLimitAnalyticLocusHomeomorph` and
  `presentationLimitAnalyticLocusSeparationHomeomorph`: homeomorphisms identifying
  `(presentationLimitPreAdicSpace ...).analyticLocus` with `↥(spaAnalyticSubspace Aplus)` and
  with the analytic locus of the separated quotient.

## Main results

* `AlgebraicGeometry.SpaPreAdicInterop.isAnalyticPoint_iff_topNilpotentNonzero`: over a Huber ring,
  a point `v : Spv A` is analytic if and only if there is a topologically nilpotent element `a`
  with `¬ v.toValuativeRel.vle a 0`.
* `AlgebraicGeometry.SpaPreAdicInterop.rationalSubset_subset_spaAnalytic_of_topNilpotent`: every
  rational subset with topologically nilpotent denominator lies inside `spaAnalytic Aplus`.
* `exists_finset_spaRationalFamily_biUnion_eq_inter_spaAnalyticSubspace`: the intersection of any
  rational basis subset (or any compact open subset) with `spaAnalyticSubspace Aplus` is a finite
  union of rational basis sets, hence compact and open.
* `AlgebraicGeometry.SpaPreAdicInterop.preAdicAnalyticLocus_isOpen` and
  `AlgebraicGeometry.SpaPreAdicInterop.preAdicAnalyticLocus_range_isOpen`: openness of the analytic
  locus of a pre-adic space and of the range of its canonical open immersion, together with the
  full comparison with `presentationLimitPreAdicSpace`, `AdicSpace.analyticLocus`, open-immersion
  pullbacks, universal lifts, and the adic-morphism criterion.
* Non-vacuity witnesses for nontrivially normed ultrametric fields (Tate rings with nonempty
  `spaAnalytic = spa`), the `p`-adic integers `ℤ_[2]` (non-Tate Huber ring with nonempty proper
  analytic locus), and discrete `ℤ` (empty analytic locus inside a nonempty adic spectrum).

## References

* T. Wedhorn, *Adic Spaces*, Definition 7.39, Remark 7.40, Lemma 7.46, Proposition 7.48,
  Proposition 7.49, Proposition and Definition 8.36, Remark 8.37, and Proposition 8.39.
* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, §3.
-/

public section

open CategoryTheory TopologicalSpace Topology
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum

namespace AlgebraicGeometry.SpaPreAdicInterop

/-! ### Section 1: Analytic Locus Subspace and Separation-Quotient Homeomorphism -/

section AnalyticSubspace

variable {A : Type*} [CommRing A] [TopologicalSpace A]

/-- The analytic locus of `Spa(A, A⁺)` viewed as a subset of the subspace `spa Aplus`. -/
def spaAnalyticSubspace (Aplus : Subring A) : Set (spa Aplus) :=
  Subtype.val ⁻¹' spaAnalytic Aplus

/-- Unfolding identity for `spaAnalyticSubspace`. -/
theorem spaAnalyticSubspace_def (Aplus : Subring A) :
    spaAnalyticSubspace Aplus = Subtype.val ⁻¹' spaAnalytic Aplus :=
  (rfl)

/-- Membership in `spaAnalyticSubspace Aplus` is analyticity of the underlying valuation. -/
@[simp]
theorem mem_spaAnalyticSubspace_iff (Aplus : Subring A) (v : spa Aplus) :
    v ∈ spaAnalyticSubspace Aplus ↔ IsAnalyticPoint v.1 := by
  rw [spaAnalyticSubspace_def, Set.mem_preimage, mem_spaAnalytic_iff, and_iff_right v.property]

/-- Pushing `spaAnalyticSubspace Aplus` forward along `Subtype.val` recovers `spaAnalytic Aplus`. -/
theorem image_val_spaAnalyticSubspace (Aplus : Subring A) :
    Subtype.val '' spaAnalyticSubspace Aplus = spaAnalytic Aplus := by
  rw [spaAnalyticSubspace_def, Subtype.image_preimage_coe]
  exact Set.inter_eq_right.mpr (spaAnalytic_subset_spa Aplus)

/-- `spaAnalyticSubspace Aplus` is empty if and only if `spaAnalytic Aplus` is empty. -/
theorem spaAnalyticSubspace_eq_empty_iff (Aplus : Subring A) :
    spaAnalyticSubspace Aplus = ∅ ↔ spaAnalytic Aplus = ∅ := by
  rw [spaAnalyticSubspace_def, Subtype.preimage_coe_eq_empty,
    Set.inter_eq_right.mpr (spaAnalytic_subset_spa Aplus)]

/-- `spaAnalyticSubspace Aplus` is nonempty if and only if `spaAnalytic Aplus` is nonempty. -/
theorem spaAnalyticSubspace_nonempty_iff (Aplus : Subring A) :
    (spaAnalyticSubspace Aplus).Nonempty ↔ (spaAnalytic Aplus).Nonempty := by
  rw [Set.nonempty_iff_ne_empty, Set.nonempty_iff_ne_empty,
    not_iff_not, spaAnalyticSubspace_eq_empty_iff]

/-- `spaAnalyticSubspace Aplus = Set.univ` if and only if `spaAnalytic Aplus = spa Aplus`. -/
theorem spaAnalyticSubspace_eq_univ_iff (Aplus : Subring A) :
    spaAnalyticSubspace Aplus = Set.univ ↔ spaAnalytic Aplus = spa Aplus := by
  constructor
  · intro h
    apply Set.Subset.antisymm (spaAnalytic_subset_spa Aplus)
    intro v hv
    have hv' : (⟨v, hv⟩ : spa Aplus) ∈ spaAnalyticSubspace Aplus := by
      rw [h]
      trivial
    exact (mem_spaAnalytic_iff Aplus v).mpr ⟨hv, (mem_spaAnalyticSubspace_iff Aplus _).mp hv'⟩
  · intro h
    ext v
    simp only [mem_spaAnalyticSubspace_iff, Set.mem_univ, iff_true]
    have hv : v.1 ∈ spaAnalytic Aplus := by
      rw [h]
      exact v.property
    exact ((mem_spaAnalytic_iff Aplus v.1).mp hv).2

/-- Over a discrete topological ring, `spaAnalyticSubspace Aplus` is empty. -/
theorem spaAnalyticSubspace_eq_empty_of_discrete [DiscreteTopology A] (Aplus : Subring A) :
    spaAnalyticSubspace Aplus = ∅ := by
  ext v
  simp only [mem_spaAnalyticSubspace_iff, Set.mem_empty_iff_false, iff_false, isAnalyticPoint_def,
    not_not]
  exact isOpen_discrete _

/-- Over a discrete topological ring, `spaAnalytic Aplus` is empty. -/
theorem spaAnalytic_eq_empty_of_discrete [DiscreteTopology A] (Aplus : Subring A) :
    spaAnalytic Aplus = ∅ :=
  (spaAnalyticSubspace_eq_empty_iff Aplus).mp (spaAnalyticSubspace_eq_empty_of_discrete Aplus)

end AnalyticSubspace

section HuberOpenCompact

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]

/-- Over a Huber ring, `spaAnalyticSubspace Aplus` is open in `spa Aplus`. -/
theorem isOpen_spaAnalyticSubspace (Aplus : Subring A) :
    IsOpen (spaAnalyticSubspace Aplus) := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  exact isOpen_val_preimage_spaAnalytic P Aplus

/-- Over a Huber ring, `spaAnalyticSubspace Aplus` is quasi-compact in `spa Aplus`. -/
theorem isCompact_spaAnalyticSubspace (Aplus : Subring A) :
    IsCompact (spaAnalyticSubspace Aplus) := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  exact isCompact_val_preimage_spaAnalytic P Aplus

/-- Over a Huber ring, the subtype `↥(spaAnalyticSubspace Aplus)` is a compact space. -/
theorem compactSpace_spaAnalyticSubspace (Aplus : Subring A) :
    CompactSpace ↥(spaAnalyticSubspace Aplus) :=
  isCompact_iff_compactSpace.mp (isCompact_spaAnalyticSubspace Aplus)

/-- The analytic locus of `Spa(A, A⁺)` as an element of `Opens (spa Aplus)` for a Huber ring. -/
def spaAnalyticOpens (Aplus : Subring A) : Opens (spa Aplus) :=
  ⟨spaAnalyticSubspace Aplus, isOpen_spaAnalyticSubspace Aplus⟩

/-- The underlying set of `spaAnalyticOpens Aplus` is `spaAnalyticSubspace Aplus`. -/
@[simp]
theorem spaAnalyticOpens_coe (Aplus : Subring A) :
    (spaAnalyticOpens Aplus : Set (spa Aplus)) = spaAnalyticSubspace Aplus :=
  (rfl)

/-- Membership in `spaAnalyticOpens Aplus` is analyticity of the underlying valuation. -/
@[simp]
theorem mem_spaAnalyticOpens (Aplus : Subring A) (v : spa Aplus) :
    v ∈ spaAnalyticOpens Aplus ↔ IsAnalyticPoint v.1 :=
  mem_spaAnalyticSubspace_iff Aplus v

end HuberOpenCompact

section SeparationHomeomorph

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

/-- The separated-quotient homeomorphism pulls `spaAnalyticSubspace Aplus` back to
`spaAnalyticSubspace (separationQuotientPlus Aplus)`. -/
@[simp]
theorem spaSeparationQuotientHomeomorph_preimage_spaAnalyticSubspace (Aplus : Subring A) :
    spaSeparationQuotientHomeomorph Aplus ⁻¹' spaAnalyticSubspace Aplus =
      spaAnalyticSubspace (separationQuotientPlus Aplus) :=
  spaSeparationQuotientHomeomorph_preimage_spaAnalytic Aplus

/-- The separated-quotient homeomorphism maps `spaAnalyticSubspace (separationQuotientPlus Aplus)`
onto `spaAnalyticSubspace Aplus`. -/
theorem spaSeparationQuotientHomeomorph_image_spaAnalyticSubspace (Aplus : Subring A) :
    spaSeparationQuotientHomeomorph Aplus '' spaAnalyticSubspace (separationQuotientPlus Aplus) =
      spaAnalyticSubspace Aplus := by
  rw [← spaSeparationQuotientHomeomorph_preimage_spaAnalyticSubspace Aplus,
    Set.image_preimage_eq _ (spaSeparationQuotientHomeomorph Aplus).surjective]

/-- The inverse separated-quotient homeomorphism pulls
`spaAnalyticSubspace (separationQuotientPlus Aplus)` back to `spaAnalyticSubspace Aplus`. -/
theorem spaSeparationQuotientHomeomorph_symm_preimage_spaAnalyticSubspace (Aplus : Subring A) :
    (spaSeparationQuotientHomeomorph Aplus).symm ⁻¹'
        spaAnalyticSubspace (separationQuotientPlus Aplus) =
      spaAnalyticSubspace Aplus := by
  ext v
  have h := Set.ext_iff.mp (spaSeparationQuotientHomeomorph_preimage_spaAnalyticSubspace Aplus)
    ((spaSeparationQuotientHomeomorph Aplus).symm v)
  simp only [Set.mem_preimage, Homeomorph.apply_symm_apply] at h ⊢
  exact h.symm

/-- The inverse separated-quotient homeomorphism maps `spaAnalyticSubspace Aplus` onto
`spaAnalyticSubspace (separationQuotientPlus Aplus)`. -/
theorem spaSeparationQuotientHomeomorph_symm_image_spaAnalyticSubspace (Aplus : Subring A) :
    (spaSeparationQuotientHomeomorph Aplus).symm '' spaAnalyticSubspace Aplus =
      spaAnalyticSubspace (separationQuotientPlus Aplus) := by
  rw [← spaSeparationQuotientHomeomorph_symm_preimage_spaAnalyticSubspace Aplus,
    Set.image_preimage_eq _ (spaSeparationQuotientHomeomorph Aplus).symm.surjective]

/-- **Canonical separated-quotient homeomorphism on analytic loci**: pullback along
`A → A / closure (0)` restricts to a homeomorphism between the analytic locus subspace of
`Spa(A / closure(0), A⁺ / ...)` and that of `Spa(A, A⁺)`. -/
noncomputable def spaAnalyticSeparationHomeomorph (Aplus : Subring A) :
    ↥(spaAnalyticSubspace (separationQuotientPlus Aplus)) ≃ₜ ↥(spaAnalyticSubspace Aplus) :=
  (spaSeparationQuotientHomeomorph Aplus).subtype fun v ↦ by
    have h := Set.ext_iff.mp (spaSeparationQuotientHomeomorph_preimage_spaAnalyticSubspace Aplus) v
    exact h.symm

/-- Applying `spaAnalyticSeparationHomeomorph` agrees on underlying `spa` points with
`spaSeparationQuotientHomeomorph`. -/
@[simp]
theorem spaAnalyticSeparationHomeomorph_apply_val (Aplus : Subring A)
    (v : ↥(spaAnalyticSubspace (separationQuotientPlus Aplus))) :
    (spaAnalyticSeparationHomeomorph Aplus v).1 = spaSeparationQuotientHomeomorph Aplus v.1 :=
  (rfl)

/-- Applying `spaAnalyticSeparationHomeomorph` pulls the underlying valuation back along the
quotient map `A → A / closure (0)`. -/
theorem spaAnalyticSeparationHomeomorph_apply_val_val (Aplus : Subring A)
    (v : ↥(spaAnalyticSubspace (separationQuotientPlus Aplus))) :
    ((spaAnalyticSeparationHomeomorph Aplus v).1 : Spv A) =
      comap (Ideal.Quotient.mk (Ideal.closure (⊥ : Ideal A))) v.1.1 := by
  rw [spaAnalyticSeparationHomeomorph_apply_val, spaSeparationQuotientHomeomorph_apply]
  exact spaComap_val (Ideal.Quotient.mk (Ideal.closure (⊥ : Ideal A)))
    (continuous_quotient_mk' : Continuous (Ideal.Quotient.mk (Ideal.closure (⊥ : Ideal A))))
    Aplus (separationQuotientPlus Aplus) _ v.1

/-- The inverse of `spaAnalyticSeparationHomeomorph` agrees on underlying `spa` points with
`(spaSeparationQuotientHomeomorph Aplus).symm`. -/
@[simp]
theorem spaAnalyticSeparationHomeomorph_symm_apply_val (Aplus : Subring A)
    (v : ↥(spaAnalyticSubspace Aplus)) :
    ((spaAnalyticSeparationHomeomorph Aplus).symm v).1 =
      (spaSeparationQuotientHomeomorph Aplus).symm v.1 :=
  (rfl)

/-- The inverse of `spaAnalyticSeparationHomeomorph` lifts the underlying valuation through the
quotient by `closure (0)`. -/
theorem spaAnalyticSeparationHomeomorph_symm_apply_val_val (Aplus : Subring A)
    (v : ↥(spaAnalyticSubspace Aplus)) :
    (((spaAnalyticSeparationHomeomorph Aplus).symm v).1 : Spv (separationQuotientRing (A := A))) =
      quotientLift (Ideal.closure (⊥ : Ideal A))
        (closure_zero_le_supp_of_isContinuous ((mem_spa_iff Aplus v.1).mp v.1.property).1) := by
  rw [spaAnalyticSeparationHomeomorph_symm_apply_val,
    spaSeparationQuotientHomeomorph_symm_apply_val]

/-- Nonemptiness of `spaAnalyticSubspace` is invariant under passage to the separated quotient. -/
theorem spaAnalyticSubspace_nonempty_iff_separationQuotient (Aplus : Subring A) :
    (spaAnalyticSubspace Aplus).Nonempty ↔
      (spaAnalyticSubspace (separationQuotientPlus Aplus)).Nonempty := by
  rw [spaAnalyticSubspace_nonempty_iff, spaAnalyticSubspace_nonempty_iff,
    Set.nonempty_iff_ne_empty, Set.nonempty_iff_ne_empty, not_iff_not,
    spaAnalytic_eq_empty_iff_separationQuotient]

/-- Nonemptiness of `spaAnalytic` is invariant under passage to the separated quotient. -/
theorem spaAnalytic_nonempty_iff_separationQuotient (Aplus : Subring A) :
    (spaAnalytic Aplus).Nonempty ↔
      (spaAnalytic (separationQuotientPlus Aplus)).Nonempty := by
  rw [← spaAnalyticSubspace_nonempty_iff, ← spaAnalyticSubspace_nonempty_iff,
    spaAnalyticSubspace_nonempty_iff_separationQuotient]

/-- Fullness of `spaAnalyticSubspace` is invariant under passage to the separated quotient. -/
theorem spaAnalyticSubspace_eq_univ_iff_separationQuotient (Aplus : Subring A) :
    spaAnalyticSubspace Aplus = Set.univ ↔
      spaAnalyticSubspace (separationQuotientPlus Aplus) = Set.univ := by
  rw [← spaSeparationQuotientHomeomorph_preimage_spaAnalyticSubspace Aplus,
    Set.preimage_eq_univ_iff, (spaSeparationQuotientHomeomorph Aplus).surjective.range_eq,
    Set.univ_subset_iff]

/-- Equality `spaAnalytic = spa` is invariant under passage to the separated quotient. -/
theorem spaAnalytic_eq_spa_iff_separationQuotient (Aplus : Subring A) :
    spaAnalytic Aplus = spa Aplus ↔
      spaAnalytic (separationQuotientPlus Aplus) = spa (separationQuotientPlus Aplus) := by
  rw [← spaAnalyticSubspace_eq_univ_iff, ← spaAnalyticSubspace_eq_univ_iff,
    spaAnalyticSubspace_eq_univ_iff_separationQuotient]

/-- Openness of `spaAnalyticSubspace` is invariant under passage to the separated quotient. -/
theorem isOpen_spaAnalyticSubspace_iff_separationQuotient (Aplus : Subring A) :
    IsOpen (spaAnalyticSubspace Aplus) ↔
      IsOpen (spaAnalyticSubspace (separationQuotientPlus Aplus)) := by
  rw [← spaSeparationQuotientHomeomorph_preimage_spaAnalyticSubspace Aplus,
    (spaSeparationQuotientHomeomorph Aplus).isOpen_preimage]

/-- Quasi-compactness of `spaAnalyticSubspace` is invariant under passage to the separated
quotient. -/
theorem isCompact_spaAnalyticSubspace_iff_separationQuotient (Aplus : Subring A) :
    IsCompact (spaAnalyticSubspace Aplus) ↔
      IsCompact (spaAnalyticSubspace (separationQuotientPlus Aplus)) := by
  rw [← spaSeparationQuotientHomeomorph_preimage_spaAnalyticSubspace Aplus,
    (spaSeparationQuotientHomeomorph Aplus).isCompact_preimage]

/-- Compactness of the analytic locus subtype is invariant under passage to the separated
quotient. -/
theorem compactSpace_spaAnalyticSubspace_iff_separationQuotient (Aplus : Subring A) :
    CompactSpace ↥(spaAnalyticSubspace Aplus) ↔
      CompactSpace ↥(spaAnalyticSubspace (separationQuotientPlus Aplus)) := by
  rw [← isCompact_iff_compactSpace, ← isCompact_iff_compactSpace,
    isCompact_spaAnalyticSubspace_iff_separationQuotient]

/-- If the separated quotient of `A` is discrete, `spaAnalyticSubspace Aplus` is empty. -/
theorem spaAnalyticSubspace_eq_empty_of_discrete_separationQuotient (Aplus : Subring A)
    (hdisc : DiscreteTopology (SeparationQuotient A)) :
    spaAnalyticSubspace Aplus = ∅ :=
  (spaAnalyticSubspace_eq_empty_iff Aplus).mpr
    (spaAnalytic_eq_empty_of_discrete_separationQuotient Aplus hdisc)

end SeparationHomeomorph

/-! ### Section 2: Analytic Point Characterizations and Functoriality -/

section AnalyticPointCharacterizations

variable {A : Type*} [CommRing A] [TopologicalSpace A]

/-- **Topologically nilpotent nonzero criterion for analytic points**: over a Huber ring `A`, a
point `v : Spv A` is analytic if and only if there exists a topologically nilpotent element `a`
with `¬ v.toValuativeRel.vle a 0`. -/
theorem isAnalyticPoint_iff_topNilpotentNonzero [IsTopologicalRing A] [IsHuberRing A] (v : Spv A) :
    IsAnalyticPoint v ↔ ∃ a : A, IsTopologicallyNilpotent a ∧ ¬ v.toValuativeRel.vle a 0 := by
  rw [isAnalyticPoint_iff_exists_isTopologicallyNilpotent_notMem_supp]
  simp only [mem_supp_iff]

/-- Pair-of-definition characterization in valuative form: `v : Spv A` is analytic if and only if
some element of `P.extendedIdealOfDefinition` does not satisfy `a ≤ᵥ 0`. -/
theorem isAnalyticPoint_iff_exists_mem_extendedIdealOfDefinition_not_vle_zero
    [IsTopologicalRing A] (P : PairOfDefinition A) (v : Spv A) :
    IsAnalyticPoint v ↔
      ∃ a ∈ P.extendedIdealOfDefinition, ¬ v.toValuativeRel.vle a 0 := by
  rw [isAnalyticPoint_iff_exists_mem_extendedIdealOfDefinition_notMem_supp P]
  simp only [mem_supp_iff]

/-- Ring-of-definition characterization: `v : Spv A` is analytic if and only if some element of
`P.idealOfDefinition` does not satisfy `(b : A) ≤ᵥ 0`. -/
theorem isAnalyticPoint_iff_exists_mem_idealOfDefinition_not_vle_zero
    [IsTopologicalRing A] (P : PairOfDefinition A) (v : Spv A) :
    IsAnalyticPoint v ↔
      ∃ b : P.ringOfDefinition, b ∈ P.idealOfDefinition ∧ ¬ v.toValuativeRel.vle (b : A) 0 := by
  constructor
  · intro hv
    obtain ⟨b, hbI, hbSupp⟩ := hv.exists_mem_idealOfDefinition_notMem_supp P
    exact ⟨b, hbI, (mem_supp_iff v (b : A)).not.mp hbSupp⟩
  · rintro ⟨b, hbI, hb0⟩
    have : IsHuberRing A := ⟨⟨P⟩⟩
    exact (isAnalyticPoint_iff_topNilpotentNonzero v).mpr
      ⟨(b : A), P.isTopologicallyNilpotent_of_mem_idealOfDefinition hbI, hb0⟩

/-- In an `I`-adic topological ring, a point `v : Spv A` is analytic if and only if some element of
`I` does not satisfy `a ≤ᵥ 0`. -/
theorem isAnalyticPoint_iff_exists_mem_ideal_not_vle_zero_of_isAdic
    {I : Ideal A} (hI : IsAdic I) (v : Spv A) :
    IsAnalyticPoint v ↔ ∃ a ∈ I, ¬ v.toValuativeRel.vle a 0 := by
  rw [isAnalyticPoint_iff_not_le_supp_of_isAdic hI, IsConcreteLE.not_le_iff_exists]
  simp only [mem_supp_iff]

/-- In an `I`-adic topological ring, the analytic locus consists of points of `spa Aplus` whose
support does not contain `I`. -/
theorem spaAnalytic_eq_of_isAdic {I : Ideal A} (hI : IsAdic I) (Aplus : Subring A) :
    spaAnalytic Aplus = {v ∈ spa Aplus | ¬ I ≤ v.supp} := by
  ext v
  simp only [mem_spaAnalytic_iff, Set.mem_ofPred_eq, isAnalyticPoint_iff_not_le_supp_of_isAdic hI]

/-- Over a Tate ring, every valuation spectrum point is analytic. -/
theorem isAnalyticPoint_iff_true_of_isTateRing [IsTopologicalRing A] [IsTateRing A] (v : Spv A) :
    IsAnalyticPoint v ↔ True :=
  iff_true_intro (isAnalyticPoint_of_isTateRing v)

/-- Over a Tate ring, `spaAnalyticSubspace Aplus` is the entire space `Set.univ`. -/
@[simp]
theorem spaAnalyticSubspace_eq_univ_of_isTateRing [IsTopologicalRing A] [IsTateRing A]
    (Aplus : Subring A) :
    spaAnalyticSubspace Aplus = Set.univ :=
  (spaAnalyticSubspace_eq_univ_iff Aplus).mpr (spaAnalytic_eq_spa_of_isTateRing Aplus)

/-- Any Huber ring admitting a pseudouniformizer has every point of `Spv A` analytic. -/
theorem isAnalyticPoint_of_isPseudoUniformizer [IsTopologicalRing A] [IsHuberRing A]
    {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) (v : Spv A) :
    IsAnalyticPoint v := by
  have : IsTateRing A := ⟨⟨ϖ, hϖ⟩⟩
  exact isAnalyticPoint_of_isTateRing v

end AnalyticPointCharacterizations

section Functoriality

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [CommRing B] [TopologicalSpace B]

/-- For a continuous ring homomorphism `φ : A →+* B`, the `spaComap` preimage of
`spaAnalyticSubspace Aplus` is contained in `spaAnalyticSubspace Bplus`. -/
theorem spaComap_preimage_spaAnalyticSubspace_subset
    {φ : A →+* B} (hφ : Continuous φ) (Aplus : Subring A) (Bplus : Subring B)
    (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) :
    spaComap φ hφ Aplus Bplus hplus ⁻¹' spaAnalyticSubspace Aplus ⊆
      spaAnalyticSubspace Bplus := by
  intro w hw
  rw [Set.mem_preimage, mem_spaAnalyticSubspace_iff, spaComap_val] at hw
  exact (mem_spaAnalyticSubspace_iff Bplus w).mpr (hw.of_comap hφ)

/-- A continuous homomorphism maps the non-analytic locus of `spa Bplus` into the non-analytic
locus of `spa Aplus`. -/
theorem spaComap_mapsTo_compl_spaAnalyticSubspace
    {φ : A →+* B} (hφ : Continuous φ) (Aplus : Subring A) (Bplus : Subring B)
    (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) :
    Set.MapsTo (spaComap φ hφ Aplus Bplus hplus)
      (spaAnalyticSubspace Bplus)ᶜ (spaAnalyticSubspace Aplus)ᶜ := by
  intro w hw hmap
  exact hw (spaComap_preimage_spaAnalyticSubspace_subset hφ Aplus Bplus hplus hmap)

/-- For a continuous homomorphism `φ : A →+* B`, `spaComap φ` maps `spaAnalyticSubspace Bplus`
into `spaAnalyticSubspace Aplus` if and only if the preimage of `spaAnalyticSubspace Aplus` is
precisely `spaAnalyticSubspace Bplus`. -/
theorem spaComap_mapsTo_spaAnalyticSubspace_iff_preimage_eq
    {φ : A →+* B} (hφ : Continuous φ) (Aplus : Subring A) (Bplus : Subring B)
    (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) :
    Set.MapsTo (spaComap φ hφ Aplus Bplus hplus)
        (spaAnalyticSubspace Bplus) (spaAnalyticSubspace Aplus) ↔
      spaComap φ hφ Aplus Bplus hplus ⁻¹' spaAnalyticSubspace Aplus =
        spaAnalyticSubspace Bplus :=
  ⟨fun h ↦ (spaComap_preimage_spaAnalyticSubspace_subset hφ Aplus Bplus hplus).antisymm
      (Set.mapsTo_iff_subset_preimage.mp h),
    fun h ↦ Set.mapsTo_iff_subset_preimage.mpr h.ge⟩

variable [IsTopologicalRing A] [IsTopologicalRing B]

/-- **Functoriality of analytic points under adic homomorphisms**: for an adic homomorphism
`φ : A →+* B` and `w : Spv B`, `w` is analytic if and only if `comap φ w` is analytic. -/
theorem isAnalyticPoint_comap_iff_of_isAdicHom {φ : A →+* B} (hφ : IsAdicHom φ) (w : Spv B) :
    IsAnalyticPoint (comap φ w) ↔ IsAnalyticPoint w :=
  ⟨fun h ↦ h.of_comap hφ.continuous, fun h ↦ h.comap hφ⟩

/-- For an adic homomorphism `φ : A →+* B` carrying `Aplus` into `Bplus`, the `spaComap` preimage
of `spaAnalyticSubspace Aplus` equals `spaAnalyticSubspace Bplus`. -/
theorem spaComap_preimage_spaAnalyticSubspace_of_isAdicHom
    {φ : A →+* B} (hφ : IsAdicHom φ) (Aplus : Subring A) (Bplus : Subring B)
    (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) :
    spaComap φ hφ.continuous Aplus Bplus hplus ⁻¹' spaAnalyticSubspace Aplus =
      spaAnalyticSubspace Bplus := by
  ext w
  rw [Set.mem_preimage, mem_spaAnalyticSubspace_iff, mem_spaAnalyticSubspace_iff, spaComap_val]
  exact isAnalyticPoint_comap_iff_of_isAdicHom hφ w.1

/-- For an adic homomorphism `φ : A →+* B`, `spaComap φ` maps `spaAnalyticSubspace Bplus` into
`spaAnalyticSubspace Aplus`. -/
theorem spaComap_mapsTo_spaAnalyticSubspace_of_isAdicHom
    {φ : A →+* B} (hφ : IsAdicHom φ) (Aplus : Subring A) (Bplus : Subring B)
    (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) :
    Set.MapsTo (spaComap φ hφ.continuous Aplus Bplus hplus)
      (spaAnalyticSubspace Bplus) (spaAnalyticSubspace Aplus) :=
  (spaComap_mapsTo_spaAnalyticSubspace_iff_preimage_eq hφ.continuous Aplus Bplus hplus).mpr
    (spaComap_preimage_spaAnalyticSubspace_of_isAdicHom hφ Aplus Bplus hplus)

/-- For an adic homomorphism `φ : A →+* B`, intersecting `comap φ ⁻¹' spaAnalytic Aplus` with
`spa Bplus` yields `spaAnalytic Bplus`. -/
theorem comap_preimage_spaAnalytic_inter_spa_of_isAdicHom
    {φ : A →+* B} (hφ : IsAdicHom φ) (Aplus : Subring A) (Bplus : Subring B)
    (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) :
    ValuationSpectrum.comap φ ⁻¹' spaAnalytic Aplus ∩ spa Bplus = spaAnalytic Bplus := by
  ext w
  simp only [Set.mem_inter_iff, Set.mem_preimage, mem_spaAnalytic_iff]
  constructor
  · rintro ⟨⟨_, hana⟩, hw⟩
    exact ⟨hw, (isAnalyticPoint_comap_iff_of_isAdicHom hφ w).mp hana⟩
  · rintro ⟨hw, hana⟩
    exact ⟨⟨comap_mem_spa hφ.continuous hplus hw,
      (isAnalyticPoint_comap_iff_of_isAdicHom hφ w).mpr hana⟩, hw⟩

/-- The induced map on analytic locus subspaces for an adic homomorphism `φ : A →+* B`. -/
def spaAnalyticComap {φ : A →+* B} (hφ : IsAdicHom φ) (Aplus : Subring A) (Bplus : Subring B)
    (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) :
    ↥(spaAnalyticSubspace Bplus) → ↥(spaAnalyticSubspace Aplus) :=
  Set.MapsTo.restrict (spaComap φ hφ.continuous Aplus Bplus hplus)
    (spaAnalyticSubspace Bplus) (spaAnalyticSubspace Aplus)
    (spaComap_mapsTo_spaAnalyticSubspace_of_isAdicHom hφ Aplus Bplus hplus)

/-- Applying `spaAnalyticComap` agrees on `spa` points with `spaComap`. -/
@[simp]
theorem spaAnalyticComap_apply_val {φ : A →+* B} (hφ : IsAdicHom φ)
    (Aplus : Subring A) (Bplus : Subring B) (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus)
    (w : ↥(spaAnalyticSubspace Bplus)) :
    (spaAnalyticComap hφ Aplus Bplus hplus w).1 =
      spaComap φ hφ.continuous Aplus Bplus hplus w.1 :=
  (rfl)

/-- `spaAnalyticComap` is continuous. -/
theorem continuous_spaAnalyticComap {φ : A →+* B} (hφ : IsAdicHom φ)
    (Aplus : Subring A) (Bplus : Subring B) (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) :
    Continuous (spaAnalyticComap hφ Aplus Bplus hplus) :=
  (continuous_spaComap φ hφ.continuous Aplus Bplus hplus).subtype_map
    (spaComap_mapsTo_spaAnalyticSubspace_of_isAdicHom hφ Aplus Bplus hplus)

end Functoriality

/-! ### Section 3: Rational-Subset Stability, Spectral Openness, and Completion Transport -/

section RationalStability

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]

/-- **Rational subsets with topologically nilpotent denominator are analytic**: if `s` is
topologically nilpotent in a Huber ring `A`, then every valuation in `rationalSubset Aplus T s`
belongs to `spaAnalytic Aplus`. -/
theorem rationalSubset_subset_spaAnalytic_of_topNilpotent (Aplus : Subring A) (T : Finset A)
    {s : A} (hs : IsTopologicallyNilpotent s) :
    rationalSubset Aplus T s ⊆ spaAnalytic Aplus := by
  intro v hv
  have hmem := (mem_rationalSubset_iff Aplus T s v).mp hv
  exact (mem_spaAnalytic_iff Aplus v).mpr
    ⟨hmem.1, (isAnalyticPoint_iff_topNilpotentNonzero v).mpr ⟨s, hs, hmem.2.2⟩⟩

/-- Subspace form of `rationalSubset_subset_spaAnalytic_of_topNilpotent`. -/
theorem val_preimage_rationalSubset_subset_spaAnalyticSubspace_of_topNilpotent
    (Aplus : Subring A) (T : Finset A) {s : A} (hs : IsTopologicallyNilpotent s) :
    (Subtype.val ⁻¹' rationalSubset Aplus T s : Set (spa Aplus)) ⊆ spaAnalyticSubspace Aplus :=
  Set.preimage_mono (rationalSubset_subset_spaAnalytic_of_topNilpotent Aplus T hs)

/-- Open-set form of `rationalSubset_subset_spaAnalytic_of_topNilpotent`. -/
theorem spaBasicOpen_le_spaAnalyticOpens_of_topNilpotent
    (Aplus : Subring A) (T : Finset A) {s : A} (hs : IsTopologicallyNilpotent s) :
    spaBasicOpen Aplus T s ≤ spaAnalyticOpens Aplus := by
  intro v hv
  exact (mem_spaAnalyticOpens Aplus v).mpr
    ((mem_spaAnalytic_iff Aplus v.1).mp
      (rationalSubset_subset_spaAnalytic_of_topNilpotent Aplus T hs
        (mem_spaBasicOpen.mp hv))).2

/-- `spaAnalyticSubspace Aplus` is a finite union of members of the rational basis
`spaRationalFamily Aplus`. -/
theorem exists_finset_spaRationalFamily_biUnion_eq_spaAnalyticSubspace (Aplus : Subring A) :
    ∃ ℱ : Finset (Set (spa Aplus)),
      (∀ U ∈ ℱ, U ∈ spaRationalFamily Aplus) ∧ (⋃ U ∈ ℱ, U) = spaAnalyticSubspace Aplus := by
  classical
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  obtain ⟨T, hT⟩ := P.fg_extendedIdealOfDefinition
  have hopen : IsOpen (Ideal.span (T : Set A) : Set A) := by
    rw [hT]
    exact P.isOpen_extendedIdealOfDefinition
  refine ⟨T.image (fun t ↦ (Subtype.val ⁻¹' rationalSubset Aplus T t : Set (spa Aplus))),
    ?_, ?_⟩
  · intro U hU
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hU
    exact mem_spaRationalFamily_iff.mpr ⟨T, t, hopen, rfl⟩
  · rw [spaAnalyticSubspace_def,
      spaAnalytic_eq_biUnion_rationalSubset_of_span_eq_extendedIdealOfDefinition P Aplus T hT,
      Set.preimage_iUnion₂]
    ext v
    simp only [Set.mem_iUnion, Finset.mem_image, exists_prop, exists_exists_and_eq_and]

/-- **Stability of rational basis sets under intersection with the analytic locus**: for any
`U ∈ spaRationalFamily Aplus`, `U ∩ spaAnalyticSubspace Aplus` is a finite union of members of
`spaRationalFamily Aplus`. -/
theorem exists_finset_spaRationalFamily_biUnion_eq_inter_spaAnalyticSubspace
    {Aplus : Subring A} {U : Set (spa Aplus)} (hU : U ∈ spaRationalFamily Aplus) :
    ∃ ℱ : Finset (Set (spa Aplus)),
      (∀ V ∈ ℱ, V ∈ spaRationalFamily Aplus) ∧
        (⋃ V ∈ ℱ, V) = U ∩ spaAnalyticSubspace Aplus := by
  classical
  obtain ⟨ℱ, hℱmem, hℱeq⟩ := exists_finset_spaRationalFamily_biUnion_eq_spaAnalyticSubspace Aplus
  refine ⟨ℱ.image (fun W ↦ U ∩ W), ?_, ?_⟩
  · intro V hV
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hV
    exact inter_mem_spaRationalFamily hU (hℱmem W hW)
  · rw [← hℱeq, Set.inter_iUnion₂]
    ext v
    simp only [Set.mem_iUnion, Finset.mem_image, exists_prop, exists_exists_and_eq_and]

/-- The intersection of a rational basis subset with `spaAnalyticSubspace Aplus` is open. -/
theorem isOpen_inter_spaAnalyticSubspace_of_mem_spaRationalFamily
    {Aplus : Subring A} {U : Set (spa Aplus)} (hU : U ∈ spaRationalFamily Aplus) :
    IsOpen (U ∩ spaAnalyticSubspace Aplus) :=
  ((isTopologicalBasis_spaRationalFamily Aplus).isOpen hU).inter
    (isOpen_spaAnalyticSubspace Aplus)

/-- The intersection of a rational basis subset with `spaAnalyticSubspace Aplus` is
quasi-compact. -/
theorem isCompact_inter_spaAnalyticSubspace_of_mem_spaRationalFamily
    {Aplus : Subring A} {U : Set (spa Aplus)} (hU : U ∈ spaRationalFamily Aplus) :
    IsCompact (U ∩ spaAnalyticSubspace Aplus) := by
  obtain ⟨ℱ, hℱmem, hℱeq⟩ :=
    exists_finset_spaRationalFamily_biUnion_eq_inter_spaAnalyticSubspace hU
  rw [← hℱeq]
  exact ℱ.isCompact_biUnion fun V hV ↦ isCompact_of_mem_spaRationalFamily (hℱmem V hV)

/-- In the spectral space `spa Aplus`, the intersection of any quasi-compact open subset with
`spaAnalyticSubspace Aplus` is again quasi-compact and open. -/
theorem isCompact_and_isOpen_inter_spaAnalyticSubspace_of_isCompact_of_isOpen
    {Aplus : Subring A} {U : Set (spa Aplus)} (hUcomp : IsCompact U) (hUopen : IsOpen U) :
    IsCompact (U ∩ spaAnalyticSubspace Aplus) ∧ IsOpen (U ∩ spaAnalyticSubspace Aplus) := by
  refine ⟨?_, hUopen.inter (isOpen_spaAnalyticSubspace Aplus)⟩
  exact QuasiSeparatedSpace.inter_isCompact U (spaAnalyticSubspace Aplus) hUopen hUcomp
    (isOpen_spaAnalyticSubspace Aplus) (isCompact_spaAnalyticSubspace Aplus)

end RationalStability

section CompletionTransport

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsHuberRing A]

/-- Pullback along the completion map `A → Â` identifies
`spaAnalyticSubspace (completionPlus Aplus)` with `spaAnalyticSubspace Aplus`. -/
theorem spaCompletionHomeomorph_preimage_spaAnalyticSubspace (Aplus : Subring A) :
    spaComap UniformSpace.Completion.coeRingHom UniformSpace.Completion.continuous_coeRingHom
        Aplus (completionPlus Aplus)
        (fun _ ha ↦ map_mem_completionPlus ha) ⁻¹' spaAnalyticSubspace Aplus =
      spaAnalyticSubspace (completionPlus Aplus) :=
  spaComap_preimage_spaAnalyticSubspace_of_isAdicHom IsAdicHom.coeRingHom Aplus
    (completionPlus Aplus) (fun _ ha ↦ map_mem_completionPlus ha)

/-- **Canonical completion homeomorphism on analytic loci**: pullback along `A → Â` restricts to a
homeomorphism between the analytic locus subspace of `Spa(Â, Â⁺)` and that of `Spa(A, A⁺)`. -/
noncomputable def spaAnalyticCompletionHomeomorph (Aplus : Subring A) :
    ↥(spaAnalyticSubspace (completionPlus Aplus)) ≃ₜ ↥(spaAnalyticSubspace Aplus) :=
  (spaCompletionHomeomorph Aplus).subtype fun v ↦ by
    have h := Set.ext_iff.mp (spaCompletionHomeomorph_preimage_spaAnalyticSubspace Aplus) v
    rw [← coe_spaCompletionHomeomorph Aplus] at h
    exact h.symm

/-- Applying `spaAnalyticCompletionHomeomorph` agrees on underlying points with
`spaCompletionHomeomorph`. -/
@[simp]
theorem spaAnalyticCompletionHomeomorph_apply_val (Aplus : Subring A)
    (v : ↥(spaAnalyticSubspace (completionPlus Aplus))) :
    (spaAnalyticCompletionHomeomorph Aplus v).1 = spaCompletionHomeomorph Aplus v.1 := by
  rfl

/-- Applying `(spaAnalyticCompletionHomeomorph Aplus).symm` agrees on underlying points with
`(spaCompletionHomeomorph Aplus).symm`. -/
@[simp]
theorem spaAnalyticCompletionHomeomorph_symm_apply_val (Aplus : Subring A)
    (v : ↥(spaAnalyticSubspace Aplus)) :
    ((spaAnalyticCompletionHomeomorph Aplus).symm v).1 =
      (spaCompletionHomeomorph Aplus).symm v.1 := by
  rfl

/-- Applying `spaAnalyticCompletionHomeomorph` pulls the underlying valuation back along
`UniformSpace.Completion.coeRingHom`. -/
theorem spaAnalyticCompletionHomeomorph_apply_val_val (Aplus : Subring A)
    (v : ↥(spaAnalyticSubspace (completionPlus Aplus))) :
    ((spaAnalyticCompletionHomeomorph Aplus v).1 : Spv A) =
      comap UniformSpace.Completion.coeRingHom v.1.1 := by
  change (spaCompletionHomeomorph Aplus v.1).1 = comap UniformSpace.Completion.coeRingHom v.1.1
  rw [spaCompletionHomeomorph_apply, spaComap_val]

/-- Nonemptiness of `spaAnalyticSubspace` is invariant under completion. -/
theorem spaAnalyticSubspace_nonempty_iff_completion (Aplus : Subring A) :
    (spaAnalyticSubspace Aplus).Nonempty ↔
      (spaAnalyticSubspace (completionPlus Aplus)).Nonempty := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨((spaAnalyticCompletionHomeomorph Aplus).symm ⟨v, hv⟩).1,
      ((spaAnalyticCompletionHomeomorph Aplus).symm ⟨v, hv⟩).2⟩
  · rintro ⟨v, hv⟩
    exact ⟨(spaAnalyticCompletionHomeomorph Aplus ⟨v, hv⟩).1,
      (spaAnalyticCompletionHomeomorph Aplus ⟨v, hv⟩).2⟩

/-- Fullness of `spaAnalyticSubspace` is invariant under completion. -/
theorem spaAnalyticSubspace_eq_univ_iff_completion (Aplus : Subring A) :
    spaAnalyticSubspace Aplus = Set.univ ↔
      spaAnalyticSubspace (completionPlus Aplus) = Set.univ := by
  have hpre : spaCompletionHomeomorph Aplus ⁻¹' spaAnalyticSubspace Aplus =
      spaAnalyticSubspace (completionPlus Aplus) := by
    rw [coe_spaCompletionHomeomorph]
    exact spaCompletionHomeomorph_preimage_spaAnalyticSubspace Aplus
  rw [← hpre, Set.preimage_eq_univ_iff, (spaCompletionHomeomorph Aplus).surjective.range_eq,
    Set.univ_subset_iff]

/-- Openness of `spaAnalyticSubspace` is invariant under completion. -/
theorem isOpen_spaAnalyticSubspace_iff_completion (Aplus : Subring A) :
    IsOpen (spaAnalyticSubspace Aplus) ↔
      IsOpen (spaAnalyticSubspace (completionPlus Aplus)) := by
  have hpre : spaCompletionHomeomorph Aplus ⁻¹' spaAnalyticSubspace Aplus =
      spaAnalyticSubspace (completionPlus Aplus) := by
    rw [coe_spaCompletionHomeomorph]
    exact spaCompletionHomeomorph_preimage_spaAnalyticSubspace Aplus
  rw [← hpre, (spaCompletionHomeomorph Aplus).isOpen_preimage]

/-- Quasi-compactness of `spaAnalyticSubspace` is invariant under completion. -/
theorem isCompact_spaAnalyticSubspace_iff_completion (Aplus : Subring A) :
    IsCompact (spaAnalyticSubspace Aplus) ↔
      IsCompact (spaAnalyticSubspace (completionPlus Aplus)) := by
  have hpre : spaCompletionHomeomorph Aplus ⁻¹' spaAnalyticSubspace Aplus =
      spaAnalyticSubspace (completionPlus Aplus) := by
    rw [coe_spaCompletionHomeomorph]
    exact spaCompletionHomeomorph_preimage_spaAnalyticSubspace Aplus
  rw [← hpre, (spaCompletionHomeomorph Aplus).isCompact_preimage]

end CompletionTransport

/-! ### Section 4: Pre-Adic Space and Adic Space Analytic Locus Bridge -/

section PreAdicBridge

universe u

variable (X : PreAdicSpace.{u})

/-- The analytic points of any pre-adic space form an open subset. -/
theorem preAdicAnalyticLocus_isOpen : IsOpen X.analyticPoints :=
  PreAdicSpace.isOpen_analyticPoints

/-- The image of the analytic-locus open immersion `X_a ⟶ X` is an open subset of `X`. -/
theorem preAdicAnalyticLocus_range_isOpen :
    IsOpen (Set.range (PreAdicSpace.analyticLocus.ι X).base) := by
  rw [PreAdicSpace.analyticLocus.range_ι]
  exact preAdicAnalyticLocus_isOpen X

/-- The analytic points of `X` packaged as an open subset in `Opens X`. -/
def preAdicAnalyticLocusOpens : Opens X :=
  ⟨X.analyticPoints, preAdicAnalyticLocus_isOpen X⟩

/-- The carrier set of `preAdicAnalyticLocusOpens X` is `X.analyticPoints`. -/
@[simp]
theorem preAdicAnalyticLocusOpens_coe :
    (preAdicAnalyticLocusOpens X : Set X) = X.analyticPoints :=
  (rfl)

/-- Membership in `preAdicAnalyticLocusOpens X` is membership in `X.analyticPoints`. -/
@[simp]
theorem mem_preAdicAnalyticLocusOpens (x : X) :
    x ∈ preAdicAnalyticLocusOpens X ↔ x ∈ X.analyticPoints :=
  Iff.rfl

/-- Canonical homeomorphism identifying the underlying topological space of `X.analyticLocus` with
the subspace `↥X.analyticPoints`. -/
noncomputable def preAdicAnalyticLocusHomeomorph :
    (X.analyticLocus : Type u) ≃ₜ ↥X.analyticPoints :=
  ((PreAdicSpace.analyticLocus.ι X).isOpenEmbedding.isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr (PreAdicSpace.analyticLocus.range_ι X))

/-- Under `preAdicAnalyticLocusHomeomorph X`, the underlying point of `X` is the
image under `(PreAdicSpace.analyticLocus.ι X).base`. -/
@[simp]
theorem preAdicAnalyticLocusHomeomorph_apply_val (x : X.analyticLocus) :
    ((preAdicAnalyticLocusHomeomorph X x : ↥X.analyticPoints) : X) =
      (PreAdicSpace.analyticLocus.ι X).base x :=
  (rfl)

/-- The analytic locus of an adic pre-adic space is again an adic space. -/
theorem preAdicAnalyticLocus_isAdic (hX : X.isAdic) : X.analyticLocus.isAdic :=
  PreAdicSpace.isAdic_analyticLocus X hX

/-- Open-immersion pullback identity on analytic points. -/
theorem preimage_analyticPoints_of_isOpenImmersion_eq {Y : PreAdicSpace.{u}}
    (f : Y ⟶ X) [PreAdicSpace.IsOpenImmersion f] :
    f.base ⁻¹' X.analyticPoints = Y.analyticPoints :=
  PreAdicSpace.preimage_analyticPoints_of_isOpenImmersion f

/-- Analytic points of a restriction along an open embedding equal the preimage of analytic
points. -/
theorem analyticPoints_restrict_eq_preimage {U : TopCat.{u}} {f : U ⟶ X.toTopCat}
    (h : IsOpenEmbedding f) :
    (X.restrict h).analyticPoints = f ⁻¹' X.analyticPoints :=
  PreAdicSpace.analyticPoints_restrict h

/-- Universal property of `PreAdicSpace.analyticLocus`: a morphism factors through `X.analyticLocus`
if and only if its range is contained in `X.analyticPoints`. -/
theorem preAdicAnalyticLocus_exists_factorization_iff {T : PreAdicSpace.{u}} (g : T ⟶ X) :
    (∃ l : T ⟶ X.analyticLocus, l ≫ PreAdicSpace.analyticLocus.ι X = g) ↔
      Set.range g.base ⊆ X.analyticPoints :=
  PreAdicSpace.analyticLocus.exists_comp_ι_eq_iff g

/-- Uniqueness of factorization through `PreAdicSpace.analyticLocus`. -/
theorem preAdicAnalyticLocus_lift_unique {T : PreAdicSpace.{u}} (g : T ⟶ X)
    (hg : Set.range g.base ⊆ X.analyticPoints) (l : T ⟶ X.analyticLocus)
    (hl : l ≫ PreAdicSpace.analyticLocus.ι X = g) :
    l = PreAdicSpace.analyticLocus.lift g hg :=
  PreAdicSpace.analyticLocus.lift_uniq g hg l hl

/-- An open immersion `f : Y ⟶ X` canonically restricts to a morphism
`Y.analyticLocus ⟶ X.analyticLocus` commuting with the analytic-locus inclusions. -/
noncomputable def analyticLocusMapOfIsOpenImmersion {Y : PreAdicSpace.{u}}
    (f : Y ⟶ X) [PreAdicSpace.IsOpenImmersion f] :
    Y.analyticLocus ⟶ X.analyticLocus :=
  PreAdicSpace.analyticLocusMap f (PreAdicSpace.mapsTo_analyticPoints_of_isOpenImmersion f)

/-- Commutativity of `analyticLocusMapOfIsOpenImmersion` with the analytic-locus inclusions. -/
@[simp]
theorem analyticLocusMapOfIsOpenImmersion_comp_ι {Y : PreAdicSpace.{u}}
    (f : Y ⟶ X) [PreAdicSpace.IsOpenImmersion f] :
    analyticLocusMapOfIsOpenImmersion X f ≫ PreAdicSpace.analyticLocus.ι X =
      PreAdicSpace.analyticLocus.ι Y ≫ f :=
  PreAdicSpace.analyticLocusMap_ι f (PreAdicSpace.mapsTo_analyticPoints_of_isOpenImmersion f)

end PreAdicBridge

section AdicBridge

universe u

variable (X : AdicSpace.{u})

/-- For an adic space `X`, the range of `AdicSpace.analyticLocus.ι X` is open in `X.obj`. -/
theorem adicAnalyticLocus_range_isOpen :
    IsOpen (Set.range (AdicSpace.analyticLocus.ι X).hom.base) := by
  rw [AdicSpace.analyticLocus.range_ι]
  exact preAdicAnalyticLocus_isOpen X.obj

/-- Universal factorization criterion for `AdicSpace.analyticLocus`. -/
theorem adicAnalyticLocus_exists_factorization_iff {T : AdicSpace.{u}} (g : T ⟶ X) :
    (∃ l : T ⟶ X.analyticLocus, l ≫ AdicSpace.analyticLocus.ι X = g) ↔
      Set.range g.hom.base ⊆ X.obj.analyticPoints :=
  AdicSpace.analyticLocus.exists_comp_ι_eq_iff g

/-- `AdicSpace.analyticLocus.ι X` has an isomorphic underlying pre-adic morphism if and only if
every point of `X.obj` is analytic. -/
theorem isIso_adicAnalyticLocus_ι_hom_iff :
    IsIso (AdicSpace.analyticLocus.ι X).hom ↔ X.obj.analyticPoints = Set.univ := by
  rw [AdicSpace.analyticLocus.ι_hom, isIso_comp_left_iff, PreAdicSpace.isIso_analyticLocus_ι_iff]

/-- Canonical homeomorphism from the underlying space of `X.analyticLocus` to
`↥X.obj.analyticPoints`. -/
noncomputable def adicAnalyticLocusHomeomorph :
    (X.analyticLocus.obj : Type u) ≃ₜ ↥X.obj.analyticPoints :=
  ((AdicSpace.analyticLocus.ι X).hom.isOpenEmbedding.isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr (AdicSpace.analyticLocus.range_ι X))

/-- Under `adicAnalyticLocusHomeomorph X`, the underlying point of `X.obj` is the
image under `(AdicSpace.analyticLocus.ι X).hom.base`. -/
@[simp]
theorem adicAnalyticLocusHomeomorph_apply_val (x : X.analyticLocus.obj) :
    ((adicAnalyticLocusHomeomorph X x : ↥X.obj.analyticPoints) : X.obj) =
      (AdicSpace.analyticLocus.ι X).hom.base x :=
  (rfl)

end AdicBridge

section PresentationLimitBridge

universe u

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (P : PairOfDefinition A) (Aplus : Subring A)
  (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (hP : P.ringOfDefinition ≤ Aplus)

/-- The analytic points of `presentationLimitPreAdicSpace P Aplus hAplus hP` coincide identically
with `spaAnalyticSubspace Aplus`. -/
theorem analyticPoints_presentationLimitPreAdicSpace_eq_spaAnalyticSubspace :
    (presentationLimitPreAdicSpace P Aplus hAplus hP).analyticPoints =
      spaAnalyticSubspace Aplus :=
  analyticPoints_presentationLimitPreAdicSpace P Aplus hAplus hP

/-- The analytic points of `presentationLimitPreAdicSpace` form an open subset. -/
theorem isOpen_analyticPoints_presentationLimitPreAdicSpace :
    IsOpen (presentationLimitPreAdicSpace P Aplus hAplus hP).analyticPoints :=
  preAdicAnalyticLocus_isOpen (presentationLimitPreAdicSpace P Aplus hAplus hP)

/-- The analytic points of `presentationLimitPreAdicSpace` form a quasi-compact subset. -/
theorem isCompact_analyticPoints_presentationLimitPreAdicSpace :
    IsCompact (presentationLimitPreAdicSpace P Aplus hAplus hP).analyticPoints := by
  rw [analyticPoints_presentationLimitPreAdicSpace_eq_spaAnalyticSubspace]
  have : IsHuberRing A := ⟨⟨P⟩⟩
  exact isCompact_spaAnalyticSubspace Aplus

/-- The analytic-locus inclusion of `presentationLimitPreAdicSpace` is an isomorphism if and only
if `spaAnalytic Aplus = spa Aplus`. -/
theorem isIso_analyticLocus_ι_presentationLimitPreAdicSpace_iff :
    IsIso (PreAdicSpace.analyticLocus.ι (presentationLimitPreAdicSpace P Aplus hAplus hP)) ↔
      spaAnalytic Aplus = spa Aplus := by
  rw [PreAdicSpace.isIso_analyticLocus_ι_iff,
    analyticPoints_presentationLimitPreAdicSpace_eq_spaAnalyticSubspace]
  change spaAnalyticSubspace Aplus = Set.univ ↔ spaAnalytic Aplus = spa Aplus
  exact spaAnalyticSubspace_eq_univ_iff Aplus

/-- Over a Tate ring, the analytic-locus inclusion of `presentationLimitPreAdicSpace` is an
isomorphism. -/
theorem isIso_analyticLocus_ι_presentationLimitPreAdicSpace_of_isTateRing [IsTateRing A] :
    IsIso (PreAdicSpace.analyticLocus.ι (presentationLimitPreAdicSpace P Aplus hAplus hP)) :=
  (isIso_analyticLocus_ι_presentationLimitPreAdicSpace_iff P Aplus hAplus hP).mpr
    (spaAnalytic_eq_spa_of_isTateRing Aplus)

/-- Canonical homeomorphism between the underlying topological space of the analytic locus of
`presentationLimitPreAdicSpace P Aplus hAplus hP` and `↥(spaAnalyticSubspace Aplus)`. -/
noncomputable def presentationLimitAnalyticLocusHomeomorph :
    ((presentationLimitPreAdicSpace P Aplus hAplus hP).analyticLocus : Type u) ≃ₜ
      ↥(spaAnalyticSubspace Aplus) :=
  (preAdicAnalyticLocusHomeomorph
      (presentationLimitPreAdicSpace P Aplus hAplus hP)).trans
    (Homeomorph.setCongr
      (analyticPoints_presentationLimitPreAdicSpace_eq_spaAnalyticSubspace P Aplus hAplus hP))

/-- Applying `presentationLimitAnalyticLocusHomeomorph` recovers the underlying
point of `spa Aplus` via `(PreAdicSpace.analyticLocus.ι _).base`. -/
@[simp]
theorem presentationLimitAnalyticLocusHomeomorph_apply_val
    (x : (presentationLimitPreAdicSpace P Aplus hAplus hP).analyticLocus) :
    (presentationLimitAnalyticLocusHomeomorph P Aplus hAplus hP x).1 =
      (PreAdicSpace.analyticLocus.ι (presentationLimitPreAdicSpace P Aplus hAplus hP)).base x :=
  (rfl)

/-- Canonical homeomorphism identifying the analytic locus of
`presentationLimitPreAdicSpace P Aplus hAplus hP` with the analytic locus subspace of the separated
quotient `Spa(A / closure(0), A⁺ / ...)`. -/
noncomputable def presentationLimitAnalyticLocusSeparationHomeomorph :
    ((presentationLimitPreAdicSpace P Aplus hAplus hP).analyticLocus : Type u) ≃ₜ
      ↥(spaAnalyticSubspace (separationQuotientPlus Aplus)) :=
  (presentationLimitAnalyticLocusHomeomorph P Aplus hAplus hP).trans
    (spaAnalyticSeparationHomeomorph Aplus).symm

/-- Applying `presentationLimitAnalyticLocusSeparationHomeomorph` matches
`(spaSeparationQuotientHomeomorph Aplus).symm` composed with `analyticLocus.ι`. -/
@[simp]
theorem presentationLimitAnalyticLocusSeparationHomeomorph_apply_val
    (x : (presentationLimitPreAdicSpace P Aplus hAplus hP).analyticLocus) :
    (presentationLimitAnalyticLocusSeparationHomeomorph P Aplus hAplus hP x).1 =
      (spaSeparationQuotientHomeomorph Aplus).symm
        ((PreAdicSpace.analyticLocus.ι (presentationLimitPreAdicSpace P Aplus hAplus hP)).base x) :=
  (rfl)

/-- The analytic locus of `presentationLimitPreAdicSpace` is a compact topological space. -/
theorem compactSpace_presentationLimitAnalyticLocus :
    CompactSpace ((presentationLimitPreAdicSpace P Aplus hAplus hP).analyticLocus : Type u) := by
  have : IsHuberRing A := ⟨⟨P⟩⟩
  have : CompactSpace ↥(spaAnalyticSubspace Aplus) := compactSpace_spaAnalyticSubspace Aplus
  exact (presentationLimitAnalyticLocusHomeomorph
    P Aplus hAplus hP).symm.compactSpace

/-- **Adic-homomorphism criterion on `presentationLimitPreAdicSpaceComap`**: for complete Huber
target `B`, the pre-adic morphism induced by a continuous `φ : A →+* B` maps analytic points to
analytic points if and only if `φ` is adic. -/
theorem presentationLimitPreAdicSpaceComap_mapsTo_analyticPoints_iff
    {B : Type u} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [CompleteSpace B] [T2Space B] [IsHuberRing B] [IsHuberRing A]
    (P' : PairOfDefinition B) {Bplus : Subring B}
    (hBplus : ∀ ⦃b⦄, b ∈ Bplus → IsPowerBounded b) (hP' : P'.ringOfDefinition ≤ Bplus)
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Bplus))
      (presentationLimitPresheaf P' Bplus))
    (φ : A →+* B) (hφ : Continuous φ) (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) :
    Set.MapsTo
        (presentationLimitPreAdicSpaceComap φ hφ hplus hAplus hBplus hP hP' hsheaf).base
        (presentationLimitPreAdicSpace P' Bplus hBplus hP').analyticPoints
        (presentationLimitPreAdicSpace P Aplus hAplus hP).analyticPoints ↔
      IsAdicHom φ :=
  mapsTo_analyticPoints_presentationLimitPreAdicSpaceComap_iff P hAplus hP P' hBplus hP'
    hsheaf φ hφ hplus

/-- Preimage form of the adic-homomorphism criterion on `presentationLimitPreAdicSpaceComap`. -/
theorem presentationLimitPreAdicSpaceComap_preimage_analyticPoints_eq_iff
    {B : Type u} [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [CompleteSpace B] [T2Space B] [IsHuberRing B] [IsHuberRing A]
    (P' : PairOfDefinition B) {Bplus : Subring B}
    (hBplus : ∀ ⦃b⦄, b ∈ Bplus → IsPowerBounded b) (hP' : P'.ringOfDefinition ≤ Bplus)
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Bplus))
      (presentationLimitPresheaf P' Bplus))
    (φ : A →+* B) (hφ : Continuous φ) (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) :
    (presentationLimitPreAdicSpaceComap φ hφ hplus hAplus hBplus hP hP' hsheaf).base ⁻¹'
        (presentationLimitPreAdicSpace P Aplus hAplus hP).analyticPoints =
      (presentationLimitPreAdicSpace P' Bplus hBplus hP').analyticPoints ↔
      IsAdicHom φ := by
  rw [PreAdicSpace.preimage_analyticPoints_eq_iff_mapsTo]
  exact presentationLimitPreAdicSpaceComap_mapsTo_analyticPoints_iff
    P Aplus hAplus hP P' hBplus hP' hsheaf φ hφ hplus

/-- An adic homomorphism `φ : A →+* B` induces a canonical morphism on analytic loci between the
corresponding presentation-limit pre-adic spaces. -/
noncomputable def presentationLimitPreAdicSpaceComapAnalyticLocusMap
    {B : Type u} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    (P' : PairOfDefinition B) {Bplus : Subring B}
    (hBplus : ∀ ⦃b⦄, b ∈ Bplus → IsPowerBounded b) (hP' : P'.ringOfDefinition ≤ Bplus)
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Bplus))
      (presentationLimitPresheaf P' Bplus))
    {φ : A →+* B} (hφ : IsAdicHom φ) (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) :
    (presentationLimitPreAdicSpace P' Bplus hBplus hP').analyticLocus ⟶
      (presentationLimitPreAdicSpace P Aplus hAplus hP).analyticLocus :=
  PreAdicSpace.analyticLocusMap
    (presentationLimitPreAdicSpaceComap φ hφ.continuous hplus hAplus hBplus hP hP' hsheaf)
    (hφ.mapsTo_analyticPoints_presentationLimitPreAdicSpaceComap P P' hAplus hBplus hP hP'
      hsheaf hplus)

/-- Commutativity of `presentationLimitPreAdicSpaceComapAnalyticLocusMap` with the analytic-locus
inclusions. -/
@[simp]
theorem presentationLimitPreAdicSpaceComapAnalyticLocusMap_comp_ι
    {B : Type u} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    (P' : PairOfDefinition B) {Bplus : Subring B}
    (hBplus : ∀ ⦃b⦄, b ∈ Bplus → IsPowerBounded b) (hP' : P'.ringOfDefinition ≤ Bplus)
    (hsheaf : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Bplus))
      (presentationLimitPresheaf P' Bplus))
    {φ : A →+* B} (hφ : IsAdicHom φ) (hplus : ∀ a ∈ Aplus, φ a ∈ Bplus) :
    presentationLimitPreAdicSpaceComapAnalyticLocusMap P Aplus hAplus hP P' hBplus hP'
        hsheaf hφ hplus ≫
      PreAdicSpace.analyticLocus.ι (presentationLimitPreAdicSpace P Aplus hAplus hP) =
    PreAdicSpace.analyticLocus.ι (presentationLimitPreAdicSpace P' Bplus hBplus hP') ≫
      presentationLimitPreAdicSpaceComap φ hφ.continuous hplus hAplus hBplus hP hP' hsheaf :=
  PreAdicSpace.analyticLocusMap_ι _ _

end PresentationLimitBridge

/-! ### Section 5: Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private def nnnormValuation {K : Type*} [NontriviallyNormedField K]
    (hultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) : Valuation K NNReal where
  toFun x := ‖x‖₊
  map_zero' := nnNorm_zero
  map_one' := nnNorm_one
  map_mul' x y := nnNorm_mul x y
  map_add_le_max' x y := by
    change (‖x + y‖ : ℝ) ≤ max (‖x‖ : ℝ) (‖y‖ : ℝ)
    exact hultra x y

private theorem isContinuous_nnnormValuation {K : Type*} [NontriviallyNormedField K]
    (hultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) :
    (nnnormValuation hultra).IsContinuous := by
  rw [Valuation.isContinuous_def]
  intro b
  have hset : {a : K | nnnormValuation hultra a < nnnormValuation hultra b} =
      Metric.ball (0 : K) ‖b‖ := by
    ext a
    simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
    exact Iff.rfl
  rw [hset]
  exact Metric.isOpen_ball

private theorem ofValuation_nnnormValuation_mem_spa {K : Type*} [NontriviallyNormedField K]
    (hultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (Aplus : Subring K)
    (hAplus : ∀ x ∈ Aplus, ‖x‖ ≤ 1) :
    ofValuation (nnnormValuation hultra) ∈ spa Aplus := by
  rw [mem_spa_iff]
  refine ⟨(isContinuous_ofValuation_iff _).mpr (isContinuous_nnnormValuation hultra), ?_⟩
  intro a ha
  rw [vle_ofValuation, map_one]
  exact hAplus a ha

/-- **Witness 1 (Nontrivially normed ultrametric field)**: every nontrivially normed field `K`
satisfying the ultrametric triangle inequality is a Tate ring; for any subring `Aplus ⊆ {‖x‖ ≤ 1}`,
the analytic locus equals `spa Aplus`, is nonempty, and yields a nonempty
`spaAnalyticSeparationHomeomorph`. -/
theorem witness_nontriviallyNormedUltrametricField (K : Type*) [NontriviallyNormedField K]
    (hultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (Aplus : Subring K) (hAplus : ∀ x ∈ Aplus, ‖x‖ ≤ 1) :
    IsTateRing K ∧
      spaAnalytic Aplus = spa Aplus ∧
      (spaAnalytic Aplus).Nonempty ∧
      Nonempty ↥(spaAnalyticSubspace Aplus) ∧
      Nonempty ↥(spaAnalyticSubspace (separationQuotientPlus Aplus)) := by
  have hdist : IsUltrametricDist K :=
    ⟨fun x y z ↦ by
      simpa only [dist_eq_norm, sub_add_sub_cancel] using hultra (x - y) (y - z)⟩
  have hTate : IsTateRing K := IsTateRing.of_nontriviallyNormedField K
  have heq : spaAnalytic Aplus = spa Aplus := spaAnalytic_eq_spa_of_isTateRing Aplus
  have hmem : ofValuation (nnnormValuation hultra) ∈ spaAnalytic Aplus := by
    rw [heq]
    exact ofValuation_nnnormValuation_mem_spa hultra Aplus hAplus
  have hne : (spaAnalytic Aplus).Nonempty := ⟨_, hmem⟩
  have hsub : Nonempty ↥(spaAnalyticSubspace Aplus) :=
    Set.nonempty_coe_sort.mpr ((spaAnalyticSubspace_nonempty_iff _).mpr hne)
  have hsep : Nonempty ↥(spaAnalyticSubspace (separationQuotientPlus Aplus)) :=
    ⟨(spaAnalyticSeparationHomeomorph Aplus).symm hsub.some⟩
  exact ⟨hTate, heq, hne, hsub, hsep⟩

/-- **Concrete Tate-ring witness (`ℚ_[2]`)**: there exists a Tate ring with nonempty analytic locus
equal to its adic spectrum and nonempty separated-quotient analytic locus. -/
theorem exists_tateRing_nonempty_spaAnalytic_separationHomeomorph :
    ∃ (A : Type) (_ : CommRing A) (_ : TopologicalSpace A) (_ : IsTopologicalRing A)
      (_ : IsTateRing A) (Aplus : Subring A),
      spaAnalytic Aplus = spa Aplus ∧
        (spaAnalytic Aplus).Nonempty ∧
        Nonempty ↥(spaAnalyticSubspace Aplus) ∧
        Nonempty ↥(spaAnalyticSubspace (separationQuotientPlus Aplus)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hw := witness_nontriviallyNormedUltrametricField ℚ_[2]
    (fun x y ↦ IsUltrametricDist.norm_add_le_max x y)
    (powerBoundedSubring ℚ_[2])
    (fun x hx ↦ (isPowerBounded_iff_norm_le_one (K := ℚ_[2])).mp
      (mem_powerBoundedSubring.mp hx))
  exact ⟨ℚ_[2], inferInstance, inferInstance, inferInstance, hw.1,
    powerBoundedSubring ℚ_[2], hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2⟩

/-- **Concrete non-Tate Huber witness (`ℤ_[2]`)**: there exists a Huber ring whose analytic locus
is simultaneously nonempty and a strict subset of its adic spectrum. -/
theorem exists_huberRing_nonempty_strict_spaAnalytic :
    ∃ (A : Type) (_ : CommRing A) (_ : TopologicalSpace A) (_ : IsTopologicalRing A)
      (_ : IsHuberRing A) (Aplus : Subring A),
      (spaAnalytic Aplus).Nonempty ∧ spaAnalytic Aplus ≠ spa Aplus := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨ℤ_[2], inferInstance, inferInstance, inferInstance, inferInstance, ⊤, ?_, ?_⟩
  · rw [spaAnalytic_padicInt]
    exact Set.singleton_nonempty _
  · intro heq
    have htriv : trivialSection (⊤ : PrimeSpectrum ℤ_[2]) ∈ spa (⊤ : Subring ℤ_[2]) := by
      rw [spa_padicInt]
      simp
    rw [← heq] at htriv
    have hana : IsAnalyticPoint (trivialSection (⊤ : PrimeSpectrum ℤ_[2])) :=
      ((mem_spaAnalytic_iff _ _).mp htriv).2
    have hmem : IsOpen ((⊤ : PrimeSpectrum ℤ_[2]).asIdeal : Set ℤ_[2]) :=
      (trivialSection_mem_spa_iff (⊤ : Subring ℤ_[2]) (⊤ : PrimeSpectrum ℤ_[2])).mp
        (spaAnalytic_subset_spa _ htriv)
    have hsupp : (trivialSection (⊤ : PrimeSpectrum ℤ_[2])).supp =
        (⊤ : PrimeSpectrum ℤ_[2]).asIdeal := by
      ext a
      rw [mem_supp_iff, trivialSection_vle_iff]
      simp
    exact (isAnalyticPoint_def _).mp hana (hsupp ▸ hmem)

/-- **Witness 2 (Discrete ring `ℤ`)**: with the discrete topology on `ℤ`, every plus ring `Aplus`
has empty `spaAnalytic Aplus`, nonempty `spa Aplus`, and empty separated-quotient analytic locus. -/
theorem witness_discreteInt_empty_spaAnalytic (Aplus : Subring ℤ) :
    (spa Aplus).Nonempty ∧
      spaAnalytic Aplus = ∅ ∧
      spaAnalyticSubspace Aplus = ∅ ∧
      IsEmpty ↥(spaAnalyticSubspace (separationQuotientPlus Aplus)) := by
  have hne : (spa Aplus).Nonempty := by
    refine ⟨trivialSection ⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    exact (trivialSection_mem_spa_iff Aplus ⟨⊥, Ideal.isPrime_bot⟩).mpr (isOpen_discrete _)
  have hempty : spaAnalytic Aplus = ∅ := spaAnalytic_eq_empty_of_discrete Aplus
  have hsub : spaAnalyticSubspace Aplus = ∅ := spaAnalyticSubspace_eq_empty_of_discrete Aplus
  have hsep : IsEmpty ↥(spaAnalyticSubspace (separationQuotientPlus Aplus)) := by
    refine ⟨fun v ↦ ?_⟩
    have hv : (spaAnalyticSeparationHomeomorph Aplus v).1 ∈ (∅ : Set (spa Aplus)) :=
      hsub ▸ (spaAnalyticSeparationHomeomorph Aplus v).2
    exact hv
  exact ⟨hne, hempty, hsub, hsep⟩

/-- On discrete `ℤ`, the analytic-locus inclusion of `presentationLimitPreAdicSpace` is not an
isomorphism. -/
theorem not_isIso_analyticLocus_ι_discreteInt :
    ¬ IsIso (PreAdicSpace.analyticLocus.ι
        (presentationLimitPreAdicSpace (PairOfDefinition.discrete ℤ) (⊤ : Subring ℤ)
          (fun a _ ↦
            (PairOfDefinition.discrete ℤ).isBounded_ringOfDefinition.isPowerBounded_of_mem
              (a := a) (by rw [PairOfDefinition.discrete_ringOfDefinition]; trivial))
          (fun _ _ ↦ trivial))) := by
  intro hiso
  have heq := (isIso_analyticLocus_ι_presentationLimitPreAdicSpace_iff
    (PairOfDefinition.discrete ℤ) (⊤ : Subring ℤ) _ _).mp hiso
  have hw := witness_discreteInt_empty_spaAnalytic (⊤ : Subring ℤ)
  rw [hw.2.1] at heq
  exact hw.1.ne_empty heq.symm

end NonVacuityWitnesses

end AlgebraicGeometry.SpaPreAdicInterop
