/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_5.Basic
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_5.StrictLF
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_5.TensorProduct
public import Mathlib.Analysis.LocallyConvex.Montel
public import Mathlib.NumberTheory.NumberField.FiniteAdeleRing

import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_5.Boundedness
import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_5.SchwartzBruhat

/-!
# Complements on the Finest Locally Convex Topology

This module assembles the complete theory of the finest locally convex topology
`TauCeti.finestLocallyConvexTopology` over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ under
standard Lean axioms, combining the foundational results of `SecC_2_5.Basic`,
`SecC_2_5.Boundedness`, `SecC_2_5.StrictLF`, `SecC_2_5.TensorProduct`, and
`SecC_2_5.SchwartzBruhat` into strong-dual nuclearity and Fréchet characterizations, full
three-topology tensor coincidence ($\pi = \varepsilon = \iota$), and concrete infinite-dimensional
and number-field Schwartz–Bruhat applications.

## Main definitions

* `PaperLib.LocallyConvex.FinestLocallyConvexTopology.injectiveTensorEquivFinest`: canonical
  topological linear equivalence `InjectiveTensorSpace 𝕜 E F ≃L[𝕜] FinestSpace (E ⊗[𝕜] F)` for
  countably linearly generated finest spaces.
* `PaperLib.LocallyConvex.FinestLocallyConvexTopology.inductiveTensorEquivProjective`,
  `PaperLib.LocallyConvex.FinestLocallyConvexTopology.inductiveTensorEquivInjective`,
  `PaperLib.LocallyConvex.FinestLocallyConvexTopology.projectiveTensorEquivInjective`: mutual
  topological linear equivalences among the inductive, projective, and injective tensor products
  of countably linearly generated finest spaces.

## Main results

* `PaperLib.LocallyConvex.FinestLocallyConvexTopology.isNuclearSpace_strongDual`,
  `PaperLib.LocallyConvex.FinestLocallyConvexTopology.isFrechetSpace_strongDual_of_countable_span`,
  `PaperLib.LocallyConvex.FinestLocallyConvexTopology.isFrechetSpace_strongDual_of_rank_le_aleph0`,
  `PaperLib.LocallyConvex.FinestLocallyConvexTopology.isFrechetSpace_strongDual_iff_countable_span`:
  nuclearity of `StrongDual 𝕜 E` in arbitrary dimension and sharp Fréchet characterization in
  countable dimension.
* `PaperLib.LocallyConvex.FinestLocallyConvexTopology.countable_dimension_properties`:
  consolidated strict LF, completeness, nuclearity, Montel, and nuclear Fréchet strong-dual
  structure theorem for countably linearly generated finest spaces.
* `PaperLib.LocallyConvex.FinestLocallyConvexTopology` tensor-coincidence theorems:
  `injectiveTensorTopology_eq_finest_of_countable_span`,
  `injectiveTensor_topologicalSpace_eq_finest_of_countable_span`,
  `completeSpace_injectiveTensor_of_countable_span`,
  `tensorProduct_finest_coincide_and_complete`:
  full coincidence and completeness of the projective, injective, and inductive tensor topologies on
  countably linearly generated finest spaces.
* `PaperLib.LocallyConvex.FinestSpace.isNuclearSpace_strongDual`,
  `PaperLib.LocallyConvex.FinestSpace.isFrechetSpace_strongDual_of_countable_span`,
  `PaperLib.LocallyConvex.FinestSpace.countable_dimension_properties`,
  `PaperLib.LocallyConvex.FinestSpace.tensorProduct_coincide_and_complete`: bundled
  `LocallyConvex.FinestSpace` companions.
* `PaperLib.LocallyConvex.FinestSpace.finsupp_nat_properties`,
  `PaperLib.LocallyConvex.FinestSpace.finsupp_nat_tensorProduct_coincide_and_complete`,
  `PaperLib.NumberField.schwartzBruhat_adicCompletion_properties`,
  `PaperLib.NumberField.schwartzBruhat_finsetProd_adicCompletion_properties`,
  `PaperLib.NumberField.schwartzBruhat_finiteAdeleRing_properties`,
  `PaperLib.NumberField.schwartzBruhat_adicCompletion_compl_properties`,
  `PaperLib.NumberField.schwartzBruhat_split_tensorProduct_coincide_and_complete`,
  `PaperLib.NumberField.schwartzBruhat_rat_finiteAdeleRing_properties`: concrete witnesses on
  $\mathbb{K}^{(\mathbb{N})}$ and number-field Schwartz–Bruhat spaces ($K_v$,
  $\prod_{v \in S} K_v$, $\mathbb{A}_K^f$, and $\prod'_{v \notin S} (K_v, \mathcal{O}_{K_v})$).

## References

* H. H. Schaefer and M. P. Wolff, *Topological Vector Spaces*, Springer, 1999,
  DOI: `10.1007/978-1-4612-1468-7`.
* G. Köthe, *Topological Vector Spaces I*, Springer, 1983, DOI: `10.1007/978-3-642-64988-2`.
* A. Grothendieck, *Produits tensoriels topologiques et espaces nucléaires*, Mem. Amer. Math. Soc.
  **16** (1955), DOI: `10.1090/memo/0016`.
* S. A. Saxon, *Nuclear and product spaces, Baire-like spaces, and the strongest locally convex
  topology*, Math. Ann. **197** (1972), 87–106, DOI: `10.1007/bf01419586`.
* P. P. Narayanaswami and S. A. Saxon, *(LF)-spaces, quasi-Baire spaces and the strongest locally
  convex topology*, Math. Ann. (1986), DOI: `10.1007/bf01458598`.
* F. Bruhat, *Distributions sur un groupe localement compact et applications à l'étude des
  représentations des groupes $p$-adiques*, Bull. Soc. Math. France (1961),
  DOI: `10.24033/bsmf.1559`.
-/

public section

open Filter Set Topology
open scoped Cardinal NumberField RestrictedProduct TensorProduct

namespace PaperLib.LocallyConvex.FinestLocallyConvexTopology

open _root_.LocallyConvex
open _root_.LocallyConvex.FinestLocallyConvexTopology

section StrongDualNuclearFrechet

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [t : TopologicalSpace E]

/-- The strong dual of any space carrying `TauCeti.finestLocallyConvexTopology E` is nuclear (in
arbitrary dimension). -/
theorem isNuclearSpace_strongDual (ht : t = TauCeti.finestLocallyConvexTopology E) :
    IsNuclearSpace 𝕜 (StrongDual 𝕜 E) := by
  let b := Module.Basis.ofVectorSpace 𝕜 E
  have _ : IsNuclearSpace 𝕜 (Module.Basis.ofVectorSpaceIndex 𝕜 E → 𝕜) := IsNuclearSpace.pi_field
  exact IsNuclearSpace.of_continuousLinearEquiv (strongDualEquivPi ht b)

/-- If `E` is countably `𝕜`-linearly generated and carries `TauCeti.finestLocallyConvexTopology E`,
then its strong dual `StrongDual 𝕜 E` is a Fréchet space. -/
theorem isFrechetSpace_strongDual_of_countable_span
    (ht : t = TauCeti.finestLocallyConvexTopology E)
    (hcnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤) :
    IsFrechetSpace 𝕜 (StrongDual 𝕜 E) := by
  let b := Module.Basis.ofVectorSpace 𝕜 E
  have _ : Countable (Module.Basis.ofVectorSpaceIndex 𝕜 E) :=
    (Submodule.exists_countable_span_iff_countable_basisIndex (𝕜 := 𝕜)).mp hcnt
  have hF_pi : IsFrechetSpace 𝕜 (Module.Basis.ofVectorSpaceIndex 𝕜 E → 𝕜) :=
    IsFrechetSpace.pi (𝕜 := 𝕜) (E := fun _ ↦ 𝕜) (hE := fun _ ↦ IsFrechetSpace.of_normed)
  exact hF_pi.of_continuousLinearEquiv (strongDualEquivPi ht b)

/-- If `Module.rank 𝕜 E ≤ ℵ₀` and `E` carries `TauCeti.finestLocallyConvexTopology E`, then its
strong dual `StrongDual 𝕜 E` is a Fréchet space. -/
theorem isFrechetSpace_strongDual_of_rank_le_aleph0
    (ht : t = TauCeti.finestLocallyConvexTopology E) (hrank : Module.rank 𝕜 E ≤ ℵ₀) :
    IsFrechetSpace 𝕜 (StrongDual 𝕜 E) :=
  isFrechetSpace_strongDual_of_countable_span ht
    (Submodule.exists_countable_span_iff_rank_le_aleph0.mpr hrank)

private lemma countable_of_firstCountableTopology_pi {ι : Type*}
    (hfc : FirstCountableTopology (ι → 𝕜)) : Countable ι := by
  classical
  obtain ⟨U, hU⟩ := (𝓝 (0 : ι → 𝕜)).exists_antitone_basis
  have hpi : (𝓝 (0 : ι → 𝕜)).HasBasis
      (fun Ir : Set ι × ℝ ↦ Ir.1.Finite ∧ 0 < Ir.2)
      (fun Ir ↦ Ir.1.pi fun _ ↦ Metric.ball (0 : 𝕜) Ir.2) := by
    rw [nhds_pi]
    exact Filter.HasBasis.pi_self (Metric.nhds_basis_ball (x := (0 : 𝕜)))
  have hstep : ∀ n : ℕ, ∃ s : Set ι, s.Finite ∧ ∃ ε : ℝ, 0 < ε ∧
      (s.pi fun _ ↦ Metric.ball (0 : 𝕜) ε) ⊆ U n := fun n ↦ by
    obtain ⟨⟨s, ε⟩, ⟨hs, hε⟩, hsub⟩ := hpi.mem_iff.mp (hU.mem n)
    exact ⟨s, hs, ε, hε, hsub⟩
  choose s hs_fin ε hε hsub using hstep
  have huniv : ⋃ n : ℕ, s n = Set.univ := by
    refine Set.eq_univ_of_forall fun i₀ ↦ ?_
    have hnhds : (fun f : ι → 𝕜 ↦ f i₀) ⁻¹' Metric.ball (0 : 𝕜) 1 ∈ 𝓝 (0 : ι → 𝕜) :=
      (continuous_apply i₀).continuousAt.preimage_mem_nhds
        (by simpa using Metric.ball_mem_nhds (0 : 𝕜) zero_lt_one)
    obtain ⟨N, hUN⟩ := hU.mem_iff.mp hnhds
    refine Set.mem_iUnion.mpr ⟨N, ?_⟩
    by_contra hi₀
    let f : ι → 𝕜 := fun i ↦ if i = i₀ then 1 else 0
    have hf_mem : f ∈ (s N).pi (fun _ ↦ Metric.ball (0 : 𝕜) (ε N)) := fun i hi ↦ by
      have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hi)
      simp [f, hne, hε N]
    have hf1 : f i₀ ∈ Metric.ball (0 : 𝕜) 1 := hUN (hsub N hf_mem)
    simp [f] at hf1
  exact Set.countable_univ_iff.mp (huniv ▸ Set.countable_iUnion fun n ↦ (hs_fin n).countable)

/-- Sharp characterization of strong-dual metrizability: for a space carrying
`TauCeti.finestLocallyConvexTopology E`, `StrongDual 𝕜 E` is a Fréchet space if and only if `E` is
countably `𝕜`-linearly generated. -/
theorem isFrechetSpace_strongDual_iff_countable_span
    (ht : t = TauCeti.finestLocallyConvexTopology E) :
    IsFrechetSpace 𝕜 (StrongDual 𝕜 E) ↔
      ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤ := by
  refine ⟨fun hF ↦ ?_, isFrechetSpace_strongDual_of_countable_span ht⟩
  let b := Module.Basis.ofVectorSpace 𝕜 E
  have _ : FirstCountableTopology (StrongDual 𝕜 E) := hF.firstCountableTopology
  have hfc : FirstCountableTopology (Module.Basis.ofVectorSpaceIndex 𝕜 E → 𝕜) :=
    (strongDualEquivPi ht b).symm.toHomeomorph.isEmbedding.firstCountableTopology
  have _ : Countable (Module.Basis.ofVectorSpaceIndex 𝕜 E) :=
    countable_of_firstCountableTopology_pi (𝕜 := 𝕜) hfc
  exact (Submodule.exists_countable_span_iff_countable_basisIndex (𝕜 := 𝕜)).mpr inferInstance

end StrongDualNuclearFrechet

/-! ### Consolidated structure theorem for countable-dimensional finest spaces -/

section CountableDimSummary

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [u : UniformSpace E] [IsUniformAddGroup E]

/-- **Countable-dimensional structure theorem for the finest locally convex topology**: if `E` is
countably `𝕜`-linearly generated and carries a compatible group uniformity inducing
`TauCeti.finestLocallyConvexTopology E`, then `E` is a complete, nuclear, Montel, strict LF-space
whose strong dual `StrongDual 𝕜 E` is a nuclear Fréchet space. -/
theorem countable_dimension_properties
    (ht : u.toTopologicalSpace = TauCeti.finestLocallyConvexTopology E)
    (hcnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤) :
    IsStrictLFSpace 𝕜 E ∧
      CompleteSpace E ∧
      IsNuclearSpace 𝕜 E ∧
      MontelSpace 𝕜 E ∧
      IsNuclearSpace 𝕜 (StrongDual 𝕜 E) ∧
      IsFrechetSpace 𝕜 (StrongDual 𝕜 E) :=
  ⟨isStrictLFSpace_of_countable_span ht hcnt,
    completeSpace ht,
    isNuclearSpace_of_countable_span ht hcnt,
    montelSpace ht,
    isNuclearSpace_strongDual ht,
    isFrechetSpace_strongDual_of_countable_span ht hcnt⟩

end CountableDimSummary

/-! ### Injective tensor product and full three-topology tensor coincidence -/

section FullTensorCoincidence

private lemma finest_eq_of_induced_equiv {𝕜 A B : Type*} [RCLike 𝕜]
    [AddCommGroup A] [Module 𝕜 A] [Module ℝ A] [IsScalarTower ℝ 𝕜 A]
    [AddCommGroup B] [Module 𝕜 B] [Module ℝ B] [IsScalarTower ℝ 𝕜 B] (e : A ≃ₗ[𝕜] B) :
    TopologicalSpace.induced e (TauCeti.finestLocallyConvexTopology B) =
      TauCeti.finestLocallyConvexTopology A := by
  let _ : TopologicalSpace B := TauCeti.finestLocallyConvexTopology B
  have _ : ContinuousSMul 𝕜 B := continuousSMul
  have _ : ContinuousSMul ℝ B := IsScalarTower.continuousSMul 𝕜
  have _ : LocallyConvexSpace ℝ B := locallyConvexSpace
  refine le_antisymm ?_ ?_
  · have hcont : @Continuous B A (TauCeti.finestLocallyConvexTopology B)
        (TauCeti.finestLocallyConvexTopology A) e.symm := by
      let _ : TopologicalSpace A := TauCeti.finestLocallyConvexTopology A
      exact continuous_linearMap e.symm.toLinearMap
    have hcomp : @Continuous A A
        (TopologicalSpace.induced e (TauCeti.finestLocallyConvexTopology B))
        (TauCeti.finestLocallyConvexTopology A) (e.symm ∘ e) :=
      @Continuous.comp A B A
        (TopologicalSpace.induced e (TauCeti.finestLocallyConvexTopology B))
        (TauCeti.finestLocallyConvexTopology B) (TauCeti.finestLocallyConvexTopology A)
        e e.symm hcont (@continuous_induced_dom A B e (TauCeti.finestLocallyConvexTopology B))
    rw [show (e.symm ∘ e : A → A) = id from funext e.symm_apply_apply] at hcomp
    exact (@continuous_id_iff_le A _ _).mp hcomp
  · let _ : TopologicalSpace A :=
      TopologicalSpace.induced e (TauCeti.finestLocallyConvexTopology B)
    have _ : IsTopologicalAddGroup A := isTopologicalAddGroup_induced e.toLinearMap
    have _ : ContinuousSMul ℝ A := continuousSMul_induced (e.restrictScalars ℝ)
    have _ : LocallyConvexSpace ℝ A :=
      LocallyConvexSpace.induced ((e.restrictScalars ℝ).toLinearMap)
    exact TauCeti.FinestLocallyConvexTopology.le _

private lemma injectiveTensor_topologicalSpace_eq_induced {𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] :
    (inferInstance : TopologicalSpace (InjectiveTensorSpace 𝕜 E F)) =
      TopologicalSpace.induced (InjectiveTensorSpace.equiv 𝕜 E F)
        (injectiveTensorTopology 𝕜 E F) := by
  let e := InjectiveTensorSpace.equiv 𝕜 E F
  have h₁ : @Continuous (InjectiveTensorSpace 𝕜 E F) (E ⊗[𝕜] F)
      inferInstance (injectiveTensorTopology 𝕜 E F) e := by
    let _ : TopologicalSpace (E ⊗[𝕜] F) := injectiveTensorTopology 𝕜 E F
    exact InjectiveTensorSpace.withSeminorms.continuous_of_isBounded
      (withSeminorms_injectiveTensorTopology 𝕜 E F) e.toLinearMap fun pq ↦
        ⟨{pq}, 1, fun u ↦ by simp [e]⟩
  have h₂ : @Continuous (E ⊗[𝕜] F) (InjectiveTensorSpace 𝕜 E F)
      (injectiveTensorTopology 𝕜 E F) inferInstance e.symm := by
    let _ : TopologicalSpace (E ⊗[𝕜] F) := injectiveTensorTopology 𝕜 E F
    exact (withSeminorms_injectiveTensorTopology 𝕜 E F).continuous_of_isBounded
      InjectiveTensorSpace.withSeminorms e.symm.toLinearMap fun pq ↦
        ⟨{pq}, 1, fun z ↦ by simp [e]⟩
  refine le_antisymm ((@continuous_iff_le_induced _ _ e _ _).mp h₁) ?_
  have hcomp : @Continuous (InjectiveTensorSpace 𝕜 E F)
      (InjectiveTensorSpace 𝕜 E F)
      (TopologicalSpace.induced e (injectiveTensorTopology 𝕜 E F))
      inferInstance (e.symm ∘ e) :=
    @Continuous.comp _ (E ⊗[𝕜] F) _
      (TopologicalSpace.induced e (injectiveTensorTopology 𝕜 E F))
      (injectiveTensorTopology 𝕜 E F) inferInstance
      e e.symm h₂ (@continuous_induced_dom _ _ e (injectiveTensorTopology 𝕜 E F))
  rw [show (e.symm ∘ e : InjectiveTensorSpace 𝕜 E F → _) = id from
    funext e.symm_apply_apply] at hcomp
  exact (@continuous_id_iff_le _ _ _).mp hcomp

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [tE : TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F] [tF : TopologicalSpace F]

/-- When `E` and `F` carry `TauCeti.finestLocallyConvexTopology` and both are countably
`𝕜`-linearly generated, the injective tensor topology on `E ⊗[𝕜] F` coincides with
`TauCeti.finestLocallyConvexTopology (E ⊗[𝕜] F)`. -/
theorem injectiveTensorTopology_eq_finest_of_countable_span
    (htE : tE = TauCeti.finestLocallyConvexTopology E)
    (htF : tF = TauCeti.finestLocallyConvexTopology F)
    (hE_cnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤)
    (hF_cnt : ∃ s : Set F, s.Countable ∧ Submodule.span 𝕜 s = ⊤) :
    injectiveTensorTopology 𝕜 E F =
      TauCeti.finestLocallyConvexTopology (E ⊗[𝕜] F) := by
  have _ : IsNuclearSpace 𝕜 E := isNuclearSpace_of_countable_span htE hE_cnt
  rw [injectiveTensorTopology_eq_projectiveTensorTopology_of_isNuclearSpace 𝕜 E F]
  exact projectiveTensorTopology_eq_finest_of_countable_span htE htF hE_cnt hF_cnt

/-- When `E` and `F` carry `TauCeti.finestLocallyConvexTopology` and are countably generated, the
topology on `InjectiveTensorSpace 𝕜 E F` equals `TauCeti.finestLocallyConvexTopology`. -/
theorem injectiveTensor_topologicalSpace_eq_finest_of_countable_span
    (htE : tE = TauCeti.finestLocallyConvexTopology E)
    (htF : tF = TauCeti.finestLocallyConvexTopology F)
    (hE_cnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤)
    (hF_cnt : ∃ s : Set F, s.Countable ∧ Submodule.span 𝕜 s = ⊤) :
    (inferInstance : TopologicalSpace (InjectiveTensorSpace 𝕜 E F)) =
      TauCeti.finestLocallyConvexTopology (InjectiveTensorSpace 𝕜 E F) := by
  rw [injectiveTensor_topologicalSpace_eq_induced,
    injectiveTensorTopology_eq_finest_of_countable_span htE htF hE_cnt hF_cnt]
  exact finest_eq_of_induced_equiv (InjectiveTensorSpace.equiv 𝕜 E F)

/-- The injective tensor product of two countably linearly generated spaces carrying
`TauCeti.finestLocallyConvexTopology` is complete. -/
theorem completeSpace_injectiveTensor_of_countable_span
    (htE : tE = TauCeti.finestLocallyConvexTopology E)
    (htF : tF = TauCeti.finestLocallyConvexTopology F)
    (hE_cnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤)
    (hF_cnt : ∃ s : Set F, s.Countable ∧ Submodule.span 𝕜 s = ⊤) :
    CompleteSpace (InjectiveTensorSpace 𝕜 E F) :=
  completeSpace
    (injectiveTensor_topologicalSpace_eq_finest_of_countable_span htE htF hE_cnt hF_cnt)

/-- Canonical topological linear isomorphism
`InjectiveTensorSpace 𝕜 E F ≃L[𝕜] FinestSpace (E ⊗[𝕜] F)` when `E` and `F` carry
`TauCeti.finestLocallyConvexTopology` and are countably generated. -/
@[expose] noncomputable def injectiveTensorEquivFinest
    (htE : tE = TauCeti.finestLocallyConvexTopology E)
    (htF : tF = TauCeti.finestLocallyConvexTopology F)
    (hE_cnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤)
    (hF_cnt : ∃ s : Set F, s.Countable ∧ Submodule.span 𝕜 s = ⊤) :
    InjectiveTensorSpace 𝕜 E F ≃L[𝕜] FinestSpace (E ⊗[𝕜] F) :=
  let e := (InjectiveTensorSpace.equiv 𝕜 E F).trans
    (FinestSpace.equiv (E ⊗[𝕜] F) 𝕜).symm
  { toLinearEquiv := e
    continuous_toFun := continuous_of_eq
      (injectiveTensor_topologicalSpace_eq_finest_of_countable_span htE htF hE_cnt hF_cnt)
      e.toLinearMap
    continuous_invFun := by
      have _ : ContinuousSMul ℝ (InjectiveTensorSpace 𝕜 E F) :=
        IsScalarTower.continuousSMul 𝕜
      exact (FinestSpace.liftCLM e.symm.toLinearMap).continuous }

@[simp, grind =]
theorem injectiveTensorEquivFinest_apply
    (htE : tE = TauCeti.finestLocallyConvexTopology E)
    (htF : tF = TauCeti.finestLocallyConvexTopology F)
    (hE_cnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤)
    (hF_cnt : ∃ s : Set F, s.Countable ∧ Submodule.span 𝕜 s = ⊤)
    (u : InjectiveTensorSpace 𝕜 E F) :
    injectiveTensorEquivFinest htE htF hE_cnt hF_cnt u = ⟨u.toTensorProduct⟩ := rfl

@[simp, grind =]
theorem injectiveTensorEquivFinest_symm_apply
    (htE : tE = TauCeti.finestLocallyConvexTopology E)
    (htF : tF = TauCeti.finestLocallyConvexTopology F)
    (hE_cnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤)
    (hF_cnt : ∃ s : Set F, s.Countable ∧ Submodule.span 𝕜 s = ⊤)
    (u : FinestSpace (E ⊗[𝕜] F)) :
    (injectiveTensorEquivFinest htE htF hE_cnt hF_cnt).symm u = ⟨u.toCarrier⟩ := rfl

/-- Canonical topological linear isomorphism
`InductiveTensorSpace 𝕜 E F ≃L[𝕜] ProjectiveTensor 𝕜 E F` for countably generated finest
spaces. -/
@[expose] noncomputable def inductiveTensorEquivProjective
    (htE : tE = TauCeti.finestLocallyConvexTopology E)
    (htF : tF = TauCeti.finestLocallyConvexTopology F)
    (hE_cnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤)
    (hF_cnt : ∃ s : Set F, s.Countable ∧ Submodule.span 𝕜 s = ⊤) :
    InductiveTensorSpace 𝕜 E F ≃L[𝕜] ProjectiveTensor 𝕜 E F :=
  (inductiveTensorEquivFinest htE htF).trans
    (projectiveTensorEquivFinest htE htF hE_cnt hF_cnt).symm

@[simp, grind =]
theorem inductiveTensorEquivProjective_apply
    (htE : tE = TauCeti.finestLocallyConvexTopology E)
    (htF : tF = TauCeti.finestLocallyConvexTopology F)
    (hE_cnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤)
    (hF_cnt : ∃ s : Set F, s.Countable ∧ Submodule.span 𝕜 s = ⊤)
    (u : InductiveTensorSpace 𝕜 E F) :
    inductiveTensorEquivProjective htE htF hE_cnt hF_cnt u = ⟨u.toTensorProduct⟩ := rfl

@[simp, grind =]
theorem inductiveTensorEquivProjective_symm_apply
    (htE : tE = TauCeti.finestLocallyConvexTopology E)
    (htF : tF = TauCeti.finestLocallyConvexTopology F)
    (hE_cnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤)
    (hF_cnt : ∃ s : Set F, s.Countable ∧ Submodule.span 𝕜 s = ⊤)
    (u : ProjectiveTensor 𝕜 E F) :
    (inductiveTensorEquivProjective htE htF hE_cnt hF_cnt).symm u = ⟨u.toTensorProduct⟩ := rfl

/-- Canonical topological linear isomorphism
`InductiveTensorSpace 𝕜 E F ≃L[𝕜] InjectiveTensorSpace 𝕜 E F` for countably generated finest
spaces. -/
@[expose] noncomputable def inductiveTensorEquivInjective
    (htE : tE = TauCeti.finestLocallyConvexTopology E)
    (htF : tF = TauCeti.finestLocallyConvexTopology F)
    (hE_cnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤)
    (hF_cnt : ∃ s : Set F, s.Countable ∧ Submodule.span 𝕜 s = ⊤) :
    InductiveTensorSpace 𝕜 E F ≃L[𝕜] InjectiveTensorSpace 𝕜 E F :=
  (inductiveTensorEquivFinest htE htF).trans
    (injectiveTensorEquivFinest htE htF hE_cnt hF_cnt).symm

@[simp, grind =]
theorem inductiveTensorEquivInjective_apply
    (htE : tE = TauCeti.finestLocallyConvexTopology E)
    (htF : tF = TauCeti.finestLocallyConvexTopology F)
    (hE_cnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤)
    (hF_cnt : ∃ s : Set F, s.Countable ∧ Submodule.span 𝕜 s = ⊤)
    (u : InductiveTensorSpace 𝕜 E F) :
    inductiveTensorEquivInjective htE htF hE_cnt hF_cnt u = ⟨u.toTensorProduct⟩ := rfl

@[simp, grind =]
theorem inductiveTensorEquivInjective_symm_apply
    (htE : tE = TauCeti.finestLocallyConvexTopology E)
    (htF : tF = TauCeti.finestLocallyConvexTopology F)
    (hE_cnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤)
    (hF_cnt : ∃ s : Set F, s.Countable ∧ Submodule.span 𝕜 s = ⊤)
    (u : InjectiveTensorSpace 𝕜 E F) :
    (inductiveTensorEquivInjective htE htF hE_cnt hF_cnt).symm u = ⟨u.toTensorProduct⟩ := rfl

/-- Canonical topological linear isomorphism
`ProjectiveTensor 𝕜 E F ≃L[𝕜] InjectiveTensorSpace 𝕜 E F` for countably generated finest
spaces. -/
@[expose] noncomputable def projectiveTensorEquivInjective
    (htE : tE = TauCeti.finestLocallyConvexTopology E)
    (htF : tF = TauCeti.finestLocallyConvexTopology F)
    (hE_cnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤)
    (hF_cnt : ∃ s : Set F, s.Countable ∧ Submodule.span 𝕜 s = ⊤) :
    ProjectiveTensor 𝕜 E F ≃L[𝕜] InjectiveTensorSpace 𝕜 E F :=
  (projectiveTensorEquivFinest htE htF hE_cnt hF_cnt).trans
    (injectiveTensorEquivFinest htE htF hE_cnt hF_cnt).symm

@[simp, grind =]
theorem projectiveTensorEquivInjective_apply
    (htE : tE = TauCeti.finestLocallyConvexTopology E)
    (htF : tF = TauCeti.finestLocallyConvexTopology F)
    (hE_cnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤)
    (hF_cnt : ∃ s : Set F, s.Countable ∧ Submodule.span 𝕜 s = ⊤)
    (u : ProjectiveTensor 𝕜 E F) :
    projectiveTensorEquivInjective htE htF hE_cnt hF_cnt u = ⟨u.toTensorProduct⟩ := rfl

@[simp, grind =]
theorem projectiveTensorEquivInjective_symm_apply
    (htE : tE = TauCeti.finestLocallyConvexTopology E)
    (htF : tF = TauCeti.finestLocallyConvexTopology F)
    (hE_cnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤)
    (hF_cnt : ∃ s : Set F, s.Countable ∧ Submodule.span 𝕜 s = ⊤)
    (u : InjectiveTensorSpace 𝕜 E F) :
    (projectiveTensorEquivInjective htE htF hE_cnt hF_cnt).symm u = ⟨u.toTensorProduct⟩ := rfl

/-- **Tensor product permanence of the finest locally convex topology**: if `E` and `F` are
countably `𝕜`-linearly generated and carry `TauCeti.finestLocallyConvexTopology`, then the
projective, injective, and inductive tensor topologies on `E ⊗[𝕜] F` all coincide with
`TauCeti.finestLocallyConvexTopology (E ⊗[𝕜] F)` and all three tensor products are complete. -/
theorem tensorProduct_finest_coincide_and_complete
    (htE : tE = TauCeti.finestLocallyConvexTopology E)
    (htF : tF = TauCeti.finestLocallyConvexTopology F)
    (hE_cnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤)
    (hF_cnt : ∃ s : Set F, s.Countable ∧ Submodule.span 𝕜 s = ⊤) :
    projectiveTensorTopology 𝕜 E F =
        TauCeti.finestLocallyConvexTopology (E ⊗[𝕜] F) ∧
      injectiveTensorTopology 𝕜 E F =
        TauCeti.finestLocallyConvexTopology (E ⊗[𝕜] F) ∧
      inductiveTensorTopology 𝕜 E F =
        TauCeti.finestLocallyConvexTopology (E ⊗[𝕜] F) ∧
      CompleteSpace (ProjectiveTensor 𝕜 E F) ∧
      CompleteSpace (InjectiveTensorSpace 𝕜 E F) ∧
      CompleteSpace (InductiveTensorSpace 𝕜 E F) :=
  ⟨projectiveTensorTopology_eq_finest_of_countable_span htE htF hE_cnt hF_cnt,
    injectiveTensorTopology_eq_finest_of_countable_span htE htF hE_cnt hF_cnt,
    inductiveTensorTopology_eq_finest htE htF,
    completeSpace_projectiveTensor_of_countable_span htE htF hE_cnt hF_cnt,
    completeSpace_injectiveTensor_of_countable_span htE htF hE_cnt hF_cnt,
    completeSpace_inductiveTensor htE htF⟩

end FullTensorCoincidence

end PaperLib.LocallyConvex.FinestLocallyConvexTopology

/-! ### Bundled `LocallyConvex.FinestSpace` companions and concrete witnesses -/

namespace PaperLib.LocallyConvex.FinestSpace

open _root_.LocallyConvex

section Bundled

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]

omit [Module ℝ E] [IsScalarTower ℝ 𝕜 E] in
private lemma countable_span_finestSpace
    (hcnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤) :
    ∃ s : Set (FinestSpace E), s.Countable ∧ Submodule.span 𝕜 s = ⊤ := by
  obtain ⟨s, hs_cnt, hs_span⟩ := hcnt
  refine ⟨(_root_.LocallyConvex.FinestSpace.equiv E 𝕜).symm '' s, hs_cnt.image _, ?_⟩
  change Submodule.span 𝕜 ((_root_.LocallyConvex.FinestSpace.equiv E 𝕜).symm.toLinearMap '' s) = ⊤
  rw [← Submodule.map_span, hs_span, Submodule.map_top, LinearEquiv.range]

/-- The strong dual of `FinestSpace E` is nuclear in arbitrary dimension. -/
theorem isNuclearSpace_strongDual : IsNuclearSpace 𝕜 (StrongDual 𝕜 (FinestSpace E)) :=
  PaperLib.LocallyConvex.FinestLocallyConvexTopology.isNuclearSpace_strongDual rfl

/-- When `E` is countably `𝕜`-linearly generated, the strong dual of `FinestSpace E` is a Fréchet
space. -/
theorem isFrechetSpace_strongDual_of_countable_span
    (hcnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤) :
    IsFrechetSpace 𝕜 (StrongDual 𝕜 (FinestSpace E)) :=
  PaperLib.LocallyConvex.FinestLocallyConvexTopology.isFrechetSpace_strongDual_of_countable_span
    rfl (countable_span_finestSpace hcnt)

/-- Consolidated countable-dimensional structure properties on `FinestSpace E`. -/
theorem countable_dimension_properties
    (hcnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤) :
    IsStrictLFSpace 𝕜 (FinestSpace E) ∧
      CompleteSpace (FinestSpace E) ∧
      IsNuclearSpace 𝕜 (FinestSpace E) ∧
      MontelSpace 𝕜 (FinestSpace E) ∧
      IsNuclearSpace 𝕜 (StrongDual 𝕜 (FinestSpace E)) ∧
      IsFrechetSpace 𝕜 (StrongDual 𝕜 (FinestSpace E)) :=
  PaperLib.LocallyConvex.FinestLocallyConvexTopology.countable_dimension_properties rfl
    (countable_span_finestSpace hcnt)

/-- Consolidated tensor-product coincidence and completeness on `FinestSpace E ⊗[𝕜] FinestSpace F`.
-/
theorem tensorProduct_coincide_and_complete
    (hE_cnt : ∃ s : Set E, s.Countable ∧ Submodule.span 𝕜 s = ⊤)
    (hF_cnt : ∃ s : Set F, s.Countable ∧ Submodule.span 𝕜 s = ⊤) :
    projectiveTensorTopology 𝕜 (FinestSpace E) (FinestSpace F) =
        TauCeti.finestLocallyConvexTopology (FinestSpace E ⊗[𝕜] FinestSpace F) ∧
      injectiveTensorTopology 𝕜 (FinestSpace E) (FinestSpace F) =
        TauCeti.finestLocallyConvexTopology (FinestSpace E ⊗[𝕜] FinestSpace F) ∧
      inductiveTensorTopology 𝕜 (FinestSpace E) (FinestSpace F) =
        TauCeti.finestLocallyConvexTopology (FinestSpace E ⊗[𝕜] FinestSpace F) ∧
      CompleteSpace (ProjectiveTensor 𝕜 (FinestSpace E) (FinestSpace F)) ∧
      CompleteSpace (InjectiveTensorSpace 𝕜 (FinestSpace E) (FinestSpace F)) ∧
      CompleteSpace (InductiveTensorSpace 𝕜 (FinestSpace E) (FinestSpace F)) :=
  PaperLib.LocallyConvex.FinestLocallyConvexTopology.tensorProduct_finest_coincide_and_complete
    rfl rfl (countable_span_finestSpace hE_cnt) (countable_span_finestSpace hF_cnt)

end Bundled

/-! ### Concrete infinite-dimensional witness on `ℕ →₀ 𝕜` -/

private lemma countable_span_finsupp_nat (𝕜 : Type*) [RCLike 𝕜] :
    ∃ s : Set (ℕ →₀ 𝕜), s.Countable ∧ Submodule.span 𝕜 s = ⊤ :=
  ⟨Set.range (Finsupp.basisSingleOne : Module.Basis ℕ 𝕜 (ℕ →₀ 𝕜)),
    Set.countable_range _, Finsupp.basisSingleOne.span_eq⟩

/-- **Concrete infinite-dimensional witness**: `FinestSpace (ℕ →₀ 𝕜)` is a nontrivial,
non-first-countable (hence non-metrizable), complete, nuclear, Montel, strict LF-space whose strong
dual is a nuclear Fréchet space. -/
theorem finsupp_nat_properties (𝕜 : Type*) [RCLike 𝕜] :
    let E := FinestSpace (ℕ →₀ 𝕜)
    Nontrivial E ∧ ¬ FirstCountableTopology E ∧ IsStrictLFSpace 𝕜 E ∧ CompleteSpace E ∧
      IsNuclearSpace 𝕜 E ∧ MontelSpace 𝕜 E ∧ IsNuclearSpace 𝕜 (StrongDual 𝕜 E) ∧
      IsFrechetSpace 𝕜 (StrongDual 𝕜 E) := by
  have hnot_fin : ¬ FiniteDimensional 𝕜 (FinestSpace (ℕ →₀ 𝕜)) := fun hfin ↦ by
    have : FiniteDimensional 𝕜 (ℕ →₀ 𝕜) :=
      Module.Finite.equiv (_root_.LocallyConvex.FinestSpace.equiv (ℕ →₀ 𝕜) 𝕜)
    let _ : Fintype ℕ :=
      FiniteDimensional.fintypeBasisIndex (Finsupp.basisSingleOne : Module.Basis ℕ 𝕜 (ℕ →₀ 𝕜))
    exact not_finite ℕ
  have hnot_fc : ¬ FirstCountableTopology (FinestSpace (ℕ →₀ 𝕜)) := by
    open _root_.LocallyConvex.FinestLocallyConvexTopology in
    rw [firstCountableTopology_iff_finiteDimensional (𝕜 := 𝕜) rfl]
    exact hnot_fin
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    countable_dimension_properties (𝕜 := 𝕜) (countable_span_finsupp_nat 𝕜)
  exact ⟨inferInstance, hnot_fc, h1, h2, h3, h4, h5, h6⟩

/-- On the tensor square of `FinestSpace (ℕ →₀ 𝕜)`, the projective, injective, and inductive tensor
topologies all coincide with the finest locally convex topology and are complete. -/
theorem finsupp_nat_tensorProduct_coincide_and_complete (𝕜 : Type*) [RCLike 𝕜] :
    let E := FinestSpace (ℕ →₀ 𝕜)
    projectiveTensorTopology 𝕜 E E =
        TauCeti.finestLocallyConvexTopology (E ⊗[𝕜] E) ∧
      injectiveTensorTopology 𝕜 E E =
        TauCeti.finestLocallyConvexTopology (E ⊗[𝕜] E) ∧
      inductiveTensorTopology 𝕜 E E =
        TauCeti.finestLocallyConvexTopology (E ⊗[𝕜] E) ∧
      CompleteSpace (ProjectiveTensor 𝕜 E E) ∧
      CompleteSpace (InjectiveTensorSpace 𝕜 E E) ∧
      CompleteSpace (InductiveTensorSpace 𝕜 E E) :=
  tensorProduct_coincide_and_complete (𝕜 := 𝕜)
    (countable_span_finsupp_nat 𝕜) (countable_span_finsupp_nat 𝕜)

end PaperLib.LocallyConvex.FinestSpace

/-! ### Concrete number-field Schwartz–Bruhat witnesses -/

namespace PaperLib.NumberField

open _root_.LocallyConvex
open _root_.NumberField

section SchwartzBruhatFinest

variable {𝕜 K : Type*} [RCLike 𝕜] [Field K] [NumberField K]

omit [Field K] [NumberField K] in
private lemma schwartzBruhat_properties_of {E₀ : Type*} [AddCommGroup E₀] [Module 𝕜 E₀]
    [Module ℝ E₀] [IsScalarTower ℝ 𝕜 E₀] [Nontrivial E₀]
    (hcnt : ∃ s : Set E₀, s.Countable ∧ Submodule.span 𝕜 s = ⊤) :
    let E := FinestSpace E₀
    Nontrivial E ∧ IsStrictLFSpace 𝕜 E ∧ CompleteSpace E ∧ IsNuclearSpace 𝕜 E ∧
      MontelSpace 𝕜 E ∧ IsNuclearSpace 𝕜 (StrongDual 𝕜 E) ∧ IsFrechetSpace 𝕜 (StrongDual 𝕜 E) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    PaperLib.LocallyConvex.FinestSpace.countable_dimension_properties (𝕜 := 𝕜) hcnt
  exact ⟨inferInstance, h1, h2, h3, h4, h5, h6⟩

/-- For any number field `K` and finite place `v`, the Schwartz–Bruhat space on `K_v` with its
finest locally convex topology is a nontrivial complete nuclear Montel strict LF-space with nuclear
Fréchet strong dual. -/
theorem schwartzBruhat_adicCompletion_properties
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    let E := FinestSpace (locallyConstantCompactSupportSubmodule 𝕜 (v.adicCompletion K))
    Nontrivial E ∧ IsStrictLFSpace 𝕜 E ∧ CompleteSpace E ∧ IsNuclearSpace 𝕜 E ∧
      MontelSpace 𝕜 E ∧ IsNuclearSpace 𝕜 (StrongDual 𝕜 E) ∧ IsFrechetSpace 𝕜 (StrongDual 𝕜 E) :=
  let _ := nontrivial_locallyConstantCompactSupport_adicCompletion (𝕜 := 𝕜) v
  schwartzBruhat_properties_of
    (exists_countable_span_locallyConstantCompactSupport_adicCompletion v)

/-- For any number field `K` and finite set `S` of finite places, the Schwartz–Bruhat space on
`∏_{v ∈ S} K_v` with its finest locally convex topology is a nontrivial complete nuclear Montel
strict LF-space with nuclear Fréchet strong dual. -/
theorem schwartzBruhat_finsetProd_adicCompletion_properties
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    let E := FinestSpace
      (locallyConstantCompactSupportSubmodule 𝕜 (∀ v : S, v.1.adicCompletion K))
    Nontrivial E ∧ IsStrictLFSpace 𝕜 E ∧ CompleteSpace E ∧ IsNuclearSpace 𝕜 E ∧
      MontelSpace 𝕜 E ∧ IsNuclearSpace 𝕜 (StrongDual 𝕜 E) ∧ IsFrechetSpace 𝕜 (StrongDual 𝕜 E) :=
  let _ := nontrivial_locallyConstantCompactSupport_finsetProd_adicCompletion (𝕜 := 𝕜) S
  schwartzBruhat_properties_of
    (exists_countable_span_locallyConstantCompactSupport_finsetProd_adicCompletion S)

/-- For any number field `K`, the Schwartz–Bruhat space on the finite adele ring `𝔸ᶠ[K]` with its
finest locally convex topology is a nontrivial complete nuclear Montel strict LF-space with nuclear
Fréchet strong dual. -/
theorem schwartzBruhat_finiteAdeleRing_properties :
    let E := FinestSpace
      (locallyConstantCompactSupportSubmodule 𝕜 (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K))
    Nontrivial E ∧ IsStrictLFSpace 𝕜 E ∧ CompleteSpace E ∧ IsNuclearSpace 𝕜 E ∧
      MontelSpace 𝕜 E ∧ IsNuclearSpace 𝕜 (StrongDual 𝕜 E) ∧ IsFrechetSpace 𝕜 (StrongDual 𝕜 E) :=
  let _ := nontrivial_locallyConstantCompactSupport_finiteAdeleRing (𝕜 := 𝕜) (K := K)
  schwartzBruhat_properties_of
    (exists_countable_span_locallyConstantCompactSupport_finiteAdeleRing (K := K))

/-- For any number field `K` and set `S` of finite places, the Schwartz–Bruhat space on the
restricted product `∏'_{v ∉ S} (K_v, 𝒪_{K_v})` with its finest locally convex topology is a
nontrivial complete nuclear Montel strict LF-space with nuclear Fréchet strong dual. -/
theorem schwartzBruhat_adicCompletion_compl_properties
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    let E := FinestSpace
      (locallyConstantCompactSupportSubmodule 𝕜
        (Πʳ v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // v ∉ S},
          [v.1.adicCompletion K, v.1.adicCompletionIntegers K]))
    Nontrivial E ∧ IsStrictLFSpace 𝕜 E ∧ CompleteSpace E ∧ IsNuclearSpace 𝕜 E ∧
      MontelSpace 𝕜 E ∧ IsNuclearSpace 𝕜 (StrongDual 𝕜 E) ∧ IsFrechetSpace 𝕜 (StrongDual 𝕜 E) :=
  let _ := nontrivial_locallyConstantCompactSupport_adicCompletion_compl (𝕜 := 𝕜) (K := K) S
  schwartzBruhat_properties_of
    (exists_countable_span_locallyConstantCompactSupport_adicCompletion_compl (K := K) S)

/-- On the tensor product of the Schwartz–Bruhat space on `∏_{v ∈ S} K_v` with the Schwartz–Bruhat
space on `∏'_{v ∉ S} (K_v, 𝒪_{K_v})`, the projective, injective, and inductive tensor topologies all
coincide with the finest locally convex topology and are complete. -/
theorem schwartzBruhat_split_tensorProduct_coincide_and_complete
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) :
    let E₁ := FinestSpace
      (locallyConstantCompactSupportSubmodule 𝕜 (∀ v : S, v.1.adicCompletion K))
    let E₂ := FinestSpace
      (locallyConstantCompactSupportSubmodule 𝕜
        (Πʳ v : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) // v ∉ (S : Set _)},
          [v.1.adicCompletion K, v.1.adicCompletionIntegers K]))
    projectiveTensorTopology 𝕜 E₁ E₂ =
        TauCeti.finestLocallyConvexTopology (E₁ ⊗[𝕜] E₂) ∧
      injectiveTensorTopology 𝕜 E₁ E₂ =
        TauCeti.finestLocallyConvexTopology (E₁ ⊗[𝕜] E₂) ∧
      inductiveTensorTopology 𝕜 E₁ E₂ =
        TauCeti.finestLocallyConvexTopology (E₁ ⊗[𝕜] E₂) ∧
      CompleteSpace (ProjectiveTensor 𝕜 E₁ E₂) ∧
      CompleteSpace (InjectiveTensorSpace 𝕜 E₁ E₂) ∧
      CompleteSpace (InductiveTensorSpace 𝕜 E₁ E₂) :=
  PaperLib.LocallyConvex.FinestSpace.tensorProduct_coincide_and_complete (𝕜 := 𝕜)
    (exists_countable_span_locallyConstantCompactSupport_finsetProd_adicCompletion S)
    (exists_countable_span_locallyConstantCompactSupport_adicCompletion_compl (K := K)
      (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))))

end SchwartzBruhatFinest

/-- Zero-parameter concrete witness: the complex Schwartz–Bruhat space on `𝔸ᶠ[ℚ]` with its finest
locally convex topology is a nontrivial complete nuclear Montel strict LF-space with nuclear
Fréchet strong dual. -/
theorem schwartzBruhat_rat_finiteAdeleRing_properties :
    let E := FinestSpace
      (locallyConstantCompactSupportSubmodule ℂ
        (IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ))
    Nontrivial E ∧ IsStrictLFSpace ℂ E ∧ CompleteSpace E ∧ IsNuclearSpace ℂ E ∧
      MontelSpace ℂ E ∧ IsNuclearSpace ℂ (StrongDual ℂ E) ∧ IsFrechetSpace ℂ (StrongDual ℂ E) :=
  schwartzBruhat_finiteAdeleRing_properties (𝕜 := ℂ) (K := ℚ)

end PaperLib.NumberField
