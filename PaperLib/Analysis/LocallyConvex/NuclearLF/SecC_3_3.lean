/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_3.StrongOperatorTopology
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_3.UniformCompleteness
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_3.WeakDualCompleteness

/-!
# Topologies on the Endomorphism Algebra of a Hilbert Space

Canonical umbrella module combining uniform completeness, Cauchy nets and filter-bases,
quasi-completeness vs. completeness separation via weak-$*$ duals of Fréchet spaces, and the
operator-norm and strong operator topologies on bounded linear operators on Hilbert spaces
(including the separable $L^2(G, \mu)$ specialization and its unitary group).

## Main declarations

- Re-exported leaf modules:
  - `PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_3.UniformCompleteness`: canonical TVS
    right-uniformity invariance, Cauchy net / Cauchy filter-base dictionary, `CompleteSpace` and
    `QuasiCompleteSpace` `TFAE`s, boundedness of Cauchy sequences, and first-countable / metrizable
    completeness equivalences.
  - `PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_3.WeakDualCompleteness`: weak-$*$
    quasi-completeness for barrelled and Fréchet spaces, completion identification
    `(E', \sigma(E', E)) \hookrightarrow (E^*, \sigma(E^*, E))`, existence of discontinuous linear
    functionals and weak-$*$ incompleteness for infinite-dimensional spaces, and concrete
    separation witnesses on $\ell^2(\mathbb{N}; \mathbb{C})$ and $\mathbb{C}^{\mathbb{N}}$.
  - `PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_3_3.StrongOperatorTopology`: SOT vs.
    operator-norm boundedness equivalence (Banach–Steinhaus), metrizability and
    second-countability of bounded SOT subsets for separable domains, quasi-completeness and
    bounded Cauchy net convergence, non-completeness for infinite-dimensional Hilbert spaces,
    unitary SOT topological-group properties, $L^2(G, \mu)$ specialization, and $\ell^2$ witness.
- Unified cross-module bridging theorems:
  - `WeakDual.exists_unbounded_cauchy_net_of_isFrechetSpace`: exhibits an explicit non-convergent
    Cauchy net with no von Neumann bounded tail in the weak-$*$ dual of any infinite-dimensional
    Fréchet space.
  - `PointwiseConvergenceCLM.exists_unbounded_cauchy_net_hilbert`: exhibits a non-convergent
    Cauchy net with no von Neumann bounded tail in the strong operator topology of any
    infinite-dimensional Hilbert space.
  - `PointwiseConvergenceCLM.hilbert_endo_topologies_summary`: summarizes the Banach operator-norm
    formula (`sSup` over the closed unit ball), SOT seminorm family, Hausdorff locally convex
    quasi-complete structure, and SOT / operator-norm boundedness coincidence for $\mathcal{B}(H)$.
  - `PointwiseConvergenceCLM.hilbert_sot_properties`: bundles metrizability and
    second-countability of bounded SOT subsets, Hausdorff locally convex quasi-completeness, and
    convergence of bounded Cauchy filter-bases and Cauchy nets on a separable complex Hilbert space.
  - `MeasureTheory.Lp.haar_sot_and_unitary_summary`: bundles separability of $L^2(G, \mu)$,
    bounded-subset SOT metrizability and second-countability, quasi-completeness, and metrizable
    second-countable topological-group structure of the unitary group of $L^2(G, \mu)$ in SOT for a
    Haar measure $\mu$ on a second-countable locally compact topological group $G$.

## References

- H. H. Schaefer and M. P. Wolff, *Topological Vector Spaces* (2nd ed., Springer, 1999), Ch. I and
  Ch. III (§3.4, §4.2): canonical uniformity, Cauchy nets and filter-bases, operator-norm vs.
  strong operator boundedness, and quasi-completeness.
- L. Narici and E. Beckenstein, *Topological Vector Spaces* (2nd ed., CRC Press, 2011), §3.1
  (Theorem 3.1.6): completeness via Cauchy nets and Cauchy filter-bases.
- J. B. Conway, *A Course in Functional Analysis* (2nd ed., Springer, 1990), Ch. IX
  (Proposition 1.3): metrizability and second-countability of bounded sets in the strong operator
  topology on separable Hilbert spaces.
-/

universe u v

open Bornology Filter Set TopologicalSpace Topology UniformSpace
open scoped ComplexOrder ENNReal

section UnboundedCauchyNets

/-- In the weak-$*$ dual of any infinite-dimensional Fréchet space over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, equipped with its canonical topological-group right
uniformity, there exists a Cauchy net that does not converge and admits no von Neumann bounded
tail. -/
public theorem WeakDual.exists_unbounded_cauchy_net_of_isFrechetSpace {𝕜 : Type v} {E : Type u}
    [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [UniformSpace E] [IsFrechetSpace 𝕜 E] (hinf : ¬ Module.Finite 𝕜 E) :
    let _ : UniformSpace (WeakDual 𝕜 E) := IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)
    ∃ (ι : Type max u v) (_ : Preorder ι) (_ : IsDirectedOrder ι) (_ : Nonempty ι)
      (u : ι → WeakDual 𝕜 E),
      CauchySeq u ∧
        (∀ φ : WeakDual 𝕜 E, ¬ Filter.Tendsto u Filter.atTop (𝓝 φ)) ∧
        (∀ i₀ : ι, ¬ Bornology.IsVonNBounded 𝕜 (u '' Set.Ici i₀)) := by
  let _ : UniformSpace (WeakDual 𝕜 E) := IsTopologicalAddGroup.rightUniformSpace (WeakDual 𝕜 E)
  have _ : IsUniformAddGroup (WeakDual 𝕜 E) := isUniformAddGroup_of_addCommGroup
  have hqc : QuasiCompleteSpace 𝕜 (WeakDual 𝕜 E) := WeakDual.quasiCompleteSpace_of_isFrechetSpace
  have hnc : ¬ CompleteSpace (WeakDual 𝕜 E) :=
    (WeakDual.quasiComplete_and_not_complete_of_isFrechetSpace hinf).2.2.2
  have htfae := (UniformSpace.completeSpace_tfae (WeakDual 𝕜 E)).out 1 2
  rw [htfae] at hnc
  push Not at hnc
  obtain ⟨ι, hpre, hdir, hne, u, hcu, hnot⟩ := hnc
  refine ⟨ι, hpre, hdir, hne, u, hcu, hnot, fun i₀ hbd ↦ ?_⟩
  exact QuasiCompleteSpace.not_exists_isVonNBounded_tail_of_not_tendsto hcu hnot ⟨i₀, hbd⟩

/-- On any infinite-dimensional Hilbert space $H$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$,
there exists a Cauchy net in the strong operator topology `H →Lₚₜ[𝕜] H` that does not converge and
admits no von Neumann bounded tail. -/
public theorem PointwiseConvergenceCLM.exists_unbounded_cauchy_net_hilbert
    {𝕜 : Type v} {H : Type u}
    [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (hinf : ¬ Module.Finite 𝕜 H) :
    ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirectedOrder ι) (_ : Nonempty ι)
      (T : ι → H →Lₚₜ[𝕜] H),
      CauchySeq T ∧
        (∀ T₀ : H →Lₚₜ[𝕜] H, ¬ Filter.Tendsto T Filter.atTop (𝓝 T₀)) ∧
        (∀ i₀ : ι, ¬ Bornology.IsVonNBounded 𝕜 (T '' Set.Ici i₀)) := by
  have _ : QuasiCompleteSpace 𝕜 (H →Lₚₜ[𝕜] H) := PointwiseConvergenceCLM.quasiCompleteSpace
  have hnc : ¬ CompleteSpace (H →Lₚₜ[𝕜] H) :=
    PointwiseConvergenceCLM.not_completeSpace_hilbert_of_infiniteDimensional hinf
  have htfae := (UniformSpace.completeSpace_tfae (H →Lₚₜ[𝕜] H)).out 1 2
  rw [htfae] at hnc
  push Not at hnc
  obtain ⟨ι, hpre, hdir, hne, T, hcu, hnot⟩ := hnc
  refine ⟨ι, hpre, hdir, hne, T, hcu, hnot, fun i₀ hbd ↦ ?_⟩
  exact QuasiCompleteSpace.not_exists_isVonNBounded_tail_of_not_tendsto hcu hnot ⟨i₀, hbd⟩

end UnboundedCauchyNets

section HilbertEndomorphisms

namespace PointwiseConvergenceCLM

/-- Summary of the operator-norm and strong operator topologies on the endomorphism algebra
$\mathcal{B}(H)$ of a complex Hilbert space $H$:
1. The operator norm satisfies $\|T\| = \sup\{\|T u\| : u \in H,\; \|u\| \le 1\}$ and makes
   `H →L[ℂ] H` a Banach space (`CompleteSpace`).
2. The strong operator topology on `H →Lₚₜ[ℂ] H` is generated by the seminorms
   $q_u(T) = \|T u\|$ ($u \in H$), and is Hausdorff, locally convex over $\mathbb{C}$, and
   quasi-complete.
3. A subset of `H →Lₚₜ[ℂ] H` is von Neumann bounded in the strong operator topology if and only if
   it is bounded in operator norm. -/
public theorem hilbert_endo_topologies_summary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    CompleteSpace (H →L[ℂ] H) ∧
      (∀ T : H →L[ℂ] H, ‖T‖ = sSup ((fun u : H ↦ ‖T u‖) '' Metric.closedBall 0 1)) ∧
      WithSeminorms (PointwiseConvergenceCLM.seminormFamily (RingHom.id ℂ) H H) ∧
      T2Space (H →Lₚₜ[ℂ] H) ∧
      LocallyConvexSpace ℂ (H →Lₚₜ[ℂ] H) ∧
      QuasiCompleteSpace ℂ (H →Lₚₜ[ℂ] H) ∧
      (∀ s : Set (H →Lₚₜ[ℂ] H),
        Bornology.IsVonNBounded ℂ s ↔
          Bornology.IsBounded
            ((ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℂ) H _).symm '' s)) :=
  ⟨inferInstance,
    fun T ↦ T.sSup_unitClosedBall_eq_norm.symm,
    PointwiseConvergenceCLM.withSeminorms,
    inferInstance,
    PointwiseConvergenceCLM.locallyConvexSpace_rclike,
    PointwiseConvergenceCLM.quasiCompleteSpace,
    fun _ ↦ PointwiseConvergenceCLM.isVonNBounded_iff_isBounded⟩

/-- Properties of the strong operator topology on $\mathcal{B}(H)$ for a separable complex Hilbert
space $H$:
1. Every von Neumann bounded subset of `H →Lₚₜ[ℂ] H` is metrizable and second-countable.
2. `H →Lₚₜ[ℂ] H` is Hausdorff, locally convex over $\mathbb{C}$, and quasi-complete.
3. Every bounded Cauchy filter-base in `H →Lₚₜ[ℂ] H` converges, and every Cauchy net with a bounded
   tail converges in `H →Lₚₜ[ℂ] H`. -/
public theorem hilbert_sot_properties {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H] :
    (∀ s : Set (H →Lₚₜ[ℂ] H),
      Bornology.IsVonNBounded ℂ s → MetrizableSpace s ∧ SecondCountableTopology s) ∧
      T2Space (H →Lₚₜ[ℂ] H) ∧
      LocallyConvexSpace ℂ (H →Lₚₜ[ℂ] H) ∧
      QuasiCompleteSpace ℂ (H →Lₚₜ[ℂ] H) ∧
      (∀ B : FilterBasis (H →Lₚₜ[ℂ] H),
        B.IsCauchy → B.IsVonNBounded ℂ → ∃ T₀ : H →Lₚₜ[ℂ] H, B.filter ≤ 𝓝 T₀) ∧
      (∀ (ι : Type v) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (T : ι → H →Lₚₜ[ℂ] H),
        CauchySeq T → (∃ i₀ : ι, Bornology.IsVonNBounded ℂ (T '' Set.Ici i₀)) →
          ∃ T₀ : H →Lₚₜ[ℂ] H, Filter.Tendsto T Filter.atTop (𝓝 T₀)) := by
  have hqc : QuasiCompleteSpace ℂ (H →Lₚₜ[ℂ] H) := PointwiseConvergenceCLM.quasiCompleteSpace
  have htfae := (Bornology.quasiCompleteSpace_tfae ℂ (H →Lₚₜ[ℂ] H)).out 1 3
  refine ⟨fun s hs ↦
      ⟨PointwiseConvergenceCLM.metrizableSpace_of_isVonNBounded hs,
        PointwiseConvergenceCLM.secondCountableTopology_of_isVonNBounded hs⟩,
    inferInstance, PointwiseConvergenceCLM.locallyConvexSpace_rclike, hqc,
    fun B hBc hBb ↦ htfae.mp hqc B hBc hBb,
    fun _ _ _ _ _ hT hbd ↦
      QuasiCompleteSpace.exists_tendsto_of_cauchySeq_of_isVonNBounded_tail hT hbd⟩

end PointwiseConvergenceCLM

end HilbertEndomorphisms

section HaarL2Summary

namespace MeasureTheory.Lp

/-- Summary of strong operator topology properties on $L^2(G, \mu; \mathbb{C})$ for a Haar measure
$\mu$ on a second-countable locally compact Borel group $G$ (in particular, any second-countable
Hausdorff locally compact abelian group):
1. $L^2(G, \mu; \mathbb{C})$ is a separable complex Hilbert space.
2. Every von Neumann bounded subset of `Lp ℂ 2 μ →Lₚₜ[ℂ] Lp ℂ 2 μ` is metrizable and
   second-countable, and the whole space is Hausdorff, locally convex over $\mathbb{C}$, and
   quasi-complete.
3. The unitary group `unitary (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)` equipped with the induced strong operator
   topology is a metrizable, second-countable topological group. -/
public theorem haar_sot_and_unitary_summary {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [_root_.SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : MeasureTheory.Measure G) [μ.IsHaarMeasure] :
    let H := MeasureTheory.Lp ℂ 2 μ
    let τU : TopologicalSpace (unitary (H →L[ℂ] H)) :=
      TopologicalSpace.induced
        (fun u : unitary (H →L[ℂ] H) ↦
          ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (u : H →L[ℂ] H))
        inferInstance
    SeparableSpace H ∧
      (∀ s : Set (H →Lₚₜ[ℂ] H),
        Bornology.IsVonNBounded ℂ s → MetrizableSpace s ∧ _root_.SecondCountableTopology s) ∧
      T2Space (H →Lₚₜ[ℂ] H) ∧
      LocallyConvexSpace ℂ (H →Lₚₜ[ℂ] H) ∧
      QuasiCompleteSpace ℂ (H →Lₚₜ[ℂ] H) ∧
      @IsTopologicalGroup (unitary (H →L[ℂ] H)) τU _ ∧
      @MetrizableSpace (unitary (H →L[ℂ] H)) τU ∧
      @_root_.SecondCountableTopology (unitary (H →L[ℂ] H)) τU :=
  ⟨separableSpace_haar μ,
    fun _ hs ↦ ⟨metrizableSpace_sot_of_isVonNBounded μ hs,
      secondCountableTopology_sot_of_isVonNBounded μ hs⟩,
    inferInstance,
    PointwiseConvergenceCLM.locallyConvexSpace_rclike,
    quasiCompleteSpace_sot μ,
    isTopologicalGroup_unitary_sot μ,
    metrizableSpace_unitary_sot μ,
    secondCountableTopology_unitary_sot μ⟩

end MeasureTheory.Lp

end HaarL2Summary
