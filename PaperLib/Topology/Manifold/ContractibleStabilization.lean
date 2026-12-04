/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Manifold.Contractible

import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected
import TauCeti.Geometry.Manifold.ModelTransport.Boundaryless
import TauCeti.Geometry.Manifold.ModelWithCorners.LinearEquiv
import TauCeti.Geometry.Manifold.Riemannian.Circle
import PaperLib.Meta.Megatheorem

/-!
# Smooth Euclidean Stabilization of Contractible Manifolds

This module provides the smooth Euclidean stabilization theorem (`M × ℝ ≃ₘ^∞ ℝⁿ⁺¹` for every
dimension `n ≠ 3` and every contractible Hausdorff second-countable smooth `n`-manifold `M` without
boundary), together with low-dimensional base cases and hypothesis-sharpness counterexamples proved
unconditionally under standard Lean axioms, and `@[megatheorem_corollary]` consequences.

The smooth case `n = 3` (`dim (M × ℝ) = 4`) is excluded because whether an arbitrary contractible
open smooth `3`-manifold `M³` satisfies `M³ × ℝ ≃ₘ^∞ ℝ⁴` is an open problem (Kirby's Problem List,
Problem 4.44: whether an exotic `ℝ⁴` can split smoothly as `M³ × ℝ`). McMillan (1961) requires
`M³` to be a monotone union of handlebodies (which Perelman's 2003 proof of the Poincaré conjecture
does not imply), while Freedman (1982) yields only a topological homeomorphism `(M³ × ℝ) ≃ₜ ℝ⁴`.

## Main results

* `PaperLib.Topology.Manifold.contractibleManifoldStabilization_le_one`: unified proof under
  standard Lean axioms of `ContractibleManifoldStabilization.{u} n` for `n ≤ 1`.
* `PaperLib.Topology.Manifold.stabilizesToEuclidean_of_diffeomorph_euclideanSpace`: stabilization
  under standard Lean axioms of any smooth `n`-manifold smoothly diffeomorphic to `ℝⁿ`.
* `PaperLib.Topology.Manifold.exists_connected_noncompact_not_stabilizesToEuclidean`:
  `[Nontrivial]` sharpness counterexample under standard Lean axioms in every dimension `n + 2 ≥ 2`
  exhibiting a connected, noncompact, Hausdorff, second-countable, smooth boundaryless
  `(n + 2)`-manifold (`S¹ × ℝⁿ⁺¹`) that is not contractible and does not stabilize to `ℝⁿ⁺³`.
* `PaperLib.Topology.Manifold.isEmpty_bool_prod_euclideanSpace_prod_real_homeomorph`:
  `[Nontrivial]` sharpness counterexample under standard Lean axioms showing that disconnected
  manifolds `(Bool × ℝⁿ)` never stabilize to `ℝⁿ⁺¹` even topologically.
* `PaperLib.Topology.Manifold.mcmillan_stallings_contractible_stabilization`: published
  `megatheorem` stating `ContractibleManifoldStabilization.{u} n` for every `n ≠ 3`.
* `PaperLib.Topology.Manifold.stabilizesToEuclidean_of_contractibleSpace` and its explicit
  diffeomorphism and smooth Euclidean product-cancellation corollaries
  (`nonempty_diffeomorph_prod_real_euclideanSpace_of_contractibleSpace` and
  `diffeomorph_euclideanSpace_of_diffeomorph_prod_real_contractibleSpace`):
  `@[megatheorem_corollary]` consequences for `n ≠ 3`.

## References

* T. Radó (1925), *Über den Begriff der Riemannschen Fläche*, Acta Litt. Sci. Szeged **2**,
  101–121.
* J. H. C. Whitehead (1940), *On $C^1$-complexes*, Ann. of Math. (2) **41**, 809–824,
  `doi:10.2307/1968861`.
* J. Munkres (1960), *Obstructions to the smoothing of piecewise-differentiable homeomorphisms*,
  Ann. of Math. (2) **72**, 521–554, `doi:10.2307/1970228`.
* D. R. McMillan, Jr. (1961), *Cartesian products of contractible open manifolds*, Bull. Amer. Math.
  Soc. **67**, 510–514, `doi:10.1090/S0002-9904-1961-10662-9`.
* J. Stallings (1962), *The piecewise-linear structure of Euclidean space*, Math. Proc. Cambridge
  Philos. Soc. **58**, 481–488, Corollary 5.2, `doi:10.1017/S0305004100036756`.
* M. W. Hirsch and B. Mazur (1974), *Smoothings of Piecewise Linear Manifolds*, Ann. of Math. Stud.
  **80**, Princeton Univ. Press, `doi:10.1515/9781400881499`.
* M. W. Hirsch (1976), *Differential Topology*, Grad. Texts in Math. **33**, Springer,
  `doi:10.1007/978-1-4684-9449-5`.
* E. E. Moise (1977), *Geometric Topology in Dimensions 2 and 3*, Grad. Texts in Math. **47**,
  Springer, `doi:10.1007/978-1-4612-9906-6`.
* R. C. Kirby and L. C. Siebenmann (1977), *Foundational Essays on Topological Manifolds,
  Smoothings, and Triangulations*, Ann. of Math. Stud. **88**, Princeton Univ. Press,
  `doi:10.1515/9781400881505`.
* M. H. Freedman (1982), *The topology of four-dimensional manifolds*, J. Differential Geom. **17**,
  357–453, `doi:10.4310/jdg/1214437136`.
* R. Kirby (1997), *Problems in Low-Dimensional Topology*, in *Geometric Topology (Athens, GA,
  1993)*, AMS/IP Stud. Adv. Math. **2.2**, Amer. Math. Soc., 35–473 (Problem 4.44).

## Tags

contractible manifold, Euclidean stabilization, smoothing, diffeomorphism, Stallings, Radó
-/

public section

open Manifold Metric Module Set Topology TauCeti
open scoped ContDiff Manifold

universe u

namespace PaperLib.Topology.Manifold

/-! ### 1. Base Cases (under standard Lean axioms) & Hypothesis-Sharpness Counterexamples -/

section StandardLeanAxiomsBaseAndSharpness

/-- **Unified low-dimensional stabilization (`n ≤ 1`, under standard Lean axioms).** Every
contractible Hausdorff second-countable smooth `n`-manifold with `n ≤ 1` stabilizes smoothly to
`ℝⁿ⁺¹`. -/
theorem contractibleManifoldStabilization_le_one {n : ℕ} (hn : n ≤ 1) :
    ContractibleManifoldStabilization.{u} n := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact contractibleManifoldStabilization_zero
  · exact contractibleManifoldStabilization_one

/-- Base case (under standard Lean axioms): any charted space `M` smoothly diffeomorphic to `ℝⁿ`
stabilizes to `ℝⁿ⁺¹`. -/
theorem stabilizesToEuclidean_of_diffeomorph_euclideanSpace {n : ℕ}
    {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    (φ : M ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n)) :
    StabilizesToEuclidean n M :=
  (stabilizesToEuclidean_euclideanSpace n).of_diffeomorph φ.symm

/-- **Hypothesis-sharpness counterexample (under standard Lean axioms, dropping contractibility on
connected noncompact manifolds).** For every `n : ℕ`, there exists a nontrivial connected
noncompact Hausdorff second-countable smooth `(n + 2)`-manifold `M` (namely `Circle × ℝⁿ⁺¹`
transported to `𝓡 (n + 2)`) that is not contractible and does not stabilize to `ℝⁿ⁺³`. -/
theorem exists_connected_noncompact_not_stabilizesToEuclidean (n : ℕ) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin (n + 2))) M)
      (_ : IsManifold (𝓡 (n + 2)) ∞ M),
      Nontrivial M ∧ ¬ CompactSpace M ∧ ¬ ContractibleSpace M ∧
      ¬ StabilizesToEuclidean (n + 2) M := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (n + 1))) = n + 2 := by
    simp [Module.finrank_prod]
    omega
  let eL : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (n + 1))) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (n + 2)) :=
    (Module.finBasisOfFinrankEq ℝ _ hfin).equivFunL.trans
      (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm.toContinuousLinearEquiv
  let I' := ((𝓡 1).prod (𝓡 (n + 1))).transContinuousLinearEquiv eL
  have : I'.Boundaryless :=
    ⟨by
      ext v
      exact ⟨fun _ ↦ trivial, fun _ ↦
        ⟨eL.symm v, by simp [I', ModelWithCorners.transContinuousLinearEquiv]⟩⟩⟩
  let P := Circle × EuclideanSpace ℝ (Fin (n + 1))
  let M := BoundarylessModel I' P
  let Φ : P ≃ₘ^∞⟮(𝓡 1).prod (𝓡 (n + 1)), 𝓡 (n + 2)⟯ M :=
    (eL.toTransContinuousLinearEquiv (n := ∞) ((𝓡 1).prod (𝓡 (n + 1))) P).trans
      (BoundarylessModel.diffeomorph I' ∞)
  have : ConnectedSpace Circle :=
    Function.Surjective.connectedSpace Circle.exp_surjective Circle.exp.continuous
  have hT2 : T2Space M := Φ.symm.toHomeomorph.isEmbedding.t2Space
  have hSC : SecondCountableTopology M := Φ.symm.toHomeomorph.isEmbedding.secondCountableTopology
  have hConn : ConnectedSpace M := Φ.surjective.connectedSpace Φ.continuous
  have hNontriv : Nontrivial M := Φ.toEquiv.symm.nontrivial
  have hNotComp : ¬ CompactSpace M := by
    intro hcomp
    have : CompactSpace P := Φ.symm.toHomeomorph.compactSpace
    have hcompE : IsCompact (univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      have himg : Prod.snd '' (univ : Set P) = univ :=
        image_univ.trans (range_eq_univ.mpr
          (Prod.snd_surjective (α := Circle) (β := EuclideanSpace ℝ (Fin (n + 1)))))
      rw [← himg]
      exact isCompact_univ.image continuous_snd
    have : CompactSpace (EuclideanSpace ℝ (Fin (n + 1))) := ⟨hcompE⟩
    exact (not_compactSpace_iff.mpr
      (inferInstance : NoncompactSpace (EuclideanSpace ℝ (Fin (n + 1))))) this
  have hNotContr : ¬ ContractibleSpace M := by
    intro hcontr
    have : ContractibleSpace P := Φ.toHomeomorph.contractibleSpace
    have : ContractibleSpace Circle :=
      contractibleSpace_left_of_prod (M := Circle) (N := EuclideanSpace ℝ (Fin (n + 1)))
    exact Circle.not_contractibleSpace this
  exact ⟨M, inferInstance, hT2, hSC, hConn, inferInstance, inferInstance,
    hNontriv, hNotComp, hNotContr, fun hstab ↦ hNotContr hstab.contractibleSpace⟩

/-- **Hypothesis-sharpness counterexample (under standard Lean axioms, disconnected manifolds).**
For every `n : ℕ`, the nontrivial disconnected manifold `Bool × ℝⁿ` has product
`(Bool × ℝⁿ) × ℝ` not homeomorphic to `ℝⁿ⁺¹`. -/
theorem isEmpty_bool_prod_euclideanSpace_prod_real_homeomorph (n : ℕ) :
    Nontrivial (Bool × EuclideanSpace ℝ (Fin n)) ∧
      IsEmpty (((Bool × EuclideanSpace ℝ (Fin n)) × ℝ) ≃ₜ EuclideanSpace ℝ (Fin (n + 1))) := by
  refine ⟨inferInstance, ⟨fun e ↦ ?_⟩⟩
  have : ConnectedSpace ((Bool × EuclideanSpace ℝ (Fin n)) × ℝ) :=
    e.symm.surjective.connectedSpace e.symm.continuous
  have : ConnectedSpace (Bool × EuclideanSpace ℝ (Fin n)) :=
    (Prod.fst_surjective (α := Bool × EuclideanSpace ℝ (Fin n)) (β := ℝ)).connectedSpace
      continuous_fst
  have : ConnectedSpace Bool :=
    (Prod.fst_surjective (α := Bool) (β := EuclideanSpace ℝ (Fin n))).connectedSpace continuous_fst
  rcases isPreconnected_univ {true} {false} (isOpen_discrete _) (isOpen_discrete _)
      (fun b _ ↦ by cases b <;> simp) ⟨true, mem_univ _, rfl⟩ ⟨false, mem_univ _, rfl⟩ with
    ⟨_, -, hb1, hb2⟩
  exact Bool.true_eq_false_eq_False (hb1.symm.trans hb2)

end StandardLeanAxiomsBaseAndSharpness

/-! ### 2. Smooth Stabilization Megatheorem (`n ≠ 3`) -/

section StabilizationMegatheorem

/-- **Smooth Euclidean stabilization of contractible manifolds (`n ≠ 3`)** (T. Radó, 1925,
*Acta Litt. Sci. Szeged* **2**, 101–121, and J. Munkres, 1960, *Ann. of Math.* (2) **72**,
521–554, `doi:10.2307/1970228`, for `n = 2`; J. H. C. Whitehead, 1940, *Ann. of Math.* (2) **41**,
809–824, J. Stallings, 1962, *Math. Proc. Cambridge Philos. Soc.* **58**, 481–488, Corollary 5.2,
`doi:10.1017/S0305004100036756`, and M. W. Hirsch and B. Mazur, 1974, *Smoothings of Piecewise
Linear Manifolds*, Ann. of Math. Stud. **80**, `doi:10.1515/9781400881499`, for `n ≥ 4`; proved
unconditionally for `n ≤ 1` in `contractibleManifoldStabilization_le_one`): for every `n ≠ 3` and
every contractible Hausdorff second-countable smooth `n`-manifold `M` without boundary, the
product `M × ℝ` is smoothly diffeomorphic to `ℝⁿ⁺¹`.

The smooth case `n = 3` (`dim (M × ℝ) = 4`) for arbitrary contractible open smooth `3`-manifolds
is excluded: whether an exotic `ℝ⁴` can split smoothly as `M³ × ℝ` is an open problem (Kirby's
Problem List, Problem 4.44). McMillan (1961) requires `M³` to be a monotone union of handlebodies,
whereas Freedman (1982) provides only a topological homeomorphism `(M³ × ℝ) ≃ₜ ℝ⁴`. -/
megatheorem mcmillan_stallings_contractible_stabilization (n : ℕ) (hn : n ≠ 3) :
    ContractibleManifoldStabilization.{u} n

/-- For every `n ≠ 3`, every contractible Hausdorff second-countable smooth `n`-manifold stabilizes
smoothly to `ℝⁿ⁺¹`. -/
@[megatheorem_corollary]
theorem stabilizesToEuclidean_of_contractibleSpace {n : ℕ} (hn : n ≠ 3)
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [ContractibleSpace M] :
    StabilizesToEuclidean n M :=
  (contractibleManifoldStabilization_iff n).mp
    (mcmillan_stallings_contractible_stabilization.{u} n hn) M

/-- For every `n ≠ 3` and every contractible Hausdorff second-countable smooth `n`-manifold `M`,
`M × ℝ` is smoothly diffeomorphic to `ℝⁿ⁺¹`. -/
@[megatheorem_corollary]
theorem nonempty_diffeomorph_prod_real_euclideanSpace_of_contractibleSpace {n : ℕ} (hn : n ≠ 3)
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [ContractibleSpace M] :
    Nonempty ((M × ℝ) ≃ₘ^∞⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ EuclideanSpace ℝ (Fin (n + 1))) :=
  stabilizesToEuclidean_iff.mp (stabilizesToEuclidean_of_contractibleSpace hn M)

/-- For every `n ≠ 3`, if a contractible `(n + 1)`-manifold `X` is smoothly diffeomorphic to
`M × ℝ` for some Hausdorff second-countable smooth `n`-manifold `M`, then `X` is smoothly
diffeomorphic to `ℝⁿ⁺¹`. -/
@[megatheorem_corollary]
theorem diffeomorph_euclideanSpace_of_diffeomorph_prod_real_contractibleSpace {n : ℕ} (hn : n ≠ 3)
    {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) X]
    [ContractibleSpace X]
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (h : (M × ℝ) ≃ₘ^∞⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ X) :
    Nonempty (X ≃ₘ^∞⟮𝓡 (n + 1), 𝓡 (n + 1)⟯ EuclideanSpace ℝ (Fin (n + 1))) := by
  have : ContractibleSpace M := contractibleSpace_of_homeomorph_prod_real h.symm.toHomeomorph
  obtain ⟨φ⟩ := nonempty_diffeomorph_prod_real_euclideanSpace_of_contractibleSpace (n := n) hn M
  exact ⟨h.symm.trans φ⟩

end StabilizationMegatheorem

end PaperLib.Topology.Manifold
