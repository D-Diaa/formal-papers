/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.HomologySphere
public import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableBall.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.SphericalNeighborhood.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Realization

import Mathlib.Analysis.Convex.Topology
import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableSphere
import PaperLib.AlgebraicTopology.SimplicialComplex.TriangulatedManifold.CombinatorialBoundary
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.ZeroDimensional
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Homeomorph

/-!
# Topological Realizations of Combinatorial Balls and Björner's Ball Theorem

Geometric realization homeomorphisms `|Δ(V)| ≃ₜ B^d` and `|K| ≃ₜ B^d` for combinatorial `d`-balls
in all dimensions `d : ℕ` (including `d = 0`), Björner's ball theorem for finite shellable
pseudomanifolds with nonempty boundary, the uniform topological sphere--ball dichotomy
(Björner 1995, Theorem 11.4), and concrete positive and hypothesis-sharpness examples, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.AbstractSimplicialComplex.twoTrianglesComplex`, `tripodComplex`,
  `disjointTwoEdgesComplex`, `triangulatedAnnulusComplex`: concrete finite complexes for positive
  and hypothesis-sharpness results.

## Main results

- `PaperLib.PreAbstractSimplicialComplex.nonempty_homeomorph_closedBall_simplex`,
  `IsCombinatorialBall.nonempty_homeomorph_closedBall`,
  `IsCombinatorialBall.nonempty_homeomorph_closedBall_subpolyhedron`,
  `IsCombinatorialBall.nonempty_homeomorph_closedBall_activeComplex`, and
  `AbstractSimplicialComplex.IsCombinatorialBall.nonempty_homeomorph_closedBall_realization`:
  topological closed-ball realizations of simplices and combinatorial `d`-balls for all `d : ℕ`.
- `IsShellable.nonempty_homeomorph_closedBall_of_isAugmentedWeakPseudomanifold`,
  `IsShellable.nonempty_homeomorph_closedBall_of_isWeakPseudomanifold`,
  `IsShellable.nonempty_homeomorph_sphere_pseudomanifoldBoundary_of_isWeakPseudomanifold`,
  `IsShellable.nonempty_homeomorph_sphere_of_isAugmentedClosedWeakPseudomanifold`,
  `IsShellable.nonempty_homeomorph_closedBall_or_sphere_of_isAugmentedWeakPseudomanifold`
  (in both `PaperLib.PreAbstractSimplicialComplex` and `PaperLib.AbstractSimplicialComplex`):
  Björner's ball theorem and uniform topological sphere--ball dichotomy (Björner 1995, Thm. 11.4).
- Concrete positive results (`top_fin_one_shellable_ball_zero`,
  `simplex_zero_fin_two_homeomorph_closedBall`, `twoTrianglesComplex_shellable_ball_two`) and
  sharpness results for each hypothesis (`standardSuccSimplexBoundary_zero_closed_not_ball`,
  `standardSuccSimplexBoundary_one_closed_not_ball`,
  `bot_fin_three_shellable_not_augmented_not_ball_zero`,
  `tripodComplex_shellable_not_weakPseudomanifold_not_ball_one`,
  `disjointTwoEdgesComplex_weakPseudomanifold_not_shellable_not_ball_one`,
  `triangulatedAnnulusComplex_pseudomanifold_not_shellable`).

## References

* A. Björner, *Topological methods*, in *Handbook of Combinatorics*, Vol. 2, Elsevier, Amsterdam
  (1995), pp. 1819--1872, Theorem 11.4, Zbl 0851.52016.
* G. Danaraj and V. Klee, *Shellings of spheres and polytopes*, Duke Mathematical Journal 41
  (1974), 443--451, `doi:10.1215/s0012-7094-74-04150-7`.
* C. P. Rourke and B. J. Sanderson, *Introduction to Piecewise-Linear Topology*,
  Springer-Verlag, Berlin (1972), `doi:10.1007/978-3-642-81735-9`.
* D. N. Kozlov, *Combinatorial Algebraic Topology*, Algorithms and Computation in Mathematics 21,
  Springer-Verlag, Berlin (2007), `doi:10.1007/978-3-540-71962-5`.

## Tags

simplicial complex, shellable, pseudomanifold, combinatorial ball, combinatorial sphere,
geometric realization, Björner's theorem, Danaraj--Klee theorem
-/

public section

open Finset

/-! ### 1. Geometric realizations of combinatorial balls and Björner's ball theorem (precomplex) -/

namespace PaperLib.PreAbstractSimplicialComplex

open _root_.PreAbstractSimplicialComplex

section TopologicalBallRealization

variable {ι : Type*}

private noncomputable def closedBallPiHomeomorphEuclidean (d : ℕ) :
    Metric.closedBall (0 : Fin d → ℝ) 1 ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  let L := EuclideanSpace.equiv (Fin d) ℝ
  { toFun := fun x ↦ ⟨L.unitBallHomeomorph.symm x.val, mem_closedBall_zero_iff.mpr
      (L.norm_unitBallHomeomorph_symm_le_one_iff.mpr (mem_closedBall_zero_iff.mp x.property))⟩
    invFun := fun y ↦ ⟨L.unitBallHomeomorph y.val, mem_closedBall_zero_iff.mpr
      (L.norm_unitBallHomeomorph_le_one_iff.mpr (mem_closedBall_zero_iff.mp y.property))⟩
    left_inv := fun x ↦ Subtype.ext (L.unitBallHomeomorph.apply_symm_apply x.val)
    right_inv := fun y ↦ Subtype.ext (L.unitBallHomeomorph.symm_apply_apply y.val)
    continuous_toFun :=
      (L.unitBallHomeomorph.symm.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun :=
      (L.unitBallHomeomorph.continuous.comp continuous_subtype_val).subtype_mk _ }

/-- **Standard simplex realization homeomorphism to `B^d`**: for every vertex type `ι`, every
`d : ℕ` (including `d = 0`), and every `(d + 1)`-element finset `V : Finset ι`, the geometric
realization of `simplex V` is homeomorphic to the closed unit Euclidean `d`-ball `B^d`. -/
theorem nonempty_homeomorph_closedBall_simplex {d : ℕ} {V : Finset ι} (hV : V.card = d + 1) :
    Nonempty ((simplex V).Realization ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  classical
  let eFin : Fin (d + 1) ≃ {x : ι // x ∈ V} := (V.equivFinOfCardEq hV).symm
  let f : Fin (d + 1) ↪ ι := ⟨fun i ↦ (eFin i).val, fun _ _ h ↦ eFin.injective (Subtype.ext h)⟩
  have hf_img : Finset.univ.image f = V := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, h⟩ ↦ h ▸ (eFin i).property,
      fun hx ↦ ⟨eFin.symm ⟨x, hx⟩, congrArg Subtype.val (eFin.apply_symm_apply ⟨x, hx⟩)⟩⟩
  have hf_mem : Finset.univ.image f ∈ (⊤ : AbstractSimplicialComplex ι) := by
    rw [hf_img, TauCeti.AbstractSimplicialComplex.mem_top_iff]; exact Finset.card_pos.mp (by omega)
  have hset : {y : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι) |
        y.val.support ∈ simplex V} =
      {y : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι) |
        y.val.support ⊆ Finset.univ.image f} := by
    ext y; simp only [Set.mem_ofPred_eq, mem_simplex, hf_img]
    exact ⟨And.right, fun hs ↦ ⟨((⊤ : AbstractSimplicialComplex ι).isRelLowerSet_faces
      (AbstractSimplicialComplex.support_mem _ y)).left, hs⟩⟩
  exact ⟨((Homeomorph.setCongr hset).trans (AbstractSimplicialComplex.simplexClosedBallHomeomorph
    (⊤ : AbstractSimplicialComplex ι) f hf_mem).symm).trans (closedBallPiHomeomorphEuclidean d)⟩

private noncomputable def activeComplexRealizationHomeomorph [DecidableEq ι]
    (K : PreAbstractSimplicialComplex ι) :
    AbstractSimplicialComplex.Realization (activeComplex K) ≃ₜ K.Realization :=
  (activeComplex K).toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    (L := (⊤ : AbstractSimplicialComplex ι))
    (Function.Embedding.subtype fun v : ι ↦ ({v} : Finset ι) ∈ K)
    (map_val_activeComplex K) rfl (le_top K)

/-- **Topological ball realization (precomplex form)**: every combinatorial `d`-ball (`d : ℕ`,
including `d = 0`) has geometric realization homeomorphic to the closed unit Euclidean `d`-ball
`B^d`. -/
theorem IsCombinatorialBall.nonempty_homeomorph_closedBall [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hK : IsCombinatorialBall K d) :
    Nonempty (K.Realization ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  obtain ⟨V, hV, heq⟩ := isCombinatorialBall_iff.mp hK
  obtain ⟨e1⟩ := heq.nonempty_homeomorph
  obtain ⟨e2⟩ := nonempty_homeomorph_closedBall_simplex hV
  exact ⟨e1.trans e2⟩

/-- **Topological ball realization (subpolyhedron form)**: if a combinatorial `d`-ball `K` lies in
an abstract simplicial complex `A`, its subpolyhedron in `A.Realization` is homeomorphic to
`B^d`. -/
theorem IsCombinatorialBall.nonempty_homeomorph_closedBall_subpolyhedron [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {A : AbstractSimplicialComplex ι} {d : ℕ}
    (hK : IsCombinatorialBall K d) (hKA : K ≤ A.toPreAbstractSimplicialComplex) :
    Nonempty ({y : AbstractSimplicialComplex.Realization A // y.val.support ∈ K} ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  obtain ⟨e⟩ := IsCombinatorialBall.nonempty_homeomorph_closedBall hK
  exact ⟨(Realization.homeomorphSubtype K hKA).symm.trans e⟩

/-- **Topological ball realization (active-vertex complex form)**: the active-vertex complex
`activeComplex K` of a combinatorial `d`-ball `K` has realization homeomorphic to `B^d`. -/
theorem IsCombinatorialBall.nonempty_homeomorph_closedBall_activeComplex [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hK : IsCombinatorialBall K d) :
    Nonempty (AbstractSimplicialComplex.Realization (activeComplex K) ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  obtain ⟨e⟩ := IsCombinatorialBall.nonempty_homeomorph_closedBall hK
  exact ⟨(activeComplexRealizationHomeomorph K).trans e⟩

/-- **Björner's ball theorem (uniform precomplex form, all `d : ℕ`)**: every `d`-shellable
augmented weak `d`-pseudomanifold with nonempty augmented `d`-boundary has geometric realization
homeomorphic to `B^d`. -/
theorem IsShellable.nonempty_homeomorph_closedBall_of_isAugmentedWeakPseudomanifold
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hshell : K.IsShellable d)
    (hweak : IsAugmentedWeakPseudomanifold K d) (hbdry : HasNonemptyAugmentedBoundary K d) :
    Nonempty (K.Realization ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  classical
  exact IsCombinatorialBall.nonempty_homeomorph_closedBall
    (IsShellable.isCombinatorialBall_of_isAugmentedWeakPseudomanifold hshell hweak hbdry)

/-- **Björner's ball theorem (active-vertex complex form, all `d : ℕ`)**: every `d`-shellable
augmented weak `d`-pseudomanifold with nonempty augmented `d`-boundary has active-vertex complex
realization homeomorphic to `B^d`. -/
theorem IsShellable.nonempty_homeomorph_closedBall_activeComplex_of_isAugmentedWeakPseudomanifold
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hshell : K.IsShellable d)
    (hweak : IsAugmentedWeakPseudomanifold K d) (hbdry : HasNonemptyAugmentedBoundary K d) :
    Nonempty (AbstractSimplicialComplex.Realization (activeComplex K) ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  classical
  exact IsCombinatorialBall.nonempty_homeomorph_closedBall_activeComplex
    (IsShellable.isCombinatorialBall_of_isAugmentedWeakPseudomanifold hshell hweak hbdry)

/-- **Björner's ball theorem (`1 ≤ d`, unaugmented precomplex form)**: every `d`-shellable weak
`d`-pseudomanifold with `∂_d K ≠ ⊥` has geometric realization homeomorphic to `B^d`. -/
theorem IsShellable.nonempty_homeomorph_closedBall_of_isWeakPseudomanifold
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d) (hshell : K.IsShellable d)
    (hweak : K.IsWeakPseudomanifold d) (hbdry : K.pseudomanifoldBoundary d ≠ ⊥) :
    Nonempty (K.Realization ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  classical
  exact IsCombinatorialBall.nonempty_homeomorph_closedBall
    (IsShellable.isCombinatorialBall_of_isWeakPseudomanifold hd hshell hweak hbdry)

/-- **Spherical boundary realization (`1 ≤ d`, precomplex form)**: under the hypotheses of Björner's
ball theorem for `1 ≤ d`, the pseudomanifold boundary `∂_d K` has geometric realization
homeomorphic to `S^{d - 1}`. -/
theorem IsShellable.nonempty_homeomorph_sphere_pseudomanifoldBoundary_of_isWeakPseudomanifold
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d) (hshell : K.IsShellable d)
    (hweak : K.IsWeakPseudomanifold d) (hbdry : K.pseudomanifoldBoundary d ≠ ⊥) :
    Nonempty ((K.pseudomanifoldBoundary d).Realization ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1 + 1))) 1) := by
  classical
  exact (IsShellable.isCombinatorialSphere_pseudomanifoldBoundary_of_isWeakPseudomanifold
    hd hshell hweak hbdry).nonempty_homeomorph_sphere (A := (⊤ : AbstractSimplicialComplex ι))
    (le_top _)

/-- **Zero-dimensional single-vertex ball form (`d = 0`)**: for any `v : ι`, `simplex {v}` is a
`0`-shellable augmented weak `0`-pseudomanifold with nonempty augmented `0`-boundary and geometric
realization homeomorphic to `B^0`. -/
theorem simplex_singleton_shellable_ball_zero (v : ι) :
    (simplex ({v} : Finset ι)).IsShellable 0 ∧ IsAugmentedWeakPseudomanifold (simplex {v}) 0 ∧
      HasNonemptyAugmentedBoundary (simplex {v}) 0 ∧
      Nonempty ((simplex ({v} : Finset ι)).Realization ≃ₜ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) := by
  have hshell : (simplex ({v} : Finset ι)).IsShellable 0 :=
    isShellable_simplex (Finset.card_singleton v)
  have hbdry : HasNonemptyAugmentedBoundary (simplex {v}) 0 :=
    (hasNonemptyAugmentedBoundary_zero_iff_exists_simplex hshell.isPure).mpr ⟨v, rfl⟩
  have hweak : IsAugmentedWeakPseudomanifold (simplex {v}) 0 := by
    rw [isAugmentedWeakPseudomanifold_zero_iff]
    refine ⟨hshell.isPure, ?_⟩
    obtain ⟨ρ, hρ, hc⟩ := hasNonemptyAugmentedBoundary_iff.mp hbdry
    rw [Finset.card_eq_zero.mp hρ] at hc
    have hEq : (simplex ({v} : Finset ι)).incidentFacets 0 ∅ =
        {σ : Finset ι | σ ∈ simplex ({v} : Finset ι) ∧ σ.card = 1} := by
      ext σ; simp only [mem_incidentFacets_iff, Finset.empty_subset, true_and, Set.mem_ofPred_eq]
    rw [hEq] at hc
    rw [hc]; exact one_le_two
  exact ⟨hshell, hweak, hbdry,
    IsShellable.nonempty_homeomorph_closedBall_of_isAugmentedWeakPseudomanifold hshell hweak hbdry⟩

/-- **Uniform topological sphere theorem (precomplex form, all `d : ℕ`)**: every nonvoid
`d`-shellable augmented closed weak `d`-pseudomanifold has geometric realization homeomorphic to
`S^d`. -/
theorem IsShellable.nonempty_homeomorph_sphere_of_isAugmentedClosedWeakPseudomanifold
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hKne : K ≠ ⊥) (hshell : K.IsShellable d)
    (hclosed : IsAugmentedClosedWeakPseudomanifold K d) :
    Nonempty (K.Realization ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  classical
  exact (IsShellable.isCombinatorialSphere_of_isAugmentedClosedWeakPseudomanifold
    hKne hshell hclosed).nonempty_homeomorph_sphere (A := (⊤ : AbstractSimplicialComplex ι))
    (le_top _)

/-- **Uniform topological sphere--ball dichotomy (precomplex form, Björner 1995, Theorem 11.4;
all `d : ℕ`)**: a nonvoid `d`-shellable augmented weak `d`-pseudomanifold has geometric realization
homeomorphic to `B^d` when its augmented `d`-boundary is nonempty and to `S^d` when its augmented
`d`-boundary is empty. -/
theorem IsShellable.nonempty_homeomorph_closedBall_or_sphere_of_isAugmentedWeakPseudomanifold
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hKne : K ≠ ⊥) (hshell : K.IsShellable d)
    (hweak : IsAugmentedWeakPseudomanifold K d) :
    (HasNonemptyAugmentedBoundary K d →
        Nonempty (K.Realization ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ∧
      (¬ HasNonemptyAugmentedBoundary K d →
        Nonempty (K.Realization ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :=
  ⟨fun hb ↦
      IsShellable.nonempty_homeomorph_closedBall_of_isAugmentedWeakPseudomanifold hshell hweak hb,
    fun hnb ↦ IsShellable.nonempty_homeomorph_sphere_of_isAugmentedClosedWeakPseudomanifold
      hKne hshell (isAugmentedClosedWeakPseudomanifold_iff.mpr ⟨hweak, hnb⟩)⟩

/-- Concrete `0`-dimensional precomplex realization on the nontrivial carrier `Fin 2`:
`|(simplex {0})| ≃ₜ B^0`. -/
theorem simplex_zero_fin_two_homeomorph_closedBall :
    Nonempty ((simplex ({0} : Finset (Fin 2))).Realization ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
  (simplex_singleton_shellable_ball_zero (0 : Fin 2)).right.right.right

end TopologicalBallRealization

end PaperLib.PreAbstractSimplicialComplex

/-! ### 2. Abstract simplicial complex realizations and Björner's ball theorem -/

namespace PaperLib.AbstractSimplicialComplex

open _root_.AbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex

section AbstractRealizations

variable {ι : Type*}

/-- **Topological ball realization (abstract simplicial complex form)**: if the underlying
precomplex of an abstract simplicial complex `K` is a combinatorial `d`-ball (`d : ℕ`, including
`d = 0`), then `K.Realization` is homeomorphic to `B^d`. -/
theorem IsCombinatorialBall.nonempty_homeomorph_closedBall_realization [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {d : ℕ}
    (hK : K.toPreAbstractSimplicialComplex.IsCombinatorialBall d) :
    Nonempty (K.Realization ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  obtain ⟨e⟩ := IsCombinatorialBall.nonempty_homeomorph_closedBall hK
  exact ⟨(PreAbstractSimplicialComplex.Realization.homeomorphAbstract K).symm.trans e⟩

/-- **Björner's ball theorem (uniform abstract simplicial complex form, all `d : ℕ`)**: every
`d`-shellable augmented weak `d`-pseudomanifold abstract simplicial complex with nonempty augmented
`d`-boundary has geometric realization homeomorphic to `B^d`. -/
theorem IsShellable.nonempty_homeomorph_closedBall_of_isAugmentedWeakPseudomanifold
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hshell : K.IsShellable d)
    (hweak : IsAugmentedWeakPseudomanifold K d) (hbdry : HasNonemptyAugmentedBoundary K d) :
    Nonempty (K.Realization ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  classical
  have hball := IsShellable.isCombinatorialBall_of_isAugmentedWeakPseudomanifold
    ((AbstractSimplicialComplex.isShellable_def K d).mp hshell)
    (isAugmentedWeakPseudomanifold_iff.mp hweak) (hasNonemptyAugmentedBoundary_iff.mp hbdry)
  exact IsCombinatorialBall.nonempty_homeomorph_closedBall_realization hball

/-- **Björner's ball theorem (`1 ≤ d`, unaugmented abstract simplicial complex form)**: every
`d`-shellable weak `d`-pseudomanifold abstract simplicial complex with `∂_d K ≠ ⊥` has geometric
realization homeomorphic to `B^d`. -/
theorem IsShellable.nonempty_homeomorph_closedBall_of_isWeakPseudomanifold
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d) (hshell : K.IsShellable d)
    (hweak : K.IsWeakPseudomanifold d) (hbdry : K.pseudomanifoldBoundary d ≠ ⊥) :
    Nonempty (K.Realization ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  classical
  have hbdry' : K.toPreAbstractSimplicialComplex.pseudomanifoldBoundary d ≠ ⊥ := by
    rwa [AbstractSimplicialComplex.pseudomanifoldBoundary_toPreAbstractSimplicialComplex]
  exact IsCombinatorialBall.nonempty_homeomorph_closedBall_realization
    (IsShellable.isCombinatorialBall_of_isWeakPseudomanifold hd
      ((AbstractSimplicialComplex.isShellable_def K d).mp hshell)
      ((AbstractSimplicialComplex.isWeakPseudomanifold_def K d).mp hweak) hbdry')

/-- **Spherical boundary realization (`1 ≤ d`, abstract simplicial complex form)**: under the
hypotheses of Björner's ball theorem for `1 ≤ d`, the pseudomanifold boundary `∂_d K` has
geometric realization homeomorphic to `S^{d - 1}`. -/
theorem IsShellable.nonempty_homeomorph_sphere_pseudomanifoldBoundary_of_isWeakPseudomanifold
    {K : AbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d) (hshell : K.IsShellable d)
    (hweak : K.IsWeakPseudomanifold d) (hbdry : K.pseudomanifoldBoundary d ≠ ⊥) :
    Nonempty ((K.pseudomanifoldBoundary d).Realization ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d - 1 + 1))) 1) := by
  classical
  have hbdry' : K.toPreAbstractSimplicialComplex.pseudomanifoldBoundary d ≠ ⊥ := by
    rwa [AbstractSimplicialComplex.pseudomanifoldBoundary_toPreAbstractSimplicialComplex]
  rw [← AbstractSimplicialComplex.pseudomanifoldBoundary_toPreAbstractSimplicialComplex]
  exact (IsShellable.isCombinatorialSphere_pseudomanifoldBoundary_of_isWeakPseudomanifold hd
    ((AbstractSimplicialComplex.isShellable_def K d).mp hshell)
    ((AbstractSimplicialComplex.isWeakPseudomanifold_def K d).mp hweak)
    hbdry').nonempty_homeomorph_sphere (A := (⊤ : AbstractSimplicialComplex ι))
    (_root_.PreAbstractSimplicialComplex.le_top _)

/-- **Zero-dimensional one-element vertex-type form (`d = 0`)**: every abstract simplicial complex
on a one-element vertex type (`[Nonempty ι] [Subsingleton ι]`) is a `0`-shellable augmented weak
`0`-pseudomanifold with nonempty augmented `0`-boundary and geometric realization homeomorphic to
`B^0`. -/
theorem subsingleton_shellable_ball_zero [Nonempty ι] [Subsingleton ι]
    (K : AbstractSimplicialComplex ι) :
    K.IsShellable 0 ∧ IsAugmentedWeakPseudomanifold K 0 ∧ HasNonemptyAugmentedBoundary K 0 ∧
      Nonempty (K.Realization ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) := by
  obtain ⟨v⟩ := ‹Nonempty ι›
  have hEq : K.toPreAbstractSimplicialComplex =
      _root_.PreAbstractSimplicialComplex.simplex ({v} : Finset ι) := by
    refine SetLike.ext fun σ ↦ ?_
    rw [_root_.PreAbstractSimplicialComplex.mem_simplex]
    refine ⟨fun hσ ↦ ⟨(K.isRelLowerSet_faces hσ).left, fun x _ ↦
      Finset.mem_singleton.mpr (Subsingleton.elim x v)⟩, fun ⟨hne, hs⟩ ↦ ?_⟩
    rw [Finset.eq_of_subset_of_card_le hs (Nat.succ_le_of_lt (Finset.card_pos.mpr hne))]
    exact AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mpr (K.singleton_mem v)
  obtain ⟨hshell, hweak, hbdry, ⟨e⟩⟩ := simplex_singleton_shellable_ball_zero v
  refine ⟨by rw [AbstractSimplicialComplex.isShellable_def, hEq]; exact hshell,
    by rw [isAugmentedWeakPseudomanifold_iff, hEq]; exact hweak,
    by rw [hasNonemptyAugmentedBoundary_iff, hEq]; exact hbdry, ?_⟩
  exact ⟨(PreAbstractSimplicialComplex.Realization.homeomorphAbstract K).symm.trans
    ((Homeomorph.setCongr (congrArg (fun P : _root_.PreAbstractSimplicialComplex ι ↦
      {y : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι) |
        y.val.support ∈ P}) hEq)).trans e)⟩

private lemma toPreAbstractSimplicialComplex_ne_bot [Nonempty ι]
    (K : AbstractSimplicialComplex ι) : K.toPreAbstractSimplicialComplex ≠ ⊥ := by
  obtain ⟨v⟩ := ‹Nonempty ι›
  intro hbot
  have hv : ({v} : Finset ι) ∈ K.toPreAbstractSimplicialComplex :=
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex.mpr (K.singleton_mem v)
  rw [hbot] at hv; exact hv.elim

/-- **Uniform topological sphere theorem (abstract simplicial complex form, all `d : ℕ`)**: every
`d`-shellable augmented closed weak `d`-pseudomanifold abstract simplicial complex on a nonempty
vertex type has geometric realization homeomorphic to `S^d`. -/
theorem IsShellable.nonempty_homeomorph_sphere_of_isAugmentedClosedWeakPseudomanifold
    [Nonempty ι] {K : AbstractSimplicialComplex ι} {d : ℕ} (hshell : K.IsShellable d)
    (hclosed : IsAugmentedClosedWeakPseudomanifold K d) :
    Nonempty (K.Realization ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  classical
  have hS := IsShellable.isCombinatorialSphere_of_isAugmentedClosedWeakPseudomanifold
    (toPreAbstractSimplicialComplex_ne_bot K)
    ((AbstractSimplicialComplex.isShellable_def K d).mp hshell)
    (isAugmentedClosedWeakPseudomanifold_iff.mp hclosed)
  exact AbstractSimplicialComplex.IsCombinatorialSphere.nonempty_homeomorph_sphere_realization hS

/-- **Uniform topological sphere--ball dichotomy (abstract simplicial complex form, Björner 1995,
Theorem 11.4; all `d : ℕ`)**: on a nonempty vertex type, a `d`-shellable augmented weak
`d`-pseudomanifold abstract simplicial complex has geometric realization homeomorphic to `B^d` when
its augmented `d`-boundary is nonempty and to `S^d` when its augmented `d`-boundary is empty. -/
theorem IsShellable.nonempty_homeomorph_closedBall_or_sphere_of_isAugmentedWeakPseudomanifold
    [Nonempty ι] {K : AbstractSimplicialComplex ι} {d : ℕ} (hshell : K.IsShellable d)
    (hweak : IsAugmentedWeakPseudomanifold K d) :
    (HasNonemptyAugmentedBoundary K d →
        Nonempty (K.Realization ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ∧
      (¬ HasNonemptyAugmentedBoundary K d →
        Nonempty (K.Realization ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :=
  ⟨fun hb ↦
      IsShellable.nonempty_homeomorph_closedBall_of_isAugmentedWeakPseudomanifold hshell hweak hb,
    fun hnb ↦ IsShellable.nonempty_homeomorph_sphere_of_isAugmentedClosedWeakPseudomanifold hshell
      (isAugmentedClosedWeakPseudomanifold_iff.mpr
        (PreAbstractSimplicialComplex.isAugmentedClosedWeakPseudomanifold_iff.mpr
          ⟨isAugmentedWeakPseudomanifold_iff.mp hweak,
            fun hb ↦ hnb (hasNonemptyAugmentedBoundary_iff.mpr hb)⟩))⟩

end AbstractRealizations

/-! ### 3. Positive examples and sharpness of each hypothesis -/

section ConcreteModels

open _root_.PreAbstractSimplicialComplex

private def ascOfFacets {n m : ℕ} (F : Fin m → Finset (Fin n))
    (hcov : ∀ v : Fin n, ∃ j : Fin m, v ∈ F j) : AbstractSimplicialComplex (Fin n) where
  faces := (ofFacets F).faces
  isRelLowerSet_faces := (ofFacets F).isRelLowerSet_faces
  singleton_mem v := by
    change ({v} : Finset (Fin n)) ∈ ofFacets F
    rw [mem_ofFacets_iff]
    obtain ⟨j, hj⟩ := hcov v
    exact ⟨Finset.singleton_nonempty v, j, Finset.singleton_subset_iff.mpr hj⟩

private lemma encard_incidentFacets_ofFacets {n m d : ℕ} {F : Fin m → Finset (Fin n)}
    (hinj : Function.Injective F) (hcard : ∀ j : Fin m, (F j).card = d + 1)
    (ρ : Finset (Fin n)) :
    ((ofFacets F).incidentFacets d ρ).encard =
      ((Finset.univ.filter fun j : Fin m ↦ ρ ⊆ F j).card : ENat) := by
  have himg : F '' ((Finset.univ.filter fun j : Fin m ↦ ρ ⊆ F j : Finset (Fin m)) : Set (Fin m)) =
      (ofFacets F).incidentFacets d ρ := by
    ext σ; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_incidentFacets_iff]
    refine ⟨fun ⟨j, hρj, h⟩ ↦ h ▸ ⟨mem_ofFacets_iff.mpr
      ⟨Finset.card_pos.mp (by rw [hcard j]; omega), j, Finset.Subset.rfl⟩, hρj, hcard j⟩,
      fun ⟨hσ, hρσ, hσc⟩ ↦ ?_⟩
    obtain ⟨-, j, hj⟩ := mem_ofFacets_iff.mp hσ
    have hσeq : σ = F j := Finset.eq_of_subset_of_card_le hj (by rw [hcard j, hσc])
    exact ⟨j, hσeq ▸ hρσ, hσeq.symm⟩
  rw [← himg, hinj.injOn.encard_image, Set.encard_coe_eq_coe_finsetCard]

private lemma eulerChar_ofFacets_eq_sum {n m : ℕ} (F : Fin m → Finset (Fin n)) :
    (ofFacets F).eulerChar =
      ∑ σ ∈ Finset.univ.biUnion (fun j : Fin m ↦ (F j).powerset.erase ∅),
        (-1 : ℤ) ^ (σ.card + 1) := by
  have hfin : (ofFacets F).faces.Finite := Set.toFinite _
  rw [eulerChar_eq_sum_toFinset hfin]
  congr 1; ext σ
  simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_erase, Finset.mem_powerset, ne_eq]
  change σ ∈ ofFacets F ↔ _
  rw [mem_ofFacets_iff, Finset.nonempty_iff_ne_empty]
  exact ⟨fun ⟨hne, j, hs⟩ ↦ ⟨j, hne, hs⟩, fun ⟨j, hne, hs⟩ ↦ ⟨hne, j, hs⟩⟩

private lemma isEmpty_homeomorph_closedBall_zero_of_nontrivial {ι : Type*} [Nontrivial ι]
    (K : AbstractSimplicialComplex ι) :
    IsEmpty (K.Realization ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) := by
  refine ⟨fun h ↦ ?_⟩
  obtain ⟨u, v, huv⟩ := ‹Nontrivial ι›
  have hsub : Subsingleton (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
    ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.val b.val)⟩
  have hveq : vertex K u = vertex K v := h.injective (Subsingleton.elim _ _)
  have hsupp := congrArg (fun x : K.Realization ↦ x.val.support) hveq
  rw [support_vertex, support_vertex] at hsupp
  exact huv (Finset.singleton_injective hsupp)

private noncomputable def closedBallOneHomeomorphIcc :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 ≃ₜ Set.Icc (-1 : ℝ) 1 where
  toFun x := ⟨x.val 0, by
    have hle : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property
    have hnorm : ‖x.val‖ = |x.val 0| := by
      rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    rw [hnorm] at hle; exact abs_le.mp hle⟩
  invFun t := ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ t.val), by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    simpa [Real.sqrt_sq_eq_abs] using abs_le.mpr t.property⟩
  left_inv x := Subtype.ext (by ext i; fin_cases i; rfl)
  right_inv _ := Subtype.ext rfl
  continuous_toFun := continuous_induced_rng.mpr
    ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr
    ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_subtype_val))

/-- Positive `0`-dimensional example on `Fin 1`: `(⊤ : AbstractSimplicialComplex (Fin 1))` is a
`0`-shellable augmented weak `0`-pseudomanifold with nonempty augmented `0`-boundary, a
combinatorial `0`-ball, and satisfies `|⊤| ≃ₜ B^0`. -/
theorem top_fin_one_shellable_ball_zero :
    let K : AbstractSimplicialComplex (Fin 1) := ⊤
    K.IsShellable 0 ∧ IsAugmentedWeakPseudomanifold K 0 ∧ HasNonemptyAugmentedBoundary K 0 ∧
      K.toPreAbstractSimplicialComplex.IsCombinatorialBall 0 ∧
      Nonempty (K.Realization ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) := by
  obtain ⟨hs, hw, hb, he⟩ :=
    subsingleton_shellable_ball_zero (⊤ : AbstractSimplicialComplex (Fin 1))
  have hball := IsShellable.isCombinatorialBall_of_isAugmentedWeakPseudomanifold
    ((AbstractSimplicialComplex.isShellable_def _ 0).mp hs)
    (isAugmentedWeakPseudomanifold_iff.mp hw) (hasNonemptyAugmentedBoundary_iff.mp hb)
  exact ⟨hs, hw, hb, hball, he⟩

private def twoTrianglesFacets : Fin 2 → Finset (Fin 4)
  | 0 => {0, 1, 2}
  | 1 => {1, 2, 3}

/-- The abstract simplicial complex on `Fin 4` generated by the two triangles `{0, 1, 2}` and
`{1, 2, 3}`. -/
def twoTrianglesComplex : AbstractSimplicialComplex (Fin 4) :=
  ascOfFacets twoTrianglesFacets (by decide)

private lemma twoTrianglesComplex_toPre :
    twoTrianglesComplex.toPreAbstractSimplicialComplex = ofFacets twoTrianglesFacets := rfl

/-- The underlying precomplex of `twoTrianglesComplex` is `simplex {0, 1, 2} ⊔ simplex {1, 2, 3}`.
-/
@[simp]
theorem twoTrianglesComplex_toPreAbstractSimplicialComplex :
    twoTrianglesComplex.toPreAbstractSimplicialComplex =
      simplex ({0, 1, 2} : Finset (Fin 4)) ⊔ simplex {1, 2, 3} := by
  refine SetLike.ext fun σ ↦ ?_
  rw [twoTrianglesComplex_toPre, mem_ofFacets_iff, PreAbstractSimplicialComplex.mem_sup,
    mem_simplex, mem_simplex, ← and_or_left]
  refine and_congr_right fun _ ↦ ⟨fun ⟨j, hj⟩ ↦ ?_, fun h ↦ ?_⟩
  · fin_cases j
    · exact Or.inl hj
    · exact Or.inr hj
  · rcases h with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

/-- Non-simplex `2`-dimensional positive example: `twoTrianglesComplex` on `Fin 4` is `2`-shellable,
a strong (and augmented weak) `2`-pseudomanifold with nonempty boundary, a combinatorial `2`-ball
whose boundary is a combinatorial `1`-sphere, with `|K| ≃ₜ B^2` and `|∂_2 K| ≃ₜ S^1`. -/
theorem twoTrianglesComplex_shellable_ball_two :
    twoTrianglesComplex.IsShellable 2 ∧ twoTrianglesComplex.IsPseudomanifold 2 ∧
      IsAugmentedWeakPseudomanifold twoTrianglesComplex 2 ∧
      twoTrianglesComplex.pseudomanifoldBoundary 2 ≠ ⊥ ∧
      twoTrianglesComplex.toPreAbstractSimplicialComplex.IsCombinatorialBall 2 ∧
      (twoTrianglesComplex.pseudomanifoldBoundary 2).IsCombinatorialSphere 1 ∧
      Nonempty (twoTrianglesComplex.Realization ≃ₜ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      Nonempty ((twoTrianglesComplex.pseudomanifoldBoundary 2).Realization ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have hF : IsShellingOrder 2 twoTrianglesFacets := by
    rw [isShellingOrder_iff_finset]; decide
  have hcard := (isShellingOrder_iff.mp hF).left
  have hshellP : twoTrianglesComplex.toPreAbstractSimplicialComplex.IsShellable 2 :=
    isShellable_iff.mpr ⟨2, twoTrianglesFacets, hF, twoTrianglesComplex_toPre⟩
  have hshell : twoTrianglesComplex.IsShellable 2 :=
    (AbstractSimplicialComplex.isShellable_def _ 2).mpr hshellP
  have hweakP : twoTrianglesComplex.toPreAbstractSimplicialComplex.IsWeakPseudomanifold 2 := by
    refine isWeakPseudomanifold_iff.mpr ⟨hshellP.isPure, fun ρ _ ↦ ?_⟩
    rw [twoTrianglesComplex_toPre, encard_incidentFacets_ofFacets hF.injective hcard]
    exact_mod_cast (by decide : ∀ ρ : Finset (Fin 4),
      (Finset.univ.filter fun j : Fin 2 ↦ ρ ⊆ twoTrianglesFacets j).card ≤ 2) ρ
  have hweak : twoTrianglesComplex.IsWeakPseudomanifold 2 :=
    (AbstractSimplicialComplex.isWeakPseudomanifold_def _ 2).mpr hweakP
  have hstrongP : twoTrianglesComplex.toPreAbstractSimplicialComplex.IsPseudomanifold 2 :=
    (IsShellable.isWeakPseudomanifold_iff_isPseudomanifold hshellP).mp hweakP
  have hstrong : twoTrianglesComplex.IsPseudomanifold 2 :=
    (AbstractSimplicialComplex.isPseudomanifold_def _ 2).mpr hstrongP
  have haug : IsAugmentedWeakPseudomanifold twoTrianglesComplex 2 :=
    isAugmentedWeakPseudomanifold_iff.mpr
      ((isAugmentedWeakPseudomanifold_iff_isWeakPseudomanifold (by omega)).mpr hweakP)
  have hbdryP :
      twoTrianglesComplex.toPreAbstractSimplicialComplex.pseudomanifoldBoundary 2 ≠ ⊥ := by
    intro hbot
    have h01 : twoTrianglesComplex.toPreAbstractSimplicialComplex.IsBoundaryRidge 2 {0, 1} := by
      refine isBoundaryRidge_iff.mpr ⟨isRidge_iff.mpr ⟨?_, by decide⟩, ?_⟩
      · rw [twoTrianglesComplex_toPre, mem_ofFacets_iff]
        exact ⟨Finset.insert_nonempty 0 {1}, 0, by decide⟩
      · rw [twoTrianglesComplex_toPre, encard_incidentFacets_ofFacets hF.injective hcard]
        exact_mod_cast (by decide : (Finset.univ.filter fun j : Fin 2 ↦
          ({0, 1} : Finset (Fin 4)) ⊆ twoTrianglesFacets j).card = 1)
    exact (pseudomanifoldBoundary_eq_bot_iff.mp hbot) {0, 1} h01
  have hbdry : twoTrianglesComplex.pseudomanifoldBoundary 2 ≠ ⊥ := by
    rwa [← AbstractSimplicialComplex.pseudomanifoldBoundary_toPreAbstractSimplicialComplex]
  have hball := IsShellable.isCombinatorialBall_of_isWeakPseudomanifold
    (by omega) hshellP hweakP hbdryP
  have hbdrySph : (twoTrianglesComplex.pseudomanifoldBoundary 2).IsCombinatorialSphere 1 := by
    rw [← AbstractSimplicialComplex.pseudomanifoldBoundary_toPreAbstractSimplicialComplex]
    exact IsShellable.isCombinatorialSphere_pseudomanifoldBoundary_of_isWeakPseudomanifold
      (by omega) hshellP hweakP hbdryP
  have hHomeoB := IsShellable.nonempty_homeomorph_closedBall_of_isWeakPseudomanifold
    (by omega) hshell hweak hbdry
  have hHomeoS :=
    IsShellable.nonempty_homeomorph_sphere_pseudomanifoldBoundary_of_isWeakPseudomanifold
      (by omega) hshell hweak hbdry
  exact ⟨hshell, hstrong, haug, hbdry, hball, hbdrySph, hHomeoB, hHomeoS⟩

/-- Sharpness (1a): at `d = 0`, `standardSuccSimplexBoundary 0` on `Fin 2` is a nonvoid
`0`-shellable augmented weak `0`-pseudomanifold with empty augmented `0`-boundary, is not a
combinatorial `0`-ball, and satisfies `|K| ≇ B^0` (while `|K| ≃ₜ S^0`). -/
theorem standardSuccSimplexBoundary_zero_closed_not_ball :
    let K := standardSuccSimplexBoundary 0
    K.toPreAbstractSimplicialComplex ≠ ⊥ ∧ K.IsShellable 0 ∧ IsAugmentedWeakPseudomanifold K 0 ∧
      ¬ HasNonemptyAugmentedBoundary K 0 ∧
      ¬ K.toPreAbstractSimplicialComplex.IsCombinatorialBall 0 ∧
      IsEmpty (K.Realization ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) ∧
      Nonempty (K.Realization ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  let K := standardSuccSimplexBoundary 0
  have hKne : K.toPreAbstractSimplicialComplex ≠ ⊥ := toPreAbstractSimplicialComplex_ne_bot K
  have hshell : K.IsShellable 0 :=
    AbstractSimplicialComplex.isShellable_standardSuccSimplexBoundary 0
  have hEq : K.toPreAbstractSimplicialComplex = simplexBoundary ({0, 1} : Finset (Fin 2)) := by
    rw [standardSuccSimplexBoundary_toPreAbstractSimplicialComplex]
    congr 1
  have hclosed : IsAugmentedClosedWeakPseudomanifold K 0 := by
    rw [isAugmentedClosedWeakPseudomanifold_iff,
      isAugmentedClosedWeakPseudomanifold_zero_iff_exists_simplexBoundary hKne
        ((AbstractSimplicialComplex.isShellable_def K 0).mp hshell).isPure]
    exact ⟨0, 1, by decide, hEq⟩
  have hclosedP := isAugmentedClosedWeakPseudomanifold_iff.mp hclosed
  have hnotball : ¬ K.toPreAbstractSimplicialComplex.IsCombinatorialBall 0 := by
    intro hball
    have hsph : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere 0 :=
      hEq ▸ isCombinatorialSphere_simplexBoundary (by decide)
    have h1 := IsCombinatorialBall.eulerChar_eq_one hball
    have h2 := IsCombinatorialSphere.eulerChar_eq hsph
    omega
  exact ⟨hKne, hshell, isAugmentedWeakPseudomanifold_iff.mpr hclosedP.isAugmentedWeakPseudomanifold,
    fun hb ↦ hclosedP.not_hasNonemptyAugmentedBoundary (hasNonemptyAugmentedBoundary_iff.mp hb),
    hnotball, isEmpty_homeomorph_closedBall_zero_of_nontrivial K,
    IsShellable.nonempty_homeomorph_sphere_of_isAugmentedClosedWeakPseudomanifold hshell hclosed⟩

/-- Sharpness (1b): at `d = 1`, `standardSuccSimplexBoundary 1` on `Fin 3` is a nonvoid
`1`-shellable strong `1`-pseudomanifold with `∂_1 K = ⊥`, and is not a combinatorial `1`-ball. -/
theorem standardSuccSimplexBoundary_one_closed_not_ball :
    let K := standardSuccSimplexBoundary 1
    K.toPreAbstractSimplicialComplex ≠ ⊥ ∧ K.IsShellable 1 ∧ K.IsPseudomanifold 1 ∧
      K.pseudomanifoldBoundary 1 = ⊥ ∧
      ¬ K.toPreAbstractSimplicialComplex.IsCombinatorialBall 1 := by
  let K := standardSuccSimplexBoundary 1
  have hKne := toPreAbstractSimplicialComplex_ne_bot K
  have hshell := AbstractSimplicialComplex.isShellable_standardSuccSimplexBoundary 1
  have hstrong := AbstractSimplicialComplex.isPseudomanifold_standardSuccSimplexBoundary 1
  have hbot := AbstractSimplicialComplex.pseudomanifoldBoundary_standardSuccSimplexBoundary 1
  have hnotball : ¬ K.toPreAbstractSimplicialComplex.IsCombinatorialBall 1 := by
    intro hball
    have hclosedP : K.toPreAbstractSimplicialComplex.IsClosedWeakPseudomanifold 1 :=
      (AbstractSimplicialComplex.isClosedWeakPseudomanifold_def K 1).mp
        (AbstractSimplicialComplex.isClosedWeakPseudomanifold_standardSuccSimplexBoundary 1)
    have hsph : K.toPreAbstractSimplicialComplex.IsCombinatorialSphere 1 :=
      ((AbstractSimplicialComplex.isShellable_def K 1).mp
        hshell).isCombinatorialSphere_of_isClosedWeakPseudomanifold le_rfl hKne hclosedP
    have h1 := IsCombinatorialBall.eulerChar_eq_one hball
    have h2 := IsCombinatorialSphere.eulerChar_eq hsph
    omega
  exact ⟨hKne, hshell, hstrong, hbot, hnotball⟩

private def finThreeSingletons : Fin 3 → Finset (Fin 3)
  | i => {i}

/-- Sharpness (2): on `Fin 3`, the discrete three-vertex complex `⊥ = ⟨{0}, {1}, {2}⟩` is
`0`-shellable and an unaugmented weak and strong `0`-pseudomanifold, yet fails
`IsAugmentedWeakPseudomanifold`, is not a combinatorial `0`-ball, and satisfies `|⊥| ≇ B^0`. -/
theorem bot_fin_three_shellable_not_augmented_not_ball_zero :
    let K : AbstractSimplicialComplex (Fin 3) := ⊥
    K.IsShellable 0 ∧ K.IsWeakPseudomanifold 0 ∧ K.IsPseudomanifold 0 ∧
      ¬ IsAugmentedWeakPseudomanifold K 0 ∧
      ¬ K.toPreAbstractSimplicialComplex.IsCombinatorialBall 0 ∧
      IsEmpty (K.Realization ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1) := by
  let K : AbstractSimplicialComplex (Fin 3) := ⊥
  have hEq : K.toPreAbstractSimplicialComplex = ofFacets finThreeSingletons := by
    refine SetLike.ext fun σ ↦ ?_
    change σ ∈ K.faces ↔ σ ∈ ofFacets finThreeSingletons
    rw [mem_ofFacets_iff]
    refine ⟨fun hσ ↦ ?_, fun ⟨hne, j, hs⟩ ↦ ?_⟩
    · obtain ⟨v, rfl⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hσ
      exact ⟨Finset.singleton_nonempty v, v, Finset.Subset.rfl⟩
    · rw [Finset.eq_of_subset_of_card_le hs (Nat.succ_le_of_lt (Finset.card_pos.mpr hne))]
      exact TauCeti.AbstractSimplicialComplex.mem_bot.mpr ⟨j, rfl⟩
  have hF : IsShellingOrder 0 finThreeSingletons := by
    rw [isShellingOrder_iff_finset]; decide
  have hcard := (isShellingOrder_iff.mp hF).left
  have hshellP : K.toPreAbstractSimplicialComplex.IsShellable 0 :=
    isShellable_iff.mpr ⟨3, finThreeSingletons, hF, hEq⟩
  have hshell : K.IsShellable 0 := (AbstractSimplicialComplex.isShellable_def K 0).mpr hshellP
  have hweakP : K.toPreAbstractSimplicialComplex.IsWeakPseudomanifold 0 :=
    isWeakPseudomanifold_iff.mpr ⟨hshellP.isPure, fun ρ hρ ↦ absurd hρ (not_isRidge_zero _ ρ)⟩
  have hweak : K.IsWeakPseudomanifold 0 :=
    (AbstractSimplicialComplex.isWeakPseudomanifold_def K 0).mpr hweakP
  have hstrong : K.IsPseudomanifold 0 :=
    (AbstractSimplicialComplex.isPseudomanifold_def K 0).mpr
      ((PaperLib.PreAbstractSimplicialComplex.IsShellable.isWeakPseudomanifold_iff_isPseudomanifold
        hshellP).mp hweakP)
  have hnotaug : ¬ IsAugmentedWeakPseudomanifold K 0 := by
    intro haug
    have hle := (isAugmentedWeakPseudomanifold_iff.mp haug).encard_incidentFacets_le_two
      (ρ := ∅) Finset.card_empty
    rw [hEq, encard_incidentFacets_ofFacets hF.injective hcard] at hle
    have h3 : (Finset.univ.filter fun j : Fin 3 ↦
        (∅ : Finset (Fin 3)) ⊆ finThreeSingletons j).card = 3 := by decide
    rw [h3] at hle; exact absurd hle (by decide)
  have hnotball : ¬ K.toPreAbstractSimplicialComplex.IsCombinatorialBall 0 := by
    intro hball
    have h1 := IsCombinatorialBall.eulerChar_eq_one hball
    rw [hEq, eulerChar_ofFacets_eq_sum] at h1
    have h3 : (∑ σ ∈ Finset.univ.biUnion (fun j : Fin 3 ↦ (finThreeSingletons j).powerset.erase ∅),
        (-1 : ℤ) ^ (σ.card + 1)) = 3 := by decide
    omega
  exact ⟨hshell, hweak, hstrong, hnotaug, hnotball,
    isEmpty_homeomorph_closedBall_zero_of_nontrivial K⟩

private def tripodFacets : Fin 3 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {0, 2}
  | 2 => {0, 3}

/-- The tripod `⟨{0, 1}, {0, 2}, {0, 3}⟩` as an abstract simplicial complex on `Fin 4`. -/
def tripodComplex : AbstractSimplicialComplex (Fin 4) :=
  ascOfFacets tripodFacets (by decide)

private lemma tripodComplex_toPre :
    tripodComplex.toPreAbstractSimplicialComplex = ofFacets tripodFacets := rfl

private lemma tripod_not_homeomorph_closedBall_one :
    IsEmpty (tripodComplex.Realization ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  refine ⟨fun h ↦ ?_⟩
  let g := h.trans closedBallOneHomeomorphIcc
  let v0 : tripodComplex.Realization := vertex tripodComplex 0
  let t0 : ℝ := (g v0).val
  let U (r : Fin 4) : Set tripodComplex.Realization := {y | 0 < y.val r}
  have hUopen (r : Fin 4) : IsOpen (U r) :=
    isOpen_lt continuous_const
      ((continuous_apply r).comp (continuous_realization_coe tripodComplex))
  have hUmem (r : Fin 4) : vertex tripodComplex r ∈ U r :=
    Realization.pos_of_mem_support tripodComplex (vertex tripodComplex r)
      (by rw [support_vertex]; exact Finset.mem_singleton_self r)
  have hUdisj {r s : Fin 4} (hr : r ≠ 0) (hs : s ≠ 0) (hrs : r ≠ s) : Disjoint (U r) (U s) := by
    rw [Set.disjoint_left]
    intro y hyr hys
    have hsupp : y.val.support ∈ ofFacets tripodFacets := support_mem tripodComplex y
    obtain ⟨-, j, hj⟩ := mem_ofFacets_iff.mp hsupp
    have hrj : r ∈ tripodFacets j := hj (Finsupp.mem_support_iff.mpr (ne_of_gt hyr))
    have hsj : s ∈ tripodFacets j := hj (Finsupp.mem_support_iff.mpr (ne_of_gt hys))
    exact (by decide : ∀ r s : Fin 4, ∀ j : Fin 3,
      r ≠ 0 → s ≠ 0 → r ≠ s → r ∈ tripodFacets j → s ∈ tripodFacets j → False)
      r s j hr hs hrs hrj hsj
  have hUcov {y : tripodComplex.Realization} (hy : y ≠ v0) :
      y ∈ U 1 ∨ y ∈ U 2 ∨ y ∈ U 3 := by
    by_contra hnone
    push Not at hnone
    have hsupp : y.val.support = {0} := by
      have hne := (tripodComplex.isRelLowerSet_faces (support_mem tripodComplex y)).left
      have honly (w : Fin 4) (hw : w ∈ y.val.support) : w = 0 := by
        have hpos := Realization.pos_of_mem_support tripodComplex y hw
        fin_cases w
        · rfl
        · exact absurd hpos hnone.left
        · exact absurd hpos hnone.right.left
        · exact absurd hpos hnone.right.right
      obtain ⟨w, hw⟩ := hne
      exact Finset.eq_singleton_iff_unique_mem.mpr ⟨honly w hw ▸ hw, honly⟩
    exact hy (Realization.eq_vertex_of_support_eq tripodComplex y hsupp)
  let V (r : Fin 4) : Set (Set.Icc (-1 : ℝ) 1) := g '' U r
  have hVopen (r : Fin 4) : IsOpen (V r) := g.isOpenMap _ (hUopen r)
  have hVdisj {r s : Fin 4} (hr : r ≠ 0) (hs : s ≠ 0) (hrs : r ≠ s) : Disjoint (V r) (V s) :=
    Set.disjoint_image_of_injective g.injective (hUdisj hr hs hrs)
  have hVnot0 {r : Fin 4} (hr : r ≠ 0) : g v0 ∉ V r := by
    rintro ⟨y, hyU, hy⟩
    have hv0y : y = v0 := g.injective hy
    have hmem : r ∈ v0.val.support := Finsupp.mem_support_iff.mpr (ne_of_gt (hv0y ▸ hyU))
    rw [support_vertex, Finset.mem_singleton] at hmem
    exact hr hmem
  let Iminus : Set (Set.Icc (-1 : ℝ) 1) := {x | x.val < t0}
  let Iplus : Set (Set.Icc (-1 : ℝ) 1) := {x | t0 < x.val}
  have hpre_I (I : Set (Set.Icc (-1 : ℝ) 1)) (hI : IsPreconnected I)
      (hIsub : I ⊆ V 1 ∪ V 2 ∪ V 3) {r s : Fin 4} (hr : r ∈ ({1, 2, 3} : Finset (Fin 4)))
      (hs : s ∈ ({1, 2, 3} : Finset (Fin 4))) (hrs : r ≠ s)
      (hIr : (I ∩ V r).Nonempty) (hIs : (I ∩ V s).Nonempty) : False := by
    let W : Set (Set.Icc (-1 : ℝ) 1) := ⋃ t ∈ ({1, 2, 3} : Finset (Fin 4)).erase r, V t
    have hWopen : IsOpen W := isOpen_biUnion fun t _ ↦ hVopen t
    have hsubVW : I ⊆ V r ∪ W := fun x hx ↦ by
      rcases hIsub hx with (h1 | h2) | h3
      · by_cases h1r : (1 : Fin 4) = r
        · exact Or.inl (h1r ▸ h1)
        · exact Or.inr (Set.mem_biUnion (by simp [h1r]) h1)
      · by_cases h2r : (2 : Fin 4) = r
        · exact Or.inl (h2r ▸ h2)
        · exact Or.inr (Set.mem_biUnion (by simp [h2r]) h2)
      · by_cases h3r : (3 : Fin 4) = r
        · exact Or.inl (h3r ▸ h3)
        · exact Or.inr (Set.mem_biUnion (by simp [h3r]) h3)
    have hIW : (I ∩ W).Nonempty := by
      obtain ⟨x, hxI, hxVs⟩ := hIs
      exact ⟨x, hxI, Set.mem_biUnion (Finset.mem_erase.mpr ⟨hrs.symm, hs⟩) hxVs⟩
    obtain ⟨x, -, hxVr, hxW⟩ := hI (V r) W (hVopen r) hWopen hsubVW hIr hIW
    obtain ⟨t, ht, hxVt⟩ := Set.mem_iUnion₂.mp hxW
    have hrt : r ≠ t := (Finset.mem_erase.mp ht).left.symm
    have hne0 : ∀ z : Fin 4, z ∈ ({1, 2, 3} : Finset (Fin 4)) → z ≠ 0 := by decide
    have hr0 : r ≠ 0 := hne0 r hr
    have ht0 : t ≠ 0 := hne0 t (Finset.mem_erase.mp ht).right
    exact Set.disjoint_left.mp (hVdisj hr0 ht0 hrt) hxVr hxVt
  have hpre_sub {s : Set ℝ} (hs : IsPreconnected s) (hsub : s ⊆ Set.Icc (-1 : ℝ) 1) :
      IsPreconnected (Subtype.val ⁻¹' s : Set (Set.Icc (-1 : ℝ) 1)) := by
    intro A B hAo hBo hAB hA hB
    obtain ⟨U, hUo, rfl⟩ := isOpen_induced_iff.mp hAo
    obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hBo
    obtain ⟨a, ha, haU⟩ := hA
    obtain ⟨b, hb, hbV⟩ := hB
    obtain ⟨x, hx, hxU, hxV⟩ := hs U V hUo hVo
      (fun t ht ↦ hAB (show (⟨t, hsub ht⟩ : Set.Icc (-1 : ℝ) 1) ∈ Subtype.val ⁻¹' s from ht))
      ⟨a.val, ha, haU⟩ ⟨b.val, hb, hbV⟩
    exact ⟨⟨x, hsub hx⟩, hx, hxU, hxV⟩
  have hIminus_pre : IsPreconnected Iminus := by
    have hsub : Subtype.val ⁻¹' Set.Ico (-1 : ℝ) t0 = Iminus := by
      ext ⟨x, hx⟩; exact ⟨fun h ↦ h.right, fun h ↦ ⟨hx.left, h⟩⟩
    rw [← hsub]
    exact hpre_sub isPreconnected_Ico fun _ ha ↦
      ⟨ha.left, le_trans (le_of_lt ha.right) (g v0).property.right⟩
  have hIplus_pre : IsPreconnected Iplus := by
    have hsub : Subtype.val ⁻¹' Set.Ioc t0 (1 : ℝ) = Iplus := by
      ext ⟨x, hx⟩; exact ⟨fun h ↦ h.left, fun h ↦ ⟨h, hx.right⟩⟩
    rw [← hsub]
    exact hpre_sub isPreconnected_Ioc fun _ ha ↦
      ⟨le_trans (g v0).property.left (le_of_lt ha.left), ha.right⟩
  have hcov_ne {x : Set.Icc (-1 : ℝ) 1} (hx : x ≠ g v0) : x ∈ V 1 ∪ V 2 ∪ V 3 := by
    have hy : g.symm x ≠ v0 := fun h0 ↦ hx (by simpa using congrArg g h0)
    rcases hUcov hy with h1 | h2 | h3
    · exact Or.inl (Or.inl ⟨g.symm x, h1, g.apply_symm_apply x⟩)
    · exact Or.inl (Or.inr ⟨g.symm x, h2, g.apply_symm_apply x⟩)
    · exact Or.inr ⟨g.symm x, h3, g.apply_symm_apply x⟩
  have hIminus_sub : Iminus ⊆ V 1 ∪ V 2 ∪ V 3 :=
    fun x hx ↦ hcov_ne fun hEq ↦ (ne_of_lt hx) (congrArg Subtype.val hEq)
  have hIplus_sub : Iplus ⊆ V 1 ∪ V 2 ∪ V 3 :=
    fun x hx ↦ hcov_ne fun hEq ↦ (ne_of_gt hx) (congrArg Subtype.val hEq)
  have hside (r : Fin 4) (hr : r ≠ 0) :
      (Iminus ∩ V r).Nonempty ∨ (Iplus ∩ V r).Nonempty := by
    let x := g (vertex tripodComplex r)
    have hxVr : x ∈ V r := ⟨vertex tripodComplex r, hUmem r, rfl⟩
    have hxne : x.val ≠ t0 := fun hEq ↦ hVnot0 hr (Subtype.ext hEq ▸ hxVr)
    rcases lt_or_gt_of_ne hxne with hlt | hgt
    · exact Or.inl ⟨x, hlt, hxVr⟩
    · exact Or.inr ⟨x, hgt, hxVr⟩
  rcases hside 1 (by decide) with h1m | h1p <;>
    rcases hside 2 (by decide) with h2m | h2p <;>
    rcases hside 3 (by decide) with h3m | h3p
  · exact hpre_I Iminus hIminus_pre hIminus_sub (by decide) (by decide) (by decide) h1m h2m
  · exact hpre_I Iminus hIminus_pre hIminus_sub (by decide) (by decide) (by decide) h1m h2m
  · exact hpre_I Iminus hIminus_pre hIminus_sub (by decide) (by decide) (by decide) h1m h3m
  · exact hpre_I Iplus hIplus_pre hIplus_sub (by decide) (by decide) (by decide) h2p h3p
  · exact hpre_I Iminus hIminus_pre hIminus_sub (by decide) (by decide) (by decide) h2m h3m
  · exact hpre_I Iplus hIplus_pre hIplus_sub (by decide) (by decide) (by decide) h1p h3p
  · exact hpre_I Iplus hIplus_pre hIplus_sub (by decide) (by decide) (by decide) h1p h2p
  · exact hpre_I Iplus hIplus_pre hIplus_sub (by decide) (by decide) (by decide) h1p h2p

/-- Sharpness (3): on `Fin 4`, `tripodComplex` is `1`-shellable with nonempty boundary, yet fails
`IsWeakPseudomanifold 1`, is not a combinatorial `1`-ball, and satisfies `|K| ≇ B^1`. -/
theorem tripodComplex_shellable_not_weakPseudomanifold_not_ball_one :
    tripodComplex.IsShellable 1 ∧ tripodComplex.pseudomanifoldBoundary 1 ≠ ⊥ ∧
      ¬ tripodComplex.IsWeakPseudomanifold 1 ∧
      ¬ tripodComplex.toPreAbstractSimplicialComplex.IsCombinatorialBall 1 ∧
      IsEmpty (tripodComplex.Realization ≃ₜ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  have hF : IsShellingOrder 1 tripodFacets := by rw [isShellingOrder_iff_finset]; decide
  have hcard := (isShellingOrder_iff.mp hF).left
  have hshell : tripodComplex.IsShellable 1 :=
    (AbstractSimplicialComplex.isShellable_def _ 1).mpr
      (isShellable_iff.mpr ⟨3, tripodFacets, hF, tripodComplex_toPre⟩)
  have hbdry : tripodComplex.pseudomanifoldBoundary 1 ≠ ⊥ := by
    rw [← AbstractSimplicialComplex.pseudomanifoldBoundary_toPreAbstractSimplicialComplex]
    intro hbot
    have h1 : tripodComplex.toPreAbstractSimplicialComplex.IsBoundaryRidge 1 {1} := by
      refine isBoundaryRidge_iff.mpr ⟨isRidge_iff.mpr ⟨?_, Finset.card_singleton 1⟩, ?_⟩
      · rw [tripodComplex_toPre, mem_ofFacets_iff]
        exact ⟨Finset.singleton_nonempty 1, 0, by decide⟩
      · rw [tripodComplex_toPre, encard_incidentFacets_ofFacets hF.injective hcard]
        exact_mod_cast (by decide : (Finset.univ.filter fun j : Fin 3 ↦
          ({1} : Finset (Fin 4)) ⊆ tripodFacets j).card = 1)
    exact (pseudomanifoldBoundary_eq_bot_iff.mp hbot) {1} h1
  have hnotweak : ¬ tripodComplex.IsWeakPseudomanifold 1 := by
    intro hweak
    have hweakP := (AbstractSimplicialComplex.isWeakPseudomanifold_def _ 1).mp hweak
    have h0ridge : tripodComplex.toPreAbstractSimplicialComplex.IsRidge 1 {0} := by
      refine isRidge_iff.mpr ⟨?_, Finset.card_singleton 0⟩
      rw [tripodComplex_toPre, mem_ofFacets_iff]
      exact ⟨Finset.singleton_nonempty 0, 0, by decide⟩
    have hle := (isWeakPseudomanifold_iff.mp hweakP).right h0ridge
    rw [tripodComplex_toPre, encard_incidentFacets_ofFacets hF.injective hcard] at hle
    have h3 : (Finset.univ.filter fun j : Fin 3 ↦
        ({0} : Finset (Fin 4)) ⊆ tripodFacets j).card = 3 := by decide
    rw [h3] at hle; exact absurd hle (by decide)
  exact ⟨hshell, hbdry, hnotweak, fun hball ↦ hnotweak
    ((AbstractSimplicialComplex.isWeakPseudomanifold_def _ 1).mpr
      (IsCombinatorialBall.isWeakPseudomanifold hball)),
    tripod_not_homeomorph_closedBall_one⟩

private def disjointTwoEdgesFacets : Fin 2 → Finset (Fin 4)
  | 0 => {0, 1}
  | 1 => {2, 3}

/-- The two disjoint edges `⟨{0, 1}, {2, 3}⟩` as an abstract simplicial complex on `Fin 4`. -/
def disjointTwoEdgesComplex : AbstractSimplicialComplex (Fin 4) :=
  ascOfFacets disjointTwoEdgesFacets (by decide)

private lemma disjointTwoEdgesComplex_toPre :
    disjointTwoEdgesComplex.toPreAbstractSimplicialComplex = ofFacets disjointTwoEdgesFacets := rfl

/-- The underlying precomplex of `disjointTwoEdgesComplex` is `disjointTwoEdges`. -/
@[simp]
theorem disjointTwoEdgesComplex_toPreAbstractSimplicialComplex :
    disjointTwoEdgesComplex.toPreAbstractSimplicialComplex = disjointTwoEdges := by
  refine SetLike.ext fun σ ↦ ?_
  rw [disjointTwoEdgesComplex_toPre, mem_ofFacets_iff, mem_disjointTwoEdges]
  refine and_congr_right fun _ ↦ ⟨fun ⟨j, hj⟩ ↦ ?_, fun h ↦ ?_⟩
  · fin_cases j
    · exact Or.inl hj
    · exact Or.inr hj
  · rcases h with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩

/-- Sharpness (4a): on `Fin 4`, `disjointTwoEdgesComplex` is a weak `1`-pseudomanifold with
nonempty boundary, yet is not `1`-shellable, is not a combinatorial `1`-ball, and satisfies
`|K| ≇ B^1`. -/
theorem disjointTwoEdgesComplex_weakPseudomanifold_not_shellable_not_ball_one :
    disjointTwoEdgesComplex.IsWeakPseudomanifold 1 ∧
      disjointTwoEdgesComplex.pseudomanifoldBoundary 1 ≠ ⊥ ∧
      ¬ disjointTwoEdgesComplex.IsShellable 1 ∧
      ¬ disjointTwoEdgesComplex.toPreAbstractSimplicialComplex.IsCombinatorialBall 1 ∧
      IsEmpty (disjointTwoEdgesComplex.Realization ≃ₜ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  have hinj : Function.Injective disjointTwoEdgesFacets := by decide
  have hcard : ∀ j : Fin 2, (disjointTwoEdgesFacets j).card = 2 := by decide
  have hweak : disjointTwoEdgesComplex.IsWeakPseudomanifold 1 := by
    rw [AbstractSimplicialComplex.isWeakPseudomanifold_def]
    refine isWeakPseudomanifold_iff.mpr
      ⟨disjointTwoEdgesComplex_toPreAbstractSimplicialComplex.symm ▸ isPure_disjointTwoEdges,
        fun ρ _ ↦ ?_⟩
    rw [disjointTwoEdgesComplex_toPre, encard_incidentFacets_ofFacets hinj hcard]
    exact_mod_cast (by decide : ∀ ρ : Finset (Fin 4),
      (Finset.univ.filter fun j : Fin 2 ↦ ρ ⊆ disjointTwoEdgesFacets j).card ≤ 2) ρ
  have hbdry : disjointTwoEdgesComplex.pseudomanifoldBoundary 1 ≠ ⊥ := by
    rw [← AbstractSimplicialComplex.pseudomanifoldBoundary_toPreAbstractSimplicialComplex]
    intro hbot
    have h0 : disjointTwoEdgesComplex.toPreAbstractSimplicialComplex.IsBoundaryRidge 1 {0} := by
      refine isBoundaryRidge_iff.mpr ⟨isRidge_iff.mpr ⟨?_, Finset.card_singleton 0⟩, ?_⟩
      · rw [disjointTwoEdgesComplex_toPre, mem_ofFacets_iff]
        exact ⟨Finset.singleton_nonempty 0, 0, by decide⟩
      · rw [disjointTwoEdgesComplex_toPre, encard_incidentFacets_ofFacets hinj hcard]
        exact_mod_cast (by decide : (Finset.univ.filter fun j : Fin 2 ↦
          ({0} : Finset (Fin 4)) ⊆ disjointTwoEdgesFacets j).card = 1)
    exact (pseudomanifoldBoundary_eq_bot_iff.mp hbot) {0} h0
  have hnotshell : ¬ disjointTwoEdgesComplex.IsShellable 1 := by
    rw [AbstractSimplicialComplex.isShellable_def,
      disjointTwoEdgesComplex_toPreAbstractSimplicialComplex]
    exact not_isShellable_disjointTwoEdges
  have hnotball :
      ¬ disjointTwoEdgesComplex.toPreAbstractSimplicialComplex.IsCombinatorialBall 1 := by
    intro hball
    have h1 := IsCombinatorialBall.eulerChar_eq_one hball
    rw [disjointTwoEdgesComplex_toPre, eulerChar_ofFacets_eq_sum] at h1
    have h2 : (∑ σ ∈ Finset.univ.biUnion
        (fun j : Fin 2 ↦ (disjointTwoEdgesFacets j).powerset.erase ∅),
        (-1 : ℤ) ^ (σ.card + 1)) = 2 := by decide
    omega
  have hnotHomeo : IsEmpty (disjointTwoEdgesComplex.Realization ≃ₜ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
    refine ⟨fun h ↦ ?_⟩
    have hBconn : ConnectedSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
      Subtype.connectedSpace ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩,
        (convex_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).isPreconnected⟩
    have hKconn : ConnectedSpace disjointTwoEdgesComplex.Realization :=
      h.symm.surjective.connectedSpace h.symm.continuous
    let U1 : Set disjointTwoEdgesComplex.Realization := {y | 0 < y.val 0 + y.val 1}
    let U2 : Set disjointTwoEdgesComplex.Realization := {y | 0 < y.val 2 + y.val 3}
    have hU1o : IsOpen U1 := isOpen_lt continuous_const
      (((continuous_apply (0 : Fin 4)).comp (continuous_realization_coe _)).add
        ((continuous_apply (1 : Fin 4)).comp (continuous_realization_coe _)))
    have hU2o : IsOpen U2 := isOpen_lt continuous_const
      (((continuous_apply (2 : Fin 4)).comp (continuous_realization_coe _)).add
        ((continuous_apply (3 : Fin 4)).comp (continuous_realization_coe _)))
    have hU1ne : U1.Nonempty := ⟨vertex disjointTwoEdgesComplex 0, by
      have h0 : 0 < (vertex disjointTwoEdgesComplex 0).val 0 :=
        Realization.pos_of_mem_support _ _
          (by rw [support_vertex]; exact Finset.mem_singleton_self 0)
      have h1 : 0 ≤ (vertex disjointTwoEdgesComplex 0).val 1 := Realization.nonneg _ _ 1
      change 0 < (vertex disjointTwoEdgesComplex 0).val 0 +
        (vertex disjointTwoEdgesComplex 0).val 1
      linarith⟩
    have hU2ne : U2.Nonempty := ⟨vertex disjointTwoEdgesComplex 2, by
      have h2 : 0 < (vertex disjointTwoEdgesComplex 2).val 2 :=
        Realization.pos_of_mem_support _ _
          (by rw [support_vertex]; exact Finset.mem_singleton_self 2)
      have h3 : 0 ≤ (vertex disjointTwoEdgesComplex 2).val 3 := Realization.nonneg _ _ 3
      change 0 < (vertex disjointTwoEdgesComplex 2).val 2 +
        (vertex disjointTwoEdgesComplex 2).val 3
      linarith⟩
    have hcov : Set.univ ⊆ U1 ∪ U2 := fun y _ ↦ by
      obtain ⟨w, hw⟩ := (disjointTwoEdgesComplex.isRelLowerSet_faces (support_mem _ y)).left
      have hwpos : 0 < y.val w := Realization.pos_of_mem_support _ y hw
      have hnn := Realization.nonneg disjointTwoEdgesComplex y
      fin_cases w
      · exact Or.inl (show 0 < y.val 0 + y.val 1 by
          change 0 < y.val 0 at hwpos; linarith [hnn 1])
      · exact Or.inl (show 0 < y.val 0 + y.val 1 by
          change 0 < y.val 1 at hwpos; linarith [hnn 0])
      · exact Or.inr (show 0 < y.val 2 + y.val 3 by
          change 0 < y.val 2 at hwpos; linarith [hnn 3])
      · exact Or.inr (show 0 < y.val 2 + y.val 3 by
          change 0 < y.val 3 at hwpos; linarith [hnn 2])
    obtain ⟨y, -, hy1, hy2⟩ := hKconn.isPreconnected_univ U1 U2 hU1o hU2o hcov
      (by simpa using hU1ne) (by simpa using hU2ne)
    have hsupp : y.val.support ∈ ofFacets disjointTwoEdgesFacets :=
      support_mem disjointTwoEdgesComplex y
    obtain ⟨-, j, hj⟩ := mem_ofFacets_iff.mp hsupp
    have h01 : (0 : Fin 4) ∈ y.val.support ∨ (1 : Fin 4) ∈ y.val.support := by
      by_contra hnone; push Not at hnone
      have e0 := Finsupp.notMem_support_iff.mp hnone.left
      have e1 := Finsupp.notMem_support_iff.mp hnone.right
      change 0 < y.val 0 + y.val 1 at hy1
      rw [e0, e1] at hy1; linarith
    have h23 : (2 : Fin 4) ∈ y.val.support ∨ (3 : Fin 4) ∈ y.val.support := by
      by_contra hnone; push Not at hnone
      have e2 := Finsupp.notMem_support_iff.mp hnone.left
      have e3 := Finsupp.notMem_support_iff.mp hnone.right
      change 0 < y.val 2 + y.val 3 at hy2
      rw [e2, e3] at hy2; linarith
    have hdisj : ∀ a b : Fin 4, ∀ j : Fin 2,
        a ∈ ({0, 1} : Finset (Fin 4)) → b ∈ ({2, 3} : Finset (Fin 4)) →
        a ∈ disjointTwoEdgesFacets j → b ∈ disjointTwoEdgesFacets j → False := by decide
    rcases h01 with h0 | h1 <;> rcases h23 with h2 | h3
    · exact hdisj 0 2 j (by decide) (by decide) (hj h0) (hj h2)
    · exact hdisj 0 3 j (by decide) (by decide) (hj h0) (hj h3)
    · exact hdisj 1 2 j (by decide) (by decide) (hj h1) (hj h2)
    · exact hdisj 1 3 j (by decide) (by decide) (hj h1) (hj h3)
  exact ⟨hweak, hbdry, hnotshell, hnotball, hnotHomeo⟩

private def annulusFacets : Fin 6 → Finset (Fin 6)
  | 0 => {0, 1, 3}
  | 1 => {1, 3, 4}
  | 2 => {1, 2, 4}
  | 3 => {2, 4, 5}
  | 4 => {2, 0, 5}
  | 5 => {0, 5, 3}

/-- The `6`-vertex triangulated annulus `⟨T_0, ..., T_5⟩` as an abstract simplicial complex on
`Fin 6`. -/
def triangulatedAnnulusComplex : AbstractSimplicialComplex (Fin 6) :=
  ascOfFacets annulusFacets (by decide)

private lemma triangulatedAnnulusComplex_toPre :
    triangulatedAnnulusComplex.toPreAbstractSimplicialComplex = ofFacets annulusFacets := rfl

/-- Sharpness (4b): on `Fin 6`, `triangulatedAnnulusComplex` is a finite strong `2`-pseudomanifold
with nonempty boundary `∂_2 A ≠ ⊥` and Euler characteristic `χ(A) = 0`, hence is neither a
combinatorial `2`-ball nor `2`-shellable. -/
theorem triangulatedAnnulusComplex_pseudomanifold_not_shellable :
    triangulatedAnnulusComplex.IsPseudomanifold 2 ∧
      triangulatedAnnulusComplex.pseudomanifoldBoundary 2 ≠ ⊥ ∧
      triangulatedAnnulusComplex.toPreAbstractSimplicialComplex.eulerChar = 0 ∧
      ¬ triangulatedAnnulusComplex.toPreAbstractSimplicialComplex.IsCombinatorialBall 2 ∧
      ¬ triangulatedAnnulusComplex.IsShellable 2 := by
  have hinj : Function.Injective annulusFacets := by decide
  have hcard : ∀ j : Fin 6, (annulusFacets j).card = 3 := by decide
  have hpure : triangulatedAnnulusComplex.toPreAbstractSimplicialComplex.IsPure 2 := by
    rw [triangulatedAnnulusComplex_toPre]; exact isPure_ofFacets hcard
  have hweakP :
      triangulatedAnnulusComplex.toPreAbstractSimplicialComplex.IsWeakPseudomanifold 2 := by
    refine isWeakPseudomanifold_iff.mpr ⟨hpure, fun ρ hρ ↦ ?_⟩
    rw [triangulatedAnnulusComplex_toPre, encard_incidentFacets_ofFacets hinj hcard]
    have hle : ∀ j : Fin 6, ∀ x ∈ annulusFacets j,
        (Finset.univ.filter fun i : Fin 6 ↦
          (annulusFacets j).erase x ⊆ annulusFacets i).card ≤ 2 := by decide
    by_cases hne : (Finset.univ.filter fun i : Fin 6 ↦ ρ ⊆ annulusFacets i).Nonempty
    · obtain ⟨j, hj⟩ := hne
      have hρj : ρ ⊆ annulusFacets j := (Finset.mem_filter.mp hj).right
      have hρc : ρ.card = 2 := (isRidge_iff.mp hρ).right
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_sdiff_of_subset hρj, hcard j, hρc] :
          (annulusFacets j \ ρ).card = 1)
      have hx_mem : x ∈ annulusFacets j :=
        (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).left
      have hρeq : ρ = (annulusFacets j).erase x := by
        ext y; rw [Finset.mem_erase]
        refine ⟨fun hy ↦ ⟨fun hxy ↦ (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).right
          (hxy ▸ hy), hρj hy⟩, fun ⟨hyx, hyj⟩ ↦ ?_⟩
        by_contra hyρ; exact hyx (Finset.mem_singleton.mp (hx ▸ Finset.mem_sdiff.mpr ⟨hyj, hyρ⟩))
      rw [hρeq]; exact_mod_cast hle j x hx_mem
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact bot_le
  have hconn : ∀ σ₁ σ₂ : {σ : Finset (Fin 6) //
        σ ∈ triangulatedAnnulusComplex.toPreAbstractSimplicialComplex ∧ σ.card = 3},
      Relation.ReflTransGen (fun τ₁ τ₂ ↦ RidgeAdjacent 2 τ₁.val τ₂.val) σ₁ σ₂ := by
    let FType := {σ : Finset (Fin 6) //
      σ ∈ triangulatedAnnulusComplex.toPreAbstractSimplicialComplex ∧ σ.card = 3}
    let R : FType → FType → Prop := fun τ₁ τ₂ ↦ RidgeAdjacent 2 τ₁.val τ₂.val
    let mkF (j : Fin 6) : FType :=
      ⟨annulusFacets j, by
        rw [triangulatedAnnulusComplex_toPre, mem_ofFacets_iff]
        exact ⟨Finset.card_pos.mp (by rw [hcard j]; omega), j, Finset.Subset.rfl⟩, hcard j⟩
    have hadj : ∀ k : Fin 5, R (mkF k.castSucc) (mkF k.succ) := fun k ↦ by
      change RidgeAdjacent 2 (annulusFacets k.castSucc) (annulusFacets k.succ)
      rw [ridgeAdjacent_iff_card_inter]
      exact (by decide : ∀ k : Fin 5, annulusFacets k.castSucc ≠ annulusFacets k.succ ∧
        (annulusFacets k.castSucc ∩ annulusFacets k.succ).card = 2) k
    have hreach : ∀ j : Fin 6, Relation.ReflTransGen R (mkF 0) (mkF j) := by
      intro j; fin_cases j
      · exact .refl
      · exact Relation.ReflTransGen.single (hadj 0)
      · exact (Relation.ReflTransGen.single (hadj 0)).tail (hadj 1)
      · exact ((Relation.ReflTransGen.single (hadj 0)).tail (hadj 1)).tail (hadj 2)
      · exact (((Relation.ReflTransGen.single (hadj 0)).tail (hadj 1)).tail (hadj 2)).tail (hadj 3)
      · exact ((((Relation.ReflTransGen.single (hadj 0)).tail (hadj 1)).tail (hadj 2)).tail
          (hadj 3)).tail (hadj 4)
    have hsymm : ∀ {a b : FType}, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
      intro a b h; induction h with
      | refl => exact .refl
      | @tail c d _ hs ih =>
        exact (Relation.ReflTransGen.single (r := R) (a := d) (b := c) hs.symm).trans ih
    intro σ₁ σ₂
    have hσ₁ : σ₁.val ∈ ofFacets annulusFacets := by
      rw [← triangulatedAnnulusComplex_toPre]; exact σ₁.property.left
    have hσ₂ : σ₂.val ∈ ofFacets annulusFacets := by
      rw [← triangulatedAnnulusComplex_toPre]; exact σ₂.property.left
    obtain ⟨-, j1, hj1⟩ := mem_ofFacets_iff.mp hσ₁
    obtain ⟨-, j2, hj2⟩ := mem_ofFacets_iff.mp hσ₂
    have e1 : σ₁ = mkF j1 :=
      Subtype.ext (Finset.eq_of_subset_of_card_le hj1 (by rw [hcard j1, σ₁.property.right]))
    have e2 : σ₂ = mkF j2 :=
      Subtype.ext (Finset.eq_of_subset_of_card_le hj2 (by rw [hcard j2, σ₂.property.right]))
    rw [e1, e2]; exact (hsymm (hreach j1)).trans (hreach j2)
  have hstrong : triangulatedAnnulusComplex.IsPseudomanifold 2 :=
    (AbstractSimplicialComplex.isPseudomanifold_def _ 2).mpr
      (isPseudomanifold_iff.mpr ⟨hweakP, hconn⟩)
  have hbdryP :
      triangulatedAnnulusComplex.toPreAbstractSimplicialComplex.pseudomanifoldBoundary 2 ≠ ⊥ := by
    intro hbot
    have h01 :
        triangulatedAnnulusComplex.toPreAbstractSimplicialComplex.IsBoundaryRidge 2 {0, 1} := by
      refine isBoundaryRidge_iff.mpr ⟨isRidge_iff.mpr ⟨?_, by decide⟩, ?_⟩
      · rw [triangulatedAnnulusComplex_toPre, mem_ofFacets_iff]
        exact ⟨Finset.insert_nonempty 0 {1}, 0, by decide⟩
      · rw [triangulatedAnnulusComplex_toPre, encard_incidentFacets_ofFacets hinj hcard]
        exact_mod_cast (by decide : (Finset.univ.filter fun j : Fin 6 ↦
          ({0, 1} : Finset (Fin 6)) ⊆ annulusFacets j).card = 1)
    exact (pseudomanifoldBoundary_eq_bot_iff.mp hbot) {0, 1} h01
  have hbdry : triangulatedAnnulusComplex.pseudomanifoldBoundary 2 ≠ ⊥ := by
    rwa [← AbstractSimplicialComplex.pseudomanifoldBoundary_toPreAbstractSimplicialComplex]
  have heuler : triangulatedAnnulusComplex.toPreAbstractSimplicialComplex.eulerChar = 0 := by
    rw [triangulatedAnnulusComplex_toPre, eulerChar_ofFacets_eq_sum]; decide
  have hnotball :
      ¬ triangulatedAnnulusComplex.toPreAbstractSimplicialComplex.IsCombinatorialBall 2 :=
    fun hball ↦ by have := IsCombinatorialBall.eulerChar_eq_one hball; omega
  have hnotshell : ¬ triangulatedAnnulusComplex.IsShellable 2 := fun hshell ↦
    hnotball (IsShellable.isCombinatorialBall_of_isWeakPseudomanifold (by omega)
      ((AbstractSimplicialComplex.isShellable_def _ 2).mp hshell) hweakP hbdryP)
  exact ⟨hstrong, hbdry, heuler, hnotball, hnotshell⟩

end ConcreteModels

end PaperLib.AbstractSimplicialComplex
