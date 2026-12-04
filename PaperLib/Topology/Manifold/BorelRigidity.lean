/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.KasparovAssembly.ClassifyingSpace
public import PaperLib.Topology.Manifold.TopologicalStructureSet
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Basic

import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Topology.Circle.Degree

/-!
# Sharpness Witnesses for Topological Manifold Structure Sets and Asphericity

This module establishes three families of theorems under standard Lean axioms demonstrating the
sharpness of the topological structure-set equivalence relation
(`PaperLib.TopologicalSpace.ManifoldStructure.Rel`) and of the asphericity and compactness
hypotheses in topological Borel rigidity:
1. **Homeomorphism-twist sharpness on `Circle`**: complex inversion
   `PaperLib.TopologicalSpace.circleConjHomeomorph` ($z \mapsto z^{-1}$) is not homotopic to
   `ContinuousMap.id Circle` (`PaperLib.TopologicalSpace.not_homotopic_circleConjHomeomorph_id`,
   proved via loop degree $-1 \ne 1$), yet `(Circle, id)` and `(Circle, z ↦ z⁻¹)` represent the
   same class in `PaperLib.TopologicalSpace.TopologicalStructureSet 1 Circle`
   (`PaperLib.TopologicalSpace.rel_circle_refl_circleConjHomeomorph`).
2. **Non-asphericity sharpness on spheres $S^n$ ($n \ge 2$, in particular $n \ge 5$)**:
   `Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` is a closed topological $n$-manifold
   whose fundamental group is trivial and hence belongs to
   `PaperLib.ClassifyingSpace.InFarrellJonesClass` under standard Lean axioms
   (`PaperLib.TopologicalSpace.inFarrellJonesClass_fundamentalGroup_sphere`), yet fails
   `TauCeti.IsAspherical` because $\pi_n(S^n) \cong \mathbb{Z} \ne 0$
   (`PaperLib.TopologicalSpace.not_isAspherical_sphere`,
   `PaperLib.TopologicalSpace.non_asphericity_sharpness_sphere`).
3. **Non-compactness sharpness on cylinders $M \times \mathbb{R}$**: for every nonempty compact
   space $M$, $M \times \mathbb{R}$ is homotopy equivalent to $M$ yet admits no homeomorphism to
   $M$ (`PaperLib.TopologicalSpace.non_compactness_sharpness_prod_euclideanSpace_one`).

## Main declarations

* `PaperLib.TopologicalSpace.circleConjHomeomorph`,
  `PaperLib.TopologicalSpace.circleConjHomeomorph_apply`,
  `PaperLib.TopologicalSpace.circleConjHomeomorph_symm`,
  `PaperLib.TopologicalSpace.circleConjManifoldStructure`,
  `PaperLib.TopologicalSpace.not_homotopic_circleConjHomeomorph_id`,
  `PaperLib.TopologicalSpace.rel_circle_refl_circleConjHomeomorph`,
  `PaperLib.TopologicalSpace.mk_circleConjManifoldStructure_eq_basepoint`.
* `PaperLib.TopologicalSpace.inFarrellJonesClass_fundamentalGroup_sphere`,
  `PaperLib.TopologicalSpace.not_isAspherical_sphere`,
  `PaperLib.TopologicalSpace.non_asphericity_sharpness_sphere`.
* `PaperLib.TopologicalSpace.prodEuclideanOneHomotopyEquiv`,
  `PaperLib.TopologicalSpace.nonempty_homotopyEquiv_prod_euclideanSpace_one`,
  `PaperLib.TopologicalSpace.isEmpty_homeomorph_prod_euclideanSpace_one`,
  `PaperLib.TopologicalSpace.non_compactness_sharpness_prod_euclideanSpace_one`.

## References

* A. A. Ranicki, *Algebraic L-Theory and Topological Manifolds*, Cambridge Tracts in Mathematics
  **102**, Cambridge University Press, 1992.
* C. T. C. Wall, *Surgery on Compact Manifolds*, 2nd ed., Mathematical Surveys and Monographs
  **69**, AMS, Providence, RI, 1999, `doi:10.1090/surv/069`.
* A. Bartels and W. Lück, *The Borel conjecture for hyperbolic and CAT(0)-groups*, Annals of
  Mathematics **175** (2012), no. 2, 631--689, `doi:10.4007/annals.2012.175.2.5`.

## Tags

topological manifold, structure set, Borel rigidity, sharpness witness, asphericity
-/

public section

open Metric Set Topology PaperLib.ClassifyingSpace

universe u

namespace PaperLib

namespace TopologicalSpace

/-! ### 1. Nontrivial Self-Homeomorphism on `Circle` and Structure-Relation Sharpness -/

local instance instFactFinrankComplexOneAddOne : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

/-- Complex conjugation / inversion homeomorphism `z ↦ z⁻¹` on the unit circle `Circle`. -/
@[expose]
noncomputable def circleConjHomeomorph : Circle ≃ₜ Circle :=
  Homeomorph.inv Circle

/-- Pointwise action of `PaperLib.TopologicalSpace.circleConjHomeomorph`. -/
@[simp]
theorem circleConjHomeomorph_apply (z : Circle) : circleConjHomeomorph z = z⁻¹ := by
  rfl

/-- `PaperLib.TopologicalSpace.circleConjHomeomorph` is an involution. -/
@[simp]
theorem circleConjHomeomorph_symm : circleConjHomeomorph.symm = circleConjHomeomorph := by
  ext z
  rfl

/-- The `1`-dimensional closed manifold structure on `Circle` marked by `circleConjHomeomorph`. -/
@[expose]
noncomputable def circleConjManifoldStructure : ManifoldStructure 1 Circle where
  carrier := Circle
  equiv := circleConjHomeomorph.toHomotopyEquiv

/-- **Non-Homotopy to Identity on `Circle` (under standard Lean axioms)**: the inversion
self-homeomorphism `circleConjHomeomorph : Circle ≃ₜ Circle` is not freely homotopic to
`ContinuousMap.id Circle`, because it reverses the winding degree of `Circle.expLoop` from `+1` to
`-1`. -/
theorem not_homotopic_circleConjHomeomorph_id :
    ¬ (circleConjHomeomorph : C(Circle, Circle)).Homotopic (ContinuousMap.id Circle) := by
  rintro ⟨H⟩
  let F : C(unitInterval × unitInterval, Circle) :=
    H.toContinuousMap.comp
      ⟨fun p ↦ (p.1, Circle.expLoop p.2),
        continuous_fst.prodMk (Circle.expLoop.continuous.comp continuous_snd)⟩
  have hdeg : Circle.degree Circle.expLoop.inv = Circle.degree Circle.expLoop :=
    Circle.degree_eq_of_homotopy Circle.expLoop.inv Circle.expLoop F
      (fun t ↦ H.apply_zero (Circle.expLoop t))
      (fun t ↦ H.apply_one (Circle.expLoop t))
      (fun s ↦ by
        change H (s, Circle.expLoop 0) = H (s, Circle.expLoop 1)
        rw [Circle.expLoop.source, Circle.expLoop.target])
  rw [Circle.degree_inv, Circle.degree_expLoop] at hdeg
  omega

/-- **Structure-Relation Identification on `Circle` (under standard Lean axioms)**: although
`circleConjHomeomorph` is not homotopic to `id`, the closed manifold structures
`ManifoldStructure.refl 1 Circle` and `circleConjManifoldStructure` are related by
`ManifoldStructure.Rel` via `h = circleConjHomeomorph`. -/
theorem rel_circle_refl_circleConjHomeomorph :
    (ManifoldStructure.refl 1 Circle).Rel circleConjManifoldStructure := by
  rw [ManifoldStructure.rel_iff]
  refine ⟨circleConjHomeomorph, ?_⟩
  have heq :
      circleConjManifoldStructure.equiv.toFun.comp (circleConjHomeomorph : C(Circle, Circle)) =
        (ManifoldStructure.refl 1 Circle).equiv.toFun := by
    ext z
    exact congrArg Subtype.val (inv_inv z)
  exact heq ▸ ContinuousMap.Homotopic.refl _

/-- In `TopologicalStructureSet 1 Circle`, `[circleConjManifoldStructure]` coincides with
`TopologicalStructureSet.basepoint 1 Circle` despite `circleConjHomeomorph` not being homotopic to
`id`. -/
theorem mk_circleConjManifoldStructure_eq_basepoint :
    TopologicalStructureSet.mk circleConjManifoldStructure =
      TopologicalStructureSet.basepoint 1 Circle := by
  rw [TopologicalStructureSet.basepoint_def, TopologicalStructureSet.mk_eq_mk_iff]
  exact rel_circle_refl_circleConjHomeomorph.symm

/-! ### 2. Non-Asphericity Sharpness on High-Dimensional Spheres (`n ≥ 2` and `n ≥ 5`) -/

/-- For every `n ≥ 2` and basepoint `x₀`, the fundamental group of the unit `n`-sphere
`Sⁿ ⊆ ℝⁿ⁺¹` is trivial and hence belongs to `PaperLib.ClassifyingSpace.InFarrellJonesClass` under
standard Lean axioms. -/
theorem inFarrellJonesClass_fundamentalGroup_sphere {n : ℕ} (hn : 2 ≤ n)
    (x₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    InFarrellJonesClass
      (FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x₀) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace hn
  exact inFarrellJonesClass_of_finite _

/-- For every `n ≥ 2` and basepoint `x₀`, the unit `n`-sphere `Sⁿ ⊆ ℝⁿ⁺¹` is *not* aspherical
(`¬ TauCeti.IsAspherical`) under standard Lean axioms, because `πₙ(Sⁿ, x₀)` is nontrivial. -/
theorem not_isAspherical_sphere {n : ℕ} (hn : 2 ≤ n)
    (x₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ¬ TauCeti.IsAspherical (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x₀ := by
  intro hasph
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  have hsub : Subsingleton (π_ (k + 2) (sphere (0 : EuclideanSpace ℝ (Fin (k + 3))) 1) x₀) :=
    hasph.subsingleton_homotopyGroup k
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 3))) = k + 3 :=
    finrank_euclideanSpace_fin
  have hnt : Nontrivial (π_ (k + 2) (sphere (0 : EuclideanSpace ℝ (Fin (k + 3))) 1) x₀) :=
    TauCeti.nontrivial_homotopyGroup_sphere hfin x₀
  exact false_of_nontrivial_of_subsingleton
    (π_ (k + 2) (sphere (0 : EuclideanSpace ℝ (Fin (k + 3))) 1) x₀)

/-- **Non-Asphericity Sharpness in High Dimensions (`n ≥ 5`, under standard Lean axioms)**: for
every `n ≥ 5` and `x₀ : Sⁿ`, the unit sphere `Sⁿ ⊆ ℝⁿ⁺¹` is a compact Hausdorff `n`-manifold
whose fundamental group lies in `PaperLib.ClassifyingSpace.InFarrellJonesClass`, yet `Sⁿ` fails
`TauCeti.IsAspherical`. -/
theorem non_asphericity_sharpness_sphere {n : ℕ} (hn : 5 ≤ n)
    (x₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      T2Space (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ∧
      InFarrellJonesClass
        (FundamentalGroup (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x₀) ∧
      ¬ TauCeti.IsAspherical (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x₀ :=
  ⟨inferInstance, inferInstance,
    inFarrellJonesClass_fundamentalGroup_sphere (by omega) x₀,
    not_isAspherical_sphere (by omega) x₀⟩

/-! ### 3. Non-Compactness Sharpness on Products `M × ℝ` -/

/-- Canonical homotopy equivalence `(M × ℝ¹) ≃ₕ M` via projection onto the first factor and the
zero section `x ↦ (x, 0)`. -/
@[expose]
def prodEuclideanOneHomotopyEquiv (M : Type u) [TopologicalSpace M] :
    ContinuousMap.HomotopyEquiv (M × EuclideanSpace ℝ (Fin 1)) M where
  toFun := ContinuousMap.fst
  invFun := ⟨fun x ↦ (x, 0), continuous_id.prodMk continuous_const⟩
  left_inv := ⟨{
    toContinuousMap :=
      ⟨fun p ↦ (p.2.1, (p.1 : ℝ) • p.2.2),
        (continuous_fst.comp continuous_snd).prodMk
          ((continuous_subtype_val.comp continuous_fst).smul
            (continuous_snd.comp continuous_snd))⟩
    map_zero_left := fun x ↦ Prod.ext rfl (zero_smul ℝ x.2)
    map_one_left := fun x ↦ Prod.ext rfl (one_smul ℝ x.2) }⟩
  right_inv := ⟨ContinuousMap.Homotopy.refl (ContinuousMap.id M)⟩

/-- For every topological space `M`, `M × EuclideanSpace ℝ (Fin 1)` is homotopy equivalent to
`M`. -/
theorem nonempty_homotopyEquiv_prod_euclideanSpace_one (M : Type u) [TopologicalSpace M] :
    Nonempty (ContinuousMap.HomotopyEquiv (M × EuclideanSpace ℝ (Fin 1)) M) :=
  ⟨prodEuclideanOneHomotopyEquiv M⟩

/-- For every nonempty compact space `M`, the non-compact cylinder `M × EuclideanSpace ℝ (Fin 1)`
admits no homeomorphism to `M`. -/
theorem isEmpty_homeomorph_prod_euclideanSpace_one (M : Type u) [TopologicalSpace M]
    [CompactSpace M] [Nonempty M] :
    IsEmpty ((M × EuclideanSpace ℝ (Fin 1)) ≃ₜ M) := by
  refine ⟨fun e ↦ ?_⟩
  have hcomp_prod : CompactSpace (M × EuclideanSpace ℝ (Fin 1)) := e.symm.compactSpace
  obtain ⟨m₀⟩ := (inferInstance : Nonempty M)
  have hsurj : Function.Surjective (Prod.snd : M × EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1)) := fun v ↦ ⟨(m₀, v), rfl⟩
  have hcomp_R : CompactSpace (EuclideanSpace ℝ (Fin 1)) :=
    ⟨by rw [← range_eq_univ.mpr hsurj]; exact isCompact_range continuous_snd⟩
  have hne : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ≠ 0 := fun h ↦ by
    have h0 : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) 0 = 0 :=
      congrFun (congrArg WithLp.ofLp h) 0
    simp at h0
  have : Nontrivial (EuclideanSpace ℝ (Fin 1)) := ⟨_, 0, hne⟩
  exact not_compactSpace_iff.mpr inferInstance hcomp_R

/-- **Non-Compactness Sharpness on Cylinders (`M × ℝ¹`, under standard Lean axioms)**: for any
nonempty compact space `M`, the product `M × EuclideanSpace ℝ (Fin 1)` is homotopy equivalent to `M`
yet not homeomorphic to `M`. -/
theorem non_compactness_sharpness_prod_euclideanSpace_one (M : Type u) [TopologicalSpace M]
    [CompactSpace M] [Nonempty M] :
    Nonempty (ContinuousMap.HomotopyEquiv (M × EuclideanSpace ℝ (Fin 1)) M) ∧
      IsEmpty ((M × EuclideanSpace ℝ (Fin 1)) ≃ₜ M) :=
  ⟨nonempty_homotopyEquiv_prod_euclideanSpace_one M,
    isEmpty_homeomorph_prod_euclideanSpace_one M⟩

end TopologicalSpace

end PaperLib
