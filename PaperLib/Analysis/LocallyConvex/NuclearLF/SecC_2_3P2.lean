/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.KoetheSpace
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_3P2.Associativity
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_3P2.Inductive
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_3P2.Injective
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_3P2.Quotient
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_3P2.Series
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_3P2.Universal
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.LocallyConvex.GrothendieckPietsch
import PaperLib.Analysis.LocallyConvex.NuclearKernel

/-!
# Locally Convex Projective, Injective, and Inductive Tensor Products

This umbrella module exports the complete locally convex topological tensor product theory
developed in its six helper submodules, together with concrete finite- and infinite-dimensional
non-vacuity witnesses:

1. **Projective tensor products — universal property, duality, Hausdorffness, completion
   compatibility, and scalar units** (`SecC_2_3P2.Universal`):
   - `LinearMap.continuousBilinearSubmodule`,
     `LinearMap.continuous_uncurry_iff_exists_seminorm_bound`
   - `LocallyConvex.ProjectiveTensor.lift`, `continuous_lift_iff`,
     `continuousLinearMapEquivBilinear`, `strongDualEquivBilinear`, `topology_unique`,
     `hasBasis_nhds_zero_absConvexHull`, `separatingDual`, `t2Space`, `isDenseInducing_toCompl`,
     `injective_toCompl`, `lidCLE`, `ridCLE`
   - `LinearMap.extendContinuousBilinear`, `LocallyConvex.CompletedProjectiveTensor.lift`,
     `continuousLinearMapEquivBilinear`, `strongDualEquivBilinear`, `completionEquiv`,
     `completionEquivLeft`, `completionEquivRight`, `lidCLE`, `ridCLE`
2. **Associativity and commutation with arbitrary products** (`SecC_2_3P2.Associativity`):
   - `Seminorm.projectiveTensor_assoc`, `LocallyConvex.ProjectiveTensor.assocCLE`,
     `LocallyConvex.CompletedProjectiveTensor.assocCLE`
   - `LocallyConvex.ProjectiveTensor.toPiRight`, `injective_toPiRight`, `denseRange_toPiRight`,
     `isInjectiveTopologicalHomomorphism_toPiRight`,
     `LocallyConvex.CompletedProjectiveTensor.piEquivRight`
   - Left-factor counterparts (`toPiLeft`, `piEquivLeft`) and binary product specializations
     (`prodEquivRight`, `prodEquivLeft`)
3. **Metrizability, converse convergence, and Grothendieck's series representation**
   (`SecC_2_3P2.Series`):
   - `LocallyConvex.ProjectiveTensor.firstCountableTopology`,
     `IsFrechetSpace.completedProjectiveTensor_of_firstCountable`
   - `LocallyConvex.CompletedProjectiveTensor.summable_smul_tmul_of_isVonNBounded`,
     `summable_smul_tmul_of_tendsto_zero`
   - `LocallyConvex.CompletedProjectiveTensor.` +
     `exists_hasSum_smul_tmul_tendsto_zero_of_firstCountable`,
     `exists_hasSum_smul_tmul_tendsto_zero`,
     `exists_hasSum_smul_tmul_tendsto_zero_tsum_le_one`
4. **Quotient maps under projective tensor products and completions** (`SecC_2_3P2.Quotient`):
   - `ContinuousLinearMap.isOpenMap_of_isQuotientMap`,
     `isQuotientMap_iff_isOpenMap_and_surjective`, `isQuotientMap_rangeFactorization_iff_isOpenMap`
   - `LocallyConvex.ProjectiveTensor.surjective_map`, `isOpenMap_map`, `isQuotientMap_map`
   - `LocallyConvex.CompletedProjectiveTensor.denseRange_map`,
     `isOpenMap_rangeFactorization_map`, `isQuotientMap_rangeFactorization_map`,
     `surjective_map_of_isQuotientMap_of_firstCountable`,
     `isQuotientMap_map_of_firstCountable`, `isQuotientMap_map_of_pseudoMetrizableSpace`
5. **Injective tensor products, $\pi = \varepsilon$ for nuclear spaces, embedding permanence, and
   dual equicontinuity** (`SecC_2_3P2.Injective`):
   - `LocallyConvex.InjectiveTensor`, `LocallyConvex.CompletedInjectiveTensor`
   - `LocallyConvex.ProjectiveTensor.toInjectiveTensor`, `equivInjectiveTensorOfNuclearLeft`,
     `equivInjectiveTensorOfNuclearRight`
   - `LocallyConvex.CompletedProjectiveTensor.toCompletedInjectiveTensor`,
     `equivCompletedInjectiveTensorOfNuclearLeft`, `equivCompletedInjectiveTensorOfNuclearRight`
   - `LocallyConvex.InjectiveTensor.isInjectiveTopologicalHomomorphism_map`,
     `LocallyConvex.CompletedInjectiveTensor.isInjectiveTopologicalHomomorphism_map`,
     `isClosed_range_map`
   - `LocallyConvex.InjectiveTensor.dualTmul`, `toWeakDual_polar_closedBall_seminorm_eq`,
     `equicontinuous_strongDual_iff_exists_nhds_polar`, `equicontinuous_strongDual_iff`
6. **Separately continuous / hypocontinuous bilinear maps and inductive tensor products**
   (`SecC_2_3P2.Inductive`):
   - `LinearMap.IsSeparatelyContinuous`, `LinearMap.IsHypocontinuous`,
     `isHypocontinuous_of_barrelledSpace`, `continuous_uncurry_of_isFrechetSpace`
   - `LocallyConvex.InductiveTensor`, `LocallyConvex.CompletedInductiveTensor`,
     `topology_eq_finalLocallyConvexTopology`, `t2Space`, `equivProjectiveTensorOfBarrelled`,
     `equivProjectiveTensorOfFrechet`, `equivCompletedProjectiveTensorOfBarrelled`,
     `equivCompletedProjectiveTensorOfFrechet`

## Source correspondence

- Trèves, *Topological Vector Spaces, Distributions and Kernels* (1967), Ch. 43 (Props. 43.3,
  43.5, 43.9) and Def. 49.1;
- Schaefer, *Topological Vector Spaces*, Ch. III, pp. 93–98 and 6.4;
- Grothendieck, *Produits tensoriels topologiques et espaces nucléaires*, Ch. I, §3, No. 1,
  Prop. 13 & Def. 3;
- Jarchow, *Locally Convex Spaces*, §15.4, Theorem 1, p. 332.
-/

public section

open Filter Topology
open scoped TensorProduct

namespace LocallyConvex

/-! ### Concrete finite- and infinite-dimensional witnesses -/

/-- Concrete finite-dimensional witness on `EuclideanSpace ℂ (Fin 2)`: the projective, injective,
and inductive tensor products are nontrivial Hausdorff spaces that coincide topologically, and
tensoring the coordinate projection `EuclideanSpace.proj 0` with itself yields a completed
projective quotient map. -/
theorem tensorProduct_witness_euclideanSpace :
    let E := EuclideanSpace ℂ (Fin 2)
    Nontrivial (ProjectiveTensor ℂ E E) ∧
      T2Space (ProjectiveTensor ℂ E E) ∧
      T2Space (InjectiveTensor ℂ E E) ∧
      T2Space (InductiveTensor ℂ E E) ∧
      Nonempty (ProjectiveTensor ℂ E E ≃L[ℂ] InjectiveTensor ℂ E E) ∧
      Nonempty (InductiveTensor ℂ E E ≃L[ℂ] ProjectiveTensor ℂ E E) ∧
      Topology.IsQuotientMap
        (CompletedProjectiveTensor.map (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2))
          (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2))) := by
  intro E
  have : IsFrechetSpace ℂ E := IsFrechetSpace.of_normed
  have : IsNuclearSpace ℂ E := IsNuclearSpace.of_finiteDimensional
  let e₀ : E := WithLp.toLp 2 ![1, 0]
  have hnt : Nontrivial (ProjectiveTensor ℂ E E) := by
    refine ⟨⟨ProjectiveTensor.tmul ℂ E E e₀ e₀, 0, fun h ↦ ?_⟩⟩
    have hval := congrArg (ProjectiveTensor.toInjectiveTensor (𝕜 := ℂ) (E := E) (F := E)) h
    have heval := congrArg (InjectiveTensor.dualTmul (𝕜 := ℂ) (E := E) (F := E)
      (EuclideanSpace.proj (0 : Fin 2)) (EuclideanSpace.proj (0 : Fin 2))) hval
    simp only [map_zero, ProjectiveTensor.toInjectiveTensor_tmul, InjectiveTensor.dualTmul_tmul]
      at heval
    have hp0 : EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2) e₀ = 1 := rfl
    rw [hp0, mul_one] at heval
    exact one_ne_zero heval
  have hproj_quot : Topology.IsQuotientMap (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)) := by
    rw [ContinuousLinearMap.isQuotientMap_iff_isOpenMap_and_surjective]
    have hsurj : Function.Surjective (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)) := fun c ↦
      ⟨WithLp.toLp 2 ![c, 0], by simp⟩
    exact ⟨(EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).isOpenMap hsurj, hsurj⟩
  refine ⟨hnt, ProjectiveTensor.t2Space, InjectiveTensor.t2Space, InductiveTensor.t2Space,
    ⟨ProjectiveTensor.equivInjectiveTensorOfNuclearLeft⟩,
    ⟨InductiveTensor.equivProjectiveTensorOfFrechet⟩,
    CompletedProjectiveTensor.isQuotientMap_map_of_pseudoMetrizableSpace hproj_quot hproj_quot⟩

/-- Concrete infinite-dimensional nuclear Fréchet witness on the rapidly decreasing Köthe sequence
space `s = KoetheSpace ℂ (lp (fun _ : ℕ ↦ ℂ) 1) rapidlyDecreasingMatrix`:
- `s ⊗̂_π s` is a nontrivial Fréchet space;
- the completed inductive, projective, and injective tensor products coincide topologically
  (`s ⊗̂_ι s ≃L[ℂ] s ⊗̂_π s ≃L[ℂ] s ⊗̂_ε s`);
- every element of `s ⊗̂_π s` admits a Grothendieck series representation `∑' k, c k • (x k ⊗ₜ y k)`
  with `∑' k, ‖c k‖ ≤ 1` and null factor sequences `x k → 0`, `y k → 0`;
- `s ⊗̂_π (ℕ → s)` commutes with the countable product `∀ n : ℕ, s ⊗̂_π s`. -/
theorem tensorProduct_witness_rapidlyDecreasing :
    let L := lp (fun _ : ℕ ↦ ℂ) 1
    let s := KoetheSpace ℂ L rapidlyDecreasingMatrix
    Nontrivial (CompletedProjectiveTensor ℂ s s) ∧
      IsFrechetSpace ℂ (CompletedProjectiveTensor ℂ s s) ∧
      Nonempty (CompletedProjectiveTensor ℂ s s ≃L[ℂ] CompletedInjectiveTensor ℂ s s) ∧
      Nonempty (CompletedInductiveTensor ℂ s s ≃L[ℂ] CompletedProjectiveTensor ℂ s s) ∧
      Nonempty (CompletedProjectiveTensor ℂ s (ℕ → s) ≃L[ℂ]
        (ℕ → CompletedProjectiveTensor ℂ s s)) ∧
      (∀ z : CompletedProjectiveTensor ℂ s s,
        ∃ (c : ℕ → ℂ) (x y : ℕ → s),
          Summable (fun k ↦ ‖c k‖) ∧ ∑' k, ‖c k‖ ≤ 1 ∧
          Tendsto x atTop (𝓝 0) ∧ Tendsto y atTop (𝓝 0) ∧
          HasSum (fun k ↦ c k • CompletedProjectiveTensor.tmul ℂ s s (x k) (y k)) z) := by
  intro L s
  obtain ⟨-, hNuc, hFre, -⟩ := KoetheSpace.isNuclearSpace_rapidlyDecreasing ℂ L
  have : IsNuclearSpace ℂ s := hNuc
  have : IsFrechetSpace ℂ s := hFre
  have hnt : Nontrivial (CompletedProjectiveTensor ℂ s s) := by
    let e₀ : s := KoetheSpace.single ℂ L rapidlyDecreasingMatrix 0
    refine ⟨⟨CompletedProjectiveTensor.tmul ℂ s s e₀ e₀, 0, fun h ↦ ?_⟩⟩
    let ev₀ : StrongDual ℂ s := KoetheSpace.evalCLM ℂ L isKoetheMatrix_rapidlyDecreasingMatrix 0
    let B : s →ₗ[ℂ] s →ₗ[ℂ] ℂ :=
      (LinearMap.mul ℂ ℂ).comp ev₀.toLinearMap |>.compl₂ ev₀.toLinearMap
    have hB : Continuous fun p : s × s ↦ B p.1 p.2 :=
      (ev₀.continuous.comp continuous_fst).mul (ev₀.continuous.comp continuous_snd)
    have hval := congrArg (CompletedProjectiveTensor.lift B hB) h
    simp only [map_zero, CompletedProjectiveTensor.lift_tmul] at hval
    have h1 : B e₀ e₀ = 1 := by
      have hev : ev₀ e₀ = 1 := by
        rw [show ev₀ e₀ = e₀ 0 from KoetheSpace.evalCLM_apply ℂ L
          isKoetheMatrix_rapidlyDecreasingMatrix 0 e₀]
        simp [e₀]
      change ev₀ e₀ * ev₀ e₀ = 1
      rw [hev, mul_one]
    rw [h1] at hval
    exact one_ne_zero hval
  refine ⟨hnt, IsFrechetSpace.completedProjectiveTensor,
    ⟨CompletedProjectiveTensor.equivCompletedInjectiveTensorOfNuclearLeft⟩,
    ⟨CompletedInductiveTensor.equivCompletedProjectiveTensorOfFrechet⟩,
    ⟨CompletedProjectiveTensor.piEquivRight ℂ s (fun _ : ℕ ↦ s)⟩,
    fun z ↦ CompletedProjectiveTensor.exists_hasSum_smul_tmul_tendsto_zero_tsum_le_one z⟩

end LocallyConvex
