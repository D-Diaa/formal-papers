/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_3P1.BilinearForms
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_3P1.InjectiveTensor
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_2_3P1.ProjectiveUniversal

/-!
# Topological Tensor Products: Injective, Bi-Equicontinuous, and Projective Foundations

This module assembles the locally convex topological tensor product foundations:

1. **Continuous and separately continuous bilinear forms, dual Mackey/Montel comparison, and
   bi-equicontinuous convergence** (`SecC_2_3P1.BilinearForms`):
   - `ContinuousBilinForm`, `SepContinuousBilinForm`, and the canonical linear isomorphism
     `tensorEquivWeakDualBilin : (E ⊗[𝕜] F) ≃ₗ[𝕜] ContinuousBilinForm 𝕜 (WeakDual 𝕜 E)
     (WeakDual 𝕜 F)`.
   - `DualMackey`, `DualMackey.equivCompactConvergenceCLE`, `DualMackey.equivStrongDualCLE`,
     `IsSchwartzSpace.montelSpace`, `IsNuclearSpace.montelSpace`.
   - `clmDualMackeyEquivSepBilin` and `clmWeakDualEquivSepBilin`.
   - `BiEquicontBilin` (`B_ε(E'_σ, F'_σ)`) and the isometric seminorm bridge
     `biEquicontPolarSeminorm_tensorToWeakDualBilin_eq_injectiveTensor`.
2. **Locally convex injective tensor products, subspace permanence, product distributivity, and
   Grothendieck nuclear coincidence** (`SecC_2_3P1.InjectiveTensor`):
   - `InjectiveTensor`, `CompletedInjectiveTensor`, Hausdorffness, functoriality, symmetry,
     embedding permanence (`isInjectiveTopologicalHomomorphism_map`), finite product
     distributivity (`InjectiveTensor.piProdCLE`), arbitrary product distributivity on completions
     (`CompletedInjectiveTensor.piProdCLE`), and Grothendieck's $\pi = \varepsilon$ isomorphism for
     nuclear factors (`ProjectiveTensor.equivInjectiveTensorOfNuclear`,
     `CompletedProjectiveTensor.equivCompletedInjectiveTensorOfNuclear`).
3. **Projective tensor product universal property, uniqueness, continuous dual, and
   0-neighborhood basis** (`SecC_2_3P1.ProjectiveUniversal`):
   - `ProjectiveTensor.liftCLM`, `ProjectiveTensor.unique_topology`,
     `ProjectiveTensor.dualEquivContinuousBilin`, `ProjectiveTensor.instT2Space`,
     `ProjectiveTensor.hasBasis_nhds_zero_absConvexHull`, and `CompletedProjectiveTensor.liftCLM`.
4. **Cross-module bridges and witnesses** (this module):
   - `InjectiveTensor.toBiEquicontBilinCLM`,
     `InjectiveTensor.isInjectiveTopologicalHomomorphism_toBiEquicontBilinCLM`, and
     `InjectiveTensor.topology_eq_induced_biEquicontBilin`: identifying `InjectiveTensor 𝕜 E F`
     with the subspace topology induced by the canonical embedding into `BiEquicontBilin 𝕜 E F`.
   - `BiEquicontCLM` (`L_ε(E'_τ, F)`), `biEquicontCLMEquivBiEquicontBilin`, and
     `InjectiveTensor.toBiEquicontCLM`: topological linear isomorphism between `L_ε(E'_τ, F)` and
     `B_ε(E'_σ, F'_σ)`.
   - `ProjectiveTensor.dualEquivContinuousBilinForm` and
     `CompletedProjectiveTensor.dualEquivContinuousBilinForm`: continuous duals identified with
     `ContinuousBilinForm 𝕜 E F`.
   - Concrete witnesses `secC_2_3P1_euclideanSpace_witness` and
     `secC_2_3P1_infinite_product_witness`.

## Main declarations

- `LocallyConvex.InjectiveTensor.toBiEquicontBilinCLM`,
  `LocallyConvex.InjectiveTensor.isInjectiveTopologicalHomomorphism_toBiEquicontBilinCLM`,
  `LocallyConvex.InjectiveTensor.topology_eq_induced_biEquicontBilin`.
- `LocallyConvex.BiEquicontCLM`, `LocallyConvex.BiEquicontCLM.opSeminorm`,
  `LocallyConvex.BiEquicontCLM.opSeminorm_eq_biEquicontSeminorm`,
  `LocallyConvex.biEquicontCLMEquivBiEquicontBilin`,
  `LocallyConvex.InjectiveTensor.toBiEquicontCLM`,
  `LocallyConvex.InjectiveTensor.isInjectiveTopologicalHomomorphism_toBiEquicontCLM`.
- `LocallyConvex.ProjectiveTensor.dualEquivContinuousBilinForm`,
  `LocallyConvex.CompletedProjectiveTensor.dualEquivContinuousBilinForm`.
- `LocallyConvex.secC_2_3P1_euclideanSpace_witness`,
  `LocallyConvex.secC_2_3P1_infinite_product_witness`.

## Source correspondence

- Locally convex topological tensor products (`ε`-topology, bi-equicontinuous convergence,
  subspace embedding permanence, product distributivity, `π`-topology universal property,
  uniqueness, continuous dual, and absolutely convex hull 0-neighborhood basis).
-/

@[expose] public section

open Filter Set Topology UniformSpace
open scoped ComplexOrder NNReal Pointwise TensorProduct

namespace LocallyConvex

/-! ### Canonical embedding `E ⊗_ε F ↪ B_ε(E'_σ, F'_σ)` -/

section InjectiveEmbeddingIntoBiEquicont

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [TopologicalSpace E] [PolynormableSpace 𝕜 E] [T2Space E]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
  [TopologicalSpace F] [PolynormableSpace 𝕜 F] [T2Space F]

variable (𝕜 E F) in
/-- The canonical continuous linear map `InjectiveTensor 𝕜 E F →L[𝕜] BiEquicontBilin 𝕜 E F`
sending `x ⊗ₜ y` to `(φE, φF) ↦ φE x * φF y`. -/
noncomputable def InjectiveTensor.toBiEquicontBilinCLM :
    InjectiveTensor 𝕜 E F →L[𝕜] BiEquicontBilin 𝕜 E F where
  toLinearMap :=
    (BiEquicontBilin.equiv 𝕜 E F).symm.toLinearMap.comp
      ((ContinuousBilinForm.toSepContinuous (𝕜 := 𝕜) (E₁ := WeakDual 𝕜 E)
          (E₂ := WeakDual 𝕜 F)).comp
        ((tensorToWeakDualBilin 𝕜 E F).comp (InjectiveTensor.equiv 𝕜 E F).toLinearMap))
  cont := by
    refine WithSeminorms.continuous_of_isBounded
      (InjectiveTensor.withSeminorms (𝕜 := 𝕜) (E := E) (F := F))
      (BiEquicontBilin.withSeminorms_polar (𝕜 := 𝕜) (E := E) (F := F)) _ fun ⟨p, q⟩ ↦ ?_
    refine ⟨{(p, q)}, 1, fun u ↦ ?_⟩
    rw [Finset.sup_singleton, one_smul]
    change biEquicontPolarSeminorm p.2 q.2
        (tensorToWeakDualBilin 𝕜 E F u.toTensorProduct).toSepContinuous ≤
      (p.1.injectiveTensor q.1) u.toTensorProduct
    exact (biEquicontPolarSeminorm_tensorToWeakDualBilin_eq_injectiveTensor
      p.2 q.2 u.toTensorProduct).le

@[simp]
theorem InjectiveTensor.toBiEquicontBilinCLM_apply (u : InjectiveTensor 𝕜 E F) :
    (InjectiveTensor.toBiEquicontBilinCLM 𝕜 E F u).toSepBilin =
      (tensorToWeakDualBilin 𝕜 E F u.toTensorProduct).toSepContinuous := rfl

/-- Evaluation of `InjectiveTensor.toBiEquicontBilinCLM` on a pure tensor. -/
theorem InjectiveTensor.toBiEquicontBilinCLM_tmul (x : E) (y : F)
    (φE : WeakDual 𝕜 E) (φF : WeakDual 𝕜 F) :
    (InjectiveTensor.toBiEquicontBilinCLM 𝕜 E F (InjectiveTensor.tmul 𝕜 E F x y)).toSepBilin
      φE φF = φE x * φF y := by
  rw [InjectiveTensor.toBiEquicontBilinCLM_apply]
  change (tensorToWeakDualBilin 𝕜 E F (x ⊗ₜ[𝕜] y)) φE φF = φE x * φF y
  exact tensorToWeakDualBilin_tmul x y φE φF

variable (𝕜 E F) in
/-- The canonical map `InjectiveTensor 𝕜 E F →L[𝕜] BiEquicontBilin 𝕜 E F` is an injective
topological homomorphism (topological embedding). -/
theorem InjectiveTensor.isInjectiveTopologicalHomomorphism_toBiEquicontBilinCLM :
    LinearMap.IsInjectiveTopologicalHomomorphism
      (InjectiveTensor.toBiEquicontBilinCLM 𝕜 E F).toLinearMap := by
  have _ : SeparatingDual 𝕜 E := separatingDual_of_polynormable_t2
  have _ : SeparatingDual 𝕜 F := separatingDual_of_polynormable_t2
  have hcomp : (BiEquicontBilin.polarSeminormFamily 𝕜 E F).comp
      (InjectiveTensor.toBiEquicontBilinCLM 𝕜 E F).toLinearMap =
      InjectiveTensor.seminormFamily 𝕜 E F := by
    funext ⟨p, q⟩
    ext u
    exact biEquicontPolarSeminorm_tensorToWeakDualBilin_eq_injectiveTensor
      p.2 q.2 u.toTensorProduct
  have hind : IsInducing (InjectiveTensor.toBiEquicontBilinCLM 𝕜 E F).toLinearMap := by
    rw [LinearMap.isInducing_iff_withSeminorms_comp
      (BiEquicontBilin.withSeminorms_polar (𝕜 := 𝕜) (E := E) (F := F)), hcomp]
    exact InjectiveTensor.withSeminorms
  have hinj : Function.Injective (InjectiveTensor.toBiEquicontBilinCLM 𝕜 E F) := fun u v huv ↦ by
    apply InjectiveTensor.ext
    have h1 : (tensorToWeakDualBilin 𝕜 E F u.toTensorProduct).toSepContinuous =
        (tensorToWeakDualBilin 𝕜 E F v.toTensorProduct).toSepContinuous := by
      simpa only [InjectiveTensor.toBiEquicontBilinCLM_apply] using
        congrArg BiEquicontBilin.toSepBilin huv
    exact tensorToWeakDualBilin_injective (ContinuousBilinForm.toSepContinuous_injective h1)
  exact ⟨(InjectiveTensor.toBiEquicontBilinCLM 𝕜 E F).continuous, hind, hinj⟩

variable (𝕜 E F) in
/-- The topology on `InjectiveTensor 𝕜 E F` coincides with the subspace topology pulled back from
the bi-equicontinuous convergence topology `BiEquicontBilin 𝕜 E F`. -/
theorem InjectiveTensor.topology_eq_induced_biEquicontBilin :
    (InjectiveTensor.instTopologicalSpace (𝕜 := 𝕜) (E := E) (F := F)) =
      TopologicalSpace.induced (InjectiveTensor.toBiEquicontBilinCLM 𝕜 E F)
        (BiEquicontBilin.instTopologicalSpace (𝕜 := 𝕜) (E := E) (F := F)) :=
  (InjectiveTensor.isInjectiveTopologicalHomomorphism_toBiEquicontBilinCLM
    𝕜 E F).2.isInducing.eq_induced

end InjectiveEmbeddingIntoBiEquicont

/-! ### Bi-equicontinuous operator topology `L_ε(E'_τ, F)` and isomorphism with `B_ε(E'_σ, F'_σ)` -/

section BiEquicontCLMAlgebra

variable (𝕜 E F : Type*) [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Type synonym for `DualMackey 𝕜 E →L[𝕜] F` equipped with the topology `L_ε(E'_τ, F)` of
uniform convergence on equicontinuous subsets of `E'`. -/
structure BiEquicontCLM where
  /-- The underlying continuous linear map `DualMackey 𝕜 E →L[𝕜] F`. -/
  toCLM : DualMackey 𝕜 E →L[𝕜] F

namespace BiEquicontCLM

/-- Forget the bi-equicontinuous operator topology wrapper. -/
def toEquiv : BiEquicontCLM 𝕜 E F ≃ (DualMackey 𝕜 E →L[𝕜] F) :=
  ⟨toCLM, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive commutative group structure on `BiEquicontCLM 𝕜 E F`. -/
noncomputable instance instAddCommGroup [IsTopologicalAddGroup F] :
    AddCommGroup (BiEquicontCLM 𝕜 E F) :=
  (toEquiv 𝕜 E F).addCommGroup

/-- Additive equivalence forgetting the `BiEquicontCLM` wrapper. -/
noncomputable def toAddEquiv [IsTopologicalAddGroup F] :
    BiEquicontCLM 𝕜 E F ≃+ (DualMackey 𝕜 E →L[𝕜] F) :=
  { toEquiv 𝕜 E F with map_add' := fun _ _ ↦ rfl }

/-- `𝕜`-module structure on `BiEquicontCLM 𝕜 E F`. -/
noncomputable instance instModule [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F] :
    Module 𝕜 (BiEquicontCLM 𝕜 E F) :=
  (toAddEquiv 𝕜 E F).module 𝕜

/-- Linear equivalence forgetting the topology on `BiEquicontCLM 𝕜 E F`. -/
noncomputable def equiv [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F] :
    BiEquicontCLM 𝕜 E F ≃ₗ[𝕜] (DualMackey 𝕜 E →L[𝕜] F) :=
  { toAddEquiv 𝕜 E F with map_smul' := fun _ _ ↦ rfl }

/-- `ℝ`-module structure on `BiEquicontCLM 𝕜 E F`. -/
noncomputable instance instModuleReal [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F] :
    Module ℝ (BiEquicontCLM 𝕜 E F) :=
  Module.compHom (BiEquicontCLM 𝕜 E F) (algebraMap ℝ 𝕜)

/-- Scalar tower `ℝ → 𝕜 → BiEquicontCLM 𝕜 E F`. -/
noncomputable instance instIsScalarTowerReal [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F] :
    IsScalarTower ℝ 𝕜 (BiEquicontCLM 𝕜 E F) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

variable {𝕜 E F}

/-- Two elements of `BiEquicontCLM 𝕜 E F` are equal when their underlying operators coincide. -/
@[ext]
theorem ext {f₁ f₂ : BiEquicontCLM 𝕜 E F} (h : f₁.toCLM = f₂.toCLM) : f₁ = f₂ :=
  (toEquiv 𝕜 E F).injective h

@[simp]
theorem equiv_apply [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F]
    (f : BiEquicontCLM 𝕜 E F) : equiv 𝕜 E F f = f.toCLM := rfl

@[simp]
theorem equiv_symm_apply [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F]
    (f : DualMackey 𝕜 E →L[𝕜] F) : (equiv 𝕜 E F).symm f = ⟨f⟩ := rfl

end BiEquicontCLM

end BiEquicontCLMAlgebra

section BiEquicontCLMTopology

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
  [TopologicalSpace E] [PolynormableSpace 𝕜 E] [T2Space E]
  [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
  [TopologicalSpace F] [PolynormableSpace 𝕜 F] [T2Space F]

namespace BiEquicontCLM

private lemma bddAbove_opImage {A : Set (WeakDual 𝕜 E)} (hA : IsDualEquicontinuous 𝕜 E A)
    {q : Seminorm 𝕜 F} (hq : Continuous q) (f : DualMackey 𝕜 E →L[𝕜] F) :
    BddAbove ((fun φ : WeakDual 𝕜 E ↦
      q (f (toMackeySpace (topDualPairing 𝕜 E) φ.toStrongDual))) '' A) := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 F
  have := PolynormableSpace.continuousSMul 𝕜 F
  let B := clmDualMackeyEquivSepBilin 𝕜 E F f
  let M := biEquicontSeminorm hA (isDualEquicontinuous_polar_seminorm hq) B
  refine ⟨M, ?_⟩
  rintro _ ⟨φ, hφA, rfl⟩
  obtain ⟨ψ, hψ_le, hψ_eq⟩ := exists_weakDual_le_seminorm_norm_eq hq
    (f (toMackeySpace (topDualPairing 𝕜 E) φ.toStrongDual))
  change q (f (toMackeySpace (topDualPairing 𝕜 E) φ.toStrongDual)) ≤ M
  rw [← hψ_eq]
  exact norm_apply_le_biEquicontSeminorm hA (isDualEquicontinuous_polar_seminorm hq) B hφA hψ_le

/-- The operator-convergence seminorm `f ↦ sup {q (f φ) | φ ∈ A}` on `DualMackey 𝕜 E →L[𝕜] F` for
an equicontinuous subset `A ⊆ WeakDual 𝕜 E` and a continuous seminorm `q` on `F`. -/
noncomputable def opSeminorm [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F]
    {A : Set (WeakDual 𝕜 E)} (hA : IsDualEquicontinuous 𝕜 E A)
    {q : Seminorm 𝕜 F} (hq : Continuous q) : Seminorm 𝕜 (DualMackey 𝕜 E →L[𝕜] F) :=
  Seminorm.ofSMulLE
    (fun f ↦ sSup ((fun φ : WeakDual 𝕜 E ↦
      q (f (toMackeySpace (topDualPairing 𝕜 E) φ.toStrongDual))) '' A))
    (by
      by_cases hne : A.Nonempty
      · refine le_antisymm (csSup_le (hne.image _) ?_) ?_
        · rintro _ ⟨φ, -, rfl⟩; simp
        · obtain ⟨φ, hφ⟩ := hne
          exact (le_csSup (bddAbove_opImage hA hq 0) ⟨φ, hφ, rfl⟩).trans_eq' (by simp)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty])
    (fun f₁ f₂ ↦ by
      by_cases hne : A.Nonempty
      · refine csSup_le (hne.image _) ?_
        rintro _ ⟨φ, hφ, rfl⟩
        have h1 : q (f₁ (toMackeySpace (topDualPairing 𝕜 E) φ.toStrongDual)) ≤
            sSup ((fun φ : WeakDual 𝕜 E ↦
              q (f₁ (toMackeySpace (topDualPairing 𝕜 E) φ.toStrongDual))) '' A) :=
          le_csSup (bddAbove_opImage hA hq f₁) ⟨φ, hφ, rfl⟩
        have h2 : q (f₂ (toMackeySpace (topDualPairing 𝕜 E) φ.toStrongDual)) ≤
            sSup ((fun φ : WeakDual 𝕜 E ↦
              q (f₂ (toMackeySpace (topDualPairing 𝕜 E) φ.toStrongDual))) '' A) :=
          le_csSup (bddAbove_opImage hA hq f₂) ⟨φ, hφ, rfl⟩
        exact (map_add_le_add q _ _).trans (add_le_add h1 h2)
      · simp [Set.not_nonempty_iff_eq_empty.mp hne])
    (fun c f ↦ by
      by_cases hne : A.Nonempty
      · refine csSup_le (hne.image _) ?_
        rintro _ ⟨φ, hφ, rfl⟩
        change q (c • f (toMackeySpace (topDualPairing 𝕜 E) φ.toStrongDual)) ≤ _
        rw [map_smul_eq_mul]
        exact mul_le_mul_of_nonneg_left
          (le_csSup (bddAbove_opImage hA hq f) ⟨φ, hφ, rfl⟩) (norm_nonneg c)
      · simp [Set.not_nonempty_iff_eq_empty.mp hne])

/-- `opSeminorm hA hq f` coincides with the bi-equicontinuous seminorm of the corresponding
separately continuous bilinear form over `A × {ψ | ∀ y, ‖ψ y‖ ≤ q y}`. -/
theorem opSeminorm_eq_biEquicontSeminorm [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F]
    {A : Set (WeakDual 𝕜 E)} (hA : IsDualEquicontinuous 𝕜 E A)
    {q : Seminorm 𝕜 F} (hq : Continuous q) (f : DualMackey 𝕜 E →L[𝕜] F) :
    opSeminorm hA hq f =
      biEquicontSeminorm hA (isDualEquicontinuous_polar_seminorm hq)
        (clmDualMackeyEquivSepBilin 𝕜 E F f) := by
  let B := clmDualMackeyEquivSepBilin 𝕜 E F f
  let C := {ψ : WeakDual 𝕜 F | ∀ y : F, ‖ψ y‖ ≤ q y}
  have hC : IsDualEquicontinuous 𝕜 F C := isDualEquicontinuous_polar_seminorm hq
  refine le_antisymm ?_ ?_
  · by_cases hne : A.Nonempty
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨φ, hφA, rfl⟩
      obtain ⟨ψ, hψC, hψ_eq⟩ := exists_weakDual_le_seminorm_norm_eq hq
        (f (toMackeySpace (topDualPairing 𝕜 E) φ.toStrongDual))
      change q (f (toMackeySpace (topDualPairing 𝕜 E) φ.toStrongDual)) ≤ _
      rw [← hψ_eq]
      exact norm_apply_le_biEquicontSeminorm hA hC B hφA hψC
    · have himg : ((fun φ : WeakDual 𝕜 E ↦
          q (f (toMackeySpace (topDualPairing 𝕜 E) φ.toStrongDual))) '' A) = ∅ := by
        rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty]
      change sSup ((fun φ : WeakDual 𝕜 E ↦
        q (f (toMackeySpace (topDualPairing 𝕜 E) φ.toStrongDual))) '' A) ≤ _
      rw [himg, Real.sSup_empty]
      exact apply_nonneg _ B
  · rw [biEquicontSeminorm_le_iff hA hC (apply_nonneg (opSeminorm hA hq) f)]
    intro φ hφA ψ hψC
    have h1 : ‖B φ ψ‖ ≤ q (f (toMackeySpace (topDualPairing 𝕜 E) φ.toStrongDual)) := hψC _
    exact h1.trans (le_csSup (bddAbove_opImage hA hq f) ⟨φ, hφA, rfl⟩)

variable (𝕜 E F) in
/-- Family of uniform-convergence-on-equicontinuous-sets seminorms on `BiEquicontCLM 𝕜 E F`. -/
noncomputable def seminormFamily [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F] :
    SeminormFamily 𝕜 (BiEquicontCLM 𝕜 E F)
      ({A : Set (WeakDual 𝕜 E) // IsDualEquicontinuous 𝕜 E A} ×
        {q : Seminorm 𝕜 F // Continuous q}) :=
  fun Aq ↦ (opSeminorm Aq.1.2 Aq.2.2).comp (equiv 𝕜 E F).toLinearMap

@[simp]
theorem seminormFamily_apply [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F]
    (Aq : {A : Set (WeakDual 𝕜 E) // IsDualEquicontinuous 𝕜 E A} ×
      {q : Seminorm 𝕜 F // Continuous q}) (f : BiEquicontCLM 𝕜 E F) :
    seminormFamily 𝕜 E F Aq f = opSeminorm Aq.1.2 Aq.2.2 f.toCLM := rfl

/-- The topology `L_ε(E'_τ, F)` of uniform convergence on equicontinuous subsets of `E'`. -/
noncomputable instance instTopologicalSpace [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F] :
    TopologicalSpace (BiEquicontCLM 𝕜 E F) :=
  (seminormFamily 𝕜 E F).moduleFilterBasis.topology

/-- `BiEquicontCLM 𝕜 E F` carries the `WithSeminorms` topology of `seminormFamily 𝕜 E F`. -/
theorem withSeminorms [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F] :
    WithSeminorms (seminormFamily 𝕜 E F) := ⟨rfl⟩

/-- `BiEquicontCLM 𝕜 E F` is a topological additive group. -/
noncomputable instance instIsTopologicalAddGroup [IsTopologicalAddGroup F]
    [ContinuousConstSMul 𝕜 F] : IsTopologicalAddGroup (BiEquicontCLM 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).isTopologicalAddGroup

/-- Scalar multiplication by `𝕜` is continuous on `BiEquicontCLM 𝕜 E F`. -/
noncomputable instance instContinuousSMul [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F] :
    ContinuousSMul 𝕜 (BiEquicontCLM 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).continuousSMul

/-- `BiEquicontCLM 𝕜 E F` is polynormable over `𝕜`. -/
noncomputable instance instPolynormableSpace [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F] :
    PolynormableSpace 𝕜 (BiEquicontCLM 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).toPolynormableSpace

/-- `BiEquicontCLM 𝕜 E F` is locally convex over `ℝ`. -/
noncomputable instance instLocallyConvexSpace [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F] :
    LocallyConvexSpace ℝ (BiEquicontCLM 𝕜 E F) :=
  (withSeminorms (𝕜 := 𝕜) (E := E) (F := F)).toLocallyConvexSpace

end BiEquicontCLM

variable (𝕜 E F) in
/-- **Topological isomorphism `L_ε(E'_τ, F) ≃L[𝕜] B_ε(E'_σ, F'_σ)`** (Trèves, Prop. 42.2):
the canonical linear equivalence `clmDualMackeyEquivSepBilin` is a topological linear isomorphism
between `BiEquicontCLM 𝕜 E F` and `BiEquicontBilin 𝕜 E F`. -/
noncomputable def biEquicontCLMEquivBiEquicontBilin
    [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F] :
    BiEquicontCLM 𝕜 E F ≃L[𝕜] BiEquicontBilin 𝕜 E F :=
  let eLin : BiEquicontCLM 𝕜 E F ≃ₗ[𝕜] BiEquicontBilin 𝕜 E F :=
    (BiEquicontCLM.equiv 𝕜 E F).trans
      ((clmDualMackeyEquivSepBilin 𝕜 E F).trans (BiEquicontBilin.equiv 𝕜 E F).symm)
  { eLin with
    continuous_toFun := by
      refine WithSeminorms.continuous_of_isBounded
        (BiEquicontCLM.withSeminorms (𝕜 := 𝕜) (E := E) (F := F))
        (BiEquicontBilin.withSeminorms_polar (𝕜 := 𝕜) (E := E) (F := F))
        eLin.toLinearMap fun ⟨p, q⟩ ↦ ?_
      refine ⟨{(⟨_, isDualEquicontinuous_polar_seminorm p.2⟩, q)}, 1, fun f ↦ ?_⟩
      rw [Finset.sup_singleton, one_smul]
      change biEquicontPolarSeminorm p.2 q.2 (clmDualMackeyEquivSepBilin 𝕜 E F f.toCLM) ≤
        BiEquicontCLM.opSeminorm (isDualEquicontinuous_polar_seminorm p.2) q.2 f.toCLM
      rw [BiEquicontCLM.opSeminorm_eq_biEquicontSeminorm]; exact le_rfl
    continuous_invFun := by
      refine WithSeminorms.continuous_of_isBounded
        (BiEquicontBilin.withSeminorms (𝕜 := 𝕜) (E := E) (F := F))
        (BiEquicontCLM.withSeminorms (𝕜 := 𝕜) (E := E) (F := F))
        eLin.symm.toLinearMap fun ⟨A, q⟩ ↦ ?_
      refine ⟨{(A, ⟨_, isDualEquicontinuous_polar_seminorm q.2⟩)}, 1, fun B ↦ ?_⟩
      rw [Finset.sup_singleton, one_smul]
      change BiEquicontCLM.opSeminorm A.2 q.2
          ((clmDualMackeyEquivSepBilin 𝕜 E F).symm B.toSepBilin) ≤
        biEquicontSeminorm A.2 (isDualEquicontinuous_polar_seminorm q.2) B.toSepBilin
      rw [BiEquicontCLM.opSeminorm_eq_biEquicontSeminorm, LinearEquiv.apply_symm_apply] }

@[simp]
theorem biEquicontCLMEquivBiEquicontBilin_apply [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F]
    (f : BiEquicontCLM 𝕜 E F) (φ : WeakDual 𝕜 E) (ψ : WeakDual 𝕜 F) :
    (biEquicontCLMEquivBiEquicontBilin 𝕜 E F f).toSepBilin φ ψ =
      ψ (f.toCLM (toMackeySpace (topDualPairing 𝕜 E) φ.toStrongDual)) := rfl

/-- `BiEquicontCLM 𝕜 E F` is Hausdorff (`T2Space`). -/
noncomputable instance BiEquicontCLM.instT2Space [IsTopologicalAddGroup F]
    [ContinuousConstSMul 𝕜 F] : T2Space (BiEquicontCLM 𝕜 E F) :=
  (biEquicontCLMEquivBiEquicontBilin 𝕜 E F).toHomeomorph.isEmbedding.t2Space

variable (𝕜 E F) in
/-- Canonical continuous linear embedding `InjectiveTensor 𝕜 E F →L[𝕜] BiEquicontCLM 𝕜 E F`
realizing `E ⊗_ε F` inside `L_ε(E'_τ, F)`. -/
noncomputable def InjectiveTensor.toBiEquicontCLM [IsTopologicalAddGroup F]
    [ContinuousConstSMul 𝕜 F] :
    InjectiveTensor 𝕜 E F →L[𝕜] BiEquicontCLM 𝕜 E F :=
  (biEquicontCLMEquivBiEquicontBilin 𝕜 E F).symm.toContinuousLinearMap.comp
    (InjectiveTensor.toBiEquicontBilinCLM 𝕜 E F)

variable (𝕜 E F) in
/-- The canonical map `InjectiveTensor 𝕜 E F →L[𝕜] BiEquicontCLM 𝕜 E F` is an injective
topological homomorphism (topological embedding). -/
theorem InjectiveTensor.isInjectiveTopologicalHomomorphism_toBiEquicontCLM
    [IsTopologicalAddGroup F] [ContinuousConstSMul 𝕜 F] :
    LinearMap.IsInjectiveTopologicalHomomorphism
      (InjectiveTensor.toBiEquicontCLM 𝕜 E F).toLinearMap := by
  have h1 := InjectiveTensor.isInjectiveTopologicalHomomorphism_toBiEquicontBilinCLM 𝕜 E F
  have h2 : LinearMap.IsInjectiveTopologicalHomomorphism
      (biEquicontCLMEquivBiEquicontBilin 𝕜 E F).symm.toContinuousLinearMap.toLinearMap :=
    ⟨(biEquicontCLMEquivBiEquicontBilin 𝕜 E F).symm.continuous,
      (biEquicontCLMEquivBiEquicontBilin 𝕜 E F).symm.toHomeomorph.isEmbedding⟩
  exact h2.comp h1

end BiEquicontCLMTopology

/-! ### Continuous duals of `ProjectiveTensor` and `CompletedProjectiveTensor` -/

section ProjectiveDualBridge

variable (𝕜 E F : Type*) [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [PolynormableSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [PolynormableSpace 𝕜 F]

/-- Linear equivalence identifying `StrongDual 𝕜 (ProjectiveTensor 𝕜 E F)` with
`ContinuousBilinForm 𝕜 E F`. -/
noncomputable def ProjectiveTensor.dualEquivContinuousBilinForm :
    StrongDual 𝕜 (ProjectiveTensor 𝕜 E F) ≃ₗ[𝕜] ContinuousBilinForm 𝕜 E F :=
  (ProjectiveTensor.dualEquivContinuousBilin 𝕜 E F).trans
    { toFun := fun B ↦ ⟨B.1, B.2⟩
      invFun := fun B ↦ ⟨B.toBilin, B.continuous⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp]
theorem ProjectiveTensor.dualEquivContinuousBilinForm_apply
    (φ : StrongDual 𝕜 (ProjectiveTensor 𝕜 E F)) (x : E) (y : F) :
    ProjectiveTensor.dualEquivContinuousBilinForm 𝕜 E F φ x y =
      φ (ProjectiveTensor.tmul 𝕜 E F x y) := rfl

/-- Linear equivalence identifying `StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 E F)` with
`ContinuousBilinForm 𝕜 E F` when `𝕜` is complete. -/
noncomputable def CompletedProjectiveTensor.dualEquivContinuousBilinForm [CompleteSpace 𝕜] :
    StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 E F) ≃ₗ[𝕜] ContinuousBilinForm 𝕜 E F :=
  (CompletedProjectiveTensor.dualEquivContinuousBilin 𝕜 E F).trans
    { toFun := fun B ↦ ⟨B.1, B.2⟩
      invFun := fun B ↦ ⟨B.toBilin, B.continuous⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

@[simp]
theorem CompletedProjectiveTensor.dualEquivContinuousBilinForm_apply [CompleteSpace 𝕜]
    (φ : StrongDual 𝕜 (CompletedProjectiveTensor 𝕜 E F)) (x : E) (y : F) :
    CompletedProjectiveTensor.dualEquivContinuousBilinForm 𝕜 E F φ x y =
      φ (CompletedProjectiveTensor.tmul 𝕜 E F x y) := rfl

end ProjectiveDualBridge

/-! ### Concrete intended-domain non-vacuity witnesses -/

section Witnesses

/-- Joint non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`: nuclearity, Montel property,
Hausdorffness and nontriviality of `InjectiveTensor`, topological embedding into
`BiEquicontBilin`, and coincidence with `ProjectiveTensor`. -/
theorem secC_2_3P1_euclideanSpace_witness :
    let E := EuclideanSpace ℂ (Fin 2)
    IsNuclearSpace ℂ E ∧ MontelSpace ℂ E ∧
      T2Space (InjectiveTensor ℂ E E) ∧ Nontrivial (InjectiveTensor ℂ E E) ∧
      LinearMap.IsInjectiveTopologicalHomomorphism
        (InjectiveTensor.toBiEquicontBilinCLM ℂ E E).toLinearMap ∧
      Nonempty (ProjectiveTensor ℂ E E ≃L[ℂ] InjectiveTensor ℂ E E) := by
  intro E
  have hNuc : IsNuclearSpace ℂ E := (isNuclearSpace_euclideanSpace_fin_two ℂ).2
  have hMontel : MontelSpace ℂ E := IsNuclearSpace.montelSpace
  have hT2 : T2Space (InjectiveTensor ℂ E E) := inferInstance
  have hNontriv : Nontrivial (InjectiveTensor ℂ E E) := by
    let e₀ : E := EuclideanSpace.single 0 (1 : ℂ)
    have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0
    refine ⟨InjectiveTensor.tmul ℂ E E e₀ e₀, 0, fun h0 ↦ ?_⟩
    have hval := congrArg (InjectiveTensor.seminorm (normSeminorm ℂ E) (normSeminorm ℂ E)) h0
    simp only [InjectiveTensor.seminorm_apply, InjectiveTensor.tmul_apply,
      Seminorm.injectiveTensor_tmul, coe_normSeminorm, he₀, mul_one, map_zero] at hval
    exact one_ne_zero hval
  exact ⟨hNuc, hMontel, hT2, hNontriv,
    InjectiveTensor.isInjectiveTopologicalHomomorphism_toBiEquicontBilinCLM ℂ E E,
    ⟨ProjectiveTensor.equivInjectiveTensorOfNuclear ℂ E E⟩⟩

/-- Infinite-product non-vacuity witness for arbitrary product distributivity of
`CompletedInjectiveTensor` on `ℕ → EuclideanSpace ℂ (Fin 2)`. -/
theorem secC_2_3P1_infinite_product_witness :
    let E : ℕ → Type := fun _ ↦ EuclideanSpace ℂ (Fin 2)
    Nontrivial (CompletedInjectiveTensor ℂ (∀ n : ℕ, E n) (∀ m : ℕ, E m)) ∧
      ∃ e : CompletedInjectiveTensor ℂ (∀ n : ℕ, E n) (∀ m : ℕ, E m) ≃L[ℂ]
        ∀ nm : ℕ × ℕ, CompletedInjectiveTensor ℂ (E nm.1) (E nm.2),
        ∀ (x : ∀ n : ℕ, E n) (y : ∀ m : ℕ, E m) (nm : ℕ × ℕ),
          e (CompletedInjectiveTensor.tmul ℂ (∀ n, E n) (∀ m, E m) x y) nm =
            CompletedInjectiveTensor.tmul ℂ (E nm.1) (E nm.2) (x nm.1) (y nm.2) := by
  intro E
  let e := CompletedInjectiveTensor.piProdCLE ℂ E E
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0
  let x : ∀ n : ℕ, E n := fun _ ↦ e₀
  have hNontriv : Nontrivial (CompletedInjectiveTensor ℂ (∀ n : ℕ, E n) (∀ m : ℕ, E m)) := by
    refine ⟨CompletedInjectiveTensor.tmul ℂ (∀ n, E n) (∀ m, E m) x x, 0, fun h0 ↦ ?_⟩
    have h1 := congrArg (fun u ↦ e u (0, 1)) h0
    rw [CompletedInjectiveTensor.piProdCLE_tmul, map_zero, Pi.zero_apply] at h1
    have hcont : Continuous (normSeminorm ℂ (EuclideanSpace ℂ (Fin 2))) := continuous_norm
    have hval := congrArg (CompletedInjectiveTensor.seminorm hcont hcont) h1
    rw [CompletedInjectiveTensor.seminorm_tmul, map_zero] at hval
    simp [x, he₀] at hval
  exact ⟨hNontriv, e, fun x y nm ↦ CompletedInjectiveTensor.piProdCLE_tmul ℂ E E x y nm⟩

end Witnesses

end LocallyConvex
