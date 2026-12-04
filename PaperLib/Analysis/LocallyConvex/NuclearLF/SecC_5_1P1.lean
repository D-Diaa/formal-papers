/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P1.BoundedContinuous
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P1.CompactOpenSeminorms
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P1.CompactSupport
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P1.StrictInductiveLimit
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P1.WeakCompletion
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P1.WeakDifferentiability

/-!
# Vector-Valued Continuous and Differentiable Functions (Section C.5.1, Part 1)

Canonical umbrella module for the locally convex function-space, weak-completion, and
vector-valued differentiability foundations of Section C.5.1 (Part 1/4):

1. **Strict countable locally convex inductive limits (`StrictInductiveLimit`)**:
   - `Seminorm.extend_of_isInducing`: Hahn–Banach / infimal-convolution extension of a continuous
     seminorm along a linear topological embedding into a polynormable space.
   - `StrictInductiveLimit.exists_continuous_seminorm_extension`,
     `StrictInductiveLimit.isEmbedding_inclusions`, `StrictInductiveLimit.t2Space`, and
     `StrictInductiveLimit.isClosedEmbedding_inclusions`: Schaefer's strict countable locally
     convex inductive limit theorems (Schaefer, *Topological Vector Spaces*, Ch. II, §6.4).
2. **One-point compactification, fixed-support, and compactly supported spaces (`CompactSupport`)**:
   - `ZeroAtInftyContinuousMap.onePointSubmodule`,
     `ZeroAtInftyContinuousMap.onePointLinearIsometryEquiv`,
     `ZeroAtInftyContinuousMap.tendsto_zero_at_infty_iff_exists_onePoint_extension`: one-point
     compactification characterization of `C₀(X, F)`.
   - `ContinuousMapSupportedIn` (`C(X, K; E)`) with diamond-free metric/norm/completeness instances,
     extension-by-zero embeddings `extendOfSubset`, and `toCompactLinearIsometry`.
   - `CompactlySupportedContinuousMap.colimitLift` / `colimitLift_unique`: algebraic filtered
     colimit property `C_c(X, E) ≅ colim_K C(X, K; E)`.
   - `CompactlySupportedContinuousMap.uniformTopology` / `UniformCompactlySupported`,
     `CompactlySupportedContinuousMap.denseRange_toZeroAtInfty`,
     `CompactlySupportedContinuousMap.not_completeSpace_uniformCompactlySupported_real_complex`,
     `CompactlySupportedContinuousMap.inductiveTopology`,
     `CompactlySupportedContinuousMap.inductiveTopology_le_uniformTopology`,
     `CompactlySupportedContinuousMap.t2Space_inductiveTopology`,
     `CompactlySupportedContinuousMap.isClosedEmbedding_toCompactlySupported_inductive`, and
     `CompactlySupportedContinuousMap.inductiveTopology_eq_exhaustion`.
3. **Compact-open seminorms and locally convex targets (`CompactOpenSeminorms`)**:
   - `ContinuousMap.compactOpenSeminorm`, `ContinuousMap.withSeminorms_compactOpenSeminorm`,
     `ContinuousMap.withSeminorms_allContinuousSeminorms`,
     `ContinuousMap.isFundamentalSeminormSystem_compactOpenSeminorm`,
     `ContinuousMap.isFrechetSpace`,
     `ContinuousMapSupportedIn.withSeminorms_compactOpenSeminorm`,
     and `CompactlySupportedContinuousMap.t2Space_inductiveTopology_exhaustion`.
4. **Locally convex bounded continuous maps, `C₀(X, E)`, and quasi-completeness
   (`BoundedContinuous`)**:
   - `ZeroAtInftyContinuousMap.isVonNBounded_range`,
     `ZeroAtInftyContinuousMap.tendsto_cocompact_zero_iff_isVonNBounded_and_onePoint`:
     one-point compactification and von Neumann boundedness characterization of `C₀(X, E)`.
   - `QuasiCompleteSpace.of_isUniformEmbedding_isClosed_range`,
     `ContinuousMap.instQuasiCompleteSpace`, `ContinuousMapSupportedIn.instQuasiCompleteSpace`,
     `ContinuousMapSupportedIn.quasiCompleteSpace_of_isCompact`, and
     `ContinuousMapSupportedIn.isFrechetSpace`.
   - `ContinuousMap.VonNBounded` (`C_b(X, E)` with uniform seminorms, completeness,
     quasi-completeness, Fréchet structure, and `equivBoundedContinuousFunction`),
     `ZeroAtInftyContinuousMap.Uniform` (`C₀(X, E)` as a complete locally convex space), and
     `CompactlySupportedContinuousMap.denseRange_toUniformZeroAtInfty`.
5. **Grothendieck's weak completion and TVS completion embedding (`WeakCompletion`)**:
   - Diamond-free `WeakBilin.instUniformSpace` and `WeakSpace.instUniformSpace`.
   - `AlgebraicDualWeak 𝕜 E` (`(E')^*` with `σ((E')^*, E')`), `AlgebraicDualWeak.instCompleteSpace`,
     `AlgebraicDualWeak.exists_eval_eq_on_finset`, `denseRange_toAlgebraicDualWeak`,
     `weakCompletionEquiv`, `completionToAlgebraicDualWeak`,
     `completionToAlgebraicDualWeak_injective`, and `ℓ²(ℕ; ℂ)` non-embedding witnesses
     (`not_isInducing_toAlgebraicDualWeak_lp_two`,
     `not_isInducing_completionToAlgebraicDualWeak_lp_two`).
6. **TVS and weak-completion differentiability (`WeakDifferentiability`)**:
   - TVS difference-quotient, directional, Gâteaux, basis-partial, and scalarized weak-bidual
     calculus (`HasTVSDirDerivAt`, `HasTVSGateauxDerivAt`, `HasBasisPartialDerivAt`,
     `WeakBilin.hasFDerivAt_iff_forall_eval`, `HasWeakBidualFDerivAt`, `WeakBidualC1On`,
     `ScalarlyContDiffOn`, `ScalarlyPartialContDiffOn`), together with cross-bridges to
     `AlgebraicDualWeak` below (`weakBidualEquivAlgebraicDualWeak`,
     `weakBidualC1On_iff_algebraicDualWeak`,
     `weakBidualC1On_iff_scalarlyPartialContDiffOn`, and
     `complex_weakBidualC1On_of_weakBidualGateauxDifferentiableOn`), plus the separating
     counterexamples (`discontinuousParabolicIndicator`, `Complex.conjCLE`,
     `gateaux_not_frechet_planarParabolicRidge_complex`).

## Main declarations

- All declarations of the six submodules listed above, together with the canonical bridges
  `weakBidualEquivAlgebraicDualWeak`, `toWeakBidual_eq_comp_toAlgebraicDualWeak`,
  `hasWeakBidualFDerivAt_iff_algebraicDualWeak`, `weakBidualC1On_iff_algebraicDualWeak`, and
  `section_c_5_1_p1_intended_domain_witness`.

## Source correspondence

- Section C.5.1 (Part 1/4), equations (C.5.1.1)–(C.5.1.2), Definition C.5.1.8,
  Remarks C.5.1.9–C.5.1.11, and Lemma C.5.1.12;
  Bourbaki, *Topological Vector Spaces*, Ch. III, §§1–2;
  Schaefer, *Topological Vector Spaces*, Ch. II, §6.4;
  Grothendieck, *Produits tensoriels topologiques et espaces nucléaires* (`[Gro-a]`);
  Kruse, *Vector-valued functions of bounded type*, Def. 3.1.
-/

@[expose] public section

open Filter Set Topology
open scoped CompactlySupported

noncomputable section

section Bridges

variable (𝕜 E : Type*) [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- Canonical toplinear equivalence identifying `WeakBilin (weakBidualPairing 𝕜 E)` (from
`WeakDifferentiability`) with `AlgebraicDualWeak 𝕜 E` (from `WeakCompletion`). -/
def weakBidualEquivAlgebraicDualWeak :
    WeakBilin (weakBidualPairing 𝕜 E) ≃L[𝕜] AlgebraicDualWeak 𝕜 E :=
  { LinearEquiv.refl 𝕜 (Module.Dual 𝕜 (StrongDual 𝕜 E)) with
    continuous_toFun :=
      AlgebraicDualWeak.continuous_iff_forall_eval.mpr fun φ ↦
        WeakBilin.eval_continuous (weakBidualPairing 𝕜 E) φ
    continuous_invFun :=
      WeakBilin.continuous_of_continuous_eval (weakBidualPairing 𝕜 E) fun φ ↦
        (AlgebraicDualWeak.evalCLM φ).continuous }

@[simp, grind =]
theorem weakBidualEquivAlgebraicDualWeak_apply (Φ : WeakBilin (weakBidualPairing 𝕜 E))
    (φ : StrongDual 𝕜 E) :
    weakBidualEquivAlgebraicDualWeak 𝕜 E Φ φ = weakBidualPairing 𝕜 E Φ φ :=
  rfl

@[simp, grind =]
theorem weakBidualEquivAlgebraicDualWeak_symm_apply (Ψ : AlgebraicDualWeak 𝕜 E)
    (φ : StrongDual 𝕜 E) :
    weakBidualPairing 𝕜 E ((weakBidualEquivAlgebraicDualWeak 𝕜 E).symm Ψ) φ = Ψ φ :=
  rfl

/-- Composing `toWeakBidual 𝕜 E` with `weakBidualEquivAlgebraicDualWeak 𝕜 E` recovers
`toAlgebraicDualWeak 𝕜 E`. -/
theorem weakBidualEquivAlgebraicDualWeak_comp_toWeakBidual :
    (weakBidualEquivAlgebraicDualWeak 𝕜 E).toContinuousLinearMap.comp (toWeakBidual 𝕜 E) =
      toAlgebraicDualWeak 𝕜 E := by
  ext x φ
  rfl

/-- `toWeakBidual 𝕜 E` factors through `toAlgebraicDualWeak 𝕜 E` via
`(weakBidualEquivAlgebraicDualWeak 𝕜 E).symm`. -/
theorem toWeakBidual_eq_comp_toAlgebraicDualWeak :
    toWeakBidual 𝕜 E =
      (weakBidualEquivAlgebraicDualWeak 𝕜 E).symm.toContinuousLinearMap.comp
        (toAlgebraicDualWeak 𝕜 E) := by
  ext x
  apply weakBidual_ext
  intro φ
  rfl

variable {𝕜 E}

private lemma hasFDerivAt_comp_weakBidualEquiv {D : Type*} [NormedAddCommGroup D]
    [NormedSpace 𝕜 D] {g : D → WeakBilin (weakBidualPairing 𝕜 E)}
    {L : D →L[𝕜] WeakBilin (weakBidualPairing 𝕜 E)} {x : D} (hg : HasFDerivAt g L x) :
    HasFDerivAt ((weakBidualEquivAlgebraicDualWeak 𝕜 E).toContinuousLinearMap ∘ g)
      ((weakBidualEquivAlgebraicDualWeak 𝕜 E).toContinuousLinearMap.comp L) x := by
  refine (WeakBilin.hasFDerivAt_iff_forall_eval (StrongDual.algebraicDualPairing 𝕜 E)).mpr
    fun φ ↦ ?_
  have h1 := (WeakBilin.hasFDerivAt_iff_forall_eval (weakBidualPairing 𝕜 E)).mp hg φ
  have hfn : (fun z ↦ StrongDual.algebraicDualPairing 𝕜 E
      ((weakBidualEquivAlgebraicDualWeak 𝕜 E).toContinuousLinearMap (g z)) φ) =
      fun z ↦ weakBidualPairing 𝕜 E (g z) φ := rfl
  have hlin : (WeakBilin.evalCLM (StrongDual.algebraicDualPairing 𝕜 E) φ).comp
      ((weakBidualEquivAlgebraicDualWeak 𝕜 E).toContinuousLinearMap.comp L) =
      (WeakBilin.evalCLM (weakBidualPairing 𝕜 E) φ).comp L := by
    ext v
    rfl
  simpa only [Function.comp_def, hfn, hlin] using h1

private lemma hasFDerivAt_comp_weakBidualEquivSymm {D : Type*} [NormedAddCommGroup D]
    [NormedSpace 𝕜 D] {g : D → AlgebraicDualWeak 𝕜 E}
    {L : D →L[𝕜] AlgebraicDualWeak 𝕜 E} {x : D} (hg : HasFDerivAt g L x) :
    HasFDerivAt ((weakBidualEquivAlgebraicDualWeak 𝕜 E).symm.toContinuousLinearMap ∘ g)
      ((weakBidualEquivAlgebraicDualWeak 𝕜 E).symm.toContinuousLinearMap.comp L) x := by
  refine (WeakBilin.hasFDerivAt_iff_forall_eval (weakBidualPairing 𝕜 E)).mpr fun φ ↦ ?_
  have h1 :=
    (WeakBilin.hasFDerivAt_iff_forall_eval (StrongDual.algebraicDualPairing 𝕜 E)).mp hg φ
  have hfn : (fun z ↦ weakBidualPairing 𝕜 E
      ((weakBidualEquivAlgebraicDualWeak 𝕜 E).symm.toContinuousLinearMap (g z)) φ) =
      fun z ↦ StrongDual.algebraicDualPairing 𝕜 E (g z) φ := rfl
  have hlin : (WeakBilin.evalCLM (weakBidualPairing 𝕜 E) φ).comp
      ((weakBidualEquivAlgebraicDualWeak 𝕜 E).symm.toContinuousLinearMap.comp L) =
      (WeakBilin.evalCLM (StrongDual.algebraicDualPairing 𝕜 E) φ).comp L := by
    ext v
    rfl
  simpa only [Function.comp_def, hfn, hlin] using h1

/-- Bridge relating `HasWeakBidualFDerivAt` (valued in `WeakBilin (weakBidualPairing 𝕜 E)`)
to Fréchet differentiability of `toAlgebraicDualWeak 𝕜 E ∘ f` (valued in `AlgebraicDualWeak 𝕜 E`).
-/
theorem hasWeakBidualFDerivAt_iff_algebraicDualWeak {D : Type*} [NormedAddCommGroup D]
    [NormedSpace 𝕜 D] {f : D → E} {L : D →L[𝕜] WeakBilin (weakBidualPairing 𝕜 E)} {x : D} :
    HasWeakBidualFDerivAt f L x ↔
      HasFDerivAt (toAlgebraicDualWeak 𝕜 E ∘ f)
        ((weakBidualEquivAlgebraicDualWeak 𝕜 E).toContinuousLinearMap.comp L) x := by
  have heq : (toAlgebraicDualWeak 𝕜 E ∘ f) =
      (weakBidualEquivAlgebraicDualWeak 𝕜 E).toContinuousLinearMap ∘ (toWeakBidual 𝕜 E ∘ f) := by
    ext y φ
    rfl
  have hsymm : (toWeakBidual 𝕜 E ∘ f) =
      (weakBidualEquivAlgebraicDualWeak 𝕜 E).symm.toContinuousLinearMap ∘
        (toAlgebraicDualWeak 𝕜 E ∘ f) := by
    ext y
    apply weakBidual_ext
    intro φ
    rfl
  constructor
  · intro hL
    rw [heq]
    exact hasFDerivAt_comp_weakBidualEquiv hL
  · intro hL
    have hcomp := hasFDerivAt_comp_weakBidualEquivSymm hL
    rw [← hsymm] at hcomp
    have hL_eq :
        (weakBidualEquivAlgebraicDualWeak 𝕜 E).symm.toContinuousLinearMap.comp
          ((weakBidualEquivAlgebraicDualWeak 𝕜 E).toContinuousLinearMap.comp L) = L := by
      ext v
      apply weakBidual_ext
      intro φ
      rfl
    rwa [hL_eq] at hcomp

/-- Bridge identifying `WeakBidualC1On 𝕜 f Ω` with continuous Fréchet differentiability of
`toAlgebraicDualWeak 𝕜 E ∘ f` into `AlgebraicDualWeak 𝕜 E`. -/
theorem weakBidualC1On_iff_algebraicDualWeak {D : Type*} [NormedAddCommGroup D]
    [NormedSpace 𝕜 D] {f : D → E} {Ω : Set D} :
    WeakBidualC1On 𝕜 f Ω ↔
      (∀ x ∈ Ω, DifferentiableAt 𝕜 (toAlgebraicDualWeak 𝕜 E ∘ f) x) ∧
        ∀ v : D, ContinuousOn (fun x ↦ fderiv 𝕜 (toAlgebraicDualWeak 𝕜 E ∘ f) x v) Ω := by
  let e := weakBidualEquivAlgebraicDualWeak 𝕜 E
  have hsymm : (toWeakBidual 𝕜 E ∘ f) = e.symm.toContinuousLinearMap ∘
      (toAlgebraicDualWeak 𝕜 E ∘ f) := by
    ext y
    apply weakBidual_ext
    intro φ
    rfl
  constructor
  · rintro ⟨hdiff, hcont⟩
    have hdiffA : ∀ x ∈ Ω, DifferentiableAt 𝕜 (toAlgebraicDualWeak 𝕜 E ∘ f) x := fun x hx ↦
      ⟨e.toContinuousLinearMap.comp (fderiv 𝕜 (toWeakBidual 𝕜 E ∘ f) x),
        hasWeakBidualFDerivAt_iff_algebraicDualWeak.mp (hdiff x hx).hasFDerivAt⟩
    refine ⟨hdiffA, fun v ↦ ?_⟩
    have hcontE : ContinuousOn (fun x ↦ e (fderiv 𝕜 (toWeakBidual 𝕜 E ∘ f) x v)) Ω :=
      e.continuous.comp_continuousOn (hcont v)
    refine hcontE.congr fun x hx ↦ ?_
    have hfd : HasFDerivAt (toAlgebraicDualWeak 𝕜 E ∘ f)
        (e.toContinuousLinearMap.comp (fderiv 𝕜 (toWeakBidual 𝕜 E ∘ f) x)) x :=
      hasWeakBidualFDerivAt_iff_algebraicDualWeak.mp (hdiff x hx).hasFDerivAt
    exact (hfd.fderiv.symm ▸ rfl)
  · rintro ⟨hdiffA, hcontA⟩
    have hdiff : ∀ x ∈ Ω, DifferentiableAt 𝕜 (toWeakBidual 𝕜 E ∘ f) x := fun x hx ↦ by
      refine ⟨e.symm.toContinuousLinearMap.comp (fderiv 𝕜 (toAlgebraicDualWeak 𝕜 E ∘ f) x), ?_⟩
      rw [hsymm]
      exact hasFDerivAt_comp_weakBidualEquivSymm (hdiffA x hx).hasFDerivAt
    refine ⟨hdiff, fun v ↦ ?_⟩
    have hcontS : ContinuousOn (fun x ↦ e.symm (fderiv 𝕜 (toAlgebraicDualWeak 𝕜 E ∘ f) x v)) Ω :=
      e.symm.continuous.comp_continuousOn (hcontA v)
    refine hcontS.congr fun x hx ↦ ?_
    have hfd : HasFDerivAt (toWeakBidual 𝕜 E ∘ f)
        (e.symm.toContinuousLinearMap.comp (fderiv 𝕜 (toAlgebraicDualWeak 𝕜 E ∘ f) x)) x := by
      rw [hsymm]
      exact hasFDerivAt_comp_weakBidualEquivSymm (hdiffA x hx).hasFDerivAt
    exact (hfd.fderiv.symm ▸ rfl)

end Bridges

section IntendedDomainWitness

/-- Constant scalar multiplication on `C(X, E)` is uniformly continuous with respect to the
compact-convergence uniformity whenever it is uniformly continuous on `E`. -/
instance ContinuousMap.instUniformContinuousConstSMul {R X E : Type*} [TopologicalSpace X]
    [UniformSpace E] [SMul R E] [UniformContinuousConstSMul R E] :
    UniformContinuousConstSMul R C(X, E) where
  uniformContinuous_const_smul r := by
    rw [ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.uniformContinuous_iff]
    exact (UniformOnFun.postcomp_uniformContinuous (uniformContinuous_const_smul r)).comp
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.uniformContinuous

/-- Concrete infinite-dimensional intended-domain witness combining all components of Section C.5.1
(Part 1/4) on the Fréchet space `E := C(ℝ, ℂ)`:
1. `C(ℝ, ℂ)` is a nontrivial Fréchet space over `ℂ`.
2. `C_c(ℝ, ℂ)` with its strict countable inductive limit topology is Hausdorff.
3. `ZeroAtInftyContinuousMap.Uniform ℝ C(ℝ, ℂ)` is a complete Fréchet space over `ℂ`.
4. `completionToAlgebraicDualWeak ℂ C(ℝ, ℂ)` is injective.
5. The concrete curve `z ↦ ContinuousMap.const ℝ (Complex.exp z)` (into `C(ℝ, ℂ)`)
   satisfies `WeakBidualC1On ℂ · Set.univ`. -/
theorem section_c_5_1_p1_intended_domain_witness :
    (Nontrivial C(ℝ, ℂ) ∧ IsFrechetSpace ℂ C(ℝ, ℂ)) ∧
      @T2Space C_c(ℝ, ℂ) (CompactlySupportedContinuousMap.inductiveTopology ℝ ℂ) ∧
      (CompleteSpace (ZeroAtInftyContinuousMap.Uniform ℝ C(ℝ, ℂ)) ∧
        IsFrechetSpace ℂ (ZeroAtInftyContinuousMap.Uniform ℝ C(ℝ, ℂ))) ∧
      Function.Injective (completionToAlgebraicDualWeak ℂ C(ℝ, ℂ)) ∧
      WeakBidualC1On ℂ (fun z : ℂ ↦ ContinuousMap.const ℝ (Complex.exp z)) Set.univ := by
  have hE : IsFrechetSpace ℂ C(ℝ, ℂ) := ContinuousMap.isFrechetSpace_real_complex.2
  have : CompleteSpace C(ℝ, ℂ) := hE.completeSpace
  have : T2Space C(ℝ, ℂ) := hE.t2Space
  have : LocallyConvexSpace ℝ C(ℝ, ℂ) := hE.locallyConvexSpace
  refine ⟨ContinuousMap.isFrechetSpace_real_complex,
    CompactlySupportedContinuousMap.t2Space_inductiveTopology_real_complex,
    ZeroAtInftyContinuousMap.Uniform.completeSpace_real_continuousMap,
    completionToAlgebraicDualWeak_injective, ?_⟩
  refine (complex_weakBidualC1On_of_weakBidualGateauxDifferentiableOn isOpen_univ ?_)
  intro z _
  refine (tvsGateauxDifferentiableAt_toWeakBidual_iff (𝕜 := ℂ) (D := ℂ)).mpr fun φ ↦ ?_
  let fC : ℂ → C(ℝ, ℂ) := fun w ↦ ContinuousMap.const ℝ (Complex.exp w)
  let constCLM : ℂ →L[ℂ] C(ℝ, ℂ) :=
    { toFun c := ContinuousMap.const ℝ c
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      cont := ContinuousMap.continuous_const' }
  have hdiff : DifferentiableAt ℂ (fun w : ℂ ↦ φ (fC w)) z := by
    have hcomp : (fun w : ℂ ↦ φ (fC w)) = (φ.comp constCLM) ∘ Complex.exp := rfl
    rw [hcomp]
    exact (φ.comp constCLM).differentiableAt.comp z Complex.differentiableAt_exp
  exact hdiff.hasFDerivAt.hasGateauxDerivAt.gateauxDifferentiableAt

end IntendedDomainWitness

end
