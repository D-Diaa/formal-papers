/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.GrothendieckPietsch
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_4.BoundedPrecompact
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_4.NuclearInductive
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_4.QuasiComplete
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_4.StrictLF

/-!
# Boundedness, Pre-Compactness, Quasi-Completeness, and Nuclear Montel LF-Spaces

This canonical umbrella module unifies the foundational theory of boundedness, pre-compactness,
quasi-completeness, sequential completeness, strict and general LF-spaces, De Wilde open mapping
criteria for strictness, nuclearity of countable locally convex inductive limits, and canonical
positive and negative infinite-dimensional examples:

- `PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_4.BoundedPrecompact`: neighborhood-scaling,
  sequential null-scalar, generating-seminorm, and Mackey weak-topology characterizations of von
  Neumann boundedness; normed-space coincidence vs failure of metric-boundedness invariance under
  the compatible bounded metric $d'(x, y) = d(x, y) / (1 + d(x, y))$; relatively compact
  (`IsRelativelyCompact`) and pre-compact (`IsPrecompact`) sets, completion vs total-boundedness
  and finite neighborhood-translation equivalences, and infinite-dimensional unit-ball
  counterexamples.
- `PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_4.QuasiComplete`: intrinsic completion
  compactness characterization of pre-compact sets; sequential completeness (`SeqCompleteSpace`)
  and the completeness hierarchy (`CompleteSpace` $\to$ `QuasiCompleteSpace` $\to$
  `SeqCompleteSpace` $\to$ `ConvenientSpace`); collapse on first-countable and normed spaces;
  compactness of closed absolutely convex hulls of pre-compact sets; permanence of
  quasi-completeness; and canonical weak ($\sigma(H, H')$), weak-$*$ ($\sigma(E', E)$), and dense
  incomplete subspace examples on Hilbert and Banach spaces.
- `PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_4.StrictLF`: infimal-convolution seminorm
  extensions along topological embeddings, De Wilde's open mapping theorem onto Hausdorff general
  LF-spaces without strictness, and the Dieudonné--Schwartz--Schaefer--Köthe theory of strict
  countable locally convex inductive limits (step embeddings, closed step ranges, Hausdorffness,
  regularity, completeness, quasi-completeness, and Montel permanence).
- `PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_4.NuclearInductive`: countable locally
  convex direct sums, their strict finite partial-sum presentation and universal quotient
  representation of countable inductive limits, nuclearity permanence under countable direct sums
  and countable inductive limits, and the concrete non-strict compact inductive limit
  `WeightedLp2Inductive` witnessing that a Hausdorff quotient of a strict LF-space need not be a
  strict LF-space.

## Main declarations

- `TauCeti.FinalLocallyConvexTopology.webbedSpace_of_isFrechetSpace`,
  `TauCeti.FinalLocallyConvexTopology.isOpenMap_of_isFrechetSpace_inductive`,
  `TauCeti.FinalLocallyConvexTopology.continuousLinearEquivOfBijectiveFrechet`,
  `TauCeti.FinalLocallyConvexTopology.continuousLinearEquivOfBijectiveFrechet_apply`,
  `TauCeti.FinalLocallyConvexTopology.eq_of_continuous_incl_of_t2Space_frechet`,
  `IsFrechetSpace.isEmbedding_of_isClosed_range`: De Wilde open mapping, isomorphism, topology
  uniqueness, and Fréchet closed-range embedding theorems for verifying strictness of LF-spaces.
- `StrictInductiveLimit.seqCompleteSpace`,
  `StrictInductiveLimit.strictLF_nuclear_montel_complete_of_nuclear_frechet`,
  `StrictInductiveLimit.strictLF_nuclear_montel_complete_of_isClosed_range`: master theorems for
  strict countable locally convex inductive limits of nuclear Fréchet spaces (Hausdorff, complete,
  quasi-complete, sequentially complete, barrelled, bornological, webbed, Montel, nuclear, and
  Schwartz), including the OMT-assisted closed-range formulation.
- `DirectSum.isNuclearSpace_finPi`, `DirectSum.strictLF_complete_of_isFrechetSpace`,
  `DirectSum.strictLF_nuclear_montel_complete_of_nuclear_frechet`,
  `DirectSum.rapidlyDecreasing_strictLF_nuclear_montel_complete`,
  `WeightedLp2Inductive.montel_quasiComplete_not_strictLF`: nuclearity of finite partial products,
  general Fréchet and nuclear Fréchet direct-sum theorems, infinite-dimensional-stage witness built
  from the rapidly decreasing Köthe space $s(\mathbb{N})$, and unified non-strict Hausdorff
  quotient witness.

## Source correspondence

- Schaefer, *Topological Vector Spaces*, Ch. I (§5), Ch. II (§6--§7), Ch. III (§7.4), Ch. IV
  (§3.3); Trèves, *Topological Vector Spaces, Distributions and Kernels*, Prop. 6.9 & Prop. 50.2
  (Cor. 3); Bourbaki, *Topological Vector Spaces*, Ch. I & III; De Wilde, *Closed Graph Theorems
  and Webbed Spaces*; Dieudonné--Schwartz, *La dualité dans les espaces $(\mathcal{F})$ et
  $(\mathcal{LF})$*:
  - LF-space webbedness, open mapping without strictness, Hausdorff LF-topology uniqueness, and
    Fréchet closed-range embedding criterion:
    `TauCeti.FinalLocallyConvexTopology.webbedSpace_of_isFrechetSpace`,
    `TauCeti.FinalLocallyConvexTopology.isOpenMap_of_isFrechetSpace_inductive`,
    `TauCeti.FinalLocallyConvexTopology.continuousLinearEquivOfBijectiveFrechet`,
    `TauCeti.FinalLocallyConvexTopology.eq_of_continuous_incl_of_t2Space_frechet`,
    `IsFrechetSpace.isEmbedding_of_isClosed_range`.
  - Strict countable inductive limits of nuclear Fréchet spaces are Hausdorff, complete,
    quasi-complete, sequentially complete, barrelled, bornological, webbed, Montel, nuclear, and
    Schwartz: `StrictInductiveLimit.seqCompleteSpace`,
    `StrictInductiveLimit.strictLF_nuclear_montel_complete_of_nuclear_frechet`,
    `StrictInductiveLimit.strictLF_nuclear_montel_complete_of_isClosed_range`.
  - Direct sums of Fréchet and nuclear Fréchet spaces, infinite-dimensional rapidly decreasing
    Köthe-stage witness, and unified non-strict Hausdorff quotient of a strict LF-space:
    `DirectSum.isNuclearSpace_finPi`, `DirectSum.strictLF_complete_of_isFrechetSpace`,
    `DirectSum.strictLF_nuclear_montel_complete_of_nuclear_frechet`,
    `DirectSum.rapidlyDecreasing_strictLF_nuclear_montel_complete`,
    `WeightedLp2Inductive.montel_quasiComplete_not_strictLF`.
-/

@[expose] public section

open Bornology Filter Function Set Topology UniformSpace
open scoped ComplexOrder

/-! ### 1. LF-space open mapping, topology uniqueness, and Fréchet closed-range embeddings -/

section GeneralLFOpenMapping

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Every countable locally convex inductive limit of Fréchet spaces over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ whose canonical images cover the target is webbed over
$\mathbb{K}$. -/
theorem TauCeti.FinalLocallyConvexTopology.webbedSpace_of_isFrechetSpace
    {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
    [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, UniformSpace (E n)] [hE : ∀ n, IsFrechetSpace 𝕜 (E n)]
    {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    (f : ∀ n, E n →ₗ[𝕜] F) (hcover : ∀ x : F, ∃ n : ℕ, ∃ y : E n, f n y = x) :
    @WebbedSpace 𝕜 F _ _ _ _
      (TauCeti.finalLocallyConvexTopology fun n ↦ (f n).restrictScalars ℝ) := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun n ↦ (f n).restrictScalars ℝ
  have _ : ∀ n, IsUniformAddGroup (E n) := fun n ↦ (hE n).isUniformAddGroup
  have _ : ∀ n, CompleteSpace (E n) := fun n ↦ (hE n).completeSpace
  have _ : ∀ n, FirstCountableTopology (E n) := fun n ↦ (hE n).firstCountableTopology
  have _ : ∀ n, WebbedSpace 𝕜 (E n) := fun n ↦
    WebbedSpace.of_complete_firstCountable_polynormable
  let fCLM : ∀ n, E n →L[𝕜] F := fun n ↦
    ⟨f n, TauCeti.FinalLocallyConvexTopology.continuous (fun k ↦ (f k).restrictScalars ℝ) n⟩
  have hcov : (⋃ n : ℕ, Set.range (fCLM n)) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ let ⟨n, y, hy⟩ := hcover x; Set.mem_iUnion.mpr ⟨n, y, hy⟩
  exact WebbedSpace.of_iUnion_range_eq_univ fCLM hcov

/-- **Open Mapping Theorem for general LF-spaces (no strictness)**: let $E_{\mathrm{lim}}$ carry
the final locally convex topology of a covering sequence of $\mathbb{K}$-linear maps from Fréchet
spaces $E_n$, and let $F$ carry a Hausdorff final locally convex topology of $\mathbb{K}$-linear
maps from Fréchet spaces $F_i$. Then every continuous $\mathbb{K}$-linear surjection
$S \colon E_{\mathrm{lim}} \to F$ is an open mapping. -/
theorem TauCeti.FinalLocallyConvexTopology.isOpenMap_of_isFrechetSpace_inductive
    {ι : Type*} {E : ℕ → Type*} {F_i : ι → Type*} {E_lim F : Type*}
    [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
    [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, UniformSpace (E n)] [hE : ∀ n, IsFrechetSpace 𝕜 (E n)]
    [∀ i, AddCommGroup (F_i i)] [∀ i, Module 𝕜 (F_i i)] [∀ i, Module ℝ (F_i i)]
    [∀ i, IsScalarTower ℝ 𝕜 (F_i i)] [∀ i, UniformSpace (F_i i)]
    [hFi : ∀ i, IsFrechetSpace 𝕜 (F_i i)]
    [AddCommGroup E_lim] [Module 𝕜 E_lim] [Module ℝ E_lim] [IsScalarTower ℝ 𝕜 E_lim]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    (g : ∀ n, E n →ₗ[𝕜] E_lim) (hg_cover : ∀ x : E_lim, ∃ n : ℕ, ∃ y : E n, g n y = x)
    (f : ∀ i, F_i i →ₗ[𝕜] F)
    (hT2 : @T2Space F (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ))
    {S : E_lim →ₗ[𝕜] F}
    (hS_cont : @Continuous E_lim F
      (TauCeti.finalLocallyConvexTopology fun n ↦ (g n).restrictScalars ℝ)
      (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) S)
    (hS_surj : Surjective S) :
    @IsOpenMap E_lim F
      (TauCeti.finalLocallyConvexTopology fun n ↦ (g n).restrictScalars ℝ)
      (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) S := by
  let _ : TopologicalSpace E_lim :=
    TauCeti.finalLocallyConvexTopology fun n ↦ (g n).restrictScalars ℝ
  have _ : ∀ i, IsUniformAddGroup (F_i i) := fun i ↦ (hFi i).isUniformAddGroup
  have _ : ∀ i, FirstCountableTopology (F_i i) := fun i ↦ (hFi i).firstCountableTopology
  have _ : ∀ i, BaireSpace (F_i i) := fun i ↦ IsFrechetSpace.baireSpace (𝕜 := 𝕜) (E := F_i i)
  have _ : ∀ i, ContinuousSMul 𝕜 (F_i i) := fun i ↦
    (PolynormableSpace.withSeminorms 𝕜 (F_i i)).continuousSMul
  have _ : ∀ n, IsUniformAddGroup (E n) := fun n ↦ (hE n).isUniformAddGroup
  have _ : ∀ n, ContinuousSMul 𝕜 (E n) := fun n ↦
    (PolynormableSpace.withSeminorms 𝕜 (E n)).continuousSMul
  have _ : ContinuousSMul 𝕜 E_lim := TauCeti.FinalLocallyConvexTopology.continuousSMul g
  have _ : WebbedSpace 𝕜 E_lim :=
    TauCeti.FinalLocallyConvexTopology.webbedSpace_of_isFrechetSpace g hg_cover
  exact TauCeti.FinalLocallyConvexTopology.isOpenMap_of_webbedSpace f hT2 hS_cont hS_surj

/-- **Isomorphism Theorem for general LF-spaces (no strictness)**: every continuous
$\mathbb{K}$-linear bijection from a countable LF-space $E_{\mathrm{lim}}$ (final topology of
covering maps from Fréchet spaces $E_n$) onto a Hausdorff LF-space $F$ (final topology of maps from
Fréchet spaces $F_i$) is a `ContinuousLinearEquiv`. -/
noncomputable def TauCeti.FinalLocallyConvexTopology.continuousLinearEquivOfBijectiveFrechet
    {ι : Type*} {E : ℕ → Type*} {F_i : ι → Type*} {E_lim F : Type*}
    [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
    [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, UniformSpace (E n)] [hE : ∀ n, IsFrechetSpace 𝕜 (E n)]
    [∀ i, AddCommGroup (F_i i)] [∀ i, Module 𝕜 (F_i i)] [∀ i, Module ℝ (F_i i)]
    [∀ i, IsScalarTower ℝ 𝕜 (F_i i)] [∀ i, UniformSpace (F_i i)]
    [hFi : ∀ i, IsFrechetSpace 𝕜 (F_i i)]
    [AddCommGroup E_lim] [Module 𝕜 E_lim] [Module ℝ E_lim] [IsScalarTower ℝ 𝕜 E_lim]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    (g : ∀ n, E n →ₗ[𝕜] E_lim) (hg_cover : ∀ x : E_lim, ∃ n : ℕ, ∃ y : E n, g n y = x)
    (f : ∀ i, F_i i →ₗ[𝕜] F)
    (hT2 : @T2Space F (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ))
    (S : E_lim →ₗ[𝕜] F)
    (hS_cont : @Continuous E_lim F
      (TauCeti.finalLocallyConvexTopology fun n ↦ (g n).restrictScalars ℝ)
      (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) S)
    (hS_bij : Bijective S) :
    let _ : TopologicalSpace E_lim :=
      TauCeti.finalLocallyConvexTopology fun n ↦ (g n).restrictScalars ℝ
    let _ : TopologicalSpace F :=
      TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ
    E_lim ≃L[𝕜] F := by
  let _ : TopologicalSpace E_lim :=
    TauCeti.finalLocallyConvexTopology fun n ↦ (g n).restrictScalars ℝ
  have _ : ∀ i, IsUniformAddGroup (F_i i) := fun i ↦ (hFi i).isUniformAddGroup
  have _ : ∀ i, FirstCountableTopology (F_i i) := fun i ↦ (hFi i).firstCountableTopology
  have _ : ∀ i, BaireSpace (F_i i) := fun i ↦ IsFrechetSpace.baireSpace (𝕜 := 𝕜) (E := F_i i)
  have _ : ∀ i, ContinuousSMul 𝕜 (F_i i) := fun i ↦
    (PolynormableSpace.withSeminorms 𝕜 (F_i i)).continuousSMul
  have _ : ∀ n, IsUniformAddGroup (E n) := fun n ↦ (hE n).isUniformAddGroup
  have _ : ∀ n, ContinuousSMul 𝕜 (E n) := fun n ↦
    (PolynormableSpace.withSeminorms 𝕜 (E n)).continuousSMul
  have _ : ContinuousSMul 𝕜 E_lim := TauCeti.FinalLocallyConvexTopology.continuousSMul g
  have _ : WebbedSpace 𝕜 E_lim :=
    TauCeti.FinalLocallyConvexTopology.webbedSpace_of_isFrechetSpace g hg_cover
  exact TauCeti.FinalLocallyConvexTopology.continuousLinearEquivOfBijective f hT2 S hS_cont hS_bij

/-- Pointwise evaluation of
`TauCeti.FinalLocallyConvexTopology.continuousLinearEquivOfBijectiveFrechet`. -/
@[simp, grind =]
theorem TauCeti.FinalLocallyConvexTopology.continuousLinearEquivOfBijectiveFrechet_apply
    {ι : Type*} {E : ℕ → Type*} {F_i : ι → Type*} {E_lim F : Type*}
    [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
    [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, UniformSpace (E n)] [∀ n, IsFrechetSpace 𝕜 (E n)]
    [∀ i, AddCommGroup (F_i i)] [∀ i, Module 𝕜 (F_i i)] [∀ i, Module ℝ (F_i i)]
    [∀ i, IsScalarTower ℝ 𝕜 (F_i i)] [∀ i, UniformSpace (F_i i)] [∀ i, IsFrechetSpace 𝕜 (F_i i)]
    [AddCommGroup E_lim] [Module 𝕜 E_lim] [Module ℝ E_lim] [IsScalarTower ℝ 𝕜 E_lim]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    (g : ∀ n, E n →ₗ[𝕜] E_lim) (hg_cover : ∀ x : E_lim, ∃ n : ℕ, ∃ y : E n, g n y = x)
    (f : ∀ i, F_i i →ₗ[𝕜] F)
    (hT2 : @T2Space F (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ))
    (S : E_lim →ₗ[𝕜] F)
    (hS_cont : @Continuous E_lim F
      (TauCeti.finalLocallyConvexTopology fun n ↦ (g n).restrictScalars ℝ)
      (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) S)
    (hS_bij : Bijective S) (x : E_lim) :
    TauCeti.FinalLocallyConvexTopology.continuousLinearEquivOfBijectiveFrechet
      g hg_cover f hT2 S hS_cont hS_bij x = S x := rfl

/-- **Uniqueness of Hausdorff LF-space topologies (strictness verification via De Wilde OMT)**:
suppose a $\mathbb{K}$-vector space $F$ carries a Hausdorff final locally convex topology $\tau_2$
generated by $\mathbb{K}$-linear maps $f_i \colon F_i \to F$ from Fréchet spaces $F_i$, and let
$g_n \colon E_n \to F$ ($n \in \mathbb{N}$) be a covering family of $\mathbb{K}$-linear maps from
Fréchet spaces $E_n$ that are continuous into $(F, \tau_2)$. Then the final locally convex topology
$\tau_1$ induced by $(g_n)$ coincides identically with $\tau_2$. In particular, whenever
$(E_n, g_n)$ is a strict inductive system, $(F, \tau_2)$ is that strict LF-space. -/
theorem TauCeti.FinalLocallyConvexTopology.eq_of_continuous_incl_of_t2Space_frechet
    {ι : Type*} {E : ℕ → Type*} {F_i : ι → Type*} {F : Type*}
    [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
    [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, UniformSpace (E n)] [∀ n, IsFrechetSpace 𝕜 (E n)]
    [∀ i, AddCommGroup (F_i i)] [∀ i, Module 𝕜 (F_i i)] [∀ i, Module ℝ (F_i i)]
    [∀ i, IsScalarTower ℝ 𝕜 (F_i i)] [∀ i, UniformSpace (F_i i)] [∀ i, IsFrechetSpace 𝕜 (F_i i)]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    (g : ∀ n, E n →ₗ[𝕜] F) (hg_cover : ∀ x : F, ∃ n : ℕ, ∃ y : E n, g n y = x)
    (f : ∀ i, F_i i →ₗ[𝕜] F)
    (hT2 : @T2Space F (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ))
    (hg_cont : ∀ n, @Continuous (E n) F _
      (TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ) (g n)) :
    TauCeti.finalLocallyConvexTopology (fun n ↦ (g n).restrictScalars ℝ) =
      TauCeti.finalLocallyConvexTopology (fun i ↦ (f i).restrictScalars ℝ) := by
  let τ₁ : TopologicalSpace F :=
    TauCeti.finalLocallyConvexTopology fun n ↦ (g n).restrictScalars ℝ
  let τ₂ : TopologicalSpace F :=
    TauCeti.finalLocallyConvexTopology fun i ↦ (f i).restrictScalars ℝ
  have hle : τ₁ ≤ τ₂ :=
    (TauCeti.FinalLocallyConvexTopology.le_iff (f := fun n ↦ (g n).restrictScalars ℝ) (t := τ₂)).mpr
      hg_cont
  have hid_cont : @Continuous F F τ₁ τ₂ (LinearMap.id (R := 𝕜) (M := F)) :=
    continuous_id_iff_le.mpr hle
  have hid_open : @IsOpenMap F F τ₁ τ₂ (LinearMap.id (R := 𝕜) (M := F)) :=
    TauCeti.FinalLocallyConvexTopology.isOpenMap_of_isFrechetSpace_inductive
      g hg_cover f hT2 hid_cont Function.surjective_id
  have hge : τ₂ ≤ τ₁ := fun U hU ↦ by
    have hImg : (LinearMap.id (R := 𝕜) (M := F)) '' U = U := Set.image_id U
    exact hImg ▸ hid_open U hU
  exact le_antisymm hle hge

/-- **Fréchet closed-range embedding theorem**: every continuous injective $\mathbb{K}$-linear map
$T \colon E \to G$ between Fréchet spaces over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ with
closed range is a topological embedding (`Topology.IsEmbedding T`). -/
theorem IsFrechetSpace.isEmbedding_of_isClosed_range {E G : Type*}
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [UniformSpace E] [hE : IsFrechetSpace 𝕜 E]
    [AddCommGroup G] [Module 𝕜 G] [Module ℝ G] [IsScalarTower ℝ 𝕜 G]
    [UniformSpace G] [hG : IsFrechetSpace 𝕜 G]
    {T : E →ₗ[𝕜] G} (hT_cont : Continuous T) (hT_inj : Injective T)
    (hT_closed : IsClosed (Set.range T)) :
    Topology.IsEmbedding T := by
  have _ : IsUniformAddGroup E := hE.isUniformAddGroup
  have _ : CompleteSpace E := hE.completeSpace
  have _ : FirstCountableTopology E := hE.firstCountableTopology
  have _ : LocallyConvexSpace ℝ E := IsFrechetSpace.locallyConvexSpace (𝕜 := 𝕜) (E := E)
  have _ : ContinuousSMul 𝕜 E := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  have _ : WebbedSpace 𝕜 E := WebbedSpace.of_complete_firstCountable_polynormable
  let S : Submodule 𝕜 G := LinearMap.range T
  have hSF : IsFrechetSpace 𝕜 S := IsFrechetSpace.submodule_of_isClosed hT_closed
  have _ : IsUniformAddGroup S := hSF.isUniformAddGroup
  have _ : T2Space S := hSF.t2Space
  have _ : FirstCountableTopology S := hSF.firstCountableTopology
  have _ : BaireSpace S := IsFrechetSpace.baireSpace (𝕜 := 𝕜) (E := S)
  have _ : ContinuousSMul 𝕜 S := (PolynormableSpace.withSeminorms 𝕜 S).continuousSMul
  have hr_cont : Continuous T.rangeRestrict := hT_cont.subtype_mk _
  have hr_surj : Surjective T.rangeRestrict := T.surjective_rangeRestrict
  have hr_inj : Injective T.rangeRestrict := fun x y h ↦ hT_inj (congr_arg Subtype.val h)
  have hr_open : IsOpenMap T.rangeRestrict :=
    T.rangeRestrict.isOpenMap_of_webbedSpace hr_cont hr_surj
  have hr_emb : Topology.IsEmbedding T.rangeRestrict :=
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hr_cont hr_inj hr_open).isEmbedding
  exact Topology.IsEmbedding.subtypeVal.comp hr_emb

end GeneralLFOpenMapping

/-! ### 2. Master theorems for strict inductive limits of nuclear Fréchet spaces -/

namespace StrictInductiveLimit

section NuclearFrechetMaster

variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, UniformSpace (E n)]
  {F : Type*} [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]

/-- Every strict countable locally convex inductive limit of complete locally convex spaces is
sequentially complete with respect to its canonical right uniformity. -/
theorem seqCompleteSpace
    [∀ n, IsUniformAddGroup (E n)] [∀ n, ContinuousSMul 𝕜 (E n)]
    [∀ n, LocallyConvexSpace ℝ (E n)] [∀ n, CompleteSpace (E n)]
    (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (ι : ∀ n, E n →ₗ[𝕜] F)
    (hι_comp : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hcover : ∀ x : F, ∃ n, ∃ y : E n, ι n y = x)
    (hinj : ∀ n, Injective (ι n))
    (hstrict : ∀ n, Topology.IsInducing (T n)) :
    @SeqCompleteSpace F
      (@IsTopologicalAddGroup.rightUniformSpace F _
        (TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ) _) := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ
  let _ : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  have _ : CompleteSpace F := completeSpace T ι hι_comp hcover hinj hstrict
  infer_instance

/-- **Master theorem for strict countable inductive limits of nuclear Fréchet spaces**: every
strict countable locally convex inductive limit of nuclear Fréchet spaces over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is Hausdorff, complete, quasi-complete, sequentially
complete, barrelled, bornological, webbed, Montel, nuclear, and Schwartz. -/
theorem strictLF_nuclear_montel_complete_of_nuclear_frechet
    [hF : ∀ n, IsFrechetSpace 𝕜 (E n)] [∀ n, IsNuclearSpace 𝕜 (E n)]
    (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (ι : ∀ n, E n →ₗ[𝕜] F)
    (hι_comp : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hcover : ∀ x : F, ∃ n, ∃ y : E n, ι n y = x)
    (hinj : ∀ n, Injective (ι n))
    (hstrict : ∀ n, Topology.IsInducing (T n)) :
    let tF := TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ
    @T2Space F tF ∧
      @CompleteSpace F (@IsTopologicalAddGroup.rightUniformSpace F _ tF _) ∧
      @QuasiCompleteSpace 𝕜 F _ (@IsTopologicalAddGroup.rightUniformSpace F _ tF _) _ _ ∧
      @SeqCompleteSpace F (@IsTopologicalAddGroup.rightUniformSpace F _ tF _) ∧
      @BarrelledSpace 𝕜 F _ _ _ tF ∧
      @BornologicalSpace 𝕜 F _ _ _ tF ∧
      @WebbedSpace 𝕜 F _ _ _ _ tF ∧
      @MontelSpace 𝕜 F _ _ _ tF ∧
      @IsNuclearSpace 𝕜 F _ _ _ tF ∧
      @IsSchwartzSpace 𝕜 F _ _ _ tF := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ
  let _ : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
  have _ : ∀ n, IsUniformAddGroup (E n) := fun n ↦ (hF n).isUniformAddGroup
  have _ : ∀ n, IsSchwartzSpace 𝕜 (E n) := fun n ↦ IsNuclearSpace.toIsSchwartzSpace
  have ⟨hT2, hComp, hQC, hBar, hBorn, hWeb, hMontel⟩ :=
    strictLF_montel_complete_of_schwartz_frechet T ι hι_comp hcover hinj hstrict
  have hSeq : SeqCompleteSpace F := CompleteSpace.toSeqCompleteSpace
  have hNuc : IsNuclearSpace 𝕜 F :=
    TauCeti.FinalLocallyConvexTopology.isNuclearSpace_nat_of_cover ι hcover
  have hSchw : IsSchwartzSpace 𝕜 F := IsNuclearSpace.toIsSchwartzSpace
  exact ⟨hT2, hComp, hQC, hSeq, hBar, hBorn, hWeb, hMontel, hNuc, hSchw⟩

/-- **OMT-assisted strict nuclear LF-space theorem**: for nuclear Fréchet stages $E_n$ with
continuous transition maps $T_n \colon E_n \to E_{n+1}$ having closed ranges and compatible
injective covering maps $\iota_n \colon E_n \to F$, each $T_n$ is automatically a topological
embedding (by `IsFrechetSpace.isEmbedding_of_isClosed_range`), so $F$ is a strict nuclear Montel
LF-space satisfying all completeness, barrelledness, bornological, webbed, Montel, nuclear, and
Schwartz properties. -/
theorem strictLF_nuclear_montel_complete_of_isClosed_range
    [∀ n, IsFrechetSpace 𝕜 (E n)] [∀ n, IsNuclearSpace 𝕜 (E n)]
    (T : ∀ n, E n →ₗ[𝕜] E (n + 1)) (ι : ∀ n, E n →ₗ[𝕜] F)
    (hι_comp : ∀ n, (ι (n + 1)).comp (T n) = ι n)
    (hcover : ∀ x : F, ∃ n, ∃ y : E n, ι n y = x)
    (hinj : ∀ n, Injective (ι n))
    (hT_cont : ∀ n, Continuous (T n))
    (hT_closed : ∀ n, IsClosed (Set.range (T n))) :
    let tF := TauCeti.finalLocallyConvexTopology fun k ↦ (ι k).restrictScalars ℝ
    (∀ n, Topology.IsEmbedding (T n)) ∧
      @T2Space F tF ∧
      @CompleteSpace F (@IsTopologicalAddGroup.rightUniformSpace F _ tF _) ∧
      @QuasiCompleteSpace 𝕜 F _ (@IsTopologicalAddGroup.rightUniformSpace F _ tF _) _ _ ∧
      @SeqCompleteSpace F (@IsTopologicalAddGroup.rightUniformSpace F _ tF _) ∧
      @BarrelledSpace 𝕜 F _ _ _ tF ∧
      @BornologicalSpace 𝕜 F _ _ _ tF ∧
      @WebbedSpace 𝕜 F _ _ _ _ tF ∧
      @MontelSpace 𝕜 F _ _ _ tF ∧
      @IsNuclearSpace 𝕜 F _ _ _ tF ∧
      @IsSchwartzSpace 𝕜 F _ _ _ tF := by
  have hT_inj : ∀ n, Injective (T n) := fun n x y hxy ↦
    hinj n (by rw [← hι_comp n]; exact congr_arg (ι (n + 1)) hxy)
  have hT_emb : ∀ n, Topology.IsEmbedding (T n) := fun n ↦
    IsFrechetSpace.isEmbedding_of_isClosed_range (hT_cont n) (hT_inj n) (hT_closed n)
  exact ⟨hT_emb, strictLF_nuclear_montel_complete_of_nuclear_frechet T ι hι_comp hcover hinj
    (fun n ↦ (hT_emb n).isInducing)⟩

end NuclearFrechetMaster

end StrictInductiveLimit

/-! ### 3. Direct sums of nuclear Fréchet spaces and concrete infinite-dimensional witnesses -/

namespace DirectSum

private lemma finPiIncl_restrictScalars_eq {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
    [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
    [∀ n, IsScalarTower ℝ 𝕜 (E n)] :
    (fun N ↦ (DirectSum.finPiIncl 𝕜 E N).restrictScalars ℝ) =
      fun N ↦ DirectSum.finPiIncl ℝ E N := by
  funext N
  ext v n
  simp [DirectSum.finPiIncl_apply, ← DirectSum.single_eq_lof]

section FinitePartialNuclear

variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, TopologicalSpace (E n)]
  [∀ n, IsTopologicalAddGroup (E n)] [∀ n, ContinuousSMul 𝕜 (E n)]
  [∀ n, LocallyConvexSpace ℝ (E n)] [∀ n, IsNuclearSpace 𝕜 (E n)]

/-- Every finite partial product `∀ i : Fin N, E i` of nuclear locally convex spaces over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is nuclear. -/
theorem isNuclearSpace_finPi (N : ℕ) : IsNuclearSpace 𝕜 (∀ i : Fin N, E i) := by
  have htop_eq : DirectSum.locallyConvexDirectSumTopology E =
      TauCeti.finalLocallyConvexTopology (fun M ↦ (DirectSum.finPiIncl 𝕜 E M).restrictScalars ℝ) :=
    by rw [DirectSum.locallyConvexDirectSumTopology_eq_finPi, finPiIncl_restrictScalars_eq]
  have hEmb : @Topology.IsEmbedding (∀ i : Fin N, E i) (DirectSum ℕ E) _
      (DirectSum.locallyConvexDirectSumTopology E) (DirectSum.finPiIncl 𝕜 E N) := by
    rw [htop_eq]
    exact StrictInductiveLimit.isEmbedding_incl
      (DirectSum.finPiStep 𝕜 E) (DirectSum.finPiIncl 𝕜 E)
      (DirectSum.finPiIncl_comp_finPiStep 𝕜 E) (DirectSum.finPiIncl_cover 𝕜 E)
      (DirectSum.finPiIncl_injective 𝕜 E) (DirectSum.finPiStep_isInducing 𝕜 E) N
  have hPoly : @PolynormableSpace 𝕜 (DirectSum ℕ E) _ _ _
      (DirectSum.locallyConvexDirectSumTopology E) := by
    rw [htop_eq]
    exact TauCeti.FinalLocallyConvexTopology.polynormableSpace (DirectSum.finPiIncl 𝕜 E)
  let _ : TopologicalSpace (DirectSum ℕ E) := DirectSum.locallyConvexDirectSumTopology E
  have _ : IsNuclearSpace 𝕜 (DirectSum ℕ E) := DirectSum.isNuclearSpace_nat
  let S : Submodule 𝕜 (DirectSum ℕ E) := LinearMap.range (DirectSum.finPiIncl 𝕜 E N)
  have _ : IsNuclearSpace 𝕜 S := IsNuclearSpace.submodule S
  let eAlg : (∀ i : Fin N, E i) ≃ₗ[𝕜] S :=
    LinearEquiv.ofInjective (DirectSum.finPiIncl 𝕜 E N) (DirectSum.finPiIncl_injective 𝕜 E N)
  have he_cont : Continuous eAlg := hEmb.continuous.subtype_mk _
  have he_inv_cont : Continuous eAlg.symm := by
    rw [hEmb.continuous_iff]
    have hcomp : (DirectSum.finPiIncl 𝕜 E N) ∘ eAlg.symm = Subtype.val := by
      funext z
      exact congr_arg Subtype.val (eAlg.apply_symm_apply z)
    rw [hcomp]
    exact continuous_subtype_val
  let e : (∀ i : Fin N, E i) ≃L[𝕜] S :=
    { toLinearEquiv := eAlg, continuous_toFun := he_cont, continuous_invFun := he_inv_cont }
  exact IsNuclearSpace.of_continuousLinearEquiv e

end FinitePartialNuclear

section FrechetDirectSum

variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, UniformSpace (E n)]
  [hF : ∀ n, IsFrechetSpace 𝕜 (E n)]

/-- **Countable locally convex direct sum of Fréchet spaces**: for any sequence `(E n)` of Fréchet
spaces over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, `DirectSum ℕ E` equipped with
`DirectSum.locallyConvexDirectSumTopology E` is a strict countable inductive limit of the Fréchet
partial products `∀ i : Fin N, E i`, and is Hausdorff, complete, quasi-complete, sequentially
complete, barrelled, bornological, and webbed. -/
theorem strictLF_complete_of_isFrechetSpace :
    let tD := DirectSum.locallyConvexDirectSumTopology E
    @T2Space (DirectSum ℕ E) tD ∧
      @CompleteSpace (DirectSum ℕ E) (@IsTopologicalAddGroup.rightUniformSpace _ _ tD _) ∧
      @QuasiCompleteSpace 𝕜 (DirectSum ℕ E) _
        (@IsTopologicalAddGroup.rightUniformSpace _ _ tD _) _ _ ∧
      @SeqCompleteSpace (DirectSum ℕ E) (@IsTopologicalAddGroup.rightUniformSpace _ _ tD _) ∧
      @BarrelledSpace 𝕜 (DirectSum ℕ E) _ _ _ tD ∧
      @BornologicalSpace 𝕜 (DirectSum ℕ E) _ _ _ tD ∧
      @WebbedSpace 𝕜 (DirectSum ℕ E) _ _ _ _ tD := by
  have _ : ∀ N, IsFrechetSpace 𝕜 (∀ i : Fin N, E i) := DirectSum.isFrechetSpace_finPi
  have _ : ∀ N, IsUniformAddGroup (∀ i : Fin N, E i) := fun N ↦
    (DirectSum.isFrechetSpace_finPi (𝕜 := 𝕜) (E := E) N).isUniformAddGroup
  have _ : ∀ N, T2Space (∀ i : Fin N, E i) := fun N ↦
    (DirectSum.isFrechetSpace_finPi (𝕜 := 𝕜) (E := E) N).t2Space
  have _ : ∀ N, CompleteSpace (∀ i : Fin N, E i) := fun N ↦
    (DirectSum.isFrechetSpace_finPi (𝕜 := 𝕜) (E := E) N).completeSpace
  have _ : ∀ N, FirstCountableTopology (∀ i : Fin N, E i) := fun N ↦
    (DirectSum.isFrechetSpace_finPi (𝕜 := 𝕜) (E := E) N).firstCountableTopology
  have _ : ∀ N, LocallyConvexSpace ℝ (∀ i : Fin N, E i) := fun N ↦
    IsFrechetSpace.locallyConvexSpace (𝕜 := 𝕜) (E := ∀ i : Fin N, E i)
  have _ : ∀ N, ContinuousSMul 𝕜 (∀ i : Fin N, E i) := fun N ↦
    (PolynormableSpace.withSeminorms 𝕜 (∀ i : Fin N, E i)).continuousSMul
  have _ : ∀ N, ContinuousSMul ℝ (∀ i : Fin N, E i) := fun N ↦ IsScalarTower.continuousSMul 𝕜
  have _ : ∀ N, BaireSpace (∀ i : Fin N, E i) := fun N ↦
    IsFrechetSpace.baireSpace (𝕜 := 𝕜) (E := ∀ i : Fin N, E i)
  have _ : ∀ N, BarrelledSpace ℝ (∀ i : Fin N, E i) := fun _ ↦ BaireSpace.instBarrelledSpace
  have _ : ∀ N, BornologicalSpace ℝ (∀ i : Fin N, E i) := fun _ ↦
    FirstCountableTopology.instBornologicalSpace
  have htop_eq : DirectSum.locallyConvexDirectSumTopology E =
      TauCeti.finalLocallyConvexTopology
        (fun M ↦ (DirectSum.finPiIncl 𝕜 E M).restrictScalars ℝ) := by
    rw [DirectSum.locallyConvexDirectSumTopology_eq_finPi, finPiIncl_restrictScalars_eq]
  have htrans : ∀ (t₁ t₂ : TopologicalSpace (DirectSum ℕ E))
      (h₁ : @IsTopologicalAddGroup (DirectSum ℕ E) t₁ _)
      (h₂ : @IsTopologicalAddGroup (DirectSum ℕ E) t₂ _),
      t₁ = t₂ →
      (@T2Space (DirectSum ℕ E) t₂ ∧
        @CompleteSpace (DirectSum ℕ E) (@IsTopologicalAddGroup.rightUniformSpace _ _ t₂ h₂) ∧
        @QuasiCompleteSpace 𝕜 (DirectSum ℕ E) _
          (@IsTopologicalAddGroup.rightUniformSpace _ _ t₂ h₂) _ _ ∧
        @SeqCompleteSpace (DirectSum ℕ E) (@IsTopologicalAddGroup.rightUniformSpace _ _ t₂ h₂) ∧
        @BarrelledSpace 𝕜 (DirectSum ℕ E) _ _ _ t₂ ∧
        @BornologicalSpace 𝕜 (DirectSum ℕ E) _ _ _ t₂ ∧
        @WebbedSpace 𝕜 (DirectSum ℕ E) _ _ _ _ t₂) →
      (@T2Space (DirectSum ℕ E) t₁ ∧
        @CompleteSpace (DirectSum ℕ E) (@IsTopologicalAddGroup.rightUniformSpace _ _ t₁ h₁) ∧
        @QuasiCompleteSpace 𝕜 (DirectSum ℕ E) _
          (@IsTopologicalAddGroup.rightUniformSpace _ _ t₁ h₁) _ _ ∧
        @SeqCompleteSpace (DirectSum ℕ E) (@IsTopologicalAddGroup.rightUniformSpace _ _ t₁ h₁) ∧
        @BarrelledSpace 𝕜 (DirectSum ℕ E) _ _ _ t₁ ∧
        @BornologicalSpace 𝕜 (DirectSum ℕ E) _ _ _ t₁ ∧
        @WebbedSpace 𝕜 (DirectSum ℕ E) _ _ _ _ t₁) := by
    rintro t _ h₁ h₂ rfl H; exact H
  exact htrans _ _ _ _ htop_eq
    ⟨StrictInductiveLimit.t2Space_of_t2Space (DirectSum.finPiStep 𝕜 E) (DirectSum.finPiIncl 𝕜 E)
        (DirectSum.finPiIncl_comp_finPiStep 𝕜 E) (DirectSum.finPiIncl_cover 𝕜 E)
        (DirectSum.finPiIncl_injective 𝕜 E) (DirectSum.finPiStep_isInducing 𝕜 E),
      StrictInductiveLimit.completeSpace (DirectSum.finPiStep 𝕜 E) (DirectSum.finPiIncl 𝕜 E)
        (DirectSum.finPiIncl_comp_finPiStep 𝕜 E) (DirectSum.finPiIncl_cover 𝕜 E)
        (DirectSum.finPiIncl_injective 𝕜 E) (DirectSum.finPiStep_isInducing 𝕜 E),
      StrictInductiveLimit.quasiCompleteSpace (DirectSum.finPiStep 𝕜 E) (DirectSum.finPiIncl 𝕜 E)
        (DirectSum.finPiIncl_comp_finPiStep 𝕜 E) (DirectSum.finPiIncl_cover 𝕜 E)
        (DirectSum.finPiIncl_injective 𝕜 E) (DirectSum.finPiStep_isInducing 𝕜 E),
      StrictInductiveLimit.seqCompleteSpace (DirectSum.finPiStep 𝕜 E) (DirectSum.finPiIncl 𝕜 E)
        (DirectSum.finPiIncl_comp_finPiStep 𝕜 E) (DirectSum.finPiIncl_cover 𝕜 E)
        (DirectSum.finPiIncl_injective 𝕜 E) (DirectSum.finPiStep_isInducing 𝕜 E),
      TauCeti.FinalLocallyConvexTopology.barrelledSpace_rclike (DirectSum.finPiIncl 𝕜 E),
      TauCeti.FinalLocallyConvexTopology.bornologicalSpace_rclike (DirectSum.finPiIncl 𝕜 E),
      TauCeti.FinalLocallyConvexTopology.webbedSpace_of_isFrechetSpace
        (DirectSum.finPiIncl 𝕜 E) (DirectSum.finPiIncl_cover 𝕜 E)⟩

end FrechetDirectSum

section NuclearFrechetDirectSum

variable {𝕜 : Type*} [RCLike 𝕜] {E : ℕ → Type*}
  [∀ n, AddCommGroup (E n)] [∀ n, Module 𝕜 (E n)] [∀ n, Module ℝ (E n)]
  [∀ n, IsScalarTower ℝ 𝕜 (E n)] [∀ n, UniformSpace (E n)]
  [hF : ∀ n, IsFrechetSpace 𝕜 (E n)] [∀ n, IsNuclearSpace 𝕜 (E n)]

/-- **Countable locally convex direct sum of nuclear Fréchet spaces**: for any sequence `(E n)` of
nuclear Fréchet spaces over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, `DirectSum ℕ E` equipped
with `DirectSum.locallyConvexDirectSumTopology E` is a strict countable inductive limit of the
nuclear Fréchet partial products `∀ i : Fin N, E i`, and is Hausdorff, complete, quasi-complete,
sequentially complete, barrelled, bornological, webbed, Montel, nuclear, and Schwartz. -/
theorem strictLF_nuclear_montel_complete_of_nuclear_frechet :
    let tD := DirectSum.locallyConvexDirectSumTopology E
    @T2Space (DirectSum ℕ E) tD ∧
      @CompleteSpace (DirectSum ℕ E) (@IsTopologicalAddGroup.rightUniformSpace _ _ tD _) ∧
      @QuasiCompleteSpace 𝕜 (DirectSum ℕ E) _
        (@IsTopologicalAddGroup.rightUniformSpace _ _ tD _) _ _ ∧
      @SeqCompleteSpace (DirectSum ℕ E) (@IsTopologicalAddGroup.rightUniformSpace _ _ tD _) ∧
      @BarrelledSpace 𝕜 (DirectSum ℕ E) _ _ _ tD ∧
      @BornologicalSpace 𝕜 (DirectSum ℕ E) _ _ _ tD ∧
      @WebbedSpace 𝕜 (DirectSum ℕ E) _ _ _ _ tD ∧
      @MontelSpace 𝕜 (DirectSum ℕ E) _ _ _ tD ∧
      @IsNuclearSpace 𝕜 (DirectSum ℕ E) _ _ _ tD ∧
      @IsSchwartzSpace 𝕜 (DirectSum ℕ E) _ _ _ tD := by
  have _ : ∀ n, IsUniformAddGroup (E n) := fun n ↦ (hF n).isUniformAddGroup
  have _ : ∀ n, ContinuousSMul 𝕜 (E n) := fun n ↦
    (PolynormableSpace.withSeminorms 𝕜 (E n)).continuousSMul
  have _ : ∀ n, LocallyConvexSpace ℝ (E n) := fun n ↦
    IsFrechetSpace.locallyConvexSpace (𝕜 := 𝕜) (E := E n)
  have _ : ∀ N, IsFrechetSpace 𝕜 (∀ i : Fin N, E i) := DirectSum.isFrechetSpace_finPi
  have _ : ∀ N, IsNuclearSpace 𝕜 (∀ i : Fin N, E i) := DirectSum.isNuclearSpace_finPi
  have htop_eq : DirectSum.locallyConvexDirectSumTopology E =
      TauCeti.finalLocallyConvexTopology
        (fun M ↦ (DirectSum.finPiIncl 𝕜 E M).restrictScalars ℝ) := by
    rw [DirectSum.locallyConvexDirectSumTopology_eq_finPi, finPiIncl_restrictScalars_eq]
  have htrans : ∀ (t₁ t₂ : TopologicalSpace (DirectSum ℕ E))
      (h₁ : @IsTopologicalAddGroup (DirectSum ℕ E) t₁ _)
      (h₂ : @IsTopologicalAddGroup (DirectSum ℕ E) t₂ _),
      t₁ = t₂ →
      (@T2Space (DirectSum ℕ E) t₂ ∧
        @CompleteSpace (DirectSum ℕ E) (@IsTopologicalAddGroup.rightUniformSpace _ _ t₂ h₂) ∧
        @QuasiCompleteSpace 𝕜 (DirectSum ℕ E) _
          (@IsTopologicalAddGroup.rightUniformSpace _ _ t₂ h₂) _ _ ∧
        @SeqCompleteSpace (DirectSum ℕ E) (@IsTopologicalAddGroup.rightUniformSpace _ _ t₂ h₂) ∧
        @BarrelledSpace 𝕜 (DirectSum ℕ E) _ _ _ t₂ ∧
        @BornologicalSpace 𝕜 (DirectSum ℕ E) _ _ _ t₂ ∧
        @WebbedSpace 𝕜 (DirectSum ℕ E) _ _ _ _ t₂ ∧
        @MontelSpace 𝕜 (DirectSum ℕ E) _ _ _ t₂ ∧
        @IsNuclearSpace 𝕜 (DirectSum ℕ E) _ _ _ t₂ ∧
        @IsSchwartzSpace 𝕜 (DirectSum ℕ E) _ _ _ t₂) →
      (@T2Space (DirectSum ℕ E) t₁ ∧
        @CompleteSpace (DirectSum ℕ E) (@IsTopologicalAddGroup.rightUniformSpace _ _ t₁ h₁) ∧
        @QuasiCompleteSpace 𝕜 (DirectSum ℕ E) _
          (@IsTopologicalAddGroup.rightUniformSpace _ _ t₁ h₁) _ _ ∧
        @SeqCompleteSpace (DirectSum ℕ E) (@IsTopologicalAddGroup.rightUniformSpace _ _ t₁ h₁) ∧
        @BarrelledSpace 𝕜 (DirectSum ℕ E) _ _ _ t₁ ∧
        @BornologicalSpace 𝕜 (DirectSum ℕ E) _ _ _ t₁ ∧
        @WebbedSpace 𝕜 (DirectSum ℕ E) _ _ _ _ t₁ ∧
        @MontelSpace 𝕜 (DirectSum ℕ E) _ _ _ t₁ ∧
        @IsNuclearSpace 𝕜 (DirectSum ℕ E) _ _ _ t₁ ∧
        @IsSchwartzSpace 𝕜 (DirectSum ℕ E) _ _ _ t₁) := by
    rintro t _ h₁ h₂ rfl H; exact H
  exact htrans _ _ _ _ htop_eq
    (StrictInductiveLimit.strictLF_nuclear_montel_complete_of_nuclear_frechet
      (DirectSum.finPiStep 𝕜 E) (DirectSum.finPiIncl 𝕜 E)
      (DirectSum.finPiIncl_comp_finPiStep 𝕜 E) (DirectSum.finPiIncl_cover 𝕜 E)
      (DirectSum.finPiIncl_injective 𝕜 E) (DirectSum.finPiStep_isInducing 𝕜 E))

end NuclearFrechetDirectSum

section ConcreteWitnesses

/-- **Intended-domain infinite-dimensional strict nuclear Montel LF-space witness**: taking the
space of rapidly decreasing sequences $s(\mathbb{N}) = \mathrm{KoetheSpace}\;\mathbb{K}\;\ell^1\;
\mathrm{rapidlyDecreasingMatrix}$ as each summand, $s(\mathbb{N})$ is itself an
infinite-dimensional nuclear Fréchet space, and the countable locally convex direct sum
`DirectSum ℕ (fun _ : ℕ ↦ s(ℕ))` is a nontrivial, infinite-dimensional, Hausdorff, complete,
quasi-complete, sequentially complete, barrelled, bornological, webbed, Montel, nuclear, and
Schwartz strict LF-space. -/
theorem rapidlyDecreasing_strictLF_nuclear_montel_complete (𝕜 : Type*) [RCLike 𝕜] :
    let S := KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix
    let D := DirectSum ℕ (fun _ : ℕ ↦ S)
    let tD := DirectSum.locallyConvexDirectSumTopology (fun _ : ℕ ↦ S)
    (¬ FiniteDimensional 𝕜 S ∧ IsFrechetSpace 𝕜 S ∧ IsNuclearSpace 𝕜 S) ∧
      Nontrivial D ∧
      ¬ FiniteDimensional 𝕜 D ∧
      @T2Space D tD ∧
      @CompleteSpace D (@IsTopologicalAddGroup.rightUniformSpace _ _ tD _) ∧
      @QuasiCompleteSpace 𝕜 D _ (@IsTopologicalAddGroup.rightUniformSpace _ _ tD _) _ _ ∧
      @SeqCompleteSpace D (@IsTopologicalAddGroup.rightUniformSpace _ _ tD _) ∧
      @BarrelledSpace 𝕜 D _ _ _ tD ∧
      @BornologicalSpace 𝕜 D _ _ _ tD ∧
      @WebbedSpace 𝕜 D _ _ _ _ tD ∧
      @MontelSpace 𝕜 D _ _ _ tD ∧
      @IsNuclearSpace 𝕜 D _ _ _ tD ∧
      @IsSchwartzSpace 𝕜 D _ _ _ tD := by
  let L := lp (fun _ : ℕ ↦ 𝕜) 1
  let S := KoetheSpace 𝕜 L rapidlyDecreasingMatrix
  let D := DirectSum ℕ (fun _ : ℕ ↦ S)
  obtain ⟨_, hS_nuc, hS_fr, _⟩ := KoetheSpace.isNuclearSpace_rapidlyDecreasing 𝕜 L
  have hS_inf : ¬ FiniteDimensional 𝕜 S := by
    intro hfin
    let evalFun : S →ₗ[𝕜] (ℕ → 𝕜) :=
      { toFun x := x, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    have hli : LinearIndependent 𝕜
        (fun n : ℕ ↦ KoetheSpace.single 𝕜 L rapidlyDecreasingMatrix n) := by
      apply LinearIndependent.of_comp evalFun
      have hcomp : evalFun ∘ (fun n : ℕ ↦ KoetheSpace.single 𝕜 L rapidlyDecreasingMatrix n) =
          fun n ↦ Pi.single n (1 : 𝕜) := by
        ext n k
        by_cases hk : k = n
        · subst hk; simp [evalFun]
        · simp [evalFun, hk]
      rw [hcomp]
      exact Pi.linearIndependent_single_one ℕ 𝕜
    have : Finite ℕ := hli.finite
    exact _root_.not_finite ℕ
  let e₀ : S := KoetheSpace.single 𝕜 L rapidlyDecreasingMatrix 0
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun z : S ↦ z 0) h
    simp [e₀] at h0
  have hD_nt : Nontrivial D := ⟨⟨0, DirectSum.lof 𝕜 ℕ (fun _ : ℕ ↦ S) 0 e₀, fun h ↦ by
    have h0 := congr_arg (fun z : D ↦ z 0) h
    simp only [DirectSum.zero_apply, ← DirectSum.single_eq_lof, DFinsupp.single_eq_same] at h0
    exact he₀_ne h0.symm⟩⟩
  have hlof_inj : Injective (DirectSum.lof 𝕜 ℕ (fun _ : ℕ ↦ S) 0) := fun x y h ↦ by
    have h0 := congr_arg (fun z : D ↦ z 0) h
    simpa [← DirectSum.single_eq_lof] using h0
  have hD_inf : ¬ FiniteDimensional 𝕜 D := fun hfin ↦
    hS_inf (FiniteDimensional.of_injective (DirectSum.lof 𝕜 ℕ (fun _ : ℕ ↦ S) 0) hlof_inj)
  exact ⟨⟨hS_inf, hS_fr, hS_nuc⟩, hD_nt, hD_inf,
    DirectSum.strictLF_nuclear_montel_complete_of_nuclear_frechet (𝕜 := 𝕜) (E := fun _ : ℕ ↦ S)⟩

end ConcreteWitnesses

end DirectSum

namespace WeightedLp2Inductive

/-- **Unified witness that a Hausdorff quotient of a strict LF-space need not be strict**:
1. The countable direct sum $D = \bigoplus_{n \in \mathbb{N}} \ell^2(\mathbb{N}; \mathbb{K})$ is a
   strict LF-space (Hausdorff, complete, quasi-complete, sequentially complete, barrelled,
   bornological, and webbed);
2. `WeightedLp2Inductive 𝕜` (equipped with `inductiveTopology 𝕜`) is nontrivial, Hausdorff, Montel,
   quasi-complete, sequentially complete, barrelled, bornological, and webbed, and is continuously
   linearly equivalent to the Hausdorff quotient $D / \ker(\mathrm{toModule})$ by a closed kernel;
3. Yet `WeightedLp2Inductive 𝕜` admits no countable exhaustion by topologically embedded Fréchet
   spaces. -/
theorem montel_quasiComplete_not_strictLF.{u} (𝕜 : Type u) [RCLike 𝕜] :
    let H := lp (fun _ : ℕ ↦ 𝕜) 2
    let D := DirectSum ℕ (fun _ : ℕ ↦ H)
    let tD := DirectSum.locallyConvexDirectSumTopology (fun _ : ℕ ↦ H)
    let tW := WeightedLp2Inductive.inductiveTopology 𝕜
    (@T2Space D tD ∧
      @CompleteSpace D (@IsTopologicalAddGroup.rightUniformSpace _ _ tD _) ∧
      @QuasiCompleteSpace 𝕜 D _ (@IsTopologicalAddGroup.rightUniformSpace _ _ tD _) _ _ ∧
      @SeqCompleteSpace D (@IsTopologicalAddGroup.rightUniformSpace _ _ tD _) ∧
      @BarrelledSpace 𝕜 D _ _ _ tD ∧
      @BornologicalSpace 𝕜 D _ _ _ tD ∧
      @WebbedSpace 𝕜 D _ _ _ _ tD) ∧
    (Nontrivial (WeightedLp2Inductive 𝕜) ∧
      @T2Space (WeightedLp2Inductive 𝕜) tW ∧
      @MontelSpace 𝕜 (WeightedLp2Inductive 𝕜) _ _ _ tW ∧
      @QuasiCompleteSpace 𝕜 (WeightedLp2Inductive 𝕜) _
        (@IsTopologicalAddGroup.rightUniformSpace _ _ tW _) _ _ ∧
      @SeqCompleteSpace (WeightedLp2Inductive 𝕜)
        (@IsTopologicalAddGroup.rightUniformSpace _ _ tW _) ∧
      @BarrelledSpace 𝕜 (WeightedLp2Inductive 𝕜) _ _ _ tW ∧
      @BornologicalSpace 𝕜 (WeightedLp2Inductive 𝕜) _ _ _ tW ∧
      @WebbedSpace 𝕜 (WeightedLp2Inductive 𝕜) _ _ _ _ tW ∧
      @IsClosed D tD
        (LinearMap.ker (DirectSum.toModule 𝕜 ℕ (WeightedLp2Inductive 𝕜) (incl 𝕜)) : Set D) ∧
      (let _ : TopologicalSpace D := tD
       T2Space (D ⧸ LinearMap.ker (DirectSum.toModule 𝕜 ℕ (WeightedLp2Inductive 𝕜) (incl 𝕜))))) ∧
    ¬ ∃ (G : ℕ → Type u)
      (_ : ∀ m, AddCommGroup (G m)) (_ : ∀ m, Module 𝕜 (G m))
      (_ : ∀ m, UniformSpace (G m)) (_ : ∀ m, IsFrechetSpace 𝕜 (G m))
      (j : ∀ m, G m →ₗ[𝕜] WeightedLp2Inductive 𝕜),
      (∀ m, @Topology.IsEmbedding (G m) (WeightedLp2Inductive 𝕜) _ tW (j m)) ∧
      (∀ x : WeightedLp2Inductive 𝕜, ∃ m : ℕ, ∃ y : G m, j m y = x) := by
  let H := lp (fun _ : ℕ ↦ 𝕜) 2
  have _ : IsFrechetSpace 𝕜 H := IsFrechetSpace.of_normed
  have hD_props :=
    DirectSum.strictLF_complete_of_isFrechetSpace (𝕜 := 𝕜) (E := fun _ : ℕ ↦ H)
  let _ : TopologicalSpace (WeightedLp2Inductive 𝕜) := inductiveTopology 𝕜
  let _ : UniformSpace (WeightedLp2Inductive 𝕜) :=
    IsTopologicalAddGroup.rightUniformSpace (WeightedLp2Inductive 𝕜)
  have _ : IsUniformAddGroup (WeightedLp2Inductive 𝕜) := isUniformAddGroup_of_addCommGroup
  have _ : ContinuousSMul 𝕜 (WeightedLp2Inductive 𝕜) :=
    TauCeti.FinalLocallyConvexTopology.continuousSMul (incl 𝕜)
  have hW_nt : Nontrivial (WeightedLp2Inductive 𝕜) := by
    let e0 : H := lp.single 2 0 (1 : 𝕜)
    refine ⟨⟨0, incl 𝕜 0 e0, fun h ↦ ?_⟩⟩
    have h0 := congr_arg (fun z : WeightedLp2Inductive 𝕜 ↦ (z : ℕ → 𝕜) 0) h
    simp [e0] at h0
  have hW_montel : MontelSpace 𝕜 (WeightedLp2Inductive 𝕜) :=
    ⟨fun s hs_cl hs_bdd ↦ hs_cl.closure_eq ▸ isCompact_closure_of_isVonNBounded 𝕜 hs_bdd⟩
  have hW_qc : QuasiCompleteSpace 𝕜 (WeightedLp2Inductive 𝕜) := QuasiCompleteSpace.of_montelSpace
  have hW_seq : SeqCompleteSpace (WeightedLp2Inductive 𝕜) :=
    QuasiCompleteSpace.toSeqCompleteSpace (𝕜 := 𝕜)
  have hW_bar : BarrelledSpace 𝕜 (WeightedLp2Inductive 𝕜) :=
    TauCeti.FinalLocallyConvexTopology.barrelledSpace_rclike (incl 𝕜)
  have hW_born : BornologicalSpace 𝕜 (WeightedLp2Inductive 𝕜) :=
    TauCeti.FinalLocallyConvexTopology.bornologicalSpace_rclike (incl 𝕜)
  have hW_web : WebbedSpace 𝕜 (WeightedLp2Inductive 𝕜) :=
    TauCeti.FinalLocallyConvexTopology.webbedSpace_of_isFrechetSpace (incl 𝕜) (incl_cover 𝕜)
  exact ⟨hD_props,
    ⟨hW_nt, t2Space 𝕜, hW_montel, hW_qc, hW_seq, hW_bar, hW_born, hW_web,
      isClosed_ker 𝕜, t2Space_quotient 𝕜⟩,
    not_exists_strictFrechetExhaustion 𝕜⟩

end WeightedLp2Inductive
