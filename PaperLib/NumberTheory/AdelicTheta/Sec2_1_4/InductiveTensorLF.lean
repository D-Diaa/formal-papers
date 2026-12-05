/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicTheta.Sec2_1_4.DirectSumLC
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Product Permanence, Inductive Tensor Products, and Strict Nuclear LF-Spaces

This module develops product permanence theorems, inductive tensor products, and strict nuclear
LF-spaces over `[RCLike 𝕜]`:

1. **CLE transfers and product permanence**: arbitrary products preserve nuclearity
   (`isNuclearSpace_pi`), the Montel property (`montelSpace_pi`), and barrelledness
   (`barrelledSpace_pi`), together with continuous linear equivalence transfer lemmas for Montel,
   barrelled, Fréchet spaces, and strong duals (`strongDualCongrCLE`).
2. **Inductive tensor product `InductiveTensor 𝕜 E W`**: the algebraic tensor product `E ⊗[𝕜] W`
   endowed with the finest locally convex topology making `⊗` separately continuous, its universal
   property (`InductiveTensor.continuous_lift_iff`), its identification with `DirectSumLC 𝕜 κ E`
   (`inductiveTensorEquivDirectSumCLE`), and functoriality (`InductiveTensor.mapCLM`,
   `InductiveTensor.congrCLE`).
3. **Strict nuclear LF-spaces `IsStrictNuclearLFSpace 𝕜 E`**: strict inductive limits of increasing
   exhausting sequences of nuclear Fréchet subspaces, instantiated on countable direct sums
   (`IsStrictNuclearLFSpace.of_directSumLC`) and invariant under continuous linear equivalences
   (`IsStrictNuclearLFSpace.of_continuousLinearEquiv`).

## Main declarations

- `NumberField.AdelicSchwartz.montelSpace_of_continuousLinearEquiv`,
  `NumberField.AdelicSchwartz.barrelledSpace_of_continuousLinearEquiv`,
  `NumberField.AdelicSchwartz.isFrechetSpace_of_continuousLinearEquiv`,
  `NumberField.AdelicSchwartz.strongDualCongrCLE`,
  `NumberField.AdelicSchwartz.montelSpace_pi`,
  `NumberField.AdelicSchwartz.isNuclearSpace_pi`,
  `NumberField.AdelicSchwartz.barrelledSpace_pi`
- `NumberField.AdelicSchwartz.InductiveTensor`,
  `NumberField.AdelicSchwartz.InductiveTensor.continuous_lift_iff`,
  `NumberField.AdelicSchwartz.inductiveTensorEquivDirectSumCLEOfCont`,
  `NumberField.AdelicSchwartz.inductiveTensorEquivDirectSumCLE`,
  `NumberField.AdelicSchwartz.InductiveTensor.mapCLM`,
  `NumberField.AdelicSchwartz.InductiveTensor.congrCLE`
- `NumberField.AdelicSchwartz.IsStrictNuclearLFSpace`,
  `NumberField.AdelicSchwartz.IsStrictNuclearLFSpace.of_directSumLC`,
  `NumberField.AdelicSchwartz.IsStrictNuclearLFSpace.of_continuousLinearEquiv`
-/

@[expose] public section

open Bornology Filter Function Set Topology UniformSpace
open scoped ComplexOrder NNReal TensorProduct Uniformity

namespace NumberField.AdelicSchwartz

/-! ### Part 1: CLE transfers and product permanence theorems -/

section CLETransfers

/-- The Montel property transfers along a continuous linear equivalence. -/
theorem montelSpace_of_continuousLinearEquiv {𝕜 E F : Type*} [NormedDivisionRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    [MontelSpace 𝕜 F] (e : E ≃L[𝕜] F) : MontelSpace 𝕜 E where
  heine_borel s hs_closed hs_bdd := by
    have hcomp : IsCompact (e '' s) :=
      MontelSpace.isCompact_of_isClosed_of_isVonNBounded 𝕜
        (e.toHomeomorph.isClosed_image.mpr hs_closed) (hs_bdd.image e.toContinuousLinearMap)
    have hpre : e.symm '' (e '' s) = s := by ext x; simp
    rw [← hpre]; exact hcomp.image e.symm.continuous

/-- Barrelledness transfers along a continuous linear equivalence. -/
theorem barrelledSpace_of_continuousLinearEquiv {𝕜 E F : Type*} [SeminormedRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    [BarrelledSpace 𝕜 F] (e : E ≃L[𝕜] F) : BarrelledSpace 𝕜 E where
  continuous_of_lowerSemicontinuous p hp := by
    have hcont : Continuous (p.comp e.symm.toLinearMap) :=
      Seminorm.continuous_of_lowerSemicontinuous _ (hp.comp e.symm.continuous)
    simpa [Function.comp_def] using hcont.comp e.continuous

/-- The Fréchet space property transfers along a continuous linear equivalence between uniform
additive groups. -/
theorem isFrechetSpace_of_continuousLinearEquiv {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    [AddCommGroup F] [Module 𝕜 F] [UniformSpace F]
    (hF : IsFrechetSpace 𝕜 F) (e : E ≃L[𝕜] F) : IsFrechetSpace 𝕜 E := by
  have := hF.isUniformAddGroup; have := hF.firstCountableTopology
  have := hF.t2Space; have := hF.completeSpace
  have hpoly : PolynormableSpace 𝕜 E :=
    (e.toHomeomorph.isInducing.withSeminorms
      (PolynormableSpace.withSeminorms 𝕜 F)).toPolynormableSpace
  have hfc : FirstCountableTopology E := e.toHomeomorph.isInducing.firstCountableTopology
  have ht2 : T2Space E := T2Space.of_injective_continuous e.injective e.continuous
  have hcomp : CompleteSpace E :=
    (UniformEquiv.mk e.toEquiv
      (uniformContinuous_of_continuousAt_zero e.toLinearMap.toAddMonoidHom
        e.continuous.continuousAt)
      (uniformContinuous_of_continuousAt_zero e.symm.toLinearMap.toAddMonoidHom
        e.symm.continuous.continuousAt)).completeSpace_iff.mpr inferInstance
  exact ⟨hpoly, inferInstance, hfc, ht2, hcomp⟩

section StrongDualCongr

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]

/-- Functorial strong dual equivalence induced by `e : E ≃L[𝕜] F`. -/
noncomputable def strongDualCongrCLE (e : E ≃L[𝕜] F) : StrongDual 𝕜 E ≃L[𝕜] StrongDual 𝕜 F :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.precomp 𝕜 e.symm.toContinuousLinearMap)
    (ContinuousLinearMap.precomp 𝕜 e.toContinuousLinearMap)
    (fun φ ↦ by ext x; simp) (fun ψ ↦ by ext y; simp)

@[simp] theorem strongDualCongrCLE_apply (e : E ≃L[𝕜] F) (φ : StrongDual 𝕜 E) (y : F) :
    strongDualCongrCLE e φ y = φ (e.symm y) := rfl

@[simp] theorem strongDualCongrCLE_symm_apply (e : E ≃L[𝕜] F) (ψ : StrongDual 𝕜 F) (x : E) :
    (strongDualCongrCLE e).symm ψ x = ψ (e x) := rfl

end StrongDualCongr

end CLETransfers

section ProductPermanence

/-- Arbitrary products of Montel spaces are Montel. -/
theorem montelSpace_pi {𝕜 κ : Type*} {D : κ → Type*} [NormedField 𝕜]
    [∀ k, AddCommGroup (D k)] [∀ k, Module 𝕜 (D k)] [∀ k, TopologicalSpace (D k)]
    [∀ k, T1Space (D k)] [∀ k, RegularSpace (D k)] [∀ k, ContinuousConstSMul 𝕜 (D k)]
    [∀ k, MontelSpace 𝕜 (D k)] : MontelSpace 𝕜 (∀ k : κ, D k) where
  heine_borel s hs_closed hs_bdd := by
    open scoped Pointwise in
    have hproj : ∀ k : κ, Bornology.IsVonNBounded 𝕜 ((fun x : ∀ j, D j ↦ x k) '' s) := fun k ↦ by
      intro V hV
      have hpre : (fun x : ∀ j, D j ↦ x k) ⁻¹' V ∈ 𝓝 (0 : ∀ j, D j) :=
        (continuous_apply k).continuousAt.preimage_mem_nhds (by simpa using hV)
      have habs : ∀ᶠ c : 𝕜 in cobounded 𝕜, s ⊆ c • ((fun x : ∀ j, D j ↦ x k) ⁻¹' V) :=
        hs_bdd hpre
      exact habs.mono fun c hc _ ⟨x, hx, hxk⟩ ↦ by
        rcases hc hx with ⟨y, hy, rfl⟩
        exact ⟨y k, hy, hxk⟩
    have hcomp : ∀ k : κ, IsCompact (closure ((fun x : ∀ j, D j ↦ x k) '' s)) := fun k ↦
      MontelSpace.isCompact_of_isClosed_of_isVonNBounded 𝕜 isClosed_closure
        (Bornology.IsVonNBounded.closure (hproj k))
    have hsub : s ⊆ Set.univ.pi fun k ↦ closure ((fun x : ∀ j, D j ↦ x k) '' s) :=
      fun x hx k _ ↦ subset_closure ⟨x, hx, rfl⟩
    exact (isCompact_univ_pi hcomp).of_isClosed_subset hs_closed hsub

/-- Nuclearity of a linear pullback into a finite `ℓ²` product of Hilbert spaces whose coordinate
maps factor nuclearly through a dominating seminorm. -/
private lemma mem_nuclearOperators_of_hilbertPi_factor {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E]
    {ι : Type*} [Fintype ι]
    {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]
    [∀ i, CompleteSpace (H i)]
    (φ : E →ₗ[𝕜] PiLp 2 H) (Q p : Seminorm 𝕜 E) (C : ℝ≥0)
    (hpH : p ≤ C • (normSeminorm 𝕜 (PiLp 2 H)).comp φ)
    (hHQ : (normSeminorm 𝕜 (PiLp 2 H)).comp φ ≤ Q)
    (Φ : Q.LocalCompletion →L[𝕜] PiLp 2 H)
    (hΦ_nuc : Φ ∈ TauCeti.nuclearOperators 𝕜 Q.LocalCompletion (PiLp 2 H))
    (hΦ_eq : ∀ x : E, Φ (Q.toLocalCompletion x) = φ x) :
    Seminorm.localLinking
        (hpH.trans fun x ↦ mul_le_mul_of_nonneg_left (hHQ x) C.2) ∈
      TauCeti.nuclearOperators 𝕜 Q.LocalCompletion p.LocalCompletion := by
  let Hfin := PiLp 2 H
  let Hsem : Seminorm 𝕜 E := (normSeminorm 𝕜 Hfin).comp φ
  have hp_le_Q : p ≤ C • Q := hpH.trans fun x ↦ mul_le_mul_of_nonneg_left (hHQ x) C.2
  let fH : Hsem.LocalCompletion →L[𝕜] Hfin := Hsem.localCompletionLift φ 1 fun x ↦ by simp [Hsem]
  let ιH : Hsem.LocalCompletion →ₗᵢ[𝕜] Hfin :=
    { toLinearMap := fH.toLinearMap
      norm_map' := fun z ↦ by
        induction z using Hsem.localCompletionInduction with
        | hclosed => exact isClosed_eq (continuous_norm.comp fH.continuous) continuous_norm
        | ih a => simp [fH, Hsem] }
  let K : Submodule 𝕜 Hfin := LinearMap.range ιH.toLinearMap
  have hK_closed : IsClosed (K : Set Hfin) := ιH.isometry.isClosedEmbedding.isClosed_range
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  let ιHK : Hsem.LocalCompletion →ₗᵢ[𝕜] K :=
    { toLinearMap := ιH.toLinearMap.codRestrict K fun z ↦ LinearMap.mem_range_self _ z
      norm_map' := fun z ↦ ιH.norm_map z }
  let eK : Hsem.LocalCompletion ≃ₗᵢ[𝕜] K :=
    LinearIsometryEquiv.ofSurjective ιHK fun ⟨_, z, hz⟩ ↦ ⟨z, Subtype.ext hz⟩
  let rH : Hfin →L[𝕜] Hsem.LocalCompletion :=
    eK.symm.toLinearIsometry.toContinuousLinearMap.comp K.orthogonalProjectionOnto
  have hrH_left : ∀ w : Hsem.LocalCompletion, rH (ιH w) = w := fun w ↦ by
    have hmem : ιH w ∈ K := ⟨w, rfl⟩
    have hproj : K.orthogonalProjectionOnto (ιH w) = ⟨ιH w, hmem⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨ιH w, hmem⟩
    have heKw : eK w = ⟨ιH w, hmem⟩ := Subtype.ext rfl
    change eK.symm (K.orthogonalProjectionOnto (ιH w)) = w
    rw [hproj, ← heKw, eK.symm_apply_apply]
  have hHQ_eq : Seminorm.localLinkingOfLe hHQ = rH.comp Φ := by
    ext z
    induction z using Q.localCompletionInduction with
    | hclosed =>
      exact isClosed_eq (Seminorm.localLinkingOfLe hHQ).continuous (rH.comp Φ).continuous
    | ih x =>
      have hι : ιH (Hsem.toLocalCompletion x) = φ x := by simp [ιH, fH]
      rw [Seminorm.localLinkingOfLe_apply_toLocalCompletion, ContinuousLinearMap.comp_apply,
        hΦ_eq x, ← hι, hrH_left]
  have hfac : Seminorm.localLinking hp_le_Q =
      (Seminorm.localLinking hpH).comp (Seminorm.localLinkingOfLe hHQ) := by
    ext z
    induction z using Q.localCompletionInduction with
    | hclosed =>
      exact isClosed_eq (Seminorm.localLinking hp_le_Q).continuous
        ((Seminorm.localLinking hpH).comp (Seminorm.localLinkingOfLe hHQ)).continuous
    | ih x =>
      rw [Seminorm.localLinking_apply_toLocalCompletion, ContinuousLinearMap.comp_apply,
        Seminorm.localLinkingOfLe_apply_toLocalCompletion,
        Seminorm.localLinking_apply_toLocalCompletion]
  rw [hfac, hHQ_eq]
  exact TauCeti.comp_left_mem_nuclearOperators _ (TauCeti.comp_left_mem_nuclearOperators _ hΦ_nuc)

/-- Arbitrary products of nuclear polynormable spaces over `[RCLike 𝕜]` are nuclear. -/
theorem isNuclearSpace_pi {𝕜 κ : Type*} {D : κ → Type*} [RCLike 𝕜]
    [∀ k, AddCommGroup (D k)] [∀ k, Module 𝕜 (D k)] [∀ k, TopologicalSpace (D k)]
    [∀ k, PolynormableSpace 𝕜 (D k)] [hN : ∀ k, IsNuclearSpace 𝕜 (D k)] :
    IsNuclearSpace 𝕜 (∀ k : κ, D k) := by
  classical
  have : ∀ k, IsTopologicalAddGroup (D k) := fun k ↦ PolynormableSpace.isTopologicalAddGroup 𝕜 (D k)
  rw [isNuclearSpace_iff_exists_smul]
  intro p hp
  let fam : SeminormFamily 𝕜 (∀ k, D k) (Σ k : κ, {r : Seminorm 𝕜 (D k) // Continuous r}) :=
    SeminormFamily.sigma fun k ↦
      SeminormFamily.comp (fun r : {r : Seminorm 𝕜 (D k) // Continuous r} ↦ r.1) (LinearMap.proj k)
  have hw : WithSeminorms fam :=
    withSeminorms_pi (fun k ↦ PolynormableSpace.withSeminorms 𝕜 (D k))
  obtain ⟨S, C, -, hp_le⟩ := Seminorm.bound_of_continuous hw p hp
  choose h hh_cont hh_hilb hi_le_h using fun i : S ↦ (hN i.1.1).exists_isHilbert_between i.1.2.2
  choose q hq_cont h_le_q hnuc using fun i : S ↦
    (hN i.1.1).exists_le_mem_nuclearOperators (h i) (hh_cont i)
  let _ : ∀ i : S, InnerProductSpace 𝕜 (h i).LocalCompletion :=
    fun i ↦ Seminorm.LocalCompletion.innerProductSpace (hh_hilb i)
  let Hfin := PiLp 2 (fun i : S ↦ (h i).LocalCompletion)
  let φH : (∀ k, D k) →ₗ[𝕜] Hfin :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i : S ↦ (h i).toLocalCompletion (x i.1.1)
      map_add' := fun x y ↦ by
        ext i
        change (h i).toLocalCompletion (x i.1.1 + y i.1.1) =
          (h i).toLocalCompletion (x i.1.1) + (h i).toLocalCompletion (y i.1.1)
        exact map_add _ _ _
      map_smul' := fun c x ↦ by
        ext i
        change (h i).toLocalCompletion (c • x i.1.1) = c • (h i).toLocalCompletion (x i.1.1)
        exact map_smul _ _ _ }
  let Hsem : Seminorm 𝕜 (∀ k, D k) := (normSeminorm 𝕜 Hfin).comp φH
  let Q : Seminorm 𝕜 (∀ k, D k) := ∑ i : S, (q i).comp (LinearMap.proj i.1.1)
  have hQ_apply : ∀ x, Q x = ∑ i : S, q i (x i.1.1) := fun x ↦ by simp [Q]
  have hQ_cont : Continuous Q := by
    have hfun : (Q : (∀ k, D k) → ℝ) = fun x ↦ ∑ i : S, q i (x i.1.1) := funext hQ_apply
    rw [hfun]
    exact continuous_finsetSum _ fun i _ ↦ (hq_cont i).comp (continuous_apply i.1.1)
  have hP_le_H : S.sup fam ≤ Hsem := by
    refine Finset.sup_le fun j hj x ↦ ?_
    calc fam j x = j.2.1 (x j.1) := rfl
      _ ≤ h ⟨j, hj⟩ (x j.1) := hi_le_h ⟨j, hj⟩ (x j.1)
      _ = ‖(φH x).ofLp ⟨j, hj⟩‖ := by simp [φH]
      _ ≤ ‖φH x‖ := PiLp.norm_apply_le (φH x) ⟨j, hj⟩
  let hSingle : ∀ i : S, (h i).LocalCompletion → Hfin :=
    fun i v ↦ PiLp.single (p := 2) (β := fun j : S ↦ (h j).LocalCompletion) i v
  have hH_le_Q : Hsem ≤ Q := fun x ↦ by
    have hdecomp : φH x = ∑ i : S, hSingle i ((h i).toLocalCompletion (x i.1.1)) := by
      ext i
      rw [show (∑ j : S, hSingle j ((h j).toLocalCompletion (x j.1.1))).ofLp i =
          ∑ j : S, (hSingle j ((h j).toLocalCompletion (x j.1.1))).ofLp i by
        rw [WithLp.ofLp_sum, Finset.sum_apply]]
      rw [Finset.sum_eq_single i]
      · simp [φH, hSingle]
      · intro j _ hji
        exact PiLp.single_eq_of_ne (p := 2) (β := fun l : S ↦ (h l).LocalCompletion)
          (Ne.symm hji) ((h j).toLocalCompletion (x j.1.1))
      · intro h; exact absurd (Finset.mem_univ i) h
    calc Hsem x = ‖φH x‖ := rfl
      _ ≤ ∑ i : S, ‖hSingle i ((h i).toLocalCompletion (x i.1.1))‖ := by
        rw [hdecomp]
        exact norm_sum_le Finset.univ (fun i : S ↦ hSingle i ((h i).toLocalCompletion (x i.1.1)))
      _ = ∑ i : S, h i (x i.1.1) := Finset.sum_congr rfl fun i _ ↦ by
        rw [PiLp.norm_single, Seminorm.norm_toLocalCompletion]
      _ ≤ ∑ i : S, q i (x i.1.1) := Finset.sum_le_sum fun i _ ↦ h_le_q i (x i.1.1)
      _ = Q x := (hQ_apply x).symm
  have hp_le_H : p ≤ C • Hsem := hp_le.trans fun x ↦ mul_le_mul_of_nonneg_left (hP_le_H x) C.2
  have hp_le_Q : p ≤ C • Q := hp_le_H.trans fun x ↦ mul_le_mul_of_nonneg_left (hH_le_Q x) C.2
  let π : ∀ i : S, Q.LocalCompletion →L[𝕜] (q i).LocalCompletion := fun i ↦
    Q.localCompletionLift ((q i).toLocalCompletion.comp (LinearMap.proj i.1.1)) 1 fun x ↦ by
      rw [one_mul, LinearMap.comp_apply, LinearMap.proj_apply, Seminorm.norm_toLocalCompletion,
        hQ_apply]
      exact Finset.single_le_sum (f := fun j : S ↦ q j (x j.1.1))
        (fun j _ ↦ apply_nonneg (q j) (x j.1.1)) (Finset.mem_univ i)
  let emb : ∀ i : S, (h i).LocalCompletion →L[𝕜] Hfin := fun i ↦
    LinearMap.mkContinuous
      { toFun := fun v ↦ hSingle i v
        map_add' := fun a b ↦ by
          ext j
          change (hSingle i (a + b)).ofLp j = (hSingle i a).ofLp j + (hSingle i b).ofLp j
          by_cases hji : j = i
          · subst hji; simp [hSingle]
          · simp [hSingle, PiLp.single_eq_of_ne (p := 2) hji]
        map_smul' := fun c a ↦ by
          ext j
          change (hSingle i (c • a)).ofLp j = c • (hSingle i a).ofLp j
          by_cases hji : j = i
          · subst hji; simp [hSingle]
          · simp [hSingle, PiLp.single_eq_of_ne (p := 2) hji] }
      1 (fun v ↦ by
        rw [one_mul]
        exact (PiLp.norm_single (p := 2) (β := fun j : S ↦ (h j).LocalCompletion) i v).le)
  let Φ : Q.LocalCompletion →L[𝕜] Hfin :=
    ∑ i : S, (emb i).comp ((Seminorm.localLinkingOfLe (h_le_q i)).comp (π i))
  have hΦ_nuc : Φ ∈ TauCeti.nuclearOperators 𝕜 Q.LocalCompletion Hfin :=
    Submodule.sum_mem _ fun i _ ↦
      TauCeti.comp_left_mem_nuclearOperators _ (TauCeti.comp_right_mem_nuclearOperators (hnuc i) _)
  have hΦ_eq : ∀ x : ∀ k, D k, Φ (Q.toLocalCompletion x) = φH x := fun x ↦ by
    ext i
    have hΦ_eval : Φ (Q.toLocalCompletion x) =
        ∑ j : S, hSingle j ((h j).toLocalCompletion (x j.1.1)) := by
      simp only [Φ, emb, π, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.comp_apply, Seminorm.localCompletionLift_apply_toLocalCompletion,
        LinearMap.comp_apply, LinearMap.proj_apply,
        Seminorm.localLinkingOfLe_apply_toLocalCompletion, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
    rw [hΦ_eval, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · simp [φH, hSingle]
    · intro j _ hji
      exact PiLp.single_eq_of_ne (p := 2) (β := fun l : S ↦ (h l).LocalCompletion)
        (Ne.symm hji) ((h j).toLocalCompletion (x j.1.1))
    · intro h; exact absurd (Finset.mem_univ i) h
  exact ⟨Q, hQ_cont, C, hp_le_Q,
    mem_nuclearOperators_of_hilbertPi_factor φH Q p C hp_le_H hH_le_Q Φ hΦ_nuc hΦ_eq⟩

/-- Arbitrary products of barrelled spaces over `[RCLike 𝕜]` are barrelled. -/
theorem barrelledSpace_pi {𝕜 κ : Type*} {D : κ → Type*} [RCLike 𝕜]
    [∀ k, AddCommGroup (D k)] [∀ k, Module 𝕜 (D k)] [∀ k, TopologicalSpace (D k)]
    [∀ k, IsTopologicalAddGroup (D k)] [∀ k, ContinuousSMul 𝕜 (D k)]
    [∀ k, BarrelledSpace 𝕜 (D k)] : BarrelledSpace 𝕜 (∀ k : κ, D k) where
  continuous_of_lowerSemicontinuous p hp := by
    classical
    let S : Set κ := {k | ∃ v : D k, p (Pi.single k v) ≠ 0}
    have hS_fin : S.Finite := by
      by_contra hinf
      have : Infinite S := Set.infinite_coe_iff.mpr hinf
      let k : ℕ → κ := fun n ↦ (Infinite.natEmbedding S n).1
      have hk_inj : Injective k := Subtype.val_injective.comp (Infinite.natEmbedding S).injective
      have hkS : ∀ n, k n ∈ S := fun n ↦ (Infinite.natEmbedding S n).2
      choose v₀ hv₀ using fun n ↦ hkS n
      let v : ∀ n : ℕ, D (k n) := fun n ↦
        (((n + 1 : ℝ) / p (Pi.single (k n) (v₀ n)) : ℝ) : 𝕜) • v₀ n
      have hpv : ∀ n : ℕ, p (Pi.single (k n) (v n)) = n + 1 := fun n ↦ by
        have hpos : 0 < p (Pi.single (k n) (v₀ n)) :=
          lt_of_le_of_ne (apply_nonneg p _) (Ne.symm (hv₀ n))
        have hsing : Pi.single (k n) (v n) =
            (((n + 1 : ℝ) / p (Pi.single (k n) (v₀ n)) : ℝ) : 𝕜) • Pi.single (k n) (v₀ n) := by
          ext j; by_cases h : j = k n
          · subst h; simp [v]
          · simp [Pi.single_eq_of_ne h]
        rw [hsing, map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (by positivity),
          div_mul_cancel₀ _ hpos.ne']
      let mkCoord : ∀ {j₁ j₂ : κ} (_ : j₁ = j₂) (n : ℕ) (w : D j₁),
          lp (fun _ : ℕ ↦ 𝕜) ⊤ →ₗ[𝕜] D j₂ := fun {j₁ j₂} hj n w ↦
        hj ▸ ({ toFun := fun a ↦ a n • w
                map_add' := fun a b ↦ add_smul (a n) (b n) w
                map_smul' := fun c a ↦ by
                  change (c * a n) • w = c • (a n • w)
                  exact mul_smul c (a n) w } : lp (fun _ : ℕ ↦ 𝕜) ⊤ →ₗ[𝕜] D j₁)
      have hmkCoord_cont : ∀ {j₁ j₂ : κ} (hj : j₁ = j₂) (n : ℕ) (w : D j₁),
          Continuous (mkCoord hj n w) := by
        rintro j₁ _ rfl n w
        have heval : Continuous (fun a : lp (fun _ : ℕ ↦ 𝕜) ⊤ ↦ a n) :=
          (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
            simpa [dist_eq_norm] using
              lp.norm_apply_le_norm ENNReal.top_ne_zero (a - b) n).continuous
        exact heval.smul continuous_const
      let coord : ∀ j : κ, lp (fun _ : ℕ ↦ 𝕜) ⊤ →ₗ[𝕜] D j := fun j ↦
        if h : ∃ n : ℕ, k n = j then mkCoord h.choose_spec h.choose (v h.choose) else 0
      let ψ : lp (fun _ : ℕ ↦ 𝕜) ⊤ →ₗ[𝕜] (∀ j : κ, D j) := LinearMap.pi coord
      have hψ_cont : Continuous ψ := continuous_pi fun j ↦ by
        change Continuous (coord j); dsimp only [coord]
        split_ifs with h
        · exact hmkCoord_cont h.choose_spec h.choose (v h.choose)
        · exact continuous_const
      have hpψ_cont : Continuous (p.comp ψ) :=
        Seminorm.continuous_of_lowerSemicontinuous _ (hp.comp hψ_cont)
      obtain ⟨C, -, hC⟩ := Seminorm.bound_of_continuous_normedSpace (p.comp ψ) hpψ_cont
      obtain ⟨n, hn⟩ := exists_nat_gt (C : ℝ)
      let a : lp (fun _ : ℕ ↦ 𝕜) ⊤ := lp.single ⊤ n (1 : 𝕜)
      have hψa : ψ a = Pi.single (k n) (v n) := by
        ext j; change coord j a = Pi.single (k n) (v n) j; dsimp only [coord]
        split_ifs with h
        · have heq : ∀ {j' : κ} (hj : k h.choose = j'),
              mkCoord hj h.choose (v h.choose) a = Pi.single (k n) (v n) j' := by
            rintro _ rfl
            by_cases hmn : h.choose = n
            · subst hmn
              change a h.choose • v h.choose = Pi.single (k h.choose) (v h.choose) (k h.choose)
              have ha_val : a h.choose = 1 := by simp [a]
              rw [ha_val, one_smul, Pi.single_eq_same]
            · have hneq : k h.choose ≠ k n := fun h' ↦ hmn (hk_inj h')
              change a h.choose • v h.choose = Pi.single (k n) (v n) (k h.choose)
              have ha_val : a h.choose = 0 := by simp [a, hmn]
              rw [ha_val, zero_smul, Pi.single_eq_of_ne hneq]
          exact heq h.choose_spec
        · exact (Pi.single_eq_of_ne (fun h' ↦ h ⟨n, h'.symm⟩) (v n)).symm
      have ha_norm : ‖a‖ = 1 := by simp [a]
      have h1 := hC a
      simp only [Seminorm.comp_apply, hψa, hpv n, ha_norm, mul_one] at h1
      linarith
    let F₀ : Finset κ := hS_fin.toFinset
    have hp_zero : ∀ z : ∀ k, D k, (∀ k ∈ F₀, z k = 0) → p z = 0 := fun z hz ↦ by
      have htend : Tendsto (fun F : Finset κ ↦ ∑ k ∈ F, Pi.single (M := D) k (z k))
          atTop (𝓝 z) := by
        rw [tendsto_pi_nhds]; intro j
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop ({j} : Finset κ)] with F hF
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
        · intro h; exact absurd (Finset.singleton_subset_iff.mp hF) h
      have hle0 : ∀ F : Finset κ, p (∑ k ∈ F, Pi.single (M := D) k (z k)) ≤ 0 := fun F ↦ by
        refine (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) F _).trans ?_
        refine (Finset.sum_eq_zero fun k _ ↦ ?_).le
        by_cases hk : k ∈ F₀
        · rw [hz k hk, Pi.single_zero, map_zero]
        · by_contra hne; exact hk (hS_fin.mem_toFinset.mpr ⟨z k, hne⟩)
      exact le_antisymm ((hp.isClosed_preimage 0).mem_of_tendsto htend
        (Eventually.of_forall hle0)) (apply_nonneg p z)
    let Q : Seminorm 𝕜 (∀ k, D k) :=
      ∑ k ∈ F₀, (p.comp (LinearMap.single 𝕜 D k)).comp (LinearMap.proj k)
    have hQ_cont : Continuous Q := by
      have hfun : (Q : (∀ k, D k) → ℝ) = fun x ↦ ∑ k ∈ F₀, p (Pi.single k (x k)) := by
        ext x; simp [Q]
      rw [hfun]
      refine continuous_finsetSum F₀ fun k _ ↦ ?_
      have hcomp_cont : Continuous (p.comp (LinearMap.single 𝕜 D k)) :=
        Seminorm.continuous_of_lowerSemicontinuous _
          (hp.comp (ContinuousLinearMap.single (R := 𝕜) (φ := D) k).continuous)
      exact hcomp_cont.comp (continuous_apply k)
    have hpQ : p ≤ Q := fun x ↦ by
      let xF : ∀ k, D k := ∑ k ∈ F₀, Pi.single (M := D) k (x k)
      have hz : p (x - xF) = 0 := hp_zero (x - xF) fun k hk ↦ by
        simp only [Pi.sub_apply, xF, Finset.sum_apply]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [Pi.single_eq_of_ne (Ne.symm hjk)]
        · intro h; exact absurd hk h
      calc p x = p (xF + (x - xF)) := by rw [add_sub_cancel]
        _ ≤ p xF + p (x - xF) := map_add_le_add p _ _
        _ = p xF := by rw [hz, add_zero]
        _ ≤ ∑ k ∈ F₀, p (Pi.single (M := D) k (x k)) :=
            Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) F₀ _
        _ = Q x := by simp [Q]
    exact Seminorm.continuous_of_le hQ_cont hpQ

end ProductPermanence

/-! ### Part 2: Inductive tensor product `InductiveTensor` -/

/-- The inductive tensor product of topological vector spaces `E` and `W` over `𝕜`: the algebraic
tensor product `E ⊗[𝕜] W` equipped with the finest locally convex topology making `⊗` separately
continuous. -/
@[ext]
structure InductiveTensor (𝕜 : Type*) (E : Type*) (W : Type*)
    [CommSemiring 𝕜] [AddCommMonoid E] [AddCommMonoid W] [Module 𝕜 E] [Module 𝕜 W] where
  /-- The underlying algebraic tensor in `E ⊗[𝕜] W`. -/
  toTensorProduct : E ⊗[𝕜] W

namespace InductiveTensor

section Algebra

variable {𝕜 E W : Type*} [CommRing 𝕜] [AddCommGroup E] [AddCommGroup W]
  [Module 𝕜 E] [Module 𝕜 W]

/-- Additive commutative group structure on `InductiveTensor 𝕜 E W`. -/
instance instAddCommGroup : AddCommGroup (InductiveTensor 𝕜 E W) :=
  Equiv.addCommGroup
    (show InductiveTensor 𝕜 E W ≃ (E ⊗[𝕜] W) from ⟨toTensorProduct, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩)

/-- Module structure on `InductiveTensor 𝕜 E W` for any semiring `R` acting compatibly on `E`. -/
instance instModule {R : Type*} [Semiring R] [Module R E] [SMulCommClass 𝕜 R E] :
    Module R (InductiveTensor 𝕜 E W) where
  smul c x := ⟨c • x.toTensorProduct⟩
  one_smul x := InductiveTensor.ext (one_smul R x.toTensorProduct)
  mul_smul c₁ c₂ x := InductiveTensor.ext (mul_smul c₁ c₂ x.toTensorProduct)
  smul_zero c := InductiveTensor.ext (smul_zero c)
  smul_add c x y := InductiveTensor.ext (smul_add c x.toTensorProduct y.toTensorProduct)
  add_smul c₁ c₂ x := InductiveTensor.ext (add_smul c₁ c₂ x.toTensorProduct)
  zero_smul x := InductiveTensor.ext (zero_smul R x.toTensorProduct)

/-- Scalar tower compatibility on `InductiveTensor 𝕜 E W`. -/
instance instIsScalarTower {R S : Type*} [Semiring R] [Semiring S] [SMul R S]
    [Module R E] [Module S E] [SMulCommClass 𝕜 R E] [SMulCommClass 𝕜 S E]
    [IsScalarTower R S E] : IsScalarTower R S (InductiveTensor 𝕜 E W) where
  smul_assoc r s x := InductiveTensor.ext (smul_assoc r s x.toTensorProduct)

@[simp] theorem toTensorProduct_zero : (0 : InductiveTensor 𝕜 E W).toTensorProduct = 0 := rfl

@[simp] theorem toTensorProduct_add (x y : InductiveTensor 𝕜 E W) :
    (x + y).toTensorProduct = x.toTensorProduct + y.toTensorProduct := rfl

@[simp] theorem toTensorProduct_neg (x : InductiveTensor 𝕜 E W) :
    (-x).toTensorProduct = -x.toTensorProduct := rfl

@[simp] theorem toTensorProduct_sub (x y : InductiveTensor 𝕜 E W) :
    (x - y).toTensorProduct = x.toTensorProduct - y.toTensorProduct := rfl

@[simp] theorem toTensorProduct_smul {R : Type*} [Semiring R] [Module R E] [SMulCommClass 𝕜 R E]
    (c : R) (x : InductiveTensor 𝕜 E W) : (c • x).toTensorProduct = c • x.toTensorProduct := rfl

/-- Canonical `𝕜`-linear equivalence `InductiveTensor 𝕜 E W ≃ₗ[𝕜] (E ⊗[𝕜] W)`. -/
def equiv : InductiveTensor 𝕜 E W ≃ₗ[𝕜] (E ⊗[𝕜] W) where
  toFun := toTensorProduct
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem equiv_apply (t : InductiveTensor 𝕜 E W) : equiv t = t.toTensorProduct := rfl

@[simp] theorem equiv_symm_apply (t : E ⊗[𝕜] W) : (equiv (𝕜 := 𝕜)).symm t = ⟨t⟩ := rfl

/-- Pure tensor `x ⊗ₜ y` in `InductiveTensor 𝕜 E W`. -/
def tmul (x : E) (y : W) : InductiveTensor 𝕜 E W := ⟨x ⊗ₜ[𝕜] y⟩

@[simp] theorem toTensorProduct_tmul (x : E) (y : W) :
    (tmul (𝕜 := 𝕜) x y).toTensorProduct = x ⊗ₜ[𝕜] y := rfl

/-- Left slice map `x ↦ tmul x y` into `InductiveTensor 𝕜 E W`. -/
def tmulLeft (y : W) : E →ₗ[𝕜] InductiveTensor 𝕜 E W where
  toFun x := tmul x y
  map_add' x₁ x₂ := InductiveTensor.ext (TensorProduct.add_tmul x₁ x₂ y)
  map_smul' c x := InductiveTensor.ext (TensorProduct.smul_tmul' c x y)

@[simp] theorem tmulLeft_apply (y : W) (x : E) :
    tmulLeft (𝕜 := 𝕜) y x = tmul (𝕜 := 𝕜) x y := rfl

/-- Right slice map `y ↦ tmul x y` into `InductiveTensor 𝕜 E W`. -/
def tmulRight (x : E) : W →ₗ[𝕜] InductiveTensor 𝕜 E W where
  toFun y := tmul x y
  map_add' y₁ y₂ := InductiveTensor.ext (TensorProduct.tmul_add x y₁ y₂)
  map_smul' c y := InductiveTensor.ext (TensorProduct.tmul_smul c x y)

@[simp] theorem tmulRight_apply (x : E) (y : W) :
    tmulRight (𝕜 := 𝕜) x y = tmul (𝕜 := 𝕜) x y := rfl

end Algebra

section SliceTopology

universe u v

/-- Carrier family for the slice generators of `InductiveTensor 𝕜 E W`, lifting `E` and `W` to a
common universe `max u v`. -/
def sliceCarrier (E : Type u) (W : Type v) : W ⊕ E → Type (max u v)
  | Sum.inl _ => ULift.{v, u} E
  | Sum.inr _ => ULift.{u, v} W

/-- Additive commutative group structure on `sliceCarrier E W i`. -/
instance instSliceAddCommGroup {E : Type u} {W : Type v} [AddCommGroup E] [AddCommGroup W] :
    ∀ i : W ⊕ E, AddCommGroup (sliceCarrier E W i)
  | Sum.inl _ => Equiv.addCommGroup Equiv.ulift
  | Sum.inr _ => Equiv.addCommGroup Equiv.ulift

/-- Module structure on `sliceCarrier E W i`. -/
instance instSliceModule {R : Type*} {E : Type u} {W : Type v} [Semiring R] [AddCommGroup E]
    [AddCommGroup W] [Module R E] [Module R W] : ∀ i : W ⊕ E, Module R (sliceCarrier E W i)
  | Sum.inl _ =>
      { smul := fun c x ↦ ULift.up (c • x.down)
        one_smul := fun _ ↦ congrArg ULift.up (one_smul R _)
        mul_smul := fun _ _ _ ↦ congrArg ULift.up (mul_smul _ _ _)
        smul_zero := fun _ ↦ congrArg ULift.up (smul_zero _)
        smul_add := fun _ _ _ ↦ congrArg ULift.up (smul_add _ _ _)
        add_smul := fun _ _ _ ↦ congrArg ULift.up (add_smul _ _ _)
        zero_smul := fun _ ↦ congrArg ULift.up (zero_smul R _) }
  | Sum.inr _ =>
      { smul := fun c x ↦ ULift.up (c • x.down)
        one_smul := fun _ ↦ congrArg ULift.up (one_smul R _)
        mul_smul := fun _ _ _ ↦ congrArg ULift.up (mul_smul _ _ _)
        smul_zero := fun _ ↦ congrArg ULift.up (smul_zero _)
        smul_add := fun _ _ _ ↦ congrArg ULift.up (smul_add _ _ _)
        add_smul := fun _ _ _ ↦ congrArg ULift.up (add_smul _ _ _)
        zero_smul := fun _ ↦ congrArg ULift.up (zero_smul R _) }

/-- Scalar tower compatibility on `sliceCarrier E W i`. -/
instance instSliceScalarTower {R S : Type*} {E : Type u} {W : Type v} [Semiring R] [Semiring S]
    [SMul R S] [AddCommGroup E] [AddCommGroup W] [Module R E] [Module S E] [Module R W]
    [Module S W] [IsScalarTower R S E] [IsScalarTower R S W] :
    ∀ i : W ⊕ E, IsScalarTower R S (sliceCarrier E W i)
  | Sum.inl _ => ⟨fun _ _ _ ↦ congrArg ULift.up (smul_assoc _ _ _)⟩
  | Sum.inr _ => ⟨fun _ _ _ ↦ congrArg ULift.up (smul_assoc _ _ _)⟩

/-- Topology on `sliceCarrier E W i`. -/
instance instSliceTop {E : Type u} {W : Type v} [TopologicalSpace E] [TopologicalSpace W] :
    ∀ i : W ⊕ E, TopologicalSpace (sliceCarrier E W i)
  | Sum.inl _ => ULift.topologicalSpace
  | Sum.inr _ => ULift.topologicalSpace

/-- Continuous scalar multiplication on `sliceCarrier E W i`. -/
instance instSliceContSMul {R : Type*} {E : Type u} {W : Type v} [Semiring R] [TopologicalSpace R]
    [AddCommGroup E] [AddCommGroup W] [Module R E] [Module R W] [TopologicalSpace E]
    [TopologicalSpace W] [ContinuousSMul R E] [ContinuousSMul R W] :
    ∀ i : W ⊕ E, ContinuousSMul R (sliceCarrier E W i)
  | Sum.inl _ =>
      ⟨continuous_uliftUp.comp (continuous_fst.smul (continuous_uliftDown.comp continuous_snd))⟩
  | Sum.inr _ =>
      ⟨continuous_uliftUp.comp (continuous_fst.smul (continuous_uliftDown.comp continuous_snd))⟩

/-- Generating slice family for `InductiveTensor 𝕜 E W`. -/
def sliceFamily (𝕜 : Type*) (E : Type u) (W : Type v) [CommRing 𝕜] [AddCommGroup E]
    [AddCommGroup W] [Module 𝕜 E] [Module 𝕜 W] :
    ∀ i : W ⊕ E, sliceCarrier E W i →ₗ[𝕜] InductiveTensor 𝕜 E W
  | Sum.inl y =>
      { toFun := fun x ↦ tmul (𝕜 := 𝕜) x.down y
        map_add' := fun x₁ x₂ ↦ InductiveTensor.ext (TensorProduct.add_tmul x₁.down x₂.down y)
        map_smul' := fun c x ↦ InductiveTensor.ext (TensorProduct.smul_tmul' c x.down y) }
  | Sum.inr x =>
      { toFun := fun y ↦ tmul (𝕜 := 𝕜) x y.down
        map_add' := fun y₁ y₂ ↦ InductiveTensor.ext (TensorProduct.tmul_add x y₁.down y₂.down)
        map_smul' := fun c y ↦ InductiveTensor.ext (TensorProduct.tmul_smul c x y.down) }

section Topology

variable {𝕜 : Type*} {E : Type u} {W : Type v} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
  [AddCommGroup W] [Module 𝕜 W] [Module ℝ W] [IsScalarTower ℝ 𝕜 W] [TopologicalSpace W]

/-- The inductive tensor product topology: the finest locally convex topology on
`InductiveTensor 𝕜 E W` making all slices `tmulLeft y` and `tmulRight x` continuous. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (InductiveTensor 𝕜 E W) :=
  let _ : SMulCommClass 𝕜 ℝ E := SMulCommClass.symm ℝ 𝕜 E
  TauCeti.finalLocallyConvexTopology (fun i : W ⊕ E ↦ (sliceFamily 𝕜 E W i).restrictScalars ℝ)

/-- `InductiveTensor 𝕜 E W` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (InductiveTensor 𝕜 E W) :=
  let _ : SMulCommClass 𝕜 ℝ E := SMulCommClass.symm ℝ 𝕜 E
  inferInstanceAs (@IsTopologicalAddGroup (InductiveTensor 𝕜 E W)
    (TauCeti.finalLocallyConvexTopology
      (fun i : W ⊕ E ↦ (sliceFamily 𝕜 E W i).restrictScalars ℝ)) _)

/-- Right uniform structure on `InductiveTensor 𝕜 E W` compatible with its topology. -/
noncomputable instance instUniformSpace : UniformSpace (InductiveTensor 𝕜 E W) :=
  IsTopologicalAddGroup.rightUniformSpace (InductiveTensor 𝕜 E W)

/-- `InductiveTensor 𝕜 E W` is a uniform additive group. -/
instance instIsUniformAddGroup : IsUniformAddGroup (InductiveTensor 𝕜 E W) :=
  @isUniformAddGroup_of_addCommGroup (InductiveTensor 𝕜 E W) _ instTopologicalSpace
    instIsTopologicalAddGroup

/-- Continuous real scalar multiplication on `InductiveTensor 𝕜 E W`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (InductiveTensor 𝕜 E W) :=
  let _ : SMulCommClass 𝕜 ℝ E := SMulCommClass.symm ℝ 𝕜 E
  inferInstanceAs (@ContinuousSMul ℝ (InductiveTensor 𝕜 E W) _ _
    (TauCeti.finalLocallyConvexTopology
      (fun i : W ⊕ E ↦ (sliceFamily 𝕜 E W i).restrictScalars ℝ)))

/-- Real local convexity of `InductiveTensor 𝕜 E W`. -/
instance instLocallyConvexSpaceReal : LocallyConvexSpace ℝ (InductiveTensor 𝕜 E W) :=
  let _ : SMulCommClass 𝕜 ℝ E := SMulCommClass.symm ℝ 𝕜 E
  inferInstanceAs (@LocallyConvexSpace ℝ (InductiveTensor 𝕜 E W) _ _ _ _
    (TauCeti.finalLocallyConvexTopology
      (fun i : W ⊕ E ↦ (sliceFamily 𝕜 E W i).restrictScalars ℝ)))

/-- `𝕜`-local convexity of `InductiveTensor 𝕜 E W`. -/
instance instLocallyConvexSpace : LocallyConvexSpace 𝕜 (InductiveTensor 𝕜 E W) :=
  let _ : SMulCommClass 𝕜 ℝ E := SMulCommClass.symm ℝ 𝕜 E
  TauCeti.FinalLocallyConvexTopology.locallyConvexSpace (sliceFamily 𝕜 E W)

/-- Continuous `𝕜`-scalar multiplication on `InductiveTensor 𝕜 E W`. -/
instance instContinuousSMul [ContinuousSMul 𝕜 E] [ContinuousSMul 𝕜 W] :
    ContinuousSMul 𝕜 (InductiveTensor 𝕜 E W) :=
  let _ : SMulCommClass 𝕜 ℝ E := SMulCommClass.symm ℝ 𝕜 E
  TauCeti.FinalLocallyConvexTopology.continuousSMul (sliceFamily 𝕜 E W)

/-- `InductiveTensor 𝕜 E W` is polynormable over `𝕜`. -/
instance instPolynormableSpace [ContinuousSMul 𝕜 E] [ContinuousSMul 𝕜 W] :
    PolynormableSpace 𝕜 (InductiveTensor 𝕜 E W) :=
  let _ : SMulCommClass 𝕜 ℝ E := SMulCommClass.symm ℝ 𝕜 E
  TauCeti.FinalLocallyConvexTopology.polynormableSpace (sliceFamily 𝕜 E W)

/-- Each left slice `tmulLeft y` is continuous. -/
theorem continuous_tmulLeft (y : W) : Continuous (tmulLeft (𝕜 := 𝕜) (E := E) y) := by
  let _ : SMulCommClass 𝕜 ℝ E := SMulCommClass.symm ℝ 𝕜 E
  have h := TauCeti.FinalLocallyConvexTopology.continuous
    (fun i : W ⊕ E ↦ (sliceFamily 𝕜 E W i).restrictScalars ℝ) (Sum.inl y)
  exact h.comp continuous_uliftUp

/-- Each right slice `tmulRight x` is continuous. -/
theorem continuous_tmulRight (x : E) : Continuous (tmulRight (𝕜 := 𝕜) (W := W) x) := by
  let _ : SMulCommClass 𝕜 ℝ E := SMulCommClass.symm ℝ 𝕜 E
  have h := TauCeti.FinalLocallyConvexTopology.continuous
    (fun i : W ⊕ E ↦ (sliceFamily 𝕜 E W i).restrictScalars ℝ) (Sum.inr x)
  exact h.comp continuous_uliftUp

/-- **Universal property of `InductiveTensor 𝕜 E W`**: a bilinear map `B : E →ₗ[𝕜] W →ₗ[𝕜] G`
into a locally convex space `G` induces a continuous linear map on `InductiveTensor 𝕜 E W` if and
only if `B` is separately continuous in both variables. -/
theorem continuous_lift_iff {G : Type*} [AddCommGroup G] [Module 𝕜 G] [Module ℝ G]
    [IsScalarTower ℝ 𝕜 G] [TopologicalSpace G] [IsTopologicalAddGroup G] [ContinuousSMul ℝ G]
    [LocallyConvexSpace ℝ G] (B : E →ₗ[𝕜] W →ₗ[𝕜] G) :
    Continuous ((TensorProduct.lift B).comp (equiv (𝕜 := 𝕜)).toLinearMap) ↔
      (∀ y : W, Continuous (fun x : E ↦ B x y)) ∧ (∀ x : E, Continuous (fun y : W ↦ B x y)) := by
  let _ : SMulCommClass 𝕜 ℝ E := SMulCommClass.symm ℝ 𝕜 E
  change @Continuous (InductiveTensor 𝕜 E W) G
      (TauCeti.finalLocallyConvexTopology
        (fun i : W ⊕ E ↦ (sliceFamily 𝕜 E W i).restrictScalars ℝ)) inferInstance
      ((TensorProduct.lift B).comp (equiv (𝕜 := 𝕜)).toLinearMap) ↔ _
  rw [TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp, Sum.forall]
  constructor
  · rintro ⟨hL, hR⟩
    exact ⟨fun y ↦ (hL y).comp continuous_uliftUp, fun x ↦ (hR x).comp continuous_uliftUp⟩
  · rintro ⟨hL, hR⟩
    exact ⟨fun y ↦ (hL y).comp continuous_uliftDown, fun x ↦ (hR x).comp continuous_uliftDown⟩

end Topology

end SliceTopology

section MapCongr

variable {𝕜 E₁ E₂ W₁ W₂ : Type*} [RCLike 𝕜]
  [AddCommGroup E₁] [Module 𝕜 E₁] [Module ℝ E₁] [IsScalarTower ℝ 𝕜 E₁] [TopologicalSpace E₁]
  [AddCommGroup E₂] [Module 𝕜 E₂] [Module ℝ E₂] [IsScalarTower ℝ 𝕜 E₂] [TopologicalSpace E₂]
  [AddCommGroup W₁] [Module 𝕜 W₁] [Module ℝ W₁] [IsScalarTower ℝ 𝕜 W₁] [TopologicalSpace W₁]
  [AddCommGroup W₂] [Module 𝕜 W₂] [Module ℝ W₂] [IsScalarTower ℝ 𝕜 W₂] [TopologicalSpace W₂]

/-- Functorial continuous linear map `InductiveTensor 𝕜 E₁ W₁ →L[𝕜] InductiveTensor 𝕜 E₂ W₂`
induced by continuous linear maps `f : E₁ →L[𝕜] E₂` and `g : W₁ →L[𝕜] W₂`. -/
noncomputable def mapCLM (f : E₁ →L[𝕜] E₂) (g : W₁ →L[𝕜] W₂) :
    InductiveTensor 𝕜 E₁ W₁ →L[𝕜] InductiveTensor 𝕜 E₂ W₂ :=
  let _ : SMulCommClass 𝕜 ℝ E₂ := SMulCommClass.symm ℝ 𝕜 E₂
  let B : E₁ →ₗ[𝕜] W₁ →ₗ[𝕜] InductiveTensor 𝕜 E₂ W₂ :=
    { toFun := fun x ↦ (tmulRight (𝕜 := 𝕜) (f x)).comp g.toLinearMap
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ InductiveTensor.ext <| by
        change f (x₁ + x₂) ⊗ₜ[𝕜] g y = f x₁ ⊗ₜ[𝕜] g y + f x₂ ⊗ₜ[𝕜] g y
        rw [map_add, TensorProduct.add_tmul]
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ InductiveTensor.ext <| by
        change f (c • x) ⊗ₜ[𝕜] g y = c • (f x ⊗ₜ[𝕜] g y)
        rw [map_smul, TensorProduct.smul_tmul'] }
  { toLinearMap := (TensorProduct.lift B).comp equiv.toLinearMap
    cont := (continuous_lift_iff B).mpr
      ⟨fun y ↦ (continuous_tmulLeft (g y)).comp f.continuous,
       fun x ↦ (continuous_tmulRight (f x)).comp g.continuous⟩ }

@[simp] theorem mapCLM_tmul (f : E₁ →L[𝕜] E₂) (g : W₁ →L[𝕜] W₂) (x : E₁) (y : W₁) :
    mapCLM f g (tmul x y) = tmul (f x) (g y) := rfl

/-- Composition of inverse `mapCLM` maps reduces to the identity on `InductiveTensor`. -/
theorem mapCLM_comp_eq_id (f₁ : E₁ →L[𝕜] E₂) (f₂ : E₂ →L[𝕜] E₁) (g₁ : W₁ →L[𝕜] W₂)
    (g₂ : W₂ →L[𝕜] W₁) (hf : ∀ x, f₂ (f₁ x) = x) (hg : ∀ y, g₂ (g₁ y) = y)
    (t : InductiveTensor 𝕜 E₁ W₁) : mapCLM f₂ g₂ (mapCLM f₁ g₁ t) = t := by
  rcases t with ⟨t⟩
  induction t using TensorProduct.inductionOn with
  | tmul x y => exact (mapCLM_tmul f₂ g₂ (f₁ x) (g₁ y)).trans (by rw [hf, hg]; rfl)
  | add x y ihx ihy =>
    change mapCLM f₂ g₂ (mapCLM f₁ g₁ (mk x + mk y)) = mk x + mk y
    rw [map_add, map_add, ihx, ihy]

/-- Continuous linear equivalence on `InductiveTensor` induced by equivalences on each factor. -/
noncomputable def congrCLE (e₁ : E₁ ≃L[𝕜] E₂) (e₂ : W₁ ≃L[𝕜] W₂) :
    InductiveTensor 𝕜 E₁ W₁ ≃L[𝕜] InductiveTensor 𝕜 E₂ W₂ :=
  ContinuousLinearEquiv.equivOfInverse
    (mapCLM e₁.toContinuousLinearMap e₂.toContinuousLinearMap)
    (mapCLM e₁.symm.toContinuousLinearMap e₂.symm.toContinuousLinearMap)
    (mapCLM_comp_eq_id _ _ _ _ e₁.symm_apply_apply e₂.symm_apply_apply)
    (mapCLM_comp_eq_id _ _ _ _ e₁.apply_symm_apply e₂.apply_symm_apply)

@[simp] theorem congrCLE_tmul (e₁ : E₁ ≃L[𝕜] E₂) (e₂ : W₁ ≃L[𝕜] W₂) (x : E₁) (y : W₁) :
    congrCLE e₁ e₂ (tmul x y) = tmul (e₁ x) (e₂ y) := rfl

@[simp] theorem congrCLE_symm_tmul (e₁ : E₁ ≃L[𝕜] E₂) (e₂ : W₁ ≃L[𝕜] W₂) (x : E₂) (y : W₂) :
    (congrCLE e₁ e₂).symm (tmul x y) = tmul (e₁.symm x) (e₂.symm y) := rfl

end MapCongr

end InductiveTensor

section InductiveTensorDirectSum

variable {𝕜 κ E W : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
  [ContinuousConstSMul 𝕜 E]
  [AddCommGroup W] [Module 𝕜 W] [Module ℝ W] [IsScalarTower ℝ 𝕜 W] [tW : TopologicalSpace W]

/-- Identification `InductiveTensor 𝕜 E W ≃L[𝕜] DirectSumLC 𝕜 κ E` given a basis `b` of `W` such
that every `ℝ`-linear map `W →ₗ[ℝ] DirectSumLC 𝕜 κ E` is continuous. -/
noncomputable def inductiveTensorEquivDirectSumCLEOfCont
    (b : Module.Basis κ 𝕜 W) (hW : ∀ f : W →ₗ[ℝ] DirectSumLC 𝕜 κ E, Continuous f) :
    InductiveTensor 𝕜 E W ≃L[𝕜] DirectSumLC 𝕜 κ E := by
  let _ : SMulCommClass 𝕜 ℝ E := SMulCommClass.symm ℝ 𝕜 E
  let B : E →ₗ[𝕜] W →ₗ[𝕜] DirectSumLC 𝕜 κ E :=
    { toFun := fun x ↦
        { toFun := fun w ↦ ⟨(b.repr w).mapRange (fun c ↦ c • x) (zero_smul 𝕜 x)⟩
          map_add' := fun w₁ w₂ ↦ DirectSumLC.ext (Finsupp.ext fun k ↦ by
            simp only [map_add, DirectSumLC.toFinsupp_add, Finsupp.coe_add, Pi.add_apply,
              Finsupp.mapRange_apply, add_smul])
          map_smul' := fun c w ↦ DirectSumLC.ext (Finsupp.ext fun k ↦ by
            simp only [map_smul, RingHom.id_apply, DirectSumLC.toFinsupp_smul, Finsupp.coe_smul,
              Pi.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, mul_smul]) }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun w ↦
        DirectSumLC.ext (Finsupp.ext fun k ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
            DirectSumLC.toFinsupp_add, Finsupp.coe_add, Pi.add_apply, Finsupp.mapRange_apply,
            smul_add])
      map_smul' := fun c x ↦ LinearMap.ext fun w ↦
        DirectSumLC.ext (Finsupp.ext fun k ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
            DirectSumLC.toFinsupp_smul, Finsupp.coe_smul, Pi.smul_apply, Finsupp.mapRange_apply]
          rw [smul_smul, smul_smul, mul_comm]) }
  let fwd : InductiveTensor 𝕜 E W →L[𝕜] DirectSumLC 𝕜 κ E :=
    { toLinearMap := (TensorProduct.lift B).comp InductiveTensor.equiv.toLinearMap
      cont := (InductiveTensor.continuous_lift_iff B).mpr ⟨fun w ↦ by
        have hfun : (fun x : E ↦ B x w) =
            fun x : E ↦ ∑ k ∈ (b.repr w).support,
              DirectSumLC.singleCLM (𝕜 := 𝕜) k (b.repr w k • x) := by
          ext x k; classical
          rw [DirectSumLC.toFinsupp_sum, Finsupp.finsetSum_apply]
          simp only [B, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.mapRange_apply,
            DirectSumLC.singleCLM_apply, DirectSumLC.toFinsupp_single, Finsupp.single_apply]
          rw [Finset.sum_ite_eq']
          split_ifs with hk
          · rfl
          · simp [Finsupp.notMem_support_iff.mp hk]
        rw [hfun]
        exact continuous_finsetSum _ fun k _ ↦
          (DirectSumLC.singleCLM (𝕜 := 𝕜) k).continuous.comp (continuous_const_smul (b.repr w k)),
        fun x ↦ hW ((B x).restrictScalars ℝ)⟩ }
  let invMap : DirectSumLC 𝕜 κ E →ₗ[𝕜] InductiveTensor 𝕜 E W :=
    (Finsupp.lsum 𝕜 fun k ↦ InductiveTensor.tmulLeft (𝕜 := 𝕜) (b k)).comp
      DirectSumLC.equiv.toLinearMap
  have hinv_single : ∀ k v, invMap (DirectSumLC.single (𝕜 := 𝕜) k v) =
      InductiveTensor.tmul v (b k) := fun k v ↦ by
    change (Finsupp.lsum 𝕜 fun j ↦ InductiveTensor.tmulLeft (𝕜 := 𝕜) (b j)) (Finsupp.single k v) = _
    rw [Finsupp.lsum_single]; rfl
  let inv : DirectSumLC 𝕜 κ E →L[𝕜] InductiveTensor 𝕜 E W :=
    { toLinearMap := invMap
      cont := by
        change @Continuous (DirectSumLC 𝕜 κ E) (InductiveTensor 𝕜 E W)
          (TauCeti.finalLocallyConvexTopology
            (fun k : κ ↦ (DirectSumLC.single (𝕜 := 𝕜) (E := E) k).restrictScalars ℝ))
          inferInstance invMap
        rw [TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp]
        intro k
        have hEq : (invMap ∘ (DirectSumLC.single (𝕜 := 𝕜) k).restrictScalars ℝ) =
            InductiveTensor.tmulLeft (𝕜 := 𝕜) (b k) := funext fun v ↦ hinv_single k v
        rw [hEq]; exact InductiveTensor.continuous_tmulLeft (b k) }
  refine ContinuousLinearEquiv.equivOfInverse fwd inv (fun ⟨t⟩ ↦ ?_) (fun z ↦ ?_)
  · induction t using TensorProduct.inductionOn with
    | tmul x w =>
      change inv (fwd (InductiveTensor.tmul x w)) = InductiveTensor.tmul x w
      have hinv : inv (B x w) =
          ∑ k ∈ (b.repr w).support, InductiveTensor.tmul (b.repr w k • x) (b k) := by
        change ∑ k ∈ (B x w).toFinsupp.support,
            InductiveTensor.tmul ((B x w).toFinsupp k) (b k) = _
        exact Finset.sum_subset (Finsupp.support_mapRange (hf := zero_smul 𝕜 x)) fun k _ hk ↦ by
          rw [Finsupp.notMem_support_iff.mp hk]
          exact InductiveTensor.ext (TensorProduct.zero_tmul _ _)
      change inv (B x w) = _; rw [hinv]; apply InductiveTensor.ext
      have hsum : (∑ k ∈ (b.repr w).support,
          InductiveTensor.tmul (𝕜 := 𝕜) (b.repr w k • x) (b k)).toTensorProduct =
          ∑ k ∈ (b.repr w).support, (b.repr w k • x) ⊗ₜ[𝕜] b k := by
        classical
        induction (b.repr w).support using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      have hrepr : ∑ k ∈ (b.repr w).support, b.repr w k • b k = w := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr w
      rw [hsum]; simp_rw [TensorProduct.smul_tmul]; rw [← TensorProduct.tmul_sum, hrepr]; rfl
    | add x y ihx ihy =>
      change inv (fwd (InductiveTensor.mk x + InductiveTensor.mk y)) =
        InductiveTensor.mk x + InductiveTensor.mk y
      rw [map_add, map_add, ihx, ihy]
  · rw [← DirectSumLC.sum_single_eval (𝕜 := 𝕜) z, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change fwd (invMap (DirectSumLC.single (𝕜 := 𝕜) k (DirectSumLC.eval (𝕜 := 𝕜) k z))) = _
    rw [hinv_single]
    ext j; classical
    change (B (DirectSumLC.eval (𝕜 := 𝕜) k z) (b k)).toFinsupp j =
      Finsupp.single k (DirectSumLC.eval (𝕜 := 𝕜) k z) j
    simp only [B, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.mapRange_apply, Module.Basis.repr_self,
      Finsupp.single_apply]
    split_ifs with hkj
    · subst hkj; simp
    · simp

/-- Identification `InductiveTensor 𝕜 E W ≃L[𝕜] DirectSumLC 𝕜 κ E` for a basis `b` of `W` when
`W` carries `TauCeti.finestLocallyConvexTopology W`. -/
noncomputable def inductiveTensorEquivDirectSumCLE
    (b : Module.Basis κ 𝕜 W) (htW : tW = TauCeti.finestLocallyConvexTopology W) :
    InductiveTensor 𝕜 E W ≃L[𝕜] DirectSumLC 𝕜 κ E :=
  inductiveTensorEquivDirectSumCLEOfCont b fun f ↦ by
    rw [htW]; exact TauCeti.FinestLocallyConvexTopology.continuous f

@[simp] theorem inductiveTensorEquivDirectSumCLEOfCont_tmul
    (b : Module.Basis κ 𝕜 W) (hW : ∀ f : W →ₗ[ℝ] DirectSumLC 𝕜 κ E, Continuous f)
    (x : E) (k : κ) :
    inductiveTensorEquivDirectSumCLEOfCont b hW (InductiveTensor.tmul x (b k)) =
      DirectSumLC.single (𝕜 := 𝕜) k x := by
  have hsymm : (inductiveTensorEquivDirectSumCLEOfCont b hW).symm
      (DirectSumLC.single (𝕜 := 𝕜) k x) = InductiveTensor.tmul x (b k) := by
    change (Finsupp.lsum 𝕜 fun j ↦ InductiveTensor.tmulLeft (𝕜 := 𝕜) (b j))
      (Finsupp.single k x) = _
    rw [Finsupp.lsum_single]; rfl
  rw [← hsymm, ContinuousLinearEquiv.apply_symm_apply]

@[simp] theorem inductiveTensorEquivDirectSumCLE_tmul
    (b : Module.Basis κ 𝕜 W) (htW : tW = TauCeti.finestLocallyConvexTopology W) (x : E) (k : κ) :
    inductiveTensorEquivDirectSumCLE b htW (InductiveTensor.tmul x (b k)) =
      DirectSumLC.single (𝕜 := 𝕜) k x :=
  inductiveTensorEquivDirectSumCLEOfCont_tmul b _ x k

@[simp] theorem inductiveTensorEquivDirectSumCLE_symm_single
    (b : Module.Basis κ 𝕜 W) (htW : tW = TauCeti.finestLocallyConvexTopology W) (k : κ) (x : E) :
    (inductiveTensorEquivDirectSumCLE b htW).symm (DirectSumLC.single (𝕜 := 𝕜) k x) =
      InductiveTensor.tmul x (b k) := by
  rw [← inductiveTensorEquivDirectSumCLE_tmul b htW x k, ContinuousLinearEquiv.symm_apply_apply]

end InductiveTensorDirectSum

/-! ### Part 3: Strict nuclear LF-spaces `IsStrictNuclearLFSpace` -/

section StrictNuclearLF

/-- A uniform locally convex space `E` over `𝕜` is a **strict nuclear LF-space** if it is the
strict locally convex inductive limit of an increasing exhausting sequence of nuclear Fréchet
subspaces `S n ⊆ E` (endowed with the induced subspace uniformity/topology, so every step
inclusion `S n ↪ S (n + 1)` is automatically a topological embedding). -/
def IsStrictNuclearLFSpace (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [uE : UniformSpace E] : Prop :=
  ∃ S : ℕ → Submodule 𝕜 E,
    Monotone S ∧ (⨆ n, S n = ⊤) ∧
    (∀ n, IsFrechetSpace 𝕜 (S n) ∧ IsNuclearSpace 𝕜 (S n)) ∧
    uE.toTopologicalSpace =
      TauCeti.finalLocallyConvexTopology (fun n ↦ (S n).subtype.restrictScalars ℝ)

/-- Definitional unfolding of `IsStrictNuclearLFSpace`. -/
theorem isStrictNuclearLFSpace_def (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [uE : UniformSpace E] :
    IsStrictNuclearLFSpace 𝕜 E =
      (∃ S : ℕ → Submodule 𝕜 E,
        Monotone S ∧ (⨆ n, S n = ⊤) ∧
        (∀ n, IsFrechetSpace 𝕜 (S n) ∧ IsNuclearSpace 𝕜 (S n)) ∧
        uE.toTopologicalSpace =
          TauCeti.finalLocallyConvexTopology (fun n ↦ (S n).subtype.restrictScalars ℝ)) := rfl

@[simp] theorem isStrictNuclearLFSpace_iff {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [uE : UniformSpace E] :
    IsStrictNuclearLFSpace 𝕜 E ↔
      ∃ S : ℕ → Submodule 𝕜 E,
        Monotone S ∧ (⨆ n, S n = ⊤) ∧
        (∀ n, IsFrechetSpace 𝕜 (S n) ∧ IsNuclearSpace 𝕜 (S n)) ∧
        uE.toTopologicalSpace =
          TauCeti.finalLocallyConvexTopology (fun n ↦ (S n).subtype.restrictScalars ℝ) := Iff.rfl

/-- Every countable locally convex direct sum of nuclear Fréchet spaces is a strict nuclear
LF-space. -/
theorem IsStrictNuclearLFSpace.of_directSumLC {𝕜 κ E : Type*} [RCLike 𝕜] [Countable κ]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [UniformSpace E] [IsNuclearSpace 𝕜 E] (hF : IsFrechetSpace 𝕜 E) :
    IsStrictNuclearLFSpace 𝕜 (DirectSumLC 𝕜 κ E) := by
  have := hF.isUniformAddGroup; have := hF.firstCountableTopology
  have := hF.t2Space; have := hF.completeSpace
  obtain ⟨e, he_inj⟩ := Countable.exists_injective_nat κ
  have hfin : ∀ n : ℕ, {k : κ | e k < n}.Finite := fun n ↦
    (Set.finite_lt_nat n).preimage he_inj.injOn
  let F : ℕ → Finset κ := fun n ↦ (hfin n).toFinset
  have hmemF : ∀ n k, k ∈ F n ↔ e k < n := fun n k ↦ (hfin n).mem_toFinset
  let S : ℕ → Submodule 𝕜 (DirectSumLC 𝕜 κ E) :=
    fun n ↦ LinearMap.range (DirectSumLC.finsetIncl (𝕜 := 𝕜) (F n))
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro m n hmn x hx
    rcases hx with ⟨v, rfl⟩
    have hsub : (DirectSumLC.finsetIncl (𝕜 := 𝕜) (F m) v).toFinsupp.support ⊆ F n :=
      (DirectSumLC.support_finsetIncl_subset (F m) v).trans fun k hk ↦
        (hmemF n k).mpr (lt_of_lt_of_le ((hmemF m k).mp hk) hmn)
    exact ⟨DirectSumLC.finsetProj (𝕜 := 𝕜) (F n) (DirectSumLC.finsetIncl (𝕜 := 𝕜) (F m) v),
      DirectSumLC.finsetIncl_finsetProj_of_support_subset hsub⟩
  · rw [eq_top_iff]; intro x _
    let n : ℕ := x.toFinsupp.support.sup e + 1
    have hsub : x.toFinsupp.support ⊆ F n := fun k hk ↦
      (hmemF n k).mpr (Nat.lt_succ_of_le (Finset.le_sup hk))
    exact Submodule.mem_iSup_of_mem n
      ⟨DirectSumLC.finsetProj (𝕜 := 𝕜) (F n) x,
        DirectSumLC.finsetIncl_finsetProj_of_support_subset hsub⟩
  · intro n
    have hclosed : IsClosed (S n : Set (DirectSumLC 𝕜 κ E)) :=
      (DirectSumLC.isClosedEmbedding_finsetInclCLM (𝕜 := 𝕜) (F n)).isClosed_range
    let inclS : (F n → E) →L[𝕜] S n :=
      { toLinearMap := (DirectSumLC.finsetIncl (𝕜 := 𝕜) (F n)).codRestrict (S n)
          fun v ↦ LinearMap.mem_range_self _ v
        cont := (DirectSumLC.finsetInclCLM (𝕜 := 𝕜) (F n)).continuous.subtype_mk _ }
    let projS : S n →L[𝕜] (F n → E) :=
      (DirectSumLC.finsetProjCLM (𝕜 := 𝕜) (F n)).comp (S n).subtypeL
    let eS : (F n → E) ≃L[𝕜] S n := ContinuousLinearEquiv.equivOfInverse inclS projS
      (fun v ↦ DirectSumLC.finsetProj_finsetIncl (F n) v)
      (by
        rintro ⟨_, v, rfl⟩
        exact Subtype.ext (congrArg (DirectSumLC.finsetIncl (𝕜 := 𝕜) (F n))
          (DirectSumLC.finsetProj_finsetIncl (F n) v)))
    have hfc : FirstCountableTopology (S n) :=
      eS.symm.toHomeomorph.isInducing.firstCountableTopology
    exact ⟨⟨PolynormableSpace.induced (S n).subtype,
        IsUniformAddGroup.comap (S n).subtype.toAddMonoidHom,
        hfc, inferInstance, hclosed.completeSpace_coe⟩,
      IsNuclearSpace.submodule (S n)⟩
  · change DirectSumLC.instTopologicalSpace = _
    rw [DirectSumLC.topologicalSpace_def]
    refine TauCeti.FinalLocallyConvexTopology.eq_of_sum_factor _ _ (fun k ↦ ?_) (fun n ↦ ?_)
    · classical
      let n := e k + 1
      have hmem : ∀ v : E, DirectSumLC.single (𝕜 := 𝕜) k v ∈ S n := fun v ↦
        ⟨fun j ↦ if j.1 = k then v else 0, by
          ext j
          by_cases hj : j ∈ F n
          · rw [← DirectSumLC.eval_apply, DirectSumLC.eval_finsetIncl_mem _ hj]
            simp only [DirectSumLC.toFinsupp_single, Finsupp.single_apply]
            by_cases hjk : j = k
            · subst hjk; simp
            · have hkj : k ≠ j := Ne.symm hjk
              simp [hjk, hkj]
          · have hjk : j ≠ k := fun h ↦ hj (h ▸ (hmemF n k).mpr (Nat.lt_succ_self _))
            rw [← DirectSumLC.eval_apply, DirectSumLC.eval_finsetIncl_notMem _ hj,
              DirectSumLC.toFinsupp_single, Finsupp.single_eq_of_ne hjk]⟩
      refine ⟨{n}, fun m ↦ if hm : m = n then
          { toFun := fun v ↦ ⟨DirectSumLC.single (𝕜 := 𝕜) k v, hm ▸ hmem v⟩
            map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
            map_smul' := fun r v ↦ Subtype.ext <| by
              change DirectSumLC.single (𝕜 := 𝕜) k (r • v) = r • DirectSumLC.single (𝕜 := 𝕜) k v
              exact ((DirectSumLC.single (𝕜 := 𝕜) k).restrictScalars ℝ).map_smul r v }
        else 0, fun m hm ↦ ?_, ?_⟩
      · have hmn : m = n := Finset.mem_singleton.mp hm
        subst hmn; simp only [↓reduceDIte]
        exact (DirectSumLC.singleCLM (𝕜 := 𝕜) k).continuous.subtype_mk _
      · apply LinearMap.ext; intro v; simp
    · refine ⟨F n, fun k ↦ (DirectSumLC.eval (𝕜 := 𝕜) k).comp (S n).subtype |>.restrictScalars ℝ,
        fun k _ ↦ (DirectSumLC.evalCLM (𝕜 := 𝕜) k).continuous.comp continuous_subtype_val, ?_⟩
      apply LinearMap.ext; rintro ⟨x, v, hv⟩
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        Submodule.coe_subtype]
      have hsupp : x.toFinsupp.support ⊆ F n := hv ▸ DirectSumLC.support_finsetIncl_subset (F n) v
      calc ∑ k ∈ F n, DirectSumLC.single (𝕜 := 𝕜) k (DirectSumLC.eval (𝕜 := 𝕜) k x)
          = ∑ k ∈ x.toFinsupp.support,
              DirectSumLC.single (𝕜 := 𝕜) k (DirectSumLC.eval (𝕜 := 𝕜) k x) :=
            (Finset.sum_subset hsupp fun k _ hk ↦ by
              simp [Finsupp.notMem_support_iff.mp hk]).symm
        _ = x := DirectSumLC.sum_single_eval x

private theorem finalLocallyConvexTopology_comap_eq {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [tE : TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [tF : TopologicalSpace F]
    (S : ℕ → Submodule 𝕜 F)
    (htF : tF = TauCeti.finalLocallyConvexTopology (fun n ↦ (S n).subtype.restrictScalars ℝ))
    (e : E ≃L[𝕜] F) :
    tE = TauCeti.finalLocallyConvexTopology
      (fun n ↦ ((S n).comap e.toLinearMap).subtype.restrictScalars ℝ) := by
  let T : ℕ → Submodule 𝕜 E := fun n ↦ (S n).comap e.toLinearMap
  have hF_csmul : ContinuousSMul ℝ F := by
    rw [htF]; exact inferInstance
  have hF_lc : LocallyConvexSpace ℝ F := by
    rw [htF]; exact inferInstance
  have hE_csmul : ContinuousSMul ℝ E := by
    rw [e.toHomeomorph.isInducing.eq_induced]
    exact continuousSMul_induced (e.toLinearMap.restrictScalars ℝ)
  have hE_lc : LocallyConvexSpace ℝ E := by
    rw [e.toHomeomorph.isInducing.eq_induced]
    exact LocallyConvexSpace.induced (e.toLinearMap.restrictScalars ℝ)
  have hle_right : TauCeti.finalLocallyConvexTopology
      (fun n ↦ (T n).subtype.restrictScalars ℝ) ≤ tE :=
    (TauCeti.FinalLocallyConvexTopology.le_iff
      (fun n ↦ (T n).subtype.restrictScalars ℝ) tE).mpr fun n ↦ continuous_subtype_val
  refine le_antisymm ?_ hle_right
  let eSubSymm : ∀ n, S n → T n := fun n y ↦
    ⟨e.symm y.1, by change e (e.symm y.1) ∈ S n; simp [y.2]⟩
  have heSubSymm_cont : ∀ n, Continuous (eSubSymm n) := fun n ↦
    (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
  let g : F →ₗ[ℝ] E := e.symm.toLinearMap.restrictScalars ℝ
  have hcont_comp : ∀ n, @Continuous (S n) E inferInstance
      (TauCeti.finalLocallyConvexTopology (fun m ↦ (T m).subtype.restrictScalars ℝ))
      (g ∘ (S n).subtype.restrictScalars ℝ) := fun n ↦ by
    have hcomp : (g ∘ (S n).subtype.restrictScalars ℝ) =
        (T n).subtype.restrictScalars ℝ ∘ eSubSymm n := funext fun _ ↦ rfl
    rw [hcomp]
    exact @Continuous.comp (S n) (T n) E inferInstance inferInstance
      (TauCeti.finalLocallyConvexTopology (fun m ↦ (T m).subtype.restrictScalars ℝ))
      _ _
      (TauCeti.FinalLocallyConvexTopology.continuous
        (fun m ↦ (T m).subtype.restrictScalars ℝ) n)
      (heSubSymm_cont n)
  have hsymm_fin : @Continuous F E
      (TauCeti.finalLocallyConvexTopology (fun n ↦ (S n).subtype.restrictScalars ℝ))
      (TauCeti.finalLocallyConvexTopology (fun m ↦ (T m).subtype.restrictScalars ℝ)) g := by
    let : TopologicalSpace E :=
      TauCeti.finalLocallyConvexTopology (fun m ↦ (T m).subtype.restrictScalars ℝ)
    exact (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (fun n ↦ (S n).subtype.restrictScalars ℝ) g).mpr hcont_comp
  have hsymm : @Continuous F E tF
      (TauCeti.finalLocallyConvexTopology (fun m ↦ (T m).subtype.restrictScalars ℝ)) g :=
    htF.symm ▸ hsymm_fin
  have hid : @Continuous E E tE
      (TauCeti.finalLocallyConvexTopology (fun m ↦ (T m).subtype.restrictScalars ℝ)) id := by
    have hcomp := @Continuous.comp E F E tE tF
      (TauCeti.finalLocallyConvexTopology (fun m ↦ (T m).subtype.restrictScalars ℝ))
      _ _ hsymm e.continuous
    rwa [show (g : F → E) ∘ (e : E → F) = id from funext e.symm_apply_apply] at hcomp
  exact (@continuous_id_iff_le E tE
    (TauCeti.finalLocallyConvexTopology (fun m ↦ (T m).subtype.restrictScalars ℝ))).mp hid

/-- `IsStrictNuclearLFSpace` transfers along a continuous linear equivalence between uniform
additive groups. -/
theorem IsStrictNuclearLFSpace.of_continuousLinearEquiv {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [UniformSpace E] [IsUniformAddGroup E]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [UniformSpace F]
    (hF : IsStrictNuclearLFSpace 𝕜 F) (e : E ≃L[𝕜] F) : IsStrictNuclearLFSpace 𝕜 E := by
  obtain ⟨S, hS_mono, hS_top, hS_fn, htF⟩ := hF
  let T : ℕ → Submodule 𝕜 E := fun n ↦ (S n).comap e.toLinearMap
  have hT_mono : Monotone T := fun _ _ h ↦ Submodule.comap_mono (hS_mono h)
  let eSub : ∀ n, T n ≃L[𝕜] S n := fun n ↦
    ContinuousLinearEquiv.equivOfInverse
      { toLinearMap := (e.toLinearMap.comp (T n).subtype).codRestrict (S n) fun x ↦ x.2
        cont := (e.continuous.comp continuous_subtype_val).subtype_mk _ }
      { toLinearMap := (e.symm.toLinearMap.comp (S n).subtype).codRestrict (T n)
          fun y ↦ by change e (e.symm y.1) ∈ S n; simp [y.2]
        cont := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
      (fun x ↦ Subtype.ext (e.symm_apply_apply x.1))
      (fun y ↦ Subtype.ext (e.apply_symm_apply y.1))
  refine ⟨T, hT_mono, ?_, ?_, finalLocallyConvexTopology_comap_eq S htF e⟩
  · rw [eq_top_iff]; intro x _
    have hex : e x ∈ ⨆ n, S n := hS_top ▸ Submodule.mem_top
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed S hS_mono.directed_le).mp hex
    exact Submodule.mem_iSup_of_mem n hn
  · intro n
    have : IsUniformAddGroup (T n) := IsUniformAddGroup.comap (T n).subtype.toAddMonoidHom
    have : IsNuclearSpace 𝕜 (S n) := (hS_fn n).2
    exact ⟨isFrechetSpace_of_continuousLinearEquiv (hS_fn n).1 (eSub n),
      IsNuclearSpace.of_continuousLinearEquiv (eSub n)⟩

end StrictNuclearLF

end NumberField.AdelicSchwartz
