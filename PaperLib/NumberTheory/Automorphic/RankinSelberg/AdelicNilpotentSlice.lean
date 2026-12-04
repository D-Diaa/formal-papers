/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.LocalIwasawa
public import PaperLib.NumberTheory.Automorphic.RankinSelberg.ParabolicTelescoping

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import Mathlib.Topology.Instances.Matrix

/-!
# Square-Zero Nilpotent Slices and Two-Block Unipotent Conjugation

Under standard Lean axioms, building on
`PaperLib.NumberTheory.Automorphic.RankinSelberg.ParabolicTelescoping`, this module proves
unit-determinant
Haar invariance and infinite differentiability of square-zero archimedean matrix slices of smoothed
cusp forms on the dense automorphic model subspace, homogeneous scaling and support preservation of
iterated nilpotent bump derivatives, and entrywise upper-unipotent conjugation and uniform finite
level invariance for elementary two-block unipotent matrices:

1. **Square-zero nilpotent bump derivatives and smooth slice differentiation**:
   `AutomorphicForm.addOneSqZeroGL`, `AutomorphicForm.nilBumpDeriv`,
   `AutomorphicForm.iterNilBumpDeriv`, `AutomorphicForm.isAdmissibleArchBump_nilBumpDeriv`,
   `AutomorphicForm.isAdmissibleArchBump_iterNilBumpDeriv`,
   `AutomorphicForm.contDiff_iterNilBumpDeriv_joint`,
   `AutomorphicForm.iterNilBumpDeriv_smul_left`, `AutomorphicForm.archMixedToInfMat`, and
   `AutomorphicForm.contDiff_and_deriv_sqZero_slice_model`.
2. **Two-block elementary conjugation and uniform finite-adele level invariance**:
   `AutomorphicForm.twoBlockSingleMat`, `AutomorphicForm.twoBlockUnipotentGL_single_val`,
   `AutomorphicForm.continuous_twoBlockUnipotentGL`,
   `AutomorphicForm.conj_twoBlockSingleMat_mul_eq_zero`,
   `AutomorphicForm.twoBlockSingle_inf_conj_right`,
   `AutomorphicForm.twoBlockSingle_fin_conj_right`,
   `AutomorphicForm.upperUnipotent_conj_twoBlockSingle_entry`,
   `AutomorphicForm.exists_uniform_fin_ideal_twoBlock`,
   `AutomorphicForm.siegel_torus_upper_of_ratio_le`,
   `AutomorphicForm.siegel_torus_lower_of_ratio_ge`, and
   `AutomorphicForm.siegel_torus_ratio_cross_le`.

## Main declarations

- `AutomorphicForm.addOneSqZeroGL`, `AutomorphicForm.nilBumpDeriv`,
  `AutomorphicForm.iterNilBumpDeriv`, `AutomorphicForm.isAdmissibleArchBump_nilBumpDeriv`,
  `AutomorphicForm.isAdmissibleArchBump_iterNilBumpDeriv`,
  `AutomorphicForm.contDiff_iterNilBumpDeriv_joint`,
  `AutomorphicForm.iterNilBumpDeriv_smul_left`, `AutomorphicForm.archMixedToInfMat`,
  `AutomorphicForm.contDiff_and_deriv_sqZero_slice_model`.
- `AutomorphicForm.twoBlockSingleMat`, `AutomorphicForm.twoBlockUnipotentGL_single_val`,
  `AutomorphicForm.continuous_twoBlockUnipotentGL`,
  `AutomorphicForm.conj_twoBlockSingleMat_mul_eq_zero`,
  `AutomorphicForm.twoBlockSingle_inf_conj_right`,
  `AutomorphicForm.twoBlockSingle_fin_conj_right`,
  `AutomorphicForm.upperUnipotent_conj_twoBlockSingle_entry`,
  `AutomorphicForm.exists_uniform_fin_ideal_twoBlock`,
  `AutomorphicForm.siegel_torus_upper_of_ratio_le`,
  `AutomorphicForm.siegel_torus_lower_of_ratio_ge`,
  `AutomorphicForm.siegel_torus_ratio_cross_le`.

## Source clarifications

None.
-/

public noncomputable section

open Complex Filter Function IsDedekindDomain MeasureTheory Matrix NumberField Set Topology
open NumberField.AdelicTheta.Global NumberField.InfinitePlace NumberField.mixedEmbedding
open TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped BigOperators ENNReal Matrix MatrixGroups NNReal
open scoped NumberField NumberField.AdeleRing NumberField.AdelicTheta.Global Pointwise
open scoped RestrictedProduct nonZeroDivisors

open AutomorphicForm
namespace PaperLib
namespace AutomorphicForm.RankinSelberg

/-! ### 1. Square-Zero Endomorphisms and Nilpotent Bump Derivatives -/

section SqZeroAndBumpDeriv

private lemma secondCountableTopology_archMixedMat_ans (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : SecondCountableTopology (ArchMixedMat F n) := by
  have _ : SecondCountableTopology ℂ :=
    Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology
  have _ : Countable {w : InfinitePlace F // w.IsReal} :=
    @Finite.to_countable _ (Finite.of_fintype _)
  have _ : Countable {w : InfinitePlace F // w.IsComplex} :=
    @Finite.to_countable _ (Finite.of_fintype _)
  have _ : SecondCountableTopology ({w : InfinitePlace F // w.IsReal} → ℝ) := inferInstance
  have _ : SecondCountableTopology ({w : InfinitePlace F // w.IsComplex} → ℂ) := inferInstance
  have _ : SecondCountableTopology (mixedSpace F) := inferInstance
  have _ : SecondCountableTopology (Fin n → mixedSpace F) := inferInstance
  infer_instance

private lemma det_id_add_eq_one_of_sq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {T : V →ₗ[ℝ] V} (hT : T.comp T = 0) :
    LinearMap.det (LinearMap.id + T) = 1 := by
  let K : Submodule ℝ V := LinearMap.ker T
  obtain ⟨W, hKW⟩ := Submodule.exists_isCompl K
  let e : (K × W) ≃ₗ[ℝ] V := K.prodEquivOfIsCompl W hKW
  have hTK : ∀ v : V, T v ∈ K := fun v ↦ by
    change T (T v) = 0
    exact LinearMap.congr_fun hT v
  let T_WK : W →ₗ[ℝ] K :=
    { toFun := fun w ↦ ⟨T w.1, hTK w.1⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext (map_add T w₁.1 w₂.1)
      map_smul' := fun r w ↦ Subtype.ext (map_smul T r w.1) }
  let S : (K × W) →ₗ[ℝ] (K × W) :=
    LinearMap.prod (LinearMap.fst ℝ K W + T_WK.comp (LinearMap.snd ℝ K W))
      (LinearMap.snd ℝ K W)
  have hconj : e.symm.toLinearMap.comp ((LinearMap.id + T).comp e.toLinearMap) = S := by
    refine LinearMap.ext fun p ↦ ?_
    refine e.injective ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, e.apply_symm_apply]
    have hep : e p = p.1.1 + p.2.1 := rfl
    have heS : e (S p) = (p.1.1 + T p.2.1) + p.2.1 := rfl
    rw [hep, heS, LinearMap.add_apply, LinearMap.id_apply, map_add, show T p.1.1 = 0 from p.1.2,
      zero_add]
    abel
  have hdet_eq : LinearMap.det (LinearMap.id + T) = LinearMap.det S := by
    rw [← hconj]
    exact (LinearMap.det_conj (LinearMap.id + T) e.symm).symm
  rw [hdet_eq]
  let bK := Module.finBasis ℝ K
  let bW := Module.finBasis ℝ W
  let bKW := bK.prod bW
  rw [← LinearMap.det_toMatrix bKW]
  have hblock : LinearMap.toMatrix bKW bKW S =
      Matrix.fromBlocks 1 (LinearMap.toMatrix bW bK T_WK) 0 1 := by
    refine Matrix.ext fun i j ↦ ?_
    rw [LinearMap.toMatrix_apply]
    rcases i with iK | iW
    · rcases j with jK | jW
      · change (bK.repr ((S (bKW (Sum.inl jK))).1)) iK = _
        have hS1 : (S (bKW (Sum.inl jK))).1 = bK jK := by
          simp [S, bKW, Module.Basis.prod_apply]
        rw [hS1, bK.repr_self]
        simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
      · change (bK.repr ((S (bKW (Sum.inr jW))).1)) iK = _
        have hS2 : (S (bKW (Sum.inr jW))).1 = T_WK (bW jW) := by
          simp [S, bKW, Module.Basis.prod_apply]
        rw [hS2]
        simp [LinearMap.toMatrix_apply]
    · rcases j with jK | jW
      · change (bW.repr ((S (bKW (Sum.inl jK))).2)) iW = _
        have hS3 : (S (bKW (Sum.inl jK))).2 = 0 := by
          simp [S, bKW, Module.Basis.prod_apply]
        rw [hS3, map_zero, Finsupp.zero_apply]
        rfl
      · change (bW.repr ((S (bKW (Sum.inr jW))).2)) iW = _
        have hS4 : (S (bKW (Sum.inr jW))).2 = bW jW := by
          simp [S, bKW, Module.Basis.prod_apply]
        rw [hS4, bW.repr_self]
        simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [hblock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]

/-- Unit $I_n + M \in \mathrm{GL}_n(R)$ associated to a square-zero matrix $M^2 = 0$. -/
@[expose] def addOneSqZeroGL {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (hM : M * M = 0) : GL (Fin n) R where
  val := 1 + M
  inv := 1 - M
  val_inv := by
    calc (1 + M) * (1 - M) = 1 - M * M := by noncomm_ring
      _ = 1 := by rw [hM, sub_zero]
  inv_val := by
    calc (1 - M) * (1 + M) = 1 - M * M := by noncomm_ring
      _ = 1 := by rw [hM, sub_zero]

@[simp]
theorem addOneSqZeroGL_val {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (hM : M * M = 0) :
    (addOneSqZeroGL M hM).val = 1 + M :=
  rfl

/-- Infinitesimal archimedean bump derivative $(\partial_Z \eta)(A') = -(D\eta(A'))(Z A')$ along a
square-zero direction $Z \in \mathrm{Mat}_n(E_F)$. -/
@[expose] def nilBumpDeriv {F : Type*} [Field F] {n : ℕ}
    (Z : ArchMixedMat F n) (η : ArchMixedMat F n → ℂ) (A' : ArchMixedMat F n) : ℂ :=
  -(fderiv ℝ η A') (leftMulMixedLin Z A')

/-- $k$-fold iterated nilpotent archimedean bump derivative $\partial_Z^k \eta$. -/
@[expose] def iterNilBumpDeriv {F : Type*} [Field F] {n : ℕ} :
    ℕ → ArchMixedMat F n → (ArchMixedMat F n → ℂ) → ArchMixedMat F n → ℂ
  | 0, _, η => η
  | k + 1, Z, η => nilBumpDeriv Z (iterNilBumpDeriv k Z η)

@[simp]
theorem iterNilBumpDeriv_zero {F : Type*} [Field F] {n : ℕ}
    (Z : ArchMixedMat F n) (η : ArchMixedMat F n → ℂ) :
    iterNilBumpDeriv 0 Z η = η :=
  rfl

@[simp]
theorem iterNilBumpDeriv_succ {F : Type*} [Field F] {n : ℕ}
    (k : ℕ) (Z : ArchMixedMat F n) (η : ArchMixedMat F n → ℂ) :
    iterNilBumpDeriv (k + 1) Z η = nilBumpDeriv Z (iterNilBumpDeriv k Z η) :=
  rfl

private lemma contDiff_leftMulMixed_pair (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ArchMixedMat F n × ArchMixedMat F n ↦ leftMulMixedLin p.1 p.2) := by
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
  have heq : (fun p : ArchMixedMat F n × ArchMixedMat F n ↦ leftMulMixedLin p.1 p.2 i j) =
      fun p ↦ ∑ l : Fin n, p.1 i l * p.2 l j :=
    funext fun p ↦ by rw [leftMulMixedLin_apply, mixedMatMul_apply]
  rw [heq]
  refine ContDiff.sum fun l _ ↦ ?_
  have hmul_mixed : ContDiff ℝ (⊤ : ℕ∞) (fun q : mixedSpace F × mixedSpace F ↦ q.1 * q.2) := by
    refine ContDiff.prodMk
      (contDiff_pi.mpr fun w ↦ by
        let l1 : mixedSpace F × mixedSpace F →L[ℝ] ℝ :=
          ((ContinuousLinearMap.proj (R := ℝ) w).comp (ContinuousLinearMap.fst ℝ _ _)).comp
            (ContinuousLinearMap.fst ℝ _ _)
        let l2 : mixedSpace F × mixedSpace F →L[ℝ] ℝ :=
          ((ContinuousLinearMap.proj (R := ℝ) w).comp (ContinuousLinearMap.fst ℝ _ _)).comp
            (ContinuousLinearMap.snd ℝ _ _)
        exact l1.contDiff.mul l2.contDiff)
      (contDiff_pi.mpr fun w ↦ by
        let l1 : mixedSpace F × mixedSpace F →L[ℝ] ℂ :=
          ((ContinuousLinearMap.proj (R := ℝ) w).comp (ContinuousLinearMap.snd ℝ _ _)).comp
            (ContinuousLinearMap.fst ℝ _ _)
        let l2 : mixedSpace F × mixedSpace F →L[ℝ] ℂ :=
          ((ContinuousLinearMap.proj (R := ℝ) w).comp (ContinuousLinearMap.snd ℝ _ _)).comp
            (ContinuousLinearMap.snd ℝ _ _)
        exact l1.contDiff.mul l2.contDiff)
  have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ArchMixedMat F n × ArchMixedMat F n ↦ p.1 i l) :=
    (contDiff_apply ℝ (fun _ : Fin n ↦ mixedSpace F) l).comp
      ((contDiff_apply ℝ (fun _ : Fin n ↦ Fin n → mixedSpace F) i).comp contDiff_fst)
  have hp2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ArchMixedMat F n × ArchMixedMat F n ↦ p.2 l j) :=
    (contDiff_apply ℝ (fun _ : Fin n ↦ mixedSpace F) j).comp
      ((contDiff_apply ℝ (fun _ : Fin n ↦ Fin n → mixedSpace F) l).comp contDiff_snd)
  exact hmul_mixed.comp (hp1.prodMk hp2)

/-- `nilBumpDeriv Z` preserves `IsAdmissibleArchBump` and shrinks topological support. -/
theorem isAdmissibleArchBump_nilBumpDeriv {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (Z : ArchMixedMat F n) {η : ArchMixedMat F n → ℂ} (hη : IsAdmissibleArchBump η) :
    IsAdmissibleArchBump (nilBumpDeriv Z η) ∧ tsupport (nilBumpDeriv Z η) ⊆ tsupport η := by
  obtain ⟨hcd, hsupp, hloc⟩ := isAdmissibleArchBump_iff.mp hη
  obtain ⟨_, hfd_cd⟩ := contDiff_infty_iff_fderiv.mp hcd
  have hlin_cd : ContDiff ℝ (⊤ : ℕ∞) (fun A' : ArchMixedMat F n ↦ leftMulMixedLin Z A') :=
    (leftMulMixedLin Z).toContinuousLinearMap.contDiff
  have hcd' : ContDiff ℝ (⊤ : ℕ∞) (nilBumpDeriv Z η) :=
    (hfd_cd.clm_apply hlin_cd).neg
  have htsupp : tsupport (nilBumpDeriv Z η) ⊆ tsupport η := by
    refine closure_minimal ?_ (isClosed_tsupport η)
    intro A' hA'
    by_contra hnot
    apply hA'
    have hev : η =ᶠ[𝓝 A'] 0 :=
      Filter.mem_of_superset ((isClosed_tsupport η).isOpen_compl.mem_nhds hnot)
        fun B hB ↦ image_eq_zero_of_notMem_tsupport hB
    have hfd0 : fderiv ℝ η A' = 0 :=
      ((hasFDerivAt_const (0 : ℂ) A').congr_of_eventuallyEq hev).fderiv
    simp [nilBumpDeriv, hfd0]
  exact ⟨isAdmissibleArchBump_iff.mpr ⟨hcd',
    IsCompact.of_isClosed_subset hsupp (isClosed_tsupport _) htsupp,
    fun A' hA' ↦ hloc A' (htsupp hA')⟩, htsupp⟩

/-- `iterNilBumpDeriv k Z` preserves `IsAdmissibleArchBump` and shrinks topological support. -/
theorem isAdmissibleArchBump_iterNilBumpDeriv {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (k : ℕ) (Z : ArchMixedMat F n) {η : ArchMixedMat F n → ℂ} (hη : IsAdmissibleArchBump η) :
    IsAdmissibleArchBump (iterNilBumpDeriv k Z η) ∧
      tsupport (iterNilBumpDeriv k Z η) ⊆ tsupport η := by
  induction k with
  | zero => exact ⟨hη, Subset.rfl⟩
  | succ k ih =>
    obtain ⟨hk_adm, hk_sub⟩ := ih
    obtain ⟨hk1_adm, hk1_sub⟩ := isAdmissibleArchBump_nilBumpDeriv Z hk_adm
    exact ⟨hk1_adm, hk1_sub.trans hk_sub⟩

private lemma nilBumpDeriv_smul_left {F : Type*} [Field F] {n : ℕ}
    (r : ℝ) (Z : ArchMixedMat F n) (η : ArchMixedMat F n → ℂ) :
    nilBumpDeriv (r • Z) η = ((r : ℂ) • nilBumpDeriv Z η) := by
  funext A'
  have hlin : leftMulMixedLin (r • Z) A' = r • leftMulMixedLin Z A' := by
    funext i j
    rw [leftMulMixedLin_apply, Pi.smul_apply, Pi.smul_apply, leftMulMixedLin_apply,
      mixedMatMul_apply, mixedMatMul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
    · change (r * (Z i l).1 w) * (A' l j).1 w = r * ((Z i l).1 w * (A' l j).1 w)
      ring
    · change ((r : ℂ) * (Z i l).2 w) * (A' l j).2 w = (r : ℂ) * ((Z i l).2 w * (A' l j).2 w)
      ring
  dsimp only [nilBumpDeriv, Pi.smul_apply, smul_eq_mul]
  rw [hlin, map_smul, Complex.real_smul]
  ring

/-- Joint $C^\infty$-smoothness of $(Z, A') \mapsto (\partial_Z^k \psi)(A')$. -/
theorem contDiff_iterNilBumpDeriv_joint {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ArchMixedMat F n × ArchMixedMat F n ↦ iterNilBumpDeriv k p.1 ψ p.2) := by
  obtain ⟨hψ_cd, _, _⟩ := isAdmissibleArchBump_iff.mp hψ
  induction k with
  | zero => exact hψ_cd.comp contDiff_snd
  | succ m ih =>
    obtain ⟨hdiff_m, hfd_m⟩ := contDiff_infty_iff_fderiv.mp ih
    have heq : (fun p : ArchMixedMat F n × ArchMixedMat F n ↦ iterNilBumpDeriv (m + 1) p.1 ψ p.2) =
        fun p ↦ -(fderiv ℝ (fun q : ArchMixedMat F n × ArchMixedMat F n ↦
          iterNilBumpDeriv m q.1 ψ q.2) p) ((0 : ArchMixedMat F n), leftMulMixedLin p.1 p.2) := by
      funext p
      dsimp only [iterNilBumpDeriv, nilBumpDeriv]
      congr 1
      have hslice := ((hdiff_m p).hasFDerivAt.comp p.2
        ((hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))).fderiv
      have hfn_c : ((fun q : ArchMixedMat F n × ArchMixedMat F n ↦
          iterNilBumpDeriv m q.1 ψ q.2) ∘ fun x : ArchMixedMat F n ↦ (p.1, id x)) =
          fun A' : ArchMixedMat F n ↦ iterNilBumpDeriv m p.1 ψ A' := rfl
      rw [hfn_c] at hslice
      rw [hslice, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        _root_.zero_apply, ContinuousLinearMap.id_apply]
    rw [heq]
    exact (hfd_m.clm_apply (contDiff_const.prodMk (contDiff_leftMulMixed_pair F n))).neg

/-- Homogeneous degree-$k$ real scaling of `smoothCuspForm` under `iterNilBumpDeriv k (r • Z) ψ`. -/
theorem iterNilBumpDeriv_smul_left {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {ψ : ArchMixedMat F n → ℂ} (hψ : IsAdmissibleArchBump ψ)
    {ω : HeckeCharacter F} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (k : ℕ) (r : ℝ) (Z : ArchMixedMat F n) (x : H) (g : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    smoothCuspForm ω π (iterNilBumpDeriv k (r • Z) ψ) Kf x g =
      ((r : ℂ) ^ k) * smoothCuspForm ω π (iterNilBumpDeriv k Z ψ) Kf x g := by
  have hfun_eq : iterNilBumpDeriv k (r • Z) ψ = ((r : ℂ) ^ k) • iterNilBumpDeriv k Z ψ := by
    induction k with
    | zero =>
      funext A'
      simp [iterNilBumpDeriv]
    | succ m ih =>
      funext A'
      dsimp only [iterNilBumpDeriv]
      rw [ih, nilBumpDeriv_smul_left]
      have hcd_m := (isAdmissibleArchBump_iterNilBumpDeriv m Z hψ).1
      obtain ⟨hcd, _, _⟩ := isAdmissibleArchBump_iff.mp hcd_m
      have hdiff : DifferentiableAt ℝ (iterNilBumpDeriv m Z ψ) A' :=
        (contDiff_infty_iff_fderiv.mp hcd).1 A'
      have hfd_smul : fderiv ℝ (((r : ℂ) ^ m) • iterNilBumpDeriv m Z ψ) A' =
          ((r : ℂ) ^ m) • fderiv ℝ (iterNilBumpDeriv m Z ψ) A' :=
        (hdiff.hasFDerivAt.const_smul ((r : ℂ) ^ m)).fderiv
      dsimp only [nilBumpDeriv, Pi.smul_apply, smul_eq_mul]
      rw [hfd_smul, _root_.smul_apply, smul_eq_mul, pow_succ]
      ring
  rw [hfun_eq]
  obtain ⟨_, W₀, _, _, _, _, _, _, hdense, _, _, _, hmodel, _⟩ :=
    exists_dense_model_smoothCuspForm hπ
  have hadm1 := (isAdmissibleArchBump_iterNilBumpDeriv k Z hψ).1
  obtain ⟨hcd1, hsupp1, hloc1⟩ := isAdmissibleArchBump_iff.mp hadm1
  have hts : tsupport (((r : ℂ) ^ k) • iterNilBumpDeriv k Z ψ) ⊆
      tsupport (iterNilBumpDeriv k Z ψ) :=
    tsupport_smul_subset_right (fun _ ↦ (r : ℂ) ^ k) _
  have hadm2 : IsAdmissibleArchBump (((r : ℂ) ^ k) • iterNilBumpDeriv k Z ψ) :=
    isAdmissibleArchBump_iff.mpr ⟨contDiff_const.smul hcd1,
      IsCompact.of_isClosed_subset hsupp1 (isClosed_tsupport _) hts,
      fun A' hA' ↦ hloc1 A' (hts hA')⟩
  have hcl : IsClosed {y : H |
      smoothCuspForm ω π (((r : ℂ) ^ k) • iterNilBumpDeriv k Z ψ) Kf y g =
        ((r : ℂ) ^ k) * smoothCuspForm ω π (iterNilBumpDeriv k Z ψ) Kf y g} :=
    isClosed_eq ((hmodel hadm2 hKf).1 g) (continuous_const.mul ((hmodel hadm1 hKf).1 g))
  refine hcl.closure_subset_iff.mpr ?_ (hdense x)
  intro y hy
  let w : W₀ := ⟨y, hy⟩
  change smoothCuspForm ω π _ Kf w.1 g = _ * smoothCuspForm ω π _ Kf w.1 g
  rw [(hmodel hadm2 hKf).2 w g, (hmodel hadm1 hKf).2 w g, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
  dsimp only [Pi.smul_apply, smul_eq_mul]
  ring

private lemma continuousOn_param_prob_ans {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure Y} [IsProbabilityMeasure μ]
    {S : Set X} {K : Set Y} (hK : IsCompact K) (hK_compl : μ Kᶜ = 0)
    {Φ : X → Y → E} (hΦ : ContinuousOn (Function.uncurry Φ) (S ×ˢ K))
    (hΦ_y : ∀ x ∈ S, Continuous (Φ x)) :
    ContinuousOn (fun x : X ↦ ∫ y, Φ x y ∂μ) S := by
  have hae_K : ∀ᵐ y ∂μ, y ∈ K := by
    rw [ae_iff]
    exact hK_compl
  have hint : ∀ x ∈ S, Integrable (Φ x) μ := by
    intro x hx
    obtain ⟨M, hM⟩ := hK.bddAbove_image (continuous_norm.comp (hΦ_y x hx)).continuousOn
    refine Integrable.mono' (integrable_const (max M 0)) (hΦ_y x hx).aestronglyMeasurable ?_
    exact hae_K.mono fun y hy ↦ (hM ⟨y, hy, rfl⟩).trans (le_max_left _ _)
  intro x₀ hx₀
  refine Metric.continuousWithinAt_iff'.mpr fun ε hε ↦ ?_
  let δ : ℝ := ε / 3
  have hδ_pos : 0 < δ := div_pos hε (by norm_num)
  have hcover : ∀ y ∈ K, ∃ U ∈ 𝓝[S] x₀, ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧
      ∀ x ∈ U, ∀ y' ∈ W ∩ K, ‖Φ x y' - Φ x₀ y'‖ ≤ 2 * δ := by
    intro y hy
    have hpre : Function.uncurry Φ ⁻¹' Metric.ball (Φ x₀ y) δ ∈ 𝓝[S ×ˢ K] (x₀, y) :=
      hΦ (x₀, y) ⟨hx₀, hy⟩ (Metric.ball_mem_nhds _ hδ_pos)
    rw [nhdsWithin_prod_eq, Filter.mem_prod_iff] at hpre
    obtain ⟨U, hU, V, hV, hUV⟩ := hpre
    rw [mem_nhdsWithin] at hV
    obtain ⟨W, hW_open, hyW, hWK⟩ := hV
    refine ⟨U, hU, W, hW_open, hyW, fun x hxU y' hy' ↦ ?_⟩
    have h1 : dist (Φ x y') (Φ x₀ y) < δ :=
      Metric.mem_ball.mp (Set.mem_preimage.mp (hUV (Set.mk_mem_prod hxU (hWK hy'))))
    have h2 : dist (Φ x₀ y') (Φ x₀ y) < δ :=
      Metric.mem_ball.mp (Set.mem_preimage.mp
        (hUV (Set.mk_mem_prod (mem_of_mem_nhdsWithin hx₀ hU) (hWK hy'))))
    rw [← dist_eq_norm]
    calc dist (Φ x y') (Φ x₀ y')
        ≤ dist (Φ x y') (Φ x₀ y) + dist (Φ x₀ y) (Φ x₀ y') := dist_triangle _ _ _
      _ = dist (Φ x y') (Φ x₀ y) + dist (Φ x₀ y') (Φ x₀ y) := by rw [dist_comm (Φ x₀ y)]
      _ ≤ 2 * δ := by linarith
  choose U_y hU_y W_y hW_open hyW hUW_bnd using hcover
  obtain ⟨t, ht_sub⟩ := hK.elim_finite_subcover (fun y : K ↦ W_y y.1 y.2)
    (fun y ↦ hW_open y.1 y.2) (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyW y hy⟩)
  have hU_inter : (⋂ i ∈ t, U_y i.1 i.2) ∈ 𝓝[S] x₀ :=
    (Filter.biInter_mem t.finite_toSet).mpr fun i _ ↦ hU_y i.1 i.2
  refine Filter.mem_of_superset (Filter.inter_mem hU_inter self_mem_nhdsWithin) ?_
  rintro x ⟨hxU, hxS⟩
  change dist (∫ y, Φ x y ∂μ) (∫ y, Φ x₀ y ∂μ) < ε
  rw [dist_eq_norm, ← integral_sub (hint x hxS) (hint x₀ hx₀)]
  calc ‖∫ y, (Φ x y - Φ x₀ y) ∂μ‖
      ≤ ∫ y, ‖Φ x y - Φ x₀ y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _, (2 * δ) ∂μ :=
        integral_mono_ae ((hint x hxS).sub (hint x₀ hx₀)).norm (integrable_const _)
          (hae_K.mono fun y' hy' ↦ by
            obtain ⟨i, hit, hyW'⟩ := Set.mem_iUnion₂.mp (ht_sub hy')
            exact hUW_bnd i.1 i.2 x ((Set.mem_iInter₂.mp hxU) i hit) y' ⟨hyW', hy'⟩)
    _ = 2 * δ := by
        rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    _ < ε := by
        dsimp only [δ]
        linarith

private lemma continuous_mul_of_tsupport_subset_open_ans {X : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsOpen U) {ψ : X → ℂ} (hψ_cont : Continuous ψ)
    (hψ_sub : tsupport ψ ⊆ U) {f : X → ℂ} (hf : ContinuousOn f U) :
    Continuous (fun x ↦ ψ x * f x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx₀ : x₀ ∈ U
  · exact (hψ_cont.continuousOn.mul hf).continuousAt (hU.mem_nhds hx₀)
  · have hx_not : x₀ ∉ tsupport ψ := fun h ↦ hx₀ (hψ_sub h)
    have hnhds : (tsupport ψ)ᶜ ∈ 𝓝 x₀ := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hx_not
    have hev : (fun x ↦ ψ x * f x) =ᶠ[𝓝 x₀] 0 :=
      Filter.mem_of_superset hnhds fun x hx ↦ by
        change ψ x * f x = 0
        rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    exact continuousAt_const.congr hev.symm

/-- Entrywise inverse of `archInfToMixedMat`, transporting $\mathrm{Mat}_n(E_F)$ to
$\mathrm{Mat}_n(F_\infty)$ via `InfiniteAdeleRing.ringEquiv_mixedSpace`. -/
@[expose] def archMixedToInfMat {F : Type*} [Field F] {n : ℕ}
    (Z : ArchMixedMat F n) : Matrix (Fin n) (Fin n) (InfiniteAdeleRing F) :=
  Matrix.of fun i j ↦ (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (Z i j)

theorem archMixedToInfMat_apply {F : Type*} [Field F] {n : ℕ}
    (Z : ArchMixedMat F n) (i j : Fin n) :
    archMixedToInfMat Z i j = (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (Z i j) :=
  rfl

/-- Smoothness and Fréchet derivative formula on a dense automorphic model subspace $W_0 \subseteq
H$ along any continuous $\mathbb{R}$-linear family of square-zero matrices $Y : E_F \to
\mathrm{Mat}_n(E_F)$. -/
theorem contDiff_and_deriv_sqZero_slice_model {F : Type*} [Field F] [NumberField F] {n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ω : HeckeCharacter F} {π : ContRepresentation ℂ (GL (Fin n) (AdeleRing (𝓞 F) F)) H}
    (hπ : IsUnitaryCuspidalAutomorphicRep ω π)
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    (Y_mixed : mixedSpace F →L[ℝ] ArchMixedMat F n)
    (hY_mul : ∀ u₁ u₂ : mixedSpace F,
      archMixedToInfMat (Y_mixed u₁) * archMixedToInfMat (Y_mixed u₂) = 0) :
    ∃ W₀ : Submodule ℂ H, Dense (W₀ : Set H) ∧
      ∀ (g_base : GL (Fin n) (AdeleRing (𝓞 F) F)) (w : W₀) {η : ArchMixedMat F n → ℂ},
        IsAdmissibleArchBump η →
          ContDiff ℝ (⊤ : ℕ∞) (fun u : mixedSpace F ↦
            smoothCuspForm ω π η Kf w.1
              (g_base * glOfInfiniteAdele F n
                (addOneSqZeroGL (archMixedToInfMat (Y_mixed u)) (hY_mul u u)))) ∧
          ∀ (u₀ w_dir : mixedSpace F),
            (fderiv ℝ (fun u : mixedSpace F ↦
              smoothCuspForm ω π η Kf w.1
                (g_base * glOfInfiniteAdele F n
                  (addOneSqZeroGL (archMixedToInfMat (Y_mixed u)) (hY_mul u u)))) u₀) w_dir =
              smoothCuspForm ω π (nilBumpDeriv (Y_mixed w_dir) η) Kf w.1
                (g_base * glOfInfiniteAdele F n
                  (addOneSqZeroGL (archMixedToInfMat (Y_mixed u₀)) (hY_mul u₀ u₀))) := by
  let Y : mixedSpace F → Matrix (Fin n) (Fin n) (InfiniteAdeleRing F) :=
    fun u ↦ archMixedToInfMat (Y_mixed u)
  have _ : SecondCountableTopology (ArchMixedMat F n) :=
    secondCountableTopology_archMixedMat_ans F n
  obtain ⟨_, W₀, ι₀, _, _, _, _, _, hdense, _, _, hι_props, hmodel, _⟩ :=
    exists_dense_model_smoothCuspForm hπ
  refine ⟨W₀, hdense, fun g_base w ↦ ?_⟩
  let G_fin := GL (Fin n) (FiniteAdeleRing (𝓞 F) F)
  let _ : MeasurableSpace G_fin := borel G_fin
  have _ : BorelSpace G_fin := ⟨rfl⟩
  have _ : SecondCountableTopology G_fin := secondCountableTopology_finiteAdeleGL F n
  have _ : IsProbabilityMeasure (openCompactProbMeasure Kf) :=
    ⟨openCompactProbMeasure_univ_eq_one hKf⟩
  let μinf : Measure (ArchMixedMat F n) := Measure.addHaar
  let I_w : ArchMixedMat F n → ℂ := fun A' ↦
    ∫ kf, ι₀ w (g_base * (glOfInfiniteAdele F n (archMixedToInfGL A') * glOfFiniteAdele F n kf))
      ∂openCompactProbMeasure Kf
  have hIw_contOn : ContinuousOn I_w (archGLLocus F n) :=
    continuousOn_param_prob_ans (isOpenCompactSubgroup_iff.mp hKf).2
      (openCompactProbMeasure_compl_eq_zero hKf)
      ((hι_props w).1.continuousOn.comp
        (continuousOn_const.mul (ContinuousOn.mul
          ((continuous_glOfInfiniteAdele F n).continuousOn.comp
            (continuousOn_archMixedToInfGL.comp continuous_fst.continuousOn fun q hq ↦ hq.1)
            (mapsTo_univ _ _))
          ((continuous_glOfFiniteAdele F n).comp continuous_snd).continuousOn))
        (mapsTo_univ _ _))
      (fun _ _ ↦ (hι_props w).1.comp
        (continuous_const.mul (continuous_const.mul (continuous_glOfFiniteAdele F n))))
  have hY_mixed_apply : ∀ (u : mixedSpace F) (i j : Fin n),
      Y_mixed u i j = InfiniteAdeleRing.ringEquiv_mixedSpace F (Y u i j) := by
    intro u i j
    exact (RingEquiv.apply_symm_apply _ (Y_mixed u i j)).symm
  have hY_mixed_mul : ∀ (u₁ u₂ : mixedSpace F) (A : ArchMixedMat F n),
      leftMulMixedLin (Y_mixed u₁) (leftMulMixedLin (Y_mixed u₂) A) = 0 := by
    intro u₁ u₂ A
    funext i j
    rw [leftMulMixedLin_apply, mixedMatMul_apply]
    simp_rw [leftMulMixedLin_apply, mixedMatMul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hsum : (∑ m : Fin n, Y_mixed u₁ i m * (Y_mixed u₂ m l * A l j)) =
        (∑ m : Fin n, Y_mixed u₁ i m * Y_mixed u₂ m l) * A l j := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ (mul_assoc _ _ _).symm
    rw [hsum]
    have h0 : (∑ m : Fin n, Y_mixed u₁ i m * Y_mixed u₂ m l) = 0 := by
      simp_rw [hY_mixed_apply, ← map_mul, ← map_sum]
      have h0ij : (Y u₁ * Y u₂) i l = 0 := by rw [hY_mul u₁ u₂, Matrix.zero_apply]
      rw [Matrix.mul_apply] at h0ij
      rw [h0ij, map_zero]
    rw [h0, zero_mul]
  have h1_act : ∀ A : ArchMixedMat F n, leftMulMixedLin (archInfToMixedMat 1) A = A :=
    fun A ↦ LinearMap.congr_fun (leftMulMixedLin_one (F := F) (n := n)) A
  have hinv_symm : ∀ (u : mixedSpace F) (A' : ArchMixedMat F n),
      (leftMulMixedCLE (addOneSqZeroGL (Y u) (hY_mul u u))).symm A' =
        A' - leftMulMixedLin (Y_mixed u) A' := by
    intro u A'
    rw [leftMulMixedCLE_symm_apply, ← leftMulMixedLin_apply]
    have hinv_m : archInfToMixedMat (addOneSqZeroGL (Y u) (hY_mul u u))⁻¹ =
        archInfToMixedMat 1 - Y_mixed u := by
      funext i j
      rw [archInfToMixedMat_apply]
      change InfiniteAdeleRing.ringEquiv_mixedSpace F
        (((1 : GL (Fin n) (InfiniteAdeleRing F)).val - Y u) i j) = _
      rw [Matrix.sub_apply, map_sub, ← archInfToMixedMat_apply, ← hY_mixed_apply, Pi.sub_apply,
        Pi.sub_apply]
    rw [hinv_m]
    funext i j
    simp only [leftMulMixedLin_apply, mixedMatMul_apply, Pi.sub_apply]
    rw [← congrFun (congrFun (h1_act A') i) j, leftMulMixedLin_apply, mixedMatMul_apply,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ sub_mul _ _ _
  have hfwd_act : ∀ (u : mixedSpace F) (A : ArchMixedMat F n),
      leftMulMixedCLE (addOneSqZeroGL (Y u) (hY_mul u u)) A =
        A + leftMulMixedLin (Y_mixed u) A := by
    intro u A
    rw [leftMulMixedCLE_apply, ← leftMulMixedLin_apply]
    have hfwd_m : archInfToMixedMat (addOneSqZeroGL (Y u) (hY_mul u u)) =
        archInfToMixedMat 1 + Y_mixed u := by
      funext i j
      rw [archInfToMixedMat_apply]
      change InfiniteAdeleRing.ringEquiv_mixedSpace F
        (((1 : GL (Fin n) (InfiniteAdeleRing F)).val + Y u) i j) = _
      rw [Matrix.add_apply, map_add, ← archInfToMixedMat_apply, ← hY_mixed_apply, Pi.add_apply,
        Pi.add_apply]
    rw [hfwd_m]
    funext i j
    simp only [leftMulMixedLin_apply, mixedMatMul_apply, Pi.add_apply]
    rw [← congrFun (congrFun (h1_act A) i) j, leftMulMixedLin_apply, mixedMatMul_apply,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ add_mul _ _ _
  have hdet_inv : ∀ u : mixedSpace F,
      LinearMap.det ((leftMulMixedCLE (addOneSqZeroGL (Y u) (hY_mul u u))).symm :
        ArchMixedMat F n →ₗ[ℝ] ArchMixedMat F n) = 1 := by
    intro u
    have heq_lin : ((leftMulMixedCLE (addOneSqZeroGL (Y u) (hY_mul u u))).symm :
        ArchMixedMat F n →ₗ[ℝ] ArchMixedMat F n) =
        LinearMap.id + leftMulMixedLin (-Y_mixed u) := by
      refine LinearMap.ext fun A' ↦ ?_
      change (leftMulMixedCLE (addOneSqZeroGL (Y u) (hY_mul u u))).symm A' = _
      rw [hinv_symm]
      funext i j
      simp only [LinearMap.add_apply, LinearMap.id_apply, Pi.sub_apply, Pi.add_apply,
        leftMulMixedLin_apply, mixedMatMul_apply, Pi.neg_apply]
      have hneg_s : (∑ l : Fin n, (-Y_mixed u i l) * A' l j) =
          -(∑ l : Fin n, Y_mixed u i l * A' l j) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ neg_mul _ _
      rw [hneg_s, sub_eq_add_neg]
    have hsq0 : (leftMulMixedLin (-Y_mixed u)).comp (leftMulMixedLin (-Y_mixed u)) = 0 := by
      refine LinearMap.ext fun A' ↦ ?_
      have hneg_act : ∀ B, leftMulMixedLin (-Y_mixed u) B = -leftMulMixedLin (Y_mixed u) B := by
        intro B
        funext i j
        simp only [leftMulMixedLin_apply, mixedMatMul_apply, Pi.neg_apply]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ neg_mul _ _
      rw [LinearMap.comp_apply, hneg_act, hneg_act, map_neg, neg_neg, hY_mixed_mul]
      rfl
    rw [heq_lin]
    exact det_id_add_eq_one_of_sq_zero hsq0
  have hpull : ∀ {η : ArchMixedMat F n → ℂ}, IsAdmissibleArchBump η → ∀ u : mixedSpace F,
      smoothCuspForm ω π η Kf w.1
          (g_base * glOfInfiniteAdele F n (addOneSqZeroGL (Y u) (hY_mul u u))) =
        ∫ A', η (A' - leftMulMixedLin (Y_mixed u) A') * I_w A' ∂μinf := by
    intro η hη u
    obtain ⟨hη_cd, _, hη_loc⟩ := isAdmissibleArchBump_iff.mp hη
    rw [(hmodel hη hKf).2 w]
    let e := leftMulMixedCLE (addOneSqZeroGL (Y u) (hY_mul u u))
    have hmap_haar : Measure.map e μinf = μinf := by
      ext T hT
      rw [Measure.map_apply e.continuous.measurable hT]
      have hh := Measure.addHaar_preimage_continuousLinearEquiv μinf e T
      rw [hdet_inv u, abs_one, ENNReal.ofReal_one, one_mul] at hh
      exact hh
    let G_p : ArchMixedMat F n → ℂ := fun A' ↦ η (e.symm A') * I_w A'
    have hGp_cont : Continuous G_p := by
      have hcl_img : IsClosed (e '' tsupport η) :=
        e.toHomeomorph.isClosedMap (tsupport η) (isClosed_tsupport η)
      have hts_sub : tsupport (fun A' ↦ η (e.symm A')) ⊆ archGLLocus F n := by
        refine (closure_minimal (t := e '' tsupport η)
          (fun A' hA' ↦ ⟨e.symm A', subset_tsupport η hA', e.apply_symm_apply A'⟩)
          hcl_img).trans ?_
        rintro _ ⟨A, hA, rfl⟩
        have hAl : A ∈ archGLLocus F n := mem_archGLLocus_iff.mpr (hη_loc A hA)
        have heA : e A = archInfToMixedMat (addOneSqZeroGL (Y u) (hY_mul u u) *
            archMixedToInfGL A) := by
          rw [leftMulMixedCLE_apply, archInfToMixedMat_mul, archInfToMixedMat_archMixedToInfGL hAl]
        rw [heA]
        exact archInfToMixedMat_mem_locus _
      exact continuous_mul_of_tsupport_subset_open_ans (isOpen_archGLLocus F n)
        (hη_cd.continuous.comp e.symm.continuous) hts_sub hIw_contOn
    have hrhs : (∫ A', η (A' - leftMulMixedLin (Y_mixed u) A') * I_w A' ∂μinf) =
        ∫ A, G_p (e A) ∂μinf := by
      simp_rw [← hinv_symm u]
      change (∫ A', G_p A' ∂μinf) = ∫ A, G_p (e A) ∂μinf
      rw [← integral_map e.continuous.aemeasurable hGp_cont.aestronglyMeasurable, hmap_haar]
    rw [hrhs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
    dsimp only [G_p, I_w]
    rw [e.symm_apply_apply]
    by_cases hAs : A ∈ tsupport η
    · have hAl : A ∈ archGLLocus F n := mem_archGLLocus_iff.mpr (hη_loc A hAs)
      have heA : archMixedToInfGL (e A) =
          addOneSqZeroGL (Y u) (hY_mul u u) * archMixedToInfGL A := by
        rw [leftMulMixedCLE_apply, ← archInfToMixedMat_archMixedToInfGL hAl,
          ← archInfToMixedMat_mul, archMixedToInfGL_archInfToMixedMat,
          archInfToMixedMat_archMixedToInfGL hAl]
      rw [heA]
      congr 1
      congr 1
      funext kf
      rw [map_mul, mul_assoc g_base, mul_assoc]
    · rw [image_eq_zero_of_notMem_tsupport hAs, zero_mul, zero_mul]
  have hstep1 : ∀ {η : ArchMixedMat F n → ℂ}, IsAdmissibleArchBump η →
      ∀ u₀ : mixedSpace F,
        ∃ L : mixedSpace F →L[ℝ] ℂ,
          HasFDerivAt (fun u : mixedSpace F ↦
            smoothCuspForm ω π η Kf w.1
              (g_base * glOfInfiniteAdele F n (addOneSqZeroGL (Y u) (hY_mul u u)))) L u₀ ∧
          ∀ w_dir : mixedSpace F,
            L w_dir = smoothCuspForm ω π (nilBumpDeriv (Y_mixed w_dir) η) Kf w.1
              (g_base * glOfInfiniteAdele F n (addOneSqZeroGL (Y u₀) (hY_mul u₀ u₀))) := by
    intro η hη u₀
    obtain ⟨hη_cd, hη_supp, hη_loc⟩ := isAdmissibleArchBump_iff.mp hη
    obtain ⟨hη_diff, hη_fd_cd⟩ := contDiff_infty_iff_fderiv.mp hη_cd
    let fwdMap : mixedSpace F × ArchMixedMat F n → ArchMixedMat F n :=
      fun p ↦ p.2 + leftMulMixedLin (Y_mixed p.1) p.2
    have hfwd_cd : ContDiff ℝ (⊤ : ℕ∞) fwdMap :=
      contDiff_snd.add ((contDiff_leftMulMixed_pair F n).comp
        ((Y_mixed.contDiff.comp contDiff_fst).prodMk contDiff_snd))
    let K_supp : Set (ArchMixedMat F n) := fwdMap '' (Metric.closedBall u₀ 1 ×ˢ tsupport η)
    have hK_comp : IsCompact K_supp :=
      ((isCompact_closedBall u₀ 1).prod hη_supp).image hfwd_cd.continuous
    have hK_loc : K_supp ⊆ archGLLocus F n := by
      rintro _ ⟨⟨u, A⟩, ⟨_, hA⟩, rfl⟩
      have hAl : A ∈ archGLLocus F n := mem_archGLLocus_iff.mpr (hη_loc A hA)
      have heA : fwdMap (u, A) = archInfToMixedMat
          (addOneSqZeroGL (Y u) (hY_mul u u) * archMixedToInfGL A) := by
        dsimp only [fwdMap]
        rw [← hfwd_act u A, leftMulMixedCLE_apply, archInfToMixedMat_mul,
          archInfToMixedMat_archMixedToInfGL hAl]
      rw [heA]
      exact archInfToMixedMat_mem_locus _
    let subMap : mixedSpace F × ArchMixedMat F n → ArchMixedMat F n :=
      fun p ↦ p.2 - leftMulMixedLin (Y_mixed p.1) p.2
    have hsub_cd : ContDiff ℝ (⊤ : ℕ∞) subMap :=
      contDiff_snd.sub ((contDiff_leftMulMixed_pair F n).comp
        ((Y_mixed.contDiff.comp contDiff_fst).prodMk contDiff_snd))
    have hout_zero : ∀ {ζ : ArchMixedMat F n → ℂ}, tsupport ζ ⊆ tsupport η →
        ∀ u ∈ Metric.ball u₀ 1, ∀ A' ∉ K_supp, ζ (subMap (u, A')) = 0 := by
      intro ζ hζ_sub u hu A' hA'
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hA' ?_
      refine ⟨(u, subMap (u, A')), ⟨Metric.ball_subset_closedBall hu, hζ_sub hmem⟩, ?_⟩
      dsimp only [fwdMap, subMap]
      rw [map_sub, hY_mixed_mul u u A', sub_zero, sub_add_cancel]
    let F_int : mixedSpace F → ArchMixedMat F n → ℂ :=
      fun u A' ↦ η (subMap (u, A')) * I_w A'
    let dirCLM : ArchMixedMat F n → (mixedSpace F →L[ℝ] ArchMixedMat F n) :=
      fun A' ↦ LinearMap.toContinuousLinearMap
        { toFun := fun w_dir ↦ -leftMulMixedLin (Y_mixed w_dir) A'
          map_add' := fun w₁ w₂ ↦ by
            funext i j
            simp only [map_add, leftMulMixedLin_apply, mixedMatMul_apply, Pi.neg_apply,
              Pi.add_apply, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun l _ ↦ by rw [add_mul, neg_add]
          map_smul' := fun r w_dir ↦ by
            funext i j
            simp only [map_smul, RingHom.id_apply, leftMulMixedLin_apply, mixedMatMul_apply,
              Pi.neg_apply, Pi.smul_apply, Finset.smul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun l _ ↦ Prod.ext (funext fun w' ↦ ?_)
              (funext fun w' ↦ ?_)
            · change -((r * (Y_mixed w_dir i l).1 w') * (A' l j).1 w') =
                r * -((Y_mixed w_dir i l).1 w' * (A' l j).1 w')
              ring
            · change -(((r : ℂ) * (Y_mixed w_dir i l).2 w') * (A' l j).2 w') =
                (r : ℂ) * -((Y_mixed w_dir i l).2 w' * (A' l j).2 w')
              ring }
    have hdir_apply : ∀ (A' : ArchMixedMat F n) (w_dir : mixedSpace F),
        dirCLM A' w_dir = -leftMulMixedLin (Y_mixed w_dir) A' := fun _ _ ↦ rfl
    have hdir_cont : Continuous dirCLM :=
      (contDiff_zero (𝕜 := ℝ)).mp <| contDiff_clm_apply_iff.mpr fun w_dir ↦ by
        simp_rw [hdir_apply]
        exact (leftMulMixedLin (Y_mixed w_dir)).toContinuousLinearMap.contDiff.neg
    let mulR : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ).flip
    have hhasFD_pt : ∀ (u : mixedSpace F) (A' : ArchMixedMat F n),
        HasFDerivAt (fun y ↦ F_int y A')
          ((mulR (I_w A')).comp
            ((fderiv ℝ η (subMap (u, A'))).comp (dirCLM A'))) u := by
      intro u A'
      have hsub_fd : HasFDerivAt (fun y ↦ subMap (y, A')) (dirCLM A') u := by
        have hlin : (fun y : mixedSpace F ↦ subMap (y, A')) =
            fun y ↦ A' + dirCLM A' y := by
          funext y
          rw [hdir_apply]
          exact sub_eq_add_neg _ _
        rw [hlin]
        exact (dirCLM A').hasFDerivAt.const_add A'
      have hcomp_η : HasFDerivAt (fun y ↦ η (subMap (y, A')))
          ((fderiv ℝ η (subMap (u, A'))).comp (dirCLM A')) u :=
        (hη_diff (subMap (u, A'))).hasFDerivAt.comp u hsub_fd
      exact (mulR (I_w A')).hasFDerivAt.comp u hcomp_η
    have hF1 : ContinuousOn (Function.uncurry F_int) (Metric.ball u₀ 1 ×ˢ K_supp) :=
      (hη_cd.continuous.comp hsub_cd.continuous).continuousOn.mul
        ((hIw_contOn.mono hK_loc).comp continuous_snd.continuousOn fun _ hp ↦ hp.2)
    have hF2 : ∀ A' ∈ K_supp, DifferentiableOn ℝ (fun y ↦ F_int y A') (Metric.ball u₀ 1) :=
      fun A' _ u _ ↦ (hhasFD_pt u A').differentiableAt.differentiableWithinAt
    have hF3 : ContinuousOn (fun p : mixedSpace F × ArchMixedMat F n ↦
        fderiv ℝ (fun y ↦ F_int y p.2) p.1) (Metric.ball u₀ 1 ×ˢ K_supp) := by
      have hfderiv_eq : ∀ p : mixedSpace F × ArchMixedMat F n,
          fderiv ℝ (fun y ↦ F_int y p.2) p.1 =
            (mulR (I_w p.2)).comp
              ((fderiv ℝ η (subMap p)).comp (dirCLM p.2)) :=
        fun p ↦ (hhasFD_pt p.1 p.2).fderiv
      simp_rw [hfderiv_eq]
      have hc_inner : Continuous (fun p : mixedSpace F × ArchMixedMat F n ↦
          (fderiv ℝ η (subMap p)).comp (dirCLM p.2)) :=
        (hη_fd_cd.continuous.comp hsub_cd.continuous).clm_comp
          (hdir_cont.comp continuous_snd)
      have hc_mulR : ContinuousOn (fun p : mixedSpace F × ArchMixedMat F n ↦
          mulR (I_w p.2)) (Metric.ball u₀ 1 ×ˢ K_supp) :=
        mulR.continuous.continuousOn.comp
          ((hIw_contOn.mono hK_loc).comp continuous_snd.continuousOn fun _ hp ↦ hp.2)
          (mapsTo_univ _ _)
      exact hc_mulR.clm_comp hc_inner.continuousOn
    have hparam := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := μinf)
      (Metric.ball_mem_nhds u₀ zero_lt_one) hK_comp hK_comp.measurableSet
      hK_comp.measure_lt_top.ne Subset.rfl hF1 hF2 hF3
    have hev_eq : (fun u : mixedSpace F ↦ ∫ A' in K_supp, F_int u A' ∂μinf) =ᶠ[𝓝 u₀]
        fun u ↦ smoothCuspForm ω π η Kf w.1
          (g_base * glOfInfiniteAdele F n (addOneSqZeroGL (Y u) (hY_mul u u))) := by
      refine Filter.mem_of_superset (Metric.ball_mem_nhds u₀ zero_lt_one) fun u hu ↦ ?_
      change (∫ A' in K_supp, F_int u A' ∂μinf) =
        smoothCuspForm ω π η Kf w.1
          (g_base * glOfInfiniteAdele F n (addOneSqZeroGL (Y u) (hY_mul u u)))
      rw [hpull hη u]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun A' hA' ↦ ?_
      dsimp only [F_int]
      rw [hout_zero Subset.rfl u hu A' hA', zero_mul]
    let L₀ := ∫ A' in K_supp, fderiv ℝ (fun y ↦ F_int y A') u₀ ∂μinf
    refine ⟨L₀, hparam.congr_of_eventuallyEq hev_eq.symm, fun w_dir ↦ ?_⟩
    have hint_L : IntegrableOn (fun A' ↦ fderiv ℝ (fun y ↦ F_int y A') u₀) K_supp μinf := by
      have hc_u₀ : ContinuousOn (fun A' ↦ fderiv ℝ (fun y ↦ F_int y A') u₀) K_supp :=
        hF3.comp (continuous_const.prodMk continuous_id).continuousOn
          fun A' hA' ↦ ⟨Metric.mem_ball_self zero_lt_one, hA'⟩
      exact hc_u₀.integrableOn_compact hK_comp
    dsimp only [L₀]
    rw [ContinuousLinearMap.integral_apply hint_L w_dir]
    obtain ⟨hnb_adm, hnb_sub⟩ := isAdmissibleArchBump_nilBumpDeriv (Y_mixed w_dir) hη
    rw [hpull hnb_adm u₀]
    have hpt_eval : ∀ A' : ArchMixedMat F n,
        (fderiv ℝ (fun y ↦ F_int y A') u₀) w_dir =
          nilBumpDeriv (Y_mixed w_dir) η (subMap (u₀, A')) * I_w A' := by
      intro A'
      have hsub_act : leftMulMixedLin (Y_mixed w_dir) (subMap (u₀, A')) =
          leftMulMixedLin (Y_mixed w_dir) A' := by
        dsimp only [subMap]
        rw [map_sub, hY_mixed_mul w_dir u₀ A', sub_zero]
      rw [(hhasFD_pt u₀ A').fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, hdir_apply, map_neg, ← hsub_act]
      rfl
    simp_rw [hpt_eval]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun A' hA' ↦ ?_
    rw [hout_zero hnb_sub u₀ (Metric.mem_ball_self zero_lt_one) A' hA', zero_mul]
  intro η hη
  have hderiv_eval : ∀ {ζ : ArchMixedMat F n → ℂ}, IsAdmissibleArchBump ζ →
      Differentiable ℝ (fun u : mixedSpace F ↦
        smoothCuspForm ω π ζ Kf w.1
          (g_base * glOfInfiniteAdele F n (addOneSqZeroGL (Y u) (hY_mul u u)))) ∧
      ∀ (u₀ w_dir : mixedSpace F),
        (fderiv ℝ (fun u : mixedSpace F ↦
          smoothCuspForm ω π ζ Kf w.1
            (g_base * glOfInfiniteAdele F n (addOneSqZeroGL (Y u) (hY_mul u u)))) u₀) w_dir =
          smoothCuspForm ω π (nilBumpDeriv (Y_mixed w_dir) ζ) Kf w.1
            (g_base * glOfInfiniteAdele F n (addOneSqZeroGL (Y u₀) (hY_mul u₀ u₀))) := by
    intro ζ hζ
    refine ⟨fun u₀ ↦ ?_, fun u₀ w_dir ↦ ?_⟩
    · obtain ⟨L, hL, _⟩ := hstep1 hζ u₀
      exact hL.differentiableAt
    · obtain ⟨L, hL, hL_ev⟩ := hstep1 hζ u₀
      rw [hL.fderiv, hL_ev]
  refine ⟨contDiff_infty.mpr fun m ↦ ?_, (hderiv_eval hη).2⟩
  have hm_all : ∀ (k : ℕ) {ζ : ArchMixedMat F n → ℂ}, IsAdmissibleArchBump ζ →
      ContDiff ℝ k (fun u : mixedSpace F ↦
        smoothCuspForm ω π ζ Kf w.1
          (g_base * glOfInfiniteAdele F n (addOneSqZeroGL (Y u) (hY_mul u u)))) := by
    intro k
    induction k with
    | zero =>
      intro ζ hζ
      exact contDiff_zero.mpr (hderiv_eval hζ).1.continuous
    | succ k ih =>
      intro ζ hζ
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv_apply]
      refine ⟨(hderiv_eval hζ).1, fun hk ↦ absurd hk (by simp), fun w_dir ↦ ?_⟩
      have hfun_d : (fun u : mixedSpace F ↦
          (fderiv ℝ (fun y ↦ smoothCuspForm ω π ζ Kf w.1
            (g_base * glOfInfiniteAdele F n (addOneSqZeroGL (Y y) (hY_mul y y)))) u) w_dir) =
          fun u ↦ smoothCuspForm ω π (nilBumpDeriv (Y_mixed w_dir) ζ) Kf w.1
            (g_base * glOfInfiniteAdele F n (addOneSqZeroGL (Y u) (hY_mul u u))) :=
        funext fun u ↦ (hderiv_eval hζ).2 u w_dir
      rw [hfun_d]
      exact ih (isAdmissibleArchBump_nilBumpDeriv (Y_mixed w_dir) hζ).1
  exact hm_all m hη

end SqZeroAndBumpDeriv

/-! ### 2. Two-Block Elementary Conjugation and Uniform Finite Level Invariance -/

section TwoBlockConj

private lemma isUpperUnipotent_inv_ans {n : ℕ} {R : Type*} [CommRing R]
    {u : GL (Fin n) R} (hu : IsUpperUnipotent u) :
    IsUpperUnipotent u⁻¹ := by
  obtain ⟨hu_diag, hu_low⟩ := (isUpperUnipotent_iff u).mp hu
  have hlow : ∀ d : ℕ, ∀ i j : Fin n, j < i → j.1 < d → (u⁻¹).val i j = 0 := by
    intro d
    induction d with
    | zero =>
      intro _ j _ hd
      omega
    | succ d ih =>
      intro i j hji hd
      have hmul := congrFun (congrFun (Units.inv_mul u) i) j
      rw [Matrix.mul_apply, Matrix.one_apply_ne hji.ne', Finset.sum_eq_single j] at hmul
      · rw [hu_diag j, mul_one] at hmul
        exact hmul
      · intro k _ hkj
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · have : k.1 < j.1 := hlt
          rw [ih i k (hlt.trans hji) (by omega), zero_mul]
        · rw [hu_low k j hgt, mul_zero]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
  have hsub : ∀ i j : Fin n, j < i → (u⁻¹).val i j = 0 :=
    fun i j hji ↦ hlow (j.1 + 1) i j hji (Nat.lt_succ_self _)
  rw [isUpperUnipotent_iff]
  refine ⟨fun i ↦ ?_, hsub⟩
  have hmul := congrFun (congrFun (Units.mul_inv u) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single i] at hmul
  · rw [hu_diag i, one_mul] at hmul
    exact hmul
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [hu_low i k hlt, zero_mul]
    · rw [hsub k i hgt, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Single-entry matrix $E_{p_1, r + p_2}(z)$ in the upper-right $r \times (n - r)$ block. -/
@[expose] def twoBlockSingleMat {n r : ℕ} (_hr : r ≤ n) {A : Type*} [Zero A]
    (p : Fin r × Fin (n - r)) (z : A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j : Fin n ↦
    if i.1 = p.1.1 ∧ j.1 = r + p.2.1 then z else 0

theorem twoBlockSingleMat_apply {n r : ℕ} (hr : r ≤ n) {A : Type*} [Zero A]
    (p : Fin r × Fin (n - r)) (z : A) (i j : Fin n) :
    twoBlockSingleMat hr p z i j = if i.1 = p.1.1 ∧ j.1 = r + p.2.1 then z else 0 :=
  rfl

/-- Matrix representation of `twoBlockUnipotentGL hr (Pi.single p z)`. -/
theorem twoBlockUnipotentGL_single_val {n r : ℕ} (hr : r ≤ n) {A : Type*} [CommRing A]
    (p : Fin r × Fin (n - r)) (z : A) :
    (twoBlockUnipotentGL hr (Pi.single p z)).val = 1 + twoBlockSingleMat hr p z := by
  refine Matrix.ext fun i j ↦ ?_
  rw [twoBlockUnipotentGL_val_apply, Matrix.add_apply, Matrix.one_apply]
  dsimp only [twoBlockSingleMat]
  simp only [Matrix.of_apply]
  by_cases hi : i.1 < r
  · by_cases hj : r ≤ j.1
    · simp only [hi, hj, ↓reduceDIte]
      by_cases hp : (⟨i.1, hi⟩ : Fin r) = p.1 ∧ (⟨j.1 - r, by omega⟩ : Fin (n - r)) = p.2
      · obtain ⟨hp1, hp2⟩ := hp
        have hi_eq : i.1 = p.1.1 := congrArg Fin.val hp1
        have hj_eq : j.1 = r + p.2.1 := by
          have hsub : j.1 - r = p.2.1 := congrArg Fin.val hp2
          omega
        have hp_pair : (⟨i.1, hi⟩, ⟨j.1 - r, by omega⟩) = p := Prod.ext hp1 hp2
        rw [hp_pair, Pi.single_eq_same]
        simp only [hi_eq, hj_eq, and_self, ↓reduceIte]
      · have hp_ne : (⟨i.1, hi⟩, ⟨j.1 - r, by omega⟩) ≠ p :=
          fun h ↦ hp ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
        have hnot_eq : ¬(i.1 = p.1.1 ∧ j.1 = r + p.2.1) := by
          rintro ⟨hi_eq, hj_eq⟩
          have hp2 : (⟨j.1 - r, by omega⟩ : Fin (n - r)) = p.2 := by
            apply Fin.ext
            dsimp only
            omega
          exact hp ⟨Fin.ext hi_eq, hp2⟩
        rw [Pi.single_eq_of_ne hp_ne]
        simp only [hnot_eq, ↓reduceIte]
    · have hnot : ¬(i.1 = p.1.1 ∧ j.1 = r + p.2.1) := by
        rintro ⟨_, hj_eq⟩
        omega
      simp only [hi, hj, ↓reduceDIte, hnot, ↓reduceIte]
  · have hnot : ¬(i.1 = p.1.1 ∧ j.1 = r + p.2.1) := by
      rintro ⟨hi_eq, _⟩
      exact hi (hi_eq ▸ p.1.isLt)
    simp only [hi, ↓reduceDIte, hnot, ↓reduceIte]

private lemma twoBlockSingleMat_mul_eq_zero {n r : ℕ} (hr : r ≤ n) {A : Type*} [CommRing A]
    (p : Fin r × Fin (n - r)) (z₁ z₂ : A) :
    twoBlockSingleMat hr p z₁ * twoBlockSingleMat hr p z₂ = 0 := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  dsimp only [twoBlockSingleMat]
  simp only [Matrix.of_apply]
  by_cases hl : l.1 < r
  · have hnot : ¬(l.1 = r + p.2.1) := by omega
    simp [hnot]
  · have hnot : ¬(l.1 = p.1.1) := fun h ↦ hl (h ▸ p.1.isLt)
    simp [hnot]

/-- Continuity of `twoBlockUnipotentGL hr` over any topological commutative ring $A$. -/
theorem continuous_twoBlockUnipotentGL {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] {n r : ℕ} (hr : r ≤ n) :
    Continuous (twoBlockUnipotentGL hr : (Fin r × Fin (n - r) → A) → GL (Fin n) A) := by
  rw [(Units.isEmbedding_embedProduct (M := Matrix (Fin n) (Fin n) A)).continuous_iff]
  have hv : Continuous (fun X : Fin r × Fin (n - r) → A ↦ (twoBlockUnipotentGL hr X).val) := by
    refine continuous_matrix fun i j ↦ ?_
    simp_rw [twoBlockUnipotentGL_val_apply]
    refine continuous_const.add ?_
    by_cases hi : i.1 < r
    · by_cases hj : r ≤ j.1
      · simp only [hi, hj, ↓reduceDIte]
        exact continuous_apply ((⟨i.1, hi⟩, ⟨j.1 - r, by omega⟩) : Fin r × Fin (n - r))
      · simp only [hi, hj, ↓reduceDIte]
        exact continuous_const
    · simp only [hi, ↓reduceDIte]
      exact continuous_const
  have hi : Continuous (fun X : Fin r × Fin (n - r) → A ↦ ((twoBlockUnipotentGL hr X)⁻¹).val) := by
    have hinv_eq : ∀ X : Fin r × Fin (n - r) → A,
        (twoBlockUnipotentGL hr X)⁻¹ = twoBlockUnipotentGL hr (-X) := by
      intro X
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← twoBlockUnipotentGL_add, add_neg_cancel, twoBlockUnipotentGL_zero]
    simp_rw [hinv_eq]
    exact hv.comp continuous_neg
  exact hv.prodMk (MulOpposite.continuous_op.comp hi)

private lemma continuous_conj_twoBlockSingle {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] {n r : ℕ} (hr : r ≤ n) (p : Fin r × Fin (n - r)) :
    Continuous (fun q : GL (Fin n) A × A ↦
      q.1⁻¹ * twoBlockUnipotentGL hr (Pi.single p q.2) * q.1) := by
  have hunip : Continuous (fun y : A ↦ twoBlockUnipotentGL hr (Pi.single p y)) :=
    (continuous_twoBlockUnipotentGL hr).comp (continuous_pi fun q ↦ by
      by_cases hqp : q = p
      · subst hqp
        simp only [Pi.single_eq_same]
        exact continuous_id
      · simp only [Pi.single_eq_of_ne hqp]
        exact continuous_const)
  exact (continuous_fst.inv.mul (hunip.comp continuous_snd)).mul continuous_fst

/-- Square-zero orthogonality of conjugated elementary two-block matrices. -/
theorem conj_twoBlockSingleMat_mul_eq_zero {n r : ℕ} (hr : r ≤ n) {A : Type*} [CommRing A]
    (g : GL (Fin n) A) (p : Fin r × Fin (n - r)) (z₁ z₂ : A) :
    ((g⁻¹).val * twoBlockSingleMat hr p z₁ * g.val) *
      ((g⁻¹).val * twoBlockSingleMat hr p z₂ * g.val) = 0 := by
  calc ((g⁻¹).val * twoBlockSingleMat hr p z₁ * g.val) *
          ((g⁻¹).val * twoBlockSingleMat hr p z₂ * g.val)
      = (g⁻¹).val * twoBlockSingleMat hr p z₁ * (g.val * (g⁻¹).val) *
          twoBlockSingleMat hr p z₂ * g.val := by noncomm_ring
    _ = (g⁻¹).val * (twoBlockSingleMat hr p z₁ * twoBlockSingleMat hr p z₂) * g.val := by
        rw [Units.mul_inv, mul_one, mul_assoc ((g⁻¹).val)]
    _ = 0 := by rw [twoBlockSingleMat_mul_eq_zero, mul_zero, zero_mul]

/-- Right-conjugation of an archimedean two-block single-entry unipotent across $g_0 \in
\mathrm{GL}_n(\mathbb{A}_F)$. -/
theorem twoBlockSingle_inf_conj_right {F : Type*} [Field F] [NumberField F] {n r : ℕ}
    (hr : r ≤ n) (p : Fin r × Fin (n - r)) (z_inf : InfiniteAdeleRing F)
    (g₀ : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    twoBlockUnipotentGL (A := AdeleRing (𝓞 F) F) hr (Pi.single p (z_inf, 0)) * g₀ =
      g₀ * glOfInfiniteAdele F n
        (addOneSqZeroGL
          (((glInfProj F n g₀)⁻¹).val * twoBlockSingleMat hr p z_inf * (glInfProj F n g₀).val)
          (conj_twoBlockSingleMat_mul_eq_zero hr (glInfProj F n g₀) p z_inf z_inf)) := by
  have hg₀ := glOfInfiniteAdele_mul_glOfFiniteAdele_proj F g₀
  have h1_inf : twoBlockUnipotentGL (A := AdeleRing (𝓞 F) F) hr (Pi.single p (z_inf, 0)) =
      glOfInfiniteAdele F n (twoBlockUnipotentGL hr (Pi.single p z_inf)) := by
    apply Units.ext
    refine Matrix.ext fun i j ↦ ?_
    rw [twoBlockUnipotentGL_single_val, glOfInfiniteAdele_def, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MonoidHom.inl_apply, glProdEquiv_val_apply,
      twoBlockUnipotentGL_single_val]
    dsimp only [twoBlockSingleMat]
    simp only [Matrix.add_apply, Matrix.of_apply, Units.val_one]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add]
      by_cases hij : i = j
      · subst hij
        have hnot : ¬(i.1 = p.1.1 ∧ i.1 = r + p.2.1) := by omega
        simp only [Matrix.one_apply_eq, hnot, ↓reduceIte, Prod.fst_one, Prod.fst_zero, add_zero]
      · simp only [Matrix.one_apply_ne hij, Prod.fst_zero]
        by_cases hp_ij : i.1 = p.1.1 ∧ j.1 = r + p.2.1
        · simp only [hp_ij, and_self, ↓reduceIte, zero_add]
        · simp only [hp_ij, ↓reduceIte, Prod.fst_zero, add_zero]
    · rw [Prod.snd_add]
      by_cases hij : i = j
      · subst hij
        have hnot : ¬(i.1 = p.1.1 ∧ i.1 = r + p.2.1) := by omega
        simp only [Matrix.one_apply_eq, hnot, ↓reduceIte]
        exact add_zero 1
      · simp only [Matrix.one_apply_ne hij]
        by_cases hp_ij : i.1 = p.1.1 ∧ j.1 = r + p.2.1
        · simp only [hp_ij, and_self, ↓reduceIte]
          exact add_zero 0
        · simp only [hp_ij, ↓reduceIte]
          exact add_zero 0
  have hconj_inf : twoBlockUnipotentGL hr (Pi.single p z_inf) * glInfProj F n g₀ =
      glInfProj F n g₀ * addOneSqZeroGL
        (((glInfProj F n g₀)⁻¹).val * twoBlockSingleMat hr p z_inf * (glInfProj F n g₀).val)
        (conj_twoBlockSingleMat_mul_eq_zero hr (glInfProj F n g₀) p z_inf z_inf) := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, twoBlockUnipotentGL_single_val]
    change (1 + twoBlockSingleMat hr p z_inf) * (glInfProj F n g₀).val =
      (glInfProj F n g₀).val * (1 + ((glInfProj F n g₀)⁻¹).val * twoBlockSingleMat hr p z_inf *
        (glInfProj F n g₀).val)
    calc (1 + twoBlockSingleMat hr p z_inf) * (glInfProj F n g₀).val
        = (glInfProj F n g₀).val +
            ((glInfProj F n g₀).val * ((glInfProj F n g₀)⁻¹).val) *
              twoBlockSingleMat hr p z_inf * (glInfProj F n g₀).val := by
          rw [Units.mul_inv, one_mul, add_mul, one_mul]
      _ = (glInfProj F n g₀).val * (1 + ((glInfProj F n g₀)⁻¹).val *
            twoBlockSingleMat hr p z_inf * (glInfProj F n g₀).val) := by noncomm_ring
  calc twoBlockUnipotentGL (A := AdeleRing (𝓞 F) F) hr (Pi.single p (z_inf, 0)) * g₀
      = glOfInfiniteAdele F n (twoBlockUnipotentGL hr (Pi.single p z_inf)) *
          (glOfInfiniteAdele F n (glInfProj F n g₀) * glOfFiniteAdele F n (glFinProj F n g₀)) := by
        rw [h1_inf, hg₀]
    _ = (glOfInfiniteAdele F n (twoBlockUnipotentGL hr (Pi.single p z_inf)) *
          glOfInfiniteAdele F n (glInfProj F n g₀)) *
          glOfFiniteAdele F n (glFinProj F n g₀) := (mul_assoc _ _ _).symm
    _ = glOfInfiniteAdele F n (glInfProj F n g₀) *
          (glOfInfiniteAdele F n
            (addOneSqZeroGL
              (((glInfProj F n g₀)⁻¹).val * twoBlockSingleMat hr p z_inf * (glInfProj F n g₀).val)
              (conj_twoBlockSingleMat_mul_eq_zero hr (glInfProj F n g₀) p z_inf z_inf)) *
            glOfFiniteAdele F n (glFinProj F n g₀)) := by
        rw [← map_mul, hconj_inf, map_mul, mul_assoc]
    _ = (glOfInfiniteAdele F n (glInfProj F n g₀) * glOfFiniteAdele F n (glFinProj F n g₀)) *
          glOfInfiniteAdele F n
            (addOneSqZeroGL
              (((glInfProj F n g₀)⁻¹).val * twoBlockSingleMat hr p z_inf * (glInfProj F n g₀).val)
              (conj_twoBlockSingleMat_mul_eq_zero hr (glInfProj F n g₀) p z_inf z_inf)) := by
        rw [glOfInfiniteAdele_comm_glOfFiniteAdele, ← mul_assoc]
    _ = _ := by rw [hg₀]

/-- Right-conjugation of a finite-adele two-block single-entry unipotent across $g_0 \in
\mathrm{GL}_n(\mathbb{A}_F)$. -/
theorem twoBlockSingle_fin_conj_right {F : Type*} [Field F] [NumberField F] {n r : ℕ}
    (hr : r ≤ n) (p : Fin r × Fin (n - r)) (y_f : FiniteAdeleRing (𝓞 F) F)
    (g₀ : GL (Fin n) (AdeleRing (𝓞 F) F)) :
    twoBlockUnipotentGL (A := AdeleRing (𝓞 F) F) hr (Pi.single p (0, y_f)) * g₀ =
      g₀ * glOfFiniteAdele F n
        ((glFinProj F n g₀)⁻¹ * twoBlockUnipotentGL hr (Pi.single p y_f) * glFinProj F n g₀) := by
  have hg₀ := glOfInfiniteAdele_mul_glOfFiniteAdele_proj F g₀
  have h1_fin : twoBlockUnipotentGL (A := AdeleRing (𝓞 F) F) hr (Pi.single p (0, y_f)) =
      glOfFiniteAdele F n (twoBlockUnipotentGL hr (Pi.single p y_f)) := by
    apply Units.ext
    refine Matrix.ext fun i j ↦ ?_
    rw [twoBlockUnipotentGL_single_val, glOfFiniteAdele_def, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MonoidHom.inr_apply, glProdEquiv_val_apply,
      twoBlockUnipotentGL_single_val]
    dsimp only [twoBlockSingleMat]
    simp only [Matrix.add_apply, Matrix.of_apply, Units.val_one]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add]
      by_cases hij : i = j
      · subst hij
        have hnot : ¬(i.1 = p.1.1 ∧ i.1 = r + p.2.1) := by omega
        simp only [Matrix.one_apply_eq, hnot, ↓reduceIte]
        exact add_zero 1
      · simp only [Matrix.one_apply_ne hij]
        by_cases hp_ij : i.1 = p.1.1 ∧ j.1 = r + p.2.1
        · simp only [hp_ij, and_self, ↓reduceIte]
          exact add_zero 0
        · simp only [hp_ij, ↓reduceIte]
          exact add_zero 0
    · rw [Prod.snd_add]
      by_cases hij : i = j
      · subst hij
        have hnot : ¬(i.1 = p.1.1 ∧ i.1 = r + p.2.1) := by omega
        simp only [Matrix.one_apply_eq, hnot, ↓reduceIte, Prod.snd_one, Prod.snd_zero, add_zero]
      · simp only [Matrix.one_apply_ne hij, Prod.snd_zero]
        by_cases hp_ij : i.1 = p.1.1 ∧ j.1 = r + p.2.1
        · simp only [hp_ij, and_self, ↓reduceIte, zero_add]
        · simp only [hp_ij, ↓reduceIte, Prod.snd_zero, add_zero]
  have hgrp : twoBlockUnipotentGL hr (Pi.single p y_f) * glFinProj F n g₀ =
      glFinProj F n g₀ * ((glFinProj F n g₀)⁻¹ * twoBlockUnipotentGL hr (Pi.single p y_f) *
        glFinProj F n g₀) := by
    simp only [← mul_assoc, mul_inv_cancel, one_mul]
  calc twoBlockUnipotentGL (A := AdeleRing (𝓞 F) F) hr (Pi.single p (0, y_f)) * g₀
      = glOfFiniteAdele F n (twoBlockUnipotentGL hr (Pi.single p y_f)) *
          (glOfInfiniteAdele F n (glInfProj F n g₀) * glOfFiniteAdele F n (glFinProj F n g₀)) := by
        rw [h1_fin, hg₀]
    _ = (glOfFiniteAdele F n (twoBlockUnipotentGL hr (Pi.single p y_f)) *
          glOfInfiniteAdele F n (glInfProj F n g₀)) *
          glOfFiniteAdele F n (glFinProj F n g₀) := (mul_assoc _ _ _).symm
    _ = glOfInfiniteAdele F n (glInfProj F n g₀) *
          (glOfFiniteAdele F n (twoBlockUnipotentGL hr (Pi.single p y_f)) *
            glOfFiniteAdele F n (glFinProj F n g₀)) := by
        rw [← glOfInfiniteAdele_comm_glOfFiniteAdele, mul_assoc]
    _ = (glOfInfiniteAdele F n (glInfProj F n g₀) * glOfFiniteAdele F n (glFinProj F n g₀)) *
          glOfFiniteAdele F n
            ((glFinProj F n g₀)⁻¹ * twoBlockUnipotentGL hr (Pi.single p y_f) *
              glFinProj F n g₀) := by
        rw [← map_mul, hgrp, map_mul, ← mul_assoc]
    _ = _ := by rw [hg₀]

/-- Entrywise support of $u^{-1} E_{p_1, r + p_2}(z) u$ inside rows $a < r$ and columns $d \ge r$
for upper-unipotent $u \in \mathrm{GL}_n(A)$. -/
theorem upperUnipotent_conj_twoBlockSingle_entry {n r : ℕ} (hr : r ≤ n) {A : Type*}
    [CommRing A] {u : GL (Fin n) A} (hu : IsUpperUnipotent u)
    (p : Fin r × Fin (n - r)) (z : A) (a d : Fin n) :
    ((u⁻¹).val * twoBlockSingleMat hr p z * u.val) a d =
      if a.1 < r ∧ r ≤ d.1 then
        ((u⁻¹).val a ⟨p.1.1, Nat.lt_of_lt_of_le p.1.isLt hr⟩ *
          u.val ⟨r + p.2.1, by omega⟩ d) * z
      else 0 := by
  obtain ⟨_, hu_low⟩ := (isUpperUnipotent_iff u).mp hu
  obtain ⟨_, hui_low⟩ := (isUpperUnipotent_iff u⁻¹).mp (isUpperUnipotent_inv_ans hu)
  let i₀ : Fin n := ⟨p.1.1, Nat.lt_of_lt_of_le p.1.isLt hr⟩
  let j₀ : Fin n := ⟨r + p.2.1, by omega⟩
  have hmul1 : ((u⁻¹).val * twoBlockSingleMat hr p z) a j₀ = (u⁻¹).val a i₀ * z := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i₀
      (fun l _ hl ↦ by
        have hne : l.1 ≠ p.1.1 := fun h ↦ hl (Fin.ext h)
        simp [twoBlockSingleMat, hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [twoBlockSingleMat, i₀, j₀]
  have hmul0 : ∀ l : Fin n, l ≠ j₀ → ((u⁻¹).val * twoBlockSingleMat hr p z) a l = 0 := by
    intro l hl
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hne : l.1 ≠ r + p.2.1 := fun h ↦ hl (Fin.ext h)
    simp [twoBlockSingleMat, hne]
  rw [Matrix.mul_apply, Finset.sum_eq_single j₀
    (fun l _ hl ↦ by rw [hmul0 l hl, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h), hmul1]
  by_cases had : a.1 < r ∧ r ≤ d.1
  · simp only [had, and_self, ↓reduceIte]
    ring
  · simp only [had, ↓reduceIte]
    by_cases ha : a.1 < r
    · have hd : d.1 < r := not_le.mp fun hrd ↦ had ⟨ha, hrd⟩
      have hdj : d < j₀ := by
        change d.1 < r + p.2.1
        omega
      rw [hu_low j₀ d hdj, mul_zero]
    · have hai : i₀ < a := by
        change p.1.1 < a.1
        have hra : r ≤ a.1 := not_lt.mp ha
        exact lt_of_lt_of_le p.1.isLt hra
      rw [hui_low a i₀ hai, zero_mul, zero_mul]

private lemma exists_nhds_zero_conj_compact {G Y : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] (zeroY : Y) {Φ : G × Y → G} (hΦ_cont : Continuous Φ)
    (hΦ0 : ∀ c : G, Φ (c, zeroY) = 1) {K : Subgroup G} (hK_open : IsOpen (K : Set G))
    {C : Set G} (hC : IsCompact C) :
    ∃ V ∈ 𝓝 zeroY, ∀ c ∈ C, ∀ y ∈ V, Φ (c, y) ∈ K := by
  have hΦ_open : IsOpen (Φ ⁻¹' (K : Set G)) := hK_open.preimage hΦ_cont
  have hloc : ∀ c ∈ C, ∃ U_c : Set G, IsOpen U_c ∧ c ∈ U_c ∧
      ∃ V_c : Set Y, IsOpen V_c ∧ zeroY ∈ V_c ∧ U_c ×ˢ V_c ⊆ Φ ⁻¹' (K : Set G) := by
    intro c _
    have hc0 : (c, zeroY) ∈ Φ ⁻¹' (K : Set G) := by
      change Φ (c, zeroY) ∈ (K : Set G)
      rw [hΦ0 c]
      exact K.one_mem
    obtain ⟨U_c, V_c, hU_op, hV_op, hcU, h0V, hsub⟩ :=
      isOpen_prod_iff.mp hΦ_open c zeroY hc0
    exact ⟨U_c, hU_op, hcU, V_c, hV_op, h0V, hsub⟩
  choose U_c hU_op hcU V_c hV_op h0V hUV_sub using hloc
  obtain ⟨t_c, ht_c⟩ := hC.elim_finite_subcover (fun c : C ↦ U_c c.1 c.2)
    (fun c ↦ hU_op c.1 c.2) (fun c hc ↦ Set.mem_iUnion.mpr ⟨⟨c, hc⟩, hcU c hc⟩)
  refine ⟨⋂ i ∈ t_c, V_c i.1 i.2,
    (Filter.biInter_mem t_c.finite_toSet).mpr fun i _ ↦ (hV_op i.1 i.2).mem_nhds (h0V i.1 i.2),
    fun c hc y hy ↦ ?_⟩
  obtain ⟨i, hit, hcU_i⟩ := Set.mem_iUnion₂.mp (ht_c hc)
  exact hUV_sub i.1 i.2 ⟨hcU_i, (Set.mem_iInter₂.mp hy) i hit⟩

/-- Uniform fractional-ideal subgroup $I_0$ conjugated into $K_f$ across any compact subset
$C_f \subseteq \mathrm{GL}_n(\mathbb{A}_{F, f})$. -/
theorem exists_uniform_fin_ideal_twoBlock {F : Type*} [Field F] [NumberField F] {n r : ℕ}
    (hr : r ≤ n) (p : Fin r × Fin (n - r))
    {Kf : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hKf : IsOpenCompactSubgroup Kf)
    {C_fin : Set (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))} (hC_fin : IsCompact C_fin) :
    ∃ I₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ,
      ∀ c ∈ C_fin, ∀ y_f ∈ finiteIdealSubgroup F I₀,
        c⁻¹ * twoBlockUnipotentGL hr (Pi.single p y_f) * c ∈ Kf := by
  obtain ⟨V, hV, hV_sub⟩ := exists_nhds_zero_conj_compact (0 : FiniteAdeleRing (𝓞 F) F)
    (continuous_conj_twoBlockSingle (A := FiniteAdeleRing (𝓞 F) F) hr p)
    (fun c ↦ by rw [Pi.single_zero, twoBlockUnipotentGL_zero, mul_one, inv_mul_cancel])
    (isOpenCompactSubgroup_iff.mp hKf).1 hC_fin
  obtain ⟨I₀, hI₀⟩ := exists_finiteIdealSubgroup_subset_of_mem_nhds_zero F hV
  exact ⟨I₀, fun c hc y_f hy_f ↦ hV_sub c hc y_f (hI₀ hy_f)⟩

/-- Upper bound $t_i \le B^n$ for a normalized Siegel torus tuple ($t_{n - 1} = 1$) whose adjacent
ratios satisfy $t_s / t_{s + 1} \le B$ with $1 \le B$. -/
theorem siegel_torus_upper_of_ratio_le {n : ℕ} (hn1 : 1 ≤ n) {B : ℝ} (hB1 : 1 ≤ B)
    {t : Fin n → ℝ≥0ˣ} (ht_last : t ⟨n - 1, Nat.sub_lt hn1 zero_lt_one⟩ = 1)
    (hub : ∀ (s : ℕ) (hs : s + 1 < n),
      ((t ⟨s, Nat.lt_of_succ_lt hs⟩ : ℝ≥0) : ℝ) / ((t ⟨s + 1, hs⟩ : ℝ≥0) : ℝ) ≤ B)
    (i : Fin n) :
    ((t i : ℝ≥0) : ℝ) ≤ B ^ n := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hback : ∀ (k : ℕ) (hk : k < n),
      ((t ⟨n - 1 - k, by omega⟩ : ℝ≥0) : ℝ) ≤ B ^ k := by
    intro k
    induction k with
    | zero =>
      intro hk
      have heq : (⟨n - 1 - 0, by omega⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn1 zero_lt_one⟩ :=
        Fin.ext (Nat.sub_zero _)
      rw [heq, ht_last]
      simp
    | succ k ih =>
      intro hk
      have hk_lt : k < n := Nat.lt_of_succ_lt hk
      have hs_lt : (n - 1 - (k + 1)) + 1 < n := by omega
      have hnext_eq : (⟨(n - 1 - (k + 1)) + 1, hs_lt⟩ : Fin n) = ⟨n - 1 - k, by omega⟩ :=
        Fin.ext (by
          dsimp only
          omega)
      have hpos : (0 : ℝ) < ((t ⟨(n - 1 - (k + 1)) + 1, hs_lt⟩ : ℝ≥0) : ℝ) :=
        NNReal.coe_pos.mpr (t _).ne_zero.bot_lt
      have hstep := (div_le_iff₀ hpos).mp (hub (n - 1 - (k + 1)) hs_lt)
      rw [hnext_eq] at hstep
      calc ((t ⟨n - 1 - (k + 1), by omega⟩ : ℝ≥0) : ℝ)
          ≤ B * ((t ⟨n - 1 - k, by omega⟩ : ℝ≥0) : ℝ) := hstep
        _ ≤ B * B ^ k := mul_le_mul_of_nonneg_left (ih hk_lt) hB0
        _ = B ^ (k + 1) := (pow_succ' B k).symm
  have hi_eq : i = ⟨n - 1 - (n - 1 - i.1), by omega⟩ :=
    Fin.ext (by
      dsimp only
      omega)
  rw [hi_eq]
  exact (hback (n - 1 - i.1) (by omega)).trans (pow_le_pow_right₀ hB1 (by omega))

/-- Lower ratio bound $(c')^n t_j \le t_i$ for $i \le j$ whenever adjacent ratios satisfy
$c' \le t_s / t_{s + 1}$ with $0 < c' \le 1$. -/
theorem siegel_torus_lower_of_ratio_ge {n : ℕ} {c' : ℝ} (hc'_pos : 0 < c') (hc'_le : c' ≤ 1)
    {t : Fin n → ℝ≥0ˣ}
    (hrat : ∀ (s : ℕ) (hs : s + 1 < n),
      c' ≤ ((t ⟨s, Nat.lt_of_succ_lt hs⟩ : ℝ≥0) : ℝ) / ((t ⟨s + 1, hs⟩ : ℝ≥0) : ℝ))
    {i j : Fin n} (hij : i ≤ j) :
    c' ^ n * ((t j : ℝ≥0) : ℝ) ≤ ((t i : ℝ≥0) : ℝ) := by
  have hstep_back : ∀ (k b : ℕ) (hbk : b + k < n),
      c' ^ k * ((t ⟨b + k, hbk⟩ : ℝ≥0) : ℝ) ≤ ((t ⟨b, by omega⟩ : ℝ≥0) : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro b hbk
      simp
    | succ k ih =>
      intro b hbk
      have hk_lt : b + k < n := Nat.lt_of_succ_lt hbk
      have hpos_n : (0 : ℝ) < ((t ⟨b + k + 1, hbk⟩ : ℝ≥0) : ℝ) :=
        NNReal.coe_pos.mpr (t _).ne_zero.bot_lt
      have hm := (le_div_iff₀ hpos_n).mp (hrat (b + k) hbk)
      calc c' ^ (k + 1) * ((t ⟨b + (k + 1), hbk⟩ : ℝ≥0) : ℝ)
          = c' ^ k * (c' * ((t ⟨b + k + 1, hbk⟩ : ℝ≥0) : ℝ)) := by
              rw [pow_succ, mul_assoc]
              rfl
        _ ≤ c' ^ k * ((t ⟨b + k, hk_lt⟩ : ℝ≥0) : ℝ) :=
            mul_le_mul_of_nonneg_left hm (pow_nonneg hc'_pos.le k)
        _ ≤ ((t ⟨b, by omega⟩ : ℝ≥0) : ℝ) := ih b hk_lt
  have hk_lt : i.1 + (j.1 - i.1) < n := by
    have : i.1 ≤ j.1 := hij
    omega
  have hs := hstep_back (j.1 - i.1) i.1 hk_lt
  have hj_eq : (⟨i.1 + (j.1 - i.1), hk_lt⟩ : Fin n) = j := Fin.ext (Nat.add_sub_cancel' hij)
  rw [hj_eq] at hs
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hc'_pos.le hc'_le (by omega)) (NNReal.coe_nonneg _)).trans hs

/-- Cross-block torus ratio bound $(t_d / t_a) (t_{r - 1} / t_r) \le (c'^{-1})^{2 n}$ for $a < r
\le d$. -/
theorem siegel_torus_ratio_cross_le {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n)
    {c' : ℝ} (hc'_pos : 0 < c') (hc'_le : c' ≤ 1) {t : Fin n → ℝ≥0ˣ}
    (hrat : ∀ (s : ℕ) (hs : s + 1 < n),
      c' ≤ ((t ⟨s, Nat.lt_of_succ_lt hs⟩ : ℝ≥0) : ℝ) / ((t ⟨s + 1, hs⟩ : ℝ≥0) : ℝ))
    {a d : Fin n} (ha : a.1 < r) (hd : r ≤ d.1) :
    (((t d * (t a)⁻¹ : ℝ≥0ˣ) : ℝ≥0) : ℝ) *
      (((t ⟨r - 1, by omega⟩ : ℝ≥0) : ℝ) / ((t ⟨r, hrn⟩ : ℝ≥0) : ℝ)) ≤ (c'⁻¹) ^ (2 * n) := by
  let i_rm1 : Fin n := ⟨r - 1, by omega⟩
  let i_r : Fin n := ⟨r, hrn⟩
  have h1 : c' ^ n * ((t i_rm1 : ℝ≥0) : ℝ) ≤ ((t a : ℝ≥0) : ℝ) :=
    siegel_torus_lower_of_ratio_ge hc'_pos hc'_le hrat (by
      change a.1 ≤ r - 1
      omega)
  have h2 : c' ^ n * ((t d : ℝ≥0) : ℝ) ≤ ((t i_r : ℝ≥0) : ℝ) :=
    siegel_torus_lower_of_ratio_ge hc'_pos hc'_le hrat hd
  have hta_pos : (0 : ℝ) < ((t a : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (t a).ne_zero.bot_lt
  have htr_pos : (0 : ℝ) < ((t i_r : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr (t i_r).ne_zero.bot_lt
  have hcn_pos : 0 < c' ^ n := pow_pos hc'_pos n
  rw [Units.val_mul, NNReal.coe_mul, Units.val_inv_eq_inv_val, NNReal.coe_inv]
  have hd_le : ((t d : ℝ≥0) : ℝ) / ((t i_r : ℝ≥0) : ℝ) ≤ (c'⁻¹) ^ n := by
    rw [inv_pow, div_le_iff₀ htr_pos, le_inv_mul_iff₀ hcn_pos]
    exact h2
  have ha_le : ((t i_rm1 : ℝ≥0) : ℝ) / ((t a : ℝ≥0) : ℝ) ≤ (c'⁻¹) ^ n := by
    rw [inv_pow, div_le_iff₀ hta_pos, le_inv_mul_iff₀ hcn_pos]
    exact h1
  calc (((t d : ℝ≥0) : ℝ) * (((t a : ℝ≥0) : ℝ)⁻¹)) *
          (((t i_rm1 : ℝ≥0) : ℝ) / ((t i_r : ℝ≥0) : ℝ))
      = (((t d : ℝ≥0) : ℝ) / ((t i_r : ℝ≥0) : ℝ)) *
          (((t i_rm1 : ℝ≥0) : ℝ) / ((t a : ℝ≥0) : ℝ)) := by ring
    _ ≤ (c'⁻¹) ^ n * (c'⁻¹) ^ n :=
        mul_le_mul hd_le ha_le (div_nonneg (NNReal.coe_nonneg _) hta_pos.le)
          (pow_nonneg (inv_nonneg.mpr hc'_pos.le) n)
    _ = (c'⁻¹) ^ (2 * n) := by rw [← pow_add, two_mul]

end TwoBlockConj

end AutomorphicForm.RankinSelberg
end PaperLib
