/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar
public import PaperLib.Algebra.KTheory.BorelRegulator.ProductKugaForms
public import PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
public import PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCechComplex

import all PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
import all PaperLib.Algebra.KTheory.GarlandSiegel.KugaFormSpace
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz

/-!
# Determinant-Normalized Projection and Canonical Cartan Coframe on `ArchPosCone F₀ N`

Develops under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`PosDefPolar`, `SymmetricConeForms`, `ProductKugaForms`, and `VoronoiCechComplex`, the smooth
determinant-normalized projection `piNorm`, the `SL_N` positive-definite square-root section
`projSL`, the placewise cone-scaling action `archConeScale`, and the canonical orthonormal Cartan
coframe `cartanCoordCLM` / `cartanOneFormAmb` on `ArchPosCone F₀ N`:

1. **Matrix Determinant & Real-Power Calculus (`matPiNorm`, `hasFDerivAt_matPiNorm`)**:
   proves smoothness and exact Fréchet derivatives of `Matrix.det`, `P ↦ P ^ s` at `1`, and the
   real determinant normalization `matPiNorm N P = (Re det P)^{-1/N} • P`.
2. **Archimedean Coframe & Basepoint Exterior Derivative (`projSL`, `cartanCoordCLM`)**:
   proves `ArchProd`-equivariance and scaling invariance of `piNorm`, `projSL`, and
   `cartanCoordCLM`, establishes `fderiv_piNormAmb_eq_sum`, proves vanishing of
   `extDeriv (wedgeOneAlt d (cartanOneFormAmb ∘ I))` at `archConeBasepoint F₀ N`, and establishes
   the determinant expansion `wedgeOneAlt_apply_eq_perm_sum`.
-/

public noncomputable section

open Bundle Filter Function Matrix MeasureTheory Metric Module NumberField Set Topology
open PaperLib.Algebra.KTheory.BorelRegulator
open PosDefPolar ProductKugaForms ProductSpectralGap SymmetricConeForms VoronoiCechComplex
open PaperLib.Algebra.KTheory.GarlandSiegel
open ArchimedeanProductSiegel BochnerCocycleSmooth CartanCurvatureBound CartanSpaceBasis
  KugaFormSpace SmoothLieAction SmoothLieMollifier
open TauCeti
open scoped BigOperators ComplexOrder ContDiff ENNReal InnerProductSpace Manifold Matrix
  MatrixGroups MatrixOrder NNReal NumberField
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie

namespace PaperLib.Algebra.KTheory.BorelRegulator.CartanCoframe

/-! ### 1. Determinant-Normalized Projection, `projSL`, and Cartan Coframe -/

section MatrixCalculus

open scoped Matrix.Norms.L2Operator
attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {N : ℕ} {𝕜 : Type} [RCLike 𝕜] in
/-- Strictly positive real part of `P.det` for a positive-definite matrix `P`
(`\label{lem:br-pfl-det}`). -/
theorem posDef_re_det_pos {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef) :
    0 < RCLike.re P.det ∧ ((RCLike.re P.det : ℝ) : 𝕜) = P.det := by
  obtain ⟨r, hr, hdet⟩ := posDef_det_eq_algebraMap_pos hP
  have hre : RCLike.re P.det = r := by
    rw [hdet, RCLike.algebraMap_eq_ofReal, RCLike.ofReal_re]
  exact ⟨hre.symm ▸ hr, by rw [hre, ← RCLike.algebraMap_eq_ofReal, ← hdet]⟩

/-- Continuous linear inclusion of self-adjoint matrices (`\label{lem:br-pfl-det}`). -/
@[expose] def selfAdjointValL (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) :
    selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) →L[ℝ] Matrix (Fin N) (Fin N) 𝕜 :=
  (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜)).subtypeL

/-- Continuous linear transfer from `selfAdjoint` to `selfAdjoint.submodule`
(`\label{lem:br-pfl-det}`). -/
@[expose] def ofSelfAdjointL (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) :
    selfAdjoint (Matrix (Fin N) (Fin N) 𝕜) →L[ℝ]
      selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) :=
  { toFun := fun X ↦ ⟨X.1, X.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_induced_rng.2 continuous_subtype_val }

/-- Continuous linear self-adjoint projection on matrices (`\label{lem:br-pfl-det}`). -/
@[expose] def selfAdjointProjL (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) :
    Matrix (Fin N) (Fin N) 𝕜 →L[ℝ] selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) :=
  (ofSelfAdjointL 𝕜 N).comp (selfAdjointPartL ℝ (Matrix (Fin N) (Fin N) 𝕜))

theorem selfAdjointProjL_val {𝕜 : Type*} [RCLike 𝕜] {N : ℕ}
    {X : Matrix (Fin N) (Fin N) 𝕜} (hX : IsSelfAdjoint X) : (selfAdjointProjL 𝕜 N X).1 = X :=
  congrArg Subtype.val (hX.selfAdjointPart_apply ℝ)

/-- Identity matrix in `selfAdjoint.submodule` (`\label{lem:br-pfl-det}`). -/
@[expose] def saOne (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) :
    selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) :=
  ⟨1, IsSelfAdjoint.one _⟩

theorem isOpen_posDef_sa (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) :
    IsOpen {P : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) | P.1.PosDef} :=
  (Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := Fin N) (𝕜 := 𝕜)).preimage
    (toSelfAdjointL 𝕜 N).continuous

variable {N : ℕ} {𝕜 : Type} [RCLike 𝕜]

private theorem hasFDerivAt_finset_prod_mat {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : ι → E → 𝕜} {f' : ι → E →L[𝕜] 𝕜} {x : E}
    (hf : ∀ i ∈ s, HasFDerivAt (f i) (f' i) x) :
    HasFDerivAt (fun y ↦ ∏ i ∈ s, f i y)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j x) • f' i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (1 : 𝕜) x
  | insert a s ha ih =>
      have hfa := hf a (Finset.mem_insert_self a s)
      have hfs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hmul := hfa.mul hfs
      have hfun : (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y :=
        funext fun y ↦ Finset.prod_insert ha
      rw [hfun]
      refine hmul.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      simp only [FunLike.coe_add, FunLike.coe_smul,
        FunLike.coe_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hai : a ≠ i := fun h ↦ ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hai, Finset.prod_insert (by simp [ha])]; ring

private theorem contDiff_finset_prod_real {ι : Type*} (s : Finset ι)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ι → E → 𝕜}
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun y ↦ ∏ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const (c := (1 : 𝕜)))
  | insert a s ha ih =>
      have hfun : (fun y ↦ ∏ i ∈ insert a s, f i y) = fun y ↦ f a y * ∏ i ∈ s, f i y :=
        funext fun y ↦ Finset.prod_insert ha
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Derivative of `Matrix.det` at the identity matrix is the trace (`\label{lem:br-pfl-det}`). -/
theorem hasFDerivAt_det_one :
    HasFDerivAt (Matrix.det : Matrix (Fin N) (Fin N) 𝕜 → 𝕜)
      (Matrix.traceLinearMap (Fin N) 𝕜 𝕜).toContinuousLinearMap 1 := by
  have hdet_eq : (Matrix.det : Matrix (Fin N) (Fin N) 𝕜 → 𝕜) =
      fun A ↦ ∑ σ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i : Fin N, A (σ i) i :=
    funext fun A ↦ by
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  have hterm : ∀ σ : Equiv.Perm (Fin N),
      HasFDerivAt (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ ∏ i : Fin N, A (σ i) i)
        (if σ = 1 then (Matrix.traceLinearMap (Fin N) 𝕜 𝕜).toContinuousLinearMap else 0) 1 := by
    intro σ
    have hentry : ∀ i : Fin N,
        HasFDerivAt (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ A (σ i) i)
          ((Matrix.entryLinearMap 𝕜 𝕜 (σ i) i).toContinuousLinearMap) 1 :=
      fun i ↦ (Matrix.entryLinearMap 𝕜 𝕜 (σ i) i).toContinuousLinearMap.hasFDerivAt
    have hprod := hasFDerivAt_finset_prod_mat (𝕜 := 𝕜) Finset.univ (fun i _ ↦ hentry i)
    refine hprod.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, LinearMap.coe_toContinuousLinearMap', Matrix.entryLinearMap_apply, smul_eq_mul]
    by_cases hσ : σ = 1
    · subst hσ
      simp only [↓reduceIte, LinearMap.coe_toContinuousLinearMap',
        Matrix.traceLinearMap_apply, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : ∏ j ∈ Finset.univ.erase i,
          (1 : Matrix (Fin N) (Fin N) 𝕜) ((1 : Equiv.Perm (Fin N)) j) j = 1 :=
        Finset.prod_eq_one fun j _ ↦ by rw [Equiv.Perm.one_apply, Matrix.one_apply_eq]
      rw [h1, one_mul, Equiv.Perm.one_apply, Matrix.diag_apply]
    · rw [ite_eq_right hσ, zero_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hex : ∃ j : Fin N, j ≠ i ∧ σ j ≠ j := by
        by_contra hall
        push Not at hall
        have hfix : ∀ j : Fin N, σ j = j := fun j ↦ by
          by_cases hji : j = i
          · subst hji
            by_contra hne
            have h1 := hall (σ j) hne
            exact hne (σ.injective h1)
          · exact hall j hji
        exact hσ (Equiv.ext hfix)
      obtain ⟨j, hji, hσj⟩ := hex
      have h0 : ∏ k ∈ Finset.univ.erase i, (1 : Matrix (Fin N) (Fin N) 𝕜) (σ k) k = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
          (Matrix.one_apply_ne hσj)
      rw [h0, zero_mul]
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun σ _ ↦
    (hterm σ).const_mul ((Equiv.Perm.sign σ : ℤ) : 𝕜)
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin N))]
  · simp
  · intro σ _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Derivative of `Matrix.det` at an invertible matrix `P` is `P.det * (P⁻¹ * H).trace`
(`\label{lem:br-pfl-det}`). -/
theorem hasFDerivAt_det_of_isUnit {P : Matrix (Fin N) (Fin N) 𝕜} (hP : IsUnit P) :
    HasFDerivAt (Matrix.det : Matrix (Fin N) (Fin N) 𝕜 → 𝕜)
      (P.det • ((Matrix.traceLinearMap (Fin N) 𝕜 𝕜).toContinuousLinearMap.comp
        (ContinuousLinearMap.mul 𝕜 (Matrix (Fin N) (Fin N) 𝕜) P⁻¹))) P := by
  let L : Matrix (Fin N) (Fin N) 𝕜 →L[𝕜] Matrix (Fin N) (Fin N) 𝕜 :=
    ContinuousLinearMap.mul 𝕜 (Matrix (Fin N) (Fin N) 𝕜) P⁻¹
  have hLP : L P = 1 := by
    change P⁻¹ * P = 1
    exact Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP)
  have hcomp : HasFDerivAt (fun A ↦ P.det * (L A).det)
      (P.det • ((Matrix.traceLinearMap (Fin N) 𝕜 𝕜).toContinuousLinearMap.comp L)) P :=
    ((hLP ▸ hasFDerivAt_det_one (N := N) (𝕜 := 𝕜)).comp P L.hasFDerivAt).const_mul P.det
  refine hcomp.congr_of_eventuallyEq (.of_forall fun A ↦ ?_)
  change A.det = P.det * (P⁻¹ * A).det
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', ← mul_assoc,
    mul_inv_cancel₀ ((Matrix.isUnit_iff_isUnit_det P).mp hP).ne_zero, one_mul]

/-- Smoothness of `Matrix.det` over `ℝ` (`\label{lem:br-pfl-det}`). -/
theorem contDiff_det_real :
    ContDiff ℝ ∞ (Matrix.det : Matrix (Fin N) (Fin N) 𝕜 → 𝕜) := by
  have hdet_eq : (Matrix.det : Matrix (Fin N) (Fin N) 𝕜 → 𝕜) =
      fun A ↦ ∑ σ : Equiv.Perm (Fin N),
        ((Equiv.Perm.sign σ : ℤ) : 𝕜) * ∏ i : Fin N, A (σ i) i :=
    funext fun A ↦ by
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul
    (contDiff_finset_prod_real Finset.univ fun i _ ↦ ?_)
  exact ((Matrix.entryLinearMap 𝕜 𝕜 (σ i) i).toContinuousLinearMap.restrictScalars ℝ).contDiff

/-- Fréchet derivative of `NormedSpace.exp` at `0` is the identity (`\label{lem:br-pfl-rpow}`). -/
theorem hasFDerivAt_exp_zero_mat :
    HasFDerivAt (NormedSpace.exp : Matrix (Fin N) (Fin N) 𝕜 → Matrix (Fin N) (Fin N) 𝕜)
      (ContinuousLinearMap.id ℝ (Matrix (Fin N) (Fin N) 𝕜)) 0 := by
  have h1 := (TauCeti.hasFDerivAt_exp (𝕂 := 𝕜) (0 : Matrix (Fin N) (Fin N) 𝕜)).restrictScalars ℝ
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun Y ↦ ?_)
  change TauCeti.expFDeriv 𝕜 (0 : Matrix (Fin N) (Fin N) 𝕜) Y = Y
  have h0 : (0 : Matrix (Fin N) (Fin N) 𝕜) = Matrix.diagonal (fun _ : Fin N ↦ ((0 : ℝ) : 𝕜)) := by
    ext i j; simp
  rw [h0, Matrix.expFDeriv_diagonal]
  ext i j
  simp only [Matrix.of_apply, dslope_same, Real.deriv_exp, Real.exp_zero, RCLike.ofReal_one,
    one_mul]

/-- Fréchet derivative of `P ↦ P.1 ^ s` on `selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜)`
at the identity matrix is `s • selfAdjointValL 𝕜 N` (`\label{lem:br-pfl-rpow}`). -/
theorem hasFDerivAt_rpow_one_sa (s : ℝ) :
    HasFDerivAt
      (fun P : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) ↦
        (P.1 : Matrix (Fin N) (Fin N) 𝕜) ^ s)
      (s • selfAdjointValL 𝕜 N) (saOne 𝕜 N) := by
  have hopen := isOpen_posDef_sa 𝕜 N
  have h1pos : (saOne 𝕜 N).1.PosDef := Matrix.PosDef.one
  have hlog_cd : ContDiffOn ℝ ∞
      (fun P : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) ↦ cfc Real.log P.1)
      {P | P.1.PosDef} :=
    ((Matrix.contDiffOn_cfc_log (n := Fin N) (𝕜 := 𝕜) (k := ∞)).restrict_scalars ℝ).comp
      (selfAdjointValL 𝕜 N).contDiff.contDiffOn fun _ hP ↦ hP
  have hlog_diff : DifferentiableAt ℝ
      (fun P : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) ↦ cfc Real.log P.1)
      (saOne 𝕜 N) :=
    (hlog_cd.contDiffAt (hopen.mem_nhds h1pos)).differentiableAt (by simp)
  have hlog0 : cfc Real.log (saOne 𝕜 N).1 = 0 := by
    have h := (Matrix.isHermitian_zero (n := Fin N) (α := 𝕜)).cfc_log_exp
    rwa [NormedSpace.exp_zero] at h
  have hcomp_id : (selfAdjointValL 𝕜 N : _ → Matrix (Fin N) (Fin N) 𝕜) =ᶠ[𝓝 (saOne 𝕜 N)]
      (NormedSpace.exp ∘ fun P : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) ↦
        cfc Real.log P.1) :=
    Filter.eventually_of_mem (hopen.mem_nhds h1pos) fun P hP ↦ hP.exp_cfc_log.symm
  have hlog_fd : HasFDerivAt
      (fun P : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) ↦ cfc Real.log P.1)
      (selfAdjointValL 𝕜 N) (saOne 𝕜 N) := by
    have hcomp := (hlog0 ▸ hasFDerivAt_exp_zero_mat (N := N) (𝕜 := 𝕜)).comp (saOne 𝕜 N)
      hlog_diff.hasFDerivAt
    have hid := hcomp.congr_of_eventuallyEq hcomp_id
    have heq := hid.unique (selfAdjointValL 𝕜 N).hasFDerivAt
    simpa only [ContinuousLinearMap.id_comp] using heq ▸ hlog_diff.hasFDerivAt
  have hrpow_ev : (fun P : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) ↦ P.1 ^ s) =ᶠ[
      𝓝 (saOne 𝕜 N)]
      (NormedSpace.exp ∘ fun P : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) ↦
        s • cfc Real.log P.1) :=
    Filter.eventually_of_mem (hopen.mem_nhds h1pos) fun P hP ↦ hP.rpow_eq_exp_smul_cfc_log s
  have hsm : HasFDerivAt
      (fun P : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) ↦ s • cfc Real.log P.1)
      (s • selfAdjointValL 𝕜 N) (saOne 𝕜 N) :=
    hlog_fd.const_smul s
  have hexp0 : s • cfc Real.log (saOne 𝕜 N).1 = 0 := by rw [hlog0, smul_zero]
  have hres := (hexp0 ▸ hasFDerivAt_exp_zero_mat (N := N) (𝕜 := 𝕜)).comp (saOne 𝕜 N) hsm
  rw [ContinuousLinearMap.id_comp] at hres
  exact hres.congr_of_eventuallyEq hrpow_ev

/-- Real determinant-normalized matrix `P ↦ (Re det P)^{-1/N} • P` (`\label{def:br-pfl-pinorm}`). -/
@[expose]
def matPiNorm (N : ℕ) (P : Matrix (Fin N) (Fin N) 𝕜) : Matrix (Fin N) (Fin N) 𝕜 :=
  ((RCLike.re P.det) ^ (-(1 / (N : ℝ)))) • P

theorem matPiNorm_posDef {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef) :
    (matPiNorm N P).PosDef :=
  hP.smul (Real.rpow_pos_of_pos (posDef_re_det_pos hP).1 _)

theorem matPiNorm_det (hN : 1 ≤ N) {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef) :
    (matPiNorm N P).det = 1 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hr_pos, hr_eq⟩ := posDef_re_det_pos hP
  unfold matPiNorm
  have hsm : ((RCLike.re P.det) ^ (-(1 / (N : ℝ)))) • P =
      (((RCLike.re P.det) ^ (-(1 / (N : ℝ))) : ℝ) : 𝕜) • P := by
    ext i j; simp [RCLike.real_smul_eq_coe_mul]
  rw [hsm, Matrix.det_smul, Fintype.card_fin]
  have h1 : ((RCLike.re P.det) ^ (-(1 / (N : ℝ)))) ^ N * RCLike.re P.det = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le,
      show -(1 / (N : ℝ)) * (N : ℝ) = -1 by field_simp [hNne],
      Real.rpow_neg_one, inv_mul_cancel₀ hr_pos.ne']
  rw [← hr_eq, RCLike.ofReal_re, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, h1, RCLike.ofReal_one]

theorem matPiNorm_one : matPiNorm N (1 : Matrix (Fin N) (Fin N) 𝕜) = 1 := by
  unfold matPiNorm
  rw [Matrix.det_one, RCLike.one_re, Real.one_rpow, one_smul]

theorem matPiNorm_sl_conj (g : Matrix.SpecialLinearGroup (Fin N) 𝕜)
    (P : Matrix (Fin N) (Fin N) 𝕜) :
    matPiNorm N (g.1 * P * g.1ᴴ) = g.1 * matPiNorm N P * g.1ᴴ := by
  unfold matPiNorm
  have hdet : (g.1 * P * g.1ᴴ).det = P.det := by
    simp [Matrix.det_mul, Matrix.det_conjTranspose, g.2]
  rw [hdet, Matrix.mul_smul, Matrix.smul_mul]

theorem matPiNorm_smul (hN : 1 ≤ N) {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef)
    {c : ℝ} (hc : 0 < c) :
    matPiNorm N (c • P) = matPiNorm N P := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hr_pos, hr_eq⟩ := posDef_re_det_pos hP
  unfold matPiNorm
  have hdet : RCLike.re (c • P).det = c ^ N * RCLike.re P.det := by
    have hsm : c • P = ((c : ℝ) : 𝕜) • P := by ext i j; simp [RCLike.real_smul_eq_coe_mul]
    rw [hsm, Matrix.det_smul, Fintype.card_fin, ← hr_eq, RCLike.ofReal_re, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_mul, RCLike.ofReal_re]
  rw [hdet, Real.mul_rpow (pow_nonneg hc.le N) hr_pos.le, ← Real.rpow_natCast,
    ← Real.rpow_mul hc.le, show (N : ℝ) * -(1 / (N : ℝ)) = -1 by field_simp [hNne],
    Real.rpow_neg_one, smul_smul, mul_assoc, mul_comm (RCLike.re P.det ^ _) c,
    ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

theorem contDiffOn_matPiNorm :
    ContDiffOn ℝ ∞ (matPiNorm N : Matrix (Fin N) (Fin N) 𝕜 → Matrix (Fin N) (Fin N) 𝕜)
      {P | P.PosDef} := by
  have hre : ContDiff ℝ ∞ (fun P : Matrix (Fin N) (Fin N) 𝕜 ↦ RCLike.re P.det) :=
    RCLike.reCLM.contDiff.comp contDiff_det_real
  have hpow : ContDiffOn ℝ ∞ (fun P : Matrix (Fin N) (Fin N) 𝕜 ↦
      (RCLike.re P.det) ^ (-(1 / (N : ℝ)))) {P | P.PosDef} :=
    hre.contDiffOn.rpow_const_of_ne fun P hP ↦ (posDef_re_det_pos hP).1.ne'
  exact hpow.smul contDiffOn_id

/-- Exact Fréchet derivative of `matPiNorm N` at a positive-definite matrix `P`
(`\label{prop:br-pfl-dpinorm}`). -/
theorem hasFDerivAt_matPiNorm (_hN : 1 ≤ N) {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef) :
    HasFDerivAt (matPiNorm N : Matrix (Fin N) (Fin N) 𝕜 → Matrix (Fin N) (Fin N) 𝕜)
      (((RCLike.re P.det) ^ (-(1 / (N : ℝ)))) •
          ContinuousLinearMap.id ℝ (Matrix (Fin N) (Fin N) 𝕜) -
        ((RCLike.re P.det) ^ (-(1 / (N : ℝ))) / (N : ℝ)) •
          ((RCLike.reCLM.comp
            (((Matrix.traceLinearMap (Fin N) 𝕜 𝕜).toContinuousLinearMap.comp
              (ContinuousLinearMap.mul 𝕜
                (Matrix (Fin N) (Fin N) 𝕜) P⁻¹)).restrictScalars ℝ)).smulRight
              P)) P := by
  obtain ⟨hr_pos, hr_eq⟩ := posDef_re_det_pos hP
  have hdet_fd : HasFDerivAt (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ RCLike.re A.det)
      (RCLike.re P.det • (RCLike.reCLM.comp
        (((Matrix.traceLinearMap (Fin N) 𝕜 𝕜).toContinuousLinearMap.comp
          (ContinuousLinearMap.mul 𝕜 (Matrix (Fin N) (Fin N) 𝕜) P⁻¹)).restrictScalars ℝ))) P := by
    have h1 := RCLike.reCLM.hasFDerivAt.comp P
      ((hasFDerivAt_det_of_isUnit hP.isUnit).restrictScalars ℝ)
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
    change RCLike.re (P.det * (P⁻¹ * H).trace) = RCLike.re P.det * RCLike.re (P⁻¹ * H).trace
    conv_lhs => rw [← hr_eq]
    exact RCLike.re_ofReal_mul (RCLike.re P.det) (P⁻¹ * H).trace
  have hrpow_fd :=
    (Real.hasDerivAt_rpow_const (x := RCLike.re P.det) (p := -(1 / (N : ℝ)))
      (Or.inl hr_pos.ne')).comp_hasFDerivAt P hdet_fd
  have hsm := hrpow_fd.smul (hasFDerivAt_id P)
  refine hsm.congr_fderiv (ContinuousLinearMap.ext fun V ↦ ?_)
  change (RCLike.re P.det) ^ (-(1 / (N : ℝ))) • V +
      ((-(1 / (N : ℝ)) * (RCLike.re P.det) ^ (-(1 / (N : ℝ)) - 1)) *
        (RCLike.re P.det * RCLike.re (P⁻¹ * V).trace)) • P =
    (RCLike.re P.det) ^ (-(1 / (N : ℝ))) • V -
      ((RCLike.re P.det) ^ (-(1 / (N : ℝ))) / (N : ℝ)) •
        (RCLike.re (P⁻¹ * V).trace • P)
  have hrpow_simp : (RCLike.re P.det) ^ (-(1 / (N : ℝ)) - 1) * RCLike.re P.det =
      (RCLike.re P.det) ^ (-(1 / (N : ℝ))) := by
    rw [Real.rpow_sub hr_pos, Real.rpow_one, div_mul_cancel₀ _ hr_pos.ne']
  have hcoef : (-(1 / (N : ℝ)) * (RCLike.re P.det) ^ (-(1 / (N : ℝ)) - 1)) *
      (RCLike.re P.det * RCLike.re (P⁻¹ * V).trace) =
      -((RCLike.re P.det) ^ (-(1 / (N : ℝ))) / (N : ℝ) * RCLike.re (P⁻¹ * V).trace) := by
    calc _ = -(1 / (N : ℝ)) * ((RCLike.re P.det) ^ (-(1 / (N : ℝ)) - 1) * RCLike.re P.det) *
            RCLike.re (P⁻¹ * V).trace := by ring
      _ = -(1 / (N : ℝ)) * (RCLike.re P.det) ^ (-(1 / (N : ℝ))) *
            RCLike.re (P⁻¹ * V).trace := by rw [hrpow_simp]
      _ = _ := by ring
  rw [hcoef, neg_smul, sub_eq_add_neg, smul_smul]

end MatrixCalculus

section ArchCoframe

open scoped Matrix.Norms.L2Operator
attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

theorem cone_posDef_real (P : ArchPosCone F₀ N) (w : RealPlace F₀) :
    (P.1.1 w).1.PosDef := ((mem_archPosConeOpens P.1).mp P.2).1 w

theorem cone_posDef_cpx (P : ArchPosCone F₀ N) (w : ComplexPlace F₀) :
    (P.1.2 w).1.PosDef := ((mem_archPosConeOpens P.1).mp P.2).2 w

/-- Projection of `ArchHermSpace F₀ N` onto a real place (`\label{def:br-pfl-pinorm}`). -/
@[expose] def realPlaceProj (w : RealPlace F₀) :
    ArchHermSpace F₀ N →L[ℝ] selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) w).comp (ContinuousLinearMap.fst ℝ _ _)

/-- Projection of `ArchHermSpace F₀ N` onto a complex place (`\label{def:br-pfl-pinorm}`). -/
@[expose] def cpxPlaceProj (w : ComplexPlace F₀) :
    ArchHermSpace F₀ N →L[ℝ] selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) :=
  (ContinuousLinearMap.proj (R := ℝ) w).comp (ContinuousLinearMap.snd ℝ _ _)

/-- Ambient determinant-normalized projection `piNormAmb` on `ArchHermSpace F₀ N`
(`\label{def:br-pfl-pinorm}`). -/
@[expose]
def piNormAmb (P : ArchHermSpace F₀ N) : ArchHermSpace F₀ N :=
  (fun w ↦ selfAdjointProjL ℝ N (matPiNorm N (P.1 w).1),
   fun w ↦ selfAdjointProjL ℂ N (matPiNorm N (P.2 w).1))

/-- Determinant-normalized projection `piNorm hN : ArchPosCone F₀ N → ArchPosCone F₀ N`
(`\label{def:br-pfl-pinorm}`). -/
@[expose]
def piNorm (_hN : 1 ≤ N) (P : ArchPosCone F₀ N) : ArchPosCone F₀ N :=
  ⟨(fun w ↦ ⟨matPiNorm N (P.1.1 w).1, (matPiNorm_posDef (cone_posDef_real P w)).1⟩,
    fun w ↦ ⟨matPiNorm N (P.1.2 w).1, (matPiNorm_posDef (cone_posDef_cpx P w)).1⟩),
   (mem_archPosConeOpens _).mpr
     ⟨fun w ↦ matPiNorm_posDef (cone_posDef_real P w),
      fun w ↦ matPiNorm_posDef (cone_posDef_cpx P w)⟩⟩

theorem coe_piNorm_eq_amb (hN : 1 ≤ N) (P : ArchPosCone F₀ N) :
    (piNorm hN P : ArchHermSpace F₀ N) = piNormAmb P.1 :=
  Prod.ext
    (funext fun w ↦ Subtype.ext
      (selfAdjointProjL_val (matPiNorm_posDef (cone_posDef_real P w)).1).symm)
    (funext fun w ↦ Subtype.ext
      (selfAdjointProjL_val (matPiNorm_posDef (cone_posDef_cpx P w)).1).symm)

theorem contDiffOn_piNormAmb :
    ContDiffOn ℝ ∞ (piNormAmb (F₀ := F₀) (N := N))
      (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) := by
  refine (contDiffOn_pi.2 fun w : RealPlace F₀ ↦ ?_).prodMk
    (contDiffOn_pi.2 fun w : ComplexPlace F₀ ↦ ?_)
  · exact (selfAdjointProjL ℝ N).contDiff.comp_contDiffOn <|
      contDiffOn_matPiNorm.comp ((selfAdjointValL ℝ N).comp (realPlaceProj w)).contDiff.contDiffOn
        fun P hP ↦ ((mem_archPosConeOpens P).mp hP).1 w
  · exact (selfAdjointProjL ℂ N).contDiff.comp_contDiffOn <|
      contDiffOn_matPiNorm.comp ((selfAdjointValL ℂ N).comp (cpxPlaceProj w)).contDiff.contDiffOn
        fun P hP ↦ ((mem_archPosConeOpens P).mp hP).2 w

theorem contMDiff_piNorm (hN : 1 ≤ N) :
    ContMDiff 𝓘(ℝ, ArchHermSpace F₀ N) 𝓘(ℝ, ArchHermSpace F₀ N) ∞ (piNorm (F₀ := F₀) hN) := by
  refine (TauCeti.ContMDiff.subtypeVal_comp_iff (archPosConeOpens F₀ N) _).1 ?_
  have heq : (Subtype.val ∘ piNorm (F₀ := F₀) hN) = piNormAmb ∘ Subtype.val :=
    funext fun P ↦ coe_piNorm_eq_amb hN P
  rw [heq]
  exact contDiffOn_piNormAmb.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun P ↦ P.2

@[simp]
theorem piNorm_basepoint (hN : 1 ≤ N) :
    piNorm hN (archConeBasepoint F₀ N) = archConeBasepoint F₀ N :=
  Subtype.ext <| Prod.ext
    (funext fun _ ↦ Subtype.ext matPiNorm_one)
    (funext fun _ ↦ Subtype.ext matPiNorm_one)

@[simp]
theorem piNorm_archConeAct (hN : 1 ≤ N) (g : ArchProd F₀ N) (P : ArchPosCone F₀ N) :
    piNorm hN (archConeAct g P) = archConeAct g (piNorm hN P) :=
  Subtype.ext <| Prod.ext
    (funext fun w ↦ Subtype.ext (matPiNorm_sl_conj (g.1 w) (P.1.1 w).1))
    (funext fun w ↦ Subtype.ext (matPiNorm_sl_conj (g.2 w) (P.1.2 w).1))

/-- Positive-definite square-root lift `projSL hN : ArchPosCone F₀ N → ArchProd F₀ N`
(`\label{def:br-pfl-projsl}`). -/
@[expose]
def projSL (hN : 1 ≤ N) (P : ArchPosCone F₀ N) : ArchProd F₀ N :=
  (fun w ↦ ⟨(matPiNorm N (P.1.1 w).1) ^ (1 / 2 : ℝ), by
      have hpos := matPiNorm_posDef (cone_posDef_real P w)
      obtain ⟨d, hd, hdeq⟩ := posDef_det_eq_algebraMap_pos (posDef_rpow hpos (1 / 2))
      have hdeq' : d = ((matPiNorm N (P.1.1 w).1) ^ (1 / 2 : ℝ)).det := by simpa using hdeq.symm
      have hsq : d * d = 1 := by
        rw [hdeq', ← Matrix.det_mul, ← posDef_rpow_add hpos,
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, posDef_rpow_one hpos,
          matPiNorm_det hN (cone_posDef_real P w)]
      have hd1 : d = 1 := by nlinarith
      rw [hdeq, hd1, map_one]⟩,
   fun w ↦ ⟨(matPiNorm N (P.1.2 w).1) ^ (1 / 2 : ℝ), by
      have hpos := matPiNorm_posDef (cone_posDef_cpx P w)
      obtain ⟨d, hd, hdeq⟩ := posDef_det_eq_algebraMap_pos (posDef_rpow hpos (1 / 2))
      have hsq : d * d = 1 := (algebraMap ℝ ℂ).injective (by
        rw [map_mul, map_one, ← hdeq, ← Matrix.det_mul, ← posDef_rpow_add hpos,
          show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, posDef_rpow_one hpos,
          matPiNorm_det hN (cone_posDef_cpx P w)])
      have hd1 : d = 1 := by nlinarith
      rw [hdeq, hd1, map_one]⟩)

@[simp]
theorem projSL_basepoint (hN : 1 ≤ N) : projSL hN (archConeBasepoint F₀ N) = 1 :=
  Prod.ext
    (funext fun _ ↦ Subtype.ext (by
      change (matPiNorm N (1 : Matrix (Fin N) (Fin N) ℝ)) ^ (1 / 2 : ℝ) = 1
      rw [matPiNorm_one, one_rpow]))
    (funext fun _ ↦ Subtype.ext (by
      change (matPiNorm N (1 : Matrix (Fin N) (Fin N) ℂ)) ^ (1 / 2 : ℝ) = 1
      rw [matPiNorm_one, one_rpow]))

theorem archConeAct_projSL_basepoint (hN : 1 ≤ N) (P : ArchPosCone F₀ N) :
    archConeAct (projSL hN P) (archConeBasepoint F₀ N) = piNorm hN P :=
  Subtype.ext <| Prod.ext
    (funext fun w ↦ Subtype.ext (by
      have hpos := matPiNorm_posDef (cone_posDef_real P w)
      change (matPiNorm N (P.1.1 w).1) ^ (1 / 2 : ℝ) * 1 *
        ((matPiNorm N (P.1.1 w).1) ^ (1 / 2 : ℝ))ᴴ = matPiNorm N (P.1.1 w).1
      rw [mul_one, (posDef_rpow hpos (1 / 2)).1, ← posDef_rpow_add hpos,
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, posDef_rpow_one hpos]))
    (funext fun w ↦ Subtype.ext (by
      have hpos := matPiNorm_posDef (cone_posDef_cpx P w)
      change (matPiNorm N (P.1.2 w).1) ^ (1 / 2 : ℝ) * 1 *
        ((matPiNorm N (P.1.2 w).1) ^ (1 / 2 : ℝ))ᴴ = matPiNorm N (P.1.2 w).1
      rw [mul_one, (posDef_rpow hpos (1 / 2)).1, ← posDef_rpow_add hpos,
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, posDef_rpow_one hpos]))

/-- Unitary polar factor `k(g, P) = (g P₀ g*)^{-1/2} g P₀^{1/2}` with `P₀ = piNorm P`
(`\label{def:br-pfl-projsl}`). -/
@[expose]
def polarFactor (_hN : 1 ≤ N) (g : ArchProd F₀ N) (P : ArchPosCone F₀ N) : ArchProd F₀ N :=
  (fun w ↦ ⟨((g.1 w).1 * matPiNorm N (P.1.1 w).1 * (g.1 w).1ᴴ) ^ (-(1 / 2 : ℝ)) *
      (g.1 w).1 * (matPiNorm N (P.1.1 w).1) ^ (1 / 2 : ℝ),
      (polar_factor_spec (g.1 w) (matPiNorm_posDef (cone_posDef_real P w))).2⟩,
   fun w ↦ ⟨((g.2 w).1 * matPiNorm N (P.1.2 w).1 * (g.2 w).1ᴴ) ^ (-(1 / 2 : ℝ)) *
      (g.2 w).1 * (matPiNorm N (P.1.2 w).1) ^ (1 / 2 : ℝ),
      (polar_factor_spec (g.2 w) (matPiNorm_posDef (cone_posDef_cpx P w))).2⟩)

theorem polarFactor_isUnitary (hN : 1 ≤ N) (g : ArchProd F₀ N) (P : ArchPosCone F₀ N) :
    IsUnitaryArch (polarFactor hN g P) :=
  ⟨fun w ↦ Matrix.mem_unitaryGroup_iff'.mp
      (polar_factor_spec (g.1 w) (matPiNorm_posDef (cone_posDef_real P w))).1,
   fun w ↦ Matrix.mem_unitaryGroup_iff'.mp
      (polar_factor_spec (g.2 w) (matPiNorm_posDef (cone_posDef_cpx P w))).1⟩

theorem projSL_archConeAct (hN : 1 ≤ N) (g : ArchProd F₀ N) (P : ArchPosCone F₀ N) :
    projSL hN (archConeAct g P) = g * projSL hN P * (polarFactor hN g P)⁻¹ := by
  have hmul : projSL hN (archConeAct g P) * polarFactor hN g P = g * projSL hN P := by
    refine Prod.ext (funext fun w ↦ Subtype.ext ?_) (funext fun w ↦ Subtype.ext ?_)
    · have hpos := sl_mul_posDef_conj_posDef (g.1 w) (matPiNorm_posDef (cone_posDef_real P w))
      change (matPiNorm N ((g.1 w).1 * (P.1.1 w).1 * (g.1 w).1ᴴ)) ^ (1 / 2 : ℝ) *
        (((g.1 w).1 * matPiNorm N (P.1.1 w).1 * (g.1 w).1ᴴ) ^ (-(1 / 2 : ℝ)) *
          (g.1 w).1 * (matPiNorm N (P.1.1 w).1) ^ (1 / 2 : ℝ)) =
        (g.1 w).1 * (matPiNorm N (P.1.1 w).1) ^ (1 / 2 : ℝ)
      rw [matPiNorm_sl_conj]
      calc _ = (((g.1 w).1 * matPiNorm N (P.1.1 w).1 * (g.1 w).1ᴴ) ^ (1 / 2 : ℝ) *
              ((g.1 w).1 * matPiNorm N (P.1.1 w).1 * (g.1 w).1ᴴ) ^ (-(1 / 2 : ℝ))) *
            (g.1 w).1 * (matPiNorm N (P.1.1 w).1) ^ (1 / 2 : ℝ) := by simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [← posDef_rpow_add hpos, show (1 / 2 : ℝ) + -(1 / 2) = 0 by norm_num,
              posDef_rpow_zero hpos, Matrix.one_mul]
    · have hpos := sl_mul_posDef_conj_posDef (g.2 w) (matPiNorm_posDef (cone_posDef_cpx P w))
      change (matPiNorm N ((g.2 w).1 * (P.1.2 w).1 * (g.2 w).1ᴴ)) ^ (1 / 2 : ℝ) *
        (((g.2 w).1 * matPiNorm N (P.1.2 w).1 * (g.2 w).1ᴴ) ^ (-(1 / 2 : ℝ)) *
          (g.2 w).1 * (matPiNorm N (P.1.2 w).1) ^ (1 / 2 : ℝ)) =
        (g.2 w).1 * (matPiNorm N (P.1.2 w).1) ^ (1 / 2 : ℝ)
      rw [matPiNorm_sl_conj]
      calc _ = (((g.2 w).1 * matPiNorm N (P.1.2 w).1 * (g.2 w).1ᴴ) ^ (1 / 2 : ℝ) *
              ((g.2 w).1 * matPiNorm N (P.1.2 w).1 * (g.2 w).1ᴴ) ^ (-(1 / 2 : ℝ))) *
            (g.2 w).1 * (matPiNorm N (P.1.2 w).1) ^ (1 / 2 : ℝ) := by simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [← posDef_rpow_add hpos, show (1 / 2 : ℝ) + -(1 / 2) = 0 by norm_num,
              posDef_rpow_zero hpos, Matrix.one_mul]
  exact eq_mul_inv_of_mul_eq hmul

/-- Embedding of an orthonormal Cartan basis element `α : ProdSymIdx F₀ N` into `ArchHermSpace`
(`\label{def:br-pfl-coframe}`). -/
@[expose]
def prodSymElem (α : ProdSymIdx F₀ N) : ArchHermSpace F₀ N := by
  classical
  exact match α with
  | Sum.inl (w, a) =>
      (fun v ↦ if v = w then ⟨(symBasis ℝ N a).val, (symBasis ℝ N a).herm⟩ else 0,
       fun _ ↦ 0)
  | Sum.inr (w, a) =>
      (fun _ ↦ 0,
       fun v ↦ if v = w then ⟨(symBasis ℂ N a).val, (symBasis ℂ N a).herm⟩ else 0)

/-- Embedding of `α : ProdSymIdx F₀ N` into `ArchCartanSpace F₀ N`
(`\label{def:br-pfl-coframe}`). -/
@[expose]
def prodSymCartan (α : ProdSymIdx F₀ N) : ArchCartanSpace F₀ N := by
  classical
  exact match α with
  | Sum.inl (w, a) =>
      (fun v ↦ if v = w then
        ⟨(symBasis ℝ N a).val,
          (mem_tracelessHerm _).mpr
            ⟨Matrix.isHermitian_iff_isSelfAdjoint.mp (symBasis ℝ N a).herm,
              (symBasis ℝ N a).tr⟩⟩
        else 0, fun _ ↦ 0)
  | Sum.inr (w, a) =>
      (fun _ ↦ 0,
       fun v ↦ if v = w then
        ⟨(symBasis ℂ N a).val,
          (mem_tracelessHerm _).mpr
            ⟨Matrix.isHermitian_iff_isSelfAdjoint.mp (symBasis ℂ N a).herm,
              (symBasis ℂ N a).tr⟩⟩
        else 0)

theorem archCartanIncl_prodSymCartan (α : ProdSymIdx F₀ N) :
    archCartanIncl F₀ N (prodSymCartan α) = prodSymElem α := by
  classical
  rcases α with ⟨w, a⟩ | ⟨w, a⟩
  · refine Prod.ext (funext fun v ↦ Subtype.ext ?_) (funext fun _ ↦ Subtype.ext rfl)
    change ((prodSymCartan (Sum.inl (w, a))).1 v).1 = _
    by_cases h : v = w <;> simp [prodSymCartan, prodSymElem, h]
  · refine Prod.ext (funext fun _ ↦ Subtype.ext rfl) (funext fun v ↦ Subtype.ext ?_)
    change ((prodSymCartan (Sum.inr (w, a))).2 v).1 = _
    by_cases h : v = w <;> simp [prodSymCartan, prodSymElem, h]

/-- Cartan basis coordinate linear functional `V ↦ (1 / 2) * ⟪P^{-1/2} V P^{-1/2}, X_α⟫`
(`\label{def:br-pfl-coframe}`). -/
@[expose]
def cartanCoordCLM (α : ProdSymIdx F₀ N) (P : ArchHermSpace F₀ N) :
    ArchHermSpace F₀ N →L[ℝ] ℝ :=
  match α with
  | Sum.inl (w, a) =>
      let A : Matrix (Fin N) (Fin N) ℝ := (P.1 w).1 ^ (-(1 / 2 : ℝ))
      (1 / 2 : ℝ) •
        ((Matrix.traceLinearMap (Fin N) ℝ ℝ).toContinuousLinearMap.comp
          (((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℝ)).flip (symBasis ℝ N a).val).comp
            (((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℝ) A).comp
              ((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℝ)).flip A)).comp
              ((selfAdjointValL ℝ N).comp (realPlaceProj w)))))
  | Sum.inr (w, a) =>
      let A : Matrix (Fin N) (Fin N) ℂ := (P.2 w).1 ^ (-(1 / 2 : ℝ))
      (1 / 2 : ℝ) •
        ((RCLike.reCLM.comp
          (((Matrix.traceLinearMap (Fin N) ℂ ℂ).toContinuousLinearMap.comp
            ((ContinuousLinearMap.mul ℂ (Matrix (Fin N) (Fin N) ℂ)).flip
              (symBasis ℂ N a).val)).restrictScalars ℝ)).comp
          (((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ) A).comp
            ((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ)).flip A)).comp
            ((selfAdjointValL ℂ N).comp (cpxPlaceProj w))))

/-- Ambient Cartan coordinate `1`-form `cartanOneFormAmb α P` (`\label{def:br-pfl-coframe}`). -/
@[expose]
def cartanOneFormAmb (α : ProdSymIdx F₀ N) (P : ArchHermSpace F₀ N) :
    ArchHermSpace F₀ N [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ArchHermSpace F₀ N) (F := ℝ)
    (ι := Fin 1) 0 (cartanCoordCLM α P)

omit [NumberField F₀] in
theorem cartanCoordCLM_apply_real (w : RealPlace F₀)
    (a : Fin (Module.finrank ℝ (SymLie ℝ N))) (P V : ArchHermSpace F₀ N) :
    cartanCoordCLM (Sum.inl (w, a)) P V =
      (1 / 2 : ℝ) *
        (((P.1 w).1 ^ (-(1 / 2 : ℝ)) * (V.1 w).1 * (P.1 w).1 ^ (-(1 / 2 : ℝ))) *
          (symBasis ℝ N a).val).trace := by
  change (1 / 2 : ℝ) • (((P.1 w).1 ^ (-(1 / 2 : ℝ)) * ((V.1 w).1 * (P.1 w).1 ^ (-(1 / 2 : ℝ)))) *
      (symBasis ℝ N a).val).trace = _
  rw [smul_eq_mul, ← Matrix.mul_assoc]

omit [NumberField F₀] in
theorem cartanCoordCLM_apply_cpx (w : ComplexPlace F₀)
    (a : Fin (Module.finrank ℝ (SymLie ℂ N))) (P V : ArchHermSpace F₀ N) :
    cartanCoordCLM (Sum.inr (w, a)) P V =
      (1 / 2 : ℝ) * Complex.re
        (((P.2 w).1 ^ (-(1 / 2 : ℝ)) * (V.2 w).1 * (P.2 w).1 ^ (-(1 / 2 : ℝ))) *
          (symBasis ℂ N a).val).trace := by
  change (1 / 2 : ℝ) • Complex.re
      (((P.2 w).1 ^ (-(1 / 2 : ℝ)) * ((V.2 w).1 * (P.2 w).1 ^ (-(1 / 2 : ℝ)))) *
        (symBasis ℂ N a).val).trace = _
  rw [smul_eq_mul, ← Matrix.mul_assoc]

theorem contDiffOn_cartanCoordCLM (α : ProdSymIdx F₀ N) :
    ContDiffOn ℝ ∞ (cartanCoordCLM (F₀ := F₀) (N := N) α)
      (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) := by
  rcases α with ⟨w, a⟩ | ⟨w, a⟩
  · have hrpow : ContDiffOn ℝ ∞
        (fun P : ArchHermSpace F₀ N ↦ (P.1 w).1 ^ (-(1 / 2 : ℝ))) (archPosConeOpens F₀ N) :=
      ((Matrix.contDiffOn_rpow (n := Fin N) (𝕜 := ℝ) (-(1 / 2 : ℝ))
        (k := ∞)).restrict_scalars ℝ).comp
        ((selfAdjointValL ℝ N).comp (realPlaceProj w)).contDiff.contDiffOn
          fun _ hP ↦ ((mem_archPosConeOpens _).mp hP).1 w
    have hconj := (contDiff_conjCLM (𝕜 := ℝ) (N := N)).comp_contDiffOn hrpow
    have hT : ContDiffOn ℝ ∞ (fun P : ArchHermSpace F₀ N ↦
        ((Matrix.traceLinearMap (Fin N) ℝ ℝ).toContinuousLinearMap.comp
          ((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℝ)).flip (symBasis ℝ N a).val)).comp
          ((((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℝ)
              ((P.1 w).1 ^ (-(1 / 2 : ℝ)))).comp
            ((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℝ)).flip
              ((P.1 w).1 ^ (-(1 / 2 : ℝ))))).comp
            ((selfAdjointValL ℝ N).comp (realPlaceProj w))))) (archPosConeOpens F₀ N) :=
      contDiffOn_const.clm_comp (hconj.clm_comp contDiffOn_const)
    exact ((contDiffOn_const (c := (1 / 2 : ℝ))).smul hT).congr fun _ _ ↦
      ContinuousLinearMap.ext fun _ ↦ rfl
  · have hrpow : ContDiffOn ℝ ∞
        (fun P : ArchHermSpace F₀ N ↦ (P.2 w).1 ^ (-(1 / 2 : ℝ))) (archPosConeOpens F₀ N) :=
      ((Matrix.contDiffOn_rpow (n := Fin N) (𝕜 := ℂ) (-(1 / 2 : ℝ))
        (k := ∞)).restrict_scalars ℝ).comp
        ((selfAdjointValL ℂ N).comp (cpxPlaceProj w)).contDiff.contDiffOn
          fun _ hP ↦ ((mem_archPosConeOpens _).mp hP).2 w
    have hconj := (contDiff_conjCLM (𝕜 := ℂ) (N := N)).comp_contDiffOn hrpow
    have hT : ContDiffOn ℝ ∞ (fun P : ArchHermSpace F₀ N ↦
        (RCLike.reCLM.comp
          (((Matrix.traceLinearMap (Fin N) ℂ ℂ).toContinuousLinearMap.comp
            ((ContinuousLinearMap.mul ℂ (Matrix (Fin N) (Fin N) ℂ)).flip
              (symBasis ℂ N a).val)).restrictScalars ℝ)).comp
          ((((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ)
              ((P.2 w).1 ^ (-(1 / 2 : ℝ)))).comp
            ((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ)).flip
              ((P.2 w).1 ^ (-(1 / 2 : ℝ))))).comp
            ((selfAdjointValL ℂ N).comp (cpxPlaceProj w))))) (archPosConeOpens F₀ N) :=
      contDiffOn_const.clm_comp (hconj.clm_comp contDiffOn_const)
    exact ((contDiffOn_const (c := (1 / 2 : ℝ))).smul hT).congr fun _ _ ↦
      ContinuousLinearMap.ext fun _ ↦ rfl

theorem contDiffOn_cartanOneFormAmb (α : ProdSymIdx F₀ N) :
    ContDiffOn ℝ ∞ (cartanOneFormAmb (F₀ := F₀) (N := N) α)
      (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ArchHermSpace F₀ N) (F := ℝ)
    (ι := Fin 1) 0).toContinuousLinearMap.contDiff.comp_contDiffOn (contDiffOn_cartanCoordCLM α)

theorem cartanCoordCLM_basepoint_prodSymElem [DecidableEq (ProdSymIdx F₀ N)]
    (α β : ProdSymIdx F₀ N) :
    cartanCoordCLM α (archConeBasepoint F₀ N).1 (prodSymElem β) =
      if β = α then (1 / 2 : ℝ) else 0 := by
  classical
  rcases α with ⟨w₁, a₁⟩ | ⟨w₁, a₁⟩ <;> rcases β with ⟨w₂, a₂⟩ | ⟨w₂, a₂⟩
  · rw [cartanCoordCLM_apply_real]
    have h1 : ((archConeBasepoint F₀ N).1.1 w₁).1 ^ (-(1 / 2 : ℝ)) = 1 := one_rpow _
    rw [h1, Matrix.one_mul, Matrix.mul_one]
    by_cases hw : w₁ = w₂
    · subst hw
      have hv : ((prodSymElem (Sum.inl (w₁, a₂))).1 w₁).1 = (symBasis ℝ N a₂).val := by
        simp [prodSymElem]
      rw [hv]
      have horth := orthonormal_iff_ite.mp (symBasis ℝ N).orthonormal a₂ a₁
      change (1 / 2 : ℝ) * inner ℝ (symBasis ℝ N a₂) (symBasis ℝ N a₁) = _
      rw [horth]
      by_cases ha : a₂ = a₁
      · subst ha; simp
      · have hne : (Sum.inl (w₁, a₂) : ProdSymIdx F₀ N) ≠ Sum.inl (w₁, a₁) :=
          fun h ↦ ha (by cases h; rfl)
        simp [ha, hne]
    · have hv : ((prodSymElem (Sum.inl (w₂, a₂))).1 w₁).1 = 0 := by simp [prodSymElem, hw]
      have hne : (Sum.inl (w₂, a₂) : ProdSymIdx F₀ N) ≠ Sum.inl (w₁, a₁) :=
        fun h ↦ hw (by cases h; rfl)
      simp [hv, hne]
  · rw [cartanCoordCLM_apply_real]
    have hv : ((prodSymElem (Sum.inr (w₂, a₂))).1 w₁).1 = 0 := rfl
    simp [hv]
  · rw [cartanCoordCLM_apply_cpx]
    have hv : ((prodSymElem (Sum.inl (w₂, a₂))).2 w₁).1 = 0 := rfl
    simp [hv]
  · rw [cartanCoordCLM_apply_cpx]
    have h1 : ((archConeBasepoint F₀ N).1.2 w₁).1 ^ (-(1 / 2 : ℝ)) = 1 := one_rpow _
    rw [h1, Matrix.one_mul, Matrix.mul_one]
    by_cases hw : w₁ = w₂
    · subst hw
      have hv : ((prodSymElem (Sum.inr (w₁, a₂))).2 w₁).1 = (symBasis ℂ N a₂).val := by
        simp [prodSymElem]
      rw [hv]
      have horth := orthonormal_iff_ite.mp (symBasis ℂ N).orthonormal a₂ a₁
      change (1 / 2 : ℝ) * inner ℝ (symBasis ℂ N a₂) (symBasis ℂ N a₁) = _
      rw [horth]
      by_cases ha : a₂ = a₁
      · subst ha; simp
      · have hne : (Sum.inr (w₁, a₂) : ProdSymIdx F₀ N) ≠ Sum.inr (w₁, a₁) :=
          fun h ↦ ha (by cases h; rfl)
        simp [ha, hne]
    · have hv : ((prodSymElem (Sum.inr (w₂, a₂))).2 w₁).1 = 0 := by simp [prodSymElem, hw]
      have hne : (Sum.inr (w₂, a₂) : ProdSymIdx F₀ N) ≠ Sum.inr (w₁, a₁) :=
        fun h ↦ hw (by cases h; rfl)
      simp [hv, hne]

/-- Polar transformation of `cartanCoordCLM` under `archConeAct g`
(`\label{prop:br-pfl-coframe-equiv}`). -/
theorem cartanCoordCLM_archConeAct (hN : 1 ≤ N) (g : ArchProd F₀ N) (P : ArchPosCone F₀ N)
    (V : ArchHermSpace F₀ N) (β : ProdSymIdx F₀ N) :
    cartanCoordCLM β (archConeAct g P).1 (archHermAct g V) =
      ∑ α : ProdSymIdx F₀ N,
        cartanCoordCLM α P.1 V *
          conjMatProd (polarFactor hN g P) (polarFactor_isUnitary hN g P) α β := by
  classical
  let k := polarFactor hN g P
  let hk := polarFactor_isUnitary hN g P
  have hconj_same : ∀ {𝕜 : Type} [RCLike 𝕜] (gw : Matrix.SpecialLinearGroup (Fin N) 𝕜)
      {Pw : Matrix (Fin N) (Fin N) 𝕜} (hPw : Pw.PosDef) (Vw : Matrix (Fin N) (Fin N) 𝕜),
      let P₀ := matPiNorm N Pw
      let kw := (gw.1 * P₀ * gw.1ᴴ) ^ (-(1 / 2 : ℝ)) * gw.1 * P₀ ^ (1 / 2 : ℝ)
      (gw.1 * Pw * gw.1ᴴ) ^ (-(1 / 2 : ℝ)) * (gw.1 * Vw * gw.1ᴴ) *
          (gw.1 * Pw * gw.1ᴴ) ^ (-(1 / 2 : ℝ)) =
        kw * (Pw ^ (-(1 / 2 : ℝ)) * Vw * Pw ^ (-(1 / 2 : ℝ))) * kwᴴ := by
    intro 𝕜 _ gw Pw hPw Vw P₀ kw
    have hc : 0 < (RCLike.re Pw.det) ^ (-(1 / (N : ℝ))) :=
      Real.rpow_pos_of_pos (posDef_re_det_pos hPw).1 _
    have hdet : (gw.1 * Pw * gw.1ᴴ).det = Pw.det := by
      simp [Matrix.det_mul, Matrix.det_conjTranspose, gw.2]
    have h1 := posDef_rpow_smul_conj (sl_mul_posDef_conj_posDef gw hPw) hc (gw.1 * Vw * gw.1ᴴ)
    have h2 := posDef_rpow_smul_conj hPw hc Vw
    have h3 := polar_frame_conj gw (matPiNorm_posDef hPw)
      ((RCLike.re Pw.det) ^ (-(1 / (N : ℝ))) • Vw)
    have hP₀ : (RCLike.re Pw.det) ^ (-(1 / (N : ℝ))) • (gw.1 * Pw * gw.1ᴴ) =
        gw.1 * P₀ * gw.1ᴴ := by
      dsimp only [P₀, matPiNorm]; rw [Matrix.mul_smul, Matrix.smul_mul]
    have hV₀ : (RCLike.re Pw.det) ^ (-(1 / (N : ℝ))) • (gw.1 * Vw * gw.1ᴴ) =
        gw.1 * ((RCLike.re Pw.det) ^ (-(1 / (N : ℝ))) • Vw) * gw.1ᴴ := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    calc (gw.1 * Pw * gw.1ᴴ) ^ (-(1 / 2 : ℝ)) * (gw.1 * Vw * gw.1ᴴ) *
            (gw.1 * Pw * gw.1ᴴ) ^ (-(1 / 2 : ℝ))
        = (gw.1 * P₀ * gw.1ᴴ) ^ (-(1 / 2 : ℝ)) *
            (gw.1 * ((RCLike.re Pw.det) ^ (-(1 / (N : ℝ))) • Vw) * gw.1ᴴ) *
            (gw.1 * P₀ * gw.1ᴴ) ^ (-(1 / 2 : ℝ)) := by rw [← h1, hP₀, hV₀]
      _ = kw * (P₀ ^ (-(1 / 2 : ℝ)) * ((RCLike.re Pw.det) ^ (-(1 / (N : ℝ))) • Vw) *
            P₀ ^ (-(1 / 2 : ℝ))) * kwᴴ := h3
      _ = kw * (Pw ^ (-(1 / 2 : ℝ)) * Vw * Pw ^ (-(1 / 2 : ℝ))) * kwᴴ := by
            dsimp only [P₀, matPiNorm]; rw [h2]
  have hparse : ∀ {𝕜 : Type} [RCLike 𝕜] (kw : Matrix.SpecialLinearGroup (Fin N) 𝕜)
      (hkw : kw.1ᴴ * kw.1 = 1) {X : Matrix (Fin N) (Fin N) 𝕜} (hX : X.IsHermitian)
      (b : Fin (Module.finrank ℝ (SymLie 𝕜 N))),
      RCLike.re ((kw.1 * X * kw.1ᴴ) * (symBasis 𝕜 N b).val).trace =
        ∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          RCLike.re (X * (symBasis 𝕜 N a).val).trace * conjMat kw hkw a b := by
    intro 𝕜 _ kw hkw X hX b
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let c : ℝ := RCLike.re X.trace / (N : ℝ)
    have htr_real : ((RCLike.re X.trace : ℝ) : 𝕜) = X.trace := by
      have h := trace_herm_real hX Matrix.isHermitian_one
      simpa only [Matrix.mul_one] using h
    let X₀ : SymLie 𝕜 N :=
      ⟨X - (c : 𝕜) • (1 : Matrix (Fin N) (Fin N) 𝕜),
        hX.sub (by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def,
            RCLike.conj_ofReal, Matrix.conjTranspose_one]),
        by
          rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
            smul_eq_mul, ← htr_real]
          dsimp only [c]
          rw [RCLike.ofReal_div, RCLike.ofReal_natCast, div_mul_cancel₀ _ (by exact_mod_cast hNne),
            sub_self]⟩
    have hX_inner : ∀ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        RCLike.re (X * (symBasis 𝕜 N a).val).trace = inner ℝ X₀ (symBasis 𝕜 N a) := fun a ↦ by
      rw [SymLie.inner_def]
      change RCLike.re (X * (symBasis 𝕜 N a).val).trace =
        RCLike.re ((X - (c : 𝕜) • 1) * (symBasis 𝕜 N a).val).trace
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
        (symBasis 𝕜 N a).tr, smul_zero, sub_zero]
    have hk_right : kw.1 * kw.1ᴴ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hkw
    have hL : RCLike.re ((kw.1 * X * kw.1ᴴ) * (symBasis 𝕜 N b).val).trace =
        inner ℝ (conjSym kw hkw X₀) (symBasis 𝕜 N b) := by
      rw [SymLie.inner_def, conjSym_val]
      change RCLike.re ((kw.1 * X * kw.1ᴴ) * (symBasis 𝕜 N b).val).trace =
        RCLike.re ((kw.1 * (X - (c : 𝕜) • 1) * kw.1ᴴ) * (symBasis 𝕜 N b).val).trace
      have h1 : kw.1 * (X - (c : 𝕜) • 1) * kw.1ᴴ = kw.1 * X * kw.1ᴴ - (c : 𝕜) • 1 := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          hk_right]
      rw [h1, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
        (symBasis 𝕜 N b).tr, smul_zero, sub_zero]
    rw [hL]
    simp_rw [hX_inner, conj_mat_def]
    have hdecomp : X₀ = ∑ a, inner ℝ (symBasis 𝕜 N a) X₀ • symBasis 𝕜 N a :=
      ((symBasis 𝕜 N).sum_repr' X₀).symm
    have hconj_lin : conjSym kw hkw X₀ =
        ∑ a, inner ℝ X₀ (symBasis 𝕜 N a) • conjSym kw hkw (symBasis 𝕜 N a) := by
      apply SymLie.ext
      conv_lhs => rw [hdecomp]
      simp only [conjSym_val]
      have hsum_val : ∀ (s : Finset (Fin (Module.finrank ℝ (SymLie 𝕜 N))))
          (F : Fin (Module.finrank ℝ (SymLie 𝕜 N)) → SymLie 𝕜 N),
          (∑ a ∈ s, F a).val = ∑ a ∈ s, (F a).val := fun s F ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, SymLie.val_add, ih]
      rw [hsum_val, hsum_val, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [SymLie.val_smul, SymLie.val_smul, conjSym_val, Matrix.mul_smul, Matrix.smul_mul,
        real_inner_comm]
    rw [hconj_lin, sum_inner]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [real_inner_smul_left]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rcases β with ⟨w, b⟩ | ⟨w, b⟩
  · have hC0 : ∑ w' : ComplexPlace F₀, ∑ a,
        cartanCoordCLM (Sum.inr (w', a)) P.1 V *
          conjMatProd k hk (Sum.inr (w', a)) (Sum.inl (w, b)) = 0 := by simp
    rw [hC0, add_zero, Finset.sum_eq_single w]
    · simp only [conjMatProd_inl_inl, ↓reduceIte]
      rw [cartanCoordCLM_apply_real]
      change (1 / 2 : ℝ) * (((((g.1 w).1 * (P.1.1 w).1 * (g.1 w).1ᴴ) ^ (-(1 / 2 : ℝ)) *
          ((g.1 w).1 * (V.1 w).1 * (g.1 w).1ᴴ) *
          ((g.1 w).1 * (P.1.1 w).1 * (g.1 w).1ᴴ) ^ (-(1 / 2 : ℝ))) *
          (symBasis ℝ N b).val).trace) = _
      rw [hconj_same (g.1 w) (cone_posDef_real P w) (V.1 w).1]
      have hX_herm : ((P.1.1 w).1 ^ (-(1 / 2 : ℝ)) * (V.1 w).1 *
          (P.1.1 w).1 ^ (-(1 / 2 : ℝ))).IsHermitian :=
        Matrix.isHermitian_iff_isSelfAdjoint.mpr
          (isSelfAdjoint_rpow_conj (cone_posDef_real P w) (V.1 w).2)
      have hp := hparse (k.1 w) (hk.1 w) hX_herm b
      simp only [RCLike.re_to_real] at hp
      change (1 / 2 : ℝ) * (((k.1 w).1 * ((P.1.1 w).1 ^ (-(1 / 2 : ℝ)) * (V.1 w).1 *
          (P.1.1 w).1 ^ (-(1 / 2 : ℝ))) * (k.1 w).1ᴴ) * (symBasis ℝ N b).val).trace = _
      rw [hp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [cartanCoordCLM_apply_real]; ring
    · intro w' _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · have hR0 : ∑ w' : RealPlace F₀, ∑ a,
        cartanCoordCLM (Sum.inl (w', a)) P.1 V *
          conjMatProd k hk (Sum.inl (w', a)) (Sum.inr (w, b)) = 0 := by simp
    rw [hR0, zero_add, Finset.sum_eq_single w]
    · simp only [conjMatProd_inr_inr, ↓reduceIte]
      rw [cartanCoordCLM_apply_cpx]
      change (1 / 2 : ℝ) * Complex.re (((((g.2 w).1 * (P.1.2 w).1 * (g.2 w).1ᴴ) ^ (-(1 / 2 : ℝ)) *
          ((g.2 w).1 * (V.2 w).1 * (g.2 w).1ᴴ) *
          ((g.2 w).1 * (P.1.2 w).1 * (g.2 w).1ᴴ) ^ (-(1 / 2 : ℝ))) *
          (symBasis ℂ N b).val).trace) = _
      rw [hconj_same (g.2 w) (cone_posDef_cpx P w) (V.2 w).1]
      have hX_herm : ((P.1.2 w).1 ^ (-(1 / 2 : ℝ)) * (V.2 w).1 *
          (P.1.2 w).1 ^ (-(1 / 2 : ℝ))).IsHermitian :=
        Matrix.isHermitian_iff_isSelfAdjoint.mpr
          (isSelfAdjoint_rpow_conj (cone_posDef_cpx P w) (V.2 w).2)
      have hp := hparse (k.2 w) (hk.2 w) hX_herm b
      simp only [RCLike.re_to_complex] at hp
      change (1 / 2 : ℝ) * Complex.re (((k.2 w).1 * ((P.1.2 w).1 ^ (-(1 / 2 : ℝ)) * (V.2 w).1 *
          (P.1.2 w).1 ^ (-(1 / 2 : ℝ))) * (k.2 w).1ᴴ) * (symBasis ℂ N b).val).trace = _
      rw [hp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [cartanCoordCLM_apply_cpx]; ring
    · intro w' _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Scaling invariance of `cartanCoordCLM` (`\label{prop:br-pfl-coframe-equiv}`). -/
theorem cartanCoordCLM_scale (cR : RealPlace F₀ → ℝ) (cC : ComplexPlace F₀ → ℝ)
    (hcR : ∀ w, 0 < cR w) (hcC : ∀ w, 0 < cC w) (P : ArchPosCone F₀ N) (V : ArchHermSpace F₀ N)
    (α : ProdSymIdx F₀ N) :
    cartanCoordCLM α (fun w ↦ cR w • P.1.1 w, fun w ↦ cC w • P.1.2 w)
        (fun w ↦ cR w • V.1 w, fun w ↦ cC w • V.2 w) =
      cartanCoordCLM α P.1 V := by
  rcases α with ⟨w, a⟩ | ⟨w, a⟩
  · rw [cartanCoordCLM_apply_real, cartanCoordCLM_apply_real]
    exact congrArg (fun M ↦ (1 / 2 : ℝ) * (M * (symBasis ℝ N a).val).trace)
      (posDef_rpow_smul_conj (cone_posDef_real P w) (hcR w) (V.1 w).1)
  · rw [cartanCoordCLM_apply_cpx, cartanCoordCLM_apply_cpx]
    exact congrArg (fun M ↦ (1 / 2 : ℝ) * Complex.re (M * (symBasis ℂ N a).val).trace)
      (posDef_rpow_smul_conj (cone_posDef_cpx P w) (hcC w) (V.2 w).1)

/-- Exact `d(piNorm)` expansion in the orthonormal Cartan basis
(`\label{prop:br-pfl-dpinorm}`). -/
theorem fderiv_piNormAmb_eq_sum (hN : 1 ≤ N) (P : ArchPosCone F₀ N) (V : ArchHermSpace F₀ N) :
    fderiv ℝ (piNormAmb (F₀ := F₀) (N := N)) P.1 V =
      ∑ α : ProdSymIdx F₀ N,
        cartanCoordCLM α P.1 V • (2 : ℝ) • archHermAct (projSL hN P) (prodSymElem α) := by
  classical
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hplace_eq : ∀ {𝕜 : Type} [RCLike 𝕜] {Pw : Matrix (Fin N) (Fin N) 𝕜} (hPw : Pw.PosDef)
      {Vw : Matrix (Fin N) (Fin N) 𝕜} (hVw : IsSelfAdjoint Vw),
      let c := (RCLike.re Pw.det) ^ (-(1 / (N : ℝ)))
      let gw := (matPiNorm N Pw) ^ (1 / 2 : ℝ)
      c • Vw - (c / (N : ℝ) * RCLike.re (Pw⁻¹ * Vw).trace) • Pw =
        ∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          RCLike.re ((Pw ^ (-(1 / 2 : ℝ)) * Vw * Pw ^ (-(1 / 2 : ℝ))) *
            (symBasis 𝕜 N a).val).trace • (gw * (symBasis 𝕜 N a).val * gwᴴ) := by
    intro 𝕜 _ Pw hPw Vw hVw c gw
    let Y := Pw ^ (-(1 / 2 : ℝ)) * Vw * Pw ^ (-(1 / 2 : ℝ))
    have hY_herm : Y.IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr (isSelfAdjoint_rpow_conj hPw hVw)
    have htrY : Y.trace = (Pw⁻¹ * Vw).trace := by
      dsimp only [Y]
      rw [Matrix.trace_mul_comm (Pw ^ (-(1 / 2 : ℝ)) * Vw), ← Matrix.mul_assoc,
        ← posDef_rpow_add hPw, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num,
        posDef_rpow_neg_one hPw]
    have htr_real : ((RCLike.re Y.trace : ℝ) : 𝕜) = Y.trace := by
      have h := trace_herm_real hY_herm Matrix.isHermitian_one
      simpa only [Matrix.mul_one] using h
    let d : ℝ := RCLike.re Y.trace / (N : ℝ)
    let Y₀ : SymLie 𝕜 N :=
      ⟨Y - (d : 𝕜) • (1 : Matrix (Fin N) (Fin N) 𝕜),
        hY_herm.sub (by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def,
            RCLike.conj_ofReal, Matrix.conjTranspose_one]),
        by
          rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
            smul_eq_mul, ← htr_real]
          dsimp only [d]
          rw [RCLike.ofReal_div, RCLike.ofReal_natCast, div_mul_cancel₀ _ (by exact_mod_cast hNne),
            sub_self]⟩
    have hY₀_sum : Y₀.val = ∑ a, RCLike.re (Y * (symBasis 𝕜 N a).val).trace •
        (symBasis 𝕜 N a).val := by
      have hrepr : Y₀ = ∑ a, inner ℝ (symBasis 𝕜 N a) Y₀ • symBasis 𝕜 N a :=
        ((symBasis 𝕜 N).sum_repr' Y₀).symm
      have hsum_val : ∀ (s : Finset (Fin (Module.finrank ℝ (SymLie 𝕜 N))))
          (F : Fin (Module.finrank ℝ (SymLie 𝕜 N)) → SymLie 𝕜 N),
          (∑ a ∈ s, F a).val = ∑ a ∈ s, (F a).val := fun s F ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, SymLie.val_add, ih]
      conv_lhs => rw [hrepr]
      rw [hsum_val]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [SymLie.val_smul, real_inner_comm, SymLie.inner_def]
      have heq : RCLike.re (Y₀.val * (symBasis 𝕜 N a).val).trace =
          RCLike.re (Y * (symBasis 𝕜 N a).val).trace := by
        change RCLike.re ((Y - (d : 𝕜) • 1) * (symBasis 𝕜 N a).val).trace = _
        rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
          (symBasis 𝕜 N a).tr, smul_zero, sub_zero]
      rw [heq]; exact (RCLike.real_smul_eq_coe_smul (K := 𝕜) _ _).symm
    have hgw_sa : gwᴴ = gw := (posDef_rpow (matPiNorm_posDef hPw) (1 / 2)).1
    have hgw_eq : gw = (c ^ (1 / 2 : ℝ)) • Pw ^ (1 / 2 : ℝ) :=
      posDef_rpow_smul hPw (Real.rpow_pos_of_pos (posDef_re_det_pos hPw).1 _) (1 / 2)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (posDef_re_det_pos hPw).1 _
    have hc_sq : c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) = c := by
      rw [← Real.rpow_add hc_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have hP1 : Pw ^ (1 / 2 : ℝ) * Pw ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← posDef_rpow_add hPw, show (1 / 2 : ℝ) + -(1 / 2) = 0 by norm_num, posDef_rpow_zero hPw]
    have hP2 : Pw ^ (-(1 / 2 : ℝ)) * Pw ^ (1 / 2 : ℝ) = 1 := by
      rw [← posDef_rpow_add hPw, show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, posDef_rpow_zero hPw]
    have hPsq : Pw ^ (1 / 2 : ℝ) * Pw ^ (1 / 2 : ℝ) = Pw := by
      rw [← posDef_rpow_add hPw, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, posDef_rpow_one hPw]
    have hconj_Y₀ : gw * Y₀.val * gwᴴ =
        c • Vw - (c / (N : ℝ) * RCLike.re (Pw⁻¹ * Vw).trace) • Pw := by
      have hgw_Y : gw * Y * gwᴴ = c • Vw := by
        rw [hgw_sa, hgw_eq]
        calc ((c ^ (1 / 2 : ℝ)) • Pw ^ (1 / 2 : ℝ)) *
              (Pw ^ (-(1 / 2 : ℝ)) * Vw * Pw ^ (-(1 / 2 : ℝ))) *
              ((c ^ (1 / 2 : ℝ)) • Pw ^ (1 / 2 : ℝ))
            = (c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ)) •
                ((Pw ^ (1 / 2 : ℝ) * Pw ^ (-(1 / 2 : ℝ))) * Vw *
                  (Pw ^ (-(1 / 2 : ℝ)) * Pw ^ (1 / 2 : ℝ))) := by
                simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
          _ = c • Vw := by rw [hc_sq, hP1, hP2, Matrix.one_mul, Matrix.mul_one]
      have hgw_one : gw * (1 : Matrix (Fin N) (Fin N) 𝕜) * gwᴴ = c • Pw := by
        rw [hgw_sa, hgw_eq, Matrix.mul_one]
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc_sq, hPsq]
      change gw * (Y - (d : 𝕜) • 1) * gwᴴ = _
      rw [Matrix.mul_sub, Matrix.sub_mul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜),
        Matrix.mul_smul, Matrix.smul_mul, hgw_Y, hgw_one, smul_smul]
      congr 1; congr 1; dsimp only [d]; rw [htrY]; ring
    rw [← hconj_Y₀, hY₀_sum, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ by
      simp only [Matrix.mul_smul, Matrix.smul_mul]; rfl
  have hfdR := fun w : RealPlace F₀ ↦
    (selfAdjointProjL ℝ N).hasFDerivAt.comp P.1
      ((hasFDerivAt_matPiNorm hN (cone_posDef_real P w)).comp P.1
        ((selfAdjointValL ℝ N).comp (realPlaceProj w)).hasFDerivAt)
  have hfdC := fun w : ComplexPlace F₀ ↦
    (selfAdjointProjL ℂ N).hasFDerivAt.comp P.1
      ((hasFDerivAt_matPiNorm hN (cone_posDef_cpx P w)).comp P.1
        ((selfAdjointValL ℂ N).comp (cpxPlaceProj w)).hasFDerivAt)
  have hfd := (hasFDerivAt_pi.2 hfdR).prodMk (hasFDerivAt_pi.2 hfdC)
  have hfd_eq : fderiv ℝ (piNormAmb (F₀ := F₀) (N := N)) P.1 = _ := hfd.fderiv
  rw [hfd_eq]
  have hact1 : ∀ (g : ArchProd F₀ N) (X : ArchHermSpace F₀ N) (w : RealPlace F₀),
      ((archHermAct g X).1 w).1 = (g.1 w).1 * (X.1 w).1 * (g.1 w).1ᴴ := fun _ _ _ ↦ rfl
  have hact2 : ∀ (g : ArchProd F₀ N) (X : ArchHermSpace F₀ N) (w : ComplexPlace F₀),
      ((archHermAct g X).2 w).1 = (g.2 w).1 * (X.2 w).1 * (g.2 w).1ᴴ := fun _ _ _ ↦ rfl
  refine Prod.ext (funext fun w ↦ Subtype.ext ?_) (funext fun w ↦ Subtype.ext ?_)
  · have hsum_val : ((∑ α : ProdSymIdx F₀ N, cartanCoordCLM α P.1 V • (2 : ℝ) •
        archHermAct (projSL hN P) (prodSymElem α)).1 w).1 =
        ∑ a : Fin (Module.finrank ℝ (SymLie ℝ N)),
          RCLike.re (((P.1.1 w).1 ^ (-(1 / 2 : ℝ)) * (V.1 w).1 * (P.1.1 w).1 ^ (-(1 / 2 : ℝ))) *
            (symBasis ℝ N a).val).trace •
            ((matPiNorm N (P.1.1 w).1) ^ (1 / 2 : ℝ) * (symBasis ℝ N a).val *
              ((matPiNorm N (P.1.1 w).1) ^ (1 / 2 : ℝ))ᴴ) := by
      rw [Prod.fst_sum, Finset.sum_apply, Submodule.coe_sum, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hC0 : ∑ w' : ComplexPlace F₀, ∑ a,
          ((cartanCoordCLM (Sum.inr (w', a)) P.1 V • (2 : ℝ) •
            archHermAct (projSL hN P) (prodSymElem (Sum.inr (w', a)))).1 w).1 = 0 :=
        Finset.sum_eq_zero fun w' _ ↦ Finset.sum_eq_zero fun a _ ↦ by simp [hact1, prodSymElem]
      rw [hC0, add_zero, Finset.sum_eq_single w]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [cartanCoordCLM_apply_real]
        simp only [Prod.smul_fst, Pi.smul_apply, Submodule.coe_smul, hact1, prodSymElem,
          ↓reduceIte, RCLike.re_to_real, smul_smul]
        congr 1; ring
      · intro w' _ hne; refine Finset.sum_eq_zero fun a _ ↦ ?_
        simp [hact1, prodSymElem, Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum_val, ← hplace_eq (cone_posDef_real P w) (V.1 w).2]
    have hsa : IsSelfAdjoint (((RCLike.re (P.1.1 w).1.det) ^ (-(1 / (N : ℝ)))) • (V.1 w).1 -
        ((RCLike.re (P.1.1 w).1.det) ^ (-(1 / (N : ℝ))) / (N : ℝ) *
          RCLike.re ((P.1.1 w).1⁻¹ * (V.1 w).1).trace) • (P.1.1 w).1) :=
      ((IsSelfAdjoint.all _).smul (V.1 w).2).sub ((IsSelfAdjoint.all _).smul (P.1.1 w).2)
    change (selfAdjointProjL ℝ N
        (((RCLike.re (P.1.1 w).1.det) ^ (-(1 / (N : ℝ)))) • (V.1 w).1 -
          ((RCLike.re (P.1.1 w).1.det) ^ (-(1 / (N : ℝ))) / (N : ℝ)) •
            (RCLike.re ((P.1.1 w).1⁻¹ * (V.1 w).1).trace • (P.1.1 w).1))).1 = _
    rw [smul_smul]; exact selfAdjointProjL_val hsa
  · have hsum_val : ((∑ α : ProdSymIdx F₀ N, cartanCoordCLM α P.1 V • (2 : ℝ) •
        archHermAct (projSL hN P) (prodSymElem α)).2 w).1 =
        ∑ a : Fin (Module.finrank ℝ (SymLie ℂ N)),
          RCLike.re (((P.1.2 w).1 ^ (-(1 / 2 : ℝ)) * (V.2 w).1 * (P.1.2 w).1 ^ (-(1 / 2 : ℝ))) *
            (symBasis ℂ N a).val).trace •
            ((matPiNorm N (P.1.2 w).1) ^ (1 / 2 : ℝ) * (symBasis ℂ N a).val *
              ((matPiNorm N (P.1.2 w).1) ^ (1 / 2 : ℝ))ᴴ) := by
      rw [Prod.snd_sum, Finset.sum_apply, Submodule.coe_sum, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hR0 : ∑ w' : RealPlace F₀, ∑ a,
          ((cartanCoordCLM (Sum.inl (w', a)) P.1 V • (2 : ℝ) •
            archHermAct (projSL hN P) (prodSymElem (Sum.inl (w', a)))).2 w).1 = 0 :=
        Finset.sum_eq_zero fun w' _ ↦ Finset.sum_eq_zero fun a _ ↦ by simp [hact2, prodSymElem]
      rw [hR0, zero_add, Finset.sum_eq_single w]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [cartanCoordCLM_apply_cpx]
        simp only [Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul, hact2, prodSymElem,
          ↓reduceIte, RCLike.re_to_complex, smul_smul]
        congr 1; ring
      · intro w' _ hne; refine Finset.sum_eq_zero fun a _ ↦ ?_
        simp [hact2, prodSymElem, Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hsum_val, ← hplace_eq (cone_posDef_cpx P w) (V.2 w).2]
    have hsa : IsSelfAdjoint (((RCLike.re (P.1.2 w).1.det) ^ (-(1 / (N : ℝ)))) • (V.2 w).1 -
        ((RCLike.re (P.1.2 w).1.det) ^ (-(1 / (N : ℝ))) / (N : ℝ) *
          RCLike.re ((P.1.2 w).1⁻¹ * (V.2 w).1).trace) • (P.1.2 w).1) :=
      ((IsSelfAdjoint.all _).smul (V.2 w).2).sub ((IsSelfAdjoint.all _).smul (P.1.2 w).2)
    change (selfAdjointProjL ℂ N
        (((RCLike.re (P.1.2 w).1.det) ^ (-(1 / (N : ℝ)))) • (V.2 w).1 -
          ((RCLike.re (P.1.2 w).1.det) ^ (-(1 / (N : ℝ))) / (N : ℝ)) •
            (RCLike.re ((P.1.2 w).1⁻¹ * (V.2 w).1).trace • (P.1.2 w).1))).1 = _
    rw [smul_smul]; exact selfAdjointProjL_val hsa

/-- Vanishing of `extDeriv (cartanOneFormAmb α)` at `archConeBasepoint F₀ N`, because
`D_X (P ↦ P^{-1/2} Y P^{-1/2})_I = -(1/2)(X Y + Y X)` is symmetric in `(X, Y)`
(`\label{lem:br-pfl-dcoframe}`). -/
theorem extDeriv_cartanOneFormAmb_basepoint (α : ProdSymIdx F₀ N) :
    extDeriv (cartanOneFormAmb (F₀ := F₀) (N := N) α) (archConeBasepoint F₀ N).1 = 0 := by
  have hsymm : ∀ (U V : ArchHermSpace F₀ N),
      fderiv ℝ (fun P ↦ cartanCoordCLM α P V) (archConeBasepoint F₀ N).1 U =
        fderiv ℝ (fun P ↦ cartanCoordCLM α P U) (archConeBasepoint F₀ N).1 V := by
    have hconj_fd : ∀ {𝕜 : Type} [RCLike 𝕜] (Y : Matrix (Fin N) (Fin N) 𝕜),
        HasFDerivAt (fun P : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) ↦
            P.1 ^ (-(1 / 2 : ℝ)) * Y * P.1 ^ (-(1 / 2 : ℝ)))
          ((-(1 / 2 : ℝ)) •
            ((((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜)).flip Y) +
              (ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜) Y)).comp
              (selfAdjointValL 𝕜 N))) (saOne 𝕜 N) := fun {𝕜} _ Y ↦ by
      have h1 := hasFDerivAt_rpow_one_sa (N := N) (𝕜 := 𝕜) (-(1 / 2 : ℝ))
      have h2 := ((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜)).flip Y).hasFDerivAt.comp
        (saOne 𝕜 N) h1
      have h3 :=
        (ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜)).hasFDerivAt_of_bilinear h2 h1
      refine h3.congr_fderiv (ContinuousLinearMap.ext fun X ↦ ?_)
      change ((1 : Matrix (Fin N) (Fin N) 𝕜) ^ (-(1 / 2 : ℝ)) * Y) * (-(1 / 2 : ℝ) • X.1) +
          ((-(1 / 2 : ℝ) • X.1) * Y) * (1 : Matrix (Fin N) (Fin N) 𝕜) ^ (-(1 / 2 : ℝ)) =
        -(1 / 2 : ℝ) • (X.1 * Y + Y * X.1)
      rw [one_rpow, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add,
        add_comm]
    intro U V
    rcases α with ⟨w, a⟩ | ⟨w, a⟩
    · have hfd : ∀ (W : ArchHermSpace F₀ N),
          HasFDerivAt (fun P : ArchHermSpace F₀ N ↦ cartanCoordCLM (Sum.inl (w, a)) P W)
            (((1 / 2 : ℝ) •
              ((Matrix.traceLinearMap (Fin N) ℝ ℝ).toContinuousLinearMap.comp
                ((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℝ)).flip
                  (symBasis ℝ N a).val))).comp
              (((-(1 / 2 : ℝ)) •
                ((((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℝ)).flip (W.1 w).1) +
                  (ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℝ) (W.1 w).1)).comp
                  (selfAdjointValL ℝ N))).comp (realPlaceProj w)))
              (archConeBasepoint F₀ N).1 := fun W ↦ by
        have hcomp := (((1 / 2 : ℝ) •
          ((Matrix.traceLinearMap (Fin N) ℝ ℝ).toContinuousLinearMap.comp
            ((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℝ)).flip
              (symBasis ℝ N a).val))).hasFDerivAt.comp _
          (hconj_fd (W.1 w).1)).comp (archConeBasepoint F₀ N).1 (realPlaceProj w).hasFDerivAt
        exact hcomp.congr_of_eventuallyEq (.of_forall fun P ↦ cartanCoordCLM_apply_real w a P W)
      rw [(hfd V).fderiv, (hfd U).fderiv]
      change (1 / 2 : ℝ) * (((-(1 / 2 : ℝ)) • ((U.1 w).1 * (V.1 w).1 + (V.1 w).1 * (U.1 w).1)) *
          (symBasis ℝ N a).val).trace =
        (1 / 2 : ℝ) * (((-(1 / 2 : ℝ)) • ((V.1 w).1 * (U.1 w).1 + (U.1 w).1 * (V.1 w).1)) *
          (symBasis ℝ N a).val).trace
      rw [add_comm ((U.1 w).1 * (V.1 w).1)]
    · have hfd : ∀ (W : ArchHermSpace F₀ N),
          HasFDerivAt (fun P : ArchHermSpace F₀ N ↦ cartanCoordCLM (Sum.inr (w, a)) P W)
            (((1 / 2 : ℝ) •
              (RCLike.reCLM.comp
                (((Matrix.traceLinearMap (Fin N) ℂ ℂ).toContinuousLinearMap.comp
                  ((ContinuousLinearMap.mul ℂ (Matrix (Fin N) (Fin N) ℂ)).flip
                    (symBasis ℂ N a).val)).restrictScalars ℝ))).comp
              (((-(1 / 2 : ℝ)) •
                ((((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ)).flip (W.2 w).1) +
                  (ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℂ) (W.2 w).1)).comp
                  (selfAdjointValL ℂ N))).comp (cpxPlaceProj w)))
              (archConeBasepoint F₀ N).1 := fun W ↦ by
        have hcomp := (((1 / 2 : ℝ) •
          (RCLike.reCLM.comp
            (((Matrix.traceLinearMap (Fin N) ℂ ℂ).toContinuousLinearMap.comp
              ((ContinuousLinearMap.mul ℂ (Matrix (Fin N) (Fin N) ℂ)).flip
                (symBasis ℂ N a).val)).restrictScalars ℝ))).hasFDerivAt.comp _
          (hconj_fd (W.2 w).1)).comp (archConeBasepoint F₀ N).1 (cpxPlaceProj w).hasFDerivAt
        exact hcomp.congr_of_eventuallyEq (.of_forall fun P ↦ cartanCoordCLM_apply_cpx w a P W)
      rw [(hfd V).fderiv, (hfd U).fderiv]
      change (1 / 2 : ℝ) * Complex.re
          (((-(1 / 2 : ℝ)) • ((U.2 w).1 * (V.2 w).1 + (V.2 w).1 * (U.2 w).1)) *
            (symBasis ℂ N a).val).trace =
        (1 / 2 : ℝ) * Complex.re
          (((-(1 / 2 : ℝ)) • ((V.2 w).1 * (U.2 w).1 + (U.2 w).1 * (V.2 w).1)) *
            (symBasis ℂ N a).val).trace
      rw [add_comm ((U.2 w).1 * (V.2 w).1)]
  have hdiff : DifferentiableAt ℝ (cartanOneFormAmb (F₀ := F₀) (N := N) α)
      (archConeBasepoint F₀ N).1 :=
    ((contDiffOn_cartanOneFormAmb α).contDiffAt
      ((archPosConeOpens F₀ N).isOpen.mem_nhds (archConeBasepoint F₀ N).2)).differentiableAt
      (by simp)
  ext v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv, TauCeti.extDeriv_apply_pair_of_differentiableAt hdiff]
  change fderiv ℝ (fun P ↦ cartanCoordCLM α P (v 1)) (archConeBasepoint F₀ N).1 (v 0) -
    fderiv ℝ (fun P ↦ cartanCoordCLM α P (v 0)) (archConeBasepoint F₀ N).1 (v 1) = 0
  rw [hsymm (v 0) (v 1), sub_self]

/-- Vanishing of `extDeriv` of `wedgeOneAlt d (cartanOneFormAmb ∘ I)` at `archConeBasepoint F₀ N`
(`\label{lem:br-pfl-dcoframe}`). -/
theorem extDeriv_wedgeOneAlt_cartan_basepoint {d : ℕ} (I : Fin d → ProdSymIdx F₀ N) :
    extDeriv (fun P : ArchHermSpace F₀ N ↦
        wedgeOneAlt d (fun i ↦ cartanOneFormAmb (I i) P)) (archConeBasepoint F₀ N).1 = 0 := by
  induction d with
  | zero =>
      ext v
      change extDeriv (fun _ : ArchHermSpace F₀ N ↦
        ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) (1 : ℝ)) _ v = 0
      simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  | succ d ih =>
      let β₁ : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ d :=
        fun P ↦ wedgeOneAlt d (fun i ↦ cartanOneFormAmb (I i.castSucc) P.1)
      let β₂ : RoughForm 𝓘(ℝ, ArchHermSpace F₀ N) (ArchPosCone F₀ N) ℝ 1 :=
        fun P ↦ cartanOneFormAmb (I (Fin.last d)) P.1
      have hsm₁ : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 β₁ :=
        (isSmoothForm_opens_iff (fun _ ↦ rfl)).mpr
          (contDiffOn_wedgeOneAlt fun i ↦ (contDiffOn_cartanOneFormAmb (I i.castSucc)).of_le
            (by simp))
      have hsm₂ : IsSmoothForm 𝓘(ℝ, ArchHermSpace F₀ N) 1 β₂ :=
        (isSmoothForm_opens_iff (fun _ ↦ rfl)).mpr
          ((contDiffOn_cartanOneFormAmb (I (Fin.last d))).of_le (by simp))
      have hm1 : mextDeriv β₁ (archConeBasepoint F₀ N) = 0 :=
        (mextDeriv_opens_eq_extDeriv (fun _ ↦ rfl) (archConeBasepoint F₀ N)).trans
          (ih (fun i ↦ I i.castSucc))
      have hm2 : mextDeriv β₂ (archConeBasepoint F₀ N) = 0 :=
        (mextDeriv_opens_eq_extDeriv (fun _ ↦ rfl) (archConeBasepoint F₀ N)).trans
          (extDeriv_cartanOneFormAmb_basepoint (I (Fin.last d)))
      have hmw := mextDeriv_wedge
        (hsm₁.contMDiff (archConeBasepoint F₀ N) |>.mdifferentiableAt one_ne_zero)
        (hsm₂.contMDiff (archConeBasepoint F₀ N) |>.mdifferentiableAt one_ne_zero)
      have h3 : mextDeriv (β₁.wedge β₂) (archConeBasepoint F₀ N) =
          extDeriv (fun P : ArchHermSpace F₀ N ↦
            wedgeOneAlt (d + 1) (fun i ↦ cartanOneFormAmb (I i) P)) (archConeBasepoint F₀ N).1 :=
        mextDeriv_opens_eq_extDeriv
          (fun P ↦ by
            ext v
            let v₀ : Fin (d + 1) → ArchHermSpace F₀ N := v
            change ((β₁.wedge β₂) P) v =
              ((wedgeOneAlt d (fun i ↦ cartanOneFormAmb (I i.castSucc) P.1)).wedge
                (cartanOneFormAmb (I (Fin.last d)) P.1)) v₀
            rw [RoughForm.wedge_apply]
            simp only [ContinuousAlternatingMap.wedge_def,
              ContinuousAlternatingMap.pairedWedge_apply, ContinuousLinearMap.mul_apply', β₁, β₂]
            rfl) (archConeBasepoint F₀ N)
      ext v
      have h3v := congrArg (fun α : ArchHermSpace F₀ N [⋀^Fin (d + 1 + 1)]→L[ℝ] ℝ ↦ α v) h3
      rw [← h3v]
      let v' : Fin (d + 1 + 1) →
          TangentSpace 𝓘(ℝ, ArchHermSpace F₀ N) (archConeBasepoint F₀ N) := v
      exact (hmw v').trans (by simp [RoughForm.wedge_apply, hm1, hm2])

/-- Determinant expansion of `wedgeOneAlt d α v` as a signed sum over `Equiv.Perm (Fin d)`
(`\label{lem:br-pfl-wedge}`). -/
theorem wedgeOneAlt_apply_eq_perm_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (α : Fin d → E [⋀^Fin 1]→L[ℝ] ℝ) (v : Fin d → E) :
    wedgeOneAlt d α v =
      ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, α i (fun _ ↦ v (σ i)) := by
  induction d with
  | zero =>
      change ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℝ) v = _
      rw [ContinuousAlternatingMap.constOfIsEmpty_apply,
        Finset.sum_eq_single (1 : Equiv.Perm (Fin 0))]
      · simp
      · intro σ _ hne; exact absurd (Equiv.ext fun i ↦ Fin.elim0 i) hne
      · intro hm; exact absurd (Finset.mem_univ _) hm
  | succ d ih =>
      change ((wedgeOneAlt d (fun i ↦ α i.castSucc)).wedge (α (Fin.last d))) v = _
      simp only [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply,
        ContinuousLinearMap.mul_apply', Nat.factorial_one, Units.smul_def, zsmul_eq_mul,
        smul_eq_mul]
      have hcast : ∀ (σ : Equiv.Perm (Fin (d + 1))),
          (fun i : Fin d ↦ v (σ (Fin.castAdd 1 i))) = fun i : Fin d ↦ v (σ i.castSucc) :=
        fun _ ↦ rfl
      have hlast : ∀ (σ : Equiv.Perm (Fin (d + 1))),
          (fun j : Fin 1 ↦ v (σ (Fin.natAdd d j))) = fun _ : Fin 1 ↦ v (σ (Fin.last d)) :=
        fun σ ↦ funext fun j ↦ by fin_cases j; rfl
      simp_rw [hcast, hlast, ih]
      let emb : Equiv.Perm (Fin d) → Equiv.Perm (Fin (d + 1)) := fun τ ↦
        { toFun := Fin.lastCases (Fin.last d) (fun i ↦ (τ i).castSucc)
          invFun := Fin.lastCases (Fin.last d) (fun i ↦ (τ.symm i).castSucc)
          left_inv := fun k ↦ Fin.lastCases (by simp) (fun i ↦ by simp) k
          right_inv := fun k ↦ Fin.lastCases (by simp) (fun i ↦ by simp) k }
      have hemb_sign : ∀ τ : Equiv.Perm (Fin d), Equiv.Perm.sign (emb τ) = Equiv.Perm.sign τ := by
        have hemb1 : emb 1 = 1 := by
          ext k; refine Fin.lastCases (by simp [emb]) (fun i ↦ by simp [emb]) k
        have hemb_mul : ∀ σ₁ σ₂, emb (σ₁ * σ₂) = emb σ₁ * emb σ₂ := fun σ₁ σ₂ ↦ by
          ext k; refine Fin.lastCases (by simp [emb]) (fun i ↦ by simp [emb]) k
        have hemb_swap : ∀ a b : Fin d, emb (Equiv.swap a b) = Equiv.swap a.castSucc b.castSucc :=
          fun a b ↦ by
            ext k
            refine Fin.lastCases ?_ (fun i ↦ ?_) k
            · simp [emb, Equiv.swap_apply_def, (Fin.castSucc_ne_last _).symm]
            · simp only [emb, Equiv.coe_fn_mk, Fin.lastCases_castSucc, Equiv.swap_apply_def]
              split_ifs <;> simp_all [Fin.castSucc_inj]
        intro τ
        induction τ using Equiv.Perm.swap_induction_on with
        | one => rw [hemb1, map_one, map_one]
        | swap_mul f a b hab ih =>
            rw [hemb_mul, hemb_swap, map_mul, map_mul, ih, Equiv.Perm.sign_swap hab,
              Equiv.Perm.sign_swap (Fin.castSucc_injective d |>.ne hab)]
      have hterm : ∀ σ : Equiv.Perm (Fin (d + 1)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ((∑ τ : Equiv.Perm (Fin d),
              ((Equiv.Perm.sign τ : ℤ) : ℝ) *
                ∏ i : Fin d, α i.castSucc (fun _ ↦ v (σ (τ i).castSucc))) *
              α (Fin.last d) (fun _ ↦ v (σ (Fin.last d)))) =
          ∑ τ : Equiv.Perm (Fin d),
            ((Equiv.Perm.sign (σ * emb τ) : ℤ) : ℝ) *
              ∏ i : Fin (d + 1), α i (fun _ ↦ v ((σ * emb τ) i)) := fun σ ↦ by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [map_mul, hemb_sign τ, Units.val_mul, Int.cast_mul, Fin.prod_univ_castSucc]
        have h1 : ∀ i : Fin d, (σ * emb τ) i.castSucc = σ (τ i).castSucc := fun i ↦ by
          simp [Equiv.Perm.mul_apply, emb]
        have h2 : (σ * emb τ) (Fin.last d) = σ (Fin.last d) := by
          simp [Equiv.Perm.mul_apply, emb]
        simp_rw [h1, h2]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hshift : ∀ τ : Equiv.Perm (Fin d),
          ∑ σ : Equiv.Perm (Fin (d + 1)),
            ((Equiv.Perm.sign (σ * emb τ) : ℤ) : ℝ) *
              ∏ i : Fin (d + 1), α i (fun _ ↦ v ((σ * emb τ) i)) =
          ∑ σ : Equiv.Perm (Fin (d + 1)),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              ∏ i : Fin (d + 1), α i (fun _ ↦ v (σ i)) := fun τ ↦
        Fintype.sum_equiv (Equiv.mulRight (emb τ)) _ _ fun _ ↦ rfl
      simp_rw [hshift, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
      have hfac_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
      rw [Nat.cast_one, mul_one, ← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul]

end ArchCoframe

section ConeScaleAndGround

open scoped Matrix.Norms.L2Operator
attribute [local instance] Matrix.l2OpNormedAlgebraReal

variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

/-- Placewise positive scaling continuous linear map on `ArchHermSpace F₀ N`
(`\label{def:br-ccf-scale}`). -/
@[expose]
def archHermScaleCLM (cR : RealPlace F₀ → ℝ) (cC : ComplexPlace F₀ → ℝ) :
    ArchHermSpace F₀ N →L[ℝ] ArchHermSpace F₀ N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun V ↦ (fun w ↦ cR w • V.1 w, fun w ↦ cC w • V.2 w)
      map_add' := fun _ _ ↦ Prod.ext (funext fun _ ↦ smul_add _ _ _) (funext fun _ ↦ smul_add _ _ _)
      map_smul' := fun r V ↦ Prod.ext
        (funext fun w ↦ Subtype.ext (smul_comm (cR w) r (V.1 w).1))
        (funext fun w ↦ Subtype.ext (smul_comm (cC w) r (V.2 w).1)) }

@[simp]
theorem archHermScaleCLM_fst (cR : RealPlace F₀ → ℝ) (cC : ComplexPlace F₀ → ℝ)
    (V : ArchHermSpace F₀ N) (w : RealPlace F₀) :
    (archHermScaleCLM cR cC V).1 w = cR w • V.1 w := rfl

@[simp]
theorem archHermScaleCLM_snd (cR : RealPlace F₀ → ℝ) (cC : ComplexPlace F₀ → ℝ)
    (V : ArchHermSpace F₀ N) (w : ComplexPlace F₀) :
    (archHermScaleCLM cR cC V).2 w = cC w • V.2 w := rfl

/-- Placewise positive scaling map on `ArchPosCone F₀ N` (`\label{def:br-ccf-scale}`). -/
@[expose]
def archConeScale (cR : RealPlace F₀ → ℝ) (cC : ComplexPlace F₀ → ℝ)
    (hcR : ∀ w, 0 < cR w) (hcC : ∀ w, 0 < cC w) (P : ArchPosCone F₀ N) : ArchPosCone F₀ N :=
  ⟨archHermScaleCLM cR cC P.1,
   (mem_archPosConeOpens _).mpr
     ⟨fun w ↦ (cone_posDef_real P w).smul (hcR w),
      fun w ↦ (cone_posDef_cpx P w).smul (hcC w)⟩⟩

theorem archHermScaleCLM_comp_inv {cR : RealPlace F₀ → ℝ} {cC : ComplexPlace F₀ → ℝ}
    (hcR : ∀ w, cR w ≠ 0) (hcC : ∀ w, cC w ≠ 0) (V : ArchHermSpace F₀ N) :
    archHermScaleCLM (fun w ↦ (cR w)⁻¹) (fun w ↦ (cC w)⁻¹) (archHermScaleCLM cR cC V) = V :=
  Prod.ext
    (funext fun w ↦ by rw [archHermScaleCLM_fst, archHermScaleCLM_fst, inv_smul_smul₀ (hcR w)])
    (funext fun w ↦ by rw [archHermScaleCLM_snd, archHermScaleCLM_snd, inv_smul_smul₀ (hcC w)])

theorem archHermScaleCLM_inv_comp {cR : RealPlace F₀ → ℝ} {cC : ComplexPlace F₀ → ℝ}
    (hcR : ∀ w, cR w ≠ 0) (hcC : ∀ w, cC w ≠ 0) (V : ArchHermSpace F₀ N) :
    archHermScaleCLM cR cC (archHermScaleCLM (fun w ↦ (cR w)⁻¹) (fun w ↦ (cC w)⁻¹) V) = V :=
  Prod.ext
    (funext fun w ↦ by rw [archHermScaleCLM_fst, archHermScaleCLM_fst, smul_inv_smul₀ (hcR w)])
    (funext fun w ↦ by rw [archHermScaleCLM_snd, archHermScaleCLM_snd, smul_inv_smul₀ (hcC w)])

theorem piNorm_archConeScale (hN : 1 ≤ N) {cR : RealPlace F₀ → ℝ} {cC : ComplexPlace F₀ → ℝ}
    (hcR : ∀ w, 0 < cR w) (hcC : ∀ w, 0 < cC w) (P : ArchPosCone F₀ N) :
    piNorm hN (archConeScale cR cC hcR hcC P) = piNorm hN P :=
  Subtype.ext <| Prod.ext
    (funext fun w ↦ Subtype.ext (by
      change matPiNorm N (cR w • (P.1.1 w).1) = matPiNorm N (P.1.1 w).1
      exact matPiNorm_smul hN (cone_posDef_real P w) (hcR w)))
    (funext fun w ↦ Subtype.ext (by
      change matPiNorm N (cC w • (P.1.2 w).1) = matPiNorm N (P.1.2 w).1
      exact matPiNorm_smul hN (cone_posDef_cpx P w) (hcC w)))

theorem projSL_archConeScale (hN : 1 ≤ N) {cR : RealPlace F₀ → ℝ} {cC : ComplexPlace F₀ → ℝ}
    (hcR : ∀ w, 0 < cR w) (hcC : ∀ w, 0 < cC w) (P : ArchPosCone F₀ N) :
    projSL hN (archConeScale cR cC hcR hcC P) = projSL hN P :=
  Prod.ext
    (funext fun w ↦ Subtype.ext (by
      change (matPiNorm N (cR w • (P.1.1 w).1)) ^ (1 / 2 : ℝ) =
        (matPiNorm N (P.1.1 w).1) ^ (1 / 2 : ℝ)
      rw [matPiNorm_smul hN (cone_posDef_real P w) (hcR w)]))
    (funext fun w ↦ Subtype.ext (by
      change (matPiNorm N (cC w • (P.1.2 w).1)) ^ (1 / 2 : ℝ) =
        (matPiNorm N (P.1.2 w).1) ^ (1 / 2 : ℝ)
      rw [matPiNorm_smul hN (cone_posDef_cpx P w) (hcC w)]))

/-- Every cone point `P` is obtained from `archConeBasepoint F₀ N` by `archConeAct (projSL hN P)`
followed by placewise positive scaling (`\label{prop:br-ccf-scale}`). -/
theorem archConeScale_archConeAct_projSL_basepoint (hN : 1 ≤ N) (P : ArchPosCone F₀ N) :
    let cR : RealPlace F₀ → ℝ := fun w ↦ (RCLike.re (P.1.1 w).1.det) ^ (1 / (N : ℝ))
    let cC : ComplexPlace F₀ → ℝ := fun w ↦ (RCLike.re (P.1.2 w).1.det) ^ (1 / (N : ℝ))
    archHermScaleCLM cR cC (archConeAct (projSL hN P) (archConeBasepoint F₀ N)).1 = P.1 := by
  intro cR cC
  rw [archConeAct_projSL_basepoint]
  refine Prod.ext (funext fun w ↦ Subtype.ext ?_) (funext fun w ↦ Subtype.ext ?_)
  · have hr := (posDef_re_det_pos (cone_posDef_real P w)).1
    rw [archHermScaleCLM_fst]
    change cR w • (((RCLike.re (P.1.1 w).1.det) ^ (-(1 / (N : ℝ)))) • (P.1.1 w).1) = (P.1.1 w).1
    rw [smul_smul, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_smul]
  · have hr := (posDef_re_det_pos (cone_posDef_cpx P w)).1
    rw [archHermScaleCLM_snd]
    change cC w • (((RCLike.re (P.1.2 w).1.det) ^ (-(1 / (N : ℝ)))) • (P.1.2 w).1) = (P.1.2 w).1
    rw [smul_smul, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_smul]

/-- Ambient extension of `projSL hN` on `ArchHermSpace F₀ N` (`\label{def:br-ccf-scale}`). -/
@[expose] def projSLAmb (hN : 1 ≤ N) (P : ArchHermSpace F₀ N) : ArchProd F₀ N :=
  @dite _ (P ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N))) (Classical.propDecidable _)
    (fun hP ↦ projSL hN ⟨P, hP⟩) (fun _ ↦ 1)

/-- Restriction of `projSLAmb` to the positive cone (`\label{def:br-ccf-scale}`). -/
@[simp] theorem projSLAmb_eq (hN : 1 ≤ N) (P : ArchPosCone F₀ N) :
    projSLAmb hN P.1 = projSL hN P := dite_eq_left P.2

/-! ### 2. Ground Realization over `ℚ` at Rank `12` -/
/-- Ground witness over `ℚ` at rank `12` exercising `piNorm`, `projSL`, and
`extDeriv_cartanOneFormAmb_basepoint` (`\label{prop:br-ccf-ground}`). -/
theorem ground_cartan_coframe (α : ProdSymIdx ℚ 12) :
    piNorm (F₀ := ℚ) (N := 12) (by omega) (archConeBasepoint ℚ 12) = archConeBasepoint ℚ 12 ∧
      projSL (F₀ := ℚ) (N := 12) (by omega) (archConeBasepoint ℚ 12) = 1 ∧
      extDeriv (cartanOneFormAmb (F₀ := ℚ) (N := 12) α) (archConeBasepoint ℚ 12).1 = 0 :=
  ⟨piNorm_basepoint (by omega), projSL_basepoint (by omega),
    extDeriv_cartanOneFormAmb_basepoint α⟩
end ConeScaleAndGround
end PaperLib.Algebra.KTheory.BorelRegulator.CartanCoframe
end
