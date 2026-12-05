/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox
public import TauCeti.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Topology.Algebra.Group.Matrix

import PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Positive-Definite Hermitian Cone and Smooth Adjugate Probability Kernel

Constructs, under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`) and without
matrix functional calculus, a smooth, scale-invariant, `SL(N, 𝕜)`-equivariant, locally uniformly
compactly supported probability kernel on the open convex cone `posDefCone 𝕜 N` of positive-definite
`N × N` Hermitian matrices over `𝕜 ∈ {ℝ, ℂ}`, together with a general `C^∞` parametric-integral
regularity theorem (`contDiffOn_integral_smooth_kernel`).
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar
open PaperLib.Algebra.KTheory.GarlandSiegel.ProjectiveHaarBox
open scoped BigOperators ComplexConjugate ComplexOrder ContDiff ENNReal InnerProductSpace Matrix
  NNReal

namespace PaperLib.Algebra.KTheory.BorelRegulator.ConeKernel

section ConeKernel

variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}

/-- Entrywise normed `N × N` matrix coordinate space `Fin N → Fin N → 𝕜`, avoiding any topology
diamond with `Matrix.instTopologicalSpace` (`\label{def:br-ck-cone}`). -/
abbrev MatPi (𝕜 : Type) (N : ℕ) : Type := Fin N → Fin N → 𝕜

/-- Entrywise view of a matrix as an element of `MatPi 𝕜 N`. -/
def matToPi (A : Matrix (Fin N) (Fin N) 𝕜) : MatPi 𝕜 N := fun i j ↦ A i j

/-- Matrix view of an element of `MatPi 𝕜 N`. -/
def matOfPi (A : MatPi 𝕜 N) : Matrix (Fin N) (Fin N) 𝕜 := Matrix.of A

omit [RCLike 𝕜] in
@[simp]
theorem matOfPi_matToPi (A : Matrix (Fin N) (Fin N) 𝕜) : matOfPi (matToPi A) = A := by
  unfold matOfPi matToPi; rfl

omit [RCLike 𝕜] in
@[simp]
theorem matToPi_matOfPi (A : MatPi 𝕜 N) : matToPi (matOfPi A) = A := by
  unfold matOfPi matToPi; rfl

omit [RCLike 𝕜] in
@[simp]
theorem matToPi_apply (A : Matrix (Fin N) (Fin N) 𝕜) (i j : Fin N) :
    matToPi A i j = A i j := by
  unfold matToPi; rfl

omit [RCLike 𝕜] in
@[simp]
theorem matOfPi_apply (A : MatPi 𝕜 N) (i j : Fin N) : matOfPi A i j = A i j := by
  unfold matOfPi; rfl

@[simp]
theorem matToPi_add (A B : Matrix (Fin N) (Fin N) 𝕜) :
    matToPi (A + B) = matToPi A + matToPi B := by
  unfold matToPi; rfl

@[simp]
theorem matToPi_smul (r : ℝ) (A : Matrix (Fin N) (Fin N) 𝕜) :
    matToPi (r • A) = r • matToPi A := by
  unfold matToPi; rfl

@[simp]
theorem matOfPi_add (A B : MatPi 𝕜 N) : matOfPi (A + B) = matOfPi A + matOfPi B := by
  unfold matOfPi; rfl

@[simp]
theorem matOfPi_smul (r : ℝ) (A : MatPi 𝕜 N) : matOfPi (r • A) = r • matOfPi A := by
  unfold matOfPi; rfl

end ConeKernel

/-- Real vector space of `N × N` Hermitian matrices over `𝕜`, equipped with the entrywise sup norm
induced from `MatPi 𝕜 N` (`\label{def:br-ck-cone}`). -/
structure HermSpace (𝕜 : Type) [RCLike 𝕜] (N : ℕ) where
  /-- Underlying `N × N` Hermitian matrix. -/
  val : Matrix (Fin N) (Fin N) 𝕜
  /-- Self-adjointness (`valᴴ = val`). -/
  herm : val.IsHermitian

/-- Open convex cone of positive-definite Hermitian matrices (`\label{def:br-ck-cone}`). -/
@[expose]
def posDefCone (𝕜 : Type) [RCLike 𝕜] (N : ℕ) : Set (HermSpace 𝕜 N) :=
  { P : HermSpace 𝕜 N | P.val.PosDef }

section ConeKernel

variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}

namespace HermSpace

@[ext]
theorem ext {A B : HermSpace 𝕜 N} (h : A.val = B.val) : A = B := by
  cases A; cases B; simp only [mk.injEq]; exact h

instance : AddCommGroup (HermSpace 𝕜 N) where
  add A B := ⟨A.val + B.val, A.herm.add B.herm⟩
  zero := ⟨0, Matrix.isHermitian_zero⟩
  neg A := ⟨-A.val, A.herm.neg⟩
  sub A B := ⟨A.val - B.val, A.herm.sub B.herm⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul n A := ⟨n • A.val, by rw [Matrix.IsHermitian, Matrix.conjTranspose_nsmul, A.herm.eq]⟩
  zsmul n A := ⟨n • A.val, by rw [Matrix.IsHermitian, Matrix.conjTranspose_zsmul, A.herm.eq]⟩
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n A := ext (by
    change ((n : ℤ) + 1) • A.val = (n : ℤ) • A.val + A.val; rw [add_smul, one_smul])
  zsmul_neg' n A := ext (by
    change Int.negSucc n • A.val = -(((n.succ : ℕ) : ℤ) • A.val)
    rw [negSucc_zsmul, natCast_zsmul])

instance : Module ℝ (HermSpace 𝕜 N) where
  smul r A := ⟨r • A.val, by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, A.herm.eq]⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

@[simp] theorem val_zero : (0 : HermSpace 𝕜 N).val = 0 := rfl

@[simp] theorem val_add (A B : HermSpace 𝕜 N) : (A + B).val = A.val + B.val := rfl

@[simp] theorem val_sub (A B : HermSpace 𝕜 N) : (A - B).val = A.val - B.val := rfl

@[simp] theorem val_neg (A : HermSpace 𝕜 N) : (-A).val = -A.val := rfl

@[simp] theorem val_smul (r : ℝ) (A : HermSpace 𝕜 N) : (r • A).val = r • A.val := rfl

theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → HermSpace 𝕜 N) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Entrywise coordinate inclusion `HermSpace 𝕜 N →ₗ[ℝ] MatPi 𝕜 N`. -/
def toPi : HermSpace 𝕜 N →ₗ[ℝ] MatPi 𝕜 N where
  toFun A i j := A.val i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toPi_injective : Function.Injective (toPi (𝕜 := 𝕜) (N := N)) := fun _ _ h ↦
  ext (Matrix.ext fun i j ↦ congrFun (congrFun h i) j)

instance : NormedAddCommGroup (HermSpace 𝕜 N) :=
  NormedAddCommGroup.induced (HermSpace 𝕜 N) (MatPi 𝕜 N) toPi.toAddMonoidHom toPi_injective

instance : NormedSpace ℝ (HermSpace 𝕜 N) where
  norm_smul_le r A := by
    have h1 : ‖r • A‖ = ‖toPi (r • A)‖ := rfl
    have h2 : ‖A‖ = ‖toPi A‖ := rfl
    rw [h1, h2, map_smul]
    exact norm_smul_le r (toPi A)

instance : FiniteDimensional ℝ (HermSpace 𝕜 N) :=
  FiniteDimensional.of_injective toPi toPi_injective

/-- Continuous linear coordinate inclusion `HermSpace 𝕜 N →L[ℝ] MatPi 𝕜 N`. -/
def toPiCLM : HermSpace 𝕜 N →L[ℝ] MatPi 𝕜 N :=
  LinearMap.toContinuousLinearMap toPi

@[simp]
theorem toPiCLM_apply (A : HermSpace 𝕜 N) (i j : Fin N) : toPiCLM A i j = A.val i j := by
  unfold toPiCLM toPi; rfl

theorem toPiCLM_eq_matToPi (A : HermSpace 𝕜 N) : toPiCLM A = matToPi A.val := by
  ext i j; simp

theorem isInducing_toPi : Topology.IsInducing (toPi (𝕜 := 𝕜) (N := N)) := ⟨rfl⟩

theorem continuous_val : Continuous (fun P : HermSpace 𝕜 N ↦ P.val) :=
  continuous_matrix fun i j ↦ by
    have h : (fun P : HermSpace 𝕜 N ↦ P.val i j) = fun P ↦ toPiCLM P i j :=
      funext fun P ↦ (toPiCLM_apply P i j).symm
    rw [h]
    exact (continuous_apply j).comp ((continuous_apply i).comp toPiCLM.continuous)

end HermSpace

/-- Identity matrix in `HermSpace 𝕜 N` (`\label{def:br-ck-cone}`). -/
@[expose]
def hermOne : HermSpace 𝕜 N := ⟨1, Matrix.isHermitian_one⟩

@[simp]
theorem hermOne_val : (hermOne (𝕜 := 𝕜) (N := N)).val = 1 := rfl

theorem hermOne_mem_posDefCone : (hermOne : HermSpace 𝕜 N) ∈ posDefCone 𝕜 N :=
  Matrix.PosDef.one

theorem posDefCone_smul {P : HermSpace 𝕜 N} (hP : P ∈ posDefCone 𝕜 N) {c : ℝ} (hc : 0 < c) :
    c • P ∈ posDefCone 𝕜 N :=
  hP.smul hc

theorem isOpen_posDefCone : IsOpen (posDefCone 𝕜 N) := by
  have hcont : Continuous (fun P : HermSpace 𝕜 N ↦
      (⟨P.val, P.herm⟩ : selfAdjoint (Matrix (Fin N) (Fin N) 𝕜))) :=
    continuous_induced_rng.mpr HermSpace.continuous_val
  exact (Matrix.isOpen_setOfPred_posDef_selfAdjoint (n := Fin N) (𝕜 := 𝕜)).preimage hcont

theorem convex_posDefCone : Convex ℝ (posDefCone 𝕜 N) := by
  intro P hP Q hQ a b ha hb hab
  change (a • P.val + b • Q.val).PosDef
  exact TauCeti.convex_setOfPred_posDef hP hQ ha hb hab

/-- Continuous linear congruence action `P ↦ g P gᴴ` of `SL(N, 𝕜)` on `HermSpace 𝕜 N`
(`\label{def:br-ck-cone}`). -/
def hermAct (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    HermSpace 𝕜 N →L[ℝ] HermSpace 𝕜 N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun P ↦ ⟨g.1 * P.val * g.1ᴴ, isSelfAdjoint_conj g.1 P.herm⟩
      map_add' := fun _ _ ↦ HermSpace.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun _ _ ↦ HermSpace.ext (by simp) }

@[simp]
theorem hermAct_val (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) (P : HermSpace 𝕜 N) :
    (hermAct g P).val = g.1 * P.val * g.1ᴴ := by
  unfold hermAct; rfl

@[simp]
theorem hermAct_one (P : HermSpace 𝕜 N) :
    hermAct (1 : Matrix.SpecialLinearGroup (Fin N) 𝕜) P = P :=
  HermSpace.ext (by simp)

theorem hermAct_mul (g h : Matrix.SpecialLinearGroup (Fin N) 𝕜) (P : HermSpace 𝕜 N) :
    hermAct (g * h) P = hermAct g (hermAct h P) := HermSpace.ext <| by
  simp only [hermAct_val, Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

theorem hermAct_mem_posDefCone (g : Matrix.SpecialLinearGroup (Fin N) 𝕜)
    {P : HermSpace 𝕜 N} (hP : P ∈ posDefCone 𝕜 N) : hermAct g P ∈ posDefCone 𝕜 N :=
  sl_mul_posDef_conj_posDef g hP

theorem continuous_hermAct_uncurry :
    Continuous (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × HermSpace 𝕜 N ↦
      hermAct p.1 p.2) := by
  rw [HermSpace.isInducing_toPi.continuous_iff]
  have h1 : Continuous (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × HermSpace 𝕜 N ↦ p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × HermSpace 𝕜 N ↦ p.2.val) :=
    HermSpace.continuous_val.comp continuous_snd
  have hmat : Continuous (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × HermSpace 𝕜 N ↦
      p.1.1 * p.2.val * p.1.1ᴴ) := (h1.mul h2).mul h1.matrix_conjTranspose
  exact continuous_pi fun i ↦ continuous_pi fun j ↦ hmat.matrix_elem i j

/-- Orbit projection `g ↦ g gᴴ` from `SL(N, 𝕜)` into `posDefCone 𝕜 N`
(`\label{def:br-ck-cone}`). -/
def projCone (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) : HermSpace 𝕜 N :=
  hermAct g hermOne

theorem projCone_mem (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    projCone g ∈ posDefCone 𝕜 N := hermAct_mem_posDefCone g hermOne_mem_posDefCone

theorem projCone_mul (g h : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    projCone (g * h) = hermAct g (projCone h) := hermAct_mul g h hermOne

theorem continuous_projCone : Continuous (projCone (𝕜 := 𝕜) (N := N)) := by
  have hrew : (projCone (𝕜 := 𝕜) (N := N)) =
      (fun p : Matrix.SpecialLinearGroup (Fin N) 𝕜 × HermSpace 𝕜 N ↦ hermAct p.1 p.2) ∘
        fun g ↦ (g, hermOne) := funext fun _ ↦ rfl
  rw [hrew]
  exact continuous_hermAct_uncurry.comp (continuous_id.prodMk continuous_const)

private lemma posDef_re_det_pos {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef) :
    0 < RCLike.re P.det ∧ P.det = algebraMap ℝ 𝕜 (RCLike.re P.det) := by
  obtain ⟨r, hr, hdet⟩ := posDef_det_eq_algebraMap_pos hP
  have hre : RCLike.re P.det = r := by rw [hdet]; exact RCLike.ofReal_re r
  exact ⟨hre ▸ hr, hre ▸ hdet⟩

private lemma posDef_adjugate_eq_det_smul_inv {P : Matrix (Fin N) (Fin N) 𝕜} (hP : P.PosDef) :
    P.adjugate = (RCLike.re P.det) • P⁻¹ := by
  obtain ⟨_, hdet⟩ := posDef_re_det_pos hP
  have hunit : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have hmul : P.adjugate * P = (RCLike.re P.det) • (1 : Matrix (Fin N) (Fin N) 𝕜) := by
    rw [Matrix.adjugate_mul, hdet]
    ext i j; simp [Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
  have hinv := Matrix.mul_nonsing_inv P hunit
  calc P.adjugate = P.adjugate * (P * P⁻¹) := by rw [hinv, Matrix.mul_one]
    _ = (P.adjugate * P) * P⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = ((RCLike.re P.det) • (1 : Matrix (Fin N) (Fin N) 𝕜)) * P⁻¹ := by rw [hmul]
    _ = (RCLike.re P.det) • P⁻¹ := by rw [smul_mul_assoc, Matrix.one_mul]

private lemma posDef_trace_mul_gram_nonneg {A : Matrix (Fin N) (Fin N) 𝕜} (hA : A.PosDef)
    (B : Matrix (Fin N) (Fin N) 𝕜) :
    0 ≤ RCLike.re (A * (B * Bᴴ)).trace := by
  have htr : (A * (B * Bᴴ)).trace =
      ∑ j : Fin N, star (fun l ↦ B l j) ⬝ᵥ A *ᵥ (fun l ↦ B l j) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (A * B) Bᴴ]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [htr, map_sum]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  by_cases h0 : (fun l ↦ B l j) = 0
  · simp [h0]
  · exact (hA.re_dotProduct_pos h0).le

/-- Smoothness of matrix multiplication on `MatPi 𝕜 N × MatPi 𝕜 N`. -/
theorem contDiff_matMul :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : MatPi 𝕜 N × MatPi 𝕜 N ↦ matToPi (matOfPi p.1 * matOfPi p.2)) := by
  let B : MatPi 𝕜 N →L[ℝ] MatPi 𝕜 N →L[ℝ] MatPi 𝕜 N :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ LinearMap.toContinuousLinearMap
          { toFun := fun B ↦ matToPi (matOfPi A * matOfPi B)
            map_add' := fun B₁ B₂ ↦ by rw [matOfPi_add, Matrix.mul_add, matToPi_add]
            map_smul' := fun r B ↦ by rw [matOfPi_smul, Matrix.mul_smul, matToPi_smul]; rfl }
        map_add' := fun A₁ A₂ ↦ by
          ext B i j
          change (matOfPi (A₁ + A₂) * matOfPi B) i j =
            (matOfPi A₁ * matOfPi B) i j + (matOfPi A₂ * matOfPi B) i j
          rw [matOfPi_add, Matrix.add_mul, Matrix.add_apply]
        map_smul' := fun r A ↦ by
          ext B i j
          change (matOfPi (r • A) * matOfPi B) i j = r • (matOfPi A * matOfPi B) i j
          rw [matOfPi_smul, Matrix.smul_mul, Matrix.smul_apply] }
  exact B.isBoundedBilinearMap.contDiff

private lemma contDiff_det :
    ContDiff ℝ (⊤ : ℕ∞) (fun A : MatPi 𝕜 N ↦ (matOfPi A).det) := by
  have h_entry : ∀ i j : Fin N, ContDiff ℝ (⊤ : ℕ∞) (fun A : MatPi 𝕜 N ↦ A i j) := fun i j ↦
    (LinearMap.toContinuousLinearMap
      ({ toFun := fun A : MatPi 𝕜 N ↦ A i j
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : MatPi 𝕜 N →ₗ[ℝ] 𝕜)).contDiff
  have hdet_eq : (fun A : MatPi 𝕜 N ↦ (matOfPi A).det) =
      fun A ↦ ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin N, A (σ i) i :=
    funext fun A ↦ by rw [Matrix.det_apply]; simp [matOfPi_apply, Units.smul_def]
  rw [hdet_eq]
  refine ContDiff.sum fun σ _ ↦ ?_
  have hz : (fun A : MatPi 𝕜 N ↦ (Equiv.Perm.sign σ : ℤ) • ∏ i, A (σ i) i) =
      fun A ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ i, A (σ i) i := funext fun A ↦ by
    rw [zsmul_eq_mul, RCLike.real_smul_eq_coe_mul]; simp
  rw [hz]
  have hprod : ContDiff ℝ (⊤ : ℕ∞) (fun A : MatPi 𝕜 N ↦ ∏ i : Fin N, A (σ i) i) :=
    Finset.induction_on (s := (Finset.univ : Finset (Fin N)))
      (motive := fun s ↦ ContDiff ℝ (⊤ : ℕ∞) (fun A : MatPi 𝕜 N ↦ ∏ i ∈ s, A (σ i) i))
      (by simp [contDiff_const]) fun i s hi ih ↦ by
        simp_rw [Finset.prod_insert hi]; exact (h_entry (σ i) i).mul ih
  exact hprod.const_smul _

private lemma contDiff_adjugate :
    ContDiff ℝ (⊤ : ℕ∞) (fun A : MatPi 𝕜 N ↦ matToPi (matOfPi A).adjugate) := by
  have h_eq : (fun A : MatPi 𝕜 N ↦ matToPi (matOfPi A).adjugate) =
      fun A ↦ ∑ i : Fin N, ∑ j : Fin N,
        ((matOfPi A).updateRow j (Pi.single i (1 : 𝕜))).det •
          matToPi (Matrix.single i j (1 : 𝕜)) :=
    funext fun A ↦ by
      ext r c
      simp only [matToPi_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := congrFun (congrFun (Matrix.matrix_eq_sum_single (matOfPi A).adjugate) r) c
      rw [h1]
      simp only [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.adjugate_apply]
      by_cases hrc : i = r ∧ j = c
      · rcases hrc with ⟨rfl, rfl⟩; simp [Matrix.single]
      · simp [Matrix.single, hrc]
  rw [h_eq]
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
  have hupd : ContDiff ℝ (⊤ : ℕ∞)
      (fun A : MatPi 𝕜 N ↦ matToPi ((matOfPi A).updateRow j (Pi.single i (1 : 𝕜)))) := by
    let L : MatPi 𝕜 N →L[ℝ] MatPi 𝕜 N :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A ↦ matToPi ((matOfPi A).updateRow j 0)
          map_add' := fun A B ↦ by
            ext r c; by_cases hr : r = j
            · subst hr; simp [Matrix.updateRow_self]
            · simp [Matrix.updateRow_ne hr]
          map_smul' := fun s A ↦ by
            ext r c; by_cases hr : r = j
            · subst hr; simp [Matrix.updateRow_self]
            · simp [Matrix.updateRow_ne hr] }
    have hsplit : (fun A : MatPi 𝕜 N ↦
          matToPi ((matOfPi A).updateRow j (Pi.single i (1 : 𝕜)))) =
        fun A ↦ L A + matToPi ((0 : Matrix (Fin N) (Fin N) 𝕜).updateRow j (Pi.single i (1 : 𝕜))) :=
      funext fun A ↦ by
        ext r c; by_cases hr : r = j
        · subst hr; simp [L, Matrix.updateRow_self]
        · simp [L, Matrix.updateRow_ne hr]
    rw [hsplit]
    exact L.contDiff.add contDiff_const
  let sc : 𝕜 →L[ℝ] MatPi 𝕜 N :=
    LinearMap.toContinuousLinearMap
      { toFun := fun a : 𝕜 ↦ a • matToPi (Matrix.single i j (1 : 𝕜))
        map_add' := fun a b ↦ add_smul a b _
        map_smul' := fun r a ↦ by
          ext p q; simp [RCLike.real_smul_eq_coe_mul, mul_assoc] }
  have hdet_upd : ContDiff ℝ (⊤ : ℕ∞)
      (fun A : MatPi 𝕜 N ↦ ((matOfPi A).updateRow j (Pi.single i (1 : 𝕜))).det) := by
    have hrew : (fun A : MatPi 𝕜 N ↦ ((matOfPi A).updateRow j (Pi.single i (1 : 𝕜))).det) =
        fun A ↦ (matOfPi (matToPi ((matOfPi A).updateRow j (Pi.single i (1 : 𝕜))))).det :=
      funext fun A ↦ by rw [matOfPi_matToPi]
    rw [hrew]; exact contDiff_det.comp hupd
  exact sc.contDiff.comp hdet_upd

/-- Smooth adjugate-based distance auxiliary function on `HermSpace 𝕜 N × MatPi²`
(`\label{def:br-ck-kernel}`). -/
def coneDistAux (P : HermSpace 𝕜 N) (M : MatPi 𝕜 N × MatPi 𝕜 N) : ℝ :=
  (RCLike.re P.val.det) ^ ((1 : ℝ) / (N : ℝ) - 1) *
      RCLike.re (P.val.adjugate * (matOfPi M.1 * (matOfPi M.1)ᴴ)).trace +
    (RCLike.re P.val.det) ^ (-(1 : ℝ) / (N : ℝ)) *
      RCLike.re (P.val * ((matOfPi M.2)ᴴ * matOfPi M.2)).trace - 2 * (N : ℝ)

/-- Scale-invariant, `SL(N, 𝕜)`-equivariant adjugate distance `coneDist P y`
(`\label{def:br-ck-kernel}`). -/
def coneDist (P : HermSpace 𝕜 N) (y : Matrix.SpecialLinearGroup (Fin N) 𝕜) : ℝ :=
  coneDistAux P (matToPi y.1, matToPi y⁻¹.1)

private lemma contDiffOn_coneDistAux :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry (coneDistAux (𝕜 := 𝕜) (N := N)))
      (posDefCone 𝕜 N ×ˢ Set.univ) := by
  have hP : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : HermSpace 𝕜 N × (MatPi 𝕜 N × MatPi 𝕜 N) ↦ HermSpace.toPiCLM q.1)
      (posDefCone 𝕜 N ×ˢ Set.univ) :=
    ((HermSpace.toPiCLM (𝕜 := 𝕜) (N := N)).contDiff.comp contDiff_fst).contDiffOn
  have hM1 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : HermSpace 𝕜 N × (MatPi 𝕜 N × MatPi 𝕜 N) ↦ q.2.1)
      (posDefCone 𝕜 N ×ˢ Set.univ) := (contDiff_fst.comp contDiff_snd).contDiffOn
  have hM2 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : HermSpace 𝕜 N × (MatPi 𝕜 N × MatPi 𝕜 N) ↦ q.2.2)
      (posDefCone 𝕜 N ×ˢ Set.univ) := (contDiff_snd.comp contDiff_snd).contDiffOn
  have hdet : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : HermSpace 𝕜 N × (MatPi 𝕜 N × MatPi 𝕜 N) ↦ RCLike.re q.1.val.det)
      (posDefCone 𝕜 N ×ˢ Set.univ) := by
    have hrew : (fun q : HermSpace 𝕜 N × (MatPi 𝕜 N × MatPi 𝕜 N) ↦ RCLike.re q.1.val.det) =
        fun q ↦ RCLike.re (matOfPi (HermSpace.toPiCLM q.1)).det := funext fun q ↦ by
      rw [HermSpace.toPiCLM_eq_matToPi, matOfPi_matToPi]
    rw [hrew]
    exact ((RCLike.reCLM (K := 𝕜)).contDiff.comp contDiff_det).comp_contDiffOn hP
  have hdet_ne : ∀ q : HermSpace 𝕜 N × (MatPi 𝕜 N × MatPi 𝕜 N),
      q ∈ posDefCone 𝕜 N ×ˢ (Set.univ : Set _) → RCLike.re q.1.val.det ≠ 0 :=
    fun q hq ↦ (posDef_re_det_pos hq.1).1.ne'
  have hpow1 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : HermSpace 𝕜 N × (MatPi 𝕜 N × MatPi 𝕜 N) ↦
        (RCLike.re q.1.val.det) ^ ((1 : ℝ) / (N : ℝ) - 1)) (posDefCone 𝕜 N ×ˢ Set.univ) :=
    hdet.rpow_const_of_ne hdet_ne
  have hpow2 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : HermSpace 𝕜 N × (MatPi 𝕜 N × MatPi 𝕜 N) ↦
        (RCLike.re q.1.val.det) ^ (-(1 : ℝ) / (N : ℝ))) (posDefCone 𝕜 N ×ˢ Set.univ) :=
    hdet.rpow_const_of_ne hdet_ne
  let hconjL : MatPi 𝕜 N →L[ℝ] MatPi 𝕜 N :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ matToPi (matOfPi A)ᴴ
        map_add' := fun A B ↦ by rw [matOfPi_add, Matrix.conjTranspose_add, matToPi_add]
        map_smul' := fun r A ↦ by
          ext i j; simp [RCLike.real_smul_eq_coe_mul] }
  let htrL : MatPi 𝕜 N →L[ℝ] ℝ :=
    (RCLike.reCLM (K := 𝕜)).comp (LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ (matOfPi A).trace
        map_add' := fun A B ↦ by rw [matOfPi_add, Matrix.trace_add]
        map_smul' := fun r A ↦ by rw [matOfPi_smul, Matrix.trace_smul]; rfl })
  have ht1 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : HermSpace 𝕜 N × (MatPi 𝕜 N × MatPi 𝕜 N) ↦
        RCLike.re (q.1.val.adjugate * (matOfPi q.2.1 * (matOfPi q.2.1)ᴴ)).trace)
      (posDefCone 𝕜 N ×ˢ Set.univ) := by
    have hrew : (fun q : HermSpace 𝕜 N × (MatPi 𝕜 N × MatPi 𝕜 N) ↦
          RCLike.re (q.1.val.adjugate * (matOfPi q.2.1 * (matOfPi q.2.1)ᴴ)).trace) =
        fun q ↦ htrL (matToPi (matOfPi (matToPi (matOfPi (HermSpace.toPiCLM q.1)).adjugate) *
          matOfPi (matToPi (matOfPi q.2.1 * matOfPi (hconjL q.2.1))))) := funext fun q ↦ by
      simp [htrL, hconjL, HermSpace.toPiCLM_eq_matToPi]
    rw [hrew]
    exact htrL.contDiff.comp_contDiffOn
      (contDiff_matMul.comp_contDiffOn
        ((contDiff_adjugate.comp_contDiffOn hP).prodMk
          (contDiff_matMul.comp_contDiffOn (hM1.prodMk (hconjL.contDiff.comp_contDiffOn hM1)))))
  have ht2 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q : HermSpace 𝕜 N × (MatPi 𝕜 N × MatPi 𝕜 N) ↦
        RCLike.re (q.1.val * ((matOfPi q.2.2)ᴴ * matOfPi q.2.2)).trace)
      (posDefCone 𝕜 N ×ˢ Set.univ) := by
    have hrew : (fun q : HermSpace 𝕜 N × (MatPi 𝕜 N × MatPi 𝕜 N) ↦
          RCLike.re (q.1.val * ((matOfPi q.2.2)ᴴ * matOfPi q.2.2)).trace) =
        fun q ↦ htrL (matToPi (matOfPi (HermSpace.toPiCLM q.1) *
          matOfPi (matToPi (matOfPi (hconjL q.2.2) * matOfPi q.2.2)))) := funext fun q ↦ by
      simp [htrL, hconjL, HermSpace.toPiCLM_eq_matToPi]
    rw [hrew]
    exact htrL.contDiff.comp_contDiffOn
      (contDiff_matMul.comp_contDiffOn
        (hP.prodMk
          (contDiff_matMul.comp_contDiffOn ((hconjL.contDiff.comp_contDiffOn hM2).prodMk hM2))))
  exact ((hpow1.mul ht1).add (hpow2.mul ht2)).sub contDiffOn_const

theorem coneDist_smul (hN : 1 ≤ N) {P : HermSpace 𝕜 N} (hP : P ∈ posDefCone 𝕜 N)
    {c : ℝ} (hc : 0 < c) (y : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    coneDist (c • P) y = coneDist P y := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hd, hdet⟩ := posDef_re_det_pos hP
  have hdet_c : RCLike.re (c • P.val).det = c ^ N * RCLike.re P.val.det := by
    have hsm : c • P.val = algebraMap ℝ 𝕜 c • P.val := by ext i j; simp [Algebra.smul_def]
    rw [hsm, Matrix.det_smul, Fintype.card_fin, hdet, ← map_pow, ← map_mul]
    simp only [RCLike.algebraMap_eq_ofReal, RCLike.ofReal_re]
  have hadj_c : (c • P.val).adjugate = (c ^ ((N : ℝ) - 1)) • P.val.adjugate := by
    rw [posDef_adjugate_eq_det_smul_inv (hP.smul hc), posDef_adjugate_eq_det_smul_inv hP,
      posDef_smul_inv_eq hP hc, hdet_c, smul_smul, smul_smul]
    congr 1
    rw [← Real.rpow_natCast c N, Real.rpow_sub hc, Real.rpow_one]
    field_simp [hc.ne']
  unfold coneDist coneDistAux
  simp only [matOfPi_matToPi]
  rw [HermSpace.val_smul, hdet_c, hadj_c, smul_mul_assoc, Matrix.trace_smul,
    RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul (K := 𝕜), smul_mul_assoc, Matrix.trace_smul,
    RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul (K := 𝕜),
    Real.mul_rpow (pow_nonneg hc.le N) hd.le, Real.mul_rpow (pow_nonneg hc.le N) hd.le,
    ← Real.rpow_natCast c N, ← Real.rpow_mul hc.le, ← Real.rpow_mul hc.le]
  have he1 : (N : ℝ) * ((1 : ℝ) / (N : ℝ) - 1) + ((N : ℝ) - 1) = 0 := by field_simp [hNne]; ring
  have he2 : (N : ℝ) * (-(1 : ℝ) / (N : ℝ)) + 1 = 0 := by field_simp [hNne]; ring
  have hc1 : c ^ ((N : ℝ) * ((1 : ℝ) / (N : ℝ) - 1)) * c ^ ((N : ℝ) - 1) = 1 := by
    rw [← Real.rpow_add hc, he1, Real.rpow_zero]
  have hc2 : c ^ ((N : ℝ) * (-(1 : ℝ) / (N : ℝ))) * c = 1 := by
    conv_lhs => rhs; rw [← Real.rpow_one c]
    rw [← Real.rpow_add hc, he2, Real.rpow_zero]
  calc c ^ ((N : ℝ) * ((1 : ℝ) / (N : ℝ) - 1)) * (RCLike.re P.val.det) ^ ((1 : ℝ) / (N : ℝ) - 1) *
        (c ^ ((N : ℝ) - 1) * RCLike.re (P.val.adjugate * (y.1 * y.1ᴴ)).trace) +
      c ^ ((N : ℝ) * (-(1 : ℝ) / (N : ℝ))) * (RCLike.re P.val.det) ^ (-(1 : ℝ) / (N : ℝ)) *
        (c * RCLike.re (P.val * (y⁻¹.1ᴴ * y⁻¹.1)).trace) - 2 * (N : ℝ)
      = (c ^ ((N : ℝ) * ((1 : ℝ) / (N : ℝ) - 1)) * c ^ ((N : ℝ) - 1)) *
          ((RCLike.re P.val.det) ^ ((1 : ℝ) / (N : ℝ) - 1) *
            RCLike.re (P.val.adjugate * (y.1 * y.1ᴴ)).trace) +
        (c ^ ((N : ℝ) * (-(1 : ℝ) / (N : ℝ))) * c) *
          ((RCLike.re P.val.det) ^ (-(1 : ℝ) / (N : ℝ)) *
            RCLike.re (P.val * (y⁻¹.1ᴴ * y⁻¹.1)).trace) - 2 * (N : ℝ) := by ring
    _ = _ := by rw [hc1, hc2, one_mul, one_mul]

theorem coneDist_act (g : Matrix.SpecialLinearGroup (Fin N) 𝕜)
    {P : HermSpace 𝕜 N} (hP : P ∈ posDefCone 𝕜 N)
    (y : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    coneDist (hermAct g P) (g * y) = coneDist P y := by
  have hdet_g : (g.1 * P.val * g.1ᴴ).det = P.val.det := by
    simp only [Matrix.det_mul, Matrix.det_conjTranspose, g.2, one_mul, star_one, mul_one]
  have hgg2 : g⁻¹.1 * g.1 = 1 := by change (g⁻¹ * g).1 = 1; rw [inv_mul_cancel]; rfl
  have hggH : g.1ᴴ * g⁻¹.1ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hgg2, Matrix.conjTranspose_one]
  have hadj_g : (g.1 * P.val * g.1ᴴ).adjugate = g⁻¹.1ᴴ * P.val.adjugate * g⁻¹.1 := by
    rw [posDef_adjugate_eq_det_smul_inv (sl_mul_posDef_conj_posDef g hP),
      posDef_adjugate_eq_det_smul_inv hP, hdet_g, sl_conj_inv_eq g hP,
      Matrix.conjTranspose_conjTranspose]
    simp
  have ht1 : ((g.1 * P.val * g.1ᴴ).adjugate * ((g * y).1 * (g * y).1ᴴ)).trace =
      (P.val.adjugate * (y.1 * y.1ᴴ)).trace := by
    rw [hadj_g, Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul]
    have hmul : g⁻¹.1ᴴ * P.val.adjugate * g⁻¹.1 * (g.1 * y.1 * (y.1ᴴ * g.1ᴴ)) =
        g⁻¹.1ᴴ * (P.val.adjugate * (y.1 * y.1ᴴ)) * g.1ᴴ := by
      calc g⁻¹.1ᴴ * P.val.adjugate * g⁻¹.1 * (g.1 * y.1 * (y.1ᴴ * g.1ᴴ))
          = g⁻¹.1ᴴ * P.val.adjugate * (g⁻¹.1 * g.1) * (y.1 * y.1ᴴ) * g.1ᴴ := by
              simp only [Matrix.mul_assoc]
        _ = g⁻¹.1ᴴ * (P.val.adjugate * (y.1 * y.1ᴴ)) * g.1ᴴ := by
              rw [hgg2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_comm (g⁻¹.1ᴴ * _) g.1ᴴ, ← Matrix.mul_assoc, hggH, Matrix.one_mul]
  have ht2 : (g.1 * P.val * g.1ᴴ * ((g * y)⁻¹.1ᴴ * (g * y)⁻¹.1)).trace =
      (P.val * (y⁻¹.1ᴴ * y⁻¹.1)).trace := by
    rw [mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul]
    have hmul : g.1 * P.val * g.1ᴴ * (g⁻¹.1ᴴ * y⁻¹.1ᴴ * (y⁻¹.1 * g⁻¹.1)) =
        g.1 * (P.val * (y⁻¹.1ᴴ * y⁻¹.1)) * g⁻¹.1 := by
      calc g.1 * P.val * g.1ᴴ * (g⁻¹.1ᴴ * y⁻¹.1ᴴ * (y⁻¹.1 * g⁻¹.1))
          = g.1 * P.val * (g.1ᴴ * g⁻¹.1ᴴ) * (y⁻¹.1ᴴ * y⁻¹.1) * g⁻¹.1 := by
              simp only [Matrix.mul_assoc]
        _ = g.1 * (P.val * (y⁻¹.1ᴴ * y⁻¹.1)) * g⁻¹.1 := by
              rw [hggH, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_comm (g.1 * _) g⁻¹.1, ← Matrix.mul_assoc, hgg2, Matrix.one_mul]
  unfold coneDist coneDistAux; simp only [matOfPi_matToPi, hermAct_val, hdet_g, ht1, ht2]

theorem coneDist_one : coneDist (hermOne : HermSpace 𝕜 N) 1 = 0 := by
  unfold coneDist coneDistAux hermOne
  simp only [matOfPi_matToPi, Matrix.det_one, RCLike.one_re, Real.one_rpow, one_mul,
    Matrix.adjugate_one, Matrix.SpecialLinearGroup.coe_one, Matrix.conjTranspose_one, inv_one,
    Matrix.trace_one, Fintype.card_fin, RCLike.natCast_re]
  ring

theorem coneDist_compact_support (hN : 1 ≤ N) {K : Set (HermSpace 𝕜 N)}
    (hK : IsCompact K) (hKsub : K ⊆ posDefCone 𝕜 N) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ P ∈ K, ∀ y : Matrix.SpecialLinearGroup (Fin N) 𝕜,
      coneDist P y < 1 → ∀ i j : Fin N, ‖y.1 i j‖ ≤ R := by
  by_cases hKne : K.Nonempty
  · let M (P : HermSpace 𝕜 N) : Matrix (Fin N) (Fin N) 𝕜 :=
      ((RCLike.re P.val.det) ^ ((1 : ℝ) / (N : ℝ) - 1)) • P.val.adjugate
    have hM_pos : ∀ P ∈ K, (M P).PosDef := fun P hPK ↦ by
      have hP : P.val.PosDef := hKsub hPK
      obtain ⟨hd, _⟩ := posDef_re_det_pos hP
      have heq : M P = ((RCLike.re P.val.det) ^ ((1 : ℝ) / (N : ℝ))) • P.val⁻¹ := by
        dsimp only [M]; rw [posDef_adjugate_eq_det_smul_inv hP, smul_smul]
        congr 1; conv_lhs => rhs; rw [← Real.rpow_one (RCLike.re P.val.det)]
        rw [← Real.rpow_add hd]; ring_nf
      rw [heq]; exact hP.inv.smul (Real.rpow_pos_of_pos hd _)
    let f : HermSpace 𝕜 N × (Fin N → 𝕜) → ℝ :=
      fun p ↦ RCLike.re (star p.2 ⬝ᵥ (M p.1) *ᵥ p.2)
    have hf_cont : ContinuousOn f (K ×ˢ Metric.sphere (0 : Fin N → 𝕜) 1) := by
      have hdet_c : ContinuousOn (fun p : HermSpace 𝕜 N × (Fin N → 𝕜) ↦ RCLike.re p.1.val.det)
          (K ×ˢ Metric.sphere 0 1) := by
        have hrew : (fun p : HermSpace 𝕜 N × (Fin N → 𝕜) ↦ RCLike.re p.1.val.det) =
            fun p ↦ RCLike.re (matOfPi (HermSpace.toPiCLM p.1)).det := funext fun p ↦ by
          rw [HermSpace.toPiCLM_eq_matToPi, matOfPi_matToPi]
        rw [hrew]
        exact ((RCLike.reCLM (K := 𝕜)).continuous.comp (contDiff_det.continuous.comp
          (HermSpace.toPiCLM.continuous.comp continuous_fst))).continuousOn
      have hpow_c : ContinuousOn (fun p : HermSpace 𝕜 N × (Fin N → 𝕜) ↦
            (RCLike.re p.1.val.det) ^ ((1 : ℝ) / (N : ℝ) - 1)) (K ×ˢ Metric.sphere 0 1) :=
        hdet_c.rpow_const fun p hp ↦ Or.inl (posDef_re_det_pos (hKsub hp.1)).1.ne'
      have hadj_c : ContinuousOn (fun p : HermSpace 𝕜 N × (Fin N → 𝕜) ↦
            matToPi p.1.val.adjugate) (K ×ˢ Metric.sphere 0 1) := by
        have hrew : (fun p : HermSpace 𝕜 N × (Fin N → 𝕜) ↦ matToPi p.1.val.adjugate) =
            fun p ↦ matToPi (matOfPi (HermSpace.toPiCLM p.1)).adjugate := funext fun p ↦ by
          rw [HermSpace.toPiCLM_eq_matToPi, matOfPi_matToPi]
        rw [hrew]
        exact (contDiff_adjugate.continuous.comp
          (HermSpace.toPiCLM.continuous.comp continuous_fst)).continuousOn
      have hM_c : ContinuousOn (fun p : HermSpace 𝕜 N × (Fin N → 𝕜) ↦ matToPi (M p.1))
          (K ×ˢ Metric.sphere 0 1) := hpow_c.smul hadj_c
      have hv_c : ContinuousOn (fun p : HermSpace 𝕜 N × (Fin N → 𝕜) ↦ p.2)
          (K ×ˢ Metric.sphere 0 1) := continuous_snd.continuousOn
      have hdot : ContinuousOn (fun p : HermSpace 𝕜 N × (Fin N → 𝕜) ↦
            star p.2 ⬝ᵥ (M p.1) *ᵥ p.2) (K ×ˢ Metric.sphere 0 1) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        have hterm : ∀ i : Fin N, ContinuousOn (fun p : HermSpace 𝕜 N × (Fin N → 𝕜) ↦
              star (p.2 i) * ∑ j : Fin N, M p.1 i j * p.2 j) (K ×ˢ Metric.sphere 0 1) := fun i ↦
          (continuous_star.comp_continuousOn
            ((continuous_apply i).comp_continuousOn hv_c)).mul <|
            Finset.induction_on (s := (Finset.univ : Finset (Fin N)))
              (motive := fun s ↦ ContinuousOn (fun p : HermSpace 𝕜 N × (Fin N → 𝕜) ↦
                ∑ j ∈ s, M p.1 i j * p.2 j) (K ×ˢ Metric.sphere 0 1))
              (by simp [continuousOn_const]) fun j s hj ih ↦ by
                simp_rw [Finset.sum_insert hj]
                exact (((continuous_apply j).comp_continuousOn
                  ((continuous_apply i).comp_continuousOn hM_c)).mul
                  ((continuous_apply j).comp_continuousOn hv_c)).add ih
        exact Finset.induction_on (s := (Finset.univ : Finset (Fin N)))
          (motive := fun s ↦ ContinuousOn (fun p : HermSpace 𝕜 N × (Fin N → 𝕜) ↦
            ∑ i ∈ s, star (p.2 i) * ∑ j : Fin N, M p.1 i j * p.2 j) (K ×ˢ Metric.sphere 0 1))
          (by simp [continuousOn_const]) fun i s hi ih ↦ by
            simp_rw [Finset.sum_insert hi]; exact (hterm i).add ih
      exact (RCLike.reCLM (K := 𝕜)).continuous.comp_continuousOn hdot
    have hsne : (Metric.sphere (0 : Fin N → 𝕜) 1).Nonempty := by
      refine ⟨Pi.single ⟨0, by omega⟩ (1 : 𝕜), ?_⟩
      rw [mem_sphere_zero_iff_norm, Pi.norm_single, norm_one]
    obtain ⟨p₀, hp₀, hmin⟩ := (hK.prod (isCompact_sphere 0 1)).exists_isMinOn
      (hKne.prod hsne) hf_cont
    let δ : ℝ := f p₀
    have hδ_pos : 0 < δ := (hM_pos p₀.1 hp₀.1).re_dotProduct_pos
      (ne_zero_of_mem_sphere one_ne_zero ⟨p₀.2, hp₀.2⟩)
    refine ⟨Real.sqrt ((1 + 2 * (N : ℝ)) / δ), Real.sqrt_nonneg _, fun P hPK y hlt i j ↦ ?_⟩
    have hterm2_nn : 0 ≤ (RCLike.re P.val.det) ^ (-(1 : ℝ) / (N : ℝ)) *
        RCLike.re (P.val * (y⁻¹.1ᴴ * y⁻¹.1)).trace := by
      have h1 := posDef_trace_mul_gram_nonneg (hKsub hPK) y⁻¹.1ᴴ
      rw [Matrix.conjTranspose_conjTranspose] at h1
      exact mul_nonneg (Real.rpow_nonneg (posDef_re_det_pos (hKsub hPK)).1.le _) h1
    have hM_tr : (RCLike.re P.val.det) ^ ((1 : ℝ) / (N : ℝ) - 1) *
          RCLike.re (P.val.adjugate * (y.1 * y.1ᴴ)).trace =
        ∑ r : Fin N, RCLike.re (star (fun l ↦ y.1 l r) ⬝ᵥ M P *ᵥ (fun l ↦ y.1 l r)) := by
      have h1 : (M P * (y.1 * y.1ᴴ)).trace =
          ∑ r : Fin N, star (fun l ↦ y.1 l r) ⬝ᵥ M P *ᵥ (fun l ↦ y.1 l r) := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (M P * y.1) y.1ᴴ]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          dotProduct, Matrix.mulVec, Pi.star_apply]
      have h2 : (RCLike.re P.val.det) ^ ((1 : ℝ) / (N : ℝ) - 1) *
            RCLike.re (P.val.adjugate * (y.1 * y.1ᴴ)).trace =
          RCLike.re (M P * (y.1 * y.1ᴴ)).trace := by
        dsimp only [M]; rw [smul_mul_assoc, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul,
          RCLike.re_ofReal_mul (K := 𝕜)]
      rw [h2, h1, map_sum]
    have hsum_le : ∑ r : Fin N, RCLike.re (star (fun l ↦ y.1 l r) ⬝ᵥ M P *ᵥ (fun l ↦ y.1 l r)) ≤
        1 + 2 * (N : ℝ) := by
      have hd_lt : coneDist P y < 1 := hlt
      unfold coneDist coneDistAux at hd_lt
      simp only [matOfPi_matToPi] at hd_lt
      linarith [hM_tr, hterm2_nn]
    let v : Fin N → 𝕜 := fun l ↦ y.1 l j
    have hv_le : RCLike.re (star v ⬝ᵥ M P *ᵥ v) ≤ 1 + 2 * (N : ℝ) := by
      refine le_trans (Finset.single_le_sum (f := fun r ↦
        RCLike.re (star (fun l ↦ y.1 l r) ⬝ᵥ M P *ᵥ (fun l ↦ y.1 l r))) (fun r _ ↦ ?_)
        (Finset.mem_univ j)) hsum_le
      by_cases h0 : (fun l ↦ y.1 l r) = 0
      · simp [h0]
      · exact ((hM_pos P hPK).re_dotProduct_pos h0).le
    have hlow : δ * ‖v‖ ^ 2 ≤ RCLike.re (star v ⬝ᵥ M P *ᵥ v) := by
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        let u : Fin N → 𝕜 := ‖v‖⁻¹ • v
        have hu_mem : u ∈ Metric.sphere (0 : Fin N → 𝕜) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos hn_pos, inv_mul_cancel₀ hn_pos.ne']
        have hmin_u : δ ≤ f (P, u) := hmin ⟨hPK, hu_mem⟩
        have hf_u : f (P, u) = (‖v‖ ^ 2)⁻¹ * RCLike.re (star v ⬝ᵥ M P *ᵥ v) := by
          dsimp only [f, u]
          simp only [star_smul, star_trivial, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
            RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul (K := 𝕜)]
          field_simp [hn_pos.ne']
        rw [hf_u] at hmin_u
        have hmul := mul_le_mul_of_nonneg_right hmin_u (sq_nonneg ‖v‖)
        rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 hn_pos.ne'), one_mul] at hmul
        exact hmul
    have hnorm_sq : ‖y.1 i j‖ ^ 2 ≤ (1 + 2 * (N : ℝ)) / δ := by
      have hi_le : ‖y.1 i j‖ ≤ ‖v‖ := norm_le_pi_norm v i
      have hsq : ‖y.1 i j‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hi_le 2
      rw [le_div_iff₀ hδ_pos]; nlinarith [hlow, hv_le]
    exact le_of_sq_le_sq
      (by rw [Real.sq_sqrt (by positivity)]; exact hnorm_sq) (Real.sqrt_nonneg _)
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨0, le_rfl, fun P hP ↦ absurd (hKne ▸ hP) (Set.notMem_empty P)⟩

/-- Unnormalized smooth adjugate bump `coneBump P y` (`\label{def:br-ck-kernel}`). -/
def coneBump (P : HermSpace 𝕜 N) (y : Matrix.SpecialLinearGroup (Fin N) 𝕜) : ℝ :=
  Real.smoothTransition (2 - 2 * coneDist P y)

/-- Unnormalized smooth adjugate bump on `HermSpace 𝕜 N × MatPi²`
(`\label{def:br-ck-kernel}`). -/
def coneBumpAux (P : HermSpace 𝕜 N) (M : MatPi 𝕜 N × MatPi 𝕜 N) : ℝ :=
  Real.smoothTransition (2 - 2 * coneDistAux P M)

theorem coneBump_eq_aux (P : HermSpace 𝕜 N) (y : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    coneBump P y = coneBumpAux P (matToPi y.1, matToPi y⁻¹.1) := by
  unfold coneBump coneBumpAux coneDist; rfl

theorem contDiffOn_coneBumpAux :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (Function.uncurry (coneBumpAux (𝕜 := 𝕜) (N := N)))
      (posDefCone 𝕜 N ×ˢ Set.univ) :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp_contDiffOn
    (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_coneDistAux))

theorem coneBump_nonneg (P : HermSpace 𝕜 N) (y : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    0 ≤ coneBump P y := Real.smoothTransition.nonneg _

theorem coneBump_smul (hN : 1 ≤ N) {P : HermSpace 𝕜 N} (hP : P ∈ posDefCone 𝕜 N)
    {c : ℝ} (hc : 0 < c) (y : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    coneBump (c • P) y = coneBump P y := by
  unfold coneBump; rw [coneDist_smul hN hP hc y]

theorem coneBump_act (g : Matrix.SpecialLinearGroup (Fin N) 𝕜)
    {P : HermSpace 𝕜 N} (hP : P ∈ posDefCone 𝕜 N)
    (y : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    coneBump (hermAct g P) (g * y) = coneBump P y := by
  unfold coneBump; rw [coneDist_act g hP y]

theorem coneBump_eq_zero_of_ge_one {P : HermSpace 𝕜 N} {y : Matrix.SpecialLinearGroup (Fin N) 𝕜}
    (hge : 1 ≤ coneDist P y) : coneBump P y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem coneBump_compact_support (hN : 1 ≤ N) {K : Set (HermSpace 𝕜 N)}
    (hK : IsCompact K) (hKsub : K ⊆ posDefCone 𝕜 N) :
    ∃ C : Set (Matrix.SpecialLinearGroup (Fin N) 𝕜), IsCompact C ∧
      ∀ P ∈ K, ∀ y, y ∉ C → coneBump P y = 0 := by
  obtain ⟨R, _, hR⟩ := coneDist_compact_support hN hK hKsub
  refine ⟨{ y : Matrix.SpecialLinearGroup (Fin N) 𝕜 | ∀ i j, ‖y.1 i j‖ ≤ R },
    compact_slBox 𝕜 N R, fun P hP y hy ↦ ?_⟩
  by_contra hne
  have hlt : coneDist P y < 1 := by
    by_contra hge; exact hne (coneBump_eq_zero_of_ge_one (le_of_not_gt hge))
  exact hy (hR P hP y hlt)

/-- Continuity of `SL(N, 𝕜) → MatPi 𝕜 N`. -/
theorem continuous_sl_val :
    Continuous (fun y : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ matToPi y.1) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_subtype_val (p := fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ A.det = 1)).matrix_elem i j

/-- Continuity of `y ↦ matToPi y⁻¹.1`. -/
theorem continuous_sl_inv_val :
    Continuous (fun y : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ matToPi y⁻¹.1) :=
  continuous_sl_val.comp (continuous_inv (G := Matrix.SpecialLinearGroup (Fin N) 𝕜))

theorem coneBump_integral_pos (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure] :
    0 < ∫ y : Matrix.SpecialLinearGroup (Fin N) 𝕜, coneBump (hermOne : HermSpace 𝕜 N) y ∂μ := by
  have hcont : Continuous (fun y : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      coneBump (hermOne : HermSpace 𝕜 N) y) := by
    have hrew : (fun y : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          coneBump (hermOne : HermSpace 𝕜 N) y) =
        Function.uncurry (coneBumpAux (𝕜 := 𝕜) (N := N)) ∘
          fun y : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
            ((hermOne : HermSpace 𝕜 N), (matToPi y.1, matToPi y⁻¹.1)) :=
      funext fun y ↦ coneBump_eq_aux hermOne y
    have hemb : Continuous (fun y : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        ((hermOne : HermSpace 𝕜 N), (matToPi y.1, matToPi y⁻¹.1))) :=
      continuous_const.prodMk (continuous_sl_val.prodMk continuous_sl_inv_val)
    rw [hrew]
    exact (contDiffOn_coneBumpAux (𝕜 := 𝕜) (N := N)).continuousOn.comp_continuous hemb fun _ ↦
      ⟨hermOne_mem_posDefCone, Set.mem_univ _⟩
  obtain ⟨C, hC, hC0⟩ := coneBump_compact_support hN
    (isCompact_singleton (x := (hermOne : HermSpace 𝕜 N)))
    (Set.singleton_subset_iff.mpr hermOne_mem_posDefCone)
  have hsupp : HasCompactSupport (fun y : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      coneBump (hermOne : HermSpace 𝕜 N) y) :=
    HasCompactSupport.of_support_subset_isCompact hC fun y hy ↦ by
      by_contra hnot; exact hy (hC0 hermOne rfl y hnot)
  have hne : coneBump (hermOne : HermSpace 𝕜 N) 1 ≠ 0 := by
    unfold coneBump; rw [coneDist_one, mul_zero, sub_zero,
      Real.smoothTransition.one_of_one_le (by norm_num)]; norm_num
  exact hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hsupp (coneBump_nonneg _) hne

/-- Normalized smooth scale-invariant `SL(N, 𝕜)`-equivariant probability kernel on `posDefCone 𝕜 N`
(`\label{def:br-ck-kernel}`). -/
def coneKernel [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (P : HermSpace 𝕜 N) (y : Matrix.SpecialLinearGroup (Fin N) 𝕜) : ℝ :=
  (∫ z : Matrix.SpecialLinearGroup (Fin N) 𝕜, coneBump (hermOne : HermSpace 𝕜 N) z ∂μ)⁻¹ *
    coneBump P y

theorem coneKernel_eq_aux [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (P : HermSpace 𝕜 N) (y : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    coneKernel μ P y =
      (∫ z : Matrix.SpecialLinearGroup (Fin N) 𝕜, coneBump (hermOne : HermSpace 𝕜 N) z ∂μ)⁻¹ *
        coneBumpAux P (matToPi y.1, matToPi y⁻¹.1) := by
  unfold coneKernel; rw [coneBump_eq_aux]

theorem coneKernel_eq_mul_coneBump [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (P : HermSpace 𝕜 N) (y : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    coneKernel μ P y =
      (∫ z : Matrix.SpecialLinearGroup (Fin N) 𝕜, coneBump (hermOne : HermSpace 𝕜 N) z ∂μ)⁻¹ *
        coneBump P y := by
  unfold coneKernel; rfl

theorem coneKernel_smul (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    {P : HermSpace 𝕜 N} (hP : P ∈ posDefCone 𝕜 N) {c : ℝ} (hc : 0 < c)
    (y : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    coneKernel μ (c • P) y = coneKernel μ P y := by
  unfold coneKernel; rw [coneBump_smul hN hP hc y]

theorem coneKernel_act [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜)
    {P : HermSpace 𝕜 N} (hP : P ∈ posDefCone 𝕜 N)
    (y : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    coneKernel μ (hermAct g P) (g * y) = coneKernel μ P y := by
  unfold coneKernel; rw [coneBump_act g hP y]

theorem coneKernel_cont_cpt (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    {P : HermSpace 𝕜 N} (hP : P ∈ posDefCone 𝕜 N) :
    Continuous (fun y : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ coneKernel μ P y) ∧
    HasCompactSupport (fun y : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ coneKernel μ P y) := by
  have hc : Continuous (fun y : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ coneKernel μ P y) := by
    have hrew : (fun y : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ coneKernel μ P y) =
        fun y ↦ (∫ z : Matrix.SpecialLinearGroup (Fin N) 𝕜,
            coneBump (hermOne : HermSpace 𝕜 N) z ∂μ)⁻¹ *
          Function.uncurry (coneBumpAux (𝕜 := 𝕜) (N := N))
            (P, (matToPi y.1, matToPi y⁻¹.1)) :=
      funext fun y ↦ by unfold coneKernel; rw [Function.uncurry_apply_pair, coneBump_eq_aux]
    have hemb : Continuous (fun y : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        (P, (matToPi y.1, matToPi y⁻¹.1))) :=
      continuous_const.prodMk (continuous_sl_val.prodMk continuous_sl_inv_val)
    rw [hrew]
    exact continuous_const.mul
      ((contDiffOn_coneBumpAux (𝕜 := 𝕜) (N := N)).continuousOn.comp_continuous hemb
        fun _ ↦ ⟨hP, Set.mem_univ _⟩)
  obtain ⟨C, hC, hC0⟩ := coneBump_compact_support hN (isCompact_singleton (x := P))
    (Set.singleton_subset_iff.mpr hP)
  refine ⟨hc, HasCompactSupport.of_support_subset_isCompact hC fun y hy ↦ ?_⟩
  by_contra hnot; exact hy (by unfold coneKernel; dsimp only; rw [hC0 P rfl y hnot, mul_zero])

theorem integral_coneKernel (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {P : HermSpace 𝕜 N} (hP : P ∈ posDefCone 𝕜 N) :
    ∫ y : Matrix.SpecialLinearGroup (Fin N) 𝕜, coneKernel μ P y ∂μ = 1 := by
  obtain ⟨c, hc, g, hg⟩ := posDef_scale_factor hN hP
  have hPeq : P = c • hermAct g hermOne := HermSpace.ext (by
    rw [HermSpace.val_smul, hermAct_val]; exact hg.symm)
  unfold coneKernel; rw [integral_const_mul]
  have heq : (fun y : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ coneBump P y) =
      fun y ↦ coneBump (hermOne : HermSpace 𝕜 N) (g⁻¹ * y) := funext fun y ↦ by
    rw [hPeq, coneBump_smul hN (hermAct_mem_posDefCone g hermOne_mem_posDefCone) hc y]
    have hact := coneBump_act g hermOne_mem_posDefCone (g⁻¹ * y)
    rwa [mul_inv_cancel_left] at hact
  rw [heq, MeasureTheory.integral_mul_left_eq_self (fun z ↦ coneBump hermOne z) g⁻¹,
    inv_mul_cancel₀ (coneBump_integral_pos hN μ).ne']

/-- General `C^∞` parametric-integral regularity for smooth scalar kernels with locally uniform
compact support on a second-countable Hausdorff measure space (`\label{thm:br-ck-param}`). -/
theorem contDiffOn_integral_smooth_kernel
    {H M α E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    [TopologicalSpace α] [T2Space α] [SecondCountableTopology α]
    [MeasurableSpace α] [OpensMeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure α) [IsFiniteMeasureOnCompacts ν]
    {U : Set H} (hU : IsOpen U) {K : H → M → ℝ}
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) K.uncurry (U ×ˢ Set.univ))
    {emb : α → M} (hemb : Continuous emb) {F : α → E} (hF : Continuous F)
    (hsupp : ∀ x₀ ∈ U, ∃ r > 0, Metric.closedBall x₀ r ⊆ U ∧
      ∃ C : Set α, IsCompact C ∧ ∀ x ∈ Metric.ball x₀ r, ∀ a, a ∉ C → K x (emb a) = 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : H ↦ ∫ a : α, K x (emb a) • F a ∂ν) U := by
  intro x₀ hx₀
  obtain ⟨r, hr, hball_sub, C, hC_cpt, hC_zero⟩ := hsupp x₀ hx₀
  have hB_open : IsOpen (Metric.ball x₀ r) := Metric.isOpen_ball
  have hB_sub : Metric.ball x₀ r ⊆ U := Metric.ball_subset_closedBall.trans hball_sub
  have hK_ts : HasFTaylorSeriesUpToOn (⊤ : ℕ∞) K.uncurry
      (ftaylorSeriesWithin ℝ K.uncurry (U ×ˢ Set.univ)) (U ×ˢ Set.univ) :=
    hK.ftaylorSeriesWithin (hU.prod isOpen_univ).uniqueDiffOn
  let qK (x : H) (m : M) (i : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ H) ℝ :=
    (ftaylorSeriesWithin ℝ K.uncurry (U ×ˢ Set.univ) (x, m) i).compContinuousLinearMap
      (fun _ ↦ ContinuousLinearMap.inl ℝ H M)
  let L (a : α) : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight (F a)
  let p (x : H) (a : α) : FormalMultilinearSeries ℝ H E := fun i ↦
    (L a).compContinuousMultilinearMap (qK x (emb a) i)
  have hqK_cont : ∀ i : ℕ, ContinuousOn (fun z : H × M ↦ qK z.1 z.2 i) (U ×ˢ Set.univ) := fun i ↦
    (ContinuousMultilinearMap.compContinuousLinearMapL _).continuous.comp_continuousOn
      (hK_ts.cont i (by simp))
  have hp_cont : ∀ i : ℕ, ContinuousOn (fun z : H × α ↦ p z.1 z.2 i) (U ×ˢ Set.univ) := fun i ↦ by
    have h1 : ContinuousOn (fun z : H × α ↦ qK z.1 (emb z.2) i) (U ×ˢ Set.univ) :=
      (hqK_cont i).comp (continuous_fst.prodMk (hemb.comp continuous_snd)).continuousOn
        fun z hz ↦ ⟨hz.1, Set.mem_univ _⟩
    let B : (ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ H) ℝ) →L[ℝ] E →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ H) E :=
      LinearMap.mkContinuous₂
        { toFun := fun f ↦
            { toFun := fun v ↦
                ((ContinuousLinearMap.id ℝ ℝ).smulRight v).compContinuousMultilinearMap f
              map_add' := fun v₁ v₂ ↦ ContinuousMultilinearMap.ext fun m ↦ smul_add (f m) v₁ v₂
              map_smul' := fun c v ↦ ContinuousMultilinearMap.ext fun m ↦ by
                change f m • (c • v) = c • (f m • v); rw [smul_comm] }
          map_add' := fun f₁ f₂ ↦ LinearMap.ext fun v ↦ ContinuousMultilinearMap.ext fun m ↦
            add_smul (f₁ m) (f₂ m) v
          map_smul' := fun c f ↦ LinearMap.ext fun v ↦ ContinuousMultilinearMap.ext fun m ↦ by
            change (c • f m) • v = c • (f m • v); rw [smul_assoc] }
        1 (fun f v ↦ by
          rw [one_mul]
          refine ContinuousMultilinearMap.opNorm_le_bound
            (mul_nonneg (norm_nonneg f) (norm_nonneg v)) fun m ↦ ?_
          change ‖f m • v‖ ≤ (‖f‖ * ‖v‖) * ∏ j, ‖m j‖
          rw [norm_smul, mul_right_comm]
          exact mul_le_mul_of_nonneg_right (f.le_opNorm m) (norm_nonneg v))
    exact B.isBoundedBilinearMap.continuous.comp_continuousOn
      (h1.prodMk (hF.comp continuous_snd).continuousOn)
  have hts_a : ∀ a : α, HasFTaylorSeriesUpToOn (⊤ : ℕ∞) (fun x ↦ K x (emb a) • F a)
      (fun x ↦ p x a) (Metric.ball x₀ r) := fun a ↦ by
    let g : H →ᴬ[ℝ] H × M :=
      { toFun := fun y ↦ (y, emb a), linear := LinearMap.inl ℝ H M
        map_vadd' := fun _ _ ↦ by simp, cont := by fun_prop }
    have h1 := (hK_ts.comp_continuousAffineMap g).mono
      (fun y hy ↦ ⟨hB_sub hy, Set.mem_univ _⟩ : Metric.ball x₀ r ⊆ g ⁻¹' (U ×ˢ Set.univ))
    exact h1.continuousLinearMap_comp (L a)
  have hzero_p : ∀ x ∈ Metric.ball x₀ r, ∀ a, a ∉ C → ∀ i : ℕ, p x a i = 0 := by
    intro x hx a ha i
    have h0 : HasFTaylorSeriesUpToOn (⊤ : ℕ∞) (fun _ : H ↦ (0 : E))
        (fun _ ↦ 0) (Metric.ball x₀ r) :=
      { zero_eq := fun _ _ ↦ rfl
        fderivWithin := fun m _ _ _ ↦ by
          change HasFDerivWithinAt
            (fun _ : H ↦ (0 : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ H) E))
            (ContinuousMultilinearMap.curryLeft
              (0 : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ H) E))
            (Metric.ball x₀ r) _
          have hc0 : (ContinuousMultilinearMap.curryLeft
              (0 : ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) ↦ H) E)) = 0 := by
            ext v w; rfl
          rw [hc0]
          exact hasFDerivWithinAt_const
            (0 : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ H) E) _ (Metric.ball x₀ r)
        cont := fun _ _ ↦ continuousOn_const }
    have hcongr : HasFTaylorSeriesUpToOn (⊤ : ℕ∞) (fun _ : H ↦ (0 : E))
        (fun y ↦ p y a) (Metric.ball x₀ r) :=
      (hts_a a).congr fun y hy ↦ by simp [hC_zero y hy a ha]
    have heq1 := hcongr.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := i) (by simp)
      hB_open.uniqueDiffOn hx
    have heq2 := h0.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := i) (by simp)
      hB_open.uniqueDiffOn hx
    exact heq1.trans heq2.symm
  have hbd_ex : ∀ i : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Metric.closedBall x₀ r, ∀ a ∈ C,
      ‖p x a i‖ ≤ B := fun i ↦ by
    obtain ⟨B, hB⟩ := ((isCompact_closedBall x₀ r).prod hC_cpt).exists_bound_of_continuousOn
      ((hp_cont i).mono (Set.prod_mono hball_sub (Set.subset_univ C)))
    exact ⟨max B 0, le_max_right _ _, fun x hx a ha ↦ (hB (x, a) ⟨hx, ha⟩).trans (le_max_left _ _)⟩
  choose B hB_nn hB_le using hbd_ex
  let bound (i : ℕ) (a : α) : ℝ := C.indicator (fun _ ↦ B i) a
  have hbound_int : ∀ i : ℕ, Integrable (bound i) ν := fun i ↦
    (integrableOn_const (hC_cpt.measure_lt_top.ne)).integrable_indicator hC_cpt.measurableSet
  have hts_int : HasFTaylorSeriesUpToOn (⊤ : ℕ∞) (fun x ↦ ∫ a, K x (emb a) • F a ∂ν)
      (fun x i ↦ ∫ a, p x a i ∂ν) (Metric.ball x₀ r) := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (bound := bound) hB_open ?_ ?_
      (fun i _ ↦ hbound_int i) (ae_of_all _ hts_a)
    · intro x hx i _
      exact ((hp_cont i).comp_continuous (continuous_const.prodMk continuous_id)
        fun a ↦ ⟨hB_sub hx, Set.mem_univ _⟩).aestronglyMeasurable
    · refine ae_of_all _ fun a x hx i _ ↦ ?_
      by_cases ha : a ∈ C
      · simp only [bound, Set.indicator_of_mem ha]
        exact hB_le i x (Metric.ball_subset_closedBall hx) a ha
      · simp only [bound, Set.indicator_of_notMem ha, hzero_p x hx a ha i, norm_zero, le_rfl]
  exact (hts_int.contDiffOn.contDiffAt
    (hB_open.mem_nhds (Metric.mem_ball_self hr))).contDiffWithinAt

end ConeKernel

end PaperLib.Algebra.KTheory.BorelRegulator.ConeKernel

end
