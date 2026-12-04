/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.LieSpectralGap
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# K-Equivariant Forms and Kuga Identities on `SL(N, 𝕜)`

This module builds on `LieSpectralGap` (under standard Lean axioms) to develop the Hilbert spaces
of `K`-equivariant `1`- and `2`-forms on the symmetric space `SL(N, 𝕜) / SU(N, 𝕜)` with values in
a unitary jointly continuous representation `ρ`, their differential and codifferential operators,
componentwise Casimir Laplacians and smooth Frobenius mollifiers, infinitesimal `K`-equivariance,
and the degree-1 and degree-2 Kuga identities.

## Main declarations

- `conjMat`, `conj_mat_orth`, `structConst`, `struct_const_skew`: orthogonal `Ad(K)` matrices
  and Cartan structure constants on `SymLie 𝕜 N`.
- `formOneSub`, `closed_form_one`, `formTwoSub`, `closed_form_two`: closed Hilbert subspaces of
  `K`-equivariant `1`-forms and antisymmetric `2`-forms in `PiLp 2`.
- `extOne`, `extTwo`, `codiffOne`, `codiffTwo`, `codiffThree`, `lapOne`, `lapTwo`, `mollOne`,
  `mollTwo`, `IsGardingOne`, `IsGardingTwo`, `IsDiffTwo`: exterior differentials, codifferentials,
  Laplacians, mollifiers, and smoothness predicates.
- `form_one_skew`, `form_two_skew`, `moll_one_mem`, `moll_two_mem`, `ext_one_mem`,
  `codiff_two_mem`, `lap_two_mem`: infinitesimal `K`-equivariance and subspace preservation.
- `bracket_sum_one`, `bracket_sum_two`, `kuga_one`, `kuga_two`, `ground_kuga_form`:
  degree-1 and degree-2 Kuga identities and ground witness.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Operator NNReal
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanCurvatureBound
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction
open PaperLib.Algebra.KTheory.GarlandSiegel.LieSpectralGap

namespace PaperLib.Algebra.KTheory.GarlandSiegel.KugaFormSpace

/-! ### 1. Adjoint Matrices, Structure Constants, and Equivariant Form Subspaces -/

private theorem cont_sl_val {𝕜 : Type} [RCLike 𝕜] {N : ℕ} :
    Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ g.1) :=
  continuous_subtype_val

private theorem continuous_sum {α W ι : Type} [TopologicalSpace α] [AddCommMonoid W]
    [TopologicalSpace W] [ContinuousAdd W]
    (s : Finset ι) (F : ι → α → W) (hF : ∀ i ∈ s, Continuous (F i)) :
    Continuous (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact continuous_const
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hF i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- Orthogonal matrix entry `⟪k X_a kᴴ, X_b⟫_𝔭` of `Ad(k)` on `SymLie 𝕜 N`
(`\label{def:gs-kfs-forms}`). -/
@[expose]
def conjMat {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (k : Matrix.SpecialLinearGroup (Fin N) 𝕜) (hk : k.1ᴴ * k.1 = 1)
    (a b : Fin (Module.finrank ℝ (SymLie 𝕜 N))) : ℝ :=
  inner ℝ (conjSym k hk (symBasis 𝕜 N a)) (symBasis 𝕜 N b)

/-- Unfolding formula for `conjMat` (`\label{def:gs-kfs-forms}`). -/
theorem conj_mat_def {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (k : Matrix.SpecialLinearGroup (Fin N) 𝕜) (hk : k.1ᴴ * k.1 = 1)
    (a b : Fin (Module.finrank ℝ (SymLie 𝕜 N))) :
    conjMat k hk a b = inner ℝ (conjSym k hk (symBasis 𝕜 N a)) (symBasis 𝕜 N b) :=
  rfl

/-- Column orthogonality of `conjMat` (`\label{def:gs-kfs-forms}`). -/
theorem conj_mat_orth {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (k : Matrix.SpecialLinearGroup (Fin N) 𝕜) (hk : k.1ᴴ * k.1 = 1)
    (p q : Fin (Module.finrank ℝ (SymLie 𝕜 N))) :
    ∑ a, conjMat k hk a p * conjMat k hk a q = if p = q then 1 else 0 := by
  have hk_mul : k.1 * k.1ᴴ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hk
  have hkinv : k⁻¹.1 = k.1ᴴ := by
    rw [← Matrix.one_mul k⁻¹.1, ← hk, Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
  have hk' : k⁻¹.1ᴴ * k⁻¹.1 = 1 := by
    rw [hkinv, Matrix.conjTranspose_conjTranspose]
    exact hk_mul
  have hflip : ∀ a b, conjMat k hk a b =
      inner ℝ (conjSym k⁻¹ hk' (symBasis 𝕜 N b)) (symBasis 𝕜 N a) := fun a b ↦ by
    simp only [conjMat, SymLie.inner_def, conjSym_val, hkinv, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.trace_mul_comm (k.1 * (symBasis 𝕜 N a).val * k.1ᴴ) (symBasis 𝕜 N b).val]
    have ha : (symBasis 𝕜 N b).val * (k.1 * (symBasis 𝕜 N a).val * k.1ᴴ) =
        ((symBasis 𝕜 N b).val * k.1 * (symBasis 𝕜 N a).val) * k.1ᴴ := by
      simp only [Matrix.mul_assoc]
    rw [ha, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simp_rw [hflip]
  have hparse := (symBasis 𝕜 N).sum_inner_mul_inner
    (conjSym k⁻¹ hk' (symBasis 𝕜 N p)) (conjSym k⁻¹ hk' (symBasis 𝕜 N q))
  have hswap : ∑ a, inner ℝ (conjSym k⁻¹ hk' (symBasis 𝕜 N p)) (symBasis 𝕜 N a) *
      inner ℝ (conjSym k⁻¹ hk' (symBasis 𝕜 N q)) (symBasis 𝕜 N a) =
      inner ℝ (conjSym k⁻¹ hk' (symBasis 𝕜 N p)) (conjSym k⁻¹ hk' (symBasis 𝕜 N q)) := by
    convert hparse using 2 with a
    rw [real_inner_comm (conjSym k⁻¹ hk' (symBasis 𝕜 N q))]
  rw [hswap]
  have hiso : inner ℝ (conjSym k⁻¹ hk' (symBasis 𝕜 N p)) (conjSym k⁻¹ hk' (symBasis 𝕜 N q)) =
      inner ℝ (symBasis 𝕜 N p) (symBasis 𝕜 N q) := by
    simp only [SymLie.inner_def, conjSym_val, hkinv, Matrix.conjTranspose_conjTranspose]
    have h2 : (k.1ᴴ * (symBasis 𝕜 N p).val * k.1) * (k.1ᴴ * (symBasis 𝕜 N q).val * k.1) =
        k.1ᴴ * ((symBasis 𝕜 N p).val * (symBasis 𝕜 N q).val) * k.1 := by
      have ha : (k.1ᴴ * (symBasis 𝕜 N p).val * k.1) * (k.1ᴴ * (symBasis 𝕜 N q).val * k.1) =
          k.1ᴴ * (symBasis 𝕜 N p).val * (k.1 * k.1ᴴ) * (symBasis 𝕜 N q).val * k.1 := by
        simp only [Matrix.mul_assoc]
      rw [ha, hk_mul, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    rw [h2, Matrix.trace_mul_comm (k.1ᴴ * _) k.1, ← Matrix.mul_assoc, hk_mul, Matrix.one_mul]
  rw [hiso]
  exact orthonormal_iff_ite.mp (symBasis 𝕜 N).orthonormal p q

/-- Structure constant `C^r_{a, b} = ⟪[A_r, X_a], X_b⟫_𝔭` (`\label{def:gs-kfs-forms}`). -/
@[expose]
def structConst (𝕜 : Type) [RCLike 𝕜] (N : ℕ)
    (r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)))
    (a b : Fin (Module.finrank ℝ (SymLie 𝕜 N))) : ℝ :=
  inner ℝ (bracketKP (skewBasis 𝕜 N r) (symBasis 𝕜 N a)) (symBasis 𝕜 N b)

/-- Unfolding formula for `structConst` (`\label{def:gs-kfs-forms}`). -/
theorem struct_const_def (𝕜 : Type) [RCLike 𝕜] (N : ℕ)
    (r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)))
    (a b : Fin (Module.finrank ℝ (SymLie 𝕜 N))) :
    structConst 𝕜 N r a b =
      inner ℝ (bracketKP (skewBasis 𝕜 N r) (symBasis 𝕜 N a)) (symBasis 𝕜 N b) :=
  rfl

/-- Skew-symmetry `C^r_{a, b} = -C^r_{b, a}` (`\label{def:gs-kfs-forms}`). -/
theorem struct_const_skew (𝕜 : Type) [RCLike 𝕜] (N : ℕ)
    (r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)))
    (a b : Fin (Module.finrank ℝ (SymLie 𝕜 N))) :
    structConst 𝕜 N r a b = -structConst 𝕜 N r b a := by
  simp only [structConst, inner_bracketKP]
  have hanti : bracketPP (symBasis 𝕜 N a) (symBasis 𝕜 N b) =
      -bracketPP (symBasis 𝕜 N b) (symBasis 𝕜 N a) := by
    apply SkewLie.ext
    simp only [bracketPP_val, SkewLie.val_neg]
    noncomm_ring
  rw [hanti, inner_neg_right, neg_neg]

/-- Submodule of `K`-equivariant `1`-forms `η : Fin d → W` inside `PiLp 2`
(`\label{def:gs-kfs-forms}`). -/
@[expose]
def formOneSub {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W) :
    Submodule ℝ (PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W) where
  carrier := { η | ∀ (k : Matrix.SpecialLinearGroup (Fin N) 𝕜) (hk : k.1ᴴ * k.1 = 1)
    (a : Fin (Module.finrank ℝ (SymLie 𝕜 N))),
      ρ k (η a) = ∑ b, conjMat k hk a b • η b }
  zero_mem' := fun k hk a ↦ by
    change ρ k 0 = ∑ b, conjMat k hk a b • (0 : W)
    simp
  add_mem' := fun {η₁ η₂} h₁ h₂ k hk a ↦ by
    change ρ k (η₁ a + η₂ a) = ∑ b, conjMat k hk a b • (η₁ b + η₂ b)
    rw [map_add, h₁ k hk a, h₂ k hk a, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ (smul_add _ _ _).symm
  smul_mem' := fun c {η} h k hk a ↦ by
    change ρ k (c • η a) = ∑ b, conjMat k hk a b • (c • η b)
    rw [map_smul, h k hk a, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ smul_comm c _ _

/-- `formOneSub ρ` is closed in `PiLp 2` (`\label{def:gs-kfs-forms}`). -/
theorem closed_form_one {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W) :
    IsClosed (formOneSub ρ : Set (PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W)) := by
  have heq : (formOneSub ρ : Set _) =
      ⋂ (k : Matrix.SpecialLinearGroup (Fin N) 𝕜) (hk : k.1ᴴ * k.1 = 1)
        (a : Fin (Module.finrank ℝ (SymLie 𝕜 N))),
        { η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W |
          ρ k (η a) = ∑ b, conjMat k hk a b • η b } := by
    ext η
    simp [formOneSub]
  rw [heq]
  refine isClosed_iInter fun k ↦ isClosed_iInter fun hk ↦ isClosed_iInter fun a ↦
    isClosed_eq ((ρ k).continuous.comp (PiLp.continuous_apply 2 _ a)) ?_
  exact continuous_sum _ _ fun b _ ↦ continuous_const.smul (PiLp.continuous_apply 2 _ b)

/-- Submodule of `K`-equivariant antisymmetric `2`-forms `ω : Fin d × Fin d → W` inside `PiLp 2`
(`\label{def:gs-kfs-forms}`). -/
@[expose]
def formTwoSub {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W) :
    Submodule ℝ (PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W) where
  carrier := { ω | (∀ a b, ω (b, a) = -ω (a, b)) ∧
    ∀ (k : Matrix.SpecialLinearGroup (Fin N) 𝕜) (hk : k.1ᴴ * k.1 = 1)
      (a b : Fin (Module.finrank ℝ (SymLie 𝕜 N))),
      ρ k (ω (a, b)) = ∑ p, ∑ q, (conjMat k hk a p * conjMat k hk b q) • ω (p, q) }
  zero_mem' :=
    ⟨fun _ _ ↦ by
      change (0 : W) = -0
      simp,
     fun k hk a b ↦ by
      change ρ k 0 = ∑ p, ∑ q, (conjMat k hk a p * conjMat k hk b q) • (0 : W)
      simp⟩
  add_mem' := fun {ω₁ ω₂} h₁ h₂ ↦ ⟨fun a b ↦ by
      change ω₁ (b, a) + ω₂ (b, a) = -(ω₁ (a, b) + ω₂ (a, b))
      rw [h₁.1 a b, h₂.1 a b, neg_add],
    fun k hk a b ↦ by
      change ρ k (ω₁ (a, b) + ω₂ (a, b)) =
        ∑ p, ∑ q, (conjMat k hk a p * conjMat k hk b q) • (ω₁ (p, q) + ω₂ (p, q))
      rw [map_add, h₁.2 k hk a b, h₂.2 k hk a b, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ (smul_add _ _ _).symm⟩
  smul_mem' := fun c {ω} h ↦ ⟨fun a b ↦ by
      change c • ω (b, a) = -(c • ω (a, b))
      rw [h.1 a b, smul_neg],
    fun k hk a b ↦ by
      change ρ k (c • ω (a, b)) =
        ∑ p, ∑ q, (conjMat k hk a p * conjMat k hk b q) • (c • ω (p, q))
      rw [map_smul, h.2 k hk a b, Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ smul_comm c _ _⟩

/-- `formTwoSub ρ` is closed in `PiLp 2` (`\label{def:gs-kfs-forms}`). -/
theorem closed_form_two {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W) :
    IsClosed (formTwoSub ρ : Set (PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W)) := by
  have heq : (formTwoSub ρ : Set _) =
      (⋂ (a : Fin (Module.finrank ℝ (SymLie 𝕜 N))) (b : Fin (Module.finrank ℝ (SymLie 𝕜 N))),
        { ω : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ×
            Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W | ω (b, a) = -ω (a, b) }) ∩
      (⋂ (k : Matrix.SpecialLinearGroup (Fin N) 𝕜) (hk : k.1ᴴ * k.1 = 1)
        (a : Fin (Module.finrank ℝ (SymLie 𝕜 N))) (b : Fin (Module.finrank ℝ (SymLie 𝕜 N))),
        { ω : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ×
            Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W |
          ρ k (ω (a, b)) = ∑ p, ∑ q, (conjMat k hk a p * conjMat k hk b q) • ω (p, q) }) := by
    ext ω
    simp [formTwoSub]
  rw [heq]
  refine IsClosed.inter
    (isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      isClosed_eq (PiLp.continuous_apply 2 _ (b, a)) (PiLp.continuous_apply 2 _ (a, b)).neg)
    (isClosed_iInter fun k ↦ isClosed_iInter fun hk ↦
      isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
        isClosed_eq ((ρ k).continuous.comp (PiLp.continuous_apply 2 _ (a, b))) ?_)
  exact continuous_sum _ _ fun p _ ↦
    continuous_sum _ _ fun q _ ↦ continuous_const.smul (PiLp.continuous_apply 2 _ (p, q))

section FormOps

variable {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
  {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Entrywise Gårding smoothness predicate for `1`-forms (`\label{def:gs-kfs-forms}`). -/
@[expose]
def IsGardingOne [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W) : Prop :=
  ∀ a, η a ∈ gardingSub μ ρ

/-- Entrywise Gårding smoothness predicate for `2`-forms (`\label{def:gs-kfs-forms}`). -/
@[expose]
def IsGardingTwo [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W) : Prop :=
  ∀ a b, ω (a, b) ∈ gardingSub μ ρ

/-- Entrywise `C^1` predicate for `2`-forms (`\label{def:gs-kfs-forms}`). -/
@[expose]
def IsDiffTwo (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W) : Prop :=
  ∀ a b, IsDiffVec ρ (ω (a, b))

/-- Exterior differential `d_1 : FormOne → FormTwo` (`\label{def:gs-kfs-forms}`). -/
@[expose]
def extOne (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W) :
    PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W :=
  WithLp.toLp 2 fun p ↦
    lieDeriv ρ (symBasis 𝕜 N p.1).val (symBasis 𝕜 N p.1).tr (η p.2) -
    lieDeriv ρ (symBasis 𝕜 N p.2).val (symBasis 𝕜 N p.2).tr (η p.1)

/-- Entry evaluation of `extOne` (`\label{def:gs-kfs-forms}`). -/
@[scoped simp]
theorem ext_one_apply (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W)
    (a b : Fin (Module.finrank ℝ (SymLie 𝕜 N))) :
    (extOne ρ η) (a, b) = lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (η b) -
      lieDeriv ρ (symBasis 𝕜 N b).val (symBasis 𝕜 N b).tr (η a) := rfl

/-- Exterior differential `d_2 : FormTwo → FormThree` (`\label{def:gs-kfs-forms}`). -/
@[expose]
def extTwo (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W) :
    PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ×
        Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W :=
  WithLp.toLp 2 fun p ↦
    lieDeriv ρ (symBasis 𝕜 N p.1).val (symBasis 𝕜 N p.1).tr (ω (p.2.1, p.2.2)) +
    lieDeriv ρ (symBasis 𝕜 N p.2.1).val (symBasis 𝕜 N p.2.1).tr (ω (p.2.2, p.1)) +
    lieDeriv ρ (symBasis 𝕜 N p.2.2).val (symBasis 𝕜 N p.2.2).tr (ω (p.1, p.2.1))

/-- Entry evaluation of `extTwo` (`\label{def:gs-kfs-forms}`). -/
@[scoped simp]
theorem ext_two_apply (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W)
    (a b c : Fin (Module.finrank ℝ (SymLie 𝕜 N))) :
    (extTwo ρ ω) (a, b, c) =
      lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (b, c)) +
      lieDeriv ρ (symBasis 𝕜 N b).val (symBasis 𝕜 N b).tr (ω (c, a)) +
      lieDeriv ρ (symBasis 𝕜 N c).val (symBasis 𝕜 N c).tr (ω (a, b)) := rfl

/-- Codifferential `d_1^* : FormOne → W` (`\label{def:gs-kfs-forms}`). -/
@[expose]
def codiffOne (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W) : W :=
  -∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
    lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (η a)

/-- Unfolding formula for `codiffOne` (`\label{def:gs-kfs-forms}`). -/
theorem codiff_one_def (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W) :
    codiffOne ρ η = -∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
      lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (η a) := rfl

/-- Codifferential `d_2^* : FormTwo → FormOne` (`\label{def:gs-kfs-forms}`). -/
@[expose]
def codiffTwo (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W) :
    PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W :=
  WithLp.toLp 2 fun b ↦
    -∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
      lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (a, b))

/-- Entry evaluation of `codiffTwo` (`\label{def:gs-kfs-forms}`). -/
@[scoped simp]
theorem codiff_two_apply (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W)
    (b : Fin (Module.finrank ℝ (SymLie 𝕜 N))) :
    (codiffTwo ρ ω) b = -∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
      lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (a, b)) := rfl

/-- Codifferential `d_3^* : FormThree → FormTwo` (`\label{def:gs-kfs-forms}`). -/
@[expose]
def codiffThree (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (α : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ×
        Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W) :
    PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W :=
  WithLp.toLp 2 fun p ↦
    -∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
      lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (α (a, p.1, p.2))

/-- Entry evaluation of `codiffThree` (`\label{def:gs-kfs-forms}`). -/
@[scoped simp]
theorem codiff_three_apply (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (α : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ×
        Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W)
    (b c : Fin (Module.finrank ℝ (SymLie 𝕜 N))) :
    (codiffThree ρ α) (b, c) = -∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
      lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (α (a, b, c)) := rfl

/-- Componentwise Casimir Laplacian on `1`-forms (`\label{def:gs-kfs-forms}`). -/
@[expose]
def lapOne (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W) :
    PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W :=
  WithLp.toLp 2 fun a ↦ casimirOp ρ (η a)

/-- Entry evaluation of `lapOne` (`\label{def:gs-kfs-forms}`). -/
@[scoped simp]
theorem lap_one_apply (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W)
    (a : Fin (Module.finrank ℝ (SymLie 𝕜 N))) :
    (lapOne ρ η) a = casimirOp ρ (η a) := rfl

/-- Componentwise Casimir Laplacian on `2`-forms (`\label{def:gs-kfs-forms}`). -/
@[expose]
def lapTwo (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W) :
    PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W :=
  WithLp.toLp 2 fun p ↦ casimirOp ρ (ω p)

/-- Entry evaluation of `lapTwo` (`\label{def:gs-kfs-forms}`). -/
@[scoped simp]
theorem lap_two_apply (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W)
    (a b : Fin (Module.finrank ℝ (SymLie 𝕜 N))) :
    (lapTwo ρ ω) (a, b) = casimirOp ρ (ω (a, b)) := rfl

/-- Componentwise smooth Frobenius mollifier on `1`-forms (`\label{def:gs-kfs-forms}`). -/
@[expose]
def mollOne [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (r : ℝ) (η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W) :
    PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W :=
  WithLp.toLp 2 fun a ↦ mollOp μ ρ r (η a)

/-- Entry evaluation of `mollOne` (`\label{def:gs-kfs-forms}`). -/
@[scoped simp]
theorem moll_one_apply [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (r : ℝ) (η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W)
    (a : Fin (Module.finrank ℝ (SymLie 𝕜 N))) :
    (mollOne μ ρ r η) a = mollOp μ ρ r (η a) := rfl

/-- Componentwise smooth Frobenius mollifier on `2`-forms (`\label{def:gs-kfs-forms}`). -/
@[expose]
def mollTwo [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W) (r : ℝ)
    (ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W) :
    PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W :=
  WithLp.toLp 2 fun p ↦ mollOp μ ρ r (ω p)

/-- Entry evaluation of `mollTwo` (`\label{def:gs-kfs-forms}`). -/
@[scoped simp]
theorem moll_two_apply [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W) (r : ℝ)
    (ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W)
    (a b : Fin (Module.finrank ℝ (SymLie 𝕜 N))) :
    (mollTwo μ ρ r ω) (a, b) = mollOp μ ρ r (ω (a, b)) := rfl

end FormOps

/-! ### 2. Infinitesimal Equivariance, Linearity, and Subspace Preservation -/

private theorem unitary_slExp_smul {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (r : Fin (Module.finrank ℝ (SkewLie 𝕜 N))) (t : ℝ) :
    (slExp (t • (skewBasis 𝕜 N r).val)
        (by rw [Matrix.trace_smul, (skewBasis 𝕜 N r).tr, smul_zero])).1ᴴ *
      (slExp (t • (skewBasis 𝕜 N r).val)
        (by rw [Matrix.trace_smul, (skewBasis 𝕜 N r).tr, smul_zero])).1 = 1 := by
  have h := unitary_slExp (t • skewBasis 𝕜 N r)
  have hval : (t • skewBasis 𝕜 N r).val = t • (skewBasis 𝕜 N r).val := by
    rw [SkewLie.val_smul, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  simpa only [slExp_val, hval] using h

private theorem hasDerivAt_conjMat {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)))
    (a b : Fin (Module.finrank ℝ (SymLie 𝕜 N))) :
    HasDerivAt (fun t : ℝ ↦
      conjMat (slExp (t • (skewBasis 𝕜 N r).val)
          (by rw [Matrix.trace_smul, (skewBasis 𝕜 N r).tr, smul_zero]))
        (unitary_slExp_smul r t) a b)
      (structConst 𝕜 N r a b) 0 := by
  let A := (skewBasis 𝕜 N r).val
  let Xa := (symBasis 𝕜 N a).val
  let Xb := (symBasis 𝕜 N b).val
  have h1 := hasDerivAt_exp_smul_const A (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] at h1
  have h2 := hasDerivAt_exp_smul_const (-A) (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] at h2
  have h3 := (h1.mul_const Xa).mul h2
  have h3' : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • A) * Xa * NormedSpace.exp (t • (-A)))
      (A * Xa - Xa * A) 0 := by
    refine (h3.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg]
    abel
  let L : Matrix (Fin N) (Fin N) 𝕜 →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ RCLike.re (M * Xb).trace
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mul, Matrix.trace_add, map_add]
      map_smul' := fun c M ↦ by
        rw [Matrix.smul_mul, Matrix.trace_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
        rfl }
  have _ : FiniteDimensional ℝ (Matrix (Fin N) (Fin N) 𝕜) := Module.Finite.matrix
  let Lc : Matrix (Fin N) (Fin N) 𝕜 →L[ℝ] ℝ := ⟨L, L.continuous_of_finiteDimensional⟩
  have h4 := Lc.hasFDerivAt.comp_hasDerivAt 0 h3'
  have heq : (fun t : ℝ ↦
      conjMat (slExp (t • A) (by rw [Matrix.trace_smul, (skewBasis 𝕜 N r).tr, smul_zero]))
        (unitary_slExp_smul r t) a b) =
      fun t ↦ Lc (NormedSpace.exp (t • A) * Xa * NormedSpace.exp (t • (-A))) := funext fun t ↦ by
    simp only [conjMat, SymLie.inner_def, conjSym_val, slExp_val, Lc, L,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, RCLike.star_def, conj_trivial,
      (skewBasis 𝕜 N r).skew]
  rw [heq]
  refine (h4.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv ?_
  change RCLike.re ((A * Xa - Xa * A) * Xb).trace = structConst 𝕜 N r a b
  rw [structConst, SymLie.inner_def, bracketKP_val]

private theorem conjMat_zero {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)))
    (a b : Fin (Module.finrank ℝ (SymLie 𝕜 N))) :
    conjMat (slExp ((0 : ℝ) • (skewBasis 𝕜 N r).val)
        (by rw [Matrix.trace_smul, (skewBasis 𝕜 N r).tr, smul_zero]))
      (unitary_slExp_smul r 0) a b =
    if a = b then 1 else 0 := by
  have h1 : conjSym (slExp ((0 : ℝ) • (skewBasis 𝕜 N r).val)
      (by rw [Matrix.trace_smul, (skewBasis 𝕜 N r).tr, smul_zero]))
      (unitary_slExp_smul r 0) (symBasis 𝕜 N a) = symBasis 𝕜 N a := by
    apply SymLie.ext
    rw [conjSym_val, slExp_val, zero_smul, NormedSpace.exp_zero, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one]
  rw [conjMat, h1]
  exact orthonormal_iff_ite.mp (symBasis 𝕜 N).orthonormal a b

/-- Infinitesimal `K`-equivariance for `C^1` `1`-forms (`\label{prop:gs-kfs-kuga}`). -/
theorem form_one_skew {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    {η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    (hη : η ∈ formOneSub ρ) (hd : ∀ a, IsDiffVec ρ (η a))
    (r : Fin (Module.finrank ℝ (SkewLie 𝕜 N))) (a : Fin (Module.finrank ℝ (SymLie 𝕜 N))) :
    lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (η a) =
      ∑ b, structConst 𝕜 N r a b • η b := by
  have hfun : (fun t : ℝ ↦
      ρ (slExp (t • (skewBasis 𝕜 N r).val)
          (by rw [Matrix.trace_smul, (skewBasis 𝕜 N r).tr, smul_zero])) (η a)) =
      fun t ↦ ∑ b, conjMat (slExp (t • (skewBasis 𝕜 N r).val)
          (by rw [Matrix.trace_smul, (skewBasis 𝕜 N r).tr, smul_zero]))
        (unitary_slExp_smul r t) a b • η b :=
    funext fun t ↦ hη _ (unitary_slExp_smul r t) a
  have hderiv : HasDerivAt (fun t : ℝ ↦
      ∑ b, conjMat (slExp (t • (skewBasis 𝕜 N r).val)
          (by rw [Matrix.trace_smul, (skewBasis 𝕜 N r).tr, smul_zero]))
        (unitary_slExp_smul r t) a b • η b)
      (∑ b, structConst 𝕜 N r a b • η b) 0 :=
    HasDerivAt.fun_sum fun b _ ↦ (hasDerivAt_conjMat r a b).smul_const (η b)
  rw [← hfun] at hderiv
  exact (isDiffVec_hasDeriv (hd a) _ _).unique hderiv

/-- Infinitesimal `K`-equivariance for `C^1` `2`-forms (`\label{prop:gs-kfs-kuga}`). -/
theorem form_two_skew {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    {ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    (hω : ω ∈ formTwoSub ρ) (hd : IsDiffTwo ρ ω)
    (r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)))
    (a b : Fin (Module.finrank ℝ (SymLie 𝕜 N))) :
    lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (ω (a, b)) =
      (∑ p, structConst 𝕜 N r a p • ω (p, b)) + (∑ q, structConst 𝕜 N r b q • ω (a, q)) := by
  have hfun : (fun t : ℝ ↦
      ρ (slExp (t • (skewBasis 𝕜 N r).val)
          (by rw [Matrix.trace_smul, (skewBasis 𝕜 N r).tr, smul_zero])) (ω (a, b))) =
      fun t ↦ ∑ p, ∑ q,
        (conjMat (slExp (t • (skewBasis 𝕜 N r).val)
            (by rw [Matrix.trace_smul, (skewBasis 𝕜 N r).tr, smul_zero]))
          (unitary_slExp_smul r t) a p *
         conjMat (slExp (t • (skewBasis 𝕜 N r).val)
            (by rw [Matrix.trace_smul, (skewBasis 𝕜 N r).tr, smul_zero]))
          (unitary_slExp_smul r t) b q) • ω (p, q) :=
    funext fun t ↦ hω.2 _ (unitary_slExp_smul r t) a b
  have hderiv : HasDerivAt (fun t : ℝ ↦ ∑ p, ∑ q,
      (conjMat (slExp (t • (skewBasis 𝕜 N r).val)
          (by rw [Matrix.trace_smul, (skewBasis 𝕜 N r).tr, smul_zero]))
        (unitary_slExp_smul r t) a p *
       conjMat (slExp (t • (skewBasis 𝕜 N r).val)
          (by rw [Matrix.trace_smul, (skewBasis 𝕜 N r).tr, smul_zero]))
        (unitary_slExp_smul r t) b q) • ω (p, q))
      (∑ p, ∑ q,
        (structConst 𝕜 N r a p * (if b = q then (1 : ℝ) else 0) +
         (if a = p then (1 : ℝ) else 0) * structConst 𝕜 N r b q) • ω (p, q)) 0 := by
    refine HasDerivAt.fun_sum fun p _ ↦ HasDerivAt.fun_sum fun q _ ↦ ?_
    have hm := (hasDerivAt_conjMat r a p).mul (hasDerivAt_conjMat r b q)
    rw [conjMat_zero r a p, conjMat_zero r b q] at hm
    exact hm.smul_const (ω (p, q))
  rw [← hfun] at hderiv
  have heq := (isDiffVec_hasDeriv (hd a b) (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr).unique hderiv
  rw [heq]
  simp_rw [add_smul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro q _ hq
      simp [Ne.symm hq]
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  · rw [Finset.sum_eq_single a]
    · simp
    · intro p _ hp
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      simp [Ne.symm hp]
    · intro hm
      exact absurd (Finset.mem_univ _) hm

/-- Unitary conjugation law for `lieDeriv` along `symBasis` (`\label{prop:gs-kfs-kuga}`). -/
theorem lie_conj_sym {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (k : Matrix.SpecialLinearGroup (Fin N) 𝕜) (hk : k.1ᴴ * k.1 = 1)
    (a : Fin (Module.finrank ℝ (SymLie 𝕜 N))) {v : W} (hv : v ∈ gardingSub μ ρ) :
    ρ k (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr v) =
      ∑ p, conjMat k hk a p •
        lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (ρ k v) := by
  have hk_inv : k⁻¹.1 = k.1ᴴ := by
    rw [← Matrix.one_mul k⁻¹.1, ← hk, Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
  have hkv : ρ k v ∈ gardingSub μ ρ := garding_rep μ hsc k hv
  have hconj_eq : k⁻¹.1 * (k.1 * (symBasis 𝕜 N a).val * k.1ᴴ) * k.1 = (symBasis 𝕜 N a).val := by
    rw [hk_inv]
    have ha : k.1ᴴ * (k.1 * (symBasis 𝕜 N a).val * k.1ᴴ) * k.1 =
        (k.1ᴴ * k.1) * (symBasis 𝕜 N a).val * (k.1ᴴ * k.1) := by simp only [Matrix.mul_assoc]
    rw [ha, hk, Matrix.one_mul, Matrix.mul_one]
  have hcs_tr : (conjSym k hk (symBasis 𝕜 N a)).val.trace = 0 :=
    (conjSym k hk (symBasis 𝕜 N a)).tr
  have hd_conj : HasLieDeriv ρ (conjSym k hk (symBasis 𝕜 N a)).val hcs_tr (ρ k v)
      (ρ k (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr v)) := by
    refine hasLieDeriv_conj k _ hcs_tr ?_
    have h1 := isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc hv)
      (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
    simpa only [conjSym_val, hconj_eq] using h1
  rw [← hd_conj.eq_lieDeriv]
  obtain ⟨L, hL⟩ := garding_isDiffVec μ hunit hsc hkv
  rw [(hL _ hcs_tr).eq_lieDeriv]
  have hexp : (conjSym k hk (symBasis 𝕜 N a)).val =
      ∑ p, conjMat k hk a p • (symBasis 𝕜 N p).val := by
    have hsum := congrArg SymLie.toMat ((symBasis 𝕜 N).sum_repr' (conjSym k hk (symBasis 𝕜 N a)))
    rw [map_sum] at hsum
    change _ = (conjSym k hk (symBasis 𝕜 N a)).val at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, real_inner_comm]
    rfl
  rw [hexp, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, (hL _ (symBasis 𝕜 N p).tr).eq_lieDeriv]

/-- Finite-sum linearity of `lieDeriv` on `gardingSub` (`\label{prop:gs-kfs-kuga}`). -/
theorem lie_lin_sum {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0)
    {ι : Type} (s : Finset ι) (F : ι → W) (hF : ∀ i ∈ s, F i ∈ gardingSub μ ρ) :
    lieDeriv ρ Y hY (∑ i ∈ s, F i) = ∑ i ∈ s, lieDeriv ρ Y hY (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact (hasLieDeriv_zero ρ Y hY).eq_lieDeriv
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have h1 := isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc
        (hF i (Finset.mem_insert_self i s))) Y hY
      have h2 := isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc
        (Submodule.sum_mem _ fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))) Y hY
      rw [(hasLieDeriv_add h1 h2).eq_lieDeriv, ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)]

/-- Scalar linearity of `lieDeriv` on `gardingSub` (`\label{prop:gs-kfs-kuga}`). -/
theorem lie_lin_smul {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0)
    (c : ℝ) {v : W} (hv : v ∈ gardingSub μ ρ) :
    lieDeriv ρ Y hY (c • v) = c • lieDeriv ρ Y hY v :=
  (hasLieDeriv_smul c (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc hv) Y hY)).eq_lieDeriv

/-- Zero law for `casimirOp` (`\label{prop:gs-kfs-kuga}`). -/
theorem casimir_zero {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W) :
    casimirOp ρ 0 = 0 := by
  change -(∑ a, lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr
      (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr 0)) +
    (∑ r, lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr
      (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr 0)) = 0
  simp_rw [(hasLieDeriv_zero ρ _ _).eq_lieDeriv, Finset.sum_const_zero, neg_zero, add_zero]

/-- Additivity of `casimirOp` on `gardingSub` (`\label{prop:gs-kfs-kuga}`). -/
theorem casimir_add {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {v w : W} (hv : v ∈ gardingSub μ ρ) (hw : w ∈ gardingSub μ ρ) :
    casimirOp ρ (v + w) = casimirOp ρ v + casimirOp ρ w := by
  have hlin2 : ∀ (Z : Matrix (Fin N) (Fin N) 𝕜) (hZ : Z.trace = 0),
      lieDeriv ρ Z hZ (lieDeriv ρ Z hZ (v + w)) =
      lieDeriv ρ Z hZ (lieDeriv ρ Z hZ v) + lieDeriv ρ Z hZ (lieDeriv ρ Z hZ w) := fun Z hZ ↦ by
    rw [(hasLieDeriv_add (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc hv) Z hZ)
      (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc hw) Z hZ)).eq_lieDeriv]
    exact (hasLieDeriv_add
      (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc (garding_lieDeriv μ hunit hsc Z hZ hv))
        Z hZ)
      (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc (garding_lieDeriv μ hunit hsc Z hZ hw))
        Z hZ)).eq_lieDeriv
  change -(∑ a, lieDeriv ρ _ _ (lieDeriv ρ _ _ (v + w))) +
      (∑ r, lieDeriv ρ _ _ (lieDeriv ρ _ _ (v + w))) =
    (-(∑ a, lieDeriv ρ _ _ (lieDeriv ρ _ _ v)) + (∑ r, lieDeriv ρ _ _ (lieDeriv ρ _ _ v))) +
    (-(∑ a, lieDeriv ρ _ _ (lieDeriv ρ _ _ w)) + (∑ r, lieDeriv ρ _ _ (lieDeriv ρ _ _ w)))
  simp_rw [hlin2, Finset.sum_add_distrib]
  abel

/-- Scalar linearity of `casimirOp` on `gardingSub` (`\label{prop:gs-kfs-kuga}`). -/
theorem casimir_smul {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (c : ℝ) {v : W} (hv : v ∈ gardingSub μ ρ) :
    casimirOp ρ (c • v) = c • casimirOp ρ v := by
  change -(∑ a, lieDeriv ρ _ _ (lieDeriv ρ _ _ (c • v))) +
      (∑ r, lieDeriv ρ _ _ (lieDeriv ρ _ _ (c • v))) =
    c • (-(∑ a, lieDeriv ρ _ _ (lieDeriv ρ _ _ v)) + (∑ r, lieDeriv ρ _ _ (lieDeriv ρ _ _ v)))
  simp_rw [lie_lin_smul μ hunit hsc _ _ c hv,
    lie_lin_smul μ hunit hsc _ _ c (garding_lieDeriv μ hunit hsc _ _ hv),
    ← Finset.smul_sum, smul_add, smul_neg]

/-- Subtractivity of `casimirOp` on `gardingSub` (`\label{prop:gs-kfs-kuga}`). -/
theorem casimir_sub {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {v w : W} (hv : v ∈ gardingSub μ ρ) (hw : w ∈ gardingSub μ ρ) :
    casimirOp ρ (v - w) = casimirOp ρ v - casimirOp ρ w := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ w,
    casimir_add μ hunit hsc hv (Submodule.smul_mem _ (-1) hw),
    casimir_smul μ hunit hsc (-1) hw, neg_one_smul, ← sub_eq_add_neg]

/-- Finite-sum linearity of `casimirOp` on `gardingSub` (`\label{prop:gs-kfs-kuga}`). -/
theorem casimir_sum {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {ι : Type} (s : Finset ι) (F : ι → W) (hF : ∀ i ∈ s, F i ∈ gardingSub μ ρ) :
    casimirOp ρ (∑ i ∈ s, F i) = ∑ i ∈ s, casimirOp ρ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact casimir_zero ρ
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        casimir_add μ hunit hsc (hF i (Finset.mem_insert_self i s))
          (Submodule.sum_mem _ fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)]

private theorem moll_sum {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous) {r : ℝ} (hr : 0 < r)
    {ι : Type} (s : Finset ι) (F : ι → W) :
    mollOp μ ρ r (∑ i ∈ s, F i) = ∑ i ∈ s, mollOp μ ρ r (F i) := by
  have hcont : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ bumpMat μ r g.1) :=
    (contDiff_bumpMat μ r).continuous.comp cont_sl_val
  have hsupp := compact_bumpMat μ hr
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, mollOp_def, convOp_def, map_zero, smul_zero, integral_zero]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, mollOp_def,
        convOp_add μ hsc hcont hsupp, ← mollOp_def, ← mollOp_def, ih]

/-- `mollOne` preserves `formOneSub` (`3 ≤ N`) (`\label{def:gs-kfs-forms}`). -/
theorem moll_one_mem {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous) {r : ℝ} (hr : 0 < r)
    {η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    (hη : η ∈ formOneSub ρ) :
    mollOne μ ρ r η ∈ formOneSub ρ := fun k hk a ↦ by
  change ρ k (mollOp μ ρ r (η a)) = ∑ b, conjMat k hk a b • mollOp μ ρ r (η b)
  rw [mollOp_comm_unit hN μ hsc hr k hk (η a), hη k hk a, moll_sum μ hsc hr]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mollOp_def, convOp_smul, ← mollOp_def]

/-- `mollTwo` preserves `formTwoSub` (`3 ≤ N`) (`\label{def:gs-kfs-forms}`). -/
theorem moll_two_mem {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous) {r : ℝ} (hr : 0 < r)
    {ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    (hω : ω ∈ formTwoSub ρ) :
    mollTwo μ ρ r ω ∈ formTwoSub ρ := by
  refine ⟨fun a b ↦ ?_, fun k hk a b ↦ ?_⟩
  · change mollOp μ ρ r (ω (b, a)) = -mollOp μ ρ r (ω (a, b))
    rw [hω.1 a b, ← neg_one_smul ℝ (ω (a, b)), mollOp_def, convOp_smul, ← mollOp_def,
      neg_one_smul]
  · change ρ k (mollOp μ ρ r (ω (a, b))) =
      ∑ p, ∑ q, (conjMat k hk a p * conjMat k hk b q) • mollOp μ ρ r (ω (p, q))
    rw [mollOp_comm_unit hN μ hsc hr k hk (ω (a, b)), hω.2 k hk a b, moll_sum μ hsc hr]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [moll_sum μ hsc hr]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [mollOp_def, convOp_smul, ← mollOp_def]

/-- `extOne` maps Gårding `1`-forms into `formTwoSub` (`\label{def:gs-kfs-forms}`). -/
theorem ext_one_mem {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    (hη : η ∈ formOneSub ρ) (hg : IsGardingOne μ ρ η) :
    extOne ρ η ∈ formTwoSub ρ := by
  refine ⟨fun a b ↦ by
      change _ - _ = -(_ - _)
      abel,
    fun k hk a b ↦ ?_⟩
  have hterm : ∀ x y, ρ k (lieDeriv ρ (symBasis 𝕜 N x).val (symBasis 𝕜 N x).tr (η y)) =
      ∑ p, ∑ q, (conjMat k hk x p * conjMat k hk y q) •
        lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (η q) := fun x y ↦ by
    rw [lie_conj_sym μ hunit hsc k hk x (hg y), hη k hk y]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [lie_lin_sum μ hunit hsc _ _ _ _ fun q _ ↦ Submodule.smul_mem _ _ (hg q), Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [lie_lin_smul μ hunit hsc _ _ _ (hg q), smul_smul]
  change ρ k (lieDeriv ρ _ _ (η b) - lieDeriv ρ _ _ (η a)) =
    ∑ p, ∑ q, (conjMat k hk a p * conjMat k hk b q) •
      (lieDeriv ρ _ _ (η q) - lieDeriv ρ _ _ (η p))
  rw [map_sub, hterm a b, hterm b a]
  have hswap : ∑ p, ∑ q, (conjMat k hk b p * conjMat k hk a q) •
      lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (η q) =
      ∑ p, ∑ q, (conjMat k hk a p * conjMat k hk b q) •
      lieDeriv ρ (symBasis 𝕜 N q).val (symBasis 𝕜 N q).tr (η p) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [mul_comm]
  rw [hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ (smul_sub _ _ _).symm

/-- `codiffTwo` maps Gårding `2`-forms into `formOneSub` (`\label{def:gs-kfs-forms}`). -/
theorem codiff_two_mem {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    (hω : ω ∈ formTwoSub ρ) (hg : IsGardingTwo μ ρ ω) :
    codiffTwo ρ ω ∈ formOneSub ρ := fun k hk b ↦ by
  change ρ k (-∑ a, lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (a, b))) =
    ∑ q, conjMat k hk b q • (-∑ p, lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (ω (p, q)))
  rw [map_neg, map_sum]
  have hterm : ∀ a, ρ k (lieDeriv ρ (symBasis 𝕜 N a).val (symBasis 𝕜 N a).tr (ω (a, b))) =
      ∑ p, ∑ r, ∑ q, (conjMat k hk a p * conjMat k hk a r * conjMat k hk b q) •
        lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (ω (r, q)) := fun a ↦ by
    rw [lie_conj_sym μ hunit hsc k hk a (hg a b), hω.2 k hk a b]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [lie_lin_sum μ hunit hsc _ _ _ _ fun r _ ↦
      Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (hg r q), Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [lie_lin_sum μ hunit hsc _ _ _ _ fun q _ ↦ Submodule.smul_mem _ _ (hg r q), Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [lie_lin_smul μ hunit hsc _ _ _ (hg r q), smul_smul, mul_assoc]
  simp_rw [hterm]
  have hsum_eq : ∑ a, ∑ p, ∑ r, ∑ q,
      (conjMat k hk a p * conjMat k hk a r * conjMat k hk b q) •
        lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (ω (r, q)) =
      ∑ q, conjMat k hk b q •
        ∑ p, lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (ω (p, q)) := by
    rw [Finset.sum_comm]
    have h1 : ∀ p, ∑ a, ∑ r, ∑ q,
        (conjMat k hk a p * conjMat k hk a r * conjMat k hk b q) •
          lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (ω (r, q)) =
        ∑ q, conjMat k hk b q •
          lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (ω (p, q)) := fun p ↦ by
      rw [Finset.sum_comm]
      have h2 : ∀ r, ∑ a, ∑ q,
          (conjMat k hk a p * conjMat k hk a r * conjMat k hk b q) •
            lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (ω (r, q)) =
          ∑ q, ((if p = r then (1 : ℝ) else 0) * conjMat k hk b q) •
            lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (ω (r, q)) := fun r ↦ by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [← Finset.sum_smul, ← Finset.sum_mul, conj_mat_orth k hk p r]
      simp_rw [h2]
      rw [Finset.sum_eq_single p]
      · simp
      · intro r _ hr
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        simp [Ne.symm hr]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ (Finset.smul_sum).symm
  rw [hsum_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ (smul_neg _ _).symm

/-- `lapTwo` preserves `formTwoSub` on Gårding `2`-forms (`\label{def:gs-kfs-forms}`). -/
theorem lap_two_mem {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    (hω : ω ∈ formTwoSub ρ) (hg : IsGardingTwo μ ρ ω) :
    lapTwo ρ ω ∈ formTwoSub ρ := by
  refine ⟨fun a b ↦ ?_, fun k hk a b ↦ ?_⟩
  · change casimirOp ρ (ω (b, a)) = -casimirOp ρ (ω (a, b))
    rw [hω.1 a b, ← neg_one_smul ℝ (ω (a, b)), casimir_smul μ hunit hsc (-1) (hg a b),
      neg_one_smul]
  · change ρ k (casimirOp ρ (ω (a, b))) =
      ∑ p, ∑ q, (conjMat k hk a p * conjMat k hk b q) • casimirOp ρ (ω (p, q))
    rw [← casimir_comm_rep μ hunit hsc k (hg a b), hω.2 k hk a b,
      casimir_sum μ hunit hsc _ _ fun p _ ↦
        Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (hg p q)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [casimir_sum μ hunit hsc _ _ fun q _ ↦ Submodule.smul_mem _ _ (hg p q)]
    refine Finset.sum_congr rfl fun q _ ↦ casimir_smul μ hunit hsc _ (hg p q)

/-! ### 3. Bracket Contractions and Kuga Identities in Degrees 1 and 2 -/

/-- Expansion of `[X_p, X_q]` in the orthonormal basis `skewBasis 𝕜 N`
(`\label{prop:gs-kfs-kuga}`). -/
theorem bracket_pp_expand {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (p q : Fin (Module.finrank ℝ (SymLie 𝕜 N))) :
    (bracketPP (symBasis 𝕜 N p) (symBasis 𝕜 N q)).val =
      ∑ r, (-structConst 𝕜 N r p q) • (skewBasis 𝕜 N r).val := by
  have hs := congrArg SkewLie.toMat
    ((skewBasis 𝕜 N).sum_repr' (bracketPP (symBasis 𝕜 N p) (symBasis 𝕜 N q)))
  rw [map_sum] at hs
  change _ = (bracketPP (symBasis 𝕜 N p) (symBasis 𝕜 N q)).val at hs
  rw [← hs]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_smul]
  have hsc_eq : inner ℝ (skewBasis 𝕜 N r) (bracketPP (symBasis 𝕜 N p) (symBasis 𝕜 N q)) =
      -structConst 𝕜 N r p q := by
    rw [structConst, inner_bracketKP, neg_neg]
  rw [hsc_eq]
  rfl

/-- Degree-1 commutator contraction identity (`\label{prop:gs-kfs-kuga}`). -/
theorem bracket_sum_one {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    (hη : η ∈ formOneSub ρ) (hg : IsGardingOne μ ρ η) :
    ∑ p, ∑ q,
        inner ℝ (lieDeriv ρ (bracketPP (symBasis 𝕜 N p) (symBasis 𝕜 N q)).val
          (bracketPP (symBasis 𝕜 N p) (symBasis 𝕜 N q)).tr (η p)) (η q) =
      -∑ q, ∑ r, ‖lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (η q)‖ ^ 2 := by
  have hexp : ∀ p q,
      lieDeriv ρ (bracketPP (symBasis 𝕜 N p) (symBasis 𝕜 N q)).val
        (bracketPP (symBasis 𝕜 N p) (symBasis 𝕜 N q)).tr (η p) =
      ∑ r, (-structConst 𝕜 N r p q) •
        lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (η p) := fun p q ↦ by
    obtain ⟨L, hL⟩ := garding_isDiffVec μ hunit hsc (hg p)
    rw [(hL _ _).eq_lieDeriv, bracket_pp_expand p q, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, (hL _ (skewBasis 𝕜 N r).tr).eq_lieDeriv]
  simp_rw [hexp, sum_inner, inner_smul_left, conj_trivial]
  have hskew_inner : ∀ p q r,
      (-structConst 𝕜 N r p q) *
        inner ℝ (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (η p)) (η q) =
      inner ℝ ((-structConst 𝕜 N r q p) • η p)
        (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (η q)) := fun p q r ↦ by
    have hsk := hasLieDeriv_skew hunit
      (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc (hg p))
        (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr)
      (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc (hg q))
        (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr)
    have hneg : inner ℝ (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (η p)) (η q) =
        -inner ℝ (η p) (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (η q)) := by
      linarith
    rw [inner_smul_left, conj_trivial, struct_const_skew 𝕜 N r p q, hneg]
    ring
  simp_rw [hskew_inner]
  rw [Finset.sum_comm]
  have hinner_q : ∀ q, ∑ p, ∑ r,
      inner ℝ ((-structConst 𝕜 N r q p) • η p)
        (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (η q)) =
      -∑ r, ‖lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (η q)‖ ^ 2 := fun q ↦ by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← sum_inner]
    have hlin : ∑ p, (-structConst 𝕜 N r q p) • η p =
        -lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (η q) := by
      rw [form_one_skew hη (fun a ↦ garding_isDiffVec μ hunit hsc (hg a)) r q,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ neg_smul _ _
    rw [hlin, inner_neg_left, real_inner_self_eq_norm_sq]
  simp_rw [hinner_q, Finset.sum_neg_distrib]

/-- Degree-2 commutator contraction identity (`\label{prop:gs-kfs-kuga}`). -/
theorem bracket_sum_two {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    (hω : ω ∈ formTwoSub ρ) (hg : IsGardingTwo μ ρ ω) :
    ∑ c, ∑ p, ∑ q,
        inner ℝ (lieDeriv ρ (bracketPP (symBasis 𝕜 N p) (symBasis 𝕜 N q)).val
          (bracketPP (symBasis 𝕜 N p) (symBasis 𝕜 N q)).tr (ω (p, c))) (ω (q, c)) =
      -(1 / 2 : ℝ) * ∑ b, ∑ c, ∑ r,
        ‖lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (ω (b, c))‖ ^ 2 := by
  have hexp : ∀ c p q,
      lieDeriv ρ (bracketPP (symBasis 𝕜 N p) (symBasis 𝕜 N q)).val
        (bracketPP (symBasis 𝕜 N p) (symBasis 𝕜 N q)).tr (ω (p, c)) =
      ∑ r, (-structConst 𝕜 N r p q) •
        lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (ω (p, c)) := fun c p q ↦ by
    obtain ⟨L, hL⟩ := garding_isDiffVec μ hunit hsc (hg p c)
    rw [(hL _ _).eq_lieDeriv, bracket_pp_expand p q, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, (hL _ (skewBasis 𝕜 N r).tr).eq_lieDeriv]
  simp_rw [hexp, sum_inner, inner_smul_left, conj_trivial]
  have hskew_inner : ∀ c p q r,
      (-structConst 𝕜 N r p q) *
        inner ℝ (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (ω (p, c))) (ω (q, c)) =
      -inner ℝ (structConst 𝕜 N r q p • ω (p, c))
        (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (ω (q, c))) := fun c p q r ↦ by
    have hsk := hasLieDeriv_skew hunit
      (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc (hg p c))
        (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr)
      (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc (hg q c))
        (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr)
    have hneg : inner ℝ (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (ω (p, c)))
          (ω (q, c)) =
        -inner ℝ (ω (p, c)) (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (ω (q, c))) := by
      linarith
    rw [inner_smul_left, conj_trivial, struct_const_skew 𝕜 N r p q, hneg]
    ring
  simp_rw [hskew_inner]
  have hsum1 : ∑ c, ∑ p, ∑ q, ∑ r,
      -inner ℝ (structConst 𝕜 N r q p • ω (p, c))
        (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (ω (q, c))) =
      -∑ q, ∑ c, ∑ r,
        inner ℝ (∑ p, structConst 𝕜 N r q p • ω (p, c))
          (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (ω (q, c))) := by
    simp_rw [Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_comm]
    have hinner : ∀ p, ∑ c, ∑ q, ∑ r,
        inner ℝ (structConst 𝕜 N r q p • ω (p, c))
          (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (ω (q, c))) =
        ∑ q, ∑ c, ∑ r,
          inner ℝ (structConst 𝕜 N r q p • ω (p, c))
            (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (ω (q, c))) := fun p ↦
      Finset.sum_comm
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ (sum_inner _ _ _).symm
  rw [hsum1]
  have hsym : ∑ q, ∑ c, ∑ r,
      inner ℝ (∑ p, structConst 𝕜 N r c p • ω (q, p))
        (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (ω (q, c))) =
      ∑ q, ∑ c, ∑ r,
        inner ℝ (∑ p, structConst 𝕜 N r q p • ω (p, c))
          (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (ω (q, c))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun r _ ↦ ?_
    have h1 : ∑ p, structConst 𝕜 N r q p • ω (c, p) =
        -(∑ p, structConst 𝕜 N r q p • ω (p, c)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hω.1 p c, smul_neg]
    have h2 : lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (ω (c, q)) =
        -lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (ω (q, c)) := by
      rw [hω.1 q c, ← neg_one_smul ℝ (ω (q, c)),
        lie_lin_smul μ hunit hsc _ _ (-1) (hg q c), neg_one_smul]
    rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg]
  have htot : (∑ q, ∑ c, ∑ r,
        inner ℝ (∑ p, structConst 𝕜 N r q p • ω (p, c))
          (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (ω (q, c)))) +
      (∑ q, ∑ c, ∑ r,
        inner ℝ (∑ p, structConst 𝕜 N r c p • ω (q, p))
          (lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (ω (q, c)))) =
      ∑ q, ∑ c, ∑ r,
        ‖lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (ω (q, c))‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← inner_add_left,
      ← form_two_skew hω (fun a b ↦ garding_isDiffVec μ hunit hsc (hg a b)) r q c,
      real_inner_self_eq_norm_sq]
  linarith

/-- **Kuga identity in degree 1**: `(1/2) ‖d_1 η‖² + ‖d_1^* η‖² = ⟪L_1 η, η⟫`
(`\label{prop:gs-kfs-kuga}`). -/
theorem kuga_one {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {η : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    (hη : η ∈ formOneSub ρ) (hg : IsGardingOne μ ρ η) :
    (1 / 2 : ℝ) * ‖extOne ρ η‖ ^ 2 + ‖codiffOne ρ η‖ ^ 2 = inner ℝ (lapOne ρ η) η := by
  have hd1 : (1 / 2 : ℝ) * ‖extOne ρ η‖ ^ 2 =
      (∑ p, ∑ q, ‖lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (η q)‖ ^ 2) -
      (∑ p, ∑ q, inner ℝ (lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (η q))
        (lieDeriv ρ (symBasis 𝕜 N q).val (symBasis 𝕜 N q).tr (η p))) := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    have hpt : ∀ p q, ‖(extOne ρ η) (p, q)‖ ^ 2 =
        ‖lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (η q)‖ ^ 2 +
        ‖lieDeriv ρ (symBasis 𝕜 N q).val (symBasis 𝕜 N q).tr (η p)‖ ^ 2 -
        2 * inner ℝ (lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (η q))
          (lieDeriv ρ (symBasis 𝕜 N q).val (symBasis 𝕜 N q).tr (η p)) := fun p q ↦ by
      rw [ext_one_apply, norm_sub_sq_real]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsw : ∑ p, ∑ q, ‖lieDeriv ρ (symBasis 𝕜 N q).val (symBasis 𝕜 N q).tr (η p)‖ ^ 2 =
        ∑ p, ∑ q, ‖lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (η q)‖ ^ 2 :=
      Finset.sum_comm
    rw [hsw]
    ring
  have hcod : ‖codiffOne ρ η‖ ^ 2 =
      ∑ p, ∑ q, inner ℝ (lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (η p))
        (lieDeriv ρ (symBasis 𝕜 N q).val (symBasis 𝕜 N q).tr (η q)) := by
    rw [codiff_one_def, norm_neg, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun p _ ↦ inner_sum _ _ _
  have hcross : ∀ p q,
      inner ℝ (lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (η p))
        (lieDeriv ρ (symBasis 𝕜 N q).val (symBasis 𝕜 N q).tr (η q)) -
      inner ℝ (lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (η q))
        (lieDeriv ρ (symBasis 𝕜 N q).val (symBasis 𝕜 N q).tr (η p)) =
      inner ℝ (lieDeriv ρ (bracketPP (symBasis 𝕜 N p) (symBasis 𝕜 N q)).val
        (bracketPP (symBasis 𝕜 N p) (symBasis 𝕜 N q)).tr (η p)) (η q) := fun p q ↦ by
    have h1 := hasLieDeriv_skew hunit
      (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc
        (garding_lieDeriv μ hunit hsc (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (hg p)))
        (symBasis 𝕜 N q).val (symBasis 𝕜 N q).tr)
      (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc (hg q))
        (symBasis 𝕜 N q).val (symBasis 𝕜 N q).tr)
    have h2 := hasLieDeriv_skew hunit
      (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc
        (garding_lieDeriv μ hunit hsc (symBasis 𝕜 N q).val (symBasis 𝕜 N q).tr (hg p)))
        (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr)
      (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc (hg q))
        (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr)
    have hbr := garding_bracket μ hunit hsc (symBasis 𝕜 N p).val (symBasis 𝕜 N q).val
      (symBasis 𝕜 N p).tr (symBasis 𝕜 N q).tr (hg p)
    have heq_br : inner ℝ (lieDeriv ρ (bracketPP (symBasis 𝕜 N p) (symBasis 𝕜 N q)).val
        (bracketPP (symBasis 𝕜 N p) (symBasis 𝕜 N q)).tr (η p)) (η q) =
        inner ℝ (lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr
          (lieDeriv ρ (symBasis 𝕜 N q).val (symBasis 𝕜 N q).tr (η p))) (η q) -
        inner ℝ (lieDeriv ρ (symBasis 𝕜 N q).val (symBasis 𝕜 N q).tr
          (lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (η p))) (η q) := by
      rw [← inner_sub_left]
      congr 1
      simpa only [bracketPP_val] using hbr.symm
    rw [heq_br, real_inner_comm (lieDeriv ρ (symBasis 𝕜 N q).val (symBasis 𝕜 N q).tr (η p))
      (lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (η q))]
    linarith
  have hlap : inner ℝ (lapOne ρ η) η =
      (∑ p, ∑ q, ‖lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (η q)‖ ^ 2) -
      (∑ q, ∑ r, ‖lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (η q)‖ ^ 2) := by
    rw [PiLp.inner_apply]
    have hpt : ∀ q, inner ℝ ((lapOne ρ η) q) (η q) =
        (∑ p, ‖lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (η q)‖ ^ 2) -
        (∑ r, ‖lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (η q)‖ ^ 2) := fun q ↦ by
      rw [lap_one_apply, casimir_inner μ hunit hsc (hg q) (hg q)]
      simp_rw [real_inner_self_eq_norm_sq]
    simp_rw [hpt, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_comm
  rw [hd1, hcod, hlap]
  have hcomb : (∑ p, ∑ q, inner ℝ (lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (η p))
        (lieDeriv ρ (symBasis 𝕜 N q).val (symBasis 𝕜 N q).tr (η q))) -
      (∑ p, ∑ q, inner ℝ (lieDeriv ρ (symBasis 𝕜 N p).val (symBasis 𝕜 N p).tr (η q))
        (lieDeriv ρ (symBasis 𝕜 N q).val (symBasis 𝕜 N q).tr (η p))) =
      -∑ q, ∑ r, ‖lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (η q)‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, hcross]
    exact bracket_sum_one μ hunit hsc hη hg
  linarith

/-- **Kuga identity in degree 2**: `(1/3) ‖d_2 ω‖² + 2 ‖d_2^* ω‖² = ⟪L_2 ω, ω⟫`
(`\label{prop:gs-kfs-kuga}`). -/
theorem kuga_two {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {ω : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie 𝕜 N)) × Fin (Module.finrank ℝ (SymLie 𝕜 N)) ↦ W}
    (hω : ω ∈ formTwoSub ρ) (hg : IsGardingTwo μ ρ ω) :
    (1 / 3 : ℝ) * ‖extTwo ρ ω‖ ^ 2 + 2 * ‖codiffTwo ρ ω‖ ^ 2 = inner ℝ (lapTwo ρ ω) ω := by
  let X := fun a ↦ symBasis 𝕜 N a
  have hd2 : (1 / 3 : ℝ) * ‖extTwo ρ ω‖ ^ 2 =
      (∑ a, ∑ b, ∑ c, ‖lieDeriv ρ (X a).val (X a).tr (ω (b, c))‖ ^ 2) -
      2 * (∑ c, ∑ p, ∑ q, inner ℝ (lieDeriv ρ (X p).val (X p).tr (ω (q, c)))
        (lieDeriv ρ (X q).val (X q).tr (ω (p, c)))) := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hpt : ∀ a b c, ‖(extTwo ρ ω) (a, b, c)‖ ^ 2 =
        ‖lieDeriv ρ (X a).val (X a).tr (ω (b, c))‖ ^ 2 +
        ‖lieDeriv ρ (X b).val (X b).tr (ω (c, a))‖ ^ 2 +
        ‖lieDeriv ρ (X c).val (X c).tr (ω (a, b))‖ ^ 2 +
        2 * inner ℝ (lieDeriv ρ (X a).val (X a).tr (ω (b, c)))
          (lieDeriv ρ (X b).val (X b).tr (ω (c, a))) +
        2 * inner ℝ (lieDeriv ρ (X b).val (X b).tr (ω (c, a)))
          (lieDeriv ρ (X c).val (X c).tr (ω (a, b))) +
        2 * inner ℝ (lieDeriv ρ (X c).val (X c).tr (ω (a, b)))
          (lieDeriv ρ (X a).val (X a).tr (ω (b, c))) := fun a b c ↦ by
      rw [ext_two_apply, norm_add_sq_real, norm_add_sq_real, inner_add_left,
        real_inner_comm (lieDeriv ρ (X a).val (X a).tr (ω (b, c)))
          (lieDeriv ρ (X c).val (X c).tr (ω (a, b)))]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcyc1 : ∀ {F : Fin (Module.finrank ℝ (SymLie 𝕜 N)) →
        Fin (Module.finrank ℝ (SymLie 𝕜 N)) → Fin (Module.finrank ℝ (SymLie 𝕜 N)) → ℝ},
        ∑ a, ∑ b, ∑ c, F b c a = ∑ a, ∑ b, ∑ c, F a b c := fun {F} ↦ by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
    have hcyc2 : ∀ {F : Fin (Module.finrank ℝ (SymLie 𝕜 N)) →
        Fin (Module.finrank ℝ (SymLie 𝕜 N)) → Fin (Module.finrank ℝ (SymLie 𝕜 N)) → ℝ},
        ∑ a, ∑ b, ∑ c, F c a b = ∑ a, ∑ b, ∑ c, F a b c := fun {F} ↦ by
      rw [← hcyc1 (F := fun a b c ↦ F c a b)]
    rw [hcyc1 (F := fun a b c ↦ ‖lieDeriv ρ (X a).val (X a).tr (ω (b, c))‖ ^ 2),
      hcyc2 (F := fun a b c ↦ ‖lieDeriv ρ (X a).val (X a).tr (ω (b, c))‖ ^ 2),
      hcyc1 (F := fun a b c ↦ inner ℝ (lieDeriv ρ (X a).val (X a).tr (ω (b, c)))
        (lieDeriv ρ (X b).val (X b).tr (ω (c, a)))),
      hcyc2 (F := fun a b c ↦ inner ℝ (lieDeriv ρ (X a).val (X a).tr (ω (b, c)))
        (lieDeriv ρ (X b).val (X b).tr (ω (c, a))))]
    have hneg_in : ∑ a, ∑ b, ∑ c, inner ℝ (lieDeriv ρ (X a).val (X a).tr (ω (b, c)))
        (lieDeriv ρ (X b).val (X b).tr (ω (c, a))) =
        -∑ c, ∑ p, ∑ q, inner ℝ (lieDeriv ρ (X p).val (X p).tr (ω (q, c)))
          (lieDeriv ρ (X q).val (X q).tr (ω (p, c))) := by
      rw [← Finset.sum_neg_distrib]
      simp_rw [← Finset.sum_neg_distrib]
      rw [← hcyc2 (F := fun c p q ↦ -inner ℝ (lieDeriv ρ (X p).val (X p).tr (ω (q, c)))
        (lieDeriv ρ (X q).val (X q).tr (ω (p, c))))]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ ?_
      have hwca : lieDeriv ρ (X b).val (X b).tr (ω (c, a)) =
          -lieDeriv ρ (X b).val (X b).tr (ω (a, c)) := by
        rw [hω.1 a c, ← neg_one_smul ℝ (ω (a, c)),
          lie_lin_smul μ hunit hsc _ _ (-1) (hg a c), neg_one_smul]
      rw [hwca, inner_neg_right]
    rw [hneg_in]
    ring
  have hcod : ‖codiffTwo ρ ω‖ ^ 2 =
      ∑ c, ∑ p, ∑ q, inner ℝ (lieDeriv ρ (X p).val (X p).tr (ω (p, c)))
        (lieDeriv ρ (X q).val (X q).tr (ω (q, c))) := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [codiff_two_apply, norm_neg, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun p _ ↦ inner_sum _ _ _
  have hcross : ∀ c p q,
      inner ℝ (lieDeriv ρ (X p).val (X p).tr (ω (p, c)))
        (lieDeriv ρ (X q).val (X q).tr (ω (q, c))) -
      inner ℝ (lieDeriv ρ (X p).val (X p).tr (ω (q, c)))
        (lieDeriv ρ (X q).val (X q).tr (ω (p, c))) =
      inner ℝ (lieDeriv ρ (bracketPP (X p) (X q)).val
        (bracketPP (X p) (X q)).tr (ω (p, c))) (ω (q, c)) := fun c p q ↦ by
    have h1 := hasLieDeriv_skew hunit
      (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc
        (garding_lieDeriv μ hunit hsc (X p).val (X p).tr (hg p c))) (X q).val (X q).tr)
      (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc (hg q c)) (X q).val (X q).tr)
    have h2 := hasLieDeriv_skew hunit
      (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc
        (garding_lieDeriv μ hunit hsc (X q).val (X q).tr (hg p c))) (X p).val (X p).tr)
      (isDiffVec_hasDeriv (garding_isDiffVec μ hunit hsc (hg q c)) (X p).val (X p).tr)
    have hbr := garding_bracket μ hunit hsc (X p).val (X q).val (X p).tr (X q).tr (hg p c)
    have heq_br : inner ℝ (lieDeriv ρ (bracketPP (X p) (X q)).val
        (bracketPP (X p) (X q)).tr (ω (p, c))) (ω (q, c)) =
        inner ℝ (lieDeriv ρ (X p).val (X p).tr (lieDeriv ρ (X q).val (X q).tr (ω (p, c))))
          (ω (q, c)) -
        inner ℝ (lieDeriv ρ (X q).val (X q).tr (lieDeriv ρ (X p).val (X p).tr (ω (p, c))))
          (ω (q, c)) := by
      rw [← inner_sub_left]
      congr 1
      simpa only [bracketPP_val] using hbr.symm
    rw [heq_br, real_inner_comm (lieDeriv ρ (X q).val (X q).tr (ω (p, c)))
      (lieDeriv ρ (X p).val (X p).tr (ω (q, c)))]
    linarith
  have hlap : inner ℝ (lapTwo ρ ω) ω =
      (∑ a, ∑ b, ∑ c, ‖lieDeriv ρ (X a).val (X a).tr (ω (b, c))‖ ^ 2) -
      (∑ b, ∑ c, ∑ r, ‖lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (ω (b, c))‖ ^ 2) := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    have hpt : ∀ b c, inner ℝ ((lapTwo ρ ω) (b, c)) (ω (b, c)) =
        (∑ a, ‖lieDeriv ρ (X a).val (X a).tr (ω (b, c))‖ ^ 2) -
        (∑ r, ‖lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (ω (b, c))‖ ^ 2) :=
      fun b c ↦ by
        dsimp only [X]
        rw [lap_two_apply, casimir_inner μ hunit hsc (hg b c) (hg b c)]
        simp_rw [real_inner_self_eq_norm_sq]
    simp_rw [hpt, Finset.sum_sub_distrib]
    congr 1
    have hsw : ∑ b, ∑ c, ∑ a, ‖lieDeriv ρ (X a).val (X a).tr (ω (b, c))‖ ^ 2 =
        ∑ a, ∑ b, ∑ c, ‖lieDeriv ρ (X a).val (X a).tr (ω (b, c))‖ ^ 2 := by
      have h1 : ∀ b, ∑ c, ∑ a, ‖lieDeriv ρ (X a).val (X a).tr (ω (b, c))‖ ^ 2 =
          ∑ a, ∑ c, ‖lieDeriv ρ (X a).val (X a).tr (ω (b, c))‖ ^ 2 := fun b ↦ Finset.sum_comm
      simp_rw [h1]
      exact Finset.sum_comm
    exact hsw
  rw [hd2, hcod, hlap]
  have hcomb : (∑ c, ∑ p, ∑ q, inner ℝ (lieDeriv ρ (X p).val (X p).tr (ω (p, c)))
        (lieDeriv ρ (X q).val (X q).tr (ω (q, c)))) -
      (∑ c, ∑ p, ∑ q, inner ℝ (lieDeriv ρ (X p).val (X p).tr (ω (q, c)))
        (lieDeriv ρ (X q).val (X q).tr (ω (p, c)))) =
      -(1 / 2 : ℝ) * ∑ b, ∑ c, ∑ r,
        ‖lieDeriv ρ (skewBasis 𝕜 N r).val (skewBasis 𝕜 N r).tr (ω (b, c))‖ ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, hcross]
    exact bracket_sum_two μ hunit hsc hω hg
  linarith

/-- Ground realization exercising `formOneSub` and `formTwoSub` at `N = 3`
(`\label{prop:gs-kfs-ground}`). -/
theorem ground_kuga_form
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin 3) ℝ) ℝ) :
    (0 : PiLp 2 fun _ : Fin (Module.finrank ℝ (SymLie ℝ 3)) ↦ ℝ) ∈ formOneSub ρ ∧
    (0 : PiLp 2 fun _ :
      Fin (Module.finrank ℝ (SymLie ℝ 3)) × Fin (Module.finrank ℝ (SymLie ℝ 3)) ↦ ℝ) ∈
      formTwoSub ρ :=
  ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.KugaFormSpace
