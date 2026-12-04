module

public import PaperLib.Algebra.Lie.KostantSlice.Basic
public import PaperLib.Algebra.Lie.KostantSlice.Invariants
public import PaperLib.RepresentationTheory.QuantumVertex.BRSTNilpotency
public import Mathlib.Algebra.Lie.TraceForm
public import TauCeti.Algebra.Homology.DG.Algebra.Defs
public import TauCeti.Algebra.Homology.DG.Module.Cohomology
public import TauCeti.Algebra.Homology.DG.Module.Defs
public import TauCeti.Algebra.Lie.Current.Vacuum.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.Current.Enveloping
import TauCeti.Algebra.Lie.Current.LeftIdeal
import TauCeti.Algebra.Lie.Current.ResidueCocycle

/-!
# Quantum Drinfeld--Sokolov Reduction and Principal $W$-Algebras

Formalizes quantum BRST cohomology, principal quantum Drinfeld--Sokolov (DS) reduction, the
principal $W$-algebra state space, and Feigin--Frenkel central-charge duality unconditionally under
standard Lean axioms:

1. **Quantum BRST cohomology**: realizes `(BRSTSpace M d K, brstDifferential)` as a
   differential graded left module `brstDGLeftModule` over `K` with trivial grading and zero
   differential (`TauCeti.IsDGLeftModule`), defines `BRSTCohomology`, its internal `ℤ`-grading
   `BRSTCohomologyDeg`, and the degree-`0` quantum reduction `QuantumDSReduction`, and proves
   `brstCohomologyZeroDimEquiv` for $d = 0$.
2. **Positive nilradical nilpotency & principal DS character**: proves
   `isNilpotent_posNilradical` for `b.posNilradical`, orthogonality
   `killingForm_eq_zero_of_mem_principalGrade` of non-opposite principal graded pieces under the
   Killing form, `killingForm_eq_zero_of_mem_posNilradical`, the non-degenerate Lie-algebra
   character `principalDSCharacter b` on `b.posNilradical`, and non-vanishing witnesses
   `principalDSCharacter_ne_zero` and `principalDSCharacter_slTwo_ne_zero`.
3. **Principal quantum Drinfeld--Sokolov reduction**: constructs the smooth loop-algebra action
   `affinePosNilradicalLoopAction` on the level-`(-k)` affine vacuum module
   `TauCeti.CurrentAlgebra.VacuumModule`, defines `principalDSDifferential` and its square-zero
   property `principalDSDifferential_sq_eq_zero`, and defines the principal $W$-algebra state space
   `PrincipalWAlgebraSpace` as degree-`0` BRST cohomology, with a concrete `sl₂` witness.
4. **Central charge & Feigin--Frenkel duality**: defines `principalWCentralCharge`, proves the
   Kac--Roan--Wakimoto decomposition (`principalWCentralCharge_kac_roan_wakimoto`), specializes to
   the Virasoro central charge for `sl₂` (`principalWCentralCharge_slTwo_eq`), and proves
   Feigin--Frenkel duality in both simply-laced and general laced types
   (`feiginFrenkel_duality_simplyLaced`, `feiginFrenkel_duality_general`).
-/

public section

noncomputable section

open Finset LieAlgebra LieModule TauCeti
open scoped DirectSum LaurentPolynomial TensorProduct

namespace WAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Section 1: Quantum BRST Cohomology and Graded Structure -/

section BRSTCohomology

private lemma isHomogeneous_brstDifferential (M : Type*) {d : ℕ} {K N : Type*} [Field K]
    [AddCommGroup M] [Module K M] [LieRing N] [LieAlgebra K N]
    (basisN : Module.Basis (Fin d) K N)
    (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) (χ : N →ₗ[K] K) :
    TauCeti.LinearMap.IsHomogeneous (brstDifferential M basisN ρ hρ χ)
      (brstGrading M d K) (brstGrading M d K) 1 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hz ↦
    brstDifferential_mem_brstGrading basisN ρ hρ χ hz

/-- The quantum BRST complex `(BRSTSpace M d K, brstDifferential)` as a differential graded
left module over `K` with trivial grading and zero differential. -/
theorem brstDGLeftModule (M : Type*) {d : ℕ} {K N : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [LieRing N] [LieAlgebra K N] [LieRing.IsNilpotent N]
    (basisN : Module.Basis (Fin d) K N) (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) (χ : N →ₗ[K] K)
    (hχ : ∀ x y : N, χ ⁅x, y⁆ = 0)
    [DirectSum.Decomposition (brstGrading M d K)] :
    TauCeti.IsDGLeftModule (TauCeti.isDGAlgebra_trivialGrading K) (brstGrading M d K)
      (brstDifferential M basisN ρ hρ χ) where
  isHomogeneous := isHomogeneous_brstDifferential M basisN ρ hρ χ
  sq_zero x := by
    have h := LinearMap.congr_fun (brstDifferential_comp_eq_zero M basisN ρ hρ χ hχ) x
    simpa using h
  leibniz {p a} ha x := by
    rcases (TauCeti.mem_trivialGrading_iff K K).mp ha with rfl | rfl <;> simp

/-- Quantum BRST cohomology $H^\bullet_{\mathrm{BRST}}(N, M) = \ker Q / \mathrm{im}\, Q$. -/
abbrev BRSTCohomology (M : Type*) {d : ℕ} {K N : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [LieRing N] [LieAlgebra K N] [LieRing.IsNilpotent N]
    (basisN : Module.Basis (Fin d) K N) (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) (χ : N →ₗ[K] K)
    (hχ : ∀ x y : N, χ ⁅x, y⁆ = 0)
    [DirectSum.Decomposition (brstGrading M d K)] : Type _ :=
  (brstDGLeftModule M basisN ρ hρ χ hχ).Cohomology

/-- Canonical quotient map from BRST cocycles $\ker Q$ to `BRSTCohomology`. -/
def brstCohomologyMk {M : Type*} {d : ℕ} {K N : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [LieRing N] [LieAlgebra K N] [LieRing.IsNilpotent N]
    (basisN : Module.Basis (Fin d) K N) (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) (χ : N →ₗ[K] K)
    (hχ : ∀ x y : N, χ ⁅x, y⁆ = 0) [DirectSum.Decomposition (brstGrading M d K)]
    (z : (brstDGLeftModule M basisN ρ hρ χ hχ).cycles) :
    BRSTCohomology M basisN ρ hρ χ hχ :=
  Submodule.Quotient.mk z

/-- Definitional equation for `brstCohomologyMk`. -/
lemma brstCohomologyMk_def {M : Type*} {d : ℕ} {K N : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [LieRing N] [LieAlgebra K N] [LieRing.IsNilpotent N]
    (basisN : Module.Basis (Fin d) K N) (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) (χ : N →ₗ[K] K)
    (hχ : ∀ x y : N, χ ⁅x, y⁆ = 0) [DirectSum.Decomposition (brstGrading M d K)]
    (z : (brstDGLeftModule M basisN ρ hρ χ hχ).cycles) :
    brstCohomologyMk basisN ρ hρ χ hχ z =
      (Submodule.Quotient.mk z : BRSTCohomology M basisN ρ hρ χ hχ) := by
  rw [brstCohomologyMk]

/-- A BRST cocycle represents zero in cohomology iff it lies in $\mathrm{im}\, Q$. -/
theorem brstCohomologyMk_eq_zero_iff {M : Type*} {d : ℕ} {K N : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [LieRing N] [LieAlgebra K N] [LieRing.IsNilpotent N]
    (basisN : Module.Basis (Fin d) K N) (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) (χ : N →ₗ[K] K)
    (hχ : ∀ x y : N, χ ⁅x, y⁆ = 0) [DirectSum.Decomposition (brstGrading M d K)]
    (z : (brstDGLeftModule M basisN ρ hρ χ hχ).cycles) :
    brstCohomologyMk basisN ρ hρ χ hχ z = 0 ↔
      z ∈ (brstDGLeftModule M basisN ρ hρ χ hχ).boundaries := by
  rw [brstCohomologyMk_def, (brstDGLeftModule M basisN ρ hρ χ hχ).quotientMk_eq_zero_iff]

/-- Every coboundary $Q(x)$ represents the zero cohomology class. -/
@[simp]
theorem brstCohomologyMk_differential_eq_zero (M : Type*) {d : ℕ} {K N : Type*} [Field K]
    [CharZero K] [AddCommGroup M] [Module K M] [LieRing N] [LieAlgebra K N]
    [LieRing.IsNilpotent N] (basisN : Module.Basis (Fin d) K N)
    (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) (χ : N →ₗ[K] K)
    (hχ : ∀ x y : N, χ ⁅x, y⁆ = 0) [DirectSum.Decomposition (brstGrading M d K)]
    (x : BRSTSpace M d K) :
    brstCohomologyMk basisN ρ hρ χ hχ ⟨brstDifferential M basisN ρ hρ χ x,
      (brstDGLeftModule M basisN ρ hρ χ hχ).map_mem_cycles x⟩ = 0 := by
  rw [brstCohomologyMk_def, (brstDGLeftModule M basisN ρ hρ χ hχ).quotientMk_map_eq_zero]

private lemma isHomogeneous_brstBoundaries (M : Type*) {d : ℕ} {K N : Type*} [Field K]
    [CharZero K] [AddCommGroup M] [Module K M] [LieRing N] [LieAlgebra K N]
    [LieRing.IsNilpotent N] (basisN : Module.Basis (Fin d) K N)
    (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) (χ : N →ₗ[K] K)
    (hχ : ∀ x y : N, χ ⁅x, y⁆ = 0) [DirectSum.Decomposition (brstGrading M d K)] :
    DirectSum.SetLike.IsHomogeneous (brstDGLeftModule M basisN ρ hρ χ hχ).cyclesDeg
      ((brstDGLeftModule M basisN ρ hρ χ hχ).boundaries.restrictScalars K) := by
  intro p z hz
  change z ∈ (brstDGLeftModule M basisN ρ hρ χ hχ).boundaries at hz
  change (DirectSum.decompose (brstDGLeftModule M basisN ρ hρ χ hχ).cyclesDeg z p :
      (brstDGLeftModule M basisN ρ hρ χ hχ).cycles) ∈
    (brstDGLeftModule M basisN ρ hρ χ hχ).boundaries
  rw [TauCeti.IsDGLeftModule.mem_boundaries] at hz ⊢
  rw [TauCeti.IsDGLeftModule.coe_decompose_cyclesDeg]
  exact (brstDGLeftModule M basisN ρ hρ χ hχ).decompose_mem_range hz p

/-- The degree-`p` ghost-number subspace $H^p_{\mathrm{BRST}}(N, M)$ of BRST cohomology. -/
def BRSTCohomologyDeg (M : Type*) {d : ℕ} {K N : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [LieRing N] [LieAlgebra K N] [LieRing.IsNilpotent N]
    (basisN : Module.Basis (Fin d) K N) (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) (χ : N →ₗ[K] K)
    (hχ : ∀ x y : N, χ ⁅x, y⁆ = 0) [DirectSum.Decomposition (brstGrading M d K)] (p : ℤ) :
    Submodule K (BRSTCohomology M basisN ρ hρ χ hχ) :=
  ((brstDGLeftModule M basisN ρ hρ χ hχ).cyclesDeg p).map
    ((brstDGLeftModule M basisN ρ hρ χ hχ).boundaries.mkQ.restrictScalars K)

/-- Definitional equation for `BRSTCohomologyDeg`. -/
lemma BRSTCohomologyDeg_def (M : Type*) {d : ℕ} {K N : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [LieRing N] [LieAlgebra K N] [LieRing.IsNilpotent N]
    (basisN : Module.Basis (Fin d) K N) (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) (χ : N →ₗ[K] K)
    (hχ : ∀ x y : N, χ ⁅x, y⁆ = 0) [DirectSum.Decomposition (brstGrading M d K)] (p : ℤ) :
    BRSTCohomologyDeg M basisN ρ hρ χ hχ p =
      ((brstDGLeftModule M basisN ρ hρ χ hχ).cyclesDeg p).map
        ((brstDGLeftModule M basisN ρ hρ χ hχ).boundaries.mkQ.restrictScalars K) := by
  rw [BRSTCohomologyDeg]

/-- A cohomology class has ghost degree $p$ iff it is represented by a degree-$p$ cocycle. -/
theorem mem_BRSTCohomologyDeg_iff (M : Type*) {d : ℕ} {K N : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [LieRing N] [LieAlgebra K N] [LieRing.IsNilpotent N]
    (basisN : Module.Basis (Fin d) K N) (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) (χ : N →ₗ[K] K)
    (hχ : ∀ x y : N, χ ⁅x, y⁆ = 0) [DirectSum.Decomposition (brstGrading M d K)] (p : ℤ)
    (c : BRSTCohomology M basisN ρ hρ χ hχ) :
    c ∈ BRSTCohomologyDeg M basisN ρ hρ χ hχ p ↔
      ∃ z : (brstDGLeftModule M basisN ρ hρ χ hχ).cycles,
        (z : BRSTSpace M d K) ∈ brstGrading M d K p ∧
          brstCohomologyMk basisN ρ hρ χ hχ z = c := by
  rw [BRSTCohomologyDeg_def, Submodule.mem_map]
  refine ⟨fun ⟨z, hz, hzc⟩ ↦ ⟨z, ?_, ?_⟩, fun ⟨z, hz, hzc⟩ ↦ ⟨z, ?_, ?_⟩⟩
  · simpa [TauCeti.IsDGLeftModule.mem_cyclesDeg] using hz
  · rw [brstCohomologyMk_def]; exact hzc
  · simpa [TauCeti.IsDGLeftModule.mem_cyclesDeg] using hz
  · rw [brstCohomologyMk_def] at hzc; exact hzc

/-- Quantum BRST cohomology decomposes internally by ghost number:
$H^\bullet_{\mathrm{BRST}}(N, M) = \bigoplus_{p \in \mathbb{Z}} H^p_{\mathrm{BRST}}(N, M)$. -/
theorem isInternal_BRSTCohomologyDeg (M : Type*) {d : ℕ} {K N : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [LieRing N] [LieAlgebra K N] [LieRing.IsNilpotent N]
    (basisN : Module.Basis (Fin d) K N) (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) (χ : N →ₗ[K] K)
    (hχ : ∀ x y : N, χ ⁅x, y⁆ = 0) [DirectSum.Decomposition (brstGrading M d K)] :
    DirectSum.IsInternal (BRSTCohomologyDeg M basisN ρ hρ χ hχ) := by
  let hdg := brstDGLeftModule M basisN ρ hρ χ hχ
  let B := hdg.boundaries.restrictScalars K
  let q : hdg.cycles →ₗ[K] BRSTCohomology M basisN ρ hρ χ hχ :=
    hdg.boundaries.mkQ.restrictScalars K
  have hhom : DirectSum.SetLike.IsHomogeneous hdg.cyclesDeg B :=
    isHomogeneous_brstBoundaries M basisN ρ hρ χ hχ
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]
    intro p
    rw [Submodule.disjoint_def]
    intro c hcp hcsup
    rw [BRSTCohomologyDeg_def, Submodule.mem_map] at hcp
    rcases hcp with ⟨z, hz, rfl⟩
    have hz_mem : z ∈ B ⊔ ⨆ (j : ℤ) (_ : j ≠ p), hdg.cyclesDeg j := by
      have hmap : q z ∈ Submodule.map q (⨆ (j : ℤ) (_ : j ≠ p), hdg.cyclesDeg j) := by
        have heq : (⨆ (j : ℤ) (_ : j ≠ p), BRSTCohomologyDeg M basisN ρ hρ χ hχ j) =
            Submodule.map q (⨆ (j : ℤ) (_ : j ≠ p), hdg.cyclesDeg j) := by
          simp only [BRSTCohomologyDeg_def, Submodule.map_iSup]
          rfl
        rwa [← heq]
      rw [Submodule.mem_map] at hmap
      rcases hmap with ⟨w, hw, hwz⟩
      have hsub : z - w ∈ B := by
        change z - w ∈ hdg.boundaries
        rw [← hdg.quotientMk_eq_zero_iff]
        change q (z - w) = 0
        rw [map_sub, hwz, sub_self]
      simpa using Submodule.add_mem_sup hsub hw
    have hp_comp : (DirectSum.decompose hdg.cyclesDeg z p : hdg.cycles) ∈ B := by
      rw [Submodule.mem_sup] at hz_mem
      rcases hz_mem with ⟨b, hb, w, hw, rfl⟩
      rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
      have hw0 : (DirectSum.decompose hdg.cyclesDeg w p : hdg.cycles) = 0 := by
        refine Submodule.iSup_induction (fun j ↦ ⨆ (_ : j ≠ p), hdg.cyclesDeg j)
          (motive := fun u ↦ (DirectSum.decompose hdg.cyclesDeg u p : hdg.cycles) = 0) hw
          (fun j u hu ↦ ?_) (by simp)
          (fun u v hu hv ↦ by
            simp [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, hu, hv])
        by_cases hjp : j = p
        · subst hjp
          have hu0 : u = 0 := by simpa using hu
          subst hu0; simp
        · simp only [iSup_pos hjp] at hu
          exact DirectSum.decompose_of_mem_ne hdg.cyclesDeg hu hjp
      rw [hw0, add_zero]
      exact hhom p hb
    have hzp : (DirectSum.decompose hdg.cyclesDeg z p : hdg.cycles) = z :=
      DirectSum.decompose_of_mem_same hdg.cyclesDeg hz
    rw [hzp] at hp_comp
    exact hdg.quotientMk_eq_zero_iff.mpr hp_comp
  · have htop : (⨆ p : ℤ, BRSTCohomologyDeg M basisN ρ hρ χ hχ p) =
        Submodule.map q (⨆ p : ℤ, hdg.cyclesDeg p) := by
      simp only [BRSTCohomologyDeg_def, Submodule.map_iSup]
      rfl
    rw [htop, hdg.iSup_cyclesDeg_eq_top, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective hdg.boundaries)

/-- Quantum Drinfeld--Sokolov reduction $H^0_{\mathrm{BRST}}(N, M)$ as the ghost-number-`0`
BRST cohomology space. -/
abbrev QuantumDSReduction (M : Type*) {d : ℕ} {K N : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [LieRing N] [LieAlgebra K N] [LieRing.IsNilpotent N]
    (basisN : Module.Basis (Fin d) K N) (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) (χ : N →ₗ[K] K)
    (hχ : ∀ x y : N, χ ⁅x, y⁆ = 0) [DirectSum.Decomposition (brstGrading M d K)] : Type _ :=
  ↥(BRSTCohomologyDeg M basisN ρ hρ χ hχ 0)

private lemma brstDifferential_zero_dim (M : Type*) {K N : Type*} [Field K] [AddCommGroup M]
    [Module K M] [LieRing N] [LieAlgebra K N] (basisN : Module.Basis (Fin 0) K N)
    (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) (χ : N →ₗ[K] K) :
    brstDifferential M basisN ρ hρ χ = 0 := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨A, B, hAB⟩ := exists_mMode_cMode_bound M basisN ρ hρ z
  rw [brstDifferential_def, LinearMap.add_apply, LinearMap.add_apply,
    dMat_apply_eq_sum M basisN ρ hρ hAB, dGh_apply, dChi_def]
  simp

private def brstSpaceZeroDimEquiv (M K : Type*) [Field K] [AddCommGroup M] [Module K M] :
    M ≃ₗ[K] BRSTSpace M 0 K where
  toFun m := m ⊗ₜ[K] ghostVacuum 0 K
  map_add' m₁ m₂ := TensorProduct.add_tmul m₁ m₂ (ghostVacuum 0 K)
  map_smul' r m := TensorProduct.smul_tmul' r m (ghostVacuum 0 K)
  invFun := (TensorProduct.rid K M).toLinearMap ∘ₗ
    LinearMap.lTensor M (Finsupp.lapply (∅ : Finset (Bool × Fin 0 × ℕ)))
  left_inv m := by
    simp [ghostVacuum_def]
  right_inv z := by
    dsimp only
    induction z using TensorProduct.inductionOn with
    | tmul m v =>
      have hv : v = Finsupp.single (∅ : Finset (Bool × Fin 0 × ℕ)) (v ∅) := by
        refine Finsupp.ext fun S ↦ ?_
        have hS : S = ∅ := Subsingleton.elim S ∅
        subst hS
        simp
      simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, Finsupp.lapply_apply,
        LinearEquiv.coe_coe, TensorProduct.rid_tmul, TensorProduct.smul_tmul]
      conv_rhs => rw [hv, ← mul_one (v ∅), ← Finsupp.smul_single', ← ghostVacuum_def]
    | add x y hx hy =>
      rw [map_add, TensorProduct.add_tmul, hx, hy]

/-- When $d = 0$ (trivial nilpotent Lie algebra), the BRST differential vanishes identically and
quantum BRST cohomology is linearly equivalent to $M$ itself. -/
def brstCohomologyZeroDimEquiv (M : Type*) {K N : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [LieRing N] [LieAlgebra K N] [LieRing.IsNilpotent N]
    (basisN : Module.Basis (Fin 0) K N) (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) (χ : N →ₗ[K] K)
    (hχ : ∀ x y : N, χ ⁅x, y⁆ = 0) [DirectSum.Decomposition (brstGrading M 0 K)] :
    M ≃ₗ[K] BRSTCohomology M basisN ρ hρ χ hχ :=
  let hdg := brstDGLeftModule M basisN ρ hρ χ hχ
  let hd0 : brstDifferential M basisN ρ hρ χ = 0 :=
    brstDifferential_zero_dim M basisN ρ hρ χ
  let eCyc : BRSTSpace M 0 K ≃ₗ[K] hdg.cycles :=
    { toFun := fun z ↦ ⟨z, by simp [hd0]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun z ↦ z.1
      left_inv := fun _ ↦ rfl
      right_inv := fun z ↦ Subtype.ext rfl }
  have hBnd : (hdg.boundaries.restrictScalars K) = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    change z ∈ hdg.boundaries at hz
    rw [TauCeti.IsDGLeftModule.mem_boundaries] at hz
    rcases hz with ⟨x, hx⟩
    have hx0 : brstDifferential M basisN ρ hρ χ x = 0 := LinearMap.congr_fun hd0 x
    rw [hx0] at hx
    exact Subtype.ext hx.symm
  let eQuot : hdg.cycles ≃ₗ[K] BRSTCohomology M basisN ρ hρ χ hχ :=
    (Submodule.quotEquivOfEqBot (hdg.boundaries.restrictScalars K) hBnd).symm
  (brstSpaceZeroDimEquiv M K).trans (eCyc.trans eQuot)

/-- Evaluation of `brstCohomologyZeroDimEquiv` on $m \in M$. -/
@[simp]
theorem brstCohomologyZeroDimEquiv_apply (M : Type*) {K N : Type*} [Field K] [CharZero K]
    [AddCommGroup M] [Module K M] [LieRing N] [LieAlgebra K N] [LieRing.IsNilpotent N]
    (basisN : Module.Basis (Fin 0) K N) (ρ : LieAlgebra.loopAlgebra K ℤ N →ₗ⁅K⁆ Module.End K M)
    (hρ : TauCeti.CurrentAlgebra.IsLoopSmooth ρ.toLinearMap) (χ : N →ₗ[K] K)
    (hχ : ∀ x y : N, χ ⁅x, y⁆ = 0) [DirectSum.Decomposition (brstGrading M 0 K)] (m : M) :
    brstCohomologyZeroDimEquiv M basisN ρ hρ χ hχ m =
      brstCohomologyMk basisN ρ hρ χ hχ ⟨m ⊗ₜ[K] ghostVacuum 0 K, by
        simp [brstDifferential_zero_dim M basisN ρ hρ χ]⟩ := by
  rw [brstCohomologyZeroDimEquiv]
  rfl

end BRSTCohomology

/-! ### Section 2: Positive Nilradical Nilpotency and Principal DS Character -/

section PrincipalNilradicalAndCharacter

variable {K L ι : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [Fintype ι] (b : LieAlgebra.Basis ι H)

private lemma mem_iSup_principalGrade_of_mem_lcs (k : ℕ) (x : b.posNilradical)
    (hx : x ∈ (⊤ : LieSubmodule K b.posNilradical b.posNilradical).lcs k) :
    (x : L) ∈ ⨆ (m : ℕ), b.principalGrade ((m + k + 1 : ℕ) : ℤ) := by
  induction k generalizing x with
  | zero =>
    rw [LieSubmodule.lcs_zero] at hx
    have hmem : (x : L) ∈ (b.posNilradical : Submodule K L) := x.2
    rw [b.posNilradical_eq_iSup_principalGrade] at hmem
    simpa only [add_zero] using hmem
  | succ k ih =>
    rw [LieSubmodule.lcs_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨u, -, v, hv, rfl⟩
      have hu : (u : L) ∈ ⨆ (m : ℕ), b.principalGrade ((m + 1 : ℕ) : ℤ) := by
        rw [← b.posNilradical_eq_iSup_principalGrade]
        exact u.2
      have hv' : (v : L) ∈ ⨆ (m : ℕ), b.principalGrade ((m + k + 1 : ℕ) : ℤ) := ih v hv
      rw [Submodule.mem_iSup_iff_exists_finsupp] at hu hv'
      rcases hu with ⟨fu, hfu, hsu⟩
      rcases hv' with ⟨fv, hfv, hsv⟩
      change ⁅(u : L), (v : L)⁆ ∈ _
      rw [← hsu, ← hsv, Finsupp.sum, Finsupp.sum, sum_lie]
      simp_rw [lie_sum]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
      have hcast : ((i + 1 : ℕ) : ℤ) + ((j + k + 1 : ℕ) : ℤ) =
          ((i + j + (k + 1) + 1 : ℕ) : ℤ) := by push_cast; ring
      have hlie := b.lie_mem_principalGrade (m := ((i + 1 : ℕ) : ℤ))
        (n := ((j + k + 1 : ℕ) : ℤ)) (hfu i) (hfv j)
      exact Submodule.mem_iSup_of_mem (i + j) (hcast ▸ hlie)
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    | smul c y _ hy => exact Submodule.smul_mem _ c hy

/-- The positive nilradical $\mathfrak{n}^+ = \bigoplus_{m \ge 1} L_m$ associated to any
Chevalley--Serre basis is a nilpotent Lie algebra. -/
theorem isNilpotent_posNilradical : LieRing.IsNilpotent b.posNilradical := by
  obtain ⟨M, hM⟩ := b.exists_principalGrade_eq_bot
  change LieModule.IsNilpotent b.posNilradical b.posNilradical
  rw [LieModule.isNilpotent_iff K]
  refine ⟨M + 1, eq_bot_iff.mpr fun x hx ↦ ?_⟩
  have hmem := mem_iSup_principalGrade_of_mem_lcs b (M + 1) x hx
  have hbot : (⨆ (m : ℕ), b.principalGrade ((m + (M + 1) + 1 : ℕ) : ℤ)) = ⊥ := by
    rw [iSup_eq_bot]
    intro m
    exact hM _ (by rw [abs_of_nonneg (by positivity)]; omega)
  rw [hbot, Submodule.mem_bot] at hmem
  exact Subtype.ext hmem

/-- Principal graded pieces $L_r$ and $L_s$ with $r + s \ne 0$ are orthogonal under the Killing
form $\kappa$. -/
theorem killingForm_eq_zero_of_mem_principalGrade {r s : ℤ} {x y : L}
    (hx : x ∈ b.principalGrade r) (hy : y ∈ b.principalGrade s) (hrs : r + s ≠ 0) :
    killingForm K L x y = 0 := by
  rw [b.mem_principalGrade] at hx hy
  have hinv := LieModule.traceForm_apply_lie_apply' K L L (b.principalCoroot : L) x y
  rw [hx, hy, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at hinv
  have hdiff : ((r + s : ℤ) : K) * killingForm K L x y = 0 := by
    push_cast
    linear_combination hinv
  exact (mul_eq_zero.mp hdiff).resolve_left (Int.cast_ne_zero.mpr hrs)

/-- The Killing form vanishes identically on the positive nilradical $\mathfrak{n}^+$. -/
theorem killingForm_eq_zero_of_mem_posNilradical {x y : L}
    (hx : x ∈ b.posNilradical) (hy : y ∈ b.posNilradical) :
    killingForm K L x y = 0 := by
  have hx' : x ∈ (b.posNilradical : Submodule K L) := hx
  have hy' : y ∈ (b.posNilradical : Submodule K L) := hy
  rw [b.posNilradical_eq_iSup_principalGrade, Submodule.mem_iSup_iff_exists_finsupp] at hx' hy'
  rcases hx' with ⟨fx, hfx, rfl⟩
  rcases hy' with ⟨fy, hfy, rfl⟩
  rw [Finsupp.sum, Finsupp.sum, map_sum]
  refine sum_eq_zero fun j _ ↦ ?_
  rw [map_sum, LinearMap.sum_apply]
  refine sum_eq_zero fun i _ ↦ ?_
  have hrs : ((i + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ) ≠ 0 := by positivity
  exact killingForm_eq_zero_of_mem_principalGrade b (hfx i) (hfy j) hrs

/-- The principal quantum Drinfeld--Sokolov character
$\chi_{\mathrm{pr}}(x) = \kappa(F_{\mathrm{pr}}, x)$ on $\mathfrak{n}^+$. -/
def principalDSCharacter : b.posNilradical →ₗ[K] K where
  toFun x := killingForm K L b.principalF (x : L)
  map_add' x y := by simp [map_add]
  map_smul' c x := by simp [map_smul]

/-- Evaluation of `principalDSCharacter` on $x \in \mathfrak{n}^+$. -/
@[simp, grind =]
theorem principalDSCharacter_apply (x : b.posNilradical) :
    principalDSCharacter b x = killingForm K L b.principalF (x : L) := by
  rw [principalDSCharacter]
  rfl

/-- The principal DS character vanishes on $[\mathfrak{n}^+, \mathfrak{n}^+]$: since
$F_{\mathrm{pr}} \in L_{-1}$ and
$[\mathfrak{n}^+, \mathfrak{n}^+] \subseteq \bigoplus_{m \ge 2} L_m$,
every bracket $[x, y]$ pairs to $0$ with $F_{\mathrm{pr}}$ under the Killing form. -/
theorem principalDSCharacter_bracket_eq_zero (x y : b.posNilradical) :
    principalDSCharacter b ⁅x, y⁆ = 0 := by
  rw [principalDSCharacter_apply]
  have hx : (x : L) ∈ (b.posNilradical : Submodule K L) := x.2
  have hy : (y : L) ∈ (b.posNilradical : Submodule K L) := y.2
  rw [b.posNilradical_eq_iSup_principalGrade, Submodule.mem_iSup_iff_exists_finsupp] at hx hy
  rcases hx with ⟨fx, hfx, hsx⟩
  rcases hy with ⟨fy, hfy, hsy⟩
  change killingForm K L b.principalF ⁅(x : L), (y : L)⁆ = 0
  rw [← hsx, ← hsy, Finsupp.sum, Finsupp.sum, sum_lie]
  simp_rw [lie_sum, map_sum]
  refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
  have hlie := b.lie_mem_principalGrade (m := ((i + 1 : ℕ) : ℤ))
    (n := ((j + 1 : ℕ) : ℤ)) (hfx i) (hfy j)
  have hrs : (-1 : ℤ) + (((i + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ)) ≠ 0 := by omega
  exact killingForm_eq_zero_of_mem_principalGrade b b.principalF_mem_principalGrade_neg_one hlie hrs

/-- Non-vanishing of `principalDSCharacter b` whenever the Dynkin index type `ι` is nonempty. -/
theorem principalDSCharacter_ne_zero [Nonempty ι] : principalDSCharacter b ≠ 0 := by
  intro h0
  let _ := b.isInternal_principalGrade.chooseDecomposition
  have hall : ∀ y : L, killingForm K L b.principalF y = 0 := by
    intro y
    induction y using DirectSum.Decomposition.inductionOn b.principalGrade with
    | zero => simp
    | @homogeneous m y =>
      by_cases hm : m = 1
      · subst hm
        have hy_span : (y : L) ∈ Submodule.span K (Set.range b.e) := by
          rw [← b.principalGrade_one_eq_span_e]
          exact y.2
        have hspan_le : Submodule.span K (Set.range b.e) ≤ (b.posNilradical : Submodule K L) :=
          Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun i ↦ by
            change b.e i ∈ b.posNilradical
            rw [b.posNilradical_eq_lieSpan_e]
            exact LieSubalgebra.subset_lieSpan ⟨i, rfl⟩
        have hy_pos : (y : L) ∈ b.posNilradical := hspan_le hy_span
        have hval := LinearMap.congr_fun h0 ⟨(y : L), hy_pos⟩
        simpa [principalDSCharacter_apply] using hval
      · exact killingForm_eq_zero_of_mem_principalGrade b
          b.principalF_mem_principalGrade_neg_one y.2 (by omega)
    | add u v hu hv => rw [map_add, hu, hv, add_zero]
  have hf_zero : b.principalF = 0 := by
    have hker := (LieAlgebra.IsKilling.killingForm_nondegenerate K L).ker_eq_bot
    rw [← Submodule.mem_bot (R := K), ← hker, LinearMap.mem_ker]
    exact LinearMap.ext hall
  exact b.isSl2Triple_principal.f_ne_zero hf_zero

/-- Concrete non-vanishing witness for the principal DS character on $\mathfrak{sl}_2$. -/
theorem principalDSCharacter_slTwo_ne_zero :
    principalDSCharacter (TauCeti.slTwoKostantBasis K) ≠ 0 :=
  principalDSCharacter_ne_zero (TauCeti.slTwoKostantBasis K)

end PrincipalNilradicalAndCharacter

/-! ### Section 3: Principal Quantum Drinfeld--Sokolov Reduction and Principal $W$-Algebra -/

section PrincipalReduction

/-- Lie-invariance of the Killing form `killingForm K L`. -/
theorem killingForm_lieInvariant (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L] :
    (killingForm K L).lieInvariant L :=
  LieModule.traceForm_lieInvariant K L L

/-- Symmetry of the Killing form `killingForm K L`. -/
theorem killingForm_isSymm (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L] :
    (killingForm K L).IsSymm :=
  ⟨fun x y ↦ (LieModule.traceForm_isSymm K L L).eq (x := x) (y := y)⟩

private def posNilradicalLoopHom {K L ι : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L} [Fintype ι]
    (b : LieAlgebra.Basis ι H) :
    LieAlgebra.loopAlgebra K ℤ b.posNilradical →ₗ⁅K⁆ TauCeti.currentAlgebra K L :=
  (TauCeti.CurrentAlgebra.ofLoop K L).comp
    (LieAlgebra.ExtendScalars.map (AlgHom.id K (AddMonoidAlgebra K ℤ)) b.posNilradical.incl)

private lemma posNilradicalLoopHom_tmul {K L ι : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L} [Fintype ι]
    (b : LieAlgebra.Basis ι H) (p : K[T;T⁻¹]) (x : b.posNilradical) :
    posNilradicalLoopHom b (p ⊗ₜ[K] x) =
      _root_.LaurentPolynomial.toLaurentSeries p ⊗ₜ[K] (x : L) := by
  rw [posNilradicalLoopHom, LieHom.comp_apply, LieAlgebra.ExtendScalars.map_apply_tmul,
    AlgHom.id_apply, TauCeti.CurrentAlgebra.ofLoop_tmul, LieSubalgebra.coe_incl]

private lemma residuePairing_posNilradicalLoopHom {K L ι : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L}
    [Fintype ι] (b : LieAlgebra.Basis ι H) (p q : LieAlgebra.loopAlgebra K ℤ b.posNilradical) :
    TauCeti.CurrentAlgebra.residuePairing K L (killingForm K L)
      (posNilradicalLoopHom b p) (posNilradicalLoopHom b q) = 0 := by
  induction p using TensorProduct.inductionOn with
  | tmul f x =>
    induction q using TensorProduct.inductionOn with
    | tmul g y =>
      rw [posNilradicalLoopHom_tmul, posNilradicalLoopHom_tmul,
        TauCeti.CurrentAlgebra.residuePairing_tmul,
        killingForm_eq_zero_of_mem_posNilradical b x.2 y.2, mul_zero]
    | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | add p₁ p₂ h₁ h₂ => simp [map_add, LinearMap.add_apply, h₁, h₂]

/-- Smooth representation of the loop algebra $\mathfrak{n}^+[t, t^{-1}]$ on the affine
vacuum module $V_k(\mathfrak{g}) = \mathrm{VacuumModule}(\kappa, -k)$ (no central anomaly
since $\kappa|_{\mathfrak{n}^+ \times \mathfrak{n}^+} = 0$). -/
def affinePosNilradicalLoopAction {K L ι : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L} [Fintype ι]
    (b : LieAlgebra.Basis ι H) (k : K) :
    LieAlgebra.loopAlgebra K ℤ b.posNilradical →ₗ⁅K⁆
      Module.End K (TauCeti.CurrentAlgebra.VacuumModule
        (killingForm K L) (killingForm_lieInvariant K L)
        (killingForm_isSymm K L) (-k)) where
  toFun p := TauCeti.CurrentAlgebra.envelopingAction
    (killingForm K L) (killingForm_lieInvariant K L)
    (killingForm_isSymm K L) (-k) (posNilradicalLoopHom b p)
  map_add' p q := by simp
  map_smul' r p := by simp
  map_lie' {p q} := by
    have hcomm := TauCeti.CurrentAlgebra.envelopingAction_mul_sub_mul
      (M := TauCeti.CurrentAlgebra.VacuumModule
        (killingForm K L) (killingForm_lieInvariant K L)
        (killingForm_isSymm K L) (-k))
      (killingForm K L) (killingForm_lieInvariant K L)
      (killingForm_isSymm K L) (-k)
      (posNilradicalLoopHom b p) (posNilradicalLoopHom b q)
    rw [residuePairing_posNilradicalLoopHom b p q, mul_zero, map_zero, add_zero,
      ← LieHom.map_lie] at hcomm
    exact hcomm.symm.trans (LieRing.of_associative_ring_bracket _ _).symm

/-- Action of a polynomial current $p \otimes x$ ($x \in \mathfrak{n}^+$) on the vacuum module
under `affinePosNilradicalLoopAction`. -/
@[simp, grind =]
theorem affinePosNilradicalLoopAction_apply {K L ι : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L} [Fintype ι]
    (b : LieAlgebra.Basis ι H) (k : K) (p : K[T;T⁻¹]) (x : b.posNilradical) :
    affinePosNilradicalLoopAction b k (p ⊗ₜ[K] x) =
      TauCeti.CurrentAlgebra.envelopingAction
        (killingForm K L) (killingForm_lieInvariant K L)
        (killingForm_isSymm K L) (-k)
        (_root_.LaurentPolynomial.toLaurentSeries p ⊗ₜ[K] (x : L)) := by
  change TauCeti.CurrentAlgebra.envelopingAction _ _ _ (-k) (posNilradicalLoopHom b (p ⊗ₜ[K] x)) = _
  rw [posNilradicalLoopHom_tmul]

/-- The loop-algebra action `affinePosNilradicalLoopAction b k` on the affine vacuum module is
smooth. -/
theorem isLoopSmooth_affinePosNilradicalLoopAction {K L ι : Type*} [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L}
    [Fintype ι] (b : LieAlgebra.Basis ι H) (k : K) :
    TauCeti.CurrentAlgebra.IsLoopSmooth (affinePosNilradicalLoopAction b k).toLinearMap := by
  rw [TauCeti.CurrentAlgebra.isLoopSmooth_iff_modes]
  intro m
  have hvacSmooth : TauCeti.CurrentAlgebra.IsSmooth
      (TauCeti.CurrentAlgebra.envelopingAction
        (M := TauCeti.CurrentAlgebra.VacuumModule
          (killingForm K L) (killingForm_lieInvariant K L)
          (killingForm_isSymm K L) (-k))
        (killingForm K L) (killingForm_lieInvariant K L)
        (killingForm_isSymm K L) (-k)) :=
    (TauCeti.CurrentAlgebra.isSmooth_envelopingAction_iff
      (killingForm K L) (killingForm_lieInvariant K L)
      (killingForm_isSymm K L) (-k)).2
      (TauCeti.CurrentAlgebra.smoothModules_quotient_orderLeftIdeal
        (killingForm K L) (killingForm_lieInvariant K L)
        (killingForm_isSymm K L) (-k) 0)
  obtain ⟨N, hN⟩ := TauCeti.CurrentAlgebra.isSmooth_iff.mp hvacSmooth m
  refine ⟨N, fun n hn x ↦ ?_⟩
  change affinePosNilradicalLoopAction b k (AddMonoidAlgebra.single n 1 ⊗ₜ[K] x) m = 0
  rw [affinePosNilradicalLoopAction_apply]
  have hmem : (_root_.LaurentPolynomial.toLaurentSeries (AddMonoidAlgebra.single n (1 : K)) ⊗ₜ[K]
      (x : L)) ∈ TauCeti.CurrentAlgebra.orderSubmodule K L N := by
    simpa [_root_.LaurentPolynomial.toLaurentSeries_single] using
      TauCeti.CurrentAlgebra.single_tmul_mem_orderSubmodule K L hn (1 : K) (x : L)
  exact hN _ hmem

/-- The principal quantum Drinfeld--Sokolov complex
$C^\bullet_{\mathrm{DS}, k}(\mathfrak{g}) = V_k(\mathfrak{g}) \otimes_K
\mathcal{F}_{\mathrm{gh}}(\dim \mathfrak{n}^+)$. -/
abbrev PrincipalDSComplex {K L ι : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L} [Fintype ι]
    (b : LieAlgebra.Basis ι H) (k : K) : Type _ :=
  BRSTSpace (TauCeti.CurrentAlgebra.VacuumModule
    (killingForm K L) (killingForm_lieInvariant K L)
    (killingForm_isSymm K L) (-k)) (Module.finrank K b.posNilradical) K

/-- The principal quantum Drinfeld--Sokolov BRST differential
$Q_{\mathrm{DS}, k} = d_{\mathrm{mat}} + d_{\mathrm{gh}} + d_{\chi_{\mathrm{pr}}}$ on
`PrincipalDSComplex b k`. -/
def principalDSDifferential {K L ι : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L} [Fintype ι]
    (b : LieAlgebra.Basis ι H) (k : K) :
    Module.End K (PrincipalDSComplex b k) :=
  let _ := isNilpotent_posNilradical b
  brstDifferential (TauCeti.CurrentAlgebra.VacuumModule
    (killingForm K L) (killingForm_lieInvariant K L)
    (killingForm_isSymm K L) (-k)) (Module.finBasis K b.posNilradical)
    (affinePosNilradicalLoopAction b k) (isLoopSmooth_affinePosNilradicalLoopAction b k)
    (principalDSCharacter b)

/-- Definitional equation for `principalDSDifferential`. -/
lemma principalDSDifferential_def {K L ι : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L} [Fintype ι]
    (b : LieAlgebra.Basis ι H) (k : K) :
    principalDSDifferential b k =
      let _ := isNilpotent_posNilradical b
      brstDifferential (TauCeti.CurrentAlgebra.VacuumModule
        (killingForm K L) (killingForm_lieInvariant K L)
        (killingForm_isSymm K L) (-k)) (Module.finBasis K b.posNilradical)
        (affinePosNilradicalLoopAction b k) (isLoopSmooth_affinePosNilradicalLoopAction b k)
        (principalDSCharacter b) := by
  rw [principalDSDifferential]

/-- **Nilpotency of the principal quantum Drinfeld--Sokolov differential**:
$Q_{\mathrm{DS}, k}^2 = 0$ at every level $k \in K$. -/
theorem principalDSDifferential_sq_eq_zero {K L ι : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L} [Fintype ι]
    (b : LieAlgebra.Basis ι H) (k : K) :
    principalDSDifferential b k * principalDSDifferential b k = 0 := by
  let _ := isNilpotent_posNilradical b
  rw [principalDSDifferential_def]
  exact brstDifferential_sq_eq_zero _ (Module.finBasis K b.posNilradical)
    (affinePosNilradicalLoopAction b k) (isLoopSmooth_affinePosNilradicalLoopAction b k)
    (principalDSCharacter b) (principalDSCharacter_bracket_eq_zero b)

/-- Total principal quantum Drinfeld--Sokolov cohomology $H^\bullet_{\mathrm{DS}, k}(\mathfrak{g})$
at level $k \in K$. -/
abbrev PrincipalDSCohomology {K L ι : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L} [Fintype ι]
    (b : LieAlgebra.Basis ι H) (k : K)
    [DirectSum.Decomposition (brstGrading (TauCeti.CurrentAlgebra.VacuumModule
      (killingForm K L) (killingForm_lieInvariant K L)
      (killingForm_isSymm K L) (-k)) (Module.finrank K b.posNilradical) K)] :
    Type _ :=
  let _ := isNilpotent_posNilradical b
  BRSTCohomology (TauCeti.CurrentAlgebra.VacuumModule
    (killingForm K L) (killingForm_lieInvariant K L)
    (killingForm_isSymm K L) (-k)) (Module.finBasis K b.posNilradical)
    (affinePosNilradicalLoopAction b k) (isLoopSmooth_affinePosNilradicalLoopAction b k)
    (principalDSCharacter b) (principalDSCharacter_bracket_eq_zero b)

/-- **Principal $W$-algebra state space** $\mathcal{W}^k(\mathfrak{g}) =
H^0_{\mathrm{DS}, k}(\mathfrak{g})$ at level $k \in K$, defined as the ghost-number-`0`
quantum Drinfeld--Sokolov cohomology of $V_k(\mathfrak{g})$. -/
abbrev PrincipalWAlgebraSpace {K L ι : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L} [Fintype ι]
    (b : LieAlgebra.Basis ι H) (k : K)
    [DirectSum.Decomposition (brstGrading (TauCeti.CurrentAlgebra.VacuumModule
      (killingForm K L) (killingForm_lieInvariant K L)
      (killingForm_isSymm K L) (-k)) (Module.finrank K b.posNilradical) K)] :
    Type _ :=
  let _ := isNilpotent_posNilradical b
  QuantumDSReduction (TauCeti.CurrentAlgebra.VacuumModule
    (killingForm K L) (killingForm_lieInvariant K L)
    (killingForm_isSymm K L) (-k)) (Module.finBasis K b.posNilradical)
    (affinePosNilradicalLoopAction b k) (isLoopSmooth_affinePosNilradicalLoopAction b k)
    (principalDSCharacter b) (principalDSCharacter_bracket_eq_zero b)

/-- Concrete non-vacuity witness on $\mathfrak{sl}_2$: the positive nilradical has dimension $1$,
the principal DS complex `PrincipalDSComplex (TauCeti.slTwoKostantBasis K) k` is nontrivial with
square-zero differential $Q_{\mathrm{DS}, k}^2 = 0$, and the vacuum-ghost tensor
$\lvert 0 \rangle \otimes \lvert 0 \rangle_{\mathrm{gh}}$ lies in ghost degree $0$. -/
theorem principalDSComplex_slTwo_nontrivial (K : Type*) [Field K] [CharZero K] (k : K) :
    Module.finrank K (TauCeti.slTwoKostantBasis K).posNilradical = 1 ∧
      Nontrivial (PrincipalDSComplex (TauCeti.slTwoKostantBasis K) k) ∧
      principalDSDifferential (TauCeti.slTwoKostantBasis K) k *
        principalDSDifferential (TauCeti.slTwoKostantBasis K) k = 0 ∧
      (TauCeti.CurrentAlgebra.vacuum
          (killingForm K (SpecialLinear.sl (Fin 2) K))
          (killingForm_lieInvariant K (SpecialLinear.sl (Fin 2) K))
          (killingForm_isSymm K (SpecialLinear.sl (Fin 2) K)) (-k) ⊗ₜ[K]
        ghostVacuum 1 K) ∈
        brstGrading (TauCeti.CurrentAlgebra.VacuumModule
          (killingForm K (SpecialLinear.sl (Fin 2) K))
          (killingForm_lieInvariant K (SpecialLinear.sl (Fin 2) K))
          (killingForm_isSymm K (SpecialLinear.sl (Fin 2) K)) (-k)) 1 K 0 := by
  let Φ := killingForm K (SpecialLinear.sl (Fin 2) K)
  let hΦ := killingForm_lieInvariant K (SpecialLinear.sl (Fin 2) K)
  let hΦs := killingForm_isSymm K (SpecialLinear.sl (Fin 2) K)
  let b := TauCeti.slTwoKostantBasis K
  have hdim : Module.finrank K b.posNilradical = 1 := by
    rw [b.finrank_posNilradical, TauCeti.cardPosRoots_slTwoKostantBasis]
  have hv0 : TauCeti.CurrentAlgebra.vacuum Φ hΦ hΦs (-k) ≠ 0 := by
    intro hv
    have h1 : (1 : TauCeti.UniversalEnvelopingAlgebra.CentralQuotient K
        (LieAlgebra.ofTwoCocycle.centralElement
          (TauCeti.CurrentAlgebra.twoCocycleOfBilinear K _ Φ hΦ hΦs)) (-k)) •
        TauCeti.CurrentAlgebra.vacuum Φ hΦ hΦs (-k) = 0 := by
      rw [hv, smul_zero]
    rw [TauCeti.CurrentAlgebra.smul_vacuum_eq_zero_iff] at h1
    exact TauCeti.CurrentAlgebra.orderLeftIdeal_ne_top (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs)
      (a := -k) le_rfl (Submodule.eq_top_iff'.mpr fun u ↦ by
        rw [← mul_one u, ← smul_eq_mul]
        exact Submodule.smul_mem _ u h1)
  have hnt : Nontrivial (PrincipalDSComplex b k) := by
    refine ⟨⟨TauCeti.CurrentAlgebra.vacuum Φ hΦ hΦs (-k) ⊗ₜ[K]
      (hdim ▸ ghostVacuum 1 K), 0, ?_⟩⟩
    have hvne : TauCeti.CurrentAlgebra.vacuum Φ hΦ hΦs (-k) ⊗ₜ[K] ghostVacuum 1 K ≠ 0 := by
      intro hz
      obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K hv0
      have hmap := congrArg ((TensorProduct.lid K K).toLinearMap ∘ₗ
        TensorProduct.map f (Finsupp.lapply (∅ : Finset (Bool × Fin 1 × ℕ)))) hz
      simp only [LinearMap.comp_apply, TensorProduct.map_tmul, ghostVacuum_def,
        Finsupp.lapply_apply, Finsupp.single_eq_same, LinearEquiv.coe_coe,
        TensorProduct.lid_tmul, smul_eq_mul, mul_one, map_zero] at hmap
      exact hf hmap
    have hcast : ∀ (d : ℕ) (hd : d = 1),
        (TauCeti.CurrentAlgebra.vacuum Φ hΦ hΦs (-k) ⊗ₜ[K] (hd ▸ ghostVacuum 1 K) :
          BRSTSpace (TauCeti.CurrentAlgebra.VacuumModule Φ hΦ hΦs (-k)) d K) ≠ 0 := by
      rintro _ rfl
      exact hvne
    exact hcast _ hdim
  refine ⟨hdim, hnt, principalDSDifferential_sq_eq_zero b k, ?_⟩
  exact tmul_mem_brstGrading _ (ghostVacuum_mem_ghostNumber_zero 1 K)

end PrincipalReduction

/-! ### Section 4: Principal $W$-Algebra Central Charge and Feigin--Frenkel Duality -/

section CentralChargeAndFeiginFrenkel

/-- **Principal $W$-algebra central charge formula** (Kac--Roan--Wakimoto / Feigin--Frenkel):
\[
  c(\mathcal{W}^k(\mathfrak{g})) = \mathrm{rk}(\mathfrak{g}) - 12\,(k +
  h^\vee)\,\lVert\rho^\vee\rVert^2
    + 24\,\langle\rho, \rho^\vee\rangle - \frac{12\,\lVert\rho\rVert^2}{k + h^\vee}.
\] -/
def principalWCentralCharge {K : Type*} [Field K]
    (rank : ℕ) (hDual normRhoSq normRhoRhoVee normRhoVeeSq k : K) : K :=
  (rank : K) - 12 * (k + hDual) * normRhoVeeSq + 24 * normRhoRhoVee -
    12 * normRhoSq / (k + hDual)

/-- Definitional equation for `principalWCentralCharge`. -/
lemma principalWCentralCharge_def {K : Type*} [Field K]
    (rank : ℕ) (hDual normRhoSq normRhoRhoVee normRhoVeeSq k : K) :
    principalWCentralCharge rank hDual normRhoSq normRhoRhoVee normRhoVeeSq k =
      (rank : K) - 12 * (k + hDual) * normRhoVeeSq + 24 * normRhoRhoVee -
        12 * normRhoSq / (k + hDual) := by
  rw [principalWCentralCharge]

/-- Affine Kac--Moody Sugawara central charge
$c_{\mathrm{Sug}}(k) = \frac{k\,\dim\mathfrak{g}}{k + h^\vee}$. -/
def sugawaraCentralCharge {K : Type*} [Field K] (dimG : ℕ) (hDual k : K) : K :=
  k * (dimG : K) / (k + hDual)

/-- Improvement-term shift $-12 k \lVert\rho^\vee\rVert^2$ from the Miura / $\rho^\vee$-modified
energy-momentum tensor $T_{\mathrm{impr}} = T_{\mathrm{Sug}} + \partial \rho^\vee$. -/
def improvementCentralChargeShift {K : Type*} [Field K] (normRhoVeeSq k : K) : K :=
  -12 * k * normRhoVeeSq

/-- Graded free-fermion ghost central charge sum: each positive root $\alpha \in \Phi^+$ of
principal height $m = \mathrm{ht}(\alpha) \ge 1$ contributes a $(b_\alpha, c_\alpha)$ system of
conformal weights $(\lambda_\alpha, 1 - \lambda_\alpha) = (1 - m, m)$ and central charge
$-2(6 m^2 - 6 m + 1)$, summing via Strange Formula identities to
$-2\lvert\Phi^+\rvert + 24\langle\rho, \rho^\vee\rangle - 12 h^\vee \lVert\rho^\vee\rVert^2$. -/
def ghostCentralChargeSum {K : Type*} [Ring K]
    (numPosRoots : ℕ) (hDual normRhoRhoVee normRhoVeeSq : K) : K :=
  -2 * (numPosRoots : K) + 24 * normRhoRhoVee - 12 * hDual * normRhoVeeSq

/-- **Kac--Roan--Wakimoto central charge decomposition**: under the Lie-algebraic structural
identities $\dim\mathfrak{g} = \mathrm{rk}(\mathfrak{g}) + 2\lvert\Phi^+\rvert$ and the
Freudenthal--de Vries strange formula $h^\vee \dim\mathfrak{g} = 12 \lVert\rho\rVert^2$, the
principal $W$-algebra central charge equals the sum of the Sugawara, $\rho^\vee$-improvement,
and graded ghost central charges:
\[
  c(\mathcal{W}^k(\mathfrak{g})) = c_{\mathrm{Sug}}(k) + c_{\mathrm{impr}}(k) + c_{\mathrm{gh}}.
\] -/
theorem principalWCentralCharge_kac_roan_wakimoto {K : Type*} [Field K]
    (rank numPosRoots dimG : ℕ) (hDual normRhoSq normRhoRhoVee normRhoVeeSq k : K)
    (hk : k + hDual ≠ 0)
    (hdim : (dimG : K) = (rank : K) + 2 * (numPosRoots : K))
    (hstrange : hDual * (dimG : K) = 12 * normRhoSq) :
    principalWCentralCharge rank hDual normRhoSq normRhoRhoVee normRhoVeeSq k =
      sugawaraCentralCharge dimG hDual k + improvementCentralChargeShift normRhoVeeSq k +
        ghostCentralChargeSum numPosRoots hDual normRhoRhoVee normRhoVeeSq := by
  rw [principalWCentralCharge_def, sugawaraCentralCharge, improvementCentralChargeShift,
    ghostCentralChargeSum, hdim]
  rw [hdim] at hstrange
  field_simp [hk]
  linear_combination hstrange

/-- Virasoro central charge $c_{\mathrm{Vir}}(k) = 1 - \frac{6(k + 1)^2}{k + 2}$
at level $k \ne -2$ for $\mathfrak{sl}_2$. -/
def virasoroCentralCharge {K : Type*} [Field K] (k : K) : K :=
  1 - 6 * (k + 1) ^ 2 / (k + 2)

/-- Specialization to $\mathfrak{sl}_2$ ($\mathrm{rk} = 1$, $h^\vee = 2$,
$\lVert\rho\rVert^2 = \frac{1}{2}$, $\langle\rho, \rho^\vee\rangle = \frac{1}{2}$,
$\lVert\rho^\vee\rVert^2 = \frac{1}{2}$):
\[
  c(\mathcal{W}^k(\mathfrak{sl}_2)) = 1 - \frac{6(k + 1)^2}{k + 2}.
\] -/
theorem principalWCentralCharge_slTwo_eq {K : Type*} [Field K] (k : K) (hk : k + 2 ≠ 0) :
    principalWCentralCharge 1 (2 : K) (2⁻¹ : K) (2⁻¹ : K) (2⁻¹ : K) k =
      virasoroCentralCharge k := by
  rw [principalWCentralCharge_def, virasoroCentralCharge]
  by_cases h2 : (2 : K) = 0
  · have h6 : (6 : K) = 0 := by linear_combination 3 * h2
    have h12 : (12 : K) = 0 := by linear_combination 6 * h2
    have h24 : (24 : K) = 0 := by linear_combination 12 * h2
    simp [h6, h12, h24]
  · field_simp [hk, h2]
    ring

/-- **Feigin--Frenkel central charge duality (simply-laced case)**: for a simply-laced simple Lie
algebra ($r^\vee = 1$, $\lVert\rho\rVert^2 = \lVert\rho^\vee\rVert^2$), if $k$ and $k^\vee$ are
Feigin--Frenkel dual non-critical levels satisfying $(k + h^\vee)(k^\vee + h^\vee) = 1$, then
\[
  c(\mathcal{W}^{k^\vee}(\mathfrak{g})) = c(\mathcal{W}^k(\mathfrak{g})).
\] -/
theorem feiginFrenkel_duality_simplyLaced {K : Type*} [Field K]
    (rank : ℕ) (hDual normRhoSq normRhoRhoVee k kDual : K)
    (hFF : (k + hDual) * (kDual + hDual) = 1) :
    principalWCentralCharge rank hDual normRhoSq normRhoRhoVee normRhoSq kDual =
      principalWCentralCharge rank hDual normRhoSq normRhoRhoVee normRhoSq k := by
  have h1 : (kDual + hDual)⁻¹ = k + hDual := inv_eq_of_mul_eq_one_left hFF
  have h2 : (k + hDual)⁻¹ = kDual + hDual := inv_eq_of_mul_eq_one_right hFF
  rw [principalWCentralCharge_def, principalWCentralCharge_def]
  simp only [div_eq_mul_inv, h1, h2]
  ring

/-- **Feigin--Frenkel central charge duality (general laced case)**: for a simple Lie algebra
$\mathfrak{g}$ and its Langlands dual ${}^L\mathfrak{g}$ with lacing number $r^\vee \ne 0$, dual
Coxeter numbers $h^\vee, {}^L h^\vee$, and Weyl-vector norms satisfying
$\lVert{}^L\rho\rVert^2 = (r^\vee)^{-1} \lVert\rho^\vee\rVert^2$,
$\lVert{}^L\rho^\vee\rVert^2 = r^\vee \lVert\rho\rVert^2$, and
$\langle{}^L\rho, {}^L\rho^\vee\rangle = \langle\rho, \rho^\vee\rangle$, whenever $k$ and $k^\vee$
satisfy the Langlands level duality $(k + h^\vee)(k^\vee + {}^L h^\vee) = (r^\vee)^{-1}$, we have
\[
  c(\mathcal{W}^{k^\vee}({}^L\mathfrak{g})) = c(\mathcal{W}^k(\mathfrak{g})).
\] -/
theorem feiginFrenkel_duality_general {K : Type*} [Field K]
    (rank : ℕ) (hDual hDualLang normRhoSq normRhoRhoVee normRhoVeeSq lacing k kDual : K)
    (hr : lacing ≠ 0)
    (hFF : (k + hDual) * (kDual + hDualLang) = lacing⁻¹) :
    principalWCentralCharge rank hDualLang (lacing⁻¹ * normRhoVeeSq) normRhoRhoVee
        (lacing * normRhoSq) kDual =
      principalWCentralCharge rank hDual normRhoSq normRhoRhoVee normRhoVeeSq k := by
  have hprod1 : (lacing * (k + hDual)) * (kDual + hDualLang) = 1 := by
    calc (lacing * (k + hDual)) * (kDual + hDualLang)
        = lacing * ((k + hDual) * (kDual + hDualLang)) := by ring
      _ = lacing * lacing⁻¹ := by rw [hFF]
      _ = 1 := mul_inv_cancel₀ hr
  have hprod2 : (k + hDual) * (lacing * (kDual + hDualLang)) = 1 := by
    linear_combination hprod1
  have hinv1 : (kDual + hDualLang)⁻¹ = lacing * (k + hDual) :=
    inv_eq_of_mul_eq_one_left hprod1
  have hinv2 : (k + hDual)⁻¹ = lacing * (kDual + hDualLang) :=
    inv_eq_of_mul_eq_one_right hprod2
  rw [principalWCentralCharge_def, principalWCentralCharge_def]
  simp only [div_eq_mul_inv, hinv1, hinv2]
  have hcancel2 : lacing * (lacing⁻¹ * normRhoVeeSq) = normRhoVeeSq := by
    rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul]
  calc (rank : K) - 12 * (kDual + hDualLang) * (lacing * normRhoSq) + 24 * normRhoRhoVee -
        12 * (lacing⁻¹ * normRhoVeeSq) * (lacing * (k + hDual))
      = (rank : K) - 12 * (lacing * (kDual + hDualLang)) * normRhoSq + 24 * normRhoRhoVee -
          12 * (k + hDual) * (lacing * (lacing⁻¹ * normRhoVeeSq)) := by ring
    _ = (rank : K) - 12 * (k + hDual) * normRhoVeeSq + 24 * normRhoRhoVee -
          12 * normRhoSq * (lacing * (kDual + hDualLang)) := by rw [hcancel2]; ring

/-- Concrete Feigin--Frenkel duality identity on $\mathfrak{sl}_2$ ($h^\vee = 2$,
$(k + 2)(k^\vee + 2) = 1$, i.e. $k^\vee = \frac{1}{k + 2} - 2$). -/
theorem feiginFrenkel_duality_slTwo {K : Type*} [Field K] (k : K) (hk : k + 2 ≠ 0) :
    virasoroCentralCharge ((k + 2)⁻¹ - 2) = virasoroCentralCharge k := by
  have hkDual : ((k + 2)⁻¹ - 2) + 2 ≠ 0 := by
    simpa [sub_add_cancel] using inv_ne_zero hk
  rw [← principalWCentralCharge_slTwo_eq ((k + 2)⁻¹ - 2) hkDual,
    ← principalWCentralCharge_slTwo_eq k hk]
  exact feiginFrenkel_duality_simplyLaced 1 (2 : K) (2⁻¹ : K) (2⁻¹ : K) k ((k + 2)⁻¹ - 2)
    (by simp [sub_add_cancel, mul_inv_cancel₀ hk])

end CentralChargeAndFeiginFrenkel

end WAlgebra

end

end
