/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded Hermitian Cochain Complexes and Kuga–Satake Casimir Carriers

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this pure-Mathlib
carrier module formalizes finite-dimensional Hermitian cochain complexes, discrete Hodge
Laplacians, Kuga–Satake Casimir identities, Borel–Wallach vanishing, and Euler–Poincaré
invariance.
-/

public noncomputable section

open scoped DirectSum InnerProductSpace TensorProduct

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

namespace KugaSatake

universe u u' v w

/-! ### 1. Bounded Hermitian Cochain Complexes and Discrete Hodge Theory -/

/-- Degree-shifted predecessor family of complex inner product spaces: `{0} ≤ C 0` in degree `0`
and `C q` in degree `q + 1`, avoiding `ℕ`-subtraction truncation at degree `0`. -/
@[expose, reducible] def prevSpace (C : ℕ → Type u) [∀ q, NormedAddCommGroup (C q)]
    [∀ q, InnerProductSpace ℂ (C q)] : ℕ → Type u
  | 0 => ↥(⊥ : Submodule ℂ (C 0))
  | q + 1 => C q

/-- `NormedAddCommGroup` structure on each degree of `prevSpace C`. -/
instance instNormedAddCommGroupPrevSpace (C : ℕ → Type u)
    [∀ q, NormedAddCommGroup (C q)] [∀ q, InnerProductSpace ℂ (C q)] :
    ∀ q, NormedAddCommGroup (prevSpace C q)
  | 0 => inferInstanceAs (NormedAddCommGroup ↥(⊥ : Submodule ℂ (C 0)))
  | q + 1 => inferInstanceAs (NormedAddCommGroup (C q))

/-- `InnerProductSpace ℂ` structure on each degree of `prevSpace C`. -/
instance instInnerProductSpacePrevSpace (C : ℕ → Type u)
    [∀ q, NormedAddCommGroup (C q)] [∀ q, InnerProductSpace ℂ (C q)] :
    ∀ q, InnerProductSpace ℂ (prevSpace C q)
  | 0 => inferInstanceAs (InnerProductSpace ℂ ↥(⊥ : Submodule ℂ (C 0)))
  | q + 1 => inferInstanceAs (InnerProductSpace ℂ (C q))

/-- `FiniteDimensional ℂ` structure on each degree of `prevSpace C`. -/
instance instFiniteDimensionalPrevSpace (C : ℕ → Type u) [∀ q, NormedAddCommGroup (C q)]
    [∀ q, InnerProductSpace ℂ (C q)] [∀ q, FiniteDimensional ℂ (C q)] :
    ∀ q, FiniteDimensional ℂ (prevSpace C q)
  | 0 => inferInstanceAs (FiniteDimensional ℂ ↥(⊥ : Submodule ℂ (C 0)))
  | q + 1 => inferInstanceAs (FiniteDimensional ℂ (C q))

/-- The degree-`0` predecessor space `prevSpace C 0 = {0} ≤ C 0` is a subsingleton. -/
scoped instance instSubsingletonPrevSpaceZero (C : ℕ → Type u) [∀ q, NormedAddCommGroup (C q)]
    [∀ q, InnerProductSpace ℂ (C q)] : Subsingleton (prevSpace C 0) :=
  inferInstanceAs (Subsingleton ↥(⊥ : Submodule ℂ (C 0)))

/-- A bounded cochain complex of finite-dimensional complex inner product spaces `(C q)_{q ∈ ℕ}`,
modeling `Hom_{K_∞}(⋀^q 𝔭, V_π ⊗ W_ξ)` with top degree `dim_ℝ 𝔭 = topDegree`. -/
structure HermitianCochainComplex (C : ℕ → Type u) [∀ q, NormedAddCommGroup (C q)]
    [∀ q, InnerProductSpace ℂ (C q)] [∀ q, FiniteDimensional ℂ (C q)] where
  /-- Cochain differential `d^q : C^q →ₗ[ℂ] C^{q+1}`. -/
  d : ∀ q : ℕ, C q →ₗ[ℂ] C (q + 1)
  /-- Cochain complex relation `d^{q+1} ∘ d^q = 0`. -/
  d_comp_d : ∀ q : ℕ, (d (q + 1)).comp (d q) = 0
  /-- Formal top cohomological degree `N = dim_ℝ 𝔭`. -/
  topDegree : ℕ
  /-- Vanishing of cochain spaces in degrees strictly above `topDegree`. -/
  vanish_above : ∀ q : ℕ, topDegree < q → Subsingleton (C q)

section HodgeTheory

variable {C : ℕ → Type u} [∀ q, NormedAddCommGroup (C q)]
  [∀ q, InnerProductSpace ℂ (C q)] [∀ q, FiniteDimensional ℂ (C q)]

namespace HermitianCochainComplex

/-- Pointwise cochain complex identity `d^{q+1} (d^q ω) = 0`. -/
@[simp] theorem d_apply_d (K : HermitianCochainComplex C) (q : ℕ) (ω : C q) :
    K.d (q + 1) (K.d q ω) = 0 := LinearMap.congr_fun (K.d_comp_d q) ω

/-- Incoming differential into degree `q`: `0` at degree `0` and `K.d r` at degree `r + 1`. -/
@[expose] def prevDiff (K : HermitianCochainComplex C) : ∀ q : ℕ, prevSpace C q →ₗ[ℂ] C q
  | 0 => 0
  | r + 1 => K.d r

/-- Incoming differential vanishes at degree `0`. -/
@[simp] theorem prevDiff_zero (K : HermitianCochainComplex C) : K.prevDiff 0 = 0 := rfl

/-- Incoming differential at degree `q + 1` is `K.d q`. -/
@[simp] theorem prevDiff_succ (K : HermitianCochainComplex C) (q : ℕ) :
    K.prevDiff (q + 1) = K.d q := rfl

/-- Composition of outgoing and incoming differentials `d^q ∘ d_prev^q = 0` in every degree `q`. -/
@[simp] theorem d_comp_prevDiff (K : HermitianCochainComplex C) (q : ℕ) :
    (K.d q).comp (K.prevDiff q) = 0 := by
  cases q with
  | zero => exact LinearMap.ext fun x ↦ by simp
  | succ r => exact K.d_comp_d r

/-- Pointwise composition `d^q (d_prev^q α) = 0`. -/
@[simp] theorem d_prevDiff_apply (K : HermitianCochainComplex C) (q : ℕ) (α : prevSpace C q) :
    K.d q (K.prevDiff q α) = 0 := LinearMap.congr_fun (K.d_comp_prevDiff q) α

/-- Formal Hilbert-space codifferential `δ^q = (d_prev^q)^* : C^q →ₗ[ℂ] prevSpace C q`. -/
@[expose] def codiff (K : HermitianCochainComplex C) (q : ℕ) : C q →ₗ[ℂ] prevSpace C q :=
  LinearMap.adjoint (K.prevDiff q)

/-- Codifferential vanishes at degree `0`. -/
@[simp] theorem codiff_zero (K : HermitianCochainComplex C) : K.codiff 0 = 0 := by
  unfold codiff
  simp

/-- Codifferential at degree `q + 1` is `(d^q)^*`. -/
@[simp] theorem codiff_succ (K : HermitianCochainComplex C) (q : ℕ) :
    K.codiff (q + 1) = LinearMap.adjoint (K.d q) := rfl

/-- Nilpotency of the codifferential: `δ^q ∘ δ^{q+1} = 0` for every degree `q`. -/
theorem codiff_comp_codiff (K : HermitianCochainComplex C) (q : ℕ) :
    (K.codiff q).comp (K.codiff (q + 1)) = 0 := by
  change (LinearMap.adjoint (K.prevDiff q)).comp (LinearMap.adjoint (K.prevDiff (q + 1))) = 0
  rw [← LinearMap.adjoint_comp, show (K.prevDiff (q + 1)).comp (K.prevDiff q) = 0 from
    K.d_comp_prevDiff q, map_zero]

/-- Upper component `Δ_up^q = (d^q)^* ∘ d^q` of the Hodge-Kuga-Satake Laplacian. -/
@[expose] def upLaplacian (K : HermitianCochainComplex C) (q : ℕ) : C q →ₗ[ℂ] C q :=
  (LinearMap.adjoint (K.d q)).comp (K.d q)

/-- Definitional unfolding of `upLaplacian`. -/
theorem upLaplacian_def (K : HermitianCochainComplex C) (q : ℕ) :
    K.upLaplacian q = (LinearMap.adjoint (K.d q)).comp (K.d q) := rfl

/-- Lower component `Δ_down^q = d_prev^q ∘ δ^q` of the Hodge-Kuga-Satake Laplacian. -/
@[expose] def downLaplacian (K : HermitianCochainComplex C) (q : ℕ) : C q →ₗ[ℂ] C q :=
  (K.prevDiff q).comp (K.codiff q)

/-- Definitional unfolding of `downLaplacian`. -/
theorem downLaplacian_def (K : HermitianCochainComplex C) (q : ℕ) :
    K.downLaplacian q = (K.prevDiff q).comp (K.codiff q) := rfl

/-- The formal Hodge-Kuga-Satake Laplacian `Δ^q = (d^q)^* ∘ d^q + d_prev^q ∘ δ^q` on `C^q`. -/
@[expose] def hodgeLaplacian (K : HermitianCochainComplex C) (q : ℕ) : C q →ₗ[ℂ] C q :=
  K.upLaplacian q + K.downLaplacian q

/-- Definitional unfolding of `hodgeLaplacian`. -/
theorem hodgeLaplacian_def (K : HermitianCochainComplex C) (q : ℕ) :
    K.hodgeLaplacian q = K.upLaplacian q + K.downLaplacian q := rfl

/-- Congruence of `hodgeLaplacian` when two complexes share the same differentials `d`. -/
theorem hodgeLaplacian_congr {K₁ K₂ : HermitianCochainComplex C} (hd : K₁.d = K₂.d) (q : ℕ) :
    K₁.hodgeLaplacian q = K₂.hodgeLaplacian q := by
  have hp : K₁.prevDiff q = K₂.prevDiff q := by
    cases q with
    | zero => rfl
    | succ r => exact congrFun hd r
  unfold hodgeLaplacian upLaplacian downLaplacian codiff
  rw [hd, hp]

/-- Lower Laplacian vanishes at degree `0`. -/
@[simp] theorem downLaplacian_zero (K : HermitianCochainComplex C) : K.downLaplacian 0 = 0 := by
  unfold downLaplacian
  simp

/-- Unfolding of `hodgeLaplacian` in positive degree `q + 1` in terms of `d` and `adjoint`. -/
theorem hodgeLaplacian_succ (K : HermitianCochainComplex C) (q : ℕ) :
    K.hodgeLaplacian (q + 1) = (LinearMap.adjoint (K.d (q + 1))).comp (K.d (q + 1)) +
      (K.d q).comp (LinearMap.adjoint (K.d q)) := rfl

/-- Homotopy decomposition `δ^{q+1} ∘ d^q + d_prev^q ∘ δ^q = Δ^q` valid in every degree `q`. -/
theorem codiff_comp_d_add_prevDiff_comp_codiff (K : HermitianCochainComplex C) (q : ℕ) :
    (K.codiff (q + 1)).comp (K.d q) + (K.prevDiff q).comp (K.codiff q) = K.hodgeLaplacian q := rfl

/-- Subspace `ℋ^q(K) = ker(Δ^q) ≤ C^q` of harmonic relative cochains. -/
@[expose] def harmonicSubspace (K : HermitianCochainComplex C) (q : ℕ) : Submodule ℂ (C q) :=
  LinearMap.ker (K.hodgeLaplacian q)

/-- Subspace `Z^q(K) = ker(d^q) ≤ C^q` of closed relative `q`-cocycles. -/
@[expose] def cocycleSubspace (K : HermitianCochainComplex C) (q : ℕ) : Submodule ℂ (C q) :=
  LinearMap.ker (K.d q)

/-- Subspace `B^q(K) = im(d_prev^q) ≤ C^q` of exact relative `q`-coboundaries. -/
@[expose] def coboundarySubspace (K : HermitianCochainComplex C) (q : ℕ) : Submodule ℂ (C q) :=
  LinearMap.range (K.prevDiff q)

/-- Coboundary subspace is `⊥` at degree `0`. -/
@[simp] theorem coboundarySubspace_zero (K : HermitianCochainComplex C) :
    K.coboundarySubspace 0 = ⊥ := by
  unfold coboundarySubspace
  simp

/-- Coboundary subspace at degree `q + 1` is `LinearMap.range (K.d q)`. -/
@[simp] theorem coboundarySubspace_succ (K : HermitianCochainComplex C) (q : ℕ) :
    K.coboundarySubspace (q + 1) = LinearMap.range (K.d q) := rfl

/-- Every coboundary is a cocycle: `B^q(K) ≤ Z^q(K)`. -/
theorem coboundary_le_cocycle (K : HermitianCochainComplex C) (q : ℕ) :
    K.coboundarySubspace q ≤ K.cocycleSubspace q := by
  rintro _ ⟨α, rfl⟩
  exact K.d_prevDiff_apply q α

/-- The `q`-th relative Lie algebra cohomology space `H^q(K) = Z^q(K) / B^q(K)`. -/
@[expose, reducible] def cohomology (K : HermitianCochainComplex C) (q : ℕ) : Type u :=
  ↥(K.cocycleSubspace q) ⧸ (K.coboundarySubspace q).comap (K.cocycleSubspace q).subtype

/-- Sesquilinear Dirichlet identity `⟪Δ^q ω, η⟫_ℂ = ⟪d^q ω, d^q η⟫_ℂ + ⟪δ^q ω, δ^q η⟫_ℂ`. -/
theorem inner_hodgeLaplacian_left (K : HermitianCochainComplex C) (q : ℕ) (ω η : C q) :
    ⟪K.hodgeLaplacian q ω, η⟫_ℂ = ⟪K.d q ω, K.d q η⟫_ℂ + ⟪K.codiff q ω, K.codiff q η⟫_ℂ := by
  unfold hodgeLaplacian upLaplacian downLaplacian codiff
  simp only [LinearMap.add_apply, LinearMap.comp_apply, inner_add_left]
  rw [LinearMap.adjoint_inner_left, ← LinearMap.adjoint_inner_right (K.prevDiff q)]

/-- The Hodge-Kuga-Satake Laplacian `Δ^q` is formally self-adjoint on `C^q`. -/
@[simp] theorem adjoint_hodgeLaplacian (K : HermitianCochainComplex C) (q : ℕ) :
    LinearMap.adjoint (K.hodgeLaplacian q) = K.hodgeLaplacian q := by
  refine LinearMap.ext fun ω ↦ ext_inner_right ℂ fun η ↦ ?_
  rw [LinearMap.adjoint_inner_left]
  calc
    ⟪ω, K.hodgeLaplacian q η⟫_ℂ = starRingEnd ℂ ⟪K.hodgeLaplacian q η, ω⟫_ℂ :=
      (inner_conj_symm ω (K.hodgeLaplacian q η)).symm
    _ = starRingEnd ℂ (⟪K.d q η, K.d q ω⟫_ℂ + ⟪K.codiff q η, K.codiff q ω⟫_ℂ) := by
      rw [K.inner_hodgeLaplacian_left q η ω]
    _ = ⟪K.d q ω, K.d q η⟫_ℂ + ⟪K.codiff q ω, K.codiff q η⟫_ℂ := by
      rw [map_add, inner_conj_symm, inner_conj_symm]
    _ = ⟪K.hodgeLaplacian q ω, η⟫_ℂ := (K.inner_hodgeLaplacian_left q ω η).symm

/-- Non-negative Dirichlet energy identity `⟪Δ^q ω, ω⟫_ℂ = ‖d^q ω‖² + ‖δ^q ω‖²`. -/
theorem inner_hodgeLaplacian_self (K : HermitianCochainComplex C) (q : ℕ) (ω : C q) :
    ⟪K.hodgeLaplacian q ω, ω⟫_ℂ =
      ((‖K.d q ω‖ ^ 2 : ℝ) : ℂ) + ((‖K.codiff q ω‖ ^ 2 : ℝ) : ℂ) := by
  rw [K.inner_hodgeLaplacian_left q ω ω, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Real part of `⟪Δ^q ω, ω⟫_ℂ` equals `‖d^q ω‖² + ‖δ^q ω‖²`. -/
theorem re_inner_hodgeLaplacian_self (K : HermitianCochainComplex C) (q : ℕ) (ω : C q) :
    (⟪K.hodgeLaplacian q ω, ω⟫_ℂ).re = ‖K.d q ω‖ ^ 2 + ‖K.codiff q ω‖ ^ 2 := by
  rw [K.inner_hodgeLaplacian_self q ω]
  norm_cast

/-- Spectral non-negativity `0 ≤ Re ⟪Δ^q ω, ω⟫_ℂ` on `C^q`. -/
theorem re_inner_hodgeLaplacian_self_nonneg (K : HermitianCochainComplex C) (q : ℕ) (ω : C q) :
    0 ≤ (⟪K.hodgeLaplacian q ω, ω⟫_ℂ).re := by
  rw [K.re_inner_hodgeLaplacian_self q ω]
  positivity

/-- Harmonic characterization: `ω ∈ ℋ^q(K)` if and only if `d^q ω = 0` and `δ^q ω = 0`. -/
theorem mem_harmonicSubspace_iff (K : HermitianCochainComplex C) (q : ℕ) (ω : C q) :
    ω ∈ K.harmonicSubspace q ↔ K.d q ω = 0 ∧ K.codiff q ω = 0 := by
  constructor
  · intro hω
    have hre : ‖K.d q ω‖ ^ 2 + ‖K.codiff q ω‖ ^ 2 = 0 := by
      rw [← K.re_inner_hodgeLaplacian_self q ω, hω, inner_zero_left, Complex.zero_re]
    have hd_sq : ‖K.d q ω‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖K.d q ω‖, sq_nonneg ‖K.codiff q ω‖]
    have hc_sq : ‖K.codiff q ω‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖K.d q ω‖, sq_nonneg ‖K.codiff q ω‖]
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hd_sq),
      norm_eq_zero.mp (sq_eq_zero_iff.mp hc_sq)⟩
  · rintro ⟨hd, hc⟩
    change K.hodgeLaplacian q ω = 0
    unfold hodgeLaplacian upLaplacian downLaplacian
    simp [hd, hc]

/-- Every harmonic cochain is closed: `ℋ^q(K) ≤ Z^q(K)`. -/
theorem harmonic_le_cocycle (K : HermitianCochainComplex C) (q : ℕ) :
    K.harmonicSubspace q ≤ K.cocycleSubspace q := fun ω hω ↦
  ((K.mem_harmonicSubspace_iff q ω).mp hω).1

/-- Orthogonal complement of coboundaries equals coclosed cochains: `B^q(K)ᗮ = ker(δ^q)`. -/
theorem orthogonal_coboundarySubspace (K : HermitianCochainComplex C) (q : ℕ) :
    (K.coboundarySubspace q)ᗮ = LinearMap.ker (K.codiff q) := by
  ext ω
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    rw [LinearMap.mem_ker]
    refine ext_inner_left ℂ fun α ↦ ?_
    rw [inner_zero_right]
    unfold codiff
    rw [LinearMap.adjoint_inner_right]
    exact h (K.prevDiff q α) ⟨α, rfl⟩
  · rintro h _ ⟨α, rfl⟩
    rw [LinearMap.mem_ker] at h
    unfold codiff at h
    rw [← LinearMap.adjoint_inner_right, h, inner_zero_right]

/-- Harmonic cochains are the intersection `Z^q(K) ⊓ B^q(K)ᗮ`. -/
theorem harmonic_eq_cocycle_inf_orthogonal_coboundary (K : HermitianCochainComplex C) (q : ℕ) :
    K.harmonicSubspace q = K.cocycleSubspace q ⊓ (K.coboundarySubspace q)ᗮ := by
  ext ω
  rw [Submodule.mem_inf, K.orthogonal_coboundarySubspace q, K.mem_harmonicSubspace_iff q ω]
  rfl

/-- Harmonic cochains and coboundaries intersect trivially: `Disjoint ℋ^q(K) B^q(K)`. -/
theorem disjoint_harmonic_coboundary (K : HermitianCochainComplex C) (q : ℕ) :
    Disjoint (K.harmonicSubspace q) (K.coboundarySubspace q) := by
  rw [K.harmonic_eq_cocycle_inf_orthogonal_coboundary q, Submodule.disjoint_def]
  intro ω h1 h2
  have hmem : ω ∈ K.coboundarySubspace q ⊓ (K.coboundarySubspace q)ᗮ := ⟨h2, h1.2⟩
  rw [Submodule.inf_orthogonal_eq_bot] at hmem
  exact hmem

/-- Orthogonal Hodge decomposition of cocycles: `ℋ^q(K) ⊔ B^q(K) = Z^q(K)`. -/
theorem harmonic_sup_coboundary_eq_cocycle (K : HermitianCochainComplex C) (q : ℕ) :
    K.harmonicSubspace q ⊔ K.coboundarySubspace q = K.cocycleSubspace q := by
  refine le_antisymm (sup_le (K.harmonic_le_cocycle q) (K.coboundary_le_cocycle q)) fun ω hω ↦ ?_
  have hproj : (K.coboundarySubspace q).HasOrthogonalProjection :=
    Submodule.HasOrthogonalProjection.ofCompleteSpace (K.coboundarySubspace q)
  have hcompl : IsCompl (K.coboundarySubspace q) (K.coboundarySubspace q)ᗮ :=
    @Submodule.isCompl_orthogonal ℂ (C q) _ _ _ (K.coboundarySubspace q) hproj
  have htop : ω ∈ K.coboundarySubspace q ⊔ (K.coboundarySubspace q)ᗮ := by
    rw [hcompl.sup_eq_top]
    exact Submodule.mem_top
  rcases Submodule.mem_sup.mp htop with ⟨b, hb, h, hh, rfl⟩
  have hdh : K.d q h = 0 := by
    have hd_sum : K.d q (b + h) = 0 := hω
    rw [map_add, K.coboundary_le_cocycle q hb, zero_add] at hd_sum
    exact hd_sum
  have hh_harm : h ∈ K.harmonicSubspace q := by
    rw [K.harmonic_eq_cocycle_inf_orthogonal_coboundary q]
    exact ⟨hdh, hh⟩
  rw [add_comm]
  exact Submodule.add_mem_sup hh_harm hb

/-- Inside `Z^q(K)`, the pullbacks of `B^q(K)` and `ℋ^q(K)` are complementary submodules. -/
theorem isCompl_coboundary_harmonic_in_cocycle (K : HermitianCochainComplex C) (q : ℕ) :
    IsCompl ((K.coboundarySubspace q).comap (K.cocycleSubspace q).subtype)
      ((K.harmonicSubspace q).comap (K.cocycleSubspace q).subtype) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro ⟨ω, hω⟩ hb hh
    exact Subtype.ext (by simpa using (K.disjoint_harmonic_coboundary q).le_bot ⟨hh, hb⟩)
  · rw [codisjoint_iff]
    ext ⟨ω, hω⟩
    simp only [Submodule.mem_top, iff_true]
    have hmem : ω ∈ K.harmonicSubspace q ⊔ K.coboundarySubspace q := by
      rw [K.harmonic_sup_coboundary_eq_cocycle q]
      exact hω
    rcases Submodule.mem_sup.mp hmem with ⟨h, hh, b, hb, rfl⟩
    have heq : (⟨h + b, hω⟩ : ↥(K.cocycleSubspace q)) =
        ⟨b, K.coboundary_le_cocycle q hb⟩ + ⟨h, K.harmonic_le_cocycle q hh⟩ :=
      Subtype.ext (add_comm h b)
    rw [heq]
    exact Submodule.add_mem_sup hb hh

/-- Canonical `ℂ`-linear isomorphism `ℋ^q(K) ≃ₗ[ℂ] H^q(K)` identifying harmonic relative
cochains with `q`-th relative cohomology classes. -/
@[expose] def harmonicEquivCohomology (K : HermitianCochainComplex C) (q : ℕ) :
    ↥(K.harmonicSubspace q) ≃ₗ[ℂ] K.cohomology q :=
  let incl : ↥(K.harmonicSubspace q) ≃ₗ[ℂ]
      ↥((K.harmonicSubspace q).comap (K.cocycleSubspace q).subtype) :=
    { toFun := fun x ↦ ⟨⟨x.1, K.harmonic_le_cocycle q x.2⟩, x.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  incl.trans (Submodule.quotientEquivOfIsCompl
    ((K.coboundarySubspace q).comap (K.cocycleSubspace q).subtype)
    ((K.harmonicSubspace q).comap (K.cocycleSubspace q).subtype)
    (K.isCompl_coboundary_harmonic_in_cocycle q)).symm

/-- Formula for `harmonicEquivCohomology` on a harmonic cochain `ω`. -/
@[simp] theorem harmonicEquivCohomology_apply (K : HermitianCochainComplex C) (q : ℕ)
    (ω : ↥(K.harmonicSubspace q)) :
    K.harmonicEquivCohomology q ω =
      Submodule.Quotient.mk ⟨ω.1, K.harmonic_le_cocycle q ω.2⟩ := rfl

/-- Dimension equality `finrank ℂ ℋ^q(K) = finrank ℂ H^q(K)`. -/
theorem finrank_harmonic_eq_finrank_cohomology (K : HermitianCochainComplex C) (q : ℕ) :
    Module.finrank ℂ ↥(K.harmonicSubspace q) = Module.finrank ℂ (K.cohomology q) :=
  LinearEquiv.finrank_eq (K.harmonicEquivCohomology q)

/-- Vanishing of relative cohomology above `K.topDegree`. -/
theorem cohomology_subsingleton_of_gt_topDegree (K : HermitianCochainComplex C) (q : ℕ)
    (hq : K.topDegree < q) : Subsingleton (K.cohomology q) := by
  have _ : Subsingleton (C q) := K.vanish_above q hq
  exact (K.harmonicEquivCohomology q).symm.injective.subsingleton

end HermitianCochainComplex

/-! ### 2. Kuga–Satake Casimir Identity, Borel–Wallach Vanishing, and Euler–Poincaré Invariance -/

/-- A bounded Hermitian cochain complex satisfies the Kuga-Satake Casimir identity with
representation Casimir eigenvalue `casimirRep` and contragredient coefficient Casimir eigenvalue
`casimirCoeffDual` when `Δ^q = (casimirCoeffDual - casimirRep) • id` in every degree `q`. -/
class IsKugaSatakeComplex (K : HermitianCochainComplex C)
    (casimirRep casimirCoeffDual : ℝ) : Prop where
  /-- Kuga-Satake formula identifying the Hodge Laplacian with the Casimir scalar shift. -/
  hodgeLaplacian_eq_casimir_smul : ∀ q : ℕ,
    K.hodgeLaplacian q =
      ((casimirCoeffDual - casimirRep : ℝ) : ℂ) • (LinearMap.id : C q →ₗ[ℂ] C q)

private lemma laplacian_eq_casimir_smul (K : HermitianCochainComplex C)
    (casimirRep casimirCoeffDual : ℝ) [inst : IsKugaSatakeComplex K casimirRep casimirCoeffDual]
    (q : ℕ) : K.hodgeLaplacian q =
      ((casimirCoeffDual - casimirRep : ℝ) : ℂ) • (LinearMap.id : C q →ₗ[ℂ] C q) :=
  inst.hodgeLaplacian_eq_casimir_smul q

/-- Borel-Wallach Casimir inequality: if `C q` is nontrivial in some degree `q` for a unitary
Kuga-Satake complex, then `casimirRep ≤ casimirCoeffDual`. -/
theorem casimir_le_of_nontrivial (K : HermitianCochainComplex C)
    (casimirRep casimirCoeffDual : ℝ) [IsKugaSatakeComplex K casimirRep casimirCoeffDual]
    (q : ℕ) [Nontrivial (C q)] : casimirRep ≤ casimirCoeffDual := by
  obtain ⟨ω, hω⟩ := exists_ne (0 : C q)
  have hnonneg : 0 ≤ (⟪K.hodgeLaplacian q ω, ω⟫_ℂ).re :=
    K.re_inner_hodgeLaplacian_self_nonneg q ω
  have hval : ⟪K.hodgeLaplacian q ω, ω⟫_ℂ =
      (((casimirCoeffDual - casimirRep) * ‖ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [laplacian_eq_casimir_smul K casimirRep casimirCoeffDual q, LinearMap.smul_apply,
      LinearMap.id_apply, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [hval, Complex.ofReal_re] at hnonneg
  have hsub := nonneg_of_mul_nonneg_left hnonneg (sq_pos_of_pos (norm_pos_iff.mpr hω))
  linarith

/-- Explicit two-sided inverse equivalence of `Δ^q` when `casimirRep ≠ casimirCoeffDual`. -/
def hodgeLaplacianEquivOfCasimirNe (K : HermitianCochainComplex C)
    {casimirRep casimirCoeffDual : ℝ} [IsKugaSatakeComplex K casimirRep casimirCoeffDual]
    (hne : casimirRep ≠ casimirCoeffDual) (q : ℕ) : C q ≃ₗ[ℂ] C q :=
  let invMap : C q →ₗ[ℂ] C q :=
    ((casimirCoeffDual - casimirRep : ℝ) : ℂ)⁻¹ • (LinearMap.id : C q →ₗ[ℂ] C q)
  have hsub : ((casimirCoeffDual - casimirRep : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hne.symm
  LinearEquiv.ofLinearMap (K.hodgeLaplacian q) invMap
    (by
      dsimp [invMap]
      rw [laplacian_eq_casimir_smul K casimirRep casimirCoeffDual q, LinearMap.smul_comp,
        LinearMap.comp_smul, LinearMap.id_comp, smul_smul, mul_inv_cancel₀ hsub, one_smul])
    (by
      dsimp [invMap]
      rw [laplacian_eq_casimir_smul K casimirRep casimirCoeffDual q, LinearMap.smul_comp,
        LinearMap.comp_smul, LinearMap.id_comp, smul_smul, inv_mul_cancel₀ hsub, one_smul])

/-- When `casimirRep ≠ casimirCoeffDual`, `Δ^q` is bijective in every degree `q`. -/
theorem hodgeLaplacian_bijective_of_casimir_ne (K : HermitianCochainComplex C)
    {casimirRep casimirCoeffDual : ℝ} [IsKugaSatakeComplex K casimirRep casimirCoeffDual]
    (hne : casimirRep ≠ casimirCoeffDual) (q : ℕ) : Function.Bijective (K.hodgeLaplacian q) :=
  (hodgeLaplacianEquivOfCasimirNe K hne q).bijective

/-- Borel-Wallach harmonic vanishing: if `casimirRep ≠ casimirCoeffDual`, then `ℋ^q(K) = ⊥`. -/
theorem harmonicSubspace_eq_bot_of_casimir_ne (K : HermitianCochainComplex C)
    {casimirRep casimirCoeffDual : ℝ} [IsKugaSatakeComplex K casimirRep casimirCoeffDual]
    (hne : casimirRep ≠ casimirCoeffDual) (q : ℕ) : K.harmonicSubspace q = ⊥ :=
  LinearMap.ker_eq_bot.mpr (hodgeLaplacian_bijective_of_casimir_ne K hne q).injective

/-- If `casimirRep ≠ casimirCoeffDual`, every closed relative cochain is exact (`Z^q = B^q`). -/
theorem cocycle_eq_coboundary_of_casimir_ne (K : HermitianCochainComplex C)
    {casimirRep casimirCoeffDual : ℝ} [IsKugaSatakeComplex K casimirRep casimirCoeffDual]
    (hne : casimirRep ≠ casimirCoeffDual) (q : ℕ) :
    K.cocycleSubspace q = K.coboundarySubspace q := by
  rw [← K.harmonic_sup_coboundary_eq_cocycle q,
    harmonicSubspace_eq_bot_of_casimir_ne K hne q, bot_sup_eq]

/-- Borel-Wallach cohomological vanishing: if `casimirRep ≠ casimirCoeffDual`, every relative
cohomology group `H^q(K)` vanishes (`Subsingleton`). -/
theorem cohomology_subsingleton_of_casimir_ne (K : HermitianCochainComplex C)
    {casimirRep casimirCoeffDual : ℝ} [IsKugaSatakeComplex K casimirRep casimirCoeffDual]
    (hne : casimirRep ≠ casimirCoeffDual) (q : ℕ) : Subsingleton (K.cohomology q) := by
  have hsub : Subsingleton ↥(K.harmonicSubspace q) := by
    rw [harmonicSubspace_eq_bot_of_casimir_ne K hne q]
    infer_instance
  exact (K.harmonicEquivCohomology q).symm.injective.subsingleton

/-- Dimension form of Borel-Wallach vanishing: `finrank ℂ H^q(K) = 0` when
`casimirRep ≠ casimirCoeffDual`. -/
theorem finrank_cohomology_eq_zero_of_casimir_ne (K : HermitianCochainComplex C)
    {casimirRep casimirCoeffDual : ℝ} [IsKugaSatakeComplex K casimirRep casimirCoeffDual]
    (hne : casimirRep ≠ casimirCoeffDual) (q : ℕ) : Module.finrank ℂ (K.cohomology q) = 0 := by
  have _ : Subsingleton (K.cohomology q) := cohomology_subsingleton_of_casimir_ne K hne q
  exact Module.finrank_zero_of_subsingleton

/-- Explicit cochain contracting homotopy `s^q = (casimirCoeffDual - casimirRep)⁻¹ • δ^q`. -/
@[expose] def casimirHomotopy (K : HermitianCochainComplex C)
    (casimirRep casimirCoeffDual : ℝ) (q : ℕ) : C q →ₗ[ℂ] prevSpace C q :=
  ((casimirCoeffDual - casimirRep : ℝ) : ℂ)⁻¹ • K.codiff q

/-- Contracting homotopy identity `s^{q+1} ∘ d^q + d_prev^q ∘ s^q = id` when
`casimirRep ≠ casimirCoeffDual`. -/
theorem casimirHomotopy_spec (K : HermitianCochainComplex C)
    {casimirRep casimirCoeffDual : ℝ} [IsKugaSatakeComplex K casimirRep casimirCoeffDual]
    (hne : casimirRep ≠ casimirCoeffDual) (q : ℕ) :
    (casimirHomotopy K casimirRep casimirCoeffDual (q + 1)).comp (K.d q) +
      (K.prevDiff q).comp (casimirHomotopy K casimirRep casimirCoeffDual q) = LinearMap.id := by
  have hsub : ((casimirCoeffDual - casimirRep : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hne.symm
  unfold casimirHomotopy
  rw [LinearMap.smul_comp, LinearMap.comp_smul, ← smul_add,
    K.codiff_comp_d_add_prevDiff_comp_codiff q,
    laplacian_eq_casimir_smul K casimirRep casimirCoeffDual q, smul_smul,
    inv_mul_cancel₀ hsub, one_smul]

/-- For a cohomological representation (`casimirRep = casimirCoeffDual`), `Δ^q = 0`. -/
theorem hodgeLaplacian_eq_zero_of_casimir_eq (K : HermitianCochainComplex C)
    {casimirRep casimirCoeffDual : ℝ} [IsKugaSatakeComplex K casimirRep casimirCoeffDual]
    (heq : casimirRep = casimirCoeffDual) (q : ℕ) : K.hodgeLaplacian q = 0 := by
  rw [laplacian_eq_casimir_smul K casimirRep casimirCoeffDual q, heq, sub_self]
  simp

/-- For a cohomological representation (`casimirRep = casimirCoeffDual`), `ℋ^q(K) = ⊤`. -/
theorem harmonicSubspace_eq_top_of_casimir_eq (K : HermitianCochainComplex C)
    {casimirRep casimirCoeffDual : ℝ} [IsKugaSatakeComplex K casimirRep casimirCoeffDual]
    (heq : casimirRep = casimirCoeffDual) (q : ℕ) : K.harmonicSubspace q = ⊤ := by
  ext ω
  simp only [Submodule.mem_top, iff_true]
  change K.hodgeLaplacian q ω = 0
  rw [hodgeLaplacian_eq_zero_of_casimir_eq K heq q, LinearMap.zero_apply]

/-- Borel-Wallach differential vanishing: if `casimirRep = casimirCoeffDual`, then `d^q = 0`. -/
theorem diff_eq_zero_of_casimir_eq (K : HermitianCochainComplex C)
    {casimirRep casimirCoeffDual : ℝ} [IsKugaSatakeComplex K casimirRep casimirCoeffDual]
    (heq : casimirRep = casimirCoeffDual) (q : ℕ) : K.d q = 0 := by
  refine LinearMap.ext fun ω ↦ ?_
  have hharm : ω ∈ K.harmonicSubspace q := by
    rw [harmonicSubspace_eq_top_of_casimir_eq K heq q]
    exact Submodule.mem_top
  exact ((K.mem_harmonicSubspace_iff q ω).mp hharm).1

/-- Borel-Wallach codifferential vanishing: if `casimirRep = casimirCoeffDual`, then `δ^q = 0`. -/
theorem codiff_eq_zero_of_casimir_eq (K : HermitianCochainComplex C)
    {casimirRep casimirCoeffDual : ℝ} [IsKugaSatakeComplex K casimirRep casimirCoeffDual]
    (heq : casimirRep = casimirCoeffDual) (q : ℕ) : K.codiff q = 0 := by
  refine LinearMap.ext fun ω ↦ ?_
  have hharm : ω ∈ K.harmonicSubspace q := by
    rw [harmonicSubspace_eq_top_of_casimir_eq K heq q]
    exact Submodule.mem_top
  exact ((K.mem_harmonicSubspace_iff q ω).mp hharm).2

/-- Incoming differential vanishes identically when `casimirRep = casimirCoeffDual`. -/
theorem prevDiff_eq_zero_of_casimir_eq (K : HermitianCochainComplex C)
    {casimirRep casimirCoeffDual : ℝ} [IsKugaSatakeComplex K casimirRep casimirCoeffDual]
    (heq : casimirRep = casimirCoeffDual) (q : ℕ) : K.prevDiff q = 0 := by
  cases q with
  | zero => rfl
  | succ r => exact diff_eq_zero_of_casimir_eq K heq r

/-- Canonical `ℂ`-linear isomorphism `C^q ≃ₗ[ℂ] H^q(K)` when `casimirRep = casimirCoeffDual`. -/
def cochainEquivCohomologyOfCasimirEq (K : HermitianCochainComplex C)
    {casimirRep casimirCoeffDual : ℝ} [IsKugaSatakeComplex K casimirRep casimirCoeffDual]
    (heq : casimirRep = casimirCoeffDual) (q : ℕ) : C q ≃ₗ[ℂ] K.cohomology q :=
  let topEquiv : C q ≃ₗ[ℂ] ↥(K.harmonicSubspace q) :=
    { toFun := fun ω ↦ ⟨ω, by
        rw [harmonicSubspace_eq_top_of_casimir_eq K heq q]
        exact Submodule.mem_top⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  topEquiv.trans (K.harmonicEquivCohomology q)

/-- Dimension identity `finrank ℂ H^q(K) = finrank ℂ C^q` when `casimirRep = casimirCoeffDual`. -/
theorem finrank_cohomology_eq_finrank_cochain_of_casimir_eq (K : HermitianCochainComplex C)
    {casimirRep casimirCoeffDual : ℝ} [IsKugaSatakeComplex K casimirRep casimirCoeffDual]
    (heq : casimirRep = casimirCoeffDual) (q : ℕ) :
    Module.finrank ℂ (K.cohomology q) = Module.finrank ℂ (C q) :=
  (LinearEquiv.finrank_eq (cochainEquivCohomologyOfCasimirEq K heq q)).symm

namespace HermitianCochainComplex

/-- Alternating cochain Euler-Poincaré characteristic `∑_{q=0}^N (-1)^q finrank ℂ (C q)`. -/
@[expose] def cochainEulerChar (K : HermitianCochainComplex C) : ℤ :=
  ∑ q ∈ Finset.range (K.topDegree + 1), (-1 : ℤ) ^ q * (Module.finrank ℂ (C q) : ℤ)

/-- Definitional unfolding of `cochainEulerChar`. -/
theorem cochainEulerChar_def (K : HermitianCochainComplex C) :
    K.cochainEulerChar =
      ∑ q ∈ Finset.range (K.topDegree + 1), (-1 : ℤ) ^ q * (Module.finrank ℂ (C q) : ℤ) := rfl

/-- Alternating cohomological Euler-Poincaré characteristic `∑_{q=0}^N (-1)^q finrank ℂ H^q(K)`. -/
@[expose] def cohomologyEulerChar (K : HermitianCochainComplex C) : ℤ :=
  ∑ q ∈ Finset.range (K.topDegree + 1), (-1 : ℤ) ^ q * (Module.finrank ℂ (K.cohomology q) : ℤ)

/-- Definitional unfolding of `cohomologyEulerChar`. -/
theorem cohomologyEulerChar_def (K : HermitianCochainComplex C) :
    K.cohomologyEulerChar = ∑ q ∈ Finset.range (K.topDegree + 1),
      (-1 : ℤ) ^ q * (Module.finrank ℂ (K.cohomology q) : ℤ) := rfl

/-- Degreewise identity `finrank C^q = finrank H^q + finrank B^q + finrank im d^q`. -/
theorem finrank_cochain_eq_cohomology_add_coboundaries (K : HermitianCochainComplex C) (q : ℕ) :
    Module.finrank ℂ (C q) = Module.finrank ℂ (K.cohomology q) +
      Module.finrank ℂ ↥(K.coboundarySubspace q) + Module.finrank ℂ ↥(LinearMap.range (K.d q)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (K.d q)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (K.harmonicSubspace q)
    (K.coboundarySubspace q)
  have hbot : Module.finrank ℂ ↥(⊥ : Submodule ℂ (C q)) = 0 := Module.finrank_zero_of_subsingleton
  rw [K.harmonic_sup_coboundary_eq_cocycle q, (K.disjoint_harmonic_coboundary q).eq_bot, hbot,
    add_zero, K.finrank_harmonic_eq_finrank_cohomology q] at h2
  change Module.finrank ℂ ↥(LinearMap.range (K.d q)) +
    Module.finrank ℂ ↥(K.cocycleSubspace q) = Module.finrank ℂ (C q) at h1
  omega

/-- Euler-Poincaré characteristic invariance: `cohomologyEulerChar K = cochainEulerChar K`. -/
theorem cohomologyEulerChar_eq_cochainEulerChar (K : HermitianCochainComplex C) :
    K.cohomologyEulerChar = K.cochainEulerChar := by
  unfold cohomologyEulerChar cochainEulerChar
  have _ : Subsingleton (C (K.topDegree + 1)) :=
    K.vanish_above (K.topDegree + 1) (Nat.lt_succ_self K.topDegree)
  have htop_range : Module.finrank ℂ ↥(LinearMap.range (K.d K.topDegree)) = 0 :=
    Module.finrank_zero_of_subsingleton
  have hbot_zero : Module.finrank ℂ ↥(K.coboundarySubspace 0) = 0 := by
    rw [K.coboundarySubspace_zero]
    exact Module.finrank_zero_of_subsingleton
  have hdiff : ∀ N : ℕ,
      ∑ q ∈ Finset.range (N + 1), (-1 : ℤ) ^ q *
        ((Module.finrank ℂ (C q) : ℤ) - (Module.finrank ℂ (K.cohomology q) : ℤ)) =
      (Module.finrank ℂ ↥(K.coboundarySubspace 0) : ℤ) +
        (-1 : ℤ) ^ N * (Module.finrank ℂ ↥(LinearMap.range (K.d N)) : ℤ) := by
    intro N
    induction N with
    | zero =>
      rw [Finset.sum_range_one]
      simp only [pow_zero, one_mul]
      have h0 := K.finrank_cochain_eq_cohomology_add_coboundaries 0
      omega
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hm := K.finrank_cochain_eq_cohomology_add_coboundaries (m + 1)
      have hcob : Module.finrank ℂ ↥(K.coboundarySubspace (m + 1)) =
          Module.finrank ℂ ↥(LinearMap.range (K.d m)) := rfl
      rw [hcob] at hm
      have hm_int : (Module.finrank ℂ (C (m + 1)) : ℤ) -
          (Module.finrank ℂ (K.cohomology (m + 1)) : ℤ) =
        (Module.finrank ℂ ↥(LinearMap.range (K.d m)) : ℤ) +
          (Module.finrank ℂ ↥(LinearMap.range (K.d (m + 1))) : ℤ) := by omega
      rw [hm_int, pow_succ]
      ring
  have hN := hdiff K.topDegree
  rw [hbot_zero, htop_range] at hN
  simp only [CharP.cast_eq_zero, mul_zero, add_zero] at hN
  have hsub_sum : (∑ q ∈ Finset.range (K.topDegree + 1),
      (-1 : ℤ) ^ q * (Module.finrank ℂ (C q) : ℤ)) -
    (∑ q ∈ Finset.range (K.topDegree + 1),
      (-1 : ℤ) ^ q * (Module.finrank ℂ (K.cohomology q) : ℤ)) = 0 := by
    rw [← Finset.sum_sub_distrib]
    convert hN using 2 with q
    ring
  linarith

end HermitianCochainComplex

/-- Any Kuga-Satake complex with `casimirRep ≠ casimirCoeffDual` has `cochainEulerChar K = 0`. -/
theorem cochainEulerChar_eq_zero_of_casimir_ne (K : HermitianCochainComplex C)
    {casimirRep casimirCoeffDual : ℝ} [IsKugaSatakeComplex K casimirRep casimirCoeffDual]
    (hne : casimirRep ≠ casimirCoeffDual) : K.cochainEulerChar = 0 := by
  rw [← K.cohomologyEulerChar_eq_cochainEulerChar]
  unfold HermitianCochainComplex.cohomologyEulerChar
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [finrank_cohomology_eq_zero_of_casimir_ne K hne q]
  simp

end HodgeTheory

end KugaSatake

/-! ### 5. Compatibility Namespace Exports -/

namespace KugaSatakeCasimir

export KugaSatake (prevSpace HermitianCochainComplex IsKugaSatakeComplex
  casimir_le_of_nontrivial hodgeLaplacianEquivOfCasimirNe
  hodgeLaplacian_bijective_of_casimir_ne harmonicSubspace_eq_bot_of_casimir_ne
  cocycle_eq_coboundary_of_casimir_ne cohomology_subsingleton_of_casimir_ne
  finrank_cohomology_eq_zero_of_casimir_ne casimirHomotopy casimirHomotopy_spec
  hodgeLaplacian_eq_zero_of_casimir_eq harmonicSubspace_eq_top_of_casimir_eq
  diff_eq_zero_of_casimir_eq codiff_eq_zero_of_casimir_eq prevDiff_eq_zero_of_casimir_eq
  cochainEquivCohomologyOfCasimirEq finrank_cohomology_eq_finrank_cochain_of_casimir_eq
  cochainEulerChar_eq_zero_of_casimir_ne)

namespace HermitianCochainComplex

export KugaSatake.HermitianCochainComplex (d_apply_d prevDiff prevDiff_zero prevDiff_succ
  d_comp_prevDiff d_prevDiff_apply codiff codiff_zero codiff_succ codiff_comp_codiff
  upLaplacian upLaplacian_def downLaplacian downLaplacian_def hodgeLaplacian
  hodgeLaplacian_def hodgeLaplacian_congr downLaplacian_zero hodgeLaplacian_succ
  codiff_comp_d_add_prevDiff_comp_codiff harmonicSubspace cocycleSubspace
  coboundarySubspace coboundarySubspace_zero coboundarySubspace_succ coboundary_le_cocycle
  cohomology inner_hodgeLaplacian_left adjoint_hodgeLaplacian inner_hodgeLaplacian_self
  re_inner_hodgeLaplacian_self re_inner_hodgeLaplacian_self_nonneg
  mem_harmonicSubspace_iff harmonic_le_cocycle orthogonal_coboundarySubspace
  harmonic_eq_cocycle_inf_orthogonal_coboundary disjoint_harmonic_coboundary
  harmonic_sup_coboundary_eq_cocycle isCompl_coboundary_harmonic_in_cocycle
  harmonicEquivCohomology harmonicEquivCohomology_apply
  finrank_harmonic_eq_finrank_cohomology cohomology_subsingleton_of_gt_topDegree
  cochainEulerChar cochainEulerChar_def cohomologyEulerChar cohomologyEulerChar_def
  finrank_cochain_eq_cohomology_add_coboundaries cohomologyEulerChar_eq_cochainEulerChar)

end HermitianCochainComplex

end KugaSatakeCasimir

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
