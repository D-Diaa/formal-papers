/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Data.Matrix.Basic
public import PaperLib.NumberTheory.Automorphic.HeckeRingOperators.HeckeAlgebraComm

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Petersson Adjointness, Normal Spectral Decomposition, Atkin–Lehner Involutions, and Newforms

This module develops the finite-dimensional complex inner-product spectral theory of commuting
Hecke operators, Petersson adjointness, Atkin–Lehner involutions, and oldspace–newspace
orthogonal decomposition, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Normal operators, Cartesian splitting, Fuglede's theorem, and joint diagonalization**:
   defines `opRealPart T` and `opImagPart T`, proves `IsStarNormal T ↔ Commute (opRealPart T)
   (opImagPart T)`, normal eigenvector adjoint law `T v = μ • v ↔ T.adjoint v = star μ • v`,
   orthogonality of distinct eigenspaces, real eigenvalues of self-adjoint operators (`μ.im = 0`),
   finite-dimensional Fuglede's theorem, adjoint/orthogonal-complement invariance of `T`-stable
   subspaces, and simultaneous orthogonal diagonalization (internal direct sum and explicit
   `OrthonormalBasis`) for any commuting family of normal operators.
2. **Petersson adjointness & coprime Hecke spaces (`PeterssonHeckeSpace V k N`)**: for positive
   weight `k : ℕ+` (`k ≥ 1`), bridges `HeckeOperatorFamily (Module.End ℂ V) k N` from
   `HeckeAlgebraComm` with unitary diamond operators `U_p` and Petersson adjointness
   `T_p^* = U_p^* T_p`. Proves normality of every coprime `T_p` and `T_n`, nebentypus conjugation
   `ε_p * star λ_p = λ_p`, self-adjointness and real eigenvalues under trivial nebentypus
   (`U_p = 1`), and joint orthogonal diagonalization.
3. **Atkin–Lehner involutions (`AtkinLehnerInvolution V`)**: characterizes unitary involutions as
   self-adjoint, constructs orthogonal projections `projPlus`, `projMinus` onto `V_+` and `V_-`,
   proves `V = V_+ ⊕⊥ V_-`, splits commuting coprime Hecke eigenspaces orthogonally into `±1`
   eigenforms, and proves the conjugate-eigenvalue twist under `W T W = T^*`.
4. **Oldspace–newspace decomposition & abstract multiplicity-one separation**: defines
   `newspace V_old := V_oldᗮ`, proves coprime Hecke & Atkin–Lehner stability of `newspace V_old`,
   builds a newspace orthonormal Hecke eigenbasis, and proves multiplicity-one scalar action, `±1`
   involution action, and abstract multiplicity-one uniqueness and orthogonality
   (`newform_uniqueness_of_finrank_le_one`, taking `dim(V_new ∩ E_χ) ≤ 1` as an abstract spectral
   hypothesis rather than proving it from classical cusp-form arithmetic).
5. **Closed `0`-binder realizations and sharp counterexamples**: 2D unitary nebentypus, 2D
   non-diagonal trivial nebentypus, 2D Atkin–Lehner `±1` splitting, 3D old/new stability, plus
   sharp counterexamples for non-normal Jordan blocks, non-unitary diamond operators, and
   non-commuting operators.

## References

* A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ_0(m)`*, Mathematische Annalen **185**
  (1970), 134–160.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM **228**, Springer (2005),
  Chapter 5, §§5.5–5.8, ISBN 0-387-23229-X.
* T. Miyake, *Modular Forms*, Springer Monographs in Mathematics, Springer (1989), §4.6,
  ISBN 978-3-540-29592-1.

## Tags

Petersson inner product, Hecke operators, normal operators, spectral theorem, Atkin-Lehner
involution, newform, multiplicity one, modular forms
-/

public noncomputable section

open scoped BigOperators InnerProductSpace ComplexOrder

namespace PaperLib.NumberTheory.Automorphic.HeckeRingOperators

/-! ### 1. Normal Operators, Cartesian Splitting, Fuglede's Theorem, and Joint Diagonalization -/

section NormalSpectralTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- **Self-adjoint real part** `(T + T^*) / 2` of a linear endomorphism `T : Module.End ℂ V`. -/
@[expose] def opRealPart (T : Module.End ℂ V) : Module.End ℂ V :=
  ((2 : ℂ)⁻¹) • (T + T.adjoint)

/-- **Self-adjoint imaginary part** `(T - T^*) / (2 i)` of `T : Module.End ℂ V`. -/
@[expose] def opImagPart (T : Module.End ℂ V) : Module.End ℂ V :=
  (-(Complex.I * (2 : ℂ)⁻¹)) • (T - T.adjoint)

/-- Cartesian reconstruction `opRealPart T + i • opImagPart T = T`. -/
@[simp] theorem opRealPart_add_I_smul_opImagPart (T : Module.End ℂ V) :
    opRealPart T + Complex.I • opImagPart T = T := by
  ext v
  simp only [opRealPart, opImagPart, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_add, smul_sub, smul_smul]
  have h1 : Complex.I * -(Complex.I * (2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [mul_neg, ← mul_assoc, Complex.I_mul_I]; ring
  have hhalf : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 := by norm_num
  rw [h1]
  calc (2 : ℂ)⁻¹ • T v + (2 : ℂ)⁻¹ • T.adjoint v +
        ((2 : ℂ)⁻¹ • T v - (2 : ℂ)⁻¹ • T.adjoint v)
      = ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) • T v := by rw [add_smul]; abel
    _ = T v := by rw [hhalf, one_smul]

/-- Adjoint Cartesian reconstruction `opRealPart T - i • opImagPart T = T.adjoint`. -/
@[simp] theorem opRealPart_sub_I_smul_opImagPart (T : Module.End ℂ V) :
    opRealPart T - Complex.I • opImagPart T = T.adjoint := by
  ext v
  simp only [opRealPart, opImagPart, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_add, smul_sub, smul_smul]
  have h1 : Complex.I * -(Complex.I * (2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [mul_neg, ← mul_assoc, Complex.I_mul_I]; ring
  have hhalf : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 := by norm_num
  rw [h1]
  calc (2 : ℂ)⁻¹ • T v + (2 : ℂ)⁻¹ • T.adjoint v -
        ((2 : ℂ)⁻¹ • T v - (2 : ℂ)⁻¹ • T.adjoint v)
      = ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) • T.adjoint v := by rw [add_smul]; abel
    _ = T.adjoint v := by rw [hhalf, one_smul]

/-- The real part `opRealPart T` is always symmetric (self-adjoint). -/
theorem isSymmetric_opRealPart (T : Module.End ℂ V) : (opRealPart T).IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint, LinearMap.isSelfAdjoint_iff', opRealPart,
    map_smulₛₗ, map_add, LinearMap.adjoint_adjoint, add_comm]
  congr 1
  rw [map_inv₀, map_ofNat]

/-- The imaginary part `opImagPart T` is always symmetric (self-adjoint). -/
theorem isSymmetric_opImagPart (T : Module.End ℂ V) : (opImagPart T).IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint, LinearMap.isSelfAdjoint_iff', opImagPart,
    map_smulₛₗ, map_sub, LinearMap.adjoint_adjoint]
  have hconj : starRingEnd ℂ (-(Complex.I * (2 : ℂ)⁻¹)) = Complex.I * (2 : ℂ)⁻¹ := by
    rw [map_neg, map_mul, Complex.conj_I, map_inv₀, map_ofNat, neg_mul, neg_neg]
  rw [hconj, neg_smul, ← smul_neg, neg_sub]

/-- **Cartesian characterization of normality**: `T` is normal (`T^* T = T T^*`) if and only if
`opRealPart T` and `opImagPart T` commute. -/
theorem isStarNormal_iff_commute_opRealPart_opImagPart (T : Module.End ℂ V) :
    IsStarNormal T ↔ Commute (opRealPart T) (opImagPart T) := by
  have hnorm : IsStarNormal T ↔ Commute T.adjoint T := ⟨fun h ↦ h.star_comm_self, fun h ↦ ⟨h⟩⟩
  rw [hnorm]
  constructor
  · intro hcomm
    have h1 : T * T.adjoint = T.adjoint * T := hcomm.symm.eq
    rw [Commute, SemiconjBy, opRealPart, opImagPart, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      mul_smul_comm, smul_comm]
    congr 2
    rw [add_mul, mul_sub, mul_sub, mul_add, sub_mul, sub_mul, h1]
  · intro hcomm
    have hc : Commute (opRealPart T - Complex.I • opImagPart T)
        (opRealPart T + Complex.I • opImagPart T) :=
      (Commute.refl (opRealPart T)).sub_left (hcomm.symm.smul_left Complex.I)
        |>.add_right ((hcomm.smul_right Complex.I).sub_left
          ((Commute.refl (opImagPart T)).smul_left Complex.I |>.smul_right Complex.I))
    rwa [opRealPart_sub_I_smul_opImagPart, opRealPart_add_I_smul_opImagPart] at hc

/-- **Norm criterion for normality** on `Module.End ℂ V`:
`IsStarNormal T ↔ ∀ v : V, ‖T v‖ = ‖T.adjoint v‖`. -/
theorem isStarNormal_iff_norm_adjoint (T : Module.End ℂ V) :
    IsStarNormal T ↔ ∀ v : V, ‖T v‖ = ‖T.adjoint v‖ := by
  have := FiniteDimensional.completeSpace ℂ V
  have hadj : ∀ v : V, (LinearMap.toContinuousLinearMap T).adjoint v = T.adjoint v := fun v ↦
    (congrArg (fun f : V →ₗ[ℂ] V ↦ f v) (LinearMap.adjoint_eq_toCLM_adjoint T)).symm
  have hclm : IsStarNormal T ↔ IsStarNormal (LinearMap.toContinuousLinearMap T) := by
    constructor <;> intro ⟨h⟩ <;> refine ⟨?_⟩
    · ext v
      have hv := congrArg (fun f : Module.End ℂ V ↦ f v) h
      simpa only [LinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
        mul_apply_eq_comp, LinearMap.coe_toContinuousLinearMap', hadj] using hv
    · ext v
      have hv := congrArg (fun f : V →L[ℂ] V ↦ f v) h
      simpa only [LinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
        mul_apply_eq_comp, LinearMap.coe_toContinuousLinearMap', hadj] using hv
  rw [hclm, ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint]
  simp only [LinearMap.coe_toContinuousLinearMap', hadj]

/-- Shifting a normal operator by a scalar `μ • 1` preserves normality. -/
theorem isStarNormal_sub_smul_one {T : Module.End ℂ V} (hT : IsStarNormal T) (μ : ℂ) :
    IsStarNormal (T - μ • (1 : Module.End ℂ V)) := by
  refine ⟨?_⟩
  rw [Commute, SemiconjBy, star_sub, star_smul, star_one, LinearMap.star_eq_adjoint]
  have hcomm : T.adjoint * T = T * T.adjoint := hT.star_comm_self.eq
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hcomm, smul_sub,
    smul_smul, mul_comm (star μ) μ]
  abel

/-- **Normal eigenvector adjoint law**: for a normal operator `T`,
`T v = μ • v ↔ T.adjoint v = star μ • v`. -/
theorem isStarNormal_apply_eq_smul_iff_adjoint {T : Module.End ℂ V} (hT : IsStarNormal T)
    (μ : ℂ) (v : V) :
    T v = μ • v ↔ T.adjoint v = star μ • v := by
  have hsub := (isStarNormal_iff_norm_adjoint (T - μ • (1 : Module.End ℂ V))).mp
    (isStarNormal_sub_smul_one hT μ) v
  have hadj : (T - μ • (1 : Module.End ℂ V)).adjoint v = T.adjoint v - star μ • v := by
    rw [map_sub, map_smulₛₗ, LinearMap.adjoint_one]; rfl
  rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, hadj] at hsub
  rw [← sub_eq_zero, ← norm_eq_zero, hsub, norm_eq_zero, sub_eq_zero]

/-- **Cartesian eigenspace identification** for a normal operator `T`:
`eigenspace T μ = eigenspace (opRealPart T) μ.re ⊓ eigenspace (opImagPart T) μ.im`. -/
theorem eigenspace_eq_inf_opRealPart_opImagPart {T : Module.End ℂ V} (hT : IsStarNormal T)
    (μ : ℂ) :
    Module.End.eigenspace T μ =
      Module.End.eigenspace (opRealPart T) (μ.re : ℂ) ⊓
        Module.End.eigenspace (opImagPart T) (μ.im : ℂ) := by
  ext v
  simp only [Submodule.mem_inf, Module.End.mem_eigenspace_iff]
  constructor
  · intro hv
    have hva := (isStarNormal_apply_eq_smul_iff_adjoint hT μ v).mp hv
    constructor
    · simp only [opRealPart, LinearMap.smul_apply, LinearMap.add_apply, hv, hva, ← add_smul,
        smul_smul]
      congr 1; apply Complex.ext
      · simp; ring
      · simp
    · simp only [opImagPart, LinearMap.smul_apply, LinearMap.sub_apply, hv, hva, ← sub_smul,
        smul_smul]
      congr 1; apply Complex.ext
      · simp; ring
      · simp
  · rintro ⟨hre, him⟩
    have hrec := congrArg (fun f : Module.End ℂ V ↦ f v) (opRealPart_add_I_smul_opImagPart T)
    rw [LinearMap.add_apply, LinearMap.smul_apply, hre, him, smul_smul, ← add_smul] at hrec
    rw [← hrec]
    congr 1; rw [mul_comm Complex.I]; exact Complex.re_add_im μ

/-- **Orthogonality of distinct eigenspaces of a normal operator**: if `IsStarNormal T`,
`μ ≠ ν`, `T u = μ • u`, and `T v = ν • v`, then `⟪u, v⟫_ℂ = 0`. -/
theorem inner_eq_zero_of_isStarNormal_ne {T : Module.End ℂ V} (hT : IsStarNormal T)
    {μ ν : ℂ} (hμν : μ ≠ ν) {u v : V}
    (hu : u ∈ Module.End.eigenspace T μ) (hv : v ∈ Module.End.eigenspace T ν) :
    ⟪u, v⟫_ℂ = 0 := by
  have hu' : T.adjoint u = star μ • u :=
    (isStarNormal_apply_eq_smul_iff_adjoint hT μ u).mp (Module.End.mem_eigenspace_iff.mp hu)
  have hv' : T v = ν • v := Module.End.mem_eigenspace_iff.mp hv
  have h1 : ⟪T.adjoint u, v⟫_ℂ = ⟪u, T v⟫_ℂ := LinearMap.adjoint_inner_left T v u
  rw [hu', hv', inner_smul_left, inner_smul_right, Complex.star_def, starRingEnd_self_apply] at h1
  have h2 : (μ - ν) * ⟪u, v⟫_ℂ = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hμν)

/-- Distinct eigenspaces of a normal operator form an `OrthogonalFamily`. -/
theorem orthogonalFamily_eigenspaces_of_isStarNormal {T : Module.End ℂ V} (hT : IsStarNormal T) :
    OrthogonalFamily ℂ (fun μ : ℂ ↦ Module.End.eigenspace T μ)
      (fun μ : ℂ ↦ (Module.End.eigenspace T μ).subtypeₗᵢ) :=
  fun _ _ hne u v ↦ inner_eq_zero_of_isStarNormal_ne hT hne u.2 v.2

omit [FiniteDimensional ℂ V] in
/-- **Reality of eigenvalues for self-adjoint operators**: if `T.IsSymmetric`, `T v = μ • v`,
and `v ≠ 0`, then `μ.im = 0`. -/
theorem isSymmetric_eigenvalue_im_eq_zero {T : Module.End ℂ V} (hT : T.IsSymmetric)
    {μ : ℂ} {v : V} (hv : v ≠ 0) (heig : T v = μ • v) : μ.im = 0 := by
  have h1 : ⟪T v, v⟫_ℂ = ⟪v, T v⟫_ℂ := hT v v
  rw [heig, inner_smul_left, inner_smul_right] at h1
  have hconj : starRingEnd ℂ μ = μ := mul_right_cancel₀ (inner_self_ne_zero.mpr hv) h1
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

/-- **Finite-dimensional spectral decomposition of a normal operator**: the eigenspaces of any
normal operator `T : Module.End ℂ V` span `V`. -/
theorem iSup_eigenspace_eq_top_of_isStarNormal {T : Module.End ℂ V} (hT : IsStarNormal T) :
    (⨆ μ : ℂ, Module.End.eigenspace T μ) = ⊤ := by
  have hcomm := (isStarNormal_iff_commute_opRealPart_opImagPart T).mp hT
  have hspan := LinearMap.IsSymmetric.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute
    (isSymmetric_opRealPart T) (isSymmetric_opImagPart T) hcomm
  rw [eq_top_iff, ← hspan]
  refine iSup_le fun α ↦ iSup_le fun β ↦ ?_
  intro v hv
  rcases Submodule.mem_inf.mp hv with ⟨hα, hβ⟩
  by_cases hv0 : v = 0
  · subst hv0; exact Submodule.zero_mem _
  · have hαim := isSymmetric_eigenvalue_im_eq_zero (isSymmetric_opRealPart T) hv0
      (Module.End.mem_eigenspace_iff.mp hα)
    have hβim := isSymmetric_eigenvalue_im_eq_zero (isSymmetric_opImagPart T) hv0
      (Module.End.mem_eigenspace_iff.mp hβ)
    let μ : ℂ := ⟨α.re, β.re⟩
    refine Submodule.mem_iSup_of_mem μ ?_
    rw [eigenspace_eq_inf_opRealPart_opImagPart hT μ, Submodule.mem_inf]
    have hαeq : (μ.re : ℂ) = α := by apply Complex.ext <;> simp [μ, hαim]
    have hβeq : (μ.im : ℂ) = β := by apply Complex.ext <;> simp [μ, hβim]
    rw [hαeq, hβeq]
    exact ⟨hα, hβ⟩

/-- **Finite-Dimensional Fuglede Theorem**: if `T` is normal and `S` commutes with `T`, then `S`
also commutes with `T.adjoint`. -/
theorem commute_adjoint_of_isStarNormal_commute {S T : Module.End ℂ V}
    (hT : IsStarNormal T) (hST : Commute S T) : Commute S T.adjoint := by
  rw [Commute, SemiconjBy]
  ext v
  have hv_mem : v ∈ (⨆ μ : ℂ, Module.End.eigenspace T μ) := by
    rw [iSup_eigenspace_eq_top_of_isStarNormal hT]; exact Submodule.mem_top
  refine Submodule.iSup_induction (p := fun μ : ℂ ↦ Module.End.eigenspace T μ)
    (motive := fun x ↦ (S * T.adjoint) x = (T.adjoint * S) x) hv_mem
    (fun μ x hx ↦ ?_) (by simp) (fun x y hx hy ↦ by rw [map_add, map_add, hx, hy])
  have hxT : T x = μ • x := Module.End.mem_eigenspace_iff.mp hx
  have hxTa : T.adjoint x = star μ • x := (isStarNormal_apply_eq_smul_iff_adjoint hT μ x).mp hxT
  have hSxT : T (S x) = μ • S x := by
    have hc := congrArg (fun f : Module.End ℂ V ↦ f x) hST.eq
    rw [mul_apply_eq_comp, mul_apply_eq_comp] at hc
    rw [← hc, hxT, map_smul]
  have hSxTa : T.adjoint (S x) = star μ • S x :=
    (isStarNormal_apply_eq_smul_iff_adjoint hT μ (S x)).mp hSxT
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hxTa, map_smul, hSxTa]

/-- Corollary of Fuglede: any operator commuting with normal `T` commutes with `opRealPart T` and
`opImagPart T`. -/
theorem commute_opRealPart_opImagPart_of_isStarNormal {S T : Module.End ℂ V}
    (hT : IsStarNormal T) (hST : Commute S T) :
    Commute S (opRealPart T) ∧ Commute S (opImagPart T) := by
  have hSTa := commute_adjoint_of_isStarNormal_commute hT hST
  exact ⟨(hST.add_right hSTa).smul_right _, (hST.sub_right hSTa).smul_right _⟩

/-- **Normal invariant-subspace adjoint stability**: if `T` is normal on finite-dimensional `V`
and `W ≤ V` is `T`-invariant, then `W` is also `T.adjoint`-invariant and `Wᗮ` is both `T`- and
`T.adjoint`-invariant. -/
theorem mapsTo_adjoint_and_orthogonal_of_isStarNormal {T : Module.End ℂ V} (hT : IsStarNormal T)
    {W : Submodule ℂ V} (hW : ∀ v ∈ W, T v ∈ W) :
    (∀ v ∈ W, T.adjoint v ∈ W) ∧ (∀ v ∈ Wᗮ, T v ∈ Wᗮ) ∧ (∀ v ∈ Wᗮ, T.adjoint v ∈ Wᗮ) := by
  have := FiniteDimensional.completeSpace ℂ V
  let b := stdOrthonormalBasis ℂ W
  let P := W.starProjection
  have hsum_norm : ∑ i, ‖T (b i : V)‖ ^ 2 = ∑ i, ‖T.adjoint (b i : V)‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [(isStarNormal_iff_norm_adjoint T).mp hT (b i : V)]
  have hparseval : ∀ w ∈ W, ‖w‖ ^ 2 = ∑ j, ‖⟪(b j : V), w⟫_ℂ‖ ^ 2 := fun w hw ↦ by
    simpa [Submodule.coe_inner] using (b.sum_sq_norm_inner_right ⟨w, hw⟩).symm
  have hproj_norm : ∀ x : V, ‖(P x : V)‖ ^ 2 = ∑ j, ‖⟪(b j : V), x⟫_ℂ‖ ^ 2 := fun x ↦ by
    rw [hparseval (P x) (W.starProjection_apply_mem x)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h0 : ⟪(b j : V), x - P x⟫_ℂ = 0 := Submodule.inner_right_of_mem_orthogonal (b j).2
      (Submodule.sub_starProjection_mem_orthogonal x)
    rw [inner_sub_right, sub_eq_zero] at h0; rw [h0]
  have hsum_proj : ∑ i, ‖P (T.adjoint (b i : V))‖ ^ 2 = ∑ i, ‖T.adjoint (b i : V)‖ ^ 2 := by
    rw [← hsum_norm]
    calc ∑ i, ‖P (T.adjoint (b i : V))‖ ^ 2
        = ∑ i, ∑ j, ‖⟪(b j : V), T.adjoint (b i : V)⟫_ℂ‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ hproj_norm _
      _ = ∑ j, ∑ i, ‖⟪(b j : V), T.adjoint (b i : V)⟫_ℂ‖ ^ 2 := Finset.sum_comm
      _ = ∑ j, ∑ i, ‖⟪(b i : V), T (b j : V)⟫_ℂ‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
            rw [LinearMap.adjoint_inner_right, ← inner_conj_symm, RCLike.norm_conj]
      _ = ∑ j, ‖T (b j : V)‖ ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ (hparseval _ (hW _ (b j).2)).symm
  have hdiff_zero : ∀ i, ‖T.adjoint (b i : V) - P (T.adjoint (b i : V))‖ ^ 2 = 0 := by
    have hpyth : ∀ x : V, ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 := fun x ↦ by
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P x) (x - P x)
        (Submodule.inner_right_of_mem_orthogonal (W.starProjection_apply_mem x)
          (Submodule.sub_starProjection_mem_orthogonal x))
      rw [add_sub_cancel] at h; simpa only [sq] using h
    have hsum_diff : ∑ i, ‖T.adjoint (b i : V) - P (T.adjoint (b i : V))‖ ^ 2 = 0 := by
      have htot : ∑ i, ‖T.adjoint (b i : V)‖ ^ 2 = ∑ i, ‖P (T.adjoint (b i : V))‖ ^ 2 +
          ∑ i, ‖T.adjoint (b i : V) - P (T.adjoint (b i : V))‖ ^ 2 := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hpyth _
      linarith
    exact fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum_diff i
      (Finset.mem_univ i)
  have hW_adj : ∀ v ∈ W, T.adjoint v ∈ W := fun v hv ↦ by
    have hv_eq : v = ∑ i, b.repr ⟨v, hv⟩ i • (b i : V) := by
      simpa using (congrArg Subtype.val (b.sum_repr ⟨v, hv⟩)).symm
    rw [hv_eq, map_sum]
    refine Submodule.sum_mem W fun i _ ↦ ?_
    rw [map_smul]; refine Submodule.smul_mem W _ ?_
    have h0 : T.adjoint (b i : V) - P (T.adjoint (b i : V)) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (hdiff_zero i))
    rw [sub_eq_zero.mp h0]; exact W.starProjection_apply_mem _
  refine ⟨hW_adj, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rw [Submodule.mem_orthogonal] at hv ⊢
    exact fun u hu ↦ by rw [← LinearMap.adjoint_inner_left]; exact hv _ (hW_adj u hu)
  · rw [Submodule.mem_orthogonal] at hv ⊢
    exact fun u hu ↦ by rw [LinearMap.adjoint_inner_right]; exact hv _ (hW u hu)

/-- **Joint eigenspace** of a family of endomorphisms `T : ι → Module.End ℂ V` for an eigenvalue
map `χ : ι → ℂ`. -/
@[expose] def jointEigenspace {ι : Type*} (T : ι → Module.End ℂ V) (χ : ι → ℂ) :
    Submodule ℂ V :=
  ⨅ i, Module.End.eigenspace (T i) (χ i)

omit [FiniteDimensional ℂ V] in
/-- Membership in `jointEigenspace T χ`: `v ∈ jointEigenspace T χ ↔ ∀ i, T i v = χ i • v`. -/
theorem mem_jointEigenspace_iff {ι : Type*} {T : ι → Module.End ℂ V} {χ : ι → ℂ} {v : V} :
    v ∈ jointEigenspace T χ ↔ ∀ i, T i v = χ i • v := by
  simp [jointEigenspace, Submodule.mem_iInf]

/-- **Orthogonality of distinct joint eigenspaces** for any family of normal operators. -/
theorem orthogonalFamily_jointEigenspace {ι : Type*} {T : ι → Module.End ℂ V}
    (hT : ∀ i, IsStarNormal (T i)) :
    OrthogonalFamily ℂ (fun χ : ι → ℂ ↦ jointEigenspace T χ)
      (fun χ : ι → ℂ ↦ (jointEigenspace T χ).subtypeₗᵢ) :=
  fun _ _ hne u v ↦ by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact inner_eq_zero_of_isStarNormal_ne (hT i) hi
      ((Submodule.mem_iInf _).mp u.2 i) ((Submodule.mem_iInf _).mp v.2 i)

/-- Pairwise orthogonality of vectors in distinct joint eigenspaces of normal operators. -/
theorem inner_eq_zero_of_jointEigenspace_ne {ι : Type*} {T : ι → Module.End ℂ V}
    (hT : ∀ i, IsStarNormal (T i)) {χ₁ χ₂ : ι → ℂ} (hne : χ₁ ≠ χ₂) {u v : V}
    (hu : u ∈ jointEigenspace T χ₁) (hv : v ∈ jointEigenspace T χ₂) :
    ⟪u, v⟫_ℂ = 0 :=
  orthogonalFamily_jointEigenspace hT hne ⟨u, hu⟩ ⟨v, hv⟩

/-- **Simultaneous Spectral Decomposition for Commuting Normal Families**: any pairwise commuting
family `{T i}` of normal operators on finite-dimensional `V` has spanning joint eigenspaces. -/
theorem iSup_jointEigenspace_eq_top {ι : Type*} {T : ι → Module.End ℂ V}
    (hT : ∀ i, IsStarNormal (T i)) (hcomm : ∀ i j, Commute (T i) (T j)) :
    (⨆ χ : ι → ℂ, jointEigenspace T χ) = ⊤ := by
  let S : ι ⊕ ι → Module.End ℂ V :=
    Sum.elim (fun i ↦ opRealPart (T i)) (fun i ↦ opImagPart (T i))
  have hS_sym : ∀ k, (S k).IsSymmetric := fun k ↦ by
    cases k with
    | inl i => exact isSymmetric_opRealPart (T i)
    | inr i => exact isSymmetric_opImagPart (T i)
  have hS_comm : Pairwise (Function.onFun Commute S) := fun a b _ ↦ by
    cases a with
    | inl i => cases b with
      | inl j => exact (commute_opRealPart_opImagPart_of_isStarNormal (hT i)
          (commute_opRealPart_opImagPart_of_isStarNormal (hT j) (hcomm i j)).1.symm).1.symm
      | inr j => exact (commute_opRealPart_opImagPart_of_isStarNormal (hT i)
          (commute_opRealPart_opImagPart_of_isStarNormal (hT j) (hcomm i j)).2.symm).1.symm
    | inr i => cases b with
      | inl j => exact (commute_opRealPart_opImagPart_of_isStarNormal (hT i)
          (commute_opRealPart_opImagPart_of_isStarNormal (hT j) (hcomm i j)).1.symm).2.symm
      | inr j => exact (commute_opRealPart_opImagPart_of_isStarNormal (hT i)
          (commute_opRealPart_opImagPart_of_isStarNormal (hT j) (hcomm i j)).2.symm).2.symm
  have hspan := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hS_sym hS_comm
  rw [eq_top_iff, ← hspan]
  refine iSup_le fun γ v hv ↦ ?_
  by_cases hv0 : v = 0
  · subst hv0; exact Submodule.zero_mem _
  · let χ : ι → ℂ := fun i ↦ ⟨(γ (Sum.inl i)).re, (γ (Sum.inr i)).re⟩
    refine Submodule.mem_iSup_of_mem χ (mem_jointEigenspace_iff.mpr fun i ↦ ?_)
    have hre := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv (Sum.inl i))
    have him := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv (Sum.inr i))
    have hre_im := isSymmetric_eigenvalue_im_eq_zero (isSymmetric_opRealPart _) hv0 hre
    have him_im := isSymmetric_eigenvalue_im_eq_zero (isSymmetric_opImagPart _) hv0 him
    have hα : ((χ i).re : ℂ) = γ (Sum.inl i) := by apply Complex.ext <;> simp [χ, hre_im]
    have hβ : ((χ i).im : ℂ) = γ (Sum.inr i) := by apply Complex.ext <;> simp [χ, him_im]
    exact Module.End.mem_eigenspace_iff.mp <| by
      rw [eigenspace_eq_inf_opRealPart_opImagPart (hT i) (χ i), Submodule.mem_inf,
        Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff, hα, hβ]
      exact ⟨hre, him⟩

/-- **Internal orthogonal direct-sum decomposition** into joint eigenspaces of a commuting family
of normal operators. -/
theorem directSum_isInternal_jointEigenspace {ι : Type*} [DecidableEq (ι → ℂ)]
    {T : ι → Module.End ℂ V} (hT : ∀ i, IsStarNormal (T i))
    (hcomm : ∀ i j, Commute (T i) (T j)) :
    DirectSum.IsInternal (jointEigenspace T) := by
  rw [(orthogonalFamily_jointEigenspace hT).isInternal_iff, iSup_jointEigenspace_eq_top hT hcomm,
    Submodule.top_orthogonal_eq_bot]

/-- **Simultaneous Orthonormal Eigenbasis Theorem**: any pairwise commuting family of normal
operators on finite-dimensional `V` admits an `OrthonormalBasis` of joint eigenvectors. -/
theorem exists_orthonormalBasis_jointEigenvectors {ι : Type*} {T : ι → Module.End ℂ V}
    (hT : ∀ i, IsStarNormal (T i)) (hcomm : ∀ i j, Commute (T i) (T j)) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V)
      (ev : Fin (Module.finrank ℂ V) → ι → ℂ),
      ∀ (j : Fin (Module.finrank ℂ V)) (i : ι), T i (b j) = ev j i • b j := by
  classical
  let S := { χ : ι → ℂ // jointEigenspace T χ ≠ ⊥ }
  have hortho' : OrthogonalFamily ℂ (fun χ : S ↦ jointEigenspace T χ.1)
      (fun χ : S ↦ (jointEigenspace T χ.1).subtypeₗᵢ) :=
    (orthogonalFamily_jointEigenspace hT).comp Subtype.coe_injective
  have hfin : Finite S := by
    let w : S → V := fun χ ↦ Classical.choose (Submodule.exists_mem_ne_zero_of_ne_bot χ.2)
    have hw_mem : ∀ χ : S, w χ ∈ jointEigenspace T χ.1 := fun χ ↦
      (Classical.choose_spec (Submodule.exists_mem_ne_zero_of_ne_bot χ.2)).1
    have hw_ne : ∀ χ : S, w χ ≠ 0 := fun χ ↦
      (Classical.choose_spec (Submodule.exists_mem_ne_zero_of_ne_bot χ.2)).2
    have hli : LinearIndependent ℂ w := by
      rw [linearIndependent_iff']
      intro s c hsum j hj
      have h0 : ⟪w j, ∑ k ∈ s, c k • w k⟫_ℂ = 0 := by rw [hsum, inner_zero_right]
      rw [inner_sum] at h0
      have hterm : ∀ k ∈ s, ⟪w j, c k • w k⟫_ℂ = if k = j then c j * ⟪w j, w j⟫_ℂ else 0 :=
        fun k _ ↦ by
          by_cases hkj : k = j
          · subst hkj; simp [inner_smul_right]
          · simp only [hkj, ↓reduceIte, inner_smul_right]
            have hjk : ⟪w j, w k⟫_ℂ = 0 := hortho' (Ne.symm hkj) ⟨w j, hw_mem j⟩ ⟨w k, hw_mem k⟩
            rw [hjk, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s j] at h0
      simp only [hj, ↓reduceIte] at h0
      exact (mul_eq_zero.mp h0).resolve_right (inner_self_ne_zero.mpr (hw_ne j))
    exact hli.finite
  let _ : Fintype S := Fintype.ofFinite S
  have hint' : DirectSum.IsInternal (fun χ : S ↦ jointEigenspace T χ.1) := by
    rw [hortho'.isInternal_iff, iSup_ne_bot_subtype, iSup_jointEigenspace_eq_top hT hcomm,
      Submodule.top_orthogonal_eq_bot]
  refine ⟨hint'.subordinateOrthonormalBasis rfl hortho',
    fun j ↦ (hint'.subordinateOrthonormalBasisIndex rfl j hortho').1, fun j i ↦ ?_⟩
  exact mem_jointEigenspace_iff.mp (hint'.subordinateOrthonormalBasis_subordinate rfl j hortho') i

end NormalSpectralTheory

/-! ### 2. Petersson Adjointness and Coprime Hecke Spectral Decomposition -/

section PeterssonAdjointLemmas

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- Every unitary endomorphism and its adjoint preserve norms on `V`. -/
theorem norm_unitary_adjoint_apply {U : Module.End ℂ V} (hU : U ∈ unitary (Module.End ℂ V))
    (v : V) : ‖U.adjoint v‖ = ‖v‖ := by
  have hinner : ⟪U.adjoint v, U.adjoint v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [LinearMap.adjoint_inner_right, ← mul_apply_eq_comp, ← LinearMap.star_eq_adjoint, hU.2,
      one_apply_eq_self]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
  have hsq : ‖U.adjoint v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast hinner
  nlinarith [norm_nonneg (U.adjoint v), norm_nonneg v]

/-- **Petersson-Adjoint Normality Theorem**: if `U` is unitary and `T.adjoint = U.adjoint * T`
(equivalently `T^* = U⁻¹ T`), then `T` is unconditionally normal (`IsStarNormal T`). -/
theorem isStarNormal_of_adjoint_eq_unitary_mul {T U : Module.End ℂ V}
    (hU : U ∈ unitary (Module.End ℂ V)) (hadj : T.adjoint = U.adjoint * T) :
    IsStarNormal T := by
  rw [isStarNormal_iff_norm_adjoint]
  intro v
  rw [hadj, mul_apply_eq_comp, norm_unitary_adjoint_apply hU]

/-- **Nebentypus Eigenvalue Conjugation Law**: if `U` is unitary, `T^* = U^* T`, and `v ≠ 0` is a
joint eigenvector with `T v = μ • v` and `U v = ε • v`, then `‖ε‖ = 1` and `ε * star μ = μ`. -/
theorem nebentypus_eigenvalue_conj {T U : Module.End ℂ V}
    (hU : U ∈ unitary (Module.End ℂ V)) (hadj : T.adjoint = U.adjoint * T)
    {μ ε : ℂ} {v : V} (hv : v ≠ 0) (hTv : T v = μ • v) (hUv : U v = ε • v) :
    ‖ε‖ = 1 ∧ ε * star μ = μ := by
  have hnormT := isStarNormal_of_adjoint_eq_unitary_mul hU hadj
  have hnormU : IsStarNormal U := ⟨by rw [Commute, SemiconjBy, hU.1, hU.2]⟩
  have hUav : U.adjoint v = star ε • v :=
    (isStarNormal_apply_eq_smul_iff_adjoint hnormU ε v).mp hUv
  have hTav : T.adjoint v = star μ • v :=
    (isStarNormal_apply_eq_smul_iff_adjoint hnormT μ v).mp hTv
  have h1 : ‖ε‖ = 1 := by
    have h := norm_unitary_adjoint_apply hU v
    rw [hUav, norm_smul, Complex.star_def, RCLike.norm_conj] at h
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    nlinarith
  have h2 : star μ = star ε * μ := by
    have heq := congrArg (fun f : Module.End ℂ V ↦ f v) hadj
    rw [hTav, mul_apply_eq_comp, hTv, map_smul, hUav, smul_smul, mul_comm μ (star ε)] at heq
    exact smul_left_injective ℂ hv heq
  refine ⟨h1, ?_⟩
  have hε : ε * star ε = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; norm_num
  calc ε * star μ = ε * (star ε * μ) := by rw [h2]
    _ = (ε * star ε) * μ := by ring
    _ = μ := by rw [hε, one_mul]

end PeterssonAdjointLemmas

/-- Subtype of primes `p` not dividing the level `N`. -/
abbrev CoprimePrime (N : ℕ) : Type := { p : ℕ // p.Prime ∧ ¬ p ∣ N }

/-- **Petersson-Adjoint Hecke Space** of positive weight `k : ℕ+` (`k ≥ 1`) and level `N` on a
finite-dimensional complex inner product space `V`: packages a
`HeckeOperatorFamily (Module.End ℂ V) k N` whose coprime prime Hecke and diamond operators
commute, with unitary diamond operators `U_p` satisfying Petersson adjointness
`T_p^* = U_p^* T_p`. -/
structure PeterssonHeckeSpace (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (k : ℕ+) (N : ℕ) where
  /-- Underlying abstract Hecke operator family `(T_n, ⟨d⟩)` in `Module.End ℂ V`. -/
  hecke : HeckeOperatorFamily (Module.End ℂ V) k N
  /-- Unitarity of coprime prime diamond operators `U_p ∈ unitary`. -/
  diamond_unitary : ∀ p, p.Prime → ¬ p ∣ N → hecke.diamond p ∈ unitary (Module.End ℂ V)
  /-- Pairwise commutation of coprime prime Hecke operators. -/
  commute_op : ∀ p q, p.Prime → q.Prime → ¬ p ∣ N → ¬ q ∣ N →
    Commute (hecke.op p) (hecke.op q)
  /-- Commutation of coprime prime Hecke operators with coprime prime diamond operators. -/
  commute_op_diamond : ∀ p q, p.Prime → q.Prime → ¬ p ∣ N → ¬ q ∣ N →
    Commute (hecke.op p) (hecke.diamond q)
  /-- Pairwise commutation of coprime prime diamond operators. -/
  commute_diamond : ∀ p q, p.Prime → q.Prime → ¬ p ∣ N → ¬ q ∣ N →
    Commute (hecke.diamond p) (hecke.diamond q)
  /-- Petersson adjointness identity `T_p^* = U_p^* T_p` (`U_p^* = U_p⁻¹`). -/
  petersson_adjoint : ∀ p, p.Prime → ¬ p ∣ N →
    (hecke.op p).adjoint = (hecke.diamond p).adjoint * hecke.op p

namespace PeterssonHeckeSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {k : ℕ+} {N : ℕ}

/-- Every coprime prime Hecke operator `T_p` (`p ∤ N`) is normal (`T_p^* T_p = T_p T_p^*`). -/
theorem isStarNormal_op_prime (H : PeterssonHeckeSpace V k N) {p : ℕ}
    (hp : p.Prime) (hpN : ¬ p ∣ N) : IsStarNormal (H.hecke.op p) :=
  isStarNormal_of_adjoint_eq_unitary_mul (H.diamond_unitary p hp hpN)
    (H.petersson_adjoint p hp hpN)

/-- Full commutativity of coprime-to-level Hecke operators `T_m T_n = T_n T_m` (`m, n ≥ 1`,
coprime to `N`), inherited from `HeckeOperatorFamily.commute_op_of_coprime`. -/
theorem commute_op_coprime (H : PeterssonHeckeSpace V k N) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hmN : Nat.Coprime m N) (hnN : Nat.Coprime n N) :
    Commute (H.hecke.op m) (H.hecke.op n) :=
  H.hecke.commute_op_of_coprime H.commute_op H.commute_op_diamond H.commute_diamond hm hn hmN hnN

/-- Every coprime prime-power Hecke operator `T_{p^r}` (`p ∤ N`) is normal. -/
theorem isStarNormal_op_prime_pow (H : PeterssonHeckeSpace V k N) {p : ℕ}
    (hp : p.Prime) (hpN : ¬ p ∣ N) (r : ℕ) : IsStarNormal (H.hecke.op (p ^ r)) := by
  have hTp := H.isStarNormal_op_prime hp hpN
  have hUp : IsStarNormal (H.hecke.diamond p) :=
    ⟨by rw [Commute, SemiconjBy, (H.diamond_unitary p hp hpN).1, (H.diamond_unitary p hp hpN).2]⟩
  have hcTD := H.commute_op_diamond p p hp hp hpN hpN
  have hcTaD := (commute_adjoint_of_isStarNormal_commute hTp hcTD.symm).symm
  have hcTDa := commute_adjoint_of_isStarNormal_commute hUp hcTD
  have hcomm_adj : ∀ s : ℕ, Commute (H.hecke.op (p ^ s)).adjoint (H.hecke.op p) ∧
      Commute (H.hecke.op (p ^ s)).adjoint (H.hecke.diamond p) := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 =>
        rw [pow_zero, H.hecke.op_one, LinearMap.adjoint_one]
        exact ⟨Commute.one_left _, Commute.one_left _⟩
      | 1 =>
        rw [pow_one]
        exact ⟨hTp.star_comm_self, hcTaD⟩
      | m + 2 =>
        rw [H.hecke.op_prime_pow_succ_succ hp hpN m, ← LinearMap.star_eq_adjoint, star_sub,
          star_mul, star_mul, star_mul, star_pow, star_natCast]
        simp only [LinearMap.star_eq_adjoint]
        have h1 := ih (m + 1) (by omega)
        have h0 := ih m (by omega)
        constructor
        · exact (h1.1.mul_left hTp.star_comm_self).sub_left
            ((h0.1.mul_left hcTDa.symm).mul_left ((Nat.commute_cast _ p).symm.pow_left _))
        · exact (h1.2.mul_left hcTaD).sub_left
            ((h0.2.mul_left hUp.star_comm_self).mul_left ((Nat.commute_cast _ p).symm.pow_left _))
  refine ⟨?_⟩
  rw [LinearMap.star_eq_adjoint]
  exact H.hecke.commute_op_prime_pow_right hp (hcomm_adj r).1 (fun _ ↦ (hcomm_adj r).2) r

/-- Every Hecke operator `T_n` with `n ≥ 1` and `Nat.Coprime n N` is normal. -/
theorem isStarNormal_op_coprime (H : PeterssonHeckeSpace V k N) {n : ℕ}
    (hn : 0 < n) (hnN : Nat.Coprime n N) : IsStarNormal (H.hecke.op n) := by
  have hprod : ∀ {A B : Module.End ℂ V}, IsStarNormal A → IsStarNormal B → Commute A B →
      IsStarNormal (A * B) := fun {A B} hA hB hAB ↦ by
    have hABa := commute_adjoint_of_isStarNormal_commute hB hAB
    have hAaB := (commute_adjoint_of_isStarNormal_commute hA hAB.symm).symm
    have hAc : A.adjoint * A = A * A.adjoint := hA.star_comm_self.eq
    have hBc : B.adjoint * B = B * B.adjoint := hB.star_comm_self.eq
    refine ⟨?_⟩
    rw [Commute, SemiconjBy, star_mul, LinearMap.star_eq_adjoint, LinearMap.star_eq_adjoint]
    calc B.adjoint * A.adjoint * (A * B)
        = B.adjoint * (A.adjoint * A) * B := by simp only [mul_assoc]
      _ = B.adjoint * (A * A.adjoint) * B := by rw [hAc]
      _ = (B.adjoint * A) * (A.adjoint * B) := by simp only [mul_assoc]
      _ = (A * B.adjoint) * (B * A.adjoint) := by rw [hABa.symm.eq, hAaB.eq]
      _ = A * (B.adjoint * B) * A.adjoint := by simp only [mul_assoc]
      _ = A * (B * B.adjoint) * A.adjoint := by rw [hBc]
      _ = A * B * (B.adjoint * A.adjoint) := by simp only [mul_assoc]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; rw [H.hecke.op_one]; exact ⟨Commute.one_left _⟩
    · have hp := Nat.minFac_prime hn1
      let p := n.minFac; let e := n.factorization p
      have he := Nat.Prime.factorization_pos_of_dvd hp (Nat.ne_of_gt hn) (Nat.minFac_dvd n)
      have hpN : ¬ p ∣ N := fun hd ↦ hp.not_dvd_one (hnN ▸ Nat.dvd_gcd (Nat.minFac_dvd n) hd)
      have hpe := Nat.ordProj_dvd n p
      let n' := n / p ^ e
      have hcop := (Nat.coprime_ordCompl hp (Nat.ne_of_gt hn)).pow_left e
      have hn'_pos := Nat.div_pos (Nat.le_of_dvd hn hpe) (pow_pos hp.pos e)
      have hn'_lt := Nat.div_lt_self hn (one_lt_pow₀ hp.one_lt (Nat.ne_of_gt he))
      have hn'N : Nat.Coprime n' N := hnN.coprime_dvd_left (Nat.div_dvd_of_dvd hpe)
      have hpeN : Nat.Coprime (p ^ e) N := (hp.coprime_iff_not_dvd.mpr hpN).pow_left e
      rw [← Nat.mul_div_cancel' hpe, H.hecke.op_mul_coprime hcop]
      exact hprod (H.isStarNormal_op_prime_pow hp hpN e) (ih n' hn'_lt hn'_pos hn'N)
        (H.commute_op_coprime (pow_pos hp.pos e) hn'_pos hpeN hn'N)

/-- **Trivial-nebentypus self-adjointness**: when `U_p = 1` for all primes `p ∤ N`, every coprime
prime Hecke operator `T_p` is self-adjoint (`(H.hecke.op p).IsSymmetric`). -/
theorem isSymmetric_op_prime_of_trivial (H : PeterssonHeckeSpace V k N)
    (htriv : ∀ p, p.Prime → ¬ p ∣ N → H.hecke.diamond p = 1)
    {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) : (H.hecke.op p).IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint, LinearMap.isSelfAdjoint_iff',
    H.petersson_adjoint p hp hpN, htriv p hp hpN, LinearMap.adjoint_one, one_mul]

/-- **Trivial-nebentypus real eigenvalues**: when `U_p = 1` for all primes `p ∤ N`, every
eigenvalue `μ` of any coprime `T_p` is real (`μ.im = 0`). -/
theorem eigenvalue_im_eq_zero_of_trivial (H : PeterssonHeckeSpace V k N)
    (htriv : ∀ p, p.Prime → ¬ p ∣ N → H.hecke.diamond p = 1)
    {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) {μ : ℂ} {v : V} (hv : v ≠ 0)
    (heig : H.hecke.op p v = μ • v) : μ.im = 0 :=
  isSymmetric_eigenvalue_im_eq_zero (H.isSymmetric_op_prime_of_trivial htriv hp hpN) hv heig

/-- **Joint coprime Hecke eigenspace** for an eigenvalue map `χ : CoprimePrime N → ℂ`. -/
@[expose] def heckeJointEigenspace (H : PeterssonHeckeSpace V k N)
    (χ : CoprimePrime N → ℂ) : Submodule ℂ V :=
  jointEigenspace (fun p : CoprimePrime N ↦ H.hecke.op p.1) χ

/-- Distinct coprime Hecke eigenspaces are pairwise orthogonal. -/
theorem orthogonalFamily_heckeJointEigenspace (H : PeterssonHeckeSpace V k N) :
    OrthogonalFamily ℂ (fun χ : CoprimePrime N → ℂ ↦ H.heckeJointEigenspace χ)
      (fun χ : CoprimePrime N → ℂ ↦ (H.heckeJointEigenspace χ).subtypeₗᵢ) :=
  orthogonalFamily_jointEigenspace fun p ↦ H.isStarNormal_op_prime p.2.1 p.2.2

/-- Pairwise orthogonality of simultaneous Hecke eigenvectors with distinct eigenvalue maps. -/
theorem inner_eq_zero_of_heckeJointEigenspace_ne (H : PeterssonHeckeSpace V k N)
    {χ₁ χ₂ : CoprimePrime N → ℂ} (hne : χ₁ ≠ χ₂) {u v : V}
    (hu : u ∈ H.heckeJointEigenspace χ₁) (hv : v ∈ H.heckeJointEigenspace χ₂) :
    ⟪u, v⟫_ℂ = 0 :=
  H.orthogonalFamily_heckeJointEigenspace hne ⟨u, hu⟩ ⟨v, hv⟩

/-- **Simultaneous Orthogonal Direct-Sum Decomposition** of `V` into joint coprime Hecke
eigenspaces. -/
theorem directSum_isInternal_heckeJointEigenspace (H : PeterssonHeckeSpace V k N)
    [DecidableEq (CoprimePrime N → ℂ)] :
    DirectSum.IsInternal H.heckeJointEigenspace :=
  directSum_isInternal_jointEigenspace (fun p ↦ H.isStarNormal_op_prime p.2.1 p.2.2)
    (fun p q ↦ H.commute_op p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2)

/-- **Simultaneous Orthonormal Hecke Eigenbasis Theorem**: `V` admits an orthonormal basis of
simultaneous eigenvectors for all coprime prime Hecke operators `T_p`. -/
theorem exists_orthonormalBasis_heckeEigenforms (H : PeterssonHeckeSpace V k N) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V)
      (ev : Fin (Module.finrank ℂ V) → CoprimePrime N → ℂ),
      ∀ (j : Fin (Module.finrank ℂ V)) (p : CoprimePrime N),
        H.hecke.op p.1 (b j) = ev j p • b j :=
  exists_orthonormalBasis_jointEigenvectors (fun p ↦ H.isStarNormal_op_prime p.2.1 p.2.2)
    (fun p q ↦ H.commute_op p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2)

end PeterssonHeckeSpace

/-! ### 3. Atkin–Lehner Involutions and Orthogonal `±1` Splitting -/

/-- For an involution `W * W = 1`, unitarity is equivalent to self-adjointness (`W.IsSymmetric`).
-/
theorem involution_unitary_iff_isSymmetric {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {W : Module.End ℂ V} (hsq : W * W = 1) :
    W ∈ unitary (Module.End ℂ V) ↔ W.IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint, LinearMap.isSelfAdjoint_iff']
  constructor
  · intro hU
    calc W.adjoint = W.adjoint * (W * W) := by rw [hsq, mul_one]
      _ = (W.adjoint * W) * W := by rw [mul_assoc]
      _ = W := by rw [show W.adjoint * W = 1 from hU.1, one_mul]
  · intro hsym
    refine ⟨?_, ?_⟩ <;> rw [LinearMap.star_eq_adjoint, hsym, hsq]

/-- **Atkin–Lehner involution** on a finite-dimensional complex inner product space `V`: a unitary
(equivalently self-adjoint) linear involution `W^2 = 1`. -/
structure AtkinLehnerInvolution (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] where
  /-- Underlying linear operator `W : Module.End ℂ V`. -/
  toLinearMap : Module.End ℂ V
  /-- Involution law `W^2 = 1`. -/
  sq_eq_one : toLinearMap * toLinearMap = 1
  /-- Unitarity `W ∈ unitary (Module.End ℂ V)`. -/
  mem_unitary : toLinearMap ∈ unitary (Module.End ℂ V)

namespace AtkinLehnerInvolution

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- Every Atkin–Lehner involution is self-adjoint (`W.toLinearMap.IsSymmetric`). -/
theorem isSymmetric (W : AtkinLehnerInvolution V) : W.toLinearMap.IsSymmetric :=
  (involution_unitary_iff_isSymmetric W.sq_eq_one).mp W.mem_unitary

/-- Every Atkin–Lehner involution satisfies `W^* = W`. -/
@[simp] theorem adjoint_eq_self (W : AtkinLehnerInvolution V) :
    W.toLinearMap.adjoint = W.toLinearMap := W.isSymmetric.adjoint_eq

/-- Every Atkin–Lehner involution is normal. -/
theorem isStarNormal (W : AtkinLehnerInvolution V) : IsStarNormal W.toLinearMap :=
  ⟨by rw [LinearMap.star_eq_adjoint, W.adjoint_eq_self]⟩

/-- The `+1` Atkin–Lehner eigenspace `V_+ = ker(W - 1)`. -/
@[expose] def plusSpace (W : AtkinLehnerInvolution V) : Submodule ℂ V :=
  Module.End.eigenspace W.toLinearMap 1

/-- The `-1` Atkin–Lehner eigenspace `V_- = ker(W + 1)`. -/
@[expose] def minusSpace (W : AtkinLehnerInvolution V) : Submodule ℂ V :=
  Module.End.eigenspace W.toLinearMap (-1)

/-- Orthogonal projection `P_+ = (1 + W) / 2` onto `plusSpace W`. -/
@[expose] def projPlus (W : AtkinLehnerInvolution V) : Module.End ℂ V :=
  ((2 : ℂ)⁻¹) • (1 + W.toLinearMap)

/-- Orthogonal projection `P_- = (1 - W) / 2` onto `minusSpace W`. -/
@[expose] def projMinus (W : AtkinLehnerInvolution V) : Module.End ℂ V :=
  ((2 : ℂ)⁻¹) • (1 - W.toLinearMap)

/-- Completeness of projections: `P_+ + P_- = 1`. -/
@[simp] theorem projPlus_add_projMinus (W : AtkinLehnerInvolution V) :
    W.projPlus + W.projMinus = 1 := by
  have hhalf : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 := by norm_num
  rw [projPlus, projMinus, smul_add, smul_sub]
  calc (2 : ℂ)⁻¹ • (1 : Module.End ℂ V) + (2 : ℂ)⁻¹ • W.toLinearMap +
        ((2 : ℂ)⁻¹ • (1 : Module.End ℂ V) - (2 : ℂ)⁻¹ • W.toLinearMap)
      = ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) • (1 : Module.End ℂ V) := by rw [add_smul]; abel
    _ = 1 := by rw [hhalf, one_smul]

/-- Orthogonality of projections: `P_+ * P_- = 0`. -/
@[simp] theorem projPlus_mul_projMinus (W : AtkinLehnerInvolution V) :
    W.projPlus * W.projMinus = 0 := by
  rw [projPlus, projMinus, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, mul_sub, one_mul,
    mul_one, W.sq_eq_one]
  ext v; simp

/-- Idempotence and self-adjointness (`IsStarProjection`) of `projPlus W` and `projMinus W`. -/
theorem isStarProjection_projPlus_minus (W : AtkinLehnerInvolution V) :
    IsStarProjection W.projPlus ∧ IsStarProjection W.projMinus := by
  have hc : (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * 2 = (2 : ℂ)⁻¹ := by norm_num
  have h2conj : starRingEnd ℂ (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by rw [map_inv₀, map_ofNat]
  have h1 : W.projPlus * W.projPlus = W.projPlus := by
    rw [projPlus, smul_mul_assoc, mul_smul_comm, smul_smul]
    simp only [add_mul, mul_add, one_mul, mul_one, W.sq_eq_one]
    have hsum : (1 : Module.End ℂ V) + W.toLinearMap + (W.toLinearMap + 1) =
        (2 : ℂ) • (1 + W.toLinearMap) := by rw [two_smul]; abel
    rw [hsum, smul_smul, hc]
  have h2 : W.projMinus * W.projMinus = W.projMinus := by
    rw [projMinus, smul_mul_assoc, mul_smul_comm, smul_smul]
    simp only [sub_mul, mul_sub, one_mul, mul_one, W.sq_eq_one]
    have hsum : (1 : Module.End ℂ V) - W.toLinearMap - (W.toLinearMap - 1) =
        (2 : ℂ) • (1 - W.toLinearMap) := by rw [two_smul]; abel
    rw [hsum, smul_smul, hc]
  have hs1 : IsSelfAdjoint W.projPlus := by
    rw [LinearMap.isSelfAdjoint_iff', projPlus, map_smulₛₗ, map_add, LinearMap.adjoint_one,
      W.adjoint_eq_self, h2conj]
  have hs2 : IsSelfAdjoint W.projMinus := by
    rw [LinearMap.isSelfAdjoint_iff', projMinus, map_smulₛₗ, map_sub, LinearMap.adjoint_one,
      W.adjoint_eq_self, h2conj]
  exact ⟨⟨h1, hs1⟩, ⟨h2, hs2⟩⟩

/-- `projPlus W` maps every vector into `plusSpace W`, and `projMinus W` maps into `minusSpace W`.
-/
theorem projPlus_minus_mem (W : AtkinLehnerInvolution V) (v : V) :
    W.projPlus v ∈ W.plusSpace ∧ W.projMinus v ∈ W.minusSpace := by
  have hsqv : W.toLinearMap (W.toLinearMap v) = v := by
    rw [← mul_apply_eq_comp, W.sq_eq_one, one_apply_eq_self]
  constructor
  · rw [plusSpace, Module.End.mem_eigenspace_iff, one_smul, projPlus, LinearMap.smul_apply,
      LinearMap.add_apply, one_apply_eq_self, map_smul, map_add, hsqv, add_comm]
  · rw [minusSpace, Module.End.mem_eigenspace_iff, neg_one_smul, projMinus, LinearMap.smul_apply,
      LinearMap.sub_apply, one_apply_eq_self, map_smul, map_sub, hsqv, ← smul_neg, neg_sub]

/-- **Orthogonality of `plusSpace W` and `minusSpace W`**: `V_+ ⟂ V_-`. -/
theorem plusSpace_ortho_minusSpace (W : AtkinLehnerInvolution V) {u v : V}
    (hu : u ∈ W.plusSpace) (hv : v ∈ W.minusSpace) : ⟪u, v⟫_ℂ = 0 :=
  inner_eq_zero_of_isStarNormal_ne W.isStarNormal (by norm_num : (1 : ℂ) ≠ -1) hu hv

/-- **Exact orthogonal complement identification**: `(plusSpace W)ᗮ = minusSpace W`. -/
@[simp] theorem orthogonal_plusSpace_eq_minusSpace (W : AtkinLehnerInvolution V) :
    W.plusSpaceᗮ = W.minusSpace := by
  ext v
  constructor
  · intro hv
    have hv_eq : v = W.projPlus v + W.projMinus v := by
      simpa only [LinearMap.add_apply, one_apply_eq_self] using
        (congrArg (fun f : Module.End ℂ V ↦ f v) W.projPlus_add_projMinus).symm
    have h0 : ⟪W.projPlus v, W.projPlus v⟫_ℂ = 0 := by
      have h1 : ⟪W.projPlus v, W.projPlus v + W.projMinus v⟫_ℂ = 0 := by
        rw [← hv_eq]
        exact Submodule.inner_right_of_mem_orthogonal (W.projPlus_minus_mem v).1 hv
      rw [inner_add_right, W.plusSpace_ortho_minusSpace (W.projPlus_minus_mem v).1
        (W.projPlus_minus_mem v).2, add_zero] at h1
      exact h1
    rw [hv_eq, inner_self_eq_zero.mp h0, zero_add]
    exact (W.projPlus_minus_mem v).2
  · intro hv
    rw [Submodule.mem_orthogonal]
    exact fun _ hu ↦ W.plusSpace_ortho_minusSpace hu hv

/-- **Orthogonal direct-sum splitting** `IsCompl W.plusSpace W.minusSpace` and dimension law
`finrank V_+ + finrank V_- = finrank V`. -/
theorem isCompl_and_finrank_plus_minus (W : AtkinLehnerInvolution V) :
    IsCompl W.plusSpace W.minusSpace ∧
      Module.finrank ℂ W.plusSpace + Module.finrank ℂ W.minusSpace = Module.finrank ℂ V := by
  rw [← W.orthogonal_plusSpace_eq_minusSpace]
  exact ⟨W.plusSpace.isCompl_orthogonal, W.plusSpace.finrank_add_finrank_orthogonal⟩

/-- If `W` commutes with all coprime prime Hecke operators `T_p`, then `W` preserves every joint
coprime Hecke eigenspace and splits it orthogonally into `±1` eigenspaces. -/
theorem split_heckeJointEigenspace {k : ℕ+} {N : ℕ} (W : AtkinLehnerInvolution V)
    (H : PeterssonHeckeSpace V k N)
    (hcomm : ∀ p, p.Prime → ¬ p ∣ N → Commute W.toLinearMap (H.hecke.op p))
    (χ : CoprimePrime N → ℂ) :
    (∀ v ∈ H.heckeJointEigenspace χ, W.toLinearMap v ∈ H.heckeJointEigenspace χ) ∧
    (H.heckeJointEigenspace χ ⊓ W.plusSpace) ⊔ (H.heckeJointEigenspace χ ⊓ W.minusSpace) =
      H.heckeJointEigenspace χ := by
  have hmaps : ∀ v ∈ H.heckeJointEigenspace χ, W.toLinearMap v ∈ H.heckeJointEigenspace χ := by
    intro v hv
    rw [PeterssonHeckeSpace.heckeJointEigenspace, mem_jointEigenspace_iff] at hv ⊢
    intro p
    have hc := congrArg (fun f : Module.End ℂ V ↦ f v) (hcomm p.1 p.2.1 p.2.2).symm.eq
    rw [mul_apply_eq_comp, mul_apply_eq_comp] at hc
    rw [hc, hv p, map_smul]
  refine ⟨hmaps, le_antisymm (sup_le inf_le_left inf_le_left) ?_⟩
  intro v hv
  have hv_eq : v = W.projPlus v + W.projMinus v := by
    simpa only [LinearMap.add_apply, one_apply_eq_self] using
      (congrArg (fun f : Module.End ℂ V ↦ f v) W.projPlus_add_projMinus).symm
  have hp_mem : W.projPlus v ∈ H.heckeJointEigenspace χ := by
    rw [projPlus, LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ hv (hmaps v hv))
  have hm_mem : W.projMinus v ∈ H.heckeJointEigenspace χ := by
    rw [projMinus, LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hv (hmaps v hv))
  rw [hv_eq]
  exact Submodule.add_mem_sup ⟨hp_mem, (W.projPlus_minus_mem v).1⟩
    ⟨hm_mem, (W.projPlus_minus_mem v).2⟩

/-- **Simultaneous Hecke and Atkin–Lehner Orthonormal Eigenbasis**: if `W` commutes with all
coprime `T_p`, then `V` admits an orthonormal basis of joint eigenforms for all coprime `T_p` AND
`W`, with every `W`-eigenvalue in `{1, -1}`. -/
theorem exists_orthonormalBasis_hecke_and_involution {k : ℕ+} {N : ℕ} (W : AtkinLehnerInvolution V)
    (H : PeterssonHeckeSpace V k N)
    (hcomm : ∀ p, p.Prime → ¬ p ∣ N → Commute W.toLinearMap (H.hecke.op p)) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V)
      (ev : Fin (Module.finrank ℂ V) → CoprimePrime N → ℂ)
      (sgn : Fin (Module.finrank ℂ V) → ℂ),
      (∀ j, sgn j = 1 ∨ sgn j = -1) ∧
      (∀ j p, H.hecke.op p.1 (b j) = ev j p • b j) ∧
      (∀ j, W.toLinearMap (b j) = sgn j • b j) := by
  let fam : Option (CoprimePrime N) → Module.End ℂ V :=
    Option.elim' W.toLinearMap (fun p ↦ H.hecke.op p.1)
  have hnorm : ∀ i, IsStarNormal (fam i) := fun i ↦ by
    cases i with
    | none => exact W.isStarNormal
    | some p => exact H.isStarNormal_op_prime p.2.1 p.2.2
  have hfc : ∀ i j, Commute (fam i) (fam j) := fun i j ↦ by
    cases i with
    | none =>
      cases j with
      | none => exact Commute.refl _
      | some q => exact hcomm q.1 q.2.1 q.2.2
    | some p =>
      cases j with
      | none => exact (hcomm p.1 p.2.1 p.2.2).symm
      | some q => exact H.commute_op p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2
  obtain ⟨b, ev, hev⟩ := exists_orthonormalBasis_jointEigenvectors hnorm hfc
  refine ⟨b, fun j p ↦ ev j (some p), fun j ↦ ev j none, fun j ↦ ?_,
    fun j p ↦ hev j (some p), fun j ↦ hev j none⟩
  have hW : W.toLinearMap (b j) = ev j none • b j := hev j none
  have hW2 : W.toLinearMap (W.toLinearMap (b j)) = b j := by
    rw [← mul_apply_eq_comp, W.sq_eq_one, one_apply_eq_self]
  rw [hW, map_smul, hW, smul_smul] at hW2
  have h1 : (ev j none * ev j none) = 1 :=
    smul_left_injective ℂ (b.toBasis.ne_zero j) (by simpa using hW2)
  rcases mul_eq_zero.mp (show (ev j none - 1) * (ev j none + 1) = 0 by linear_combination h1) with
    h | h
  · left; exact sub_eq_zero.mp h
  · right; exact eq_neg_of_add_eq_zero_left h

/-- **General Nebentypus Fricke Twist**: if `W T W = T^*` for an Atkin–Lehner involution `W` and
normal operator `T`, then `W` maps `eigenspace T μ` into `eigenspace T (star μ)`. -/
theorem mapsTo_eigenspace_conj_of_fricke_twist (W : AtkinLehnerInvolution V)
    {T : Module.End ℂ V} (hT : IsStarNormal T)
    (htwist : W.toLinearMap * T * W.toLinearMap = T.adjoint) {μ : ℂ} {v : V}
    (hv : v ∈ Module.End.eigenspace T μ) :
    W.toLinearMap v ∈ Module.End.eigenspace T (star μ) := by
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  have hTa : T.adjoint v = star μ • v := (isStarNormal_apply_eq_smul_iff_adjoint hT μ v).mp hv
  have h1 := congrArg (fun f : Module.End ℂ V ↦ f v) (congrArg (fun f ↦ W.toLinearMap * f) htwist)
  rw [← mul_assoc, ← mul_assoc, W.sq_eq_one, one_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    hTa, map_smul] at h1
  exact h1

end AtkinLehnerInvolution

/-! ### 4. Oldspace–Newspace Orthogonal Complement and Multiplicity-One Separation -/

section OldNewAndMultiplicityOne

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-- **Newspace** associated to an oldspace `V_old ≤ V`: the Petersson orthogonal complement
`V_oldᗮ`. -/
@[expose] def newspace (V_old : Submodule ℂ V) : Submodule ℂ V := V_oldᗮ

/-- **Orthogonal Old–New Decomposition** `V = V_old ⊕⊥ V_new` and dimension identity. -/
theorem isCompl_and_finrank_old_newspace (V_old : Submodule ℂ V) :
    IsCompl V_old (newspace V_old) ∧
      (∀ u ∈ V_old, ∀ v ∈ newspace V_old, ⟪u, v⟫_ℂ = 0) ∧
      Module.finrank ℂ V_old + Module.finrank ℂ (newspace V_old) = Module.finrank ℂ V :=
  ⟨V_old.isCompl_orthogonal, fun _ hu _ hv ↦ Submodule.inner_right_of_mem_orthogonal hu hv,
    V_old.finrank_add_finrank_orthogonal⟩

/-- **Hecke Stability of the Newspace**: if `V_old` is stable under all coprime prime Hecke
operators `T_p`, then `V_old` is also `T_p^*`-stable and `newspace V_old = V_oldᗮ` is stable under
ALL coprime `T_p` and `T_p^*`. -/
theorem newspace_stable_coprime_prime {k : ℕ+} {N : ℕ} (H : PeterssonHeckeSpace V k N)
    {V_old : Submodule ℂ V}
    (hstab : ∀ p, p.Prime → ¬ p ∣ N → ∀ v ∈ V_old, H.hecke.op p v ∈ V_old) :
    (∀ p, p.Prime → ¬ p ∣ N → ∀ v ∈ V_old, (H.hecke.op p).adjoint v ∈ V_old) ∧
    (∀ p, p.Prime → ¬ p ∣ N → ∀ v ∈ newspace V_old, H.hecke.op p v ∈ newspace V_old) ∧
    (∀ p, p.Prime → ¬ p ∣ N → ∀ v ∈ newspace V_old,
      (H.hecke.op p).adjoint v ∈ newspace V_old) := by
  refine ⟨fun p hp hpN ↦ ?_, fun p hp hpN ↦ ?_, fun p hp hpN ↦ ?_⟩
  · exact (mapsTo_adjoint_and_orthogonal_of_isStarNormal
      (H.isStarNormal_op_prime hp hpN) (hstab p hp hpN)).1
  · exact (mapsTo_adjoint_and_orthogonal_of_isStarNormal
      (H.isStarNormal_op_prime hp hpN) (hstab p hp hpN)).2.1
  · exact (mapsTo_adjoint_and_orthogonal_of_isStarNormal
      (H.isStarNormal_op_prime hp hpN) (hstab p hp hpN)).2.2

/-- **Atkin–Lehner stability of `newspace V_old`**: if `W` preserves `V_old`, then `W` preserves
`newspace V_old`. -/
theorem newspace_stable_atkinLehner (W : AtkinLehnerInvolution V) {V_old : Submodule ℂ V}
    (hW : ∀ v ∈ V_old, W.toLinearMap v ∈ V_old) :
    ∀ v ∈ newspace V_old, W.toLinearMap v ∈ newspace V_old :=
  (mapsTo_adjoint_and_orthogonal_of_isStarNormal W.isStarNormal hW).2.1

/-- **Newspace Orthonormal Hecke Eigenbasis Theorem**: for any `T_p`-stable oldspace `V_old`,
`newspace V_old` admits an orthonormal basis of simultaneous coprime Hecke eigenforms. -/
theorem exists_orthonormalBasis_newspace_heckeEigenforms {k : ℕ+} {N : ℕ}
    (H : PeterssonHeckeSpace V k N) {V_old : Submodule ℂ V}
    (hstab : ∀ p, p.Prime → ¬ p ∣ N → ∀ v ∈ V_old, H.hecke.op p v ∈ V_old) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ (newspace V_old))) ℂ (newspace V_old))
      (ev : Fin (Module.finrank ℂ (newspace V_old)) → CoprimePrime N → ℂ),
      ∀ j (p : CoprimePrime N), H.hecke.op p.1 (b j : V) = ev j p • (b j : V) := by
  have hnew := (newspace_stable_coprime_prime H hstab).2.1
  have hnew_adj := (newspace_stable_coprime_prime H hstab).2.2
  let Rop : CoprimePrime N → Module.End ℂ (newspace V_old) := fun p ↦
    (H.hecke.op p.1).restrict (fun v hv ↦ hnew p.1 p.2.1 p.2.2 v hv)
  have hRadj : ∀ p : CoprimePrime N, (Rop p).adjoint =
      (H.hecke.op p.1).adjoint.restrict (fun v hv ↦ hnew_adj p.1 p.2.1 p.2.2 v hv) := by
    intro p
    symm
    rw [LinearMap.eq_adjoint_iff]
    intro x y
    exact LinearMap.adjoint_inner_left (H.hecke.op p.1) (y : V) (x : V)
  have hRnorm : ∀ p : CoprimePrime N, IsStarNormal (Rop p) := fun p ↦ by
    refine ⟨?_⟩
    rw [Commute, SemiconjBy, LinearMap.star_eq_adjoint, hRadj p]
    ext ⟨v, hv⟩
    exact congrArg (fun f : Module.End ℂ V ↦ f v)
      (H.isStarNormal_op_prime p.2.1 p.2.2).star_comm_self.eq
  have hRcomm : ∀ p q : CoprimePrime N, Commute (Rop p) (Rop q) := fun p q ↦ by
    rw [Commute, SemiconjBy]
    ext ⟨v, hv⟩
    exact congrArg (fun f : Module.End ℂ V ↦ f v)
      (H.commute_op p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2).eq
  obtain ⟨b, ev, hev⟩ := exists_orthonormalBasis_jointEigenvectors hRnorm hRcomm
  refine ⟨b, ev, fun j p ↦ ?_⟩
  exact congrArg Subtype.val (hev j p)

/-- In a subspace `E ≤ V` with `Module.finrank ℂ E ≤ 1`, any vector is a scalar multiple of any
nonzero vector in `E`. -/
theorem eq_smul_of_finrank_le_one {E : Submodule ℂ V} (hdim : Module.finrank ℂ E ≤ 1)
    {u v : V} (hu : u ∈ E) (hu0 : u ≠ 0) (hv : v ∈ E) : ∃ c : ℂ, v = c • u := by
  have hspan : Submodule.span ℂ ({⟨u, hu⟩} : Set E) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have hpos : 0 < Module.finrank ℂ (Submodule.span ℂ ({⟨u, hu⟩} : Set E)) := by
      rw [finrank_span_singleton (show (⟨u, hu⟩ : E) ≠ 0 from fun h ↦ hu0 (congrArg Subtype.val h))]
      exact Nat.one_pos
    have hle : Module.finrank ℂ (Submodule.span ℂ ({⟨u, hu⟩} : Set E)) ≤ Module.finrank ℂ E :=
      Submodule.finrank_le _
    omega
  have hmem : (⟨v, hv⟩ : E) ∈ Submodule.span ℂ ({⟨u, hu⟩} : Set E) := by
    rw [hspan]; exact Submodule.mem_top
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- **Multiplicity-One Scalar Action**: if a joint coprime Hecke eigenspace has dimension `≤ 1`
and `S : Module.End ℂ V` commutes with all coprime `T_p`, then every vector in that eigenspace is
an eigenvector of `S`. -/
theorem commuting_op_acts_as_scalar_on_mult_one {k : ℕ+} {N : ℕ} (H : PeterssonHeckeSpace V k N)
    {χ : CoprimePrime N → ℂ} (hmult : Module.finrank ℂ (H.heckeJointEigenspace χ) ≤ 1)
    {S : Module.End ℂ V} (hS : ∀ p, p.Prime → ¬ p ∣ N → Commute S (H.hecke.op p))
    {v : V} (hv : v ∈ H.heckeJointEigenspace χ) : ∃ c : ℂ, S v = c • v := by
  by_cases hv0 : v = 0
  · subst hv0; exact ⟨0, by simp⟩
  · have hSv : S v ∈ H.heckeJointEigenspace χ := by
      rw [PeterssonHeckeSpace.heckeJointEigenspace, mem_jointEigenspace_iff] at hv ⊢
      intro p
      have hc := congrArg (fun f : Module.End ℂ V ↦ f v) (hS p.1 p.2.1 p.2.2).symm.eq
      rw [mul_apply_eq_comp, mul_apply_eq_comp] at hc
      rw [hc, hv p, map_smul]
    exact eq_smul_of_finrank_le_one hmult hv hv0 hSv

/-- Under multiplicity one, any commuting Atkin–Lehner involution acts by `±1` on every vector in
the joint coprime Hecke eigenspace. -/
theorem atkinLehner_pm_one_on_mult_one {k : ℕ+} {N : ℕ} (H : PeterssonHeckeSpace V k N)
    (W : AtkinLehnerInvolution V) {χ : CoprimePrime N → ℂ}
    (hmult : Module.finrank ℂ (H.heckeJointEigenspace χ) ≤ 1)
    (hcomm : ∀ p, p.Prime → ¬ p ∣ N → Commute W.toLinearMap (H.hecke.op p))
    {v : V} (hv : v ∈ H.heckeJointEigenspace χ) :
    W.toLinearMap v = v ∨ W.toLinearMap v = -v := by
  by_cases hv0 : v = 0
  · subst hv0; left; simp
  · obtain ⟨c, hc⟩ := commuting_op_acts_as_scalar_on_mult_one H hmult hcomm hv
    have hsq : W.toLinearMap (W.toLinearMap v) = v := by
      rw [← mul_apply_eq_comp, W.sq_eq_one, one_apply_eq_self]
    rw [hc, map_smul, hc, smul_smul] at hsq
    have hc2 : c * c = 1 := smul_left_injective ℂ hv0 (by simpa using hsq)
    rcases mul_eq_zero.mp (show (c - 1) * (c + 1) = 0 by linear_combination hc2) with h | h
    · left; rw [hc, sub_eq_zero.mp h, one_smul]
    · right; rw [hc, eq_neg_of_add_eq_zero_left h, neg_one_smul]

/-- **Abstract Multiplicity-One Uniqueness and Orthogonality**: on a subspace `V_new ≤ V` satisfying
`dim(V_new ∩ E_χ) ≤ 1` for every coprime eigenvalue map `χ` (taken as an abstract spectral
hypothesis rather than proved from classical cusp-form arithmetic):
1. Any two normalized eigenforms (`φ f = 1`, `φ g = 1` for a linear normalization `φ : V →ₗ[ℂ] ℂ`)
   sharing the same coprime Hecke eigenvalues `χ` are EQUAL (`f = g`).
2. Any two eigenforms with distinct coprime Hecke eigenvalues `χ₁ ≠ χ₂` are ORTHOGONAL
   (`⟪f, g⟫_ℂ = 0`). -/
theorem newform_uniqueness_of_finrank_le_one {k : ℕ+} {N : ℕ} (H : PeterssonHeckeSpace V k N)
    {V_new : Submodule ℂ V}
    (hmult : ∀ χ : CoprimePrime N → ℂ, Module.finrank ℂ ↥(V_new ⊓ H.heckeJointEigenspace χ) ≤ 1)
    (φ : V →ₗ[ℂ] ℂ) :
    (∀ (χ : CoprimePrime N → ℂ) {f g : V},
      f ∈ V_new ⊓ H.heckeJointEigenspace χ → g ∈ V_new ⊓ H.heckeJointEigenspace χ →
      φ f = 1 → φ g = 1 → f = g) ∧
    (∀ {χ₁ χ₂ : CoprimePrime N → ℂ}, χ₁ ≠ χ₂ → ∀ {f g : V},
      f ∈ V_new ⊓ H.heckeJointEigenspace χ₁ → g ∈ V_new ⊓ H.heckeJointEigenspace χ₂ →
      ⟪f, g⟫_ℂ = 0) := by
  refine ⟨fun χ f g hf hg hφf hφg ↦ ?_, fun hne f g hf hg ↦
    H.inner_eq_zero_of_heckeJointEigenspace_ne hne hf.2 hg.2⟩
  have hf0 : f ≠ 0 := fun h ↦ by rw [h, map_zero] at hφf; norm_num at hφf
  obtain ⟨c, rfl⟩ := eq_smul_of_finrank_le_one (hmult χ) hf hf0 hg
  rw [map_smul, hφf, smul_eq_mul, mul_one] at hφg
  rw [hφg, one_smul]

end OldNewAndMultiplicityOne

/-! ### 5. Closed `0`-Binder Concrete Realizations and Sharp Counterexamples -/

section ConcreteSpectralModels

/-- Linear endomorphism on `EuclideanSpace ℂ (Fin n)` induced by an `n × n` complex matrix `M`. -/
@[expose] def matrixOp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Module.End ℂ (EuclideanSpace ℂ (Fin n)) where
  toFun v := WithLp.toLp 2 (fun i ↦ ∑ j, M i j * v j)
  map_add' u v := by ext i; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem matrixOp_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) : matrixOp M v i = ∑ j, M i j * v j := rfl

private theorem matrixOp_one {n : ℕ} : matrixOp (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  ext v i; simp [matrixOp_apply, Matrix.one_apply]

private theorem matrixOp_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) :
    matrixOp (M * N) = matrixOp M * matrixOp N := by
  ext v i
  simp only [mul_apply_eq_comp, matrixOp_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem matrixOp_adjoint {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (matrixOp M).adjoint = matrixOp M.conjTranspose := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro u v
  simp only [PiLp.inner_apply, matrixOp_apply, Matrix.conjTranspose_apply, Complex.star_def,
    RCLike.inner_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp; ring

private theorem matrixOp_isSymmetric_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (matrixOp M).IsSymmetric ↔ M.conjTranspose = M := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint, LinearMap.isSelfAdjoint_iff', matrixOp_adjoint]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  ext i j
  have hv := congrArg (fun f : Module.End ℂ (EuclideanSpace ℂ (Fin n)) ↦
    f (EuclideanSpace.single j (1 : ℂ)) i) h
  simpa [matrixOp_apply, PiLp.single_apply] using hv

private theorem matrixOp_injective {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℂ}
    (h : matrixOp M = matrixOp N) : M = N := by
  ext i j
  have hv := congrArg (fun f : Module.End ℂ (EuclideanSpace ℂ (Fin n)) ↦
    f (EuclideanSpace.single j (1 : ℂ)) i) h
  simpa [matrixOp_apply, PiLp.single_apply] using hv

/-- **Concrete Realization 1 (2D Complex Hecke Space with Nontrivial Unitary Nebentypus)**:
`U = diag(i, -i)` is unitary (`U ≠ 1`), `T = diag(1 + i, 1 - i)` is non-self-adjoint yet satisfies
Petersson adjointness `T^* = U^* T`, so `T` is normal with orthogonal eigenvectors `e_0 ⟂ e_1` and
satisfies the nebentypus eigenvalue law `ε * star λ = λ` on both eigenlines. -/
theorem nebentypus2D_petersson_realization :
    let U := matrixOp (!![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
    let T := matrixOp (!![1 + Complex.I, 0; 0, 1 - Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)
    U ∈ unitary (Module.End ℂ (EuclideanSpace ℂ (Fin 2))) ∧ U ≠ 1 ∧
      T.adjoint = U.adjoint * T ∧ ¬ T.IsSymmetric ∧ IsStarNormal T ∧
      ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
        EuclideanSpace.single (1 : Fin 2) (1 : ℂ)⟫_ℂ = 0 ∧
      T (EuclideanSpace.single 0 1) = (1 + Complex.I) • EuclideanSpace.single 0 1 ∧
      T (EuclideanSpace.single 1 1) = (1 - Complex.I) • EuclideanSpace.single 1 1 ∧
      Complex.I * star (1 + Complex.I) = 1 + Complex.I ∧
      (-Complex.I) * star (1 - Complex.I) = 1 - Complex.I := by
  intro U T
  have hU : U ∈ unitary (Module.End ℂ (EuclideanSpace ℂ (Fin 2))) := by
    constructor <;>
      · rw [LinearMap.star_eq_adjoint, matrixOp_adjoint, ← matrixOp_mul, ← matrixOp_one]
        congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hUne : U ≠ 1 := fun h ↦ by
    have h0 : Complex.I = 1 := by
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0)
        (matrixOp_injective (h.trans matrixOp_one.symm))
    have him := congrArg Complex.im h0
    simp at him
  have hadj : T.adjoint = U.adjoint * T := by
    rw [matrixOp_adjoint, matrixOp_adjoint, ← matrixOp_mul]
    congr 1; ext i j
    fin_cases i <;> fin_cases j <;> (apply Complex.ext <;> simp [Matrix.mul_apply])
  have hnsym : ¬ T.IsSymmetric := fun hs ↦ by
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0)
      ((matrixOp_isSymmetric_iff _).mp hs)
    simp [Complex.ext_iff] at h0
    norm_num at h0
  have he0 : T (EuclideanSpace.single 0 1) = (1 + Complex.I) • EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp [T, matrixOp_apply, PiLp.single_apply]
  have he1 : T (EuclideanSpace.single 1 1) = (1 - Complex.I) • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [T, matrixOp_apply, PiLp.single_apply]
  have hortho : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
      EuclideanSpace.single (1 : Fin 2) (1 : ℂ)⟫_ℂ = 0 := by
    simp [EuclideanSpace.inner_single_left]
  exact ⟨hU, hUne, hadj, hnsym, isStarNormal_of_adjoint_eq_unitary_mul hU hadj, hortho, he0, he1,
    by apply Complex.ext <;> simp, by apply Complex.ext <;> simp⟩

/-- **Concrete Realization 2 (2D Non-Diagonal Self-Adjoint Trivial Nebentypus Model)**:
`T = !![2, 1; 1, 2]` on `EuclideanSpace ℂ (Fin 2)` is self-adjoint and normal with real eigenvalues
`3` and `1` and orthogonal eigenvectors `(1, 1)` and `(1, -1)`. -/
theorem trivialNebentypus2D_selfAdjoint_realization :
    let T := matrixOp (!![(2 : ℂ), 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℂ)
    let v₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let v₂ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -1]
    T.IsSymmetric ∧ IsStarNormal T ∧ T v₁ = (3 : ℂ) • v₁ ∧ T v₂ = (1 : ℂ) • v₂ ∧
      ((3 : ℂ).im = 0 ∧ (1 : ℂ).im = 0) ∧ ⟪v₁, v₂⟫_ℂ = 0 := by
  intro T v₁ v₂
  have hsym : T.IsSymmetric := (matrixOp_isSymmetric_iff _).mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hnorm : IsStarNormal T := ⟨by rw [LinearMap.star_eq_adjoint, hsym.adjoint_eq]⟩
  have hv1 : T v₁ = (3 : ℂ) • v₁ := by
    ext i; fin_cases i <;> simp [T, v₁, matrixOp_apply] <;> norm_num
  have hv2 : T v₂ = (1 : ℂ) • v₂ := by
    ext i; fin_cases i <;> simp [T, v₂, matrixOp_apply] <;> norm_num
  have hortho : ⟪v₁, v₂⟫_ℂ = 0 :=
    inner_eq_zero_of_isStarNormal_ne hnorm (by norm_num : (3 : ℂ) ≠ 1)
      (Module.End.mem_eigenspace_iff.mpr hv1) (Module.End.mem_eigenspace_iff.mpr hv2)
  exact ⟨hsym, hnorm, hv1, hv2, ⟨by simp, by simp⟩, hortho⟩

/-- **Concrete Realization 3 (2D Atkin–Lehner `±1` Orthogonal Splitting)**:
the coordinate-swap involution `W = !![0, 1; 1, 0]` forms an `AtkinLehnerInvolution`, commutes with
`T = !![2, 1; 1, 2]`, and splits `EuclideanSpace ℂ (Fin 2)` orthogonally into 1-dimensional `+1`
and `-1` eigenspaces spanned by `(1, 1)` and `(1, -1)`. -/
theorem atkinLehner2D_splitting_realization :
    let Wop := matrixOp (!![(0 : ℂ), 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)
    let T := matrixOp (!![(2 : ℂ), 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℂ)
    ∃ W : AtkinLehnerInvolution (EuclideanSpace ℂ (Fin 2)),
      W.toLinearMap = Wop ∧ Commute W.toLinearMap T ∧
      IsCompl W.plusSpace W.minusSpace ∧
      (WithLp.toLp 2 ![(1 : ℂ), 1] ∈ W.plusSpace) ∧
      (WithLp.toLp 2 ![(1 : ℂ), -1] ∈ W.minusSpace) ∧
      Module.finrank ℂ W.plusSpace = 1 ∧ Module.finrank ℂ W.minusSpace = 1 := by
  intro Wop T
  have hsq : Wop * Wop = 1 := by
    rw [← matrixOp_mul, ← matrixOp_one]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hsym : Wop.IsSymmetric := (matrixOp_isSymmetric_iff _).mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  let W : AtkinLehnerInvolution (EuclideanSpace ℂ (Fin 2)) :=
    ⟨Wop, hsq, (involution_unitary_iff_isSymmetric hsq).mpr hsym⟩
  have hcomm : Commute W.toLinearMap T := by
    rw [Commute, SemiconjBy]; dsimp only [W]
    rw [← matrixOp_mul, ← matrixOp_mul]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hp : WithLp.toLp 2 ![(1 : ℂ), 1] ∈ W.plusSpace := by
    rw [AtkinLehnerInvolution.plusSpace, Module.End.mem_eigenspace_iff]
    ext i; fin_cases i <;> simp [W, Wop, matrixOp_apply]
  have hm : WithLp.toLp 2 ![(1 : ℂ), -1] ∈ W.minusSpace := by
    rw [AtkinLehnerInvolution.minusSpace, Module.End.mem_eigenspace_iff]
    ext i; fin_cases i <;> simp [W, Wop, matrixOp_apply]
  have hp0 : (WithLp.toLp 2 ![(1 : ℂ), 1] : EuclideanSpace ℂ (Fin 2)) ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h; simp at this
  have hm0 : (WithLp.toLp 2 ![(1 : ℂ), -1] : EuclideanSpace ℂ (Fin 2)) ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h; simp at this
  have hfp_pos : 0 < Module.finrank ℂ W.plusSpace :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨_, hp⟩, fun h ↦ hp0 (congrArg Subtype.val h)⟩
  have hfm_pos : 0 < Module.finrank ℂ W.minusSpace :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨_, hm⟩, fun h ↦ hm0 (congrArg Subtype.val h)⟩
  have hsum := W.isCompl_and_finrank_plus_minus.2
  rw [finrank_euclideanSpace_fin] at hsum
  exact ⟨W, rfl, hcomm, W.isCompl_and_finrank_plus_minus.1, hp, hm, by omega, by omega⟩

/-- **Concrete Realization 4 (3D Oldspace–Newspace Orthogonal Complement & Multiplicity-One
Stability)**: on `EuclideanSpace ℂ (Fin 3)` with `T = diag(2, 2, -1)` and `W = diag(1, -1, -1)`,
`V_old = span{e_0, e_1}` has dimension `2`, `V_new = newspace V_old` has dimension `1` (spanned by
`e_2`), both `V_old` and `V_new` are stable under `T` and `W`, `V_old ⟂ V_new`, and `W` acts by
scalar `-1` on `V_new`. -/
theorem oldNew3D_orthogonal_stability_realization :
    let T := matrixOp (!![(2 : ℂ), 0, 0; 0, 2, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℂ)
    let Wop := matrixOp (!![(1 : ℂ), 0, 0; 0, -1, 0; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℂ)
    let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
    let e₂ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
    let V_old : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := Submodule.span ℂ {e₀, e₁}
    IsStarNormal T ∧ (∀ v ∈ V_old, T v ∈ V_old) ∧
      (∀ v ∈ newspace V_old, T v ∈ newspace V_old) ∧
      (∀ v ∈ V_old, Wop v ∈ V_old) ∧ (∀ v ∈ newspace V_old, Wop v ∈ newspace V_old) ∧
      e₂ ∈ newspace V_old ∧ T e₂ = (-1 : ℂ) • e₂ ∧ Wop e₂ = (-1 : ℂ) • e₂ ∧
      Module.finrank ℂ V_old = 2 ∧ Module.finrank ℂ (newspace V_old) = 1 ∧
      IsCompl V_old (newspace V_old) := by
  intro T Wop e₀ e₁ e₂ V_old
  have hTnorm : IsStarNormal T := by
    have hs : T.IsSymmetric := (matrixOp_isSymmetric_iff _).mpr <| by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    exact ⟨by rw [LinearMap.star_eq_adjoint, hs.adjoint_eq]⟩
  have hWnorm : IsStarNormal Wop := by
    have hs : Wop.IsSymmetric := (matrixOp_isSymmetric_iff _).mpr <| by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    exact ⟨by rw [LinearMap.star_eq_adjoint, hs.adjoint_eq]⟩
  have hTe0 : T e₀ = (2 : ℂ) • e₀ := by ext i; fin_cases i <;> simp [T, e₀, matrixOp_apply]
  have hTe1 : T e₁ = (2 : ℂ) • e₁ := by ext i; fin_cases i <;> simp [T, e₁, matrixOp_apply]
  have hTe2 : T e₂ = (-1 : ℂ) • e₂ := by ext i; fin_cases i <;> simp [T, e₂, matrixOp_apply]
  have hWe0 : Wop e₀ = e₀ := by ext i; fin_cases i <;> simp [Wop, e₀, matrixOp_apply]
  have hWe1 : Wop e₁ = -e₁ := by ext i; fin_cases i <;> simp [Wop, e₁, matrixOp_apply]
  have hWe2 : Wop e₂ = (-1 : ℂ) • e₂ := by ext i; fin_cases i <;> simp [Wop, e₂, matrixOp_apply]
  have hTold : ∀ v ∈ V_old, T v ∈ V_old := fun v hv ↦ by
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hv
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · rw [hTe0]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
    · rw [Set.mem_singleton_iff.mp hx, hTe1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  have hWold : ∀ v ∈ V_old, Wop v ∈ V_old := fun v hv ↦ by
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun c x _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hx) hv
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · rw [hWe0]; exact Submodule.subset_span (Set.mem_insert _ _)
    · rw [Set.mem_singleton_iff.mp hx, hWe1]
      exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  have he2_new : e₂ ∈ newspace V_old := by
    rw [newspace, Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hu
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · simp [e₀, e₂, EuclideanSpace.inner_single_left]
    · rw [Set.mem_singleton_iff.mp hx]; simp [e₁, e₂, EuclideanSpace.inner_single_left]
  have hli : LinearIndependent ℂ ![e₀, e₁] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) hg
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 1) hg
    simp [Fin.sum_univ_two, e₀, e₁] at h0 h1
    fin_cases i <;> assumption
  have hset : ({e₀, e₁} : Set (EuclideanSpace ℂ (Fin 3))) = Set.range ![e₀, e₁] := by
    ext x; simp [or_comm]
  have hdim_old : Module.finrank ℂ V_old = 2 := by
    change Module.finrank ℂ (Submodule.span ℂ ({e₀, e₁} : Set _)) = 2
    rw [hset, finrank_span_eq_card hli]; simp
  have hsum := (isCompl_and_finrank_old_newspace V_old).2.2
  rw [hdim_old, finrank_euclideanSpace_fin] at hsum
  exact ⟨hTnorm, hTold, (mapsTo_adjoint_and_orthogonal_of_isStarNormal hTnorm hTold).2.1,
    hWold, (mapsTo_adjoint_and_orthogonal_of_isStarNormal hWnorm hWold).2.1,
    he2_new, hTe2, hWe2, hdim_old, by omega, (isCompl_and_finrank_old_newspace V_old).1⟩

/-- **Sharp Counterexample 1 (Non-Normal Jordan Block Breaks Orthogonal Diagonalizability)**:
`J = !![0, 1; 0, 0]` on `EuclideanSpace ℂ (Fin 2)` satisfies `J^2 = 0`, is NOT normal, has only
eigenvalue `0`, and `⨆ μ : ℂ, eigenspace J μ ≠ ⊤` (in fact `e₁ ∉ ⨆ μ, eigenspace J μ`). -/
theorem jordanBlock2D_counterexample :
    let J := matrixOp (!![(0 : ℂ), 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)
    ¬ IsStarNormal J ∧ J * J = 0 ∧
      (∀ μ : ℂ, μ ≠ 0 → Module.End.eigenspace J μ = ⊥) ∧
      (⨆ μ : ℂ, Module.End.eigenspace J μ) ≠ ⊤ := by
  intro J
  have hnn : ¬ IsStarNormal J := fun ⟨h⟩ ↦ by
    rw [Commute, SemiconjBy, LinearMap.star_eq_adjoint, matrixOp_adjoint, ← matrixOp_mul,
      ← matrixOp_mul] at h
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) (matrixOp_injective h)
    simp [Matrix.mul_apply] at h0
  have hsq : J * J = 0 := by
    ext v i; fin_cases i <;> simp [J, mul_apply_eq_comp, matrixOp_apply]
  have hbot : ∀ μ : ℂ, μ ≠ 0 → Module.End.eigenspace J μ = ⊥ := fun μ hμ ↦ by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    have h0 : v 1 = μ * v 0 := by
      simpa [J, matrixOp_apply] using congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hv
    have h1 : 0 = μ * v 1 := by
      simpa [J, matrixOp_apply] using congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) hv
    have hv1 : v 1 = 0 := (mul_eq_zero.mp h1.symm).resolve_left hμ
    rw [hv1] at h0
    have hv0 : v 0 = 0 := (mul_eq_zero.mp h0.symm).resolve_left hμ
    ext i; fin_cases i <;> assumption
  have hne : (⨆ μ : ℂ, Module.End.eigenspace J μ) ≠ ⊤ := fun htop ↦ by
    have hle : (⨆ μ : ℂ, Module.End.eigenspace J μ) ≤ Module.End.eigenspace J 0 :=
      iSup_le fun μ ↦ if hμ : μ = 0 then hμ ▸ le_rfl else (hbot μ hμ).symm ▸ bot_le
    have hmem : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∈ Module.End.eigenspace J 0 :=
      (htop ▸ hle) Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff, zero_smul] at hmem
    have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hmem
    simp [J, matrixOp_apply, PiLp.single_apply] at h0
  exact ⟨hnn, hsq, hbot, hne⟩

/-- **Sharp Counterexample 2 (Non-Unitary Diamond Operator Breaks Normality of `T_p`)**:
on `EuclideanSpace ℂ (Fin 2)`, `U = diag(2, 1/2)` is invertible with inverse `U⁻¹ = diag(1/2, 2)`
and NOT unitary (`U ∉ unitary`); `T = !![0, 2; 1, 0]` satisfies the Petersson adjointness equation
`T^* = U⁻¹ T` identically, YET `T` is NOT normal (`T^* T ≠ T T^*`). -/
theorem nonUnitaryDiamond2D_counterexample :
    let U := matrixOp (!![(2 : ℂ), 0; 0, (2 : ℂ)⁻¹] : Matrix (Fin 2) (Fin 2) ℂ)
    let Uinv := matrixOp (!![(2 : ℂ)⁻¹, 0; 0, (2 : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ)
    let T := matrixOp (!![(0 : ℂ), 2; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)
    U * Uinv = 1 ∧ Uinv * U = 1 ∧
      U ∉ unitary (Module.End ℂ (EuclideanSpace ℂ (Fin 2))) ∧
      T.adjoint = Uinv * T ∧ ¬ IsStarNormal T := by
  intro U Uinv T
  have h1 : U * Uinv = 1 := by
    rw [← matrixOp_mul, ← matrixOp_one]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have h2 : Uinv * U = 1 := by
    rw [← matrixOp_mul, ← matrixOp_one]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hnu : U ∉ unitary (Module.End ℂ (EuclideanSpace ℂ (Fin 2))) := fun hU ↦ by
    have h := hU.1
    rw [LinearMap.star_eq_adjoint, matrixOp_adjoint, ← matrixOp_mul, ← matrixOp_one] at h
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) (matrixOp_injective h)
    simp [Matrix.mul_apply, map_ofNat] at h0; norm_num at h0
  have hadj : T.adjoint = Uinv * T := by
    rw [matrixOp_adjoint, ← matrixOp_mul]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hnn : ¬ IsStarNormal T := fun ⟨h⟩ ↦ by
    rw [Commute, SemiconjBy, LinearMap.star_eq_adjoint, matrixOp_adjoint, ← matrixOp_mul,
      ← matrixOp_mul] at h
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) (matrixOp_injective h)
    simp [Matrix.mul_apply, map_ofNat] at h0; norm_num at h0
  exact ⟨h1, h2, hnu, hadj, hnn⟩

/-- **Sharp Counterexample 3 (Non-Commuting Normal/Self-Adjoint Operators Break Joint
Diagonalization)**: the Pauli operators `X = !![0, 1; 1, 0]` and `Z = !![1, 0; 0, -1]` are both
self-adjoint unitary involutions, YET `¬ Commute X Z` and EVERY joint eigenspace
`eigenspace X μ ⊓ eigenspace Z ν = ⊥`, so `⨆ χ, jointEigenspace ![X, Z] χ = ⊥ ≠ ⊤`. -/
theorem nonCommuting2D_jointDiag_counterexample :
    let X := matrixOp (!![(0 : ℂ), 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)
    let Z := matrixOp (!![(1 : ℂ), 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)
    X.IsSymmetric ∧ Z.IsSymmetric ∧ IsStarNormal X ∧ IsStarNormal Z ∧
      ¬ Commute X Z ∧
      (∀ μ ν : ℂ, Module.End.eigenspace X μ ⊓ Module.End.eigenspace Z ν = ⊥) ∧
      (⨆ χ : Fin 2 → ℂ, jointEigenspace ![X, Z] χ) ≠ ⊤ := by
  intro X Z
  have hXs : X.IsSymmetric := (matrixOp_isSymmetric_iff _).mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hZs : Z.IsSymmetric := (matrixOp_isSymmetric_iff _).mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hXn : IsStarNormal X := ⟨by rw [LinearMap.star_eq_adjoint, hXs.adjoint_eq]⟩
  have hZn : IsStarNormal Z := ⟨by rw [LinearMap.star_eq_adjoint, hZs.adjoint_eq]⟩
  have hnc : ¬ Commute X Z := fun h ↦ by
    have heq := h.eq
    rw [← matrixOp_mul, ← matrixOp_mul] at heq
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) (matrixOp_injective heq)
    simp [Matrix.mul_apply] at h0; norm_num at h0
  have hbot : ∀ μ ν : ℂ, Module.End.eigenspace X μ ⊓ Module.End.eigenspace Z ν = ⊥ := fun μ ν ↦ by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rcases Submodule.mem_inf.mp hv with ⟨hX, hZ⟩
    rw [Module.End.mem_eigenspace_iff] at hX hZ
    have hx0 : v 1 = μ * v 0 := by
      simpa [X, matrixOp_apply] using congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hX
    have hx1 : v 0 = μ * v 1 := by
      simpa [X, matrixOp_apply] using congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) hX
    have hz0 : v 0 = ν * v 0 := by
      simpa [Z, matrixOp_apply] using congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hZ
    have hz1 : -v 1 = ν * v 1 := by
      simpa [Z, matrixOp_apply] using congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) hZ
    by_cases h0 : v 0 = 0
    · rw [h0, mul_zero] at hx0
      ext i; fin_cases i <;> assumption
    · have hν : ν = 1 := mul_right_cancel₀ h0 (by linear_combination hz0.symm)
      rw [hν] at hz1
      have h1 : v 1 = 0 := by linear_combination -hz1 / 2
      rw [h1] at hx1
      have hμ0 : μ = 0 := (mul_eq_zero.mp (by rw [← hx0, h1])).resolve_right h0
      rw [hμ0, zero_mul] at hx1
      exact (h0 hx1).elim
  have hne : (⨆ χ : Fin 2 → ℂ, jointEigenspace ![X, Z] χ) ≠ ⊤ := fun h ↦ by
    have hsup : (⨆ χ : Fin 2 → ℂ, jointEigenspace ![X, Z] χ) = ⊥ := iSup_eq_bot.mpr fun χ ↦
      le_antisymm ((le_inf (iInf_le _ 0) (iInf_le _ 1)).trans (hbot (χ 0) (χ 1)).le) bot_le
    have hmem : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈ (⊥ : Submodule ℂ _) :=
      (hsup ▸ h) ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) hmem
    simp at h0
  exact ⟨hXs, hZs, hXn, hZn, hnc, hbot, hne⟩

end ConcreteSpectralModels

end PaperLib.NumberTheory.Automorphic.HeckeRingOperators
