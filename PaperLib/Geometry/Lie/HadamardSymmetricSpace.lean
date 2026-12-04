/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.MatrixLieGroup.Basic
public import PaperLib.Geometry.Riemannian.ComplexHadamard
public import PaperLib.Geometry.Riemannian.HadamardRayBoundary
public import PaperLib.Geometry.Riemannian.PiecewiseHolonomy
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.Analysis.Matrix.Cartan
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Cartan

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Symmetric Spaces Inside `ComplexHadamard n` for Self-Adjoint Algebraic Groups

This module develops the Riemannian symmetric space `P_G = G ∩ PD(n)` inside `ComplexHadamard n`
associated to a self-adjoint Zariski-closed subgroup `G ≤ GL n ℂ`: Vandermonde real-exponent
closure, the subgroup Cartan decomposition `G ≃ₜ K × 𝔭`, totally geodesic exponential and
logarithm closure, closed-form geodesic triangle holonomy in `K = G ⊓ U(n)`, asymptotic congruence
rays, and diagonal and block-diagonal examples. All proofs rely solely on standard Lean axioms.

## Main declarations

* `Matrix.IsSelfAdjointSubgroup`, `Matrix.IsZariskiClosedGL`, `Matrix.isZariskiClosedGL_of_poly`,
  `Matrix.isZariskiClosedGL_of_detInv`, `Matrix.IsZariskiClosedGL.isMatrixLieGroup`.
* `Matrix.expGL_smul_mem_of_isHermitian_of_isZariskiClosedGL`,
  `Matrix.expGL_smul_cfc_log_mem_of_isZariskiClosedGL`, `Matrix.rpow_mem_of_isZariskiClosedGL`.
* `Matrix.hadamardSymmetricMaxCompact`, `Matrix.isCompact_hadamardSymmetricMaxCompact`,
  `Matrix.hadamardSymmetricHermLieAlg`, `Matrix.conj_mem_hadamardSymmetricHermLieAlg`,
  `Matrix.cartanHomeomorph_mem_iff_of_isZariskiClosedGL`,
  `Matrix.hadamardSymmetricCartanHomeomorph`.
* `Matrix.HadamardSymmetricSet`, `Matrix.hadamardSymmetric_polar_decomposition`,
  `Matrix.riemannianExp_mem_hadamardSymmetricSet`,
  `Matrix.hadamardLog_mem_hadamardSymmetricHermLieAlg`, `Matrix.geodesic_mem_hadamardSymmetricSet`.
* `Matrix.triangleHolonomyUnit`, `Matrix.triangle_holonomy_complexHadamard_eq`,
  `Matrix.hadamardGeodesicParallelTransport_mem_hadamardSymmetric`,
  `Matrix.exists_unitary_rayAsymptotic_hermConj`,
  `Matrix.exists_unitary_rayAsymptotic_hermConj_conjTranspose`,
  `Matrix.exists_unitary_dist_hermConj_exp_le`.
* `Matrix.diagMatrixSubgroup`, `Matrix.blockDiagGLHom`, `Matrix.blockDiagSubgroup`,
  `Matrix.diagMatrixSubgroup_fin_two_witness`, `Matrix.blockDiagSubgroup_fin_two_witness`.

## Formalization notes

None.
-/

public section

noncomputable section

open Bundle Filter Manifold Matrix Set TauCeti TauCeti.Manifold TopologicalSpace
open PaperLib.Matrix
open scoped ComplexOrder ContDiff Matrix MatrixOrder Topology

namespace Matrix

/-! ### 1. Self-Adjoint and Zariski-Closed Subgroups of `GL n ℂ` -/

private def glEntryEval {n : Type*} [Fintype n] [DecidableEq n] (g : GL n ℂ) :
    Sum (n × n) (n × n) → ℂ :=
  Sum.elim (fun ij ↦ (g : Matrix n n ℂ) ij.1 ij.2)
    (fun ij ↦ ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) ij.1 ij.2)

private def detInvPoly (n : Type*) [Fintype n] [DecidableEq n] :
    MvPolynomial (Sum (n × n) (n × n)) ℂ :=
  ∑ σ : Equiv.Perm n,
    MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : n, MvPolynomial.X (Sum.inr (σ i, i))

private lemma algHom_comp_aeval {σ A : Type*} [CommRing A] [Algebra ℂ A]
    (φ : A →ₐ[ℂ] ℂ) (f : σ → A) (p : MvPolynomial σ ℂ) :
    φ (MvPolynomial.aeval f p) = MvPolynomial.eval (fun a ↦ φ (f a)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p a hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

section SelfAdjointAndZariski

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A subgroup `G ≤ GL n ℂ` is **self-adjoint** if `g ∈ G → star g ∈ G`. -/
def IsSelfAdjointSubgroup (G : Subgroup (GL n ℂ)) : Prop := ∀ g : GL n ℂ, g ∈ G → star g ∈ G

/-- Definitional unfolding of `Matrix.IsSelfAdjointSubgroup`. -/
theorem isSelfAdjointSubgroup_def (G : Subgroup (GL n ℂ)) :
    IsSelfAdjointSubgroup G ↔ ∀ g : GL n ℂ, g ∈ G → star g ∈ G := by rfl

/-- Characterization of self-adjoint subgroups in terms of conjugate-transpose matrices. -/
theorem isSelfAdjointSubgroup_iff_conjTranspose (G : Subgroup (GL n ℂ)) :
    IsSelfAdjointSubgroup G ↔
      ∀ g : GL n ℂ, g ∈ G → ∃ h ∈ G, (h : Matrix n n ℂ) = (g : Matrix n n ℂ)ᴴ := by
  rw [isSelfAdjointSubgroup_def]
  refine ⟨fun hG g hg ↦ ⟨star g, hG g hg, by rw [Units.coe_star, star_eq_conjTranspose]⟩, ?_⟩
  rintro hG g hg; obtain ⟨h, hh, hmat⟩ := hG g hg
  exact (Units.ext (by rw [hmat, Units.coe_star, star_eq_conjTranspose]) : h = star g) ▸ hh

/-- If `G` is self-adjoint and `g ∈ G`, then `star g ∈ G`. -/
theorem IsSelfAdjointSubgroup.star_mem {G : Subgroup (GL n ℂ)} (hG : IsSelfAdjointSubgroup G)
    {g : GL n ℂ} (hg : g ∈ G) : star g ∈ G := (isSelfAdjointSubgroup_def G).mp hG g hg

/-- If `G` is self-adjoint and `g ∈ G`, then `star g ∈ G` has matrix `gᴴ`. -/
theorem IsSelfAdjointSubgroup.conjTranspose_mem {G : Subgroup (GL n ℂ)}
    (hG : IsSelfAdjointSubgroup G) {g : GL n ℂ} (hg : g ∈ G) :
    ∃ h ∈ G, (h : Matrix n n ℂ) = (g : Matrix n n ℂ)ᴴ :=
  (isSelfAdjointSubgroup_iff_conjTranspose G).mp hG g hg

/-- The full general linear group `⊤ : Subgroup (GL n ℂ)` is self-adjoint. -/
theorem isSelfAdjointSubgroup_top : IsSelfAdjointSubgroup (⊤ : Subgroup (GL n ℂ)) :=
  (isSelfAdjointSubgroup_def _).mpr fun _ _ ↦ Subgroup.mem_top _

/-- The trivial subgroup `⊥ : Subgroup (GL n ℂ)` is self-adjoint. -/
theorem isSelfAdjointSubgroup_bot : IsSelfAdjointSubgroup (⊥ : Subgroup (GL n ℂ)) :=
  (isSelfAdjointSubgroup_def _).mpr fun g hg ↦ by
    rw [Subgroup.mem_bot] at hg ⊢; rw [hg, star_one]

/-- The intersection of two self-adjoint subgroups of `GL n ℂ` is self-adjoint. -/
theorem isSelfAdjointSubgroup_inf {G H : Subgroup (GL n ℂ)} (hG : IsSelfAdjointSubgroup G)
    (hH : IsSelfAdjointSubgroup H) : IsSelfAdjointSubgroup (G ⊓ H) :=
  (isSelfAdjointSubgroup_def _).mpr fun _ ⟨hgG, hgH⟩ ↦ ⟨hG.star_mem hgG, hH.star_mem hgH⟩

/-- The infimum of a family of self-adjoint subgroups of `GL n ℂ` is self-adjoint. -/
theorem isSelfAdjointSubgroup_sInf {S : Set (Subgroup (GL n ℂ))}
    (hS : ∀ G ∈ S, IsSelfAdjointSubgroup G) : IsSelfAdjointSubgroup (sInf S) :=
  (isSelfAdjointSubgroup_def _).mpr fun _ hg ↦
    Subgroup.mem_sInf.mpr fun G hG ↦ (hS G hG).star_mem (Subgroup.mem_sInf.mp hg G hG)

/-- The special linear subgroup `specialLinearMatrixSubgroup n ℂ` is self-adjoint. -/
theorem isSelfAdjointSubgroup_specialLinear :
    IsSelfAdjointSubgroup (specialLinearMatrixSubgroup n ℂ) :=
  (isSelfAdjointSubgroup_def _).mpr fun g hg ↦ by
    rw [mem_specialLinearMatrixSubgroup_iff] at hg ⊢
    rw [Units.coe_star, star_eq_conjTranspose, Matrix.det_conjTranspose, hg, star_one]

private lemma mul_star_eq_one_of_star_mul_eq_one (g : GL n ℂ)
    (h : star (g : Matrix n n ℂ) * g = 1) : (g : Matrix n n ℂ) * star (g : Matrix n n ℂ) = 1 := by
  have hinv : star (g : Matrix n n ℂ) = ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) := by
    rw [Matrix.coe_units_inv]; exact (Matrix.inv_eq_left_inv h).symm
  rw [hinv, ← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- The unitary subgroup `unitaryMatrixSubgroup n` is self-adjoint. -/
theorem isSelfAdjointSubgroup_unitary : IsSelfAdjointSubgroup (unitaryMatrixSubgroup n) :=
  (isSelfAdjointSubgroup_def _).mpr fun g hg ↦ by
    rw [mem_unitaryMatrixSubgroup_iff] at hg ⊢
    rw [Units.coe_star, star_star]; exact mul_star_eq_one_of_star_mul_eq_one g hg

/-- A subgroup `G ≤ GL n ℂ` is **Zariski-closed in `GL n ℂ`** if it is the common zero locus of
a family of complex polynomials in the entries of `g` and `g⁻¹`. -/
def IsZariskiClosedGL (G : Subgroup (GL n ℂ)) : Prop :=
  ∃ S : Set (MvPolynomial (Sum (n × n) (n × n)) ℂ),
    (G : Set (GL n ℂ)) = {g : GL n ℂ | ∀ p ∈ S, MvPolynomial.eval
      (Sum.elim (fun ij : n × n ↦ (g : Matrix n n ℂ) ij.1 ij.2)
        (fun ij : n × n ↦ ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) ij.1 ij.2)) p = 0}

/-- Definitional unfolding of `Matrix.IsZariskiClosedGL`. -/
theorem isZariskiClosedGL_def (G : Subgroup (GL n ℂ)) :
    IsZariskiClosedGL G ↔ ∃ S : Set (MvPolynomial (Sum (n × n) (n × n)) ℂ),
      (G : Set (GL n ℂ)) = {g : GL n ℂ | ∀ p ∈ S, MvPolynomial.eval
        (Sum.elim (fun ij : n × n ↦ (g : Matrix n n ℂ) ij.1 ij.2)
          (fun ij : n × n ↦ ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) ij.1 ij.2)) p = 0} := by rfl

/-- A subgroup cut out by polynomials in the entries of `g` alone is Zariski-closed in `GL n ℂ`. -/
theorem isZariskiClosedGL_of_poly {G : Subgroup (GL n ℂ)} (S : Set (MvPolynomial (n × n) ℂ))
    (hS : (G : Set (GL n ℂ)) = {g : GL n ℂ | ∀ p ∈ S,
      MvPolynomial.eval (fun ij : n × n ↦ (g : Matrix n n ℂ) ij.1 ij.2) p = 0}) :
    IsZariskiClosedGL G := by
  rw [isZariskiClosedGL_def]; refine ⟨MvPolynomial.rename Sum.inl '' S, ?_⟩; rw [hS]; ext g
  simp only [Set.mem_ofPred_eq, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, MvPolynomial.eval_rename]; rfl

private lemma eval_detInvPoly (g : GL n ℂ) :
    MvPolynomial.eval (glEntryEval g) (detInvPoly n) = (g : Matrix n n ℂ).det⁻¹ := by
  have hdet : (g : Matrix n n ℂ).det * ((g⁻¹ : GL n ℂ) : Matrix n n ℂ).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  rw [(eq_inv_of_mul_eq_one_right hdet).symm, Matrix.det_apply']
  simp only [detInvPoly, glEntryEval, map_sum, map_mul, map_prod, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Sum.elim_inr]

/-- A subgroup cut out by polynomials in the entries of `g` and `(det g)⁻¹` is Zariski-closed in
`GL n ℂ`. -/
theorem isZariskiClosedGL_of_detInv {G : Subgroup (GL n ℂ)}
    (S : Set (MvPolynomial (Option (n × n)) ℂ))
    (hS : (G : Set (GL n ℂ)) = {g : GL n ℂ | ∀ p ∈ S, MvPolynomial.eval (fun a ↦ Option.elim a
      (g : Matrix n n ℂ).det⁻¹ (fun ij : n × n ↦ (g : Matrix n n ℂ) ij.1 ij.2)) p = 0}) :
    IsZariskiClosedGL G := by
  let φ : MvPolynomial (Option (n × n)) ℂ →ₐ[ℂ] MvPolynomial (Sum (n × n) (n × n)) ℂ :=
    MvPolynomial.aeval (fun a ↦ Option.elim a (detInvPoly n) (fun ij ↦ MvPolynomial.X (Sum.inl ij)))
  rw [isZariskiClosedGL_def]; refine ⟨φ '' S, ?_⟩; rw [hS]; ext g
  simp only [Set.mem_ofPred_eq, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun p _ ↦ ?_
  have heval (q : MvPolynomial (Option (n × n)) ℂ) : MvPolynomial.eval (glEntryEval g) (φ q) =
      MvPolynomial.eval (fun a ↦ Option.elim a (g : Matrix n n ℂ).det⁻¹
        (fun ij : n × n ↦ (g : Matrix n n ℂ) ij.1 ij.2)) q := by
    induction q using MvPolynomial.induction_on with
    | C c => simp [φ]
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a u ha =>
      simp only [map_mul, ha, MvPolynomial.eval_X]; congr 1
      cases u with | none => simpa [φ] using eval_detInvPoly g | some ij => simp [φ, glEntryEval]
  rw [show (Sum.elim (fun ij : n × n ↦ (g : Matrix n n ℂ) ij.1 ij.2)
    (fun ij : n × n ↦ ((g⁻¹ : GL n ℂ) : Matrix n n ℂ) ij.1 ij.2)) = glEntryEval g from rfl, heval]

private lemma continuous_mvPolynomial_eval {σ : Type*} (p : MvPolynomial σ ℂ) :
    Continuous (fun x : σ → ℂ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using continuous_const
  | add _ _ hp hq =>
    have h := hp.add hq; rw [Pi.add_def] at h; simpa only [map_add] using h
  | mul_X _ a hp =>
    have h := hp.mul (continuous_apply a); rw [Pi.mul_def] at h
    simpa only [map_mul, MvPolynomial.eval_X] using h

private lemma continuous_glEntryEval (a : Sum (n × n) (n × n)) :
    Continuous (fun g : GL n ℂ ↦ glEntryEval g a) := by
  have hval : Continuous (fun g : GL n ℂ ↦ (g : Matrix n n ℂ)) := Units.continuous_val
  have hinv : Continuous (fun g : GL n ℂ ↦ ((g⁻¹ : GL n ℂ) : Matrix n n ℂ)) :=
    Units.continuous_val.comp continuous_inv
  cases a with
  | inl ij => exact (continuous_apply ij.2).comp ((continuous_apply ij.1).comp hval)
  | inr ij => exact (continuous_apply ij.2).comp ((continuous_apply ij.1).comp hinv)

/-- Every Zariski-closed subgroup of `GL n ℂ` is closed in the Euclidean topology on `GL n ℂ`. -/
theorem IsZariskiClosedGL.isClosed {G : Subgroup (GL n ℂ)} (hG : IsZariskiClosedGL G) :
    IsClosed (G : Set (GL n ℂ)) := by
  obtain ⟨S, hS⟩ := (isZariskiClosedGL_def G).mp hG
  rw [show (G : Set (GL n ℂ)) = ⋂ p ∈ S,
    (fun g : GL n ℂ ↦ MvPolynomial.eval (glEntryEval g) p) ⁻¹' {0} by
      rw [hS]; ext g; simp [glEntryEval]]
  exact isClosed_biInter fun p _ ↦ isClosed_singleton.preimage
    ((continuous_mvPolynomial_eval p).comp (continuous_pi continuous_glEntryEval))

/-- Every Zariski-closed subgroup of `GL n ℂ` is a matrix Lie group. -/
theorem IsZariskiClosedGL.isMatrixLieGroup {G : Subgroup (GL n ℂ)} (hG : IsZariskiClosedGL G) :
    IsMatrixLieGroup G := ⟨hG.isClosed⟩

/-- The full general linear group `⊤ : Subgroup (GL n ℂ)` is Zariski-closed in `GL n ℂ`. -/
theorem isZariskiClosedGL_top : IsZariskiClosedGL (⊤ : Subgroup (GL n ℂ)) :=
  isZariskiClosedGL_of_poly ∅ (by ext g; simp)

/-- The intersection of two Zariski-closed subgroups of `GL n ℂ` is Zariski-closed in `GL n ℂ`. -/
theorem isZariskiClosedGL_inf {G H : Subgroup (GL n ℂ)} (hG : IsZariskiClosedGL G)
    (hH : IsZariskiClosedGL H) : IsZariskiClosedGL (G ⊓ H) := by
  obtain ⟨S₁, hS₁⟩ := (isZariskiClosedGL_def G).mp hG
  obtain ⟨S₂, hS₂⟩ := (isZariskiClosedGL_def H).mp hH
  rw [isZariskiClosedGL_def]; refine ⟨S₁ ∪ S₂, ?_⟩; rw [Subgroup.coe_inf, hS₁, hS₂]; ext g
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
  exact ⟨fun ⟨h₁, h₂⟩ p hp ↦ hp.elim (h₁ p) (h₂ p),
    fun h ↦ ⟨fun p hp ↦ h p (.inl hp), fun p hp ↦ h p (.inr hp)⟩⟩

/-- The special linear subgroup `specialLinearMatrixSubgroup n ℂ` is Zariski-closed in `GL n ℂ`. -/
theorem isZariskiClosedGL_specialLinear :
    IsZariskiClosedGL (specialLinearMatrixSubgroup n ℂ) := by
  let detPoly : MvPolynomial (n × n) ℂ := ∑ σ : Equiv.Perm n,
    MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : n, MvPolynomial.X (σ i, i)
  refine isZariskiClosedGL_of_poly {detPoly - 1} ?_; ext g
  simp only [SetLike.mem_coe, mem_specialLinearMatrixSubgroup_iff, Set.mem_ofPred_eq,
    Set.mem_singleton_iff, forall_eq, map_sub, map_one, sub_eq_zero, detPoly]
  rw [Matrix.det_apply']
  simp only [map_sum, map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X]

end SelfAdjointAndZariski

/-! ### 2. Vandermonde Real-Exponent Closure and Subgroup Cartan Decomposition -/

section VandermondeClosure

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma expGL_nat_smul (X : Matrix n n ℂ) (m : ℕ) : expGL ((m : ℝ) • X) = (expGL X) ^ m := by
  induction m with
  | zero => simp
  | succ k ih => rw [Nat.cast_add, Nat.cast_one, expGL_add_smul, one_smul, ih, pow_succ]

private lemma exp_smul_isHermitian_spectral (X : Matrix n n ℂ) (hX : X.IsHermitian) (t : ℝ) :
    NormedSpace.exp (t • X) = (Unitary.toUnits hX.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun k ↦ (Real.exp (t * hX.eigenvalues k) : ℂ)) *
        (((Unitary.toUnits hX.eigenvectorUnitary)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
  let u := Unitary.toUnits hX.eigenvectorUnitary
  have hu_inv : ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = (u : Matrix n n ℂ)ᴴ := by
    rw [Matrix.coe_units_inv]; refine Matrix.inv_eq_left_inv (A := (u : Matrix n n ℂ)) ?_
    rw [← star_eq_conjTranspose, Unitary.val_toUnits_apply, Unitary.coe_star_mul_self]
  have hs := hX.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hs
  have hspec : X = (u : Matrix n n ℂ) * Matrix.diagonal (fun k ↦ (hX.eigenvalues k : ℂ)) *
      ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
    rw [hu_inv, ← star_eq_conjTranspose]
    simpa only [u, Unitary.val_toUnits_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
      using hs
  have hsmul : t • X = (u : Matrix n n ℂ) * Matrix.diagonal (fun k ↦
      ((t * hX.eigenvalues k : ℝ) : ℂ)) * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
    conv_lhs => rw [hspec, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
    exact congrArg (fun v ↦ (u : Matrix n n ℂ) * Matrix.diagonal v *
      ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) (funext fun k ↦ by simp [Complex.real_smul])
  rw [hsmul, Matrix.exp_units_conj, Matrix.exp_diagonal, Pi.exp_def]
  exact congrArg (fun v ↦ (u : Matrix n n ℂ) * Matrix.diagonal v *
    ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ))
    (funext fun k ↦ by rw [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp])

private def evalExpHom (t : ℝ) : AddMonoidAlgebra ℂ ℝ →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.liftNCAlgHom (AlgHom.id ℂ ℂ)
    { toFun := fun e ↦ (Real.exp (t * Multiplicative.toAdd e) : ℂ)
      map_one' := by simp
      map_mul' := fun e₁ e₂ ↦ by simp only [toAdd_mul, mul_add, Real.exp_add, Complex.ofReal_mul] }
    (fun _ _ ↦ Commute.all _ _)

private lemma evalExpHom_single (t e : ℝ) (c : ℂ) :
    evalExpHom t (AddMonoidAlgebra.single e c) = c * (Real.exp (t * e) : ℂ) := by simp [evalExpHom]

private lemma evalExpHom_eq_sum (t : ℝ) (F : AddMonoidAlgebra ℂ ℝ) :
    evalExpHom t F = F.coeff.sum (fun e c ↦ c * (Real.exp (t * e) : ℂ)) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, hf, hg, AddMonoidAlgebra.coeff_add]; rw [Finsupp.sum_add_index'] <;>
      simp [add_mul]
  | single e c =>
    rw [evalExpHom_single, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

/-- **Vandermonde real-exponent closure**: if `G ≤ GL n ℂ` is Zariski-closed, `X : Matrix n n ℂ`
is Hermitian, and `expGL X ∈ G`, then `expGL (t • X) ∈ G` for all `t : ℝ`. -/
theorem expGL_smul_mem_of_isHermitian_of_isZariskiClosedGL {G : Subgroup (GL n ℂ)}
    (hG : IsZariskiClosedGL G) {X : Matrix n n ℂ} (hX : X.IsHermitian) (hexp : expGL X ∈ G)
    (t : ℝ) : expGL (t • X) ∈ G := by
  obtain ⟨S, hS⟩ := (isZariskiClosedGL_def G).mp hG
  have hmem_iff (g : GL n ℂ) : g ∈ G ↔ ∀ p ∈ S, MvPolynomial.eval (glEntryEval g) p = 0 := by
    simpa only [SetLike.mem_coe, Set.mem_ofPred_eq, glEntryEval] using Set.ext_iff.mp hS g
  rw [hmem_iff]; intro p hp
  let u := Unitary.toUnits hX.eigenvectorUnitary; let μ := hX.eigenvalues
  let c (ij : n × n) (k : n) :=
    (u : Matrix n n ℂ) ij.1 k * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) k ij.2
  let posE (ij : n × n) := ∑ k : n, AddMonoidAlgebra.single (μ k) (c ij k)
  let negE (ij : n × n) := ∑ k : n, AddMonoidAlgebra.single (-μ k) (c ij k)
  have hpos (s : ℝ) (ij : n × n) :
      evalExpHom s (posE ij) = (expGL (s • X) : Matrix n n ℂ) ij.1 ij.2 := by
    rw [coe_expGL, exp_smul_isHermitian_spectral X hX s, Matrix.mul_assoc, Matrix.mul_apply]
    simp only [posE, c, u, μ, map_sum, evalExpHom_single, Matrix.diagonal_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hneg (s : ℝ) (ij : n × n) :
      evalExpHom s (negE ij) = (((expGL (s • X))⁻¹ : GL n ℂ) : Matrix n n ℂ) ij.1 ij.2 := by
    rw [← expGL_neg, ← neg_smul, coe_expGL, exp_smul_isHermitian_spectral X hX (-s),
      Matrix.mul_assoc, Matrix.mul_apply]
    simp only [negE, c, u, μ, map_sum, evalExpHom_single, Matrix.diagonal_mul, neg_mul,
      mul_comm s]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  let F : AddMonoidAlgebra ℂ ℝ := MvPolynomial.aeval (Sum.elim posE negE) p
  have hF_eval (s : ℝ) : evalExpHom s F = MvPolynomial.eval (glEntryEval (expGL (s • X))) p := by
    dsimp only [F]; rw [algHom_comp_aeval]
    exact congrArg (fun f ↦ MvPolynomial.eval f p)
      (funext fun a ↦ by rcases a with ij | ij <;> [exact hpos s ij; exact hneg s ij])
  have hF_zero : F = 0 := by
    let e := F.coeff.support.equivFin.symm
    have hv := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (Complex.ofReal_injective.comp (Real.exp_injective.comp
        (Subtype.val_injective.comp e.injective))) (fun k : Fin F.coeff.support.card ↦ by
        have hk0 : evalExpHom ((k : ℕ) : ℝ) F = 0 := by
          rw [hF_eval, expGL_nat_smul]; exact (hmem_iff _).mp (G.pow_mem hexp k) p hp
        have heval_sum : evalExpHom ((k : ℕ) : ℝ) F =
            ∑ x ∈ F.coeff.support, F.coeff x * (Real.exp x : ℂ) ^ (k : ℕ) := by
          rw [evalExpHom_eq_sum, Finsupp.sum]
          exact Finset.sum_congr rfl fun x _ ↦ by rw [Real.exp_nat_mul, Complex.ofReal_pow]
        rw [heval_sum, ← Finset.sum_coe_sort F.coeff.support] at hk0
        exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).trans hk0)
    apply AddMonoidAlgebra.coeff_injective; ext x
    by_cases hx : x ∈ F.coeff.support
    · obtain ⟨j, hj⟩ := e.surjective ⟨x, hx⟩
      have hjv : (e j : ℝ) = x := congrArg Subtype.val hj
      rw [← hjv]; simpa using congrFun hv j
    · exact Finsupp.notMem_support_iff.mp hx
  rw [← hF_eval t, hF_zero, map_zero]

/-- If `G ≤ GL n ℂ` is Zariski-closed and `g ∈ G` is positive definite, then
`expGL (s • cfc Real.log g) ∈ G` for all `s : ℝ`. -/
theorem expGL_smul_cfc_log_mem_of_isZariskiClosedGL {G : Subgroup (GL n ℂ)}
    (hG : IsZariskiClosedGL G) {g : GL n ℂ} (hg : g ∈ G) (hpd : (g : Matrix n n ℂ).PosDef)
    (s : ℝ) : expGL (s • cfc Real.log (g : Matrix n n ℂ)) ∈ G :=
  expGL_smul_mem_of_isHermitian_of_isZariskiClosedGL hG (cfc_predicate Real.log _)
    ((Units.ext (by rw [coe_expGL, hpd.exp_cfc_log]) :
      expGL (cfc Real.log (g : Matrix n n ℂ)) = g).symm ▸ hg) s

/-- If `G ≤ GL n ℂ` is Zariski-closed and `g ∈ G` is positive definite, then every real power
`(g : Matrix n n ℂ) ^ s` arises from an element of `G`. -/
theorem rpow_mem_of_isZariskiClosedGL {G : Subgroup (GL n ℂ)} (hG : IsZariskiClosedGL G)
    {g : GL n ℂ} (hg : g ∈ G) (hpd : (g : Matrix n n ℂ).PosDef) (s : ℝ) :
    ∃ h ∈ G, (h : Matrix n n ℂ) = (g : Matrix n n ℂ) ^ s :=
  ⟨expGL (s • cfc Real.log (g : Matrix n n ℂ)),
    expGL_smul_cfc_log_mem_of_isZariskiClosedGL hG hg hpd s,
    by rw [coe_expGL, hpd.rpow_eq_exp_smul_cfc_log s]⟩

end VandermondeClosure

section SubgroupCartan

private def hermValLinearMap (n : Type*) : HermMatrix n →ₗ[ℝ] Matrix n n ℂ where
  toFun := HermMatrix.val; map_add' _ _ := rfl; map_smul' _ _ := rfl

private def hermMatrixHomeomorphSelfAdjoint (n : Type*) [Fintype n] :
    HermMatrix n ≃ₜ selfAdjoint (Matrix n n ℂ) where
  toFun X := ⟨X.val, isHermitian_iff_isSelfAdjoint.mp X.isHerm⟩
  invFun x := ⟨x.val, isHermitian_iff_isSelfAdjoint.mpr x.prop⟩
  left_inv _ := HermMatrix.ext rfl; right_inv _ := Subtype.ext rfl
  continuous_toFun := Continuous.subtype_mk HermMatrix.continuous_val _
  continuous_invFun := by
    have heq : (fun x : selfAdjoint (Matrix n n ℂ) ↦
        (⟨x.val, isHermitian_iff_isSelfAdjoint.mpr x.prop⟩ : HermMatrix n)) =
        fun x ↦ HermMatrix.hermitianizeCLM (fun i j ↦ x.val i j) := by
      ext x i j; rw [HermMatrix.hermitianizeCLM_apply]
      exact (congrArg (fun M : Matrix n n ℂ ↦ M i j) (HermMatrix.val_hermitianize_of_isHermitian
        (isHermitian_iff_isSelfAdjoint.mpr x.prop))).symm
    rw [heq]
    exact HermMatrix.hermitianizeCLM.continuous.comp (continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The compact intersection subgroup `K = G ⊓ U(n)` inside `GL n ℂ`. -/
def hadamardSymmetricMaxCompact (G : Subgroup (GL n ℂ)) : Subgroup (GL n ℂ) :=
  G ⊓ unitaryMatrixSubgroup n

/-- Definitional unfolding of `Matrix.hadamardSymmetricMaxCompact`. -/
theorem hadamardSymmetricMaxCompact_def (G : Subgroup (GL n ℂ)) :
    hadamardSymmetricMaxCompact G = G ⊓ unitaryMatrixSubgroup n := by rfl

/-- Membership characterization for `Matrix.hadamardSymmetricMaxCompact`. -/
@[simp]
theorem mem_hadamardSymmetricMaxCompact_iff (G : Subgroup (GL n ℂ)) (g : GL n ℂ) :
    g ∈ hadamardSymmetricMaxCompact G ↔ g ∈ G ∧ g ∈ unitaryMatrixSubgroup n := by
  rw [hadamardSymmetricMaxCompact_def]; exact Subgroup.mem_inf

/-- If `G ≤ GL n ℂ` is a matrix Lie group, then `hadamardSymmetricMaxCompact G` is compact. -/
theorem isCompact_hadamardSymmetricMaxCompact (G : Subgroup (GL n ℂ)) [IsMatrixLieGroup G] :
    IsCompact (hadamardSymmetricMaxCompact G : Set (GL n ℂ)) := by
  rw [hadamardSymmetricMaxCompact_def, Subgroup.coe_inf]
  exact (isCompact_unitaryMatrixSubgroup n).inter_left IsMatrixLieGroup.isClosed

/-- If `G ≤ GL n ℂ` is Zariski-closed, then `hadamardSymmetricMaxCompact G` is compact. -/
theorem IsZariskiClosedGL.isCompact_hadamardSymmetricMaxCompact {G : Subgroup (GL n ℂ)}
    (hG : IsZariskiClosedGL G) : IsCompact (hadamardSymmetricMaxCompact G : Set (GL n ℂ)) :=
  have := hG.isMatrixLieGroup; Matrix.isCompact_hadamardSymmetricMaxCompact G

/-- If `G` is self-adjoint, then `hadamardSymmetricMaxCompact G` is self-adjoint. -/
theorem isSelfAdjointSubgroup_hadamardSymmetricMaxCompact {G : Subgroup (GL n ℂ)}
    (hG : IsSelfAdjointSubgroup G) : IsSelfAdjointSubgroup (hadamardSymmetricMaxCompact G) := by
  rw [hadamardSymmetricMaxCompact_def]
  exact isSelfAdjointSubgroup_inf hG isSelfAdjointSubgroup_unitary

/-- The Hermitian part `𝔭 = {X ∈ HermMatrix n | ∀ t : ℝ, exp(t X) ∈ G}` of the real Lie
algebra of a matrix Lie group `G ≤ GL n ℂ`. -/
def hadamardSymmetricHermLieAlg (G : Subgroup (GL n ℂ)) [IsMatrixLieGroup G] :
    Submodule ℝ (HermMatrix n) :=
  (matrixLieSubmodule G).comap (hermValLinearMap n)

/-- Definitional unfolding of `Matrix.hadamardSymmetricHermLieAlg`. -/
theorem hadamardSymmetricHermLieAlg_def (G : Subgroup (GL n ℂ)) [IsMatrixLieGroup G] :
    (hadamardSymmetricHermLieAlg G : Set (HermMatrix n)) =
      {X : HermMatrix n | ∀ t : ℝ, expGL (t • X.val) ∈ G} := by
  ext X; rw [SetLike.mem_coe, hadamardSymmetricHermLieAlg, Submodule.mem_comap,
    mem_matrixLieSubmodule_iff]; rfl

/-- Membership characterization for `Matrix.hadamardSymmetricHermLieAlg`. -/
@[simp]
theorem mem_hadamardSymmetricHermLieAlg_iff {G : Subgroup (GL n ℂ)} [IsMatrixLieGroup G]
    {X : HermMatrix n} : X ∈ hadamardSymmetricHermLieAlg G ↔ ∀ t : ℝ, expGL (t • X.val) ∈ G := by
  rw [← SetLike.mem_coe, hadamardSymmetricHermLieAlg_def]; rfl

/-- `X ∈ hadamardSymmetricHermLieAlg G` iff `X.val ∈ matrixLieSubmodule G`. -/
theorem mem_hadamardSymmetricHermLieAlg_iff_mem_matrixLieSubmodule {G : Subgroup (GL n ℂ)}
    [IsMatrixLieGroup G] {X : HermMatrix n} :
    X ∈ hadamardSymmetricHermLieAlg G ↔ X.val ∈ matrixLieSubmodule G := by
  rw [mem_hadamardSymmetricHermLieAlg_iff, mem_matrixLieSubmodule_iff]

/-- `hadamardSymmetricHermLieAlg G` is closed in `HermMatrix n`. -/
theorem isClosed_hadamardSymmetricHermLieAlg (G : Subgroup (GL n ℂ)) [IsMatrixLieGroup G] :
    IsClosed (hadamardSymmetricHermLieAlg G : Set (HermMatrix n)) := by
  rw [show (hadamardSymmetricHermLieAlg G : Set (HermMatrix n)) =
    ⋂ t : ℝ, (fun X : HermMatrix n ↦ expGL (t • X.val)) ⁻¹' (G : Set (GL n ℂ)) by
      rw [hadamardSymmetricHermLieAlg_def]; ext X; simp]
  exact isClosed_iInter fun t ↦ IsMatrixLieGroup.isClosed.preimage
    (continuous_expGL.comp ((continuous_const (y := t)).smul HermMatrix.continuous_val))

/-- Conjugating a Hermitian matrix `X` by `g : GL n ℂ` (`g * X * gᴴ`) is Hermitian. -/
theorem isHermitian_gl_conj {g : GL n ℂ} {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    ((g : Matrix n n ℂ) * X * (g : Matrix n n ℂ)ᴴ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hX.eq, Matrix.mul_assoc]

/-- Conjugating a Hermitian matrix `X` by `gᴴ` (`gᴴ * X * g`) is Hermitian. -/
theorem isHermitian_gl_conjTranspose_conj {g : GL n ℂ} {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    ((g : Matrix n n ℂ)ᴴ * X * (g : Matrix n n ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hX.eq, Matrix.mul_assoc]

/-- Conjugation by `k ∈ hadamardSymmetricMaxCompact G` preserves `hadamardSymmetricHermLieAlg G`. -/
theorem conj_mem_hadamardSymmetricHermLieAlg {G : Subgroup (GL n ℂ)} [IsMatrixLieGroup G]
    {k : GL n ℂ} (hk : k ∈ hadamardSymmetricMaxCompact G) {X : HermMatrix n}
    (hX : X ∈ hadamardSymmetricHermLieAlg G) :
    (⟨(k : Matrix n n ℂ) * X.val * (k : Matrix n n ℂ)ᴴ,
      isHermitian_gl_conj X.isHerm⟩ : HermMatrix n) ∈ hadamardSymmetricHermLieAlg G := by
  rw [mem_hadamardSymmetricHermLieAlg_iff] at hX ⊢
  rw [mem_hadamardSymmetricMaxCompact_iff, mem_unitaryMatrixSubgroup_iff] at hk
  have hinv : (k : Matrix n n ℂ)ᴴ = ((k⁻¹ : GL n ℂ) : Matrix n n ℂ) := by
    rw [← star_eq_conjTranspose, Matrix.coe_units_inv]; exact (Matrix.inv_eq_left_inv hk.2).symm
  intro t
  have hexp : expGL (t • ((k : Matrix n n ℂ) * X.val * (k : Matrix n n ℂ)ᴴ)) =
      k * expGL (t • X.val) * k⁻¹ := Units.ext <| by
    rw [coe_expGL, hinv, show t • ((k : Matrix n n ℂ) * X.val * ((k⁻¹ : GL n ℂ) : Matrix n n ℂ)) =
        (k : Matrix n n ℂ) * (t • X.val) * ((k⁻¹ : GL n ℂ) : Matrix n n ℂ) from by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul], Units.val_mul, Units.val_mul, coe_expGL]
    exact Matrix.exp_units_conj (k : (Matrix n n ℂ)ˣ) (t • X.val)
  rw [hexp]; exact G.mul_mem (G.mul_mem hk.1 (hX t)) (G.inv_mem hk.1)

/-- Conjugation `kᴴ * X * k` by `k ∈ hadamardSymmetricMaxCompact G` preserves
`hadamardSymmetricHermLieAlg G`. -/
theorem conjTranspose_conj_mem_hadamardSymmetricHermLieAlg {G : Subgroup (GL n ℂ)}
    [IsMatrixLieGroup G] {k : GL n ℂ} (hk : k ∈ hadamardSymmetricMaxCompact G) {X : HermMatrix n}
    (hX : X ∈ hadamardSymmetricHermLieAlg G) :
    (⟨(k : Matrix n n ℂ)ᴴ * X.val * (k : Matrix n n ℂ),
      isHermitian_gl_conjTranspose_conj X.isHerm⟩ : HermMatrix n) ∈
        hadamardSymmetricHermLieAlg G := by
  have hk_inv := (hadamardSymmetricMaxCompact G).inv_mem hk
  rw [mem_hadamardSymmetricMaxCompact_iff, mem_unitaryMatrixSubgroup_iff] at hk
  have hk_inv_val : ((k⁻¹ : GL n ℂ) : Matrix n n ℂ) = (k : Matrix n n ℂ)ᴴ := by
    rw [← star_eq_conjTranspose, Matrix.coe_units_inv]; exact Matrix.inv_eq_left_inv hk.2
  convert conj_mem_hadamardSymmetricHermLieAlg hk_inv hX using 2
  rw [hk_inv_val, Matrix.conjTranspose_conjTranspose]

/-- Bridge to `TauCeti.cartanHomeomorph_mem_iff`: for a self-adjoint Zariski-closed subgroup `G`,
`u * exp X ∈ G` iff `u ∈ G` and the real line `exp (t • X)` lies in `G`. -/
theorem cartanHomeomorph_mem_iff_of_isZariskiClosedGL {G : Subgroup (GL n ℂ)}
    (hsa : IsSelfAdjointSubgroup G) (hz : IsZariskiClosedGL G)
    (p : Matrix.unitaryGroup n ℂ × selfAdjoint (Matrix n n ℂ)) :
    Matrix.GeneralLinearGroup.cartanHomeomorph n ℂ p ∈ G ↔
      Unitary.toUnits p.1 ∈ G ∧ ∀ t : ℝ, expGL (t • (p.2 : Matrix n n ℂ)) ∈ G := by
  open scoped Matrix.Norms.L2Operator in
  let := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := ℂ)
  let := TauCeti.normedAlgebraRatOfReal (R := Matrix n n ℂ)
  have hexp : ∀ x : Matrix n n ℂ, IsSelfAdjoint x → TauCeti.expUnit x ∈ G →
      ∀ t : ℝ, TauCeti.expUnit (t • x) ∈ G := fun x hx hmem t ↦ by
    have ht := expGL_smul_mem_of_isHermitian_of_isZariskiClosedGL hz
      (isHermitian_iff_isSelfAdjoint.mpr hx)
      (by rwa [show expGL x = TauCeti.expUnit x from Units.ext (TauCeti.expUnit_coe x).symm]) t
    rwa [show TauCeti.expUnit (t • x) = expGL (t • x) from Units.ext (TauCeti.expUnit_coe _)]
  rw [show Matrix.GeneralLinearGroup.cartanHomeomorph n ℂ p =
    TauCeti.cartanHomeomorph (Matrix n n ℂ) p from Units.ext
      ((Matrix.GeneralLinearGroup.val_cartanHomeomorph_apply p).trans
        (TauCeti.val_cartanHomeomorph_apply p).symm)]
  refine (TauCeti.cartanHomeomorph_mem_iff (G := G) (fun g hg ↦ hsa.star_mem hg) hexp p).trans
    (and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_)
  rw [show TauCeti.expUnit (t • (p.2 : Matrix n n ℂ)) = expGL (t • (p.2 : Matrix n n ℂ)) from
    Units.ext (TauCeti.expUnit_coe _)]

private lemma hadamardMaxCompact_mem_unitary {G : Subgroup (GL n ℂ)}
    (u : hadamardSymmetricMaxCompact G) : (u.1 : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ) :=
  have h1 := mem_unitaryMatrixSubgroup_iff.mp ((mem_hadamardSymmetricMaxCompact_iff G u.1).mp u.2).2
  Unitary.mem_iff.mpr ⟨h1, mul_star_eq_one_of_star_mul_eq_one u.1 h1⟩

private def hadamardMaxCompactEquiv (G : Subgroup (GL n ℂ)) :
    hadamardSymmetricMaxCompact G ≃ₜ {u : Matrix.unitaryGroup n ℂ // Unitary.toUnits u ∈ G} where
  toFun u := ⟨⟨(u.1 : Matrix n n ℂ), hadamardMaxCompact_mem_unitary u⟩,
    ((Units.ext rfl : Unitary.toUnits (⟨(u.1 : Matrix n n ℂ),
        hadamardMaxCompact_mem_unitary u⟩ : Matrix.unitaryGroup n ℂ) = u.1).symm) ▸
      ((mem_hadamardSymmetricMaxCompact_iff G u.1).mp u.2).1⟩
  invFun u := ⟨Unitary.toUnits u.1,
    (mem_hadamardSymmetricMaxCompact_iff G _).mpr ⟨u.2, mem_unitaryMatrixSubgroup_iff.mpr u.1.2.1⟩⟩
  left_inv _ := Subtype.ext (Units.ext rfl); right_inv _ := Subtype.ext (Subtype.ext rfl)
  continuous_toFun :=
    ((Units.continuous_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := Continuous.subtype_mk (Units.continuous_iff.mpr ⟨by
    change Continuous (fun u : {u : Matrix.unitaryGroup n ℂ // Unitary.toUnits u ∈ G} ↦
      (u.1 : Matrix n n ℂ))
    exact continuous_subtype_val.comp continuous_subtype_val, by
    change Continuous (fun u : {u : Matrix.unitaryGroup n ℂ // Unitary.toUnits u ∈ G} ↦
      star (u.1 : Matrix n n ℂ))
    exact (continuous_subtype_val.comp continuous_subtype_val).star⟩) _

private def hadamardHermLieAlgEquiv (G : Subgroup (GL n ℂ)) [IsMatrixLieGroup G] :
    hadamardSymmetricHermLieAlg G ≃ₜ
      {x : selfAdjoint (Matrix n n ℂ) // ∀ t : ℝ, expGL (t • (x : Matrix n n ℂ)) ∈ G} where
  toFun X := ⟨hermMatrixHomeomorphSelfAdjoint n X.1, (mem_hadamardSymmetricHermLieAlg_iff).mp X.2⟩
  invFun x := ⟨(hermMatrixHomeomorphSelfAdjoint n).symm x.1,
    (mem_hadamardSymmetricHermLieAlg_iff).mpr x.2⟩
  left_inv _ := Subtype.ext (HermMatrix.ext rfl); right_inv _ := Subtype.ext (Subtype.ext rfl)
  continuous_toFun :=
    ((hermMatrixHomeomorphSelfAdjoint n).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((hermMatrixHomeomorphSelfAdjoint n).symm.continuous.comp
      continuous_subtype_val).subtype_mk _

/-- **Subgroup Cartan homeomorphism** `(u, X) ↦ u * exp X` from `K × 𝔭` to `G`. -/
def hadamardSymmetricCartanHomeomorph (G : Subgroup (GL n ℂ)) [IsMatrixLieGroup G]
    (hsa : IsSelfAdjointSubgroup G) (hz : IsZariskiClosedGL G) :
    hadamardSymmetricMaxCompact G × hadamardSymmetricHermLieAlg G ≃ₜ G :=
  ((hadamardMaxCompactEquiv G).prodCongr (hadamardHermLieAlgEquiv G)).trans
    ((Homeomorph.Set.prod {u : Matrix.unitaryGroup n ℂ | Unitary.toUnits u ∈ G}
        {x : selfAdjoint (Matrix n n ℂ) |
          ∀ t : ℝ, expGL (t • (x : Matrix n n ℂ)) ∈ G}).symm.trans
      ((Matrix.GeneralLinearGroup.cartanHomeomorph n ℂ).subtype fun p ↦ by
        simp only [Set.mem_prod, Set.mem_ofPred_eq]
        exact (cartanHomeomorph_mem_iff_of_isZariskiClosedGL hsa hz p).symm))

/-- Definitional unfolding of `Matrix.hadamardSymmetricCartanHomeomorph`. -/
theorem hadamardSymmetricCartanHomeomorph_def (G : Subgroup (GL n ℂ)) [IsMatrixLieGroup G]
    (hsa : IsSelfAdjointSubgroup G) (hz : IsZariskiClosedGL G)
    (u : hadamardSymmetricMaxCompact G) (X : hadamardSymmetricHermLieAlg G) :
    (((hadamardSymmetricCartanHomeomorph G hsa hz (u, X) : G) : GL n ℂ) : Matrix n n ℂ) =
      ((u : GL n ℂ) : Matrix n n ℂ) * NormedSpace.exp X.1.val := by
  have h : ((hadamardSymmetricCartanHomeomorph G hsa hz (u, X) : G) : GL n ℂ) =
      Matrix.GeneralLinearGroup.cartanHomeomorph n ℂ
        ((hadamardMaxCompactEquiv G u).1, (hadamardHermLieAlgEquiv G X).1) := rfl
  rw [h, Matrix.GeneralLinearGroup.val_cartanHomeomorph_apply]; rfl

/-- Evaluating `Matrix.hadamardSymmetricCartanHomeomorph` in `Matrix n n ℂ`. -/
@[simp]
theorem coe_hadamardSymmetricCartanHomeomorph_apply {G : Subgroup (GL n ℂ)} [IsMatrixLieGroup G]
    (hsa : IsSelfAdjointSubgroup G) (hz : IsZariskiClosedGL G)
    (p : hadamardSymmetricMaxCompact G × hadamardSymmetricHermLieAlg G) :
    (((hadamardSymmetricCartanHomeomorph G hsa hz p : G) : GL n ℂ) : Matrix n n ℂ) =
      ((p.1 : GL n ℂ) : Matrix n n ℂ) * NormedSpace.exp p.2.1.val :=
  hadamardSymmetricCartanHomeomorph_def G hsa hz p.1 p.2

end SubgroupCartan

/-! ### 3. Totally Geodesic Subset `P_G`, Triangle Holonomy, and Asymptotic Rays -/

section HadamardSymmetricSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "J" => 𝓘(ℝ, HermMatrix n)

private lemma isHermitian_rpow_of_posDef {P : Matrix n n ℂ} (hP : P.PosDef) (s : ℝ) :
    (P ^ s).IsHermitian := by
  open scoped Matrix.Norms.L2Operator in
  exact isHermitian_iff_isSelfAdjoint.mpr (hP.isStrictlyPositive.rpow P s).isSelfAdjoint

private lemma rpow_half_mul_invSqrt {P : Matrix n n ℂ} (hP : P.PosDef) :
    P ^ (1 / 2 : ℝ) * P ^ (-(1 / 2 : ℝ)) = 1 := by
  open scoped Matrix.Norms.L2Operator in exact CFC.rpow_mul_rpow_neg _ hP.isStrictlyPositive

private lemma rpow_neg_half_mul_sqrt {P : Matrix n n ℂ} (hP : P.PosDef) :
    P ^ (-(1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ) = 1 := by
  open scoped Matrix.Norms.L2Operator in exact CFC.rpow_neg_mul_rpow _ hP.isStrictlyPositive

private lemma rpow_half_conj_invSqrt_cancel {P : Matrix n n ℂ} (hP : P.PosDef) (A : Matrix n n ℂ) :
    P ^ (1 / 2 : ℝ) * (P ^ (-(1 / 2 : ℝ)) * A * P ^ (-(1 / 2 : ℝ))) * P ^ (1 / 2 : ℝ) = A := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (P ^ (1 / 2 : ℝ)) (P ^ (-(1 / 2 : ℝ))), rpow_half_mul_invSqrt hP,
    Matrix.one_mul, rpow_neg_half_mul_sqrt hP, Matrix.mul_one]

private lemma rpow_neg_half_conj_sqrt_cancel {P : Matrix n n ℂ} (hP : P.PosDef) (A : Matrix n n ℂ) :
    P ^ (-(1 / 2 : ℝ)) * (P ^ (1 / 2 : ℝ) * A * P ^ (1 / 2 : ℝ)) * P ^ (-(1 / 2 : ℝ)) = A := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (P ^ (-(1 / 2 : ℝ))) (P ^ (1 / 2 : ℝ)), rpow_neg_half_mul_sqrt hP,
    Matrix.one_mul, rpow_half_mul_invSqrt hP, Matrix.mul_one]

private lemma one_rpow_complex (s : ℝ) : (1 : Matrix n n ℂ) ^ s = 1 := by
  rw [Matrix.PosDef.one.rpow_eq_exp_smul_cfc_log s,
    show (1 : Matrix n n ℂ) = NormedSpace.exp (0 : Matrix n n ℂ) from NormedSpace.exp_zero.symm,
    isHermitian_zero.cfc_log_exp, smul_zero, NormedSpace.exp_zero]

private lemma isHermitian_conj_invSqrt_mul {P Q : ComplexHadamard n} :
    (P.mat ^ (-(1 / 2 : ℝ)) * Q.mat * P.mat ^ (-(1 / 2 : ℝ))).PosDef := by
  have hS_pd : (P.mat ^ (-(1 / 2 : ℝ))).PosDef := by
    rw [P.posDef.rpow_eq_exp_smul_cfc_log]; exact IsHermitian.posDef_exp (by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, ← star_eq_conjTranspose,
        cfc_predicate Real.log P.mat])
  simpa only [(isHermitian_rpow_of_posDef P.posDef (-(1 / 2 : ℝ))).eq] using
    Q.posDef.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hS_pd.isUnit)

/-- The symmetric space `P_G = G ∩ PD(n)` embedded in `ComplexHadamard n`. -/
@[expose] def HadamardSymmetricSet (G : Subgroup (GL n ℂ)) : Set (ComplexHadamard n) :=
  {P : ComplexHadamard n | ∃ g ∈ G, (g : Matrix n n ℂ) = P.mat}

/-- Definitional unfolding of `Matrix.HadamardSymmetricSet`. -/
theorem hadamardSymmetricSet_def (G : Subgroup (GL n ℂ)) :
    HadamardSymmetricSet G = {P : ComplexHadamard n | ∃ g ∈ G, (g : Matrix n n ℂ) = P.mat} := by rfl

/-- Membership characterization for `Matrix.HadamardSymmetricSet`. -/
@[simp]
theorem mem_hadamardSymmetricSet_iff (G : Subgroup (GL n ℂ)) (P : ComplexHadamard n) :
    P ∈ HadamardSymmetricSet G ↔ ∃ g ∈ G, (g : Matrix n n ℂ) = P.mat := by rfl

/-- `P ∈ HadamardSymmetricSet G` iff `P.posDef.isUnit.unit ∈ G`. -/
theorem mem_hadamardSymmetricSet_iff_unit {G : Subgroup (GL n ℂ)} {P : ComplexHadamard n} :
    P ∈ HadamardSymmetricSet G ↔ P.posDef.isUnit.unit ∈ G := by
  rw [mem_hadamardSymmetricSet_iff]
  refine ⟨fun ⟨g, hg, hmat⟩ ↦ ?_, fun h ↦ ⟨P.posDef.isUnit.unit, h, P.posDef.isUnit.unit_spec⟩⟩
  rwa [show P.posDef.isUnit.unit = g from Units.ext (by rw [IsUnit.unit_spec, hmat])]

/-- The identity matrix `(1 : ComplexHadamard n)` belongs to `HadamardSymmetricSet G`. -/
theorem one_mem_hadamardSymmetricSet (G : Subgroup (GL n ℂ)) :
    (1 : ComplexHadamard n) ∈ HadamardSymmetricSet G := ⟨1, G.one_mem, by simp⟩

/-- If `G` is self-adjoint, congruence action by `g ∈ G` preserves `HadamardSymmetricSet G`. -/
theorem hermConj_mem_hadamardSymmetricSet {G : Subgroup (GL n ℂ)} (hsa : IsSelfAdjointSubgroup G)
    {g : GL n ℂ} (hg : g ∈ G) {P : ComplexHadamard n} (hP : P ∈ HadamardSymmetricSet G) :
    hermConj g P ∈ HadamardSymmetricSet G := by
  obtain ⟨p, hp, hpmat⟩ := (mem_hadamardSymmetricSet_iff G P).mp hP
  refine (mem_hadamardSymmetricSet_iff G _).mpr
    ⟨g * p * star g, G.mul_mem (G.mul_mem hg hp) (hsa.star_mem hg), ?_⟩
  rw [Units.val_mul, Units.val_mul, Units.coe_star, star_eq_conjTranspose, hpmat, mat_hermConj]

/-- If `P ∈ HadamardSymmetricSet G`, then the unit representing `P.mat⁻¹` lies in `G`. -/
theorem inv_mem_of_mem_hadamardSymmetricSet {G : Subgroup (GL n ℂ)} {P : ComplexHadamard n}
    (hP : P ∈ HadamardSymmetricSet G) : P.posDef.isUnit.unit⁻¹ ∈ G :=
  G.inv_mem (mem_hadamardSymmetricSet_iff_unit.mp hP)

/-- If `G` is Zariski-closed and `P ∈ HadamardSymmetricSet G`, every `P.mat ^ s` lies in `G`. -/
theorem rpow_mem_hadamardSymmetricSet {G : Subgroup (GL n ℂ)} (hz : IsZariskiClosedGL G)
    {P : ComplexHadamard n} (hP : P ∈ HadamardSymmetricSet G) (s : ℝ) :
    ∃ g ∈ G, (g : Matrix n n ℂ) = P.mat ^ s := by
  obtain ⟨p, hp, hpmat⟩ := (mem_hadamardSymmetricSet_iff G P).mp hP
  simpa only [hpmat] using rpow_mem_of_isZariskiClosedGL hz hp (hpmat ▸ P.posDef) s

/-- If `G ≤ GL n ℂ` is self-adjoint and Zariski-closed, then `g.polarUnitary` belongs to
`hadamardSymmetricMaxCompact G` for all `g ∈ G`. -/
theorem polarUnitary_mem_hadamardSymmetricMaxCompact {G : Subgroup (GL n ℂ)}
    (hsa : IsSelfAdjointSubgroup G) (hz : IsZariskiClosedGL G) {g : GL n ℂ} (hg : g ∈ G) :
    Unitary.toUnits g.polarUnitary ∈ hadamardSymmetricMaxCompact G := by
  have hp := (cartanHomeomorph_mem_iff_of_isZariskiClosedGL hsa hz
    ((Matrix.GeneralLinearGroup.cartanHomeomorph n ℂ).symm g)).mp (by simpa using hg)
  rw [Matrix.GeneralLinearGroup.cartanHomeomorph_symm_apply_fst] at hp
  exact (mem_hadamardSymmetricMaxCompact_iff G _).mpr
    ⟨hp.1, mem_unitaryMatrixSubgroup_iff.mpr g.polarUnitary.2.1⟩

/-- **Subgroup polar decomposition (left unitary factor)**: `g = u * P` with `u ∈ K`, `P ∈ P_G`. -/
theorem hadamardSymmetric_polar_decomposition {G : Subgroup (GL n ℂ)}
    (hsa : IsSelfAdjointSubgroup G) (hz : IsZariskiClosedGL G) {g : GL n ℂ} (hg : g ∈ G) :
    ∃ u ∈ hadamardSymmetricMaxCompact G, ∃ P ∈ HadamardSymmetricSet G,
      (g : Matrix n n ℂ) = (u : Matrix n n ℂ) * P.mat := by
  have hp := (cartanHomeomorph_mem_iff_of_isZariskiClosedGL hsa hz
    ((Matrix.GeneralLinearGroup.cartanHomeomorph n ℂ).symm g)).mp (by simpa using hg)
  let X := (((Matrix.GeneralLinearGroup.cartanHomeomorph n ℂ).symm g).2 : Matrix n n ℂ)
  have hXh : X.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr
    ((Matrix.GeneralLinearGroup.cartanHomeomorph n ℂ).symm g).2.prop
  let P : ComplexHadamard n :=
    ComplexHadamard.mk ⟨NormedSpace.exp X, hXh.posDef_exp.isHermitian⟩ hXh.posDef_exp
  refine ⟨Unitary.toUnits g.polarUnitary, polarUnitary_mem_hadamardSymmetricMaxCompact hsa hz hg,
    P, (mem_hadamardSymmetricSet_iff G P).mpr ⟨expGL X, by simpa only [one_smul] using hp.2 1,
      by rw [coe_expGL, ComplexHadamard.mat_mk]⟩, ?_⟩
  have hval := Matrix.GeneralLinearGroup.val_cartanHomeomorph_apply
    ((Matrix.GeneralLinearGroup.cartanHomeomorph n ℂ).symm g)
  rw [Homeomorph.apply_symm_apply, Matrix.GeneralLinearGroup.cartanHomeomorph_symm_apply_fst]
    at hval
  simpa [P, X, ComplexHadamard.mat_mk, Unitary.val_toUnits_apply] using hval

/-- **Subgroup polar decomposition (right unitary factor)**: `g = P * u` with `u ∈ K`, `P ∈ P_G`. -/
theorem hadamardSymmetric_polar_decomposition_right {G : Subgroup (GL n ℂ)}
    (hsa : IsSelfAdjointSubgroup G) (hz : IsZariskiClosedGL G) {g : GL n ℂ} (hg : g ∈ G) :
    ∃ u ∈ hadamardSymmetricMaxCompact G, ∃ P ∈ HadamardSymmetricSet G,
      (g : Matrix n n ℂ) = P.mat * (u : Matrix n n ℂ) := by
  obtain ⟨u, hu, P, hP, hmul⟩ := hadamardSymmetric_polar_decomposition hsa hz hg
  obtain ⟨huG, huU⟩ := (mem_hadamardSymmetricMaxCompact_iff G u).mp hu
  refine ⟨u, hu, hermConj u P, hermConj_mem_hadamardSymmetricSet hsa huG hP, ?_⟩
  rw [mat_hermConj, Matrix.mul_assoc, Matrix.mul_assoc, ← star_eq_conjTranspose,
    mem_unitaryMatrixSubgroup_iff.mp huU, Matrix.mul_one, hmul]

/-- The exponential image of `X ∈ hadamardSymmetricHermLieAlg G` from `1` lies in `P_G`. -/
theorem riemannianExp_one_mem_hadamardSymmetricSet {G : Subgroup (GL n ℂ)} [IsMatrixLieGroup G]
    {X : HermMatrix n} (hX : X ∈ hadamardSymmetricHermLieAlg G) :
    riemannianExp J (ComplexHadamard n) (1 : ComplexHadamard n)
      ((tangentSpaceCastModel J (1 : ComplexHadamard n)).symm X) ∈ HadamardSymmetricSet G := by
  refine (mem_hadamardSymmetricSet_iff G _).mpr
    ⟨expGL X.val, by simpa only [one_smul] using (mem_hadamardSymmetricHermLieAlg_iff.mp hX) 1, ?_⟩
  rw [riemannianExp_complexHadamard_eq, ComplexHadamard.mat_one, one_rpow_complex,
    one_rpow_complex, (tangentSpaceCastModel J (1 : ComplexHadamard n)).apply_symm_apply, coe_expGL]
  simp only [Matrix.one_mul, Matrix.mul_one]

/-- **Totally geodesic exponential closure**: if `G` is Zariski-closed, `P ∈ P_G`, and
`P^(-1/2) V P^(-1/2)` generates a one-parameter subgroup in `G`, then `exp_P V ∈ P_G`. -/
theorem riemannianExp_mem_hadamardSymmetricSet {G : Subgroup (GL n ℂ)} (hz : IsZariskiClosedGL G)
    {P : ComplexHadamard n} (hP : P ∈ HadamardSymmetricSet G) (V : TangentSpace J P)
    (hV : ∀ t : ℝ, expGL (t • (P.mat ^ (-(1 / 2 : ℝ)) * (tangentSpaceCastModel J P V).val *
      P.mat ^ (-(1 / 2 : ℝ)))) ∈ G) :
    riemannianExp J (ComplexHadamard n) P V ∈ HadamardSymmetricSet G := by
  obtain ⟨q, hq, hqmat⟩ := rpow_mem_hadamardSymmetricSet hz hP (1 / 2 : ℝ)
  have hexp : expGL (P.mat ^ (-(1 / 2 : ℝ)) * (tangentSpaceCastModel J P V).val *
      P.mat ^ (-(1 / 2 : ℝ))) ∈ G := by simpa only [one_smul] using hV (1 : ℝ)
  refine (mem_hadamardSymmetricSet_iff G _).mpr ⟨q * expGL _ * q, G.mul_mem (G.mul_mem hq hexp) hq,
    by rw [Units.val_mul, Units.val_mul, hqmat, coe_expGL, riemannianExp_complexHadamard_eq]⟩

/-- **Totally geodesic exponential closure (Lie algebra form)**: for `P ∈ P_G` and
`V = P^(1/2) X P^(1/2)` with `X ∈ 𝔭`, `exp_P V ∈ P_G`. -/
theorem riemannianExp_mem_hadamardSymmetricSet_of_mem_lieAlg {G : Subgroup (GL n ℂ)}
    [IsMatrixLieGroup G] (hz : IsZariskiClosedGL G) {P : ComplexHadamard n}
    (hP : P ∈ HadamardSymmetricSet G) (V : TangentSpace J P)
    (hV : ∃ X ∈ hadamardSymmetricHermLieAlg G,
      (tangentSpaceCastModel J P V).val = P.mat ^ (1 / 2 : ℝ) * X.val * P.mat ^ (1 / 2 : ℝ)) :
    riemannianExp J (ComplexHadamard n) P V ∈ HadamardSymmetricSet G := by
  obtain ⟨X, hX, hVX⟩ := hV
  exact riemannianExp_mem_hadamardSymmetricSet hz hP V fun t ↦ by
    rw [hVX, rpow_neg_half_conj_sqrt_cancel P.posDef X.val]
    exact mem_hadamardSymmetricHermLieAlg_iff.mp hX t

/-- Hermiticity of the rescaled Riemannian logarithm `P^(-1/2) log_P(Q) P^(-1/2)`. -/
theorem isHermitian_invSqrt_hadamardLog (P Q : ComplexHadamard n) :
    (P.mat ^ (-(1 / 2 : ℝ)) * (tangentSpaceCastModel J P (hadamardLog J P Q)).val *
      P.mat ^ (-(1 / 2 : ℝ))).IsHermitian := by
  rw [hadamardLog_complexHadamard_eq, rpow_neg_half_conj_sqrt_cancel P.posDef]
  exact isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log _)

/-- For `P, Q ∈ HadamardSymmetricSet G` (`G` Zariski-closed), `P^(-1/2) log_P(Q) P^(-1/2)` belongs
to `hadamardSymmetricHermLieAlg G`. -/
theorem hadamardLog_mem_hadamardSymmetricHermLieAlg {G : Subgroup (GL n ℂ)} [IsMatrixLieGroup G]
    (hz : IsZariskiClosedGL G) {P Q : ComplexHadamard n}
    (hP : P ∈ HadamardSymmetricSet G) (hQ : Q ∈ HadamardSymmetricSet G) :
    (⟨P.mat ^ (-(1 / 2 : ℝ)) * (tangentSpaceCastModel J P (hadamardLog J P Q)).val *
        P.mat ^ (-(1 / 2 : ℝ)), isHermitian_invSqrt_hadamardLog P Q⟩ : HermMatrix n) ∈
      hadamardSymmetricHermLieAlg G := by
  obtain ⟨p, hp, hpmat⟩ := rpow_mem_hadamardSymmetricSet hz hP (-(1 / 2 : ℝ))
  obtain ⟨q, hq, hqmat⟩ := (mem_hadamardSymmetricSet_iff G Q).mp hQ
  have hm_val : (p * q * p : GL n ℂ) = P.mat ^ (-(1 / 2 : ℝ)) * Q.mat * P.mat ^ (-(1 / 2 : ℝ)) := by
    rw [Units.val_mul, Units.val_mul, hpmat, hqmat]
  rw [mem_hadamardSymmetricHermLieAlg_iff]; intro t
  change expGL (t • (P.mat ^ (-(1 / 2 : ℝ)) * (tangentSpaceCastModel J P (hadamardLog J P Q)).val *
    P.mat ^ (-(1 / 2 : ℝ)))) ∈ G
  rw [hadamardLog_complexHadamard_eq, rpow_neg_half_conj_sqrt_cancel P.posDef, ← hm_val]
  exact expGL_smul_cfc_log_mem_of_isZariskiClosedGL hz (G.mul_mem (G.mul_mem hp hq) hp)
    (hm_val ▸ isHermitian_conj_invSqrt_mul) t

/-- **Totally geodesic property**: the geodesic joining `P, Q ∈ P_G` lies in `P_G`. -/
theorem geodesic_mem_hadamardSymmetricSet {G : Subgroup (GL n ℂ)} (hz : IsZariskiClosedGL G)
    {P Q : ComplexHadamard n} (hP : P ∈ HadamardSymmetricSet G) (hQ : Q ∈ HadamardSymmetricSet G)
    (t : ℝ) :
    riemannianExp J (ComplexHadamard n) P (t • hadamardLog J P Q) ∈ HadamardSymmetricSet G := by
  let _ : IsMatrixLieGroup G := hz.isMatrixLieGroup
  refine riemannianExp_mem_hadamardSymmetricSet_of_mem_lieAlg hz hP _
    ⟨t • ⟨_, isHermitian_invSqrt_hadamardLog P Q⟩,
      Submodule.smul_mem _ t (hadamardLog_mem_hadamardSymmetricHermLieAlg hz hP hQ), ?_⟩
  rw [(tangentSpaceCastModel J P).map_smul, HermMatrix.val_smul, HermMatrix.val_smul]
  dsimp only; rw [mul_smul_comm, smul_mul_assoc, rpow_half_conj_invSqrt_cancel P.posDef]

/-- Closed-form matrix formula for `hadamardGeodesicParallelTransport` on `ComplexHadamard n`. -/
theorem tangentSpaceCastModel_hadamardGeodesicParallelTransport (P Q : ComplexHadamard n)
    (X : TangentSpace J P) :
    let M_PQ := (P.mat ^ (-(1 / 2 : ℝ)) * Q.mat * P.mat ^ (-(1 / 2 : ℝ))) ^ (1 / 2 : ℝ)
    (tangentSpaceCastModel J Q (hadamardGeodesicParallelTransport J P Q X)).val =
      P.mat ^ (1 / 2 : ℝ) * M_PQ * P.mat ^ (-(1 / 2 : ℝ)) * (tangentSpaceCastModel J P X).val *
        P.mat ^ (-(1 / 2 : ℝ)) * M_PQ * P.mat ^ (1 / 2 : ℝ) := by
  have heq : maximalGeodesic J (ComplexHadamard n) P (hadamardLog J P Q) =
      fun t : ℝ ↦ riemannianExp J (ComplexHadamard n) P (t • hadamardLog J P Q) :=
    funext fun t ↦ (riemannianExp_smul P (hadamardLog J P Q) t).symm
  have hγ : IsGeodesicCurveOn J
      (fun t : ℝ ↦ riemannianExp J (ComplexHadamard n) P (t • hadamardLog J P Q)) (Icc 0 1) :=
    (heq ▸ (isGeodesicCurveOnFrom_maximalGeodesic_univ (I := J) (M := ComplexHadamard n)
      P (hadamardLog J P Q)).isGeodesicCurveOn).mono (uniqueDiffOn_Icc zero_lt_one)
      (Set.subset_univ _)
  rw [hadamardGeodesicParallelTransport_eq_geodesicParallelTransport J P Q hγ X]
  exact geodesicParallelTransport_complexHadamard_eq P Q hγ X

/-- Closed-form matrix formula for `hadamardGeodesicParallelTransport` from `1` to `Q`. -/
theorem tangentSpaceCastModel_hadamardGeodesicParallelTransport_one (Q : ComplexHadamard n)
    (X : TangentSpace J (1 : ComplexHadamard n)) :
    (tangentSpaceCastModel J Q
      (hadamardGeodesicParallelTransport J (1 : ComplexHadamard n) Q X)).val =
      Q.mat ^ (1 / 2 : ℝ) * (tangentSpaceCastModel J (1 : ComplexHadamard n) X).val *
        Q.mat ^ (1 / 2 : ℝ) := by
  rw [tangentSpaceCastModel_hadamardGeodesicParallelTransport]
  simp only [ComplexHadamard.mat_one, one_rpow_complex, Matrix.one_mul, Matrix.mul_one]

/-- Closed-form matrix formula for `hadamardGeodesicParallelTransport` from `Q` to `1`. -/
theorem tangentSpaceCastModel_hadamardGeodesicParallelTransport_to_one (Q : ComplexHadamard n)
    (Y : TangentSpace J Q) :
    (tangentSpaceCastModel J (1 : ComplexHadamard n)
      (hadamardGeodesicParallelTransport J Q (1 : ComplexHadamard n) Y)).val =
      Q.mat ^ (-(1 / 2 : ℝ)) * (tangentSpaceCastModel J Q Y).val * Q.mat ^ (-(1 / 2 : ℝ)) := by
  let Z := hadamardGeodesicParallelTransport J Q (1 : ComplexHadamard n) Y
  have hmat := tangentSpaceCastModel_hadamardGeodesicParallelTransport_one Q Z
  rw [show hadamardGeodesicParallelTransport J (1 : ComplexHadamard n) Q Z = Y from by
    dsimp only [Z]; rw [← hadamardGeodesicParallelTransport_symm J 1 Q,
      LinearIsometryEquiv.apply_symm_apply]] at hmat
  have hcon := congrArg (fun M ↦ Q.mat ^ (-(1 / 2 : ℝ)) * M * Q.mat ^ (-(1 / 2 : ℝ))) hmat
  rw [rpow_neg_half_conj_sqrt_cancel Q.posDef] at hcon; exact hcon.symm

private lemma triangleHolonomy_matrix_mul_conjTranspose_eq_one (P Q : ComplexHadamard n) :
    let M_PQ := (P.mat ^ (-(1 / 2 : ℝ)) * Q.mat * P.mat ^ (-(1 / 2 : ℝ))) ^ (1 / 2 : ℝ)
    let k := Q.mat ^ (-(1 / 2 : ℝ)) * P.mat ^ (1 / 2 : ℝ) * M_PQ
    kᴴ * k = 1 ∧ k * kᴴ = 1 := by
  intro M_PQ k
  let A := P.mat ^ (-(1 / 2 : ℝ)) * Q.mat * P.mat ^ (-(1 / 2 : ℝ))
  have hA_pd : A.PosDef := isHermitian_conj_invSqrt_mul
  have hk_star : kᴴ = M_PQ * P.mat ^ (1 / 2 : ℝ) * Q.mat ^ (-(1 / 2 : ℝ)) := by
    dsimp only [k]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (isHermitian_rpow_of_posDef hA_pd _).eq, (isHermitian_rpow_of_posDef P.posDef _).eq,
      (isHermitian_rpow_of_posDef Q.posDef _).eq, Matrix.mul_assoc]
  have hA_inv : P.mat ^ (1 / 2 : ℝ) * Q.mat⁻¹ * P.mat ^ (1 / 2 : ℝ) = A⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm; dsimp only [A]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P.mat ^ (-(1 / 2 : ℝ))) (P.mat ^ (1 / 2 : ℝ)),
      rpow_neg_half_mul_sqrt P.posDef, Matrix.one_mul, ← Matrix.mul_assoc Q.mat Q.mat⁻¹,
      Matrix.mul_nonsing_inv Q.mat (isUnit_iff_ne_zero.mpr Q.posDef.det_pos.ne'),
      Matrix.one_mul, rpow_neg_half_mul_sqrt P.posDef]
  have hQ_sq : Q.mat ^ (-(1 / 2 : ℝ)) * Q.mat ^ (-(1 / 2 : ℝ)) = Q.mat⁻¹ := by
    open scoped Matrix.Norms.L2Operator in have := Q.posDef
    rw [← CFC.rpow_add this.isUnit, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
      ← this.isUnit.unit_spec, CFC.rpow_neg_one_eq_inv this.isUnit.unit, Matrix.coe_units_inv]
  have hstar_mul : kᴴ * k = 1 := by
    open scoped Matrix.Norms.L2Operator in
    calc kᴴ * k
        = M_PQ * P.mat ^ (1 / 2 : ℝ) * (Q.mat ^ (-(1 / 2 : ℝ)) * Q.mat ^ (-(1 / 2 : ℝ))) *
            P.mat ^ (1 / 2 : ℝ) * M_PQ := by
          dsimp only [k]; rw [hk_star]; simp only [Matrix.mul_assoc]
      _ = M_PQ * (P.mat ^ (1 / 2 : ℝ) * Q.mat⁻¹ * P.mat ^ (1 / 2 : ℝ)) * M_PQ := by
          rw [hQ_sq]; simp only [Matrix.mul_assoc]
      _ = A ^ (1 / 2 : ℝ) * A ^ (-1 : ℝ) * A ^ (1 / 2 : ℝ) := by
          rw [hA_inv, ← hA_pd.isUnit.unit_spec, CFC.rpow_neg_one_eq_inv hA_pd.isUnit.unit,
            Matrix.coe_units_inv, hA_pd.isUnit.unit_spec]
      _ = A ^ (-(1 / 2 : ℝ)) * A ^ (1 / 2 : ℝ) := by rw [← CFC.rpow_add hA_pd.isUnit]; norm_num
      _ = 1 := rpow_neg_half_mul_sqrt hA_pd
  exact ⟨hstar_mul, mul_eq_one_comm.mp hstar_mul⟩

/-- The **triangle holonomy unitary** `k_{P,Q} = Q^(-1/2) P^(1/2) (P^(-1/2) Q P^(-1/2))^(1/2)`
in `GL n ℂ` for the geodesic triangle `1 → P → Q → 1`. -/
def triangleHolonomyUnit (P Q : ComplexHadamard n) : GL n ℂ :=
  Unitary.toUnits ⟨Q.mat ^ (-(1 / 2 : ℝ)) * P.mat ^ (1 / 2 : ℝ) *
    (P.mat ^ (-(1 / 2 : ℝ)) * Q.mat * P.mat ^ (-(1 / 2 : ℝ))) ^ (1 / 2 : ℝ),
    Unitary.mem_iff.mpr <| by
      simpa only [star_eq_conjTranspose] using triangleHolonomy_matrix_mul_conjTranspose_eq_one P Q⟩

/-- Definitional unfolding of `Matrix.triangleHolonomyUnit`. -/
theorem triangleHolonomyUnit_def (P Q : ComplexHadamard n) :
    (triangleHolonomyUnit P Q : Matrix n n ℂ) = Q.mat ^ (-(1 / 2 : ℝ)) * P.mat ^ (1 / 2 : ℝ) *
      (P.mat ^ (-(1 / 2 : ℝ)) * Q.mat * P.mat ^ (-(1 / 2 : ℝ))) ^ (1 / 2 : ℝ) := by
  rw [triangleHolonomyUnit, Unitary.val_toUnits_apply]

/-- Matrix entries formula for `Matrix.triangleHolonomyUnit`. -/
@[simp]
theorem coe_triangleHolonomyUnit (P Q : ComplexHadamard n) :
    (triangleHolonomyUnit P Q : Matrix n n ℂ) = Q.mat ^ (-(1 / 2 : ℝ)) * P.mat ^ (1 / 2 : ℝ) *
      (P.mat ^ (-(1 / 2 : ℝ)) * Q.mat * P.mat ^ (-(1 / 2 : ℝ))) ^ (1 / 2 : ℝ) :=
  triangleHolonomyUnit_def P Q

/-- Every `triangleHolonomyUnit P Q` is unitary (`∈ unitaryMatrixSubgroup n`). -/
theorem triangleHolonomyUnit_mem_unitaryMatrixSubgroup (P Q : ComplexHadamard n) :
    triangleHolonomyUnit P Q ∈ unitaryMatrixSubgroup n := by
  rw [mem_unitaryMatrixSubgroup_iff, star_eq_conjTranspose, coe_triangleHolonomyUnit]
  exact (triangleHolonomy_matrix_mul_conjTranspose_eq_one P Q).1

/-- For a Zariski-closed `G ≤ GL n ℂ` and `P, Q ∈ P_G`, `triangleHolonomyUnit P Q ∈ K`. -/
theorem triangleHolonomyUnit_mem_hadamardSymmetricMaxCompact {G : Subgroup (GL n ℂ)}
    (hz : IsZariskiClosedGL G) {P Q : ComplexHadamard n}
    (hP : P ∈ HadamardSymmetricSet G) (hQ : Q ∈ HadamardSymmetricSet G) :
    triangleHolonomyUnit P Q ∈ hadamardSymmetricMaxCompact G := by
  rw [mem_hadamardSymmetricMaxCompact_iff]
  refine ⟨?_, triangleHolonomyUnit_mem_unitaryMatrixSubgroup P Q⟩
  obtain ⟨q_nh, hqnh, hqnh_m⟩ := rpow_mem_hadamardSymmetricSet hz hQ (-(1 / 2 : ℝ))
  obtain ⟨p_h, hph, hph_m⟩ := rpow_mem_hadamardSymmetricSet hz hP (1 / 2 : ℝ)
  obtain ⟨p_nh, hpnh, hpnh_m⟩ := rpow_mem_hadamardSymmetricSet hz hP (-(1 / 2 : ℝ))
  obtain ⟨q, hq, hq_m⟩ := (mem_hadamardSymmetricSet_iff G Q).mp hQ
  obtain ⟨m, hm, hm_m⟩ := rpow_mem_of_isZariskiClosedGL hz (G.mul_mem (G.mul_mem hpnh hq) hpnh)
    (by rw [Units.val_mul, Units.val_mul, hpnh_m, hq_m]; exact isHermitian_conj_invSqrt_mul)
    (1 / 2 : ℝ)
  exact (Units.ext (by
    rw [coe_triangleHolonomyUnit, Units.val_mul, Units.val_mul, hqnh_m, hph_m, hm_m,
      Units.val_mul, Units.val_mul, hpnh_m, hq_m]) : triangleHolonomyUnit P Q = q_nh * p_h * m) ▸
    G.mul_mem (G.mul_mem hqnh hph) hm

/-- **Triangle holonomy formula**: parallel transport around `1 → P → Q → 1` in `ComplexHadamard n`
acts on `T_1(ComplexHadamard n)` as unitary conjugation by `triangleHolonomyUnit P Q`. -/
theorem triangle_holonomy_complexHadamard_eq (P Q : ComplexHadamard n)
    (Z : TangentSpace J (1 : ComplexHadamard n)) :
    (tangentSpaceCastModel J (1 : ComplexHadamard n)
      (hadamardGeodesicParallelTransport J Q (1 : ComplexHadamard n)
        (hadamardGeodesicParallelTransport J P Q
          (hadamardGeodesicParallelTransport J (1 : ComplexHadamard n) P Z)))).val =
      (triangleHolonomyUnit P Q : Matrix n n ℂ) *
        (tangentSpaceCastModel J (1 : ComplexHadamard n) Z).val *
        (triangleHolonomyUnit P Q : Matrix n n ℂ)ᴴ := by
  have hM := isHermitian_rpow_of_posDef (isHermitian_conj_invSqrt_mul (P := P) (Q := Q)) (1 / 2 : ℝ)
  rw [tangentSpaceCastModel_hadamardGeodesicParallelTransport_to_one,
    tangentSpaceCastModel_hadamardGeodesicParallelTransport,
    tangentSpaceCastModel_hadamardGeodesicParallelTransport_one, coe_triangleHolonomyUnit,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hM.eq,
    (isHermitian_rpow_of_posDef P.posDef (1 / 2 : ℝ)).eq,
    (isHermitian_rpow_of_posDef Q.posDef (-(1 / 2 : ℝ))).eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (P.mat ^ (-(1 / 2 : ℝ))) (P.mat ^ (1 / 2 : ℝ)),
    rpow_neg_half_mul_sqrt P.posDef, Matrix.one_mul,
    ← Matrix.mul_assoc (P.mat ^ (1 / 2 : ℝ)) (P.mat ^ (-(1 / 2 : ℝ))),
    rpow_half_mul_invSqrt P.posDef, Matrix.one_mul]

/-- **Parallel transport closure on `P_G`**: for `P, Q ∈ P_G`, `PT_{P → Q}` maps
`P^(1/2) 𝔭 P^(1/2)` into `Q^(1/2) 𝔭 Q^(1/2)`. -/
theorem hadamardGeodesicParallelTransport_mem_hadamardSymmetric {G : Subgroup (GL n ℂ)}
    [IsMatrixLieGroup G] (hz : IsZariskiClosedGL G) {P Q : ComplexHadamard n}
    (hP : P ∈ HadamardSymmetricSet G) (hQ : Q ∈ HadamardSymmetricSet G) (V : TangentSpace J P)
    (hV : ∃ X ∈ hadamardSymmetricHermLieAlg G,
      (tangentSpaceCastModel J P V).val = P.mat ^ (1 / 2 : ℝ) * X.val * P.mat ^ (1 / 2 : ℝ)) :
    ∃ Y ∈ hadamardSymmetricHermLieAlg G,
      (tangentSpaceCastModel J Q (hadamardGeodesicParallelTransport J P Q V)).val =
        Q.mat ^ (1 / 2 : ℝ) * Y.val * Q.mat ^ (1 / 2 : ℝ) := by
  obtain ⟨X, hX, hVX⟩ := hV
  let Z := (tangentSpaceCastModel J (1 : ComplexHadamard n)).symm X
  have hV_eq : V = hadamardGeodesicParallelTransport J (1 : ComplexHadamard n) P Z := by
    apply (tangentSpaceCastModel J P).injective; apply HermMatrix.ext
    simp only [tangentSpaceCastModel_hadamardGeodesicParallelTransport_one, hVX, Z,
      (tangentSpaceCastModel J (1 : ComplexHadamard n)).apply_symm_apply]
  let k := triangleHolonomyUnit P Q
  let Y : HermMatrix n :=
    ⟨(k : Matrix n n ℂ) * X.val * (k : Matrix n n ℂ)ᴴ, isHermitian_gl_conj X.isHerm⟩
  refine ⟨Y, conj_mem_hadamardSymmetricHermLieAlg
    (triangleHolonomyUnit_mem_hadamardSymmetricMaxCompact hz hP hQ) hX, ?_⟩
  let W := hadamardGeodesicParallelTransport J Q 1 (hadamardGeodesicParallelTransport J P Q V)
  have hW_tri : (tangentSpaceCastModel J (1 : ComplexHadamard n) W).val = Y.val := by
    simp only [W, Y, k, hV_eq, triangle_holonomy_complexHadamard_eq P Q Z, Z,
      (tangentSpaceCastModel J (1 : ComplexHadamard n)).apply_symm_apply]
  rw [← show hadamardGeodesicParallelTransport J 1 Q W = hadamardGeodesicParallelTransport J P Q V
    from by simp only [W, ← hadamardGeodesicParallelTransport_symm J 1 Q,
      LinearIsometryEquiv.apply_symm_apply],
    tangentSpaceCastModel_hadamardGeodesicParallelTransport_one, hW_tri]

/-- **Asymptotic rays lemma**: for `G` self-adjoint and Zariski-closed, `g ∈ G`, and `X ∈ 𝔭`,
there exists `u ∈ K` such that `t ↦ hermConj g (exp_1 (t • X))` is asymptotic to
`t ↦ exp_1 (t • (u * X * uᴴ))`. -/
theorem exists_unitary_rayAsymptotic_hermConj {G : Subgroup (GL n ℂ)} [IsMatrixLieGroup G]
    (hsa : IsSelfAdjointSubgroup G) (hz : IsZariskiClosedGL G) {g : GL n ℂ} (hg : g ∈ G)
    {X : HermMatrix n} (hX : X ∈ hadamardSymmetricHermLieAlg G) :
    ∃ u ∈ hadamardSymmetricMaxCompact G,
      RayAsymptotic J
        ⟨hermConj g (1 : ComplexHadamard n), mfderiv J J (hermConj g) (1 : ComplexHadamard n)
            ((tangentSpaceCastModel J (1 : ComplexHadamard n)).symm X)⟩
        ⟨(1 : ComplexHadamard n), (tangentSpaceCastModel J (1 : ComplexHadamard n)).symm
            ⟨(u : Matrix n n ℂ) * X.val * (u : Matrix n n ℂ)ᴴ,
              isHermitian_gl_conj X.isHerm⟩⟩ := by
  let V_X := (tangentSpaceCastModel J (1 : ComplexHadamard n)).symm X
  let P := hermConj g (1 : ComplexHadamard n)
  let W := mfderiv J J (hermConj g) (1 : ComplexHadamard n) V_X
  have hP := hermConj_mem_hadamardSymmetricSet hsa hg (one_mem_hadamardSymmetricSet G)
  have hW_mat : (tangentSpaceCastModel J P W).val =
      (g : Matrix n n ℂ) * X.val * (g : Matrix n n ℂ)ᴴ := by
    simp only [W, P, V_X, mfderiv_hermConj,
      (tangentSpaceCastModel J (1 : ComplexHadamard n)).apply_symm_apply]
  obtain ⟨v, hv, H, _, hstar_g⟩ := hadamardSymmetric_polar_decomposition hsa hz (hsa.star_mem hg)
  let u₀ : GL n ℂ := star v
  have hu₀ := (isSelfAdjointSubgroup_hadamardSymmetricMaxCompact hsa).star_mem hv
  have hg_decomp : (g : Matrix n n ℂ) = H.mat * (u₀ : Matrix n n ℂ) := by
    have h1 := congrArg Matrix.conjTranspose hstar_g
    rw [Units.coe_star, star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_mul, H.isHermitian.eq] at h1
    simpa only [u₀, Units.coe_star, star_eq_conjTranspose] using h1
  let X_H := cfc Real.log H.mat
  have hP_sqrt : P.mat ^ (1 / 2 : ℝ) = H.mat := by
    have hu₀_u : (u₀ : Matrix n n ℂ) * (u₀ : Matrix n n ℂ)ᴴ = 1 := by
      simpa only [u₀, Units.coe_star, star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
        using mem_unitaryMatrixSubgroup_iff.mp ((mem_hadamardSymmetricMaxCompact_iff G v).mp hv).2
    have hP_mat : P.mat = NormedSpace.exp ((2 : ℝ) • X_H) := by
      rw [mat_hermConj, ComplexHadamard.mat_one, Matrix.mul_one, hg_decomp,
        Matrix.conjTranspose_mul, H.isHermitian.eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc (u₀ : Matrix n n ℂ), hu₀_u, Matrix.one_mul, ← H.posDef.exp_cfc_log,
        ← Matrix.exp_add_of_commute X_H X_H (Commute.refl X_H), ← two_smul ℝ X_H]
    have h2X_H : ((2 : ℝ) • X_H).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
        (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log H.mat)).eq]
    rw [hP_mat, h2X_H.posDef_exp.rpow_eq_exp_smul_cfc_log (1 / 2 : ℝ), h2X_H.cfc_log_exp,
      smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, H.posDef.exp_cfc_log]
  let X₀ : HermMatrix n :=
    ⟨(u₀ : Matrix n n ℂ) * X.val * (u₀ : Matrix n n ℂ)ᴴ, isHermitian_gl_conj X.isHerm⟩
  let Z₀ := (tangentSpaceCastModel J (1 : ComplexHadamard n)).symm X₀
  have hW_eq_PT : W = hadamardGeodesicParallelTransport J (1 : ComplexHadamard n) P Z₀ := by
    apply (tangentSpaceCastModel J P).injective; apply HermMatrix.ext
    rw [tangentSpaceCastModel_hadamardGeodesicParallelTransport_one, hW_mat, hg_decomp,
      Matrix.conjTranspose_mul, H.isHermitian.eq, hP_sqrt]
    simp only [Z₀, X₀, (tangentSpaceCastModel J (1 : ComplexHadamard n)).apply_symm_apply,
      Matrix.mul_assoc]
  have hasym : RayAsymptotic J ⟨P, W⟩ ⟨(1 : ComplexHadamard n), rayBoundaryEquivTangentSpace J
      (1 : ComplexHadamard n) (Quotient.mk (raySetoid J (ComplexHadamard n)) ⟨P, W⟩)⟩ :=
    (equivalence_rayAsymptotic J).symm
      (rayAsymptotic_rayBoundaryEquivTangentSpace J (1 : ComplexHadamard n) ⟨P, W⟩)
  let Φ : hadamardSymmetricMaxCompact G → TangentSpace J (1 : ComplexHadamard n) := fun u ↦
    (tangentSpaceCastModel J (1 : ComplexHadamard n)).symm ((hermMatrixHomeomorphSelfAdjoint n).symm
      ⟨(u.1 : Matrix n n ℂ) * X.val * (u.1 : Matrix n n ℂ)ᴴ,
        isHermitian_iff_isSelfAdjoint.mp (isHermitian_gl_conj X.isHerm)⟩)
  have hΦ_cont : Continuous Φ :=
    (tangentSpaceCastModel J (1 : ComplexHadamard n)).symm.continuous.comp
      ((hermMatrixHomeomorphSelfAdjoint n).symm.continuous.comp <| Continuous.subtype_mk
        (((Units.continuous_val.comp continuous_subtype_val).mul continuous_const).mul
          (Units.continuous_val.comp continuous_subtype_val).matrix_conjTranspose) _)
  let _ : CompactSpace (hadamardSymmetricMaxCompact G) :=
    isCompact_iff_compactSpace.mp hz.isCompact_hadamardSymmetricMaxCompact
  have hmem_range (t : ℝ) :
      hadamardGeodesicParallelTransport J (riemannianExp J (ComplexHadamard n) P (t • W))
        (1 : ComplexHadamard n) (hadamardGeodesicParallelTransport J P
          (riemannianExp J (ComplexHadamard n) P (t • W)) W) ∈ Set.range Φ := by
    let Q_t := riemannianExp J (ComplexHadamard n) P (t • W)
    have hQt_mem : Q_t ∈ HadamardSymmetricSet G := by
      have hiso := (hermConjRiemannianIsometry g).riemannianExp_mfderiv 1 (t • V_X)
      rw [coe_hermConjRiemannianIsometry g, map_smul] at hiso
      rw [show Q_t = hermConj g (riemannianExp J (ComplexHadamard n) 1 (t • V_X)) from hiso]
      refine hermConj_mem_hadamardSymmetricSet hsa hg ?_
      rw [show t • V_X = (tangentSpaceCastModel J (1 : ComplexHadamard n)).symm (t • X) from
        ((tangentSpaceCastModel J (1 : ComplexHadamard n)).symm.map_smul t X).symm]
      exact riemannianExp_one_mem_hadamardSymmetricSet (Submodule.smul_mem _ t hX)
    let k_t := triangleHolonomyUnit P Q_t
    refine ⟨⟨k_t * u₀, (hadamardSymmetricMaxCompact G).mul_mem
      (triangleHolonomyUnit_mem_hadamardSymmetricMaxCompact hz hP hQt_mem) hu₀⟩, ?_⟩
    apply (tangentSpaceCastModel J (1 : ComplexHadamard n)).injective; apply HermMatrix.ext
    have htri := triangle_holonomy_complexHadamard_eq P Q_t Z₀; rw [← hW_eq_PT] at htri
    dsimp only [Q_t] at htri
    have hZ₀ : ((tangentSpaceCastModel J (1 : ComplexHadamard n) Z₀).val : Matrix n n ℂ) =
        (u₀ : Matrix n n ℂ) * X.val * (u₀ : Matrix n n ℂ)ᴴ := by
      simp [Z₀, X₀]
    rw [htri, hZ₀]
    simp only [Φ, k_t, Units.val_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rfl
  obtain ⟨⟨u, hu⟩, hu_eq⟩ := (isCompact_range hΦ_cont).isClosed.mem_of_tendsto
    (tendsto_hadamardGeodesicParallelTransport_comp_of_asymptotic J hasym)
    (Filter.Eventually.of_forall hmem_range)
  rw [← hu_eq] at hasym; exact ⟨u, hu, hasym⟩

/-- **Asymptotic rays lemma (conjugate-transpose version)**: there exists
`u ∈ hadamardSymmetricMaxCompact G` such that `t ↦ hermConj (star g) (exp_1 (t • X))` is
asymptotic to `t ↦ exp_1 (t • (uᴴ * X * u))`. -/
theorem exists_unitary_rayAsymptotic_hermConj_conjTranspose {G : Subgroup (GL n ℂ)}
    [IsMatrixLieGroup G] (hsa : IsSelfAdjointSubgroup G) (hz : IsZariskiClosedGL G)
    {g : GL n ℂ} (hg : g ∈ G) {X : HermMatrix n} (hX : X ∈ hadamardSymmetricHermLieAlg G) :
    ∃ u ∈ hadamardSymmetricMaxCompact G,
      RayAsymptotic J
        ⟨hermConj (star g) (1 : ComplexHadamard n),
          mfderiv J J (hermConj (star g)) (1 : ComplexHadamard n)
            ((tangentSpaceCastModel J (1 : ComplexHadamard n)).symm X)⟩
        ⟨(1 : ComplexHadamard n), (tangentSpaceCastModel J (1 : ComplexHadamard n)).symm
            ⟨(u : Matrix n n ℂ)ᴴ * X.val * (u : Matrix n n ℂ),
              isHermitian_gl_conjTranspose_conj X.isHerm⟩⟩ := by
  obtain ⟨v, hv, hasym⟩ := exists_unitary_rayAsymptotic_hermConj hsa hz (hsa.star_mem hg) hX
  refine ⟨star v, (isSelfAdjointSubgroup_hadamardSymmetricMaxCompact hsa).star_mem hv, ?_⟩
  convert hasym using 4; simp [Units.coe_star, star_eq_conjTranspose]

/-- Distance-bounded form of `exists_unitary_rayAsymptotic_hermConj_conjTranspose`. -/
theorem exists_unitary_dist_hermConj_exp_le {G : Subgroup (GL n ℂ)} [IsMatrixLieGroup G]
    (hsa : IsSelfAdjointSubgroup G) (hz : IsZariskiClosedGL G) {g : GL n ℂ} (hg : g ∈ G)
    {X : HermMatrix n} (hX : X ∈ hadamardSymmetricHermLieAlg G) :
    ∃ u ∈ hadamardSymmetricMaxCompact G, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t →
      dist
        (hermConj (star g) (riemannianExp J (ComplexHadamard n) (1 : ComplexHadamard n)
          (t • (tangentSpaceCastModel J (1 : ComplexHadamard n)).symm X)))
        (riemannianExp J (ComplexHadamard n) (1 : ComplexHadamard n)
          (t • (tangentSpaceCastModel J (1 : ComplexHadamard n)).symm
            ⟨(u : Matrix n n ℂ)ᴴ * X.val * (u : Matrix n n ℂ),
              isHermitian_gl_conjTranspose_conj X.isHerm⟩)) ≤ C := by
  obtain ⟨u, hu, hasym⟩ := exists_unitary_rayAsymptotic_hermConj_conjTranspose hsa hz hg hX
  obtain ⟨C, hC⟩ := (rayAsymptotic_iff J).mp hasym
  refine ⟨u, hu, C, fun t ht ↦ ?_⟩
  have h1 := hC t ht; rw [RayPoint.eval_apply, RayPoint.eval_apply] at h1; dsimp only at h1
  have hiso := (hermConjRiemannianIsometry (star g)).riemannianExp_mfderiv 1
    (t • (tangentSpaceCastModel J (1 : ComplexHadamard n)).symm X)
  rw [coe_hermConjRiemannianIsometry (star g), map_smul] at hiso; rwa [hiso] at h1

end HadamardSymmetricSpace

/-! ### 4. Diagonal and Block-Diagonal Examples -/

section ConcreteExamples

/-- The subgroup of invertible diagonal matrices in `GL n 𝕂`. -/
def diagMatrixSubgroup (n 𝕂 : Type*) [Fintype n] [DecidableEq n] [CommRing 𝕂] :
    Subgroup (GL n 𝕂) where
  carrier := {g : GL n 𝕂 | ∀ i j : n, i ≠ j → (g : Matrix n n 𝕂) i j = 0}
  one_mem' _ _ h := Matrix.one_apply_ne h
  mul_mem' {a b} ha hb i j hij := by
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
    · exact mul_eq_zero_of_right _ (hb i j hij)
    · exact fun k _ hki ↦ mul_eq_zero_of_left (ha i k hki.symm) _
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
  inv_mem' {a} ha i j hij := by
    have ha_diag : (a : Matrix n n 𝕂) = Matrix.diagonal (fun k ↦ (a : Matrix n n 𝕂) k k) := by
      ext r c; by_cases hrc : r = c <;> simp [hrc, ha r c]
    have hmul (c : n) : (a : Matrix n n 𝕂) i i * ((a⁻¹ : GL n 𝕂) : Matrix n n 𝕂) i c =
        if i = c then 1 else 0 := by
      have h := congrFun (congrFun (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one] :
        (a : Matrix n n 𝕂) * ((a⁻¹ : GL n 𝕂) : Matrix n n 𝕂) = 1) i) c
      rw [ha_diag, Matrix.diagonal_mul] at h; simpa [Matrix.one_apply] using h
    have h1 : (a : Matrix n n 𝕂) i i * ((a⁻¹ : GL n 𝕂) : Matrix n n 𝕂) i i = 1 := by
      simpa using hmul i
    have h0 : (a : Matrix n n 𝕂) i i * ((a⁻¹ : GL n 𝕂) : Matrix n n 𝕂) i j = 0 := by
      simpa [hij] using hmul j
    rw [← one_mul (((a⁻¹ : GL n 𝕂) : Matrix n n 𝕂) i j), ← h1,
      mul_comm ((a : Matrix n n 𝕂) i i), mul_assoc, h0, mul_zero]

/-- Definitional unfolding of `Matrix.diagMatrixSubgroup`. -/
theorem diagMatrixSubgroup_def (n 𝕂 : Type*) [Fintype n] [DecidableEq n] [CommRing 𝕂] :
    (diagMatrixSubgroup n 𝕂 : Set (GL n 𝕂)) =
      {g : GL n 𝕂 | ∀ i j : n, i ≠ j → (g : Matrix n n 𝕂) i j = 0} := by rfl

/-- Membership characterization for `Matrix.diagMatrixSubgroup`. -/
@[simp]
theorem mem_diagMatrixSubgroup_iff {n 𝕂 : Type*} [Fintype n] [DecidableEq n] [CommRing 𝕂]
    {g : GL n 𝕂} :
    g ∈ diagMatrixSubgroup n 𝕂 ↔ ∀ i j : n, i ≠ j → (g : Matrix n n 𝕂) i j = 0 := by rfl

/-- `g ∈ diagMatrixSubgroup n 𝕂` iff `(g : Matrix n n 𝕂) = Matrix.diagonal d` for some `d`. -/
theorem mem_diagMatrixSubgroup_iff_exists_diagonal {n 𝕂 : Type*} [Fintype n] [DecidableEq n]
    [CommRing 𝕂] {g : GL n 𝕂} :
    g ∈ diagMatrixSubgroup n 𝕂 ↔ ∃ d : n → 𝕂, (g : Matrix n n 𝕂) = Matrix.diagonal d := by
  refine ⟨fun hg ↦ ⟨fun i ↦ (g : Matrix n n 𝕂) i i, ?_⟩,
    fun ⟨d, hd⟩ i j hij ↦ by rw [hd, Matrix.diagonal_apply_ne _ hij]⟩
  ext i j; by_cases hij : i = j <;> simp [hij, mem_diagMatrixSubgroup_iff.mp hg i j]

/-- The diagonal subgroup `diagMatrixSubgroup n 𝕂` over `[RCLike 𝕂]` is a matrix Lie group. -/
instance instIsMatrixLieGroupDiagMatrixSubgroup (n 𝕂 : Type*) [Fintype n] [DecidableEq n]
    [RCLike 𝕂] : IsMatrixLieGroup (diagMatrixSubgroup n 𝕂) := ⟨by
  have hval : Continuous (fun g : GL n 𝕂 ↦ (g : Matrix n n 𝕂)) := Units.continuous_val
  rw [show (diagMatrixSubgroup n 𝕂 : Set (GL n 𝕂)) = ⋂ p : {ij : n × n // ij.1 ≠ ij.2},
    (fun g : GL n 𝕂 ↦ (g : Matrix n n 𝕂) p.1.1 p.1.2) ⁻¹' {0} by
      ext g; simp [mem_diagMatrixSubgroup_iff]]
  exact isClosed_iInter fun p ↦ isClosed_singleton.preimage
    ((continuous_apply p.1.2).comp ((continuous_apply p.1.1).comp hval))⟩

/-- The diagonal subgroup `diagMatrixSubgroup n ℂ` is self-adjoint. -/
theorem isSelfAdjointSubgroup_diag {n : Type*} [Fintype n] [DecidableEq n] :
    IsSelfAdjointSubgroup (diagMatrixSubgroup n ℂ) := by
  rw [isSelfAdjointSubgroup_def]; intro g hg i j hij
  rw [Units.coe_star, star_eq_conjTranspose, Matrix.conjTranspose_apply,
    mem_diagMatrixSubgroup_iff.mp hg j i hij.symm, star_zero]

/-- The diagonal subgroup `diagMatrixSubgroup n ℂ` is Zariski-closed in `GL n ℂ`. -/
theorem isZariskiClosedGL_diag {n : Type*} [Fintype n] [DecidableEq n] :
    IsZariskiClosedGL (diagMatrixSubgroup n ℂ) := by
  refine isZariskiClosedGL_of_poly (MvPolynomial.X '' {ij : n × n | ij.1 ≠ ij.2}) ?_; ext g
  simp only [SetLike.mem_coe, mem_diagMatrixSubgroup_iff, Set.mem_ofPred_eq, Set.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, MvPolynomial.eval_X]
  exact ⟨fun h ⟨i, j⟩ hij ↦ h i j hij, fun h i j hij ↦ h (i, j) hij⟩

/-- Block-diagonal embedding `(∀ l, GL (m l) 𝕂) →* GL (Σ l, m l) 𝕂`. -/
def blockDiagGLHom {ι : Type*} (m : ι → Type*) [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)] (𝕂 : Type*) [CommRing 𝕂] :
    (∀ l, GL (m l) 𝕂) →* GL (Σ l, m l) 𝕂 where
  toFun g := Units.mkOfMulEqOne
    (Matrix.blockDiagonal' (fun l ↦ (g l : Matrix (m l) (m l) 𝕂)))
    (Matrix.blockDiagonal' (fun l ↦ (((g l)⁻¹ : GL (m l) 𝕂) : Matrix (m l) (m l) 𝕂))) (by
      have hmul : (fun l ↦ (g l : Matrix (m l) (m l) 𝕂) *
          (((g l)⁻¹ : GL (m l) 𝕂) : Matrix (m l) (m l) 𝕂)) = 1 := funext fun l ↦ by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]; rfl
      rw [← Matrix.blockDiagonal'_mul, hmul, Matrix.blockDiagonal'_one])
  map_one' := Units.ext <| by
    change Matrix.blockDiagonal' (fun l ↦ ((1 : GL (m l) 𝕂) : Matrix (m l) (m l) 𝕂)) = 1
    rw [show (fun l ↦ ((1 : GL (m l) 𝕂) : Matrix (m l) (m l) 𝕂)) = 1 from
      funext fun _ ↦ Units.val_one, Matrix.blockDiagonal'_one]
  map_mul' g h := Units.ext (by simp [← Matrix.blockDiagonal'_mul])

/-- Definitional unfolding of `Matrix.blockDiagGLHom`. -/
theorem blockDiagGLHom_def {ι : Type*} (m : ι → Type*) [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)] (𝕂 : Type*) [CommRing 𝕂]
    (g : ∀ l, GL (m l) 𝕂) :
    (blockDiagGLHom m 𝕂 g : Matrix (Σ l, m l) (Σ l, m l) 𝕂) =
      Matrix.blockDiagonal' (fun l ↦ (g l : Matrix (m l) (m l) 𝕂)) := by rfl

/-- Evaluating `Matrix.blockDiagGLHom` as a block-diagonal matrix. -/
@[simp]
theorem coe_blockDiagGLHom_apply {ι : Type*} (m : ι → Type*) [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)] (𝕂 : Type*) [CommRing 𝕂]
    (g : ∀ l, GL (m l) 𝕂) :
    (blockDiagGLHom m 𝕂 g : Matrix (Σ l, m l) (Σ l, m l) 𝕂) =
      Matrix.blockDiagonal' (fun l ↦ (g l : Matrix (m l) (m l) 𝕂)) := by rfl

private lemma eq_blockDiagonal'_of_offDiag_zero {ι : Type*} {m : ι → Type*} [DecidableEq ι]
    {𝕂 : Type*} [Zero 𝕂] (M : Matrix (Σ l, m l) (Σ l, m l) 𝕂)
    (hM : ∀ (l₁ l₂ : ι) (i : m l₁) (j : m l₂), l₁ ≠ l₂ → M ⟨l₁, i⟩ ⟨l₂, j⟩ = 0) :
    M = Matrix.blockDiagonal' (fun l ↦ Matrix.of fun i j ↦ M ⟨l, i⟩ ⟨l, j⟩) := by
  ext ⟨l₁, i⟩ ⟨l₂, j⟩; by_cases h : l₁ = l₂
  · subst h; rw [Matrix.blockDiagonal'_apply_eq, Matrix.of_apply]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h, hM l₁ l₂ i j h]

private lemma exists_blockDiagGLHom_eq {ι : Type*} {m : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)] {𝕂 : Type*} [CommRing 𝕂]
    (g : GL (Σ l, m l) 𝕂)
    (hg : ∀ (l₁ l₂ : ι) (i : m l₁) (j : m l₂), l₁ ≠ l₂ →
      (g : Matrix (Σ l, m l) (Σ l, m l) 𝕂) ⟨l₁, i⟩ ⟨l₂, j⟩ = 0) :
    ∃ f : ∀ l, GL (m l) 𝕂, blockDiagGLHom m 𝕂 f = g := by
  let A l := Matrix.of fun r s ↦ (g : Matrix (Σ l, m l) (Σ l, m l) 𝕂) ⟨l, r⟩ ⟨l, s⟩
  have hbd : (g : Matrix (Σ l, m l) (Σ l, m l) 𝕂) = Matrix.blockDiagonal' A :=
    eq_blockDiagonal'_of_offDiag_zero _ hg
  have hdet : IsUnit (∏ l, (A l).det) := by
    rw [← Matrix.det_blockDiagonal', ← hbd]; exact (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
  have hu l : IsUnit (A l) := (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun k ↦ (A k).det) (Finset.mem_univ l)) hdet)
  exact ⟨fun l ↦ (hu l).unit, Units.ext (by
    rw [coe_blockDiagGLHom_apply, hbd]
    exact congrArg Matrix.blockDiagonal' (funext fun l ↦ (hu l).unit_spec))⟩

/-- The block-diagonal subgroup of `GL (Σ l, m l) 𝕂` with block shapes `m : ι → Type*`. -/
def blockDiagSubgroup {ι : Type*} (m : ι → Type*) [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)] (𝕂 : Type*) [CommRing 𝕂] :
    Subgroup (GL (Σ l, m l) 𝕂) where
  carrier := {g : GL (Σ l, m l) 𝕂 | ∀ (l₁ l₂ : ι) (i : m l₁) (j : m l₂), l₁ ≠ l₂ →
    (g : Matrix (Σ l, m l) (Σ l, m l) 𝕂) ⟨l₁, i⟩ ⟨l₂, j⟩ = 0}
  one_mem' _ _ _ _ h := Matrix.one_apply_ne (fun heq ↦ h (congrArg Sigma.fst heq))
  mul_mem' {a b} ha hb l₁ l₂ i j h := by
    rw [Units.val_mul, eq_blockDiagonal'_of_offDiag_zero _ ha,
      eq_blockDiagonal'_of_offDiag_zero _ hb, ← Matrix.blockDiagonal'_mul]
    exact Matrix.blockDiagonal'_apply_ne _ _ _ h
  inv_mem' {a} ha l₁ l₂ i j h := by
    obtain ⟨f, rfl⟩ := exists_blockDiagGLHom_eq a ha
    rw [← map_inv, coe_blockDiagGLHom_apply, Matrix.blockDiagonal'_apply_ne _ _ _ h]

/-- Definitional unfolding of `Matrix.blockDiagSubgroup`. -/
theorem blockDiagSubgroup_def {ι : Type*} (m : ι → Type*) [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)] (𝕂 : Type*) [CommRing 𝕂] :
    (blockDiagSubgroup m 𝕂 : Set (GL (Σ l, m l) 𝕂)) = {g : GL (Σ l, m l) 𝕂 |
      ∀ (l₁ l₂ : ι) (i : m l₁) (j : m l₂), l₁ ≠ l₂ →
        (g : Matrix (Σ l, m l) (Σ l, m l) 𝕂) ⟨l₁, i⟩ ⟨l₂, j⟩ = 0} := by rfl

/-- Membership characterization for `Matrix.blockDiagSubgroup`. -/
@[simp]
theorem mem_blockDiagSubgroup_iff {ι : Type*} {m : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)] {𝕂 : Type*} [CommRing 𝕂]
    {g : GL (Σ l, m l) 𝕂} :
    g ∈ blockDiagSubgroup m 𝕂 ↔ ∀ (l₁ l₂ : ι) (i : m l₁) (j : m l₂), l₁ ≠ l₂ →
      (g : Matrix (Σ l, m l) (Σ l, m l) 𝕂) ⟨l₁, i⟩ ⟨l₂, j⟩ = 0 := by rfl

/-- `g ∈ blockDiagSubgroup m 𝕂` iff `(g : Matrix _ _ 𝕂) = Matrix.blockDiagonal' B` for some `B`. -/
theorem mem_blockDiagSubgroup_iff_exists_blockDiagonal' {ι : Type*} (m : ι → Type*) [Fintype ι]
    [DecidableEq ι] [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)] (𝕂 : Type*) [CommRing 𝕂]
    {g : GL (Σ l, m l) 𝕂} :
    g ∈ blockDiagSubgroup m 𝕂 ↔ ∃ B : ∀ l, Matrix (m l) (m l) 𝕂,
      (g : Matrix (Σ l, m l) (Σ l, m l) 𝕂) = Matrix.blockDiagonal' B :=
  ⟨fun hg ↦ ⟨_, eq_blockDiagonal'_of_offDiag_zero _ (mem_blockDiagSubgroup_iff.mp hg)⟩,
    fun ⟨B, hB⟩ ↦ mem_blockDiagSubgroup_iff.mpr fun _ _ _ _ h ↦ by
      rw [hB, Matrix.blockDiagonal'_apply_ne _ _ _ h]⟩

/-- The range of `blockDiagGLHom m 𝕂` equals `blockDiagSubgroup m 𝕂`. -/
theorem range_blockDiagGLHom {ι : Type*} (m : ι → Type*) [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)] (𝕂 : Type*) [CommRing 𝕂] :
    (blockDiagGLHom m 𝕂).range = blockDiagSubgroup m 𝕂 := by
  ext g; refine ⟨?_, fun hg ↦ exists_blockDiagGLHom_eq g (mem_blockDiagSubgroup_iff.mp hg)⟩
  rintro ⟨f, rfl⟩; rw [mem_blockDiagSubgroup_iff]; intro l₁ l₂ i j h
  rw [coe_blockDiagGLHom_apply, Matrix.blockDiagonal'_apply_ne _ _ _ h]

/-- The block-diagonal subgroup `blockDiagSubgroup m 𝕂` over `[RCLike 𝕂]` is a matrix Lie group. -/
instance instIsMatrixLieGroupBlockDiagSubgroup {ι : Type*} (m : ι → Type*) [Fintype ι]
    [DecidableEq ι] [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)] (𝕂 : Type*) [RCLike 𝕂] :
    IsMatrixLieGroup (blockDiagSubgroup m 𝕂) := ⟨by
  have hval : Continuous (fun g : GL (Σ l, m l) 𝕂 ↦ (g : Matrix (Σ l, m l) (Σ l, m l) 𝕂)) :=
    Units.continuous_val
  rw [show (blockDiagSubgroup m 𝕂 : Set (GL (Σ l, m l) 𝕂)) =
    ⋂ p : {ab : (Σ l, m l) × (Σ l, m l) // ab.1.1 ≠ ab.2.1},
      (fun g : GL (Σ l, m l) 𝕂 ↦ (g : Matrix (Σ l, m l) (Σ l, m l) 𝕂) p.1.1 p.1.2) ⁻¹' {0} by
    ext g; simp only [SetLike.mem_coe, mem_blockDiagSubgroup_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, Subtype.forall, Prod.forall]
    exact ⟨fun h ⟨_, _⟩ ⟨_, _⟩ ↦ h _ _ _ _, fun h _ _ _ _ ↦ h ⟨_, _⟩ ⟨_, _⟩⟩]
  exact isClosed_iInter fun p ↦ isClosed_singleton.preimage
    ((continuous_apply p.1.2).comp ((continuous_apply p.1.1).comp hval))⟩

/-- The block-diagonal subgroup `blockDiagSubgroup m ℂ` is self-adjoint. -/
theorem isSelfAdjointSubgroup_blockDiag {ι : Type*} (m : ι → Type*) [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)] :
    IsSelfAdjointSubgroup (blockDiagSubgroup m ℂ) := by
  rw [isSelfAdjointSubgroup_def]; intro g hg l₁ l₂ i j hne
  rw [Units.coe_star, star_eq_conjTranspose, Matrix.conjTranspose_apply,
    mem_blockDiagSubgroup_iff.mp hg l₂ l₁ j i hne.symm, star_zero]

/-- The block-diagonal subgroup `blockDiagSubgroup m ℂ` is Zariski-closed in `GL (Σ l, m l) ℂ`. -/
theorem isZariskiClosedGL_blockDiag {ι : Type*} (m : ι → Type*) [Fintype ι] [DecidableEq ι]
    [∀ l, Fintype (m l)] [∀ l, DecidableEq (m l)] :
    IsZariskiClosedGL (blockDiagSubgroup m ℂ) := by
  refine isZariskiClosedGL_of_poly
    (MvPolynomial.X '' {ab : (Σ l, m l) × (Σ l, m l) | ab.1.1 ≠ ab.2.1}) ?_; ext g
  simp only [SetLike.mem_coe, mem_blockDiagSubgroup_iff, Set.mem_ofPred_eq, Set.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, MvPolynomial.eval_X]
  exact ⟨fun h ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ h _ _ _ _, fun h _ _ _ _ ↦ h (⟨_, _⟩, ⟨_, _⟩)⟩

/-- Concrete witness for the `2 × 2` complex diagonal subgroup `diagMatrixSubgroup (Fin 2) ℂ`. -/
theorem diagMatrixSubgroup_fin_two_witness :
    let G := diagMatrixSubgroup (Fin 2) ℂ
    let X : HermMatrix (Fin 2) := ⟨Matrix.diagonal ![(1 : ℂ), 0],
      Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; fin_cases i <;> simp)⟩
    IsSelfAdjointSubgroup G ∧ IsZariskiClosedGL G ∧ X ∈ hadamardSymmetricHermLieAlg G ∧
      ComplexHadamard.mk ⟨NormedSpace.exp X.val, X.isHerm.posDef_exp.isHermitian⟩
        X.isHerm.posDef_exp ∈ HadamardSymmetricSet G := by
  intro G X; refine ⟨isSelfAdjointSubgroup_diag, isZariskiClosedGL_diag, ?_, ?_⟩
  · rw [mem_hadamardSymmetricHermLieAlg_iff]; intro t; rw [mem_diagMatrixSubgroup_iff]
    intro i j hij; dsimp only [X]; rw [coe_expGL, ← Matrix.diagonal_smul, Matrix.exp_diagonal,
      Pi.exp_def, Matrix.diagonal_apply_ne _ hij]
  · refine (mem_hadamardSymmetricSet_iff G _).mpr ⟨expGL X.val, ?_, by simp [coe_expGL]⟩
    rw [mem_diagMatrixSubgroup_iff]; intro i j hij; dsimp only [X]
    rw [coe_expGL, Matrix.exp_diagonal, Pi.exp_def, Matrix.diagonal_apply_ne _ hij]

/-- Concrete witness for the `(2, 1)` block-diagonal subgroup over `Fin 2`. -/
theorem blockDiagSubgroup_fin_two_witness :
    let m : Fin 2 → Type := fun l ↦ Fin (if l.1 = 0 then 2 else 1)
    let G := blockDiagSubgroup m ℂ
    let B : ∀ l, Matrix (m l) (m l) ℂ := fun l ↦
      Matrix.of fun i j ↦ if i.1 + j.1 = 1 then (1 : ℂ) else if l.1 = 1 then 1 else 0
    let X : HermMatrix (Σ l, m l) := ⟨Matrix.blockDiagonal' B, by
      rw [Matrix.IsHermitian, Matrix.blockDiagonal'_conjTranspose]; congr 1; funext l; ext i j
      simp only [B, Matrix.conjTranspose_apply, Matrix.of_apply, add_comm j.1 i.1,
        apply_ite star, star_one, star_zero]⟩
    IsSelfAdjointSubgroup G ∧ IsZariskiClosedGL G ∧ X ∈ hadamardSymmetricHermLieAlg G ∧
      ComplexHadamard.mk ⟨NormedSpace.exp X.val, X.isHerm.posDef_exp.isHermitian⟩
        X.isHerm.posDef_exp ∈ HadamardSymmetricSet G := by
  intro m G B X; refine ⟨isSelfAdjointSubgroup_blockDiag m, isZariskiClosedGL_blockDiag m, ?_, ?_⟩
  · rw [mem_hadamardSymmetricHermLieAlg_iff]; intro t; rw [mem_blockDiagSubgroup_iff]
    intro l₁ l₂ i j hne; rw [coe_expGL, ← Matrix.blockDiagonal'_smul, Matrix.exp_blockDiagonal',
      Matrix.blockDiagonal'_apply_ne _ _ _ hne]
  · refine (mem_hadamardSymmetricSet_iff G _).mpr ⟨expGL X.val, ?_, by simp [coe_expGL]⟩
    rw [mem_blockDiagSubgroup_iff]; intro l₁ l₂ i j hne
    rw [coe_expGL, Matrix.exp_blockDiagonal', Matrix.blockDiagonal'_apply_ne _ _ _ hne]

end ConcreteExamples

end Matrix

end
