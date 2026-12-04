/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.MatrixTriple

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Projection Compression, Decoupling Perturbation, and McKean–Singer

For a self-adjoint projection `P` commuting with `E.grading` and `E.dirac`-Lipschitz,
constructs the decoupling perturbation `V = (2 P - 1) [D, P]` (`decouplingPerturb`),
proves that `D + V` commutes with `P` while `P V P = 0`, shows `projChiralDirac E P`
coincides identically with that of `decoupledTriple E P`, establishes Fredholmness
(finite-dimensional kernel and cokernel), and proves the McKean–Singer supertrace identity
`hilbertTrace (E.grading * P * heatOp b₁ lam₁ t) = ((projChiralDirac E P).index : ℂ)`.
-/

public section
noncomputable section

open Complex Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace PaperLib
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule ComplexOrder Matrix lp

namespace TauCeti
namespace ConnesMoscovici

section EigenbasisIndependence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Eigenbasis independence of functional-calculus diagonal operators**: if `(b₁, lam₁)` and
`(b₂, lam₂)` are orthonormal eigenbases of the same self-adjoint operator `D`, then
`hilbertDiag b₁ (f ∘ lam₁) = hilbertDiag b₂ (f ∘ lam₂)` for bounded `f : ℝ → ℂ`. -/
theorem hilbertDiag_eq_of_same_dirac {κ₁ κ₂ : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (b₁ : HilbertBasis κ₁ ℂ H) (lam₁ : κ₁ → ℝ)
    (heig₁ : ∀ k, ∃ hk : b₁ k ∈ D.domain, D ⟨b₁ k, hk⟩ = (lam₁ k : ℂ) • b₁ k)
    (b₂ : HilbertBasis κ₂ ℂ H) (lam₂ : κ₂ → ℝ)
    (heig₂ : ∀ j, ∃ hj : b₂ j ∈ D.domain, D ⟨b₂ j, hj⟩ = (lam₂ j : ℂ) • b₂ j)
    (f : ℝ → ℂ) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    hilbertDiag b₁ (mkLinfty (fun k ↦ f (lam₁ k)) fun k ↦ hM (lam₁ k)) =
      hilbertDiag b₂ (mkLinfty (fun j ↦ f (lam₂ j)) fun j ↦ hM (lam₂ j)) := by
  refine ext_on_hilbertBasis b₁ fun k ↦ hilbertBasis_ext b₂ fun j ↦ ?_
  rw [hilbertDiag_apply_basis, mkLinfty_apply, inner_smul_right,
    inner_basis_hilbertDiag, mkLinfty_apply]
  by_cases hlam : lam₁ k = lam₂ j
  · rw [hlam]
  · obtain ⟨hk, hek⟩ := heig₁ k
    obtain ⟨hj, hej⟩ := heig₂ j
    have hsym := hD.isFormalAdjoint ⟨b₂ j, hj⟩ ⟨b₁ k, hk⟩
    rw [hek, hej, inner_smul_right, inner_smul_left] at hsym
    simp only [Complex.conj_ofReal] at hsym
    have hdiff : ((lam₁ k - lam₂ j : ℝ) : ℂ) * ⟪b₂ j, b₁ k⟫_ℂ = 0 := by
      push_cast; linear_combination -hsym
    have hne : ((lam₁ k - lam₂ j : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hlam)
    have h0 : ⟪b₂ j, b₁ k⟫_ℂ = 0 := (mul_eq_zero.mp hdiff).resolve_left hne
    rw [h0, mul_zero, mul_zero]

theorem heatOp_eq_of_same_dirac {κ₁ κ₂ : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (b₁ : HilbertBasis κ₁ ℂ H) (lam₁ : κ₁ → ℝ)
    (heig₁ : ∀ k, ∃ hk : b₁ k ∈ D.domain, D ⟨b₁ k, hk⟩ = (lam₁ k : ℂ) • b₁ k)
    (b₂ : HilbertBasis κ₂ ℂ H) (lam₂ : κ₂ → ℝ)
    (heig₂ : ∀ j, ∃ hj : b₂ j ∈ D.domain, D ⟨b₂ j, hj⟩ = (lam₂ j : ℂ) • b₂ j)
    {t : ℝ} (ht : 0 ≤ t) :
    heatOp b₁ lam₁ t = heatOp b₂ lam₂ t := by
  have hf : ∀ x : ℝ, ‖((Real.exp (-t * x ^ 2) : ℝ) : ℂ)‖ ≤ 1 := fun x ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  have h := hilbertDiag_eq_of_same_dirac hD b₁ lam₁ heig₁ b₂ lam₂ heig₂
    (fun x ↦ ((Real.exp (-t * x ^ 2) : ℝ) : ℂ)) hf
  have h1 : heatOp b₁ lam₁ t =
      hilbertDiag b₁
        (mkLinfty (fun k ↦ ((Real.exp (-t * lam₁ k ^ 2) : ℝ) : ℂ)) fun k ↦ hf _) :=
    ext_on_hilbertBasis b₁ fun k ↦ by
      rw [heatOp_apply_basis b₁ lam₁ ht, hilbertDiag_apply_basis, mkLinfty_apply]
  have h2 : heatOp b₂ lam₂ t =
      hilbertDiag b₂
        (mkLinfty (fun j ↦ ((Real.exp (-t * lam₂ j ^ 2) : ℝ) : ℂ)) fun j ↦ hf _) :=
    ext_on_hilbertBasis b₂ fun j ↦ by
      rw [heatOp_apply_basis b₂ lam₂ ht, hilbertDiag_apply_basis, mkLinfty_apply]
  rw [h1, h2, h]

theorem diracHeat_eq_of_same_dirac {κ₁ κ₂ : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (b₁ : HilbertBasis κ₁ ℂ H) (lam₁ : κ₁ → ℝ)
    (heig₁ : ∀ k, ∃ hk : b₁ k ∈ D.domain, D ⟨b₁ k, hk⟩ = (lam₁ k : ℂ) • b₁ k)
    (b₂ : HilbertBasis κ₂ ℂ H) (lam₂ : κ₂ → ℝ)
    (heig₂ : ∀ j, ∃ hj : b₂ j ∈ D.domain, D ⟨b₂ j, hj⟩ = (lam₂ j : ℂ) • b₂ j)
    {t : ℝ} (ht : 0 < t) :
    diracHeat b₁ lam₁ t = diracHeat b₂ lam₂ t := by
  have hf : ∀ x : ℝ, ‖((x * Real.exp (-t * x ^ 2) : ℝ) : ℂ)‖ ≤
      (1 + ((Nat.ceil ((1 : ℝ) / 2)).factorial : ℝ)) * t ^ (-(1 : ℝ) / 2) := fun x ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    simpa [Real.rpow_one] using abs_rpow_mul_exp_neg_sq_le (α := 1) zero_le_one ht x
  have h := hilbertDiag_eq_of_same_dirac hD b₁ lam₁ heig₁ b₂ lam₂ heig₂
    (fun x ↦ ((x * Real.exp (-t * x ^ 2) : ℝ) : ℂ)) hf
  have h1 : diracHeat b₁ lam₁ t =
      hilbertDiag b₁
        (mkLinfty (fun k ↦ ((lam₁ k * Real.exp (-t * lam₁ k ^ 2) : ℝ) : ℂ))
          fun k ↦ hf _) :=
    ext_on_hilbertBasis b₁ fun k ↦ by
      rw [diracHeat_apply_basis b₁ lam₁ ht, hilbertDiag_apply_basis, mkLinfty_apply]
  have h2 : diracHeat b₂ lam₂ t =
      hilbertDiag b₂
        (mkLinfty (fun j ↦ ((lam₂ j * Real.exp (-t * lam₂ j ^ 2) : ℝ) : ℂ))
          fun j ↦ hf _) :=
    ext_on_hilbertBasis b₂ fun j ↦ by
      rw [diracHeat_apply_basis b₂ lam₂ ht, hilbertDiag_apply_basis, mkLinfty_apply]
  rw [h1, h2, h]

/-- Any bounded operator `T` preserving `D.domain` and satisfying `D (T x) = T (D x)` commutes
with every functional-calculus diagonal operator `hilbertDiag b (f ∘ lam)`. -/
theorem hilbertDiag_commute_of_commute_dirac {κ : Type*} {D : H →ₗ.[ℂ] H}
    (hD : IsSelfAdjoint D) (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ D.domain, D ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {T : H →L[ℂ] H} (hTdom : ∀ x : D.domain, T x ∈ D.domain)
    (hTcomm : ∀ x : D.domain, D ⟨T x, hTdom x⟩ = T (D x))
    (f : ℝ → ℂ) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    T * hilbertDiag b (mkLinfty (fun k ↦ f (lam k)) fun k ↦ hM (lam k)) =
      hilbertDiag b (mkLinfty (fun k ↦ f (lam k)) fun k ↦ hM (lam k)) * T := by
  refine ext_on_hilbertBasis b fun k ↦ hilbertBasis_ext b fun j ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hilbertDiag_apply_basis, mkLinfty_apply,
    map_smul, inner_smul_right, inner_basis_hilbertDiag, mkLinfty_apply]
  by_cases hlam : lam k = lam j
  · rw [hlam]
  · obtain ⟨hk, hek⟩ := heig k
    obtain ⟨hj, hej⟩ := heig j
    have hsym := hD.isFormalAdjoint ⟨b j, hj⟩ ⟨T (b k), hTdom ⟨b k, hk⟩⟩
    rw [hTcomm ⟨b k, hk⟩, hek, map_smul, hej, inner_smul_right, inner_smul_left] at hsym
    simp only [Complex.conj_ofReal] at hsym
    have hdiff : ((lam k - lam j : ℝ) : ℂ) * ⟪b j, T (b k)⟫_ℂ = 0 := by
      push_cast; linear_combination -hsym
    have h0 : ⟪b j, T (b k)⟫_ℂ = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hlam))
    rw [h0, mul_zero, mul_zero]

/-- If `γ` preserves `D.domain` and anticommutes with `D`, then `γ` commutes (resp. anticommutes)
with `hilbertDiag b (f ∘ lam)` when `f` is even (resp. odd). -/
theorem hilbertDiag_grading_comm {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ D.domain, D ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {γ : H →L[ℂ] H} (hγdom : ∀ x : D.domain, γ x ∈ D.domain)
    (hγD : ∀ x : D.domain, D ⟨γ x, hγdom x⟩ = -γ (D x))
    (f : ℝ → ℂ) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) (s : ℂ)
    (hf : ∀ x, f (-x) = s * f x) :
    hilbertDiag b (mkLinfty (fun k ↦ f (lam k)) fun k ↦ hM (lam k)) * γ =
      s • (γ * hilbertDiag b (mkLinfty (fun k ↦ f (lam k)) fun k ↦ hM (lam k))) := by
  refine ext_on_hilbertBasis b fun k ↦ hilbertBasis_ext b fun j ↦ ?_
  rw [mul_apply_eq_comp, smul_apply, mul_apply_eq_comp, hilbertDiag_apply_basis, mkLinfty_apply,
    map_smul, inner_smul_right, inner_smul_right, inner_basis_hilbertDiag, mkLinfty_apply]
  by_cases hlam : lam j = -lam k
  · rw [hlam, hf, mul_assoc]
  · obtain ⟨hk, hek⟩ := heig k
    obtain ⟨hj, hej⟩ := heig j
    have hsym := hD.isFormalAdjoint ⟨b j, hj⟩ ⟨γ (b k), hγdom ⟨b k, hk⟩⟩
    rw [hγD ⟨b k, hk⟩, hek, map_smul, inner_neg_right, inner_smul_right, hej,
      inner_smul_left] at hsym
    simp only [Complex.conj_ofReal] at hsym
    have hsum : ((lam j + lam k : ℝ) : ℂ) * ⟪b j, γ (b k)⟫_ℂ = 0 := by
      push_cast; linear_combination hsym
    have hne : ((lam j + lam k : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (fun h ↦ hlam (eq_neg_of_add_eq_zero_left h))
    have h0 : ⟪b j, γ (b k)⟫_ℂ = 0 := (mul_eq_zero.mp hsum).resolve_left hne
    rw [h0, mul_zero, mul_zero, mul_zero]

end EigenbasisIndependence

section ProjectionCompression

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Positive chiral projection domain `{x ∈ E.dirac.domain | γ x = x ∧ P x = x}`. -/
@[expose] def projPlusDomain (E : EvenSpectralTriple A H) (P : H →L[ℂ] H) : Submodule ℂ H where
  carrier := {x | x ∈ E.dirac.domain ∧ E.grading x = x ∧ P x = x}
  zero_mem' := ⟨E.dirac.domain.zero_mem, map_zero _, map_zero _⟩
  add_mem' hx hy := ⟨E.dirac.domain.add_mem hx.1 hy.1, by simp [hx.2.1, hy.2.1],
    by simp [hx.2.2, hy.2.2]⟩
  smul_mem' c _ hx := ⟨E.dirac.domain.smul_mem c hx.1, by simp [hx.2.1], by simp [hx.2.2]⟩

@[simp] theorem mem_projPlusDomain_iff (E : EvenSpectralTriple A H) (P : H →L[ℂ] H) {x : H} :
    x ∈ projPlusDomain E P ↔ x ∈ E.dirac.domain ∧ E.grading x = x ∧ P x = x := Iff.rfl

/-- Negative chiral projection subspace `{y ∈ H | γ y = -y ∧ P y = y}`. -/
@[expose] def projMinusSpace (E : EvenSpectralTriple A H) (P : H →L[ℂ] H) : Submodule ℂ H where
  carrier := {y | E.grading y = -y ∧ P y = y}
  zero_mem' := ⟨by simp, map_zero _⟩
  add_mem' hx hy := ⟨by simp [hx.1, hy.1, add_comm], by simp [hx.2, hy.2]⟩
  smul_mem' c _ hx := ⟨by simp [hx.1], by simp [hx.2]⟩

@[simp] theorem mem_projMinusSpace_iff (E : EvenSpectralTriple A H) (P : H →L[ℂ] H) {y : H} :
    y ∈ projMinusSpace E P ↔ E.grading y = -y ∧ P y = y := Iff.rfl

/-- Compressed chiral Dirac operator `P D_+ P : projPlusDomain E P →ₗ[ℂ] projMinusSpace E P`. -/
def projChiralDirac (E : EvenSpectralTriple A H) (P : H →L[ℂ] H)
    (hP_idemp : P * P = P) (hγP : Commute E.grading P) :
    projPlusDomain E P →ₗ[ℂ] projMinusSpace E P where
  toFun x :=
    ⟨P (E.dirac ⟨x.1, x.2.1⟩), by
      refine ⟨?_, ?_⟩
      · have hcomm :
            E.grading (P (E.dirac ⟨x.1, x.2.1⟩)) = P (E.grading (E.dirac ⟨x.1, x.2.1⟩)) := by
          simpa [mul_apply_eq_comp] using DFunLike.congr_fun hγP.eq (E.dirac ⟨x.1, x.2.1⟩)
        have hdg := E.dirac_grading ⟨x.1, x.2.1⟩
        have hgx : (⟨E.grading x.1, E.grading_mem_domain ⟨x.1, x.2.1⟩⟩ : E.dirac.domain) =
            ⟨x.1, x.2.1⟩ := Subtype.ext x.2.2.1
        rw [hgx] at hdg
        rw [hcomm, ← neg_eq_iff_eq_neg.mpr hdg, map_neg]
      · simpa [mul_apply_eq_comp] using DFunLike.congr_fun hP_idemp (E.dirac ⟨x.1, x.2.1⟩)⟩
  map_add' x y := Subtype.ext (by
    change P (E.dirac.toFun (⟨x.1, x.2.1⟩ + ⟨y.1, y.2.1⟩)) = P (E.dirac.toFun ⟨x.1, x.2.1⟩) +
      P (E.dirac.toFun ⟨y.1, y.2.1⟩)
    rw [map_add, map_add])
  map_smul' c x := Subtype.ext (by
    change P (E.dirac.toFun (c • ⟨x.1, x.2.1⟩)) = c • P (E.dirac.toFun ⟨x.1, x.2.1⟩)
    rw [map_smul, map_smul])

@[simp] theorem projChiralDirac_apply_val (E : EvenSpectralTriple A H) (P : H →L[ℂ] H)
    (hP_idemp : P * P = P) (hγP : Commute E.grading P) (x : projPlusDomain E P) :
    (projChiralDirac E P hP_idemp hγP x : H) = P (E.dirac ⟨x.1, x.2.1⟩) := by
  rw [projChiralDirac]; rfl

/-- Decoupling perturbation `V = (2 P - 1) [D, P]` for an operator-Lipschitz projection `P`. -/
def decouplingPerturb (E : EvenSpectralTriple A H) (P : H →L[ℂ] H)
    (hP : E.dirac.IsOperatorLipschitz P) : H →L[ℂ] H :=
  ((2 : ℂ) • P - 1) * E.dirac.commutatorCLM E.dense_domain hP

theorem decouplingPerturb_def (E : EvenSpectralTriple A H) (P : H →L[ℂ] H)
    (hP : E.dirac.IsOperatorLipschitz P) :
    decouplingPerturb E P hP = ((2 : ℂ) • P - 1) * E.dirac.commutatorCLM E.dense_domain hP := by
  rw [decouplingPerturb]

omit [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A] [CompleteSpace H] in
private lemma two_smul_eq_add (T : H →L[ℂ] H) : (2 : ℂ) • T = T + T := by
  rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]

private lemma proj_mul_commutator_mul_proj (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP_idemp : P * P = P) (hP : E.dirac.IsOperatorLipschitz P) :
    P * E.dirac.commutatorCLM E.dense_domain hP * P = 0 := by
  set K := E.dirac.commutatorCLM E.dense_domain hP
  have hleib : K = K * P + P * K := by
    have h1 := E.dirac.commutatorCLM_mul E.dense_domain hP hP (hP.mul hP)
    have h2 : E.dirac.commutatorCLM E.dense_domain (hP.mul hP) = K :=
      LinearPMap.commutatorCLM_congr E.dense_domain (hP.mul hP) hP hP_idemp
    rw [h2] at h1; exact h1
  have hPKP : P * K * P = P * K * P + P * K * P := by
    calc P * K * P = P * (K * P + P * K) * P := by nth_rw 1 [hleib]
      _ = P * K * (P * P) + (P * P) * K * P := by noncomm_ring
      _ = P * K * P + P * K * P := by rw [hP_idemp]
  exact left_eq_add.mp hPKP

theorem isSelfAdjoint_decouplingPerturb (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP_sa : IsSelfAdjoint P) (hP_idemp : P * P = P) (hP : E.dirac.IsOperatorLipschitz P) :
    IsSelfAdjoint (decouplingPerturb E P hP) := by
  set K := E.dirac.commutatorCLM E.dense_domain hP
  have hleib : K = K * P + P * K := by
    have h1 := E.dirac.commutatorCLM_mul E.dense_domain hP hP (hP.mul hP)
    rwa [LinearPMap.commutatorCLM_congr E.dense_domain (hP.mul hP) hP hP_idemp] at h1
  have hKstar : star K = -K := by
    have h1 := E.dirac.commutatorCLM_star E.isSelfAdjoint_dirac hP (hP.star E.isSelfAdjoint_dirac)
    have h2 : E.dirac.commutatorCLM E.dense_domain (hP.star E.isSelfAdjoint_dirac) = K :=
      LinearPMap.commutatorCLM_congr E.dense_domain _ hP hP_sa.star_eq
    rw [h2] at h1
    exact neg_eq_iff_eq_neg.mp h1.symm
  rw [IsSelfAdjoint, decouplingPerturb, star_mul, hKstar, star_sub, star_smul, hP_sa.star_eq,
    star_one, star_ofNat, two_smul_eq_add]
  have hKP : K * P = K - P * K := eq_sub_of_add_eq hleib.symm
  calc -K * (P + P - 1) = -(K * P) - K * P + K := by noncomm_ring
    _ = -(K - P * K) - (K - P * K) + K := by rw [hKP]
    _ = (P + P - 1) * K := by noncomm_ring

theorem grading_mul_commutatorCLM (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hγP : Commute E.grading P) (hP : E.dirac.IsOperatorLipschitz P) :
    E.grading * E.dirac.commutatorCLM E.dense_domain hP =
      -(E.dirac.commutatorCLM E.dense_domain hP * E.grading) := by
  set K := E.dirac.commutatorCLM E.dense_domain hP
  have hEq : E.grading * K + K * E.grading = 0 := by
    have hfun : (E.grading * K + K * E.grading : H → H) = (0 : H →L[ℂ] H) := by
      refine Continuous.ext_on E.dense_domain (E.grading * K + K * E.grading).continuous
        continuous_const fun y hy ↦ ?_
      let x : E.dirac.domain := ⟨y, hy⟩
      change E.grading (K x) + K (E.grading x) = 0
      rw [E.dirac.commutatorCLM_apply_coe E.dense_domain hP x,
        E.dirac.commutatorCLM_apply_coe E.dense_domain hP ⟨E.grading x, E.grading_mem_domain x⟩,
        map_sub]
      have hPx :
          (⟨P (E.grading x), hP.map_mem_domain ⟨E.grading x, E.grading_mem_domain x⟩⟩ :
            E.dirac.domain) =
          ⟨E.grading (P x), E.grading_mem_domain ⟨P x, hP.map_mem_domain x⟩⟩ :=
        Subtype.ext (by simpa [mul_apply_eq_comp] using DFunLike.congr_fun hγP.eq.symm x.1)
      have hPDx : P (E.grading (E.dirac x)) = E.grading (P (E.dirac x)) := by
        simpa [mul_apply_eq_comp] using DFunLike.congr_fun hγP.eq.symm (E.dirac x)
      rw [hPx, E.dirac_grading ⟨P x, hP.map_mem_domain x⟩, E.dirac_grading x, map_neg, hPDx]
      abel
    exact ContinuousLinearMap.ext fun y ↦ congrFun hfun y
  exact eq_neg_of_add_eq_zero_left hEq

theorem grading_mul_decouplingPerturb (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hγP : Commute E.grading P) (hP : E.dirac.IsOperatorLipschitz P) :
    E.grading * decouplingPerturb E P hP = -(decouplingPerturb E P hP * E.grading) := by
  rw [decouplingPerturb, ← mul_assoc,
    show E.grading * ((2 : ℂ) • P - 1) = ((2 : ℂ) • P - 1) * E.grading by
      rw [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, hγP.eq],
    mul_assoc, grading_mul_commutatorCLM E hγP hP, mul_neg, mul_assoc]

theorem proj_mul_decouplingPerturb_mul_proj (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP_idemp : P * P = P) (hP : E.dirac.IsOperatorLipschitz P) :
    P * decouplingPerturb E P hP * P = 0 := by
  rw [decouplingPerturb, two_smul_eq_add]
  calc P * ((P + P - 1) * E.dirac.commutatorCLM E.dense_domain hP) * P
      = (P * P + P * P - P) * E.dirac.commutatorCLM E.dense_domain hP * P := by noncomm_ring
    _ = P * E.dirac.commutatorCLM E.dense_domain hP * P := by rw [hP_idemp]; noncomm_ring
    _ = 0 := proj_mul_commutator_mul_proj E hP_idemp hP

theorem commutator_decouplingPerturb_proj (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP_idemp : P * P = P) (hP : E.dirac.IsOperatorLipschitz P) :
    decouplingPerturb E P hP * P - P * decouplingPerturb E P hP =
      -E.dirac.commutatorCLM E.dense_domain hP := by
  set K := E.dirac.commutatorCLM E.dense_domain hP
  have hleib : K = K * P + P * K := by
    have h1 := E.dirac.commutatorCLM_mul E.dense_domain hP hP (hP.mul hP)
    rwa [LinearPMap.commutatorCLM_congr E.dense_domain (hP.mul hP) hP hP_idemp] at h1
  have h0 : P * K * P = 0 := proj_mul_commutator_mul_proj E hP_idemp hP
  rw [decouplingPerturb, two_smul_eq_add]
  calc (P + P - 1) * K * P - P * ((P + P - 1) * K)
      = P * K * P + P * K * P - K * P - (P * P + P * P - P) * K := by noncomm_ring
    _ = -(K * P + P * K) := by rw [h0, hP_idemp]; noncomm_ring
    _ = -K := by rw [← hleib]

/-- Along the linear path `D_s = D + s V`, `[D_s, P] = (1 - s) [D, P]`. -/
theorem commutatorCLM_vadd_smul_decouplingPerturb (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP_idemp : P * P = P) (hP : E.dirac.IsOperatorLipschitz P) (s : ℝ) :
    let V := decouplingPerturb E P hP
    let Ds := ((s • V : H →L[ℂ] H) : H →ₗ[ℂ] H) +ᵥ E.dirac
    Ds.commutatorCLM E.dense_domain (hP.vadd (s • V)) =
      ((1 - s : ℝ) : ℂ) • E.dirac.commutatorCLM E.dense_domain hP := by
  intro V Ds
  have h1 := E.dirac.commutatorCLM_vadd (s • V) E.dense_domain hP (hP.vadd (s • V))
  change Ds.commutatorCLM E.dense_domain (hP.vadd (s • V)) = _
  rw [h1, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    commutator_decouplingPerturb_proj E hP_idemp hP, smul_neg, ← Complex.coe_smul]
  rw [show ((1 - s : ℝ) : ℂ) = 1 - (s : ℂ) by push_cast; rfl, sub_smul, one_smul, sub_eq_add_neg]

/-- The decoupled even spectral triple `E_1 = E.perturb V` whose Dirac operator `D + V` commutes
with `P`. -/
@[expose] def decoupledTriple (E : EvenSpectralTriple A H) (P : H →L[ℂ] H)
    (hP_sa : IsSelfAdjoint P) (hP_idemp : P * P = P) (hγP : Commute E.grading P)
    (hP : E.dirac.IsOperatorLipschitz P) : EvenSpectralTriple A H :=
  E.perturb (decouplingPerturb E P hP)
    (isSelfAdjoint_decouplingPerturb E hP_sa hP_idemp hP)
    (grading_mul_decouplingPerturb E hγP hP)

/-- `D_1 = D + V` commutes strictly with `P` on `D_1.domain = D.domain`. -/
theorem decoupledTriple_dirac_comm_proj (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP_sa : IsSelfAdjoint P) (hP_idemp : P * P = P) (hγP : Commute E.grading P)
    (hP : E.dirac.IsOperatorLipschitz P)
    (x : (decoupledTriple E P hP_sa hP_idemp hγP hP).dirac.domain) :
    (decoupledTriple E P hP_sa hP_idemp hγP hP).dirac ⟨P x, hP.map_mem_domain x⟩ =
      P ((decoupledTriple E P hP_sa hP_idemp hγP hP).dirac x) := by
  have hcomm1 := commutatorCLM_vadd_smul_decouplingPerturb E hP_idemp hP 1
  simp only [sub_self, Complex.ofReal_zero, zero_smul, one_smul] at hcomm1
  have h1 := (decoupledTriple E P hP_sa hP_idemp hγP hP).dirac.commutatorCLM_apply_coe
    E.dense_domain (hP.vadd (decouplingPerturb E P hP)) x
  have hzero : (decoupledTriple E P hP_sa hP_idemp hγP hP).dirac.commutatorCLM E.dense_domain
      (hP.vadd (decouplingPerturb E P hP)) = 0 :=
    hcomm1
  rw [hzero, zero_apply] at h1
  exact sub_eq_zero.mp h1.symm

/-- `projChiralDirac` of `decoupledTriple` is identical to `projChiralDirac E P`
(since `P V P = 0`). -/
theorem projChiralDirac_decoupledTriple_eq (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP_sa : IsSelfAdjoint P) (hP_idemp : P * P = P) (hγP : Commute E.grading P)
    (hP : E.dirac.IsOperatorLipschitz P) :
    projChiralDirac (decoupledTriple E P hP_sa hP_idemp hγP hP) P hP_idemp hγP =
      projChiralDirac E P hP_idemp hγP := by
  apply LinearMap.ext; intro x; apply Subtype.ext
  change P ((decouplingPerturb E P hP) x.1 + E.dirac ⟨x.1, x.2.1⟩) = P (E.dirac ⟨x.1, x.2.1⟩)
  rw [map_add]
  have hPVP : P (decouplingPerturb E P hP x.1) = 0 := by
    have h0 := DFunLike.congr_fun (proj_mul_decouplingPerturb_mul_proj E hP_idemp hP) x.1
    simpa only [mul_apply_eq_comp, zero_apply, x.2.2.2] using h0
  rw [hPVP, zero_add]

/-- Kernel projection `kerProj b lam` onto `ker D` via diagonal operator `1_{lam k = 0}`. -/
def kerProj {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) : H →L[ℂ] H :=
  hilbertDiag b (mkLinfty (fun k ↦ if lam k = 0 then (1 : ℂ) else 0) (M := 1) fun k ↦ by
    split_ifs <;> simp)

@[simp] theorem kerProj_apply_basis {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (k : κ) :
    kerProj b lam (b k) = (if lam k = 0 then (1 : ℂ) else 0) • b k := by
  rw [kerProj, hilbertDiag_apply_basis, mkLinfty_apply]

@[simp] theorem inner_basis_kerProj {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (k : κ) (x : H) :
    ⟪b k, kerProj b lam x⟫_ℂ = (if lam k = 0 then (1 : ℂ) else 0) * ⟪b k, x⟫_ℂ := by
  rw [kerProj, inner_basis_hilbertDiag, mkLinfty_apply]

/-- Trace of any finite-rank orthogonal projection `Q` equals `Module.finrank ℂ (range Q)`. -/
theorem hilbertTrace_of_isOrthogonalProjection {κ : Type*} (b : HilbertBasis κ ℂ H)
    {Q : H →L[ℂ] H} (hQ_sa : IsSelfAdjoint Q) (hQ_idemp : Q * Q = Q)
    (hQ_fin : FiniteDimensional ℂ (LinearMap.range (Q : H →ₗ[ℂ] H))) :
    hilbertTrace Q = (Module.finrank ℂ (LinearMap.range (Q : H →ₗ[ℂ] H)) : ℂ) := by
  set W : Submodule ℂ H := LinearMap.range (Q : H →ₗ[ℂ] H)
  let e : OrthonormalBasis (Fin (Module.finrank ℂ W)) ℂ W := stdOrthonormalBasis ℂ W
  let T : Fin (Module.finrank ℂ W) → (H →L[ℂ] H) :=
    fun i ↦ (innerSL ℂ (e i : H)).smulRight (e i : H)
  have hQ_eq : Q = ∑ i : Fin (Module.finrank ℂ W), T i := by
    ext x
    rw [sum_apply]
    have hmem : Q x ∈ W := ⟨x, rfl⟩
    have hrepr := congrArg Subtype.val (e.sum_repr ⟨Q x, hmem⟩)
    rw [Submodule.coe_sum] at hrepr
    dsimp only at hrepr
    rw [← hrepr]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Submodule.coe_smul, e.repr_apply_apply]
    change ⟪(e i : H), Q x⟫_ℂ • (e i : H) = ⟪(e i : H), x⟫_ℂ • (e i : H)
    congr 1
    rw [← ContinuousLinearMap.adjoint_inner_left,
      show Q.adjoint = Q from
        (ContinuousLinearMap.star_eq_adjoint (A := Q)).symm.trans hQ_sa.star_eq]
    obtain ⟨y, hy⟩ := (e i).2
    have hQe : Q (e i : H) = (e i : H) := by
      rw [← hy]; exact DFunLike.congr_fun hQ_idemp y
    rw [hQe]
  have hT_tc : ∀ i, IsTraceClass (T i) := fun i ↦ by
    refine isTraceClass_of_finiteDimensional_range ?_
    have hle : LinearMap.range ((T i : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤ Submodule.span ℂ {(e i : H)} := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    exact Submodule.finiteDimensional_of_le hle
  have hT_tr : ∀ i, hilbertTrace (T i) = 1 := fun i ↦ by
    rw [← operatorTraceOn_eq_hilbertTrace (hT_tc i) b, operatorTraceOn_def]
    have hterm : ∀ k : κ, ⟪b k, T i (b k)⟫_ℂ =
        ⟪b.repr (e i : H) k, b.repr (e i : H) k⟫_ℂ := fun k ↦ by
      simp only [T, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right,
        HilbertBasis.repr_apply_apply, RCLike.inner_apply, inner_conj_symm]
      ring
    simp_rw [hterm]
    have hpar := b.repr.inner_map_map (e i : H) (e i : H)
    rw [lp.inner_eq_tsum] at hpar
    have hnorm1 : ‖(e i : H)‖ = 1 := e.orthonormal.1 i
    rw [hpar, inner_self_eq_norm_sq_to_K, hnorm1]; simp
  rw [hQ_eq, hilbertTrace_sum _ fun i _ ↦ hT_tc i]
  simp [hT_tr]

/-- **Fredholmness and McKean–Singer formula at the decoupled operator `D_1 = D + V`**:
if `(b₁, lam₁)` is an orthonormal eigenbasis of `D_1 = (decoupledTriple E P ...).dirac` with
finite kernel and `s`-summable eigenvalues, then `projChiralDirac E P` has finite-dimensional
kernel and cokernel, and for every `t > 0`,
`hilbertTrace (E.grading * P * heatOp b₁ lam₁ t) = ((projChiralDirac E P ...).index : ℂ)`. -/
theorem fredholm_and_mckeanSinger_decoupled (E : EvenSpectralTriple A H) {P : H →L[ℂ] H}
    (hP_sa : IsSelfAdjoint P) (hP_idemp : P * P = P) (hγP : Commute E.grading P)
    (hP : E.dirac.IsOperatorLipschitz P)
    {κ : Type*} (b₁ : HilbertBasis κ ℂ H) (lam₁ : κ → ℝ)
    (heig₁ : ∀ k, ∃ hk : b₁ k ∈ (decoupledTriple E P hP_sa hP_idemp hγP hP).dirac.domain,
      (decoupledTriple E P hP_sa hP_idemp hγP hP).dirac ⟨b₁ k, hk⟩ = (lam₁ k : ℂ) • b₁ k)
    (hfin₁ : {k : κ | lam₁ k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm₁ : Summable (fun k : κ ↦ if lam₁ k = 0 then (0 : ℝ) else |lam₁ k| ^ (-s))) :
    FiniteDimensional ℂ (LinearMap.ker (projChiralDirac E P hP_idemp hγP)) ∧
    FiniteDimensional ℂ
      (projMinusSpace E P ⧸ LinearMap.range (projChiralDirac E P hP_idemp hγP)) ∧
    ∀ {t : ℝ}, 0 < t →
      hilbertTrace (E.grading * P * heatOp b₁ lam₁ t) =
        ((projChiralDirac E P hP_idemp hγP).index : ℂ) := by
  classical
  set E₁ := decoupledTriple E P hP_sa hP_idemp hγP hP
  set D₁ := E₁.dirac
  have hD₁_sa : IsSelfAdjoint D₁ := E₁.isSelfAdjoint_dirac
  have hP_dom : ∀ x : D₁.domain, P x ∈ D₁.domain := fun x ↦ hP.map_mem_domain x
  have hP_comm : ∀ x : D₁.domain, D₁ ⟨P x, hP_dom x⟩ = P (D₁ x) :=
    decoupledTriple_dirac_comm_proj E hP_sa hP_idemp hγP hP
  have hγ_dom : ∀ x : D₁.domain, E.grading x ∈ D₁.domain := E₁.grading_mem_domain
  have hγ_D₁ : ∀ x : D₁.domain, D₁ ⟨E.grading x, hγ_dom x⟩ = -E.grading (D₁ x) := E₁.dirac_grading
  -- Spectral gap `δ > 0` for nonzero eigenvalues of `D₁`, yielding bounded pseudoinverse `D₁⁺`.
  have hsmall_fin : {k : κ | lam₁ k ≠ 0 ∧ |lam₁ k| ≤ 1}.Finite := by
    have htend := hsumm₁.tendsto_cofinite_zero
    have hev : ∀ᶠ k in cofinite,
        (if lam₁ k = 0 then (0 : ℝ) else |lam₁ k| ^ (-s)) < 1 :=
      htend.eventually (gt_mem_nhds zero_lt_one)
    refine (Filter.mem_cofinite.mp hev).subset fun k hk ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, hk.1, ite_false]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (abs_pos.mpr hk.1) hk.2 (neg_nonpos.mpr hs)
  have hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ k : κ, lam₁ k ≠ 0 → δ ≤ |lam₁ k| := by
    by_cases hne : hsmall_fin.toFinset.Nonempty
    · obtain ⟨k₀, hk₀, hmin⟩ := hsmall_fin.toFinset.exists_min_image (fun k ↦ |lam₁ k|) hne
      have hk₀' := hsmall_fin.mem_toFinset.mp hk₀
      refine ⟨|lam₁ k₀|, abs_pos.mpr hk₀'.1, fun k hk ↦ ?_⟩
      by_cases hle1 : |lam₁ k| ≤ 1
      · exact hmin k (hsmall_fin.mem_toFinset.mpr ⟨hk, hle1⟩)
      · exact hk₀'.2.trans (le_of_not_ge hle1)
    · refine ⟨1, zero_lt_one, fun k hk ↦ ?_⟩
      by_contra hlt
      exact hne ⟨k, hsmall_fin.mem_toFinset.mpr ⟨hk, le_of_not_ge hlt⟩⟩
  obtain ⟨δ, hδ, hgap_le⟩ := hgap
  let pinvFn : ℝ → ℂ := fun x ↦ if x = 0 then 0 else ((x : ℂ)⁻¹)
  have hpinv_bd : ∀ k : κ, ‖pinvFn (lam₁ k)‖ ≤ δ⁻¹ := fun k ↦ by
    dsimp [pinvFn]
    split_ifs with hk
    · simp only [norm_zero, inv_nonneg]; exact hδ.le
    · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
      exact inv_anti₀ hδ (hgap_le k hk)
  let pinv : H →L[ℂ] H := hilbertDiag b₁ (mkLinfty (fun k ↦ pinvFn (lam₁ k)) hpinv_bd)
  let K0 : H →L[ℂ] H := kerProj b₁ lam₁
  -- Commutation properties of `K0`, `pinv`, `heatOp`, `diracHeat` with `P` and `E.grading`.
  have hK0_P : P * K0 = K0 * P :=
    hilbertDiag_commute_of_commute_dirac hD₁_sa b₁ lam₁ heig₁ hP_dom hP_comm
      (fun x ↦ if x = 0 then (1 : ℂ) else 0) (M := 1) (fun x ↦ by split_ifs <;> simp)
  have hK0_γ : K0 * E.grading = E.grading * K0 := by
    have h := hilbertDiag_grading_comm hD₁_sa b₁ lam₁ heig₁ hγ_dom hγ_D₁
      (fun x ↦ if x = 0 then (1 : ℂ) else 0) (M := 1) (fun x ↦ by split_ifs <;> simp) 1
      (fun x ↦ by simp)
    simpa [K0, kerProj] using h
  have hpinv_P : P * pinv = pinv * P := by
    let g : ℝ → ℂ := fun x ↦ if |x| < δ then 0 else ((x : ℂ)⁻¹)
    have hg_bd : ∀ x : ℝ, ‖g x‖ ≤ δ⁻¹ := fun x ↦ by
      dsimp [g]; split_ifs with hx
      · simp only [norm_zero, inv_nonneg]; exact hδ.le
      · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
        exact inv_anti₀ hδ (le_of_not_gt hx)
    have hpeq : pinv = hilbertDiag b₁ (mkLinfty (fun k ↦ g (lam₁ k)) fun k ↦ hg_bd _) := by
      refine ext_on_hilbertBasis b₁ fun k ↦ ?_
      rw [hilbertDiag_apply_basis, hilbertDiag_apply_basis, mkLinfty_apply, mkLinfty_apply]
      congr 1; dsimp [pinvFn, g]
      by_cases hk : lam₁ k = 0
      · simp [hk, hδ]
      · have hnot : ¬(|lam₁ k| < δ) := not_lt.mpr (hgap_le k hk)
        simp [hk, hnot]
    rw [hpeq]
    exact hilbertDiag_commute_of_commute_dirac hD₁_sa b₁ lam₁ heig₁ hP_dom hP_comm g hg_bd
  have hpinv_γ : pinv * E.grading = -(E.grading * pinv) := by
    let g : ℝ → ℂ := fun x ↦ if |x| < δ then 0 else ((x : ℂ)⁻¹)
    have hg_bd : ∀ x : ℝ, ‖g x‖ ≤ δ⁻¹ := fun x ↦ by
      dsimp [g]; split_ifs with hx
      · simp only [norm_zero, inv_nonneg]; exact hδ.le
      · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
        exact inv_anti₀ hδ (le_of_not_gt hx)
    have hpeq : pinv = hilbertDiag b₁ (mkLinfty (fun k ↦ g (lam₁ k)) fun k ↦ hg_bd _) := by
      refine ext_on_hilbertBasis b₁ fun k ↦ ?_
      rw [hilbertDiag_apply_basis, hilbertDiag_apply_basis, mkLinfty_apply, mkLinfty_apply]
      congr 1; dsimp [pinvFn, g]
      by_cases hk : lam₁ k = 0
      · simp [hk, hδ]
      · have hnot : ¬(|lam₁ k| < δ) := not_lt.mpr (hgap_le k hk)
        simp [hk, hnot]
    rw [hpeq]
    have h := hilbertDiag_grading_comm hD₁_sa b₁ lam₁ heig₁ hγ_dom hγ_D₁ g hg_bd (-1)
      (fun x ↦ by dsimp [g]; rw [abs_neg]; split_ifs <;> simp)
    simpa using h
  -- `K0` is a finite-rank orthogonal projection onto `ker D₁`.
  have hK0_sa : IsSelfAdjoint K0 := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    refine hilbertDiag_adjoint b₁ _ _ fun k ↦ ?_
    simp only [mkLinfty_apply]; split_ifs <;> simp
  have hK0_idemp : K0 * K0 = K0 := ext_on_hilbertBasis b₁ fun k ↦ by
    rw [mul_apply_eq_comp, kerProj_apply_basis]
    by_cases hk : lam₁ k = 0 <;> simp [K0, hk]
  have hK0_fin : FiniteDimensional ℂ (LinearMap.range (K0 : H →ₗ[ℂ] H)) := by
    have hle : LinearMap.range (K0 : H →ₗ[ℂ] H) ≤ Submodule.span ℂ (b₁ '' {k | lam₁ k = 0}) := by
      rintro _ ⟨x, rfl⟩
      have hrepr : K0 x = ∑ k ∈ hfin₁.toFinset, ⟪b₁ k, x⟫_ℂ • b₁ k := by
        refine hilbertBasis_ext b₁ fun j ↦ ?_
        rw [inner_basis_kerProj, inner_sum]
        by_cases hj : lam₁ j = 0
        · rw [Finset.sum_eq_single j]
          · simp [hj, b₁.orthonormal.1 j]
          · intro k _ hkj; rw [inner_smul_right, b₁.orthonormal.2 (Ne.symm hkj), mul_zero]
          · intro hnot; exact absurd (hfin₁.mem_toFinset.mpr hj) hnot
        · simp only [hj, ite_false, zero_mul]
          refine (Finset.sum_eq_zero fun k hk ↦ ?_).symm
          have hkj : j ≠ k := fun heq ↦ hj (heq ▸ hfin₁.mem_toFinset.mp hk)
          rw [inner_smul_right, b₁.orthonormal.2 hkj, mul_zero]
      change K0 x ∈ Submodule.span ℂ (b₁ '' {k | lam₁ k = 0})
      rw [hrepr]
      exact Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨k, hfin₁.mem_toFinset.mp hk, rfl⟩)
    have hspan_fin : FiniteDimensional ℂ (Submodule.span ℂ (b₁ '' {k | lam₁ k = 0})) :=
      FiniteDimensional.span_of_finite ℂ (hfin₁.image b₁)
    exact Submodule.finiteDimensional_of_le hle
  -- `K0 x = x ↔ x ∈ D₁.domain ∧ D₁ x = 0`.
  have hK0_mem_dom : ∀ z : H, K0 z = z → ∃ hz : z ∈ D₁.domain, D₁ ⟨z, hz⟩ = 0 := by
    intro z hz
    have hsum_z : z = ∑ k ∈ hfin₁.toFinset, ⟪b₁ k, z⟫_ℂ • b₁ k := by
      have hKz : K0 z = ∑ k ∈ hfin₁.toFinset, ⟪b₁ k, z⟫_ℂ • b₁ k := by
        refine hilbertBasis_ext b₁ fun j ↦ ?_
        rw [inner_basis_kerProj, inner_sum]
        by_cases hj : lam₁ j = 0
        · rw [Finset.sum_eq_single j]
          · simp [hj, b₁.orthonormal.1 j]
          · intro k _ hkj; rw [inner_smul_right, b₁.orthonormal.2 (Ne.symm hkj), mul_zero]
          · intro hnot; exact absurd (hfin₁.mem_toFinset.mpr hj) hnot
        · simp only [hj, ite_false, zero_mul]
          refine (Finset.sum_eq_zero fun k hk ↦ ?_).symm
          have hkj : j ≠ k := fun heq ↦ hj (heq ▸ hfin₁.mem_toFinset.mp hk)
          rw [inner_smul_right, b₁.orthonormal.2 hkj, mul_zero]
      exact hz.symm.trans hKz
    have hmem : z ∈ D₁.domain := by
      rw [hsum_z]
      exact Submodule.sum_mem _ fun k _ ↦ D₁.domain.smul_mem _ (heig₁ k).1
    refine ⟨hmem, ?_⟩
    have hsub : (⟨z, hmem⟩ : D₁.domain) =
        ∑ k ∈ hfin₁.toFinset, ⟪b₁ k, z⟫_ℂ • (⟨b₁ k, (heig₁ k).1⟩ : D₁.domain) :=
      Subtype.ext (by rw [Submodule.coe_sum]; simp_rw [Submodule.coe_smul]; exact hsum_z)
    change D₁.toFun ⟨z, hmem⟩ = 0
    rw [hsub, map_sum]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [map_smul]
    change ⟪b₁ k, z⟫_ℂ • D₁ ⟨b₁ k, (heig₁ k).1⟩ = 0
    rw [(heig₁ k).2, hfin₁.mem_toFinset.mp hk]; simp
  have hK0_of_ker : ∀ x : D₁.domain, D₁ x = 0 → K0 x = x := fun x hx ↦
    hilbertBasis_ext b₁ fun k ↦ by
      rw [inner_basis_kerProj]
      by_cases hk : lam₁ k = 0
      · simp [hk]
      · simp only [hk, ite_false, zero_mul]
        obtain ⟨hbk, hek⟩ := heig₁ k
        have hsym := hD₁_sa.isFormalAdjoint ⟨b₁ k, hbk⟩ x
        rw [hx, hek, inner_zero_right, inner_smul_left, Complex.conj_ofReal] at hsym
        exact ((mul_eq_zero.mp hsym).resolve_left (Complex.ofReal_ne_zero.mpr hk)).symm
  -- Pseudoinverse right-inverse property on `ker K0`.
  have hpinv_inv : ∀ y : H, K0 y = 0 →
      ∃ hx : pinv y ∈ D₁.domain, D₁ ⟨pinv y, hx⟩ = y := by
    intro y hy0
    have hinner : ∀ u : D₁.domain, ⟪pinv y, D₁ u⟫_ℂ = ⟪y, u⟫_ℂ := fun u ↦ by
      rw [← b₁.repr.inner_map_map (pinv y) (D₁ u), ← b₁.repr.inner_map_map y u,
        lp.inner_eq_tsum, lp.inner_eq_tsum]
      refine tsum_congr fun k ↦ ?_
      simp only [HilbertBasis.repr_apply_apply, RCLike.inner_apply]
      rw [inner_basis_hilbertDiag, mkLinfty_apply]
      obtain ⟨hbk, hek⟩ := heig₁ k
      have hsym := hD₁_sa.isFormalAdjoint ⟨b₁ k, hbk⟩ u
      rw [hek, inner_smul_left, Complex.conj_ofReal] at hsym
      rw [← hsym]
      by_cases hk : lam₁ k = 0
      · have hyk : ⟪b₁ k, y⟫_ℂ = 0 := by
          have := congrArg (fun w ↦ ⟪b₁ k, w⟫_ℂ) hy0
          simpa [K0, inner_basis_kerProj, hk] using this
        simp [pinvFn, hk, hyk]
      · simp only [pinvFn, hk, ite_false, map_mul, map_inv₀, Complex.conj_ofReal]
        have hne : (lam₁ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
        field_simp [hne]
    have hcont : Continuous ((innerₛₗ ℂ (pinv y)).comp D₁.toFun) := by
      have heq : ((innerₛₗ ℂ (pinv y)).comp D₁.toFun : D₁.domain → ℂ) =
          fun u : D₁.domain ↦ ⟪y, (u : H)⟫_ℂ := funext fun u ↦ hinner u
      rw [heq]
      exact continuous_const.inner continuous_subtype_val
    have hmem_adj : pinv y ∈ (_root_.LinearPMap.adjoint D₁).domain :=
      (_root_.LinearPMap.mem_adjoint_domain_iff (T := D₁) (pinv y)).mpr hcont
    have hmem : pinv y ∈ D₁.domain := by
      rwa [_root_.LinearPMap.isSelfAdjoint_def.mp hD₁_sa] at hmem_adj
    refine ⟨hmem, ?_⟩
    refine hilbertBasis_ext b₁ fun k ↦ ?_
    obtain ⟨hbk, hek⟩ := heig₁ k
    have hsym := hD₁_sa.isFormalAdjoint ⟨pinv y, hmem⟩ ⟨b₁ k, hbk⟩
    have h1 := hinner ⟨b₁ k, hbk⟩
    have h2 : ⟪D₁ ⟨pinv y, hmem⟩, b₁ k⟫_ℂ = ⟪y, b₁ k⟫_ℂ := by rw [hsym, h1]
    simpa [inner_conj_symm] using congrArg star h2
  -- Define chiral kernel projections `Q_+` and `Q_-`.
  let Qp : H →L[ℂ] H := ((2⁻¹ : ℂ) • (1 + E.grading)) * P * K0
  let Qm : H →L[ℂ] H := ((2⁻¹ : ℂ) • (1 - E.grading)) * P * K0
  have h_sa_mul : ∀ {X Y : H →L[ℂ] H},
      IsSelfAdjoint X → IsSelfAdjoint Y → X * Y = Y * X → IsSelfAdjoint (X * Y) :=
    fun hX hY hXY ↦ by rw [IsSelfAdjoint, star_mul, hX.star_eq, hY.star_eq, hXY]
  have hQp_sa : IsSelfAdjoint Qp := by
    have h1 : IsSelfAdjoint ((2⁻¹ : ℂ) • (1 + E.grading)) := by
      rw [IsSelfAdjoint, star_smul, star_add, star_one, E.isSelfAdjoint_grading.star_eq]
      simp
    have hcomm1 : ((2⁻¹ : ℂ) • (1 + E.grading)) * P = P * ((2⁻¹ : ℂ) • (1 + E.grading)) := by
      rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hγP.eq]
    have hcomm2 : (((2⁻¹ : ℂ) • (1 + E.grading)) * P) * K0 =
        K0 * (((2⁻¹ : ℂ) • (1 + E.grading)) * P) := by
      have hKγ : ((2⁻¹ : ℂ) • (1 + E.grading)) * K0 = K0 * ((2⁻¹ : ℂ) • (1 + E.grading)) := by
        rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hK0_γ]
      rw [mul_assoc, hK0_P, ← mul_assoc, hKγ, mul_assoc]
    exact h_sa_mul (h_sa_mul h1 hP_sa hcomm1) hK0_sa hcomm2
  have hQm_sa : IsSelfAdjoint Qm := by
    have h1 : IsSelfAdjoint ((2⁻¹ : ℂ) • (1 - E.grading)) := by
      rw [IsSelfAdjoint, star_smul, star_sub, star_one, E.isSelfAdjoint_grading.star_eq]
      simp
    have hcomm1 : ((2⁻¹ : ℂ) • (1 - E.grading)) * P = P * ((2⁻¹ : ℂ) • (1 - E.grading)) := by
      rw [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hγP.eq]
    have hcomm2 : (((2⁻¹ : ℂ) • (1 - E.grading)) * P) * K0 =
        K0 * (((2⁻¹ : ℂ) • (1 - E.grading)) * P) := by
      have hKγ : ((2⁻¹ : ℂ) • (1 - E.grading)) * K0 = K0 * ((2⁻¹ : ℂ) • (1 - E.grading)) := by
        rw [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hK0_γ]
      rw [mul_assoc, hK0_P, ← mul_assoc, hKγ, mul_assoc]
    exact h_sa_mul (h_sa_mul h1 hP_sa hcomm1) hK0_sa hcomm2
  have hγ_plus : ((2⁻¹ : ℂ) • (1 + E.grading)) * ((2⁻¹ : ℂ) • (1 + E.grading)) =
      (2⁻¹ : ℂ) • (1 + E.grading) := by
    rw [smul_mul_smul_comm, mul_add, add_mul, add_mul, one_mul, mul_one, one_mul,
      E.grading_mul_grading]
    have h2 : (1 + E.grading) + (E.grading + 1) = (2 : ℂ) • (1 + E.grading) := by
      rw [two_smul_eq_add]; abel
    rw [h2, smul_smul]; norm_num
  have hγ_minus : ((2⁻¹ : ℂ) • (1 - E.grading)) * ((2⁻¹ : ℂ) • (1 - E.grading)) =
      (2⁻¹ : ℂ) • (1 - E.grading) := by
    rw [smul_mul_smul_comm, mul_sub, sub_mul, sub_mul, one_mul, mul_one, one_mul,
      E.grading_mul_grading]
    have h2 : (1 - E.grading) - (E.grading - 1) = (2 : ℂ) • (1 - E.grading) := by
      rw [two_smul_eq_add]; abel
    rw [h2, smul_smul]; norm_num
  have hQp_idemp : Qp * Qp = Qp := by
    dsimp only [Qp]
    have h1 : K0 * ((2⁻¹ : ℂ) • (1 + E.grading)) = ((2⁻¹ : ℂ) • (1 + E.grading)) * K0 := by
      rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, hK0_γ]
    have h2 : P * ((2⁻¹ : ℂ) • (1 + E.grading)) = ((2⁻¹ : ℂ) • (1 + E.grading)) * P := by
      rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, hγP.eq]
    calc ((2⁻¹ : ℂ) • (1 + E.grading)) * P * K0 * (((2⁻¹ : ℂ) • (1 + E.grading)) * P * K0)
        = ((2⁻¹ : ℂ) • (1 + E.grading)) * P * (K0 * ((2⁻¹ : ℂ) • (1 + E.grading))) * P * K0 := by
            simp only [mul_assoc]
      _ = ((2⁻¹ : ℂ) • (1 + E.grading)) * (P * ((2⁻¹ : ℂ) • (1 + E.grading))) * (K0 * P) * K0 := by
            rw [h1]; simp only [mul_assoc]
      _ = (((2⁻¹ : ℂ) • (1 + E.grading)) * ((2⁻¹ : ℂ) • (1 + E.grading))) *
            (P * P) * (K0 * K0) := by
            rw [h2, ← hK0_P]; simp only [mul_assoc]
      _ = ((2⁻¹ : ℂ) • (1 + E.grading)) * P * K0 := by rw [hγ_plus, hP_idemp, hK0_idemp]
  have hQm_idemp : Qm * Qm = Qm := by
    dsimp only [Qm]
    have h1 : K0 * ((2⁻¹ : ℂ) • (1 - E.grading)) = ((2⁻¹ : ℂ) • (1 - E.grading)) * K0 := by
      rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul, hK0_γ]
    have h2 : P * ((2⁻¹ : ℂ) • (1 - E.grading)) = ((2⁻¹ : ℂ) • (1 - E.grading)) * P := by
      rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul, hγP.eq]
    calc ((2⁻¹ : ℂ) • (1 - E.grading)) * P * K0 * (((2⁻¹ : ℂ) • (1 - E.grading)) * P * K0)
        = ((2⁻¹ : ℂ) • (1 - E.grading)) * P * (K0 * ((2⁻¹ : ℂ) • (1 - E.grading))) * P * K0 := by
            simp only [mul_assoc]
      _ = ((2⁻¹ : ℂ) • (1 - E.grading)) * (P * ((2⁻¹ : ℂ) • (1 - E.grading))) * (K0 * P) * K0 := by
            rw [h1]; simp only [mul_assoc]
      _ = (((2⁻¹ : ℂ) • (1 - E.grading)) * ((2⁻¹ : ℂ) • (1 - E.grading))) *
            (P * P) * (K0 * K0) := by
            rw [h2, ← hK0_P]; simp only [mul_assoc]
      _ = ((2⁻¹ : ℂ) • (1 - E.grading)) * P * K0 := by rw [hγ_minus, hP_idemp, hK0_idemp]
  have hQp_fin : FiniteDimensional ℂ (LinearMap.range (Qp : H →ₗ[ℂ] H)) := by
    have hle : LinearMap.range (Qp : H →ₗ[ℂ] H) ≤ LinearMap.range (K0 : H →ₗ[ℂ] H) := by
      rintro _ ⟨x, rfl⟩
      have hcomm : Qp = K0 * (((2⁻¹ : ℂ) • (1 + E.grading)) * P) := by
        dsimp [Qp]
        rw [mul_assoc, hK0_P, ← mul_assoc,
          show ((2⁻¹ : ℂ) • (1 + E.grading)) * K0 = K0 * ((2⁻¹ : ℂ) • (1 + E.grading)) by
            rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hK0_γ],
          mul_assoc]
      rw [hcomm]; exact ⟨(((2⁻¹ : ℂ) • (1 + E.grading)) * P) x, rfl⟩
    exact Submodule.finiteDimensional_of_le hle
  have hQm_fin : FiniteDimensional ℂ (LinearMap.range (Qm : H →ₗ[ℂ] H)) := by
    have hle : LinearMap.range (Qm : H →ₗ[ℂ] H) ≤ LinearMap.range (K0 : H →ₗ[ℂ] H) := by
      rintro _ ⟨x, rfl⟩
      have hcomm : Qm = K0 * (((2⁻¹ : ℂ) • (1 - E.grading)) * P) := by
        dsimp [Qm]
        rw [mul_assoc, hK0_P, ← mul_assoc,
          show ((2⁻¹ : ℂ) • (1 - E.grading)) * K0 = K0 * ((2⁻¹ : ℂ) • (1 - E.grading)) by
            rw [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hK0_γ],
          mul_assoc]
      rw [hcomm]; exact ⟨(((2⁻¹ : ℂ) • (1 - E.grading)) * P) x, rfl⟩
    exact Submodule.finiteDimensional_of_le hle
  -- Characterize `range Qp` and `range Qm`.
  have hmem_Qp : ∀ z : H, z ∈ LinearMap.range (Qp : H →ₗ[ℂ] H) ↔
      K0 z = z ∧ E.grading z = z ∧ P z = z := by
    intro z
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · have hcomm : K0 * Qp = Qp := by
          dsimp [Qp]
          have hKγ : K0 * ((2⁻¹ : ℂ) • (1 + E.grading)) = ((2⁻¹ : ℂ) • (1 + E.grading)) * K0 := by
            rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, hK0_γ]
          calc K0 * (((2⁻¹ : ℂ) • (1 + E.grading)) * P * K0)
              = (K0 * ((2⁻¹ : ℂ) • (1 + E.grading))) * P * K0 := by simp only [mul_assoc]
            _ = ((2⁻¹ : ℂ) • (1 + E.grading)) * (K0 * P) * K0 := by
                rw [hKγ]; simp only [mul_assoc]
            _ = ((2⁻¹ : ℂ) • (1 + E.grading)) * P * (K0 * K0) := by
                rw [← hK0_P]; simp only [mul_assoc]
            _ = ((2⁻¹ : ℂ) • (1 + E.grading)) * P * K0 := by rw [hK0_idemp]
        simpa [mul_apply_eq_comp] using DFunLike.congr_fun hcomm x
      · have hcomm : E.grading * Qp = Qp := by
          dsimp [Qp]
          rw [← mul_assoc, ← mul_assoc,
            show E.grading * ((2⁻¹ : ℂ) • (1 + E.grading)) = (2⁻¹ : ℂ) • (1 + E.grading) by
              rw [mul_smul_comm, mul_add, mul_one, E.grading_mul_grading, add_comm]]
        simpa [mul_apply_eq_comp] using DFunLike.congr_fun hcomm x
      · have hcomm : P * Qp = Qp := by
          dsimp [Qp]
          have hPγ : P * ((2⁻¹ : ℂ) • (1 + E.grading)) = ((2⁻¹ : ℂ) • (1 + E.grading)) * P := by
            rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, hγP.eq]
          calc P * (((2⁻¹ : ℂ) • (1 + E.grading)) * P * K0)
              = (P * ((2⁻¹ : ℂ) • (1 + E.grading))) * P * K0 := by simp only [mul_assoc]
            _ = ((2⁻¹ : ℂ) • (1 + E.grading)) * (P * P) * K0 := by rw [hPγ]; simp only [mul_assoc]
            _ = ((2⁻¹ : ℂ) • (1 + E.grading)) * P * K0 := by rw [hP_idemp]
        simpa [mul_apply_eq_comp] using DFunLike.congr_fun hcomm x
    · rintro ⟨hK, hγ, hPz⟩
      refine ⟨z, ?_⟩
      change ((2⁻¹ : ℂ) • (1 + E.grading)) (P (K0 z)) = z
      rw [hK, hPz, smul_apply, add_apply, one_apply_eq_self, hγ, ← two_smul ℂ z,
        smul_smul]; norm_num
  have hmem_Qm : ∀ z : H, z ∈ LinearMap.range (Qm : H →ₗ[ℂ] H) ↔
      K0 z = z ∧ E.grading z = -z ∧ P z = z := by
    intro z
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · have hcomm : K0 * Qm = Qm := by
          dsimp [Qm]
          have hKγ : K0 * ((2⁻¹ : ℂ) • (1 - E.grading)) = ((2⁻¹ : ℂ) • (1 - E.grading)) * K0 := by
            rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul, hK0_γ]
          calc K0 * (((2⁻¹ : ℂ) • (1 - E.grading)) * P * K0)
              = (K0 * ((2⁻¹ : ℂ) • (1 - E.grading))) * P * K0 := by simp only [mul_assoc]
            _ = ((2⁻¹ : ℂ) • (1 - E.grading)) * (K0 * P) * K0 := by
                rw [hKγ]; simp only [mul_assoc]
            _ = ((2⁻¹ : ℂ) • (1 - E.grading)) * P * (K0 * K0) := by
                rw [← hK0_P]; simp only [mul_assoc]
            _ = ((2⁻¹ : ℂ) • (1 - E.grading)) * P * K0 := by rw [hK0_idemp]
        simpa [mul_apply_eq_comp] using DFunLike.congr_fun hcomm x
      · have hcomm : E.grading * Qm = -Qm := by
          dsimp [Qm]
          rw [← mul_assoc, ← mul_assoc,
            show E.grading * ((2⁻¹ : ℂ) • (1 - E.grading)) = -((2⁻¹ : ℂ) • (1 - E.grading)) by
              rw [mul_smul_comm, mul_sub, mul_one, E.grading_mul_grading, ← smul_neg, neg_sub],
            neg_mul, neg_mul]
        simpa [mul_apply_eq_comp] using DFunLike.congr_fun hcomm x
      · have hcomm : P * Qm = Qm := by
          dsimp [Qm]
          have hPγ : P * ((2⁻¹ : ℂ) • (1 - E.grading)) = ((2⁻¹ : ℂ) • (1 - E.grading)) * P := by
            rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul, hγP.eq]
          calc P * (((2⁻¹ : ℂ) • (1 - E.grading)) * P * K0)
              = (P * ((2⁻¹ : ℂ) • (1 - E.grading))) * P * K0 := by simp only [mul_assoc]
            _ = ((2⁻¹ : ℂ) • (1 - E.grading)) * (P * P) * K0 := by rw [hPγ]; simp only [mul_assoc]
            _ = ((2⁻¹ : ℂ) • (1 - E.grading)) * P * K0 := by rw [hP_idemp]
        simpa [mul_apply_eq_comp] using DFunLike.congr_fun hcomm x
    · rintro ⟨hK, hγ, hPz⟩
      refine ⟨z, ?_⟩
      change ((2⁻¹ : ℂ) • (1 - E.grading)) (P (K0 z)) = z
      rw [hK, hPz, smul_apply, sub_apply, one_apply_eq_self, hγ, sub_neg_eq_add,
        ← two_smul ℂ z, smul_smul]; norm_num
  -- Identify `ker (projChiralDirac E₁ P)` with `range Qp`.
  let T₁ := projChiralDirac E₁ P hP_idemp hγP
  have hT₁_eq : T₁ = projChiralDirac E P hP_idemp hγP :=
    projChiralDirac_decoupledTriple_eq E hP_sa hP_idemp hγP hP
  have hT₁_val : ∀ x : projPlusDomain E₁ P, (T₁ x : H) = D₁ ⟨x.1, x.2.1⟩ := fun x ↦ by
    change P (D₁ ⟨x.1, x.2.1⟩) = D₁ ⟨x.1, x.2.1⟩
    rw [← hP_comm ⟨x.1, x.2.1⟩]
    congr 1; exact Subtype.ext x.2.2.2
  let eKer : LinearMap.ker T₁ ≃ₗ[ℂ] LinearMap.range (Qp : H →ₗ[ℂ] H) :=
    { toFun := fun x ↦ ⟨x.1.1, (hmem_Qp x.1.1).mpr
        ⟨hK0_of_ker ⟨x.1.1, x.1.2.1⟩ (by rw [← hT₁_val x.1, x.2]; rfl), x.1.2.2.1, x.1.2.2.2⟩⟩
      invFun := fun z ↦
        let hz := (hmem_Qp z.1).mp z.2
        let hdom := hK0_mem_dom z.1 hz.1
        ⟨⟨z.1, hdom.1, hz.2.1, hz.2.2⟩, Subtype.ext (by rw [hT₁_val]; exact hdom.2)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  -- Identify `projMinusSpace E₁ P ⧸ range T₁` with `range Qm` via `y ↦ K0 y`.
  let φCok : projMinusSpace E₁ P →ₗ[ℂ] LinearMap.range (Qm : H →ₗ[ℂ] H) :=
    { toFun := fun y ↦ ⟨K0 y.1, (hmem_Qm (K0 y.1)).mpr
        ⟨by simpa [mul_apply_eq_comp] using DFunLike.congr_fun hK0_idemp y.1,
          by
            have h1 := DFunLike.congr_fun hK0_γ y.1
            simp only [mul_apply_eq_comp] at h1
            have hyγ : E.grading y.1 = -y.1 := y.2.1
            rw [← h1, hyγ, map_neg],
          by
            have h1 := DFunLike.congr_fun hK0_P y.1
            simp only [mul_apply_eq_comp] at h1
            rw [h1, y.2.2]⟩⟩
      map_add' := fun u v ↦ Subtype.ext (map_add K0 u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul K0 c u.1) }
  have hφ_surj : Function.Surjective φCok := fun z ↦ by
    have hz := (hmem_Qm z.1).mp z.2
    exact ⟨⟨z.1, hz.2.1, hz.2.2⟩, Subtype.ext hz.1⟩
  have hφ_ker : LinearMap.ker φCok = LinearMap.range T₁ := by
    ext y
    constructor
    · intro hy
      have hy0 : K0 y.1 = 0 := congrArg Subtype.val hy
      obtain ⟨hx_dom, hx_eq⟩ := hpinv_inv y.1 hy0
      have hx_γ : E.grading (pinv y.1) = pinv y.1 := by
        have h1 := DFunLike.congr_fun hpinv_γ y.1
        simp only [mul_apply_eq_comp, neg_apply] at h1
        have hyγ : E.grading y.1 = -y.1 := y.2.1
        rw [hyγ, map_neg] at h1
        exact neg_inj.mp h1.symm
      have hx_P : P (pinv y.1) = pinv y.1 := by
        have h1 := DFunLike.congr_fun hpinv_P y.1
        simp only [mul_apply_eq_comp] at h1
        rw [h1, y.2.2]
      exact ⟨⟨pinv y.1, hx_dom, hx_γ, hx_P⟩, Subtype.ext (by rw [hT₁_val]; exact hx_eq)⟩
    · rintro ⟨x, rfl⟩
      apply Subtype.ext
      change K0 (T₁ x : H) = 0
      rw [hT₁_val x]
      refine hilbertBasis_ext b₁ fun k ↦ ?_
      rw [inner_basis_kerProj, inner_zero_right]
      by_cases hk : lam₁ k = 0
      · obtain ⟨hbk, hek⟩ := heig₁ k
        have hsym := hD₁_sa.isFormalAdjoint ⟨b₁ k, hbk⟩ ⟨x.1, x.2.1⟩
        rw [hek, hk, Complex.ofReal_zero, zero_smul, inner_zero_left] at hsym
        rw [← hsym, mul_zero]
      · simp [hk]
  let eCok : (projMinusSpace E₁ P ⧸ LinearMap.range T₁) ≃ₗ[ℂ] LinearMap.range (Qm : H →ₗ[ℂ] H) :=
    (Submodule.quotEquivOfEq _ _ hφ_ker.symm).trans (φCok.quotKerEquivOfSurjective hφ_surj)
  have hker_fin : FiniteDimensional ℂ (LinearMap.ker (projChiralDirac E P hP_idemp hγP)) := by
    rw [← hT₁_eq]; exact eKer.symm.finiteDimensional
  have hcok_fin : FiniteDimensional ℂ
      (projMinusSpace E P ⧸ LinearMap.range (projChiralDirac E P hP_idemp hγP)) := by
    rw [← hT₁_eq]; exact eCok.symm.finiteDimensional
  refine ⟨hker_fin, hcok_fin, fun {t} ht ↦ ?_⟩
  -- McKean–Singer: split `heatOp b₁ lam₁ t = (heatOp b₁ lam₁ t - K0) + K0`.
  have htc_heat : IsTraceClass (heatOp b₁ lam₁ t) := isTraceClass_heatOp b₁ lam₁ hfin₁ hs hsumm₁ ht
  have htc_K0 : IsTraceClass K0 := isTraceClass_of_finiteDimensional_range hK0_fin
  have hsplit : E.grading * P * heatOp b₁ lam₁ t =
      E.grading * P * (heatOp b₁ lam₁ t - K0) + (Qp - Qm) := by
    have hdiff : Qp - Qm = E.grading * P * K0 := by
      dsimp only [Qp, Qm]
      rw [← sub_mul, ← sub_mul, ← smul_sub]
      have h2 : (2⁻¹ : ℂ) • ((1 + E.grading) - (1 - E.grading)) = E.grading := by
        rw [show (1 + E.grading) - (1 - E.grading) = (2 : ℂ) • E.grading by
          rw [two_smul_eq_add]; abel, smul_smul]; norm_num
      rw [h2]
    rw [hdiff, mul_sub, sub_add_cancel]
  have htc_Qp : IsTraceClass Qp := isTraceClass_of_finiteDimensional_range hQp_fin
  have htc_Qm : IsTraceClass Qm := isTraceClass_of_finiteDimensional_range hQm_fin
  -- Show `hilbertTrace (E.grading * P * (heatOp b₁ lam₁ t - K0)) = 0` via `A * B` anticommutation.
  have hhalf : 0 < t / 2 := half_pos ht
  have hfac : heatOp b₁ lam₁ t - K0 =
      diracHeat b₁ lam₁ (t / 2) * (pinv * heatOp b₁ lam₁ (t / 2)) := by
    refine ext_on_hilbertBasis b₁ fun k ↦ ?_
    rw [sub_apply, heatOp_apply_basis b₁ lam₁ ht.le, kerProj_apply_basis,
      mul_apply_eq_comp, mul_apply_eq_comp, heatOp_apply_basis b₁ lam₁ hhalf.le,
      map_smul, hilbertDiag_apply_basis, mkLinfty_apply, map_smul, map_smul,
      diracHeat_apply_basis b₁ lam₁ hhalf, smul_smul, smul_smul]
    by_cases hk : lam₁ k = 0
    · simp [hk, pinvFn]
    · simp only [hk, ite_false, zero_smul, sub_zero, pinvFn]
      congr 1
      have hne : (lam₁ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
      have hexp : Real.exp (-(t / 2) * lam₁ k ^ 2) * Real.exp (-(t / 2) * lam₁ k ^ 2) =
          Real.exp (-t * lam₁ k ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← hexp]; push_cast; field_simp [hne]
  set Aop : H →L[ℂ] H := E.grading * P * diracHeat b₁ lam₁ (t / 2)
  set Bop : H →L[ℂ] H := pinv * heatOp b₁ lam₁ (t / 2)
  have hBop_tc : IsTraceClass Bop :=
    isTraceClass_mul_left pinv (isTraceClass_heatOp b₁ lam₁ hfin₁ hs hsumm₁ hhalf)
  have hht_P : P * heatOp b₁ lam₁ (t / 2) = heatOp b₁ lam₁ (t / 2) * P := by
    have h := hilbertDiag_commute_of_commute_dirac hD₁_sa b₁ lam₁ heig₁ hP_dom hP_comm
      (fun x ↦ ((Real.exp (-(t / 2) * x ^ 2) : ℝ) : ℂ)) (M := 1) fun x ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    have heq : heatOp b₁ lam₁ (t / 2) =
        hilbertDiag b₁ (mkLinfty (fun k ↦ ((Real.exp (-(t / 2) * lam₁ k ^ 2) : ℝ) : ℂ))
          (M := 1) fun k ↦ by
            rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (lam₁ k)])) :=
      ext_on_hilbertBasis b₁ fun k ↦ by
        rw [heatOp_apply_basis b₁ lam₁ hhalf.le, hilbertDiag_apply_basis, mkLinfty_apply]
    rwa [heq]
  have hht_γ : heatOp b₁ lam₁ (t / 2) * E.grading = E.grading * heatOp b₁ lam₁ (t / 2) :=
    (heatOp_commute_grading E₁ b₁ lam₁ heig₁ hhalf.le).symm
  have hdh_γ : E.grading * diracHeat b₁ lam₁ (t / 2) = -(diracHeat b₁ lam₁ (t / 2) * E.grading) :=
    diracHeat_anticommute_grading E₁ b₁ lam₁ heig₁ hhalf
  have hdiag_comm1 : heatOp b₁ lam₁ (t / 2) * diracHeat b₁ lam₁ (t / 2) =
      diracHeat b₁ lam₁ (t / 2) * heatOp b₁ lam₁ (t / 2) := by
    rw [heatOp_mul_diracHeat b₁ lam₁ hhalf.le hhalf, diracHeat_mul_heatOp b₁ lam₁ hhalf hhalf.le]
  have hdiag_comm2 : pinv * diracHeat b₁ lam₁ (t / 2) = diracHeat b₁ lam₁ (t / 2) * pinv :=
    ext_on_hilbertBasis b₁ fun k ↦ by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, diracHeat_apply_basis b₁ lam₁ hhalf, map_smul,
        hilbertDiag_apply_basis, mkLinfty_apply, map_smul, diracHeat_apply_basis b₁ lam₁ hhalf,
        smul_smul, smul_smul, mul_comm]
  have hBA : Bop * Aop = -(Aop * Bop) := by
    calc Bop * Aop
        = pinv * (heatOp b₁ lam₁ (t / 2) * E.grading) * P * diracHeat b₁ lam₁ (t / 2) := by
            simp only [Bop, Aop, mul_assoc]
      _ = (pinv * E.grading) * (heatOp b₁ lam₁ (t / 2) * P) * diracHeat b₁ lam₁ (t / 2) := by
            rw [hht_γ]; simp only [mul_assoc]
      _ = -(E.grading * (pinv * P) * (heatOp b₁ lam₁ (t / 2) * diracHeat b₁ lam₁ (t / 2))) := by
            rw [hpinv_γ, ← hht_P]; simp only [neg_mul, mul_assoc]
      _ = -(E.grading * P * (pinv * diracHeat b₁ lam₁ (t / 2)) * heatOp b₁ lam₁ (t / 2)) := by
            rw [← hpinv_P, hdiag_comm1]; simp only [mul_assoc]
      _ = -(Aop * Bop) := by
            rw [hdiag_comm2]; simp only [Aop, Bop, mul_assoc]
  have htr_AB_zero : hilbertTrace (Aop * Bop) = 0 := by
    have h1 := hilbertTrace_mul_comm Aop hBop_tc
    rw [hBA, hilbertTrace_neg] at h1
    have h2 : (2 : ℂ) * hilbertTrace (Aop * Bop) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have htr_nonzero : hilbertTrace (E.grading * P * (heatOp b₁ lam₁ t - K0)) = 0 := by
    rw [hfac, show E.grading * P * (diracHeat b₁ lam₁ (t / 2) * Bop) = Aop * Bop by
      simp only [Aop, mul_assoc]]
    exact htr_AB_zero
  have hker_eq : Module.finrank ℂ (LinearMap.ker (projChiralDirac E P hP_idemp hγP)) =
      Module.finrank ℂ (LinearMap.range (Qp : H →ₗ[ℂ] H)) := by
    rw [← hT₁_eq]; exact eKer.finrank_eq
  have hcok_eq :
      Module.finrank ℂ (projMinusSpace E P ⧸ LinearMap.range (projChiralDirac E P hP_idemp hγP)) =
        Module.finrank ℂ (LinearMap.range (Qm : H →ₗ[ℂ] H)) := by
    rw [← hT₁_eq]; exact eCok.finrank_eq
  rw [hsplit, hilbertTrace_add (isTraceClass_mul_left _ (isTraceClass_sub htc_heat htc_K0))
    (isTraceClass_sub htc_Qp htc_Qm), htr_nonzero, zero_add, hilbertTrace_sub htc_Qp htc_Qm,
    hilbertTrace_of_isOrthogonalProjection b₁ hQp_sa hQp_idemp hQp_fin,
    hilbertTrace_of_isOrthogonalProjection b₁ hQm_sa hQm_idemp hQm_fin,
    LinearMap.index_eq_finrank_sub, hker_eq, hcok_eq]
  push_cast; rfl

end ProjectionCompression

end ConnesMoscovici
end TauCeti
end
