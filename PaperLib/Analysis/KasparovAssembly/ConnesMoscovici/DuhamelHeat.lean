/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.PerturbBounds

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Operator-Norm and Trace-Class Duhamel Differentiation along Bounded Perturbations

For a self-adjoint operator `D` with compact resolvent and a bounded self-adjoint perturbation
`V : H →L[ℂ] H`, this module establishes the exact operator-norm and trace-class Duhamel calculus
along the path `D_s = perturbDirac D V s = D + s V`:

* Eigenbasis domain-inclusion and Dirac-action identities for `heatOp`, `diracHeat`, and
  `absDiracPowHeat · · 2`, together with `hasDerivAt_diracHeat`;
* Exact algebraic commutator and two-operator perturbation identities (requiring zero smoothness
  beyond operator-Lipschitz regularity);
* Uniform-in-time Lipschitz bounds `‖H₂(u) - H₁(u)‖ ≤ 8 √u ‖W‖` and
  `‖DH₂(w) - DH₁(w)‖ ≤ 21 ‖W‖` (independent of `w > 0`) for `D₂ = W +ᵥ D₁`;
* Quadratic Duhamel remainder bound `O(u ‖W‖²)` yielding operator-norm `HasDerivAt` for
  `s ↦ heatS s u` without dominated convergence.
-/

public section
noncomputable section

open Complex Filter Topology MeasureTheory ContinuousLinearMap InnerProductSpace PaperLib
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule ComplexOrder

namespace TauCeti
namespace ConnesMoscovici

section DuhamelHeat

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### 1. Eigenbasis Domain & Dirac-Action Identities -/

omit [CompleteSpace H] in
private lemma hilbertBasis_vec_ext {κ : Type*} (b : HilbertBasis κ ℂ H) {u v : H}
    (h : ∀ k, ⟪b k, u⟫_ℂ = ⟪b k, v⟫_ℂ) : u = v := by
  apply b.repr.injective
  ext k
  rw [b.repr_apply_apply, b.repr_apply_apply, h k]

private lemma adjoint_apply_basis_eq {κ : Type*} (b : HilbertBasis κ ℂ H) (T : H →L[ℂ] H)
    (hT : T.adjoint = T) (k : κ) (x : H) :
    ⟪b k, T x⟫_ℂ = ⟪T (b k), x⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, hT]

private lemma heatOp_apply_dirac_aux {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ D.domain, D ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {u : ℝ} (hu : 0 < u) (y : D.domain) :
    heatOp b lam u (D y) = diracHeat b lam u y := by
  refine hilbertBasis_vec_ext b fun k ↦ ?_
  obtain ⟨hbk, hek⟩ := heig k
  rw [adjoint_apply_basis_eq b _ (heatOp_adjoint b lam u) k (D y),
    adjoint_apply_basis_eq b _ (diracHeat_adjoint b lam u) k (y : H),
    heatOp_apply_basis b lam hu.le k, diracHeat_apply_basis b lam hu k,
    inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]
  have hsym := hD.isFormalAdjoint ⟨b k, hbk⟩ y
  rw [hek, inner_smul_left, Complex.conj_ofReal] at hsym
  rw [← hsym]
  push_cast; ring

/-- `e^{-u D²} (D y) = (D e^{-u D²}) y` for `u > 0` and `y ∈ Dom(D)`. -/
theorem heatOp_apply_dirac {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ D.domain, D ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {u : ℝ} (hu : 0 < u) (y : D.domain) :
    heatOp b lam u (D y) = diracHeat b lam u y :=
  heatOp_apply_dirac_aux hD b lam heig hu y

/-- `e^{-u D²} x ∈ Dom(D)` with `D (e^{-u D²} x) = (D e^{-u D²}) x` for `u > 0`. -/
theorem heatOp_mem_domain {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ D.domain, D ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {u : ℝ} (hu : 0 < u) (x : H) :
    ∃ hx : heatOp b lam u x ∈ D.domain,
      D ⟨heatOp b lam u x, hx⟩ = diracHeat b lam u x := by
  have hinner : ∀ y : D.domain, ⟪heatOp b lam u x, D y⟫_ℂ = ⟪diracHeat b lam u x, (y : H)⟫_ℂ := by
    intro y
    rw [← ContinuousLinearMap.adjoint_inner_right, heatOp_adjoint b lam u,
      heatOp_apply_dirac hD b lam heig hu y, ← ContinuousLinearMap.adjoint_inner_left,
      diracHeat_adjoint b lam u]
  have hcont : Continuous ((innerₛₗ ℂ (heatOp b lam u x)).comp D.toFun) := by
    have heq : ((innerₛₗ ℂ (heatOp b lam u x)).comp D.toFun : D.domain → ℂ) =
        fun y : D.domain ↦ ⟪diracHeat b lam u x, (y : H)⟫_ℂ := funext hinner
    rw [heq]
    exact continuous_const.inner continuous_subtype_val
  have hmem_adj : heatOp b lam u x ∈ (_root_.LinearPMap.adjoint D).domain :=
    (_root_.LinearPMap.mem_adjoint_domain_iff (T := D) (heatOp b lam u x)).mpr hcont
  have hmem : heatOp b lam u x ∈ D.domain := by
    rwa [_root_.LinearPMap.isSelfAdjoint_def.mp hD] at hmem_adj
  refine ⟨hmem, hilbertBasis_vec_ext b fun k ↦ ?_⟩
  obtain ⟨hbk, _⟩ := heig k
  have hsym := hD.isFormalAdjoint ⟨heatOp b lam u x, hmem⟩ ⟨b k, hbk⟩
  have h1 := hinner ⟨b k, hbk⟩
  have h2 : ⟪D ⟨heatOp b lam u x, hmem⟩, b k⟫_ℂ = ⟪diracHeat b lam u x, b k⟫_ℂ := by
    rw [hsym, h1]
  simpa [inner_conj_symm] using congrArg star h2

/-- `(D e^{-u D²}) (D y) = (|D|² e^{-u D²}) y` for `u > 0` and `y ∈ Dom(D)`. -/
theorem diracHeat_apply_dirac {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ D.domain, D ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {u : ℝ} (hu : 0 < u) (y : D.domain) :
    diracHeat b lam u (D y) = absDiracPowHeat b lam 2 u y := by
  refine hilbertBasis_vec_ext b fun k ↦ ?_
  obtain ⟨hbk, hek⟩ := heig k
  rw [adjoint_apply_basis_eq b _ (diracHeat_adjoint b lam u) k (D y),
    adjoint_apply_basis_eq b _ (absDiracPowHeat_adjoint b lam 2 u) k (y : H),
    diracHeat_apply_basis b lam hu k, absDiracPowHeat_apply_basis b lam 2 hu k,
    inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]
  have hsym := hD.isFormalAdjoint ⟨b k, hbk⟩ y
  rw [hek, inner_smul_left, Complex.conj_ofReal] at hsym
  rw [← hsym, sq_abs]
  push_cast; ring

/-- `(D e^{-u D²}) x ∈ Dom(D)` with `D ((D e^{-u D²}) x) = (|D|² e^{-u D²}) x` for `u > 0`. -/
theorem diracHeat_mem_domain {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ D.domain, D ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {u : ℝ} (hu : 0 < u) (x : H) :
    ∃ hx : diracHeat b lam u x ∈ D.domain,
      D ⟨diracHeat b lam u x, hx⟩ = absDiracPowHeat b lam 2 u x := by
  have hinner : ∀ y : D.domain,
      ⟪diracHeat b lam u x, D y⟫_ℂ = ⟪absDiracPowHeat b lam 2 u x, (y : H)⟫_ℂ := by
    intro y
    rw [← ContinuousLinearMap.adjoint_inner_right, diracHeat_adjoint b lam u,
      diracHeat_apply_dirac hD b lam heig hu y, ← ContinuousLinearMap.adjoint_inner_left,
      absDiracPowHeat_adjoint b lam 2 u]
  have hcont : Continuous ((innerₛₗ ℂ (diracHeat b lam u x)).comp D.toFun) := by
    have heq : ((innerₛₗ ℂ (diracHeat b lam u x)).comp D.toFun : D.domain → ℂ) =
        fun y : D.domain ↦ ⟪absDiracPowHeat b lam 2 u x, (y : H)⟫_ℂ := funext hinner
    rw [heq]
    exact continuous_const.inner continuous_subtype_val
  have hmem_adj : diracHeat b lam u x ∈ (_root_.LinearPMap.adjoint D).domain :=
    (_root_.LinearPMap.mem_adjoint_domain_iff (T := D) (diracHeat b lam u x)).mpr hcont
  have hmem : diracHeat b lam u x ∈ D.domain := by
    rwa [_root_.LinearPMap.isSelfAdjoint_def.mp hD] at hmem_adj
  refine ⟨hmem, hilbertBasis_vec_ext b fun k ↦ ?_⟩
  obtain ⟨hbk, _⟩ := heig k
  have hsym := hD.isFormalAdjoint ⟨diracHeat b lam u x, hmem⟩ ⟨b k, hbk⟩
  have h1 := hinner ⟨b k, hbk⟩
  have h2 : ⟪D ⟨diracHeat b lam u x, hmem⟩, b k⟫_ℂ = ⟪absDiracPowHeat b lam 2 u x, b k⟫_ℂ := by
    rw [hsym, h1]
  simpa [inner_conj_symm] using congrArg star h2

private lemma cubicHeat_apply_basis {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {u : ℝ} (hu : 0 < u) (k : κ) :
    (diracHeat b lam (u / 2) * absDiracPowHeat b lam 2 (u / 2)) (b k) =
      ((lam k ^ 3 * Real.exp (-u * lam k ^ 2) : ℝ) : ℂ) • b k := by
  have hu2 : 0 < u / 2 := half_pos hu
  rw [mul_apply_eq_comp, absDiracPowHeat_apply_basis b lam 2 hu2 k, map_smul,
    diracHeat_apply_basis b lam hu2 k, smul_smul, ← Complex.ofReal_mul]
  congr 2
  rw [sq_abs]
  have hexp : Real.exp (-(u / 2) * lam k ^ 2) * Real.exp (-(u / 2) * lam k ^ 2) =
      Real.exp (-u * lam k ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc lam k ^ 2 * Real.exp (-(u / 2) * lam k ^ 2) *
        (lam k * Real.exp (-(u / 2) * lam k ^ 2))
      = lam k ^ 3 *
          (Real.exp (-(u / 2) * lam k ^ 2) * Real.exp (-(u / 2) * lam k ^ 2)) := by ring
    _ = lam k ^ 3 * Real.exp (-u * lam k ^ 2) := by rw [hexp]

private lemma cubicHeat_adjoint {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {u : ℝ} (hu : 0 < u) :
    (diracHeat b lam (u / 2) * absDiracPowHeat b lam 2 (u / 2)).adjoint =
      diracHeat b lam (u / 2) * absDiracPowHeat b lam 2 (u / 2) := by
  have hcomm : absDiracPowHeat b lam 2 (u / 2) * diracHeat b lam (u / 2) =
      diracHeat b lam (u / 2) * absDiracPowHeat b lam 2 (u / 2) := by
    refine ext_on_hilbertBasis b fun k ↦ ?_
    have hu2 : 0 < u / 2 := half_pos hu
    rw [mul_apply_eq_comp, mul_apply_eq_comp, diracHeat_apply_basis b lam hu2 k,
      absDiracPowHeat_apply_basis b lam 2 hu2 k, map_smul, map_smul,
      absDiracPowHeat_apply_basis b lam 2 hu2 k, diracHeat_apply_basis b lam hu2 k,
      smul_smul, smul_smul, mul_comm]
  rw [← ContinuousLinearMap.star_eq_adjoint, star_mul, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, absDiracPowHeat_adjoint, diracHeat_adjoint, hcomm]

/-- `(|D|² e^{-u D²}) (D y) = (D e^{-(u/2) D²} * |D|² e^{-(u/2) D²}) y` for `u > 0`. -/
theorem sqHeat_apply_dirac {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ D.domain, D ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {u : ℝ} (hu : 0 < u) (y : D.domain) :
    absDiracPowHeat b lam 2 u (D y) =
      (diracHeat b lam (u / 2) * absDiracPowHeat b lam 2 (u / 2)) y := by
  refine hilbertBasis_vec_ext b fun k ↦ ?_
  obtain ⟨hbk, hek⟩ := heig k
  rw [adjoint_apply_basis_eq b _ (absDiracPowHeat_adjoint b lam 2 u) k (D y),
    adjoint_apply_basis_eq b _ (cubicHeat_adjoint b lam hu) k (y : H),
    absDiracPowHeat_apply_basis b lam 2 hu k, cubicHeat_apply_basis b lam hu k,
    inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]
  have hsym := hD.isFormalAdjoint ⟨b k, hbk⟩ y
  rw [hek, inner_smul_left, Complex.conj_ofReal] at hsym
  rw [← hsym, sq_abs]
  push_cast; ring

/-- `(|D|² e^{-u D²}) x ∈ Dom(D)` with `D ((|D|² e^{-u D²}) x) = D³ e^{-u D²} x` for `u > 0`. -/
theorem sqHeat_mem_domain {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ D.domain, D ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {u : ℝ} (hu : 0 < u) (x : H) :
    ∃ hx : absDiracPowHeat b lam 2 u x ∈ D.domain,
      D ⟨absDiracPowHeat b lam 2 u x, hx⟩ =
        (diracHeat b lam (u / 2) * absDiracPowHeat b lam 2 (u / 2)) x := by
  have hinner : ∀ y : D.domain,
      ⟪absDiracPowHeat b lam 2 u x, D y⟫_ℂ =
        ⟪(diracHeat b lam (u / 2) * absDiracPowHeat b lam 2 (u / 2)) x, (y : H)⟫_ℂ := by
    intro y
    rw [← ContinuousLinearMap.adjoint_inner_right, absDiracPowHeat_adjoint b lam 2 u,
      sqHeat_apply_dirac hD b lam heig hu y, ← ContinuousLinearMap.adjoint_inner_left,
      cubicHeat_adjoint b lam hu]
  have hcont : Continuous ((innerₛₗ ℂ (absDiracPowHeat b lam 2 u x)).comp D.toFun) := by
    have heq : ((innerₛₗ ℂ (absDiracPowHeat b lam 2 u x)).comp D.toFun : D.domain → ℂ) =
        fun y : D.domain ↦
          ⟪(diracHeat b lam (u / 2) * absDiracPowHeat b lam 2 (u / 2)) x, (y : H)⟫_ℂ :=
      funext hinner
    rw [heq]
    exact continuous_const.inner continuous_subtype_val
  have hmem_adj : absDiracPowHeat b lam 2 u x ∈ (_root_.LinearPMap.adjoint D).domain :=
    (_root_.LinearPMap.mem_adjoint_domain_iff (T := D) (absDiracPowHeat b lam 2 u x)).mpr hcont
  have hmem : absDiracPowHeat b lam 2 u x ∈ D.domain := by
    rwa [_root_.LinearPMap.isSelfAdjoint_def.mp hD] at hmem_adj
  refine ⟨hmem, hilbertBasis_vec_ext b fun k ↦ ?_⟩
  obtain ⟨hbk, _⟩ := heig k
  have hsym := hD.isFormalAdjoint ⟨absDiracPowHeat b lam 2 u x, hmem⟩ ⟨b k, hbk⟩
  have h1 := hinner ⟨b k, hbk⟩
  have h2 : ⟪D ⟨absDiracPowHeat b lam 2 u x, hmem⟩, b k⟫_ℂ =
      ⟪(diracHeat b lam (u / 2) * absDiracPowHeat b lam 2 (u / 2)) x, b k⟫_ℂ := by
    rw [hsym, h1]
  simpa [inner_conj_symm] using congrArg star h2

private def diracSignOp {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) : H →L[ℂ] H :=
  hilbertDiag b (mkLinfty (fun k ↦ if 0 ≤ lam k then (1 : ℂ) else -1) (M := 1) fun k ↦ by
    split_ifs <;> simp)

private lemma diracSignOp_mul_absDiracPowHeat_one {κ : Type*} (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) {u : ℝ} (hu : 0 < u) :
    diracSignOp b lam * absDiracPowHeat b lam 1 u = diracHeat b lam u := by
  refine ext_on_hilbertBasis b fun k ↦ ?_
  rw [mul_apply_eq_comp, absDiracPowHeat_apply_basis b lam 1 hu k, map_smul,
    diracSignOp, hilbertDiag_apply_basis, mkLinfty_apply, diracHeat_apply_basis b lam hu k,
    smul_smul]
  congr 1
  simp only [pow_one]
  by_cases h0 : 0 ≤ lam k
  · simp [h0, abs_of_nonneg h0]
  · push Not at h0
    simp [not_le.mpr h0, abs_of_neg h0]

private lemma diracSignOp_mul_absDiracPowHeat_three {κ : Type*} (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) {u : ℝ} (hu : 0 < u) :
    diracSignOp b lam * absDiracPowHeat b lam 3 u =
      diracHeat b lam (u / 2) * absDiracPowHeat b lam 2 (u / 2) := by
  refine ext_on_hilbertBasis b fun k ↦ ?_
  rw [mul_apply_eq_comp, absDiracPowHeat_apply_basis b lam 3 hu k, map_smul,
    diracSignOp, hilbertDiag_apply_basis, mkLinfty_apply, cubicHeat_apply_basis b lam hu k,
    smul_smul]
  congr 1
  by_cases h0 : 0 ≤ lam k
  · simp only [h0, ite_true, mul_one, abs_of_nonneg h0]
  · push Not at h0
    simp only [not_le.mpr h0, ite_false, abs_of_neg h0]
    push_cast; ring

/-- Operator-norm derivative of `u ↦ D e^{-u D²}` on `(0, ∞)`. -/
theorem hasDerivAt_diracHeat {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v ↦ diracHeat b lam v)
      (-(diracHeat b lam (u / 2) * absDiracPowHeat b lam 2 (u / 2))) u := by
  have hd := (hasDerivAt_absDiracPowHeat b lam 1 hu).const_mul (diracSignOp b lam)
  rw [mul_neg, diracSignOp_mul_absDiracPowHeat_three b lam hu] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hu] with v hv
  exact (diracSignOp_mul_absDiracPowHeat_one b lam hv).symm

theorem continuousOn_heatOp {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    ContinuousOn (fun v ↦ heatOp b lam v) (Set.Ioi 0) :=
  fun _ hv ↦ (hasDerivAt_heatOp b lam hv).continuousAt.continuousWithinAt

theorem continuousOn_diracHeat {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) :
    ContinuousOn (fun v ↦ diracHeat b lam v) (Set.Ioi 0) :=
  fun _ hv ↦ (hasDerivAt_diracHeat b lam hv).continuousAt.continuousWithinAt

theorem continuousOn_absDiracPowHeat {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ) (m : ℕ) :
    ContinuousOn (fun v ↦ absDiracPowHeat b lam m v) (Set.Ioi 0) :=
  fun _ hv ↦ (hasDerivAt_absDiracPowHeat b lam m hv).continuousAt.continuousWithinAt

/-! ### 2. Exact Algebraic Commutator & Two-Operator Identities -/

/-- Exact commutator identity `DH(a) A H(c) - H(a) A DH(c) = H(a) [D, A] H(c)`. -/
theorem diracHeat_mul_comm_sub_mul_diracHeat {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ D.domain, D ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {A K_A : H →L[ℂ] H}
    (hcomm : ∀ y : D.domain, ∃ hAy : A y ∈ D.domain, D ⟨A y, hAy⟩ - A (D y) = K_A y)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    diracHeat b lam a * A * heatOp b lam c - heatOp b lam a * A * diracHeat b lam c =
      heatOp b lam a * K_A * heatOp b lam c := by
  ext x
  obtain ⟨hy, hDy⟩ := heatOp_mem_domain hD b lam heig hc x
  obtain ⟨hAy, hDAy⟩ := hcomm ⟨heatOp b lam c x, hy⟩
  have hstep : D ⟨A (heatOp b lam c x), hAy⟩ =
      A (diracHeat b lam c x) + K_A (heatOp b lam c x) := by
    rw [← hDy]; exact eq_add_of_sub_eq' hDAy
  have h1 := congrArg (heatOp b lam a) hstep
  rw [heatOp_apply_dirac hD b lam heig ha ⟨A (heatOp b lam c x), hAy⟩, map_add] at h1
  change diracHeat b lam a (A (heatOp b lam c x)) - heatOp b lam a (A (diracHeat b lam c x)) =
    heatOp b lam a (K_A (heatOp b lam c x))
  rw [h1, add_sub_cancel_left]

/-- Exact second-order commutator identity
`-Q(a) A H(c) + H(a) A Q(c) = -(DH(a) [D, A] H(c) + H(a) [D, A] DH(c))`. -/
theorem neg_sqHeat_mul_add_heat_mul_sqHeat_comm {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ D.domain, D ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {A K_A : H →L[ℂ] H}
    (hcomm : ∀ y : D.domain, ∃ hAy : A y ∈ D.domain, D ⟨A y, hAy⟩ - A (D y) = K_A y)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    -(absDiracPowHeat b lam 2 a * A * heatOp b lam c) +
        heatOp b lam a * A * absDiracPowHeat b lam 2 c =
      -(diracHeat b lam a * K_A * heatOp b lam c + heatOp b lam a * K_A * diracHeat b lam c) := by
  ext x
  obtain ⟨hy, hDy⟩ := heatOp_mem_domain hD b lam heig hc x
  obtain ⟨hAy, hDAy⟩ := hcomm ⟨heatOp b lam c x, hy⟩
  have hstep1 : D ⟨A (heatOp b lam c x), hAy⟩ =
      A (diracHeat b lam c x) + K_A (heatOp b lam c x) := by
    rw [← hDy]; exact eq_add_of_sub_eq' hDAy
  have h1 := congrArg (diracHeat b lam a) hstep1
  rw [diracHeat_apply_dirac hD b lam heig ha ⟨A (heatOp b lam c x), hAy⟩, map_add] at h1
  obtain ⟨hz, hDz⟩ := diracHeat_mem_domain hD b lam heig hc x
  obtain ⟨hAz, hDAz⟩ := hcomm ⟨diracHeat b lam c x, hz⟩
  have hstep2 : D ⟨A (diracHeat b lam c x), hAz⟩ =
      A (absDiracPowHeat b lam 2 c x) + K_A (diracHeat b lam c x) := by
    rw [← hDz]; exact eq_add_of_sub_eq' hDAz
  have h2 := congrArg (heatOp b lam a) hstep2
  rw [heatOp_apply_dirac hD b lam heig ha ⟨A (diracHeat b lam c x), hAz⟩, map_add] at h2
  change -(absDiracPowHeat b lam 2 a (A (heatOp b lam c x))) +
      heatOp b lam a (A (absDiracPowHeat b lam 2 c x)) =
    -(diracHeat b lam a (K_A (heatOp b lam c x)) +
      heatOp b lam a (K_A (diracHeat b lam c x)))
  rw [h1, h2]
  abel

/-- Exact graded anticommutator identity: if `D (γ A y) + (γ A) (D y) = -(γ K_A) y`, then
`DH(a) (γ A) H(c) + H(a) (γ A) DH(c) = -(H(a) (γ K_A) H(c))`. -/
theorem diracHeat_mul_grading_add_mul_diracHeat {κ : Type*} {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ k, ∃ hk : b k ∈ D.domain, D ⟨b k, hk⟩ = (lam k : ℂ) • b k)
    {B C : H →L[ℂ] H}
    (hanti : ∀ y : D.domain, ∃ hBy : B y ∈ D.domain, D ⟨B y, hBy⟩ + B (D y) = C y)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    diracHeat b lam a * B * heatOp b lam c + heatOp b lam a * B * diracHeat b lam c =
      heatOp b lam a * C * heatOp b lam c := by
  ext x
  obtain ⟨hy, hDy⟩ := heatOp_mem_domain hD b lam heig hc x
  obtain ⟨hBy, hDBy⟩ := hanti ⟨heatOp b lam c x, hy⟩
  have hstep : D ⟨B (heatOp b lam c x), hBy⟩ + B (diracHeat b lam c x) =
      C (heatOp b lam c x) := by
    rw [← hDy]; exact hDBy
  have h1 := congrArg (heatOp b lam a) hstep
  rw [map_add, heatOp_apply_dirac hD b lam heig ha ⟨B (heatOp b lam c x), hBy⟩] at h1
  exact h1

/-- Two-operator first-order identity for `D₂ = W +ᵥ D₁`:
`DH₁(a) H₂(c) - H₁(a) DH₂(c) = -(H₁(a) W H₂(c))`. -/
theorem diracHeat_mul_heatOp_sub_heatOp_mul_diracHeat_perturb {κ₁ κ₂ : Type*}
    {D₁ : H →ₗ.[ℂ] H} (hD₁ : IsSelfAdjoint D₁) (W : H →L[ℂ] H)
    (hD₂ : IsSelfAdjoint ((W : H →ₗ[ℂ] H) +ᵥ D₁))
    (b₁ : HilbertBasis κ₁ ℂ H) (lam₁ : κ₁ → ℝ)
    (heig₁ : ∀ k, ∃ hk : b₁ k ∈ D₁.domain, D₁ ⟨b₁ k, hk⟩ = (lam₁ k : ℂ) • b₁ k)
    (b₂ : HilbertBasis κ₂ ℂ H) (lam₂ : κ₂ → ℝ)
    (heig₂ : ∀ j, ∃ hj : b₂ j ∈ ((W : H →ₗ[ℂ] H) +ᵥ D₁).domain,
      ((W : H →ₗ[ℂ] H) +ᵥ D₁) ⟨b₂ j, hj⟩ = (lam₂ j : ℂ) • b₂ j)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    diracHeat b₁ lam₁ a * heatOp b₂ lam₂ c - heatOp b₁ lam₁ a * diracHeat b₂ lam₂ c =
      -(heatOp b₁ lam₁ a * W * heatOp b₂ lam₂ c) := by
  ext x
  obtain ⟨hy, hD₂y⟩ := heatOp_mem_domain hD₂ b₂ lam₂ heig₂ hc x
  have hD₁y : D₁ ⟨heatOp b₂ lam₂ c x, hy⟩ = diracHeat b₂ lam₂ c x - W (heatOp b₂ lam₂ c x) := by
    rw [LinearPMap.vadd_apply] at hD₂y
    exact eq_sub_of_add_eq' hD₂y
  have h1 := congrArg (heatOp b₁ lam₁ a) hD₁y
  rw [heatOp_apply_dirac hD₁ b₁ lam₁ heig₁ ha ⟨heatOp b₂ lam₂ c x, hy⟩, map_sub] at h1
  change diracHeat b₁ lam₁ a (heatOp b₂ lam₂ c x) - heatOp b₁ lam₁ a (diracHeat b₂ lam₂ c x) =
    -(heatOp b₁ lam₁ a (W (heatOp b₂ lam₂ c x)))
  rw [h1]; abel

/-- Two-operator second-order identity for `D₂ = W +ᵥ D₁`:
`-Q₁(a) H₂(c) + H₁(a) Q₂(c) = DH₁(a) W H₂(c) + H₁(a) W DH₂(c)`. -/
theorem neg_sqHeat_mul_heatOp_add_heatOp_mul_sqHeat_perturb {κ₁ κ₂ : Type*}
    {D₁ : H →ₗ.[ℂ] H} (hD₁ : IsSelfAdjoint D₁) (W : H →L[ℂ] H)
    (hD₂ : IsSelfAdjoint ((W : H →ₗ[ℂ] H) +ᵥ D₁))
    (b₁ : HilbertBasis κ₁ ℂ H) (lam₁ : κ₁ → ℝ)
    (heig₁ : ∀ k, ∃ hk : b₁ k ∈ D₁.domain, D₁ ⟨b₁ k, hk⟩ = (lam₁ k : ℂ) • b₁ k)
    (b₂ : HilbertBasis κ₂ ℂ H) (lam₂ : κ₂ → ℝ)
    (heig₂ : ∀ j, ∃ hj : b₂ j ∈ ((W : H →ₗ[ℂ] H) +ᵥ D₁).domain,
      ((W : H →ₗ[ℂ] H) +ᵥ D₁) ⟨b₂ j, hj⟩ = (lam₂ j : ℂ) • b₂ j)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    -(absDiracPowHeat b₁ lam₁ 2 a * heatOp b₂ lam₂ c) +
        heatOp b₁ lam₁ a * absDiracPowHeat b₂ lam₂ 2 c =
      diracHeat b₁ lam₁ a * W * heatOp b₂ lam₂ c +
        heatOp b₁ lam₁ a * W * diracHeat b₂ lam₂ c := by
  ext x
  obtain ⟨hy, hD₂y⟩ := heatOp_mem_domain hD₂ b₂ lam₂ heig₂ hc x
  have hD₁y : D₁ ⟨heatOp b₂ lam₂ c x, hy⟩ = diracHeat b₂ lam₂ c x - W (heatOp b₂ lam₂ c x) := by
    rw [LinearPMap.vadd_apply] at hD₂y; exact eq_sub_of_add_eq' hD₂y
  have h1 := congrArg (diracHeat b₁ lam₁ a) hD₁y
  rw [diracHeat_apply_dirac hD₁ b₁ lam₁ heig₁ ha ⟨heatOp b₂ lam₂ c x, hy⟩, map_sub] at h1
  obtain ⟨hz, hD₂z⟩ := diracHeat_mem_domain hD₂ b₂ lam₂ heig₂ hc x
  have hD₁z : D₁ ⟨diracHeat b₂ lam₂ c x, hz⟩ =
      absDiracPowHeat b₂ lam₂ 2 c x - W (diracHeat b₂ lam₂ c x) := by
    rw [LinearPMap.vadd_apply] at hD₂z; exact eq_sub_of_add_eq' hD₂z
  have h2 := congrArg (heatOp b₁ lam₁ a) hD₁z
  rw [heatOp_apply_dirac hD₁ b₁ lam₁ heig₁ ha ⟨diracHeat b₂ lam₂ c x, hz⟩, map_sub] at h2
  change -(absDiracPowHeat b₁ lam₁ 2 a (heatOp b₂ lam₂ c x)) +
      heatOp b₁ lam₁ a (absDiracPowHeat b₂ lam₂ 2 c x) =
    diracHeat b₁ lam₁ a (W (heatOp b₂ lam₂ c x)) + heatOp b₁ lam₁ a (W (diracHeat b₂ lam₂ c x))
  rw [h1, h2]; abel

/-- Two-operator third-order identity (left cubic) for `D₂ = W +ᵥ D₁`. -/
theorem neg_cubicHeat_mul_heatOp_add_diracHeat_mul_sqHeat_perturb {κ₁ κ₂ : Type*}
    {D₁ : H →ₗ.[ℂ] H} (hD₁ : IsSelfAdjoint D₁) (W : H →L[ℂ] H)
    (hD₂ : IsSelfAdjoint ((W : H →ₗ[ℂ] H) +ᵥ D₁))
    (b₁ : HilbertBasis κ₁ ℂ H) (lam₁ : κ₁ → ℝ)
    (heig₁ : ∀ k, ∃ hk : b₁ k ∈ D₁.domain, D₁ ⟨b₁ k, hk⟩ = (lam₁ k : ℂ) • b₁ k)
    (b₂ : HilbertBasis κ₂ ℂ H) (lam₂ : κ₂ → ℝ)
    (heig₂ : ∀ j, ∃ hj : b₂ j ∈ ((W : H →ₗ[ℂ] H) +ᵥ D₁).domain,
      ((W : H →ₗ[ℂ] H) +ᵥ D₁) ⟨b₂ j, hj⟩ = (lam₂ j : ℂ) • b₂ j)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    -((diracHeat b₁ lam₁ (a / 2) * absDiracPowHeat b₁ lam₁ 2 (a / 2)) * heatOp b₂ lam₂ c) +
        diracHeat b₁ lam₁ a * absDiracPowHeat b₂ lam₂ 2 c =
      absDiracPowHeat b₁ lam₁ 2 a * W * heatOp b₂ lam₂ c +
        diracHeat b₁ lam₁ a * W * diracHeat b₂ lam₂ c := by
  ext x
  obtain ⟨hy, hD₂y⟩ := heatOp_mem_domain hD₂ b₂ lam₂ heig₂ hc x
  have hD₁y : D₁ ⟨heatOp b₂ lam₂ c x, hy⟩ = diracHeat b₂ lam₂ c x - W (heatOp b₂ lam₂ c x) := by
    rw [LinearPMap.vadd_apply] at hD₂y; exact eq_sub_of_add_eq' hD₂y
  have h1 := congrArg (absDiracPowHeat b₁ lam₁ 2 a) hD₁y
  rw [sqHeat_apply_dirac hD₁ b₁ lam₁ heig₁ ha ⟨heatOp b₂ lam₂ c x, hy⟩, map_sub] at h1
  obtain ⟨hz, hD₂z⟩ := diracHeat_mem_domain hD₂ b₂ lam₂ heig₂ hc x
  have hD₁z : D₁ ⟨diracHeat b₂ lam₂ c x, hz⟩ =
      absDiracPowHeat b₂ lam₂ 2 c x - W (diracHeat b₂ lam₂ c x) := by
    rw [LinearPMap.vadd_apply] at hD₂z; exact eq_sub_of_add_eq' hD₂z
  have h2 := congrArg (diracHeat b₁ lam₁ a) hD₁z
  rw [diracHeat_apply_dirac hD₁ b₁ lam₁ heig₁ ha ⟨diracHeat b₂ lam₂ c x, hz⟩, map_sub] at h2
  change -((diracHeat b₁ lam₁ (a / 2) * absDiracPowHeat b₁ lam₁ 2 (a / 2))
      (heatOp b₂ lam₂ c x)) +
      diracHeat b₁ lam₁ a (absDiracPowHeat b₂ lam₂ 2 c x) =
    absDiracPowHeat b₁ lam₁ 2 a (W (heatOp b₂ lam₂ c x)) +
      diracHeat b₁ lam₁ a (W (diracHeat b₂ lam₂ c x))
  rw [h1, h2]; abel

/-- Two-operator third-order identity (right cubic) for `D₂ = W +ᵥ D₁`. -/
theorem neg_sqHeat_mul_diracHeat_add_heatOp_mul_cubicHeat_perturb {κ₁ κ₂ : Type*}
    {D₁ : H →ₗ.[ℂ] H} (hD₁ : IsSelfAdjoint D₁) (W : H →L[ℂ] H)
    (hD₂ : IsSelfAdjoint ((W : H →ₗ[ℂ] H) +ᵥ D₁))
    (b₁ : HilbertBasis κ₁ ℂ H) (lam₁ : κ₁ → ℝ)
    (heig₁ : ∀ k, ∃ hk : b₁ k ∈ D₁.domain, D₁ ⟨b₁ k, hk⟩ = (lam₁ k : ℂ) • b₁ k)
    (b₂ : HilbertBasis κ₂ ℂ H) (lam₂ : κ₂ → ℝ)
    (heig₂ : ∀ j, ∃ hj : b₂ j ∈ ((W : H →ₗ[ℂ] H) +ᵥ D₁).domain,
      ((W : H →ₗ[ℂ] H) +ᵥ D₁) ⟨b₂ j, hj⟩ = (lam₂ j : ℂ) • b₂ j)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    -(absDiracPowHeat b₁ lam₁ 2 a * diracHeat b₂ lam₂ c) +
        heatOp b₁ lam₁ a * (diracHeat b₂ lam₂ (c / 2) * absDiracPowHeat b₂ lam₂ 2 (c / 2)) =
      diracHeat b₁ lam₁ a * W * diracHeat b₂ lam₂ c +
        heatOp b₁ lam₁ a * W * absDiracPowHeat b₂ lam₂ 2 c := by
  ext x
  obtain ⟨hz, hD₂z⟩ := diracHeat_mem_domain hD₂ b₂ lam₂ heig₂ hc x
  have hD₁z : D₁ ⟨diracHeat b₂ lam₂ c x, hz⟩ =
      absDiracPowHeat b₂ lam₂ 2 c x - W (diracHeat b₂ lam₂ c x) := by
    rw [LinearPMap.vadd_apply] at hD₂z; exact eq_sub_of_add_eq' hD₂z
  have h1 := congrArg (diracHeat b₁ lam₁ a) hD₁z
  rw [diracHeat_apply_dirac hD₁ b₁ lam₁ heig₁ ha ⟨diracHeat b₂ lam₂ c x, hz⟩, map_sub] at h1
  obtain ⟨hw, hD₂w⟩ := sqHeat_mem_domain hD₂ b₂ lam₂ heig₂ hc x
  have hD₁w : D₁ ⟨absDiracPowHeat b₂ lam₂ 2 c x, hw⟩ =
      (diracHeat b₂ lam₂ (c / 2) * absDiracPowHeat b₂ lam₂ 2 (c / 2)) x -
        W (absDiracPowHeat b₂ lam₂ 2 c x) := by
    rw [LinearPMap.vadd_apply] at hD₂w; exact eq_sub_of_add_eq' hD₂w
  have h2 := congrArg (heatOp b₁ lam₁ a) hD₁w
  rw [heatOp_apply_dirac hD₁ b₁ lam₁ heig₁ ha ⟨absDiracPowHeat b₂ lam₂ 2 c x, hw⟩, map_sub] at h2
  change -(absDiracPowHeat b₁ lam₁ 2 a (diracHeat b₂ lam₂ c x)) +
      heatOp b₁ lam₁ a ((diracHeat b₂ lam₂ (c / 2) * absDiracPowHeat b₂ lam₂ 2 (c / 2)) x) =
    diracHeat b₁ lam₁ a (W (diracHeat b₂ lam₂ c x)) +
      heatOp b₁ lam₁ a (W (absDiracPowHeat b₂ lam₂ 2 c x))
  rw [h1, h2]; abel

/-! ### 3. Uniform Operator-Norm Lipschitz & Quadratic Duhamel Bounds -/

private lemma norm_diracHeat_le_two {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {u : ℝ} (hu : 0 < u) :
    ‖diracHeat b lam u‖ ≤ 2 * u ^ (-(1 : ℝ) / 2) := by
  have h := norm_diracHeat_le b lam hu
  have hceil : Nat.ceil ((1 : ℝ) / 2) = 1 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  rw [hceil] at h
  norm_num at h
  simpa [neg_div] using h

private lemma norm_sqHeat_le_two {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {u : ℝ} (hu : 0 < u) :
    ‖absDiracPowHeat b lam 2 u‖ ≤ 2 * u⁻¹ := by
  have h := norm_absDiracPowHeat_le b lam 2 hu
  have hceil : Nat.ceil (((2 : ℕ) : ℝ) / 2) = 1 := by norm_num
  have hexp : u ^ (-((2 : ℕ) : ℝ) / 2) = u⁻¹ := by
    have : (-((2 : ℕ) : ℝ) / 2) = (-1 : ℝ) := by norm_num
    rw [this, Real.rpow_neg_one]
  rw [hceil, hexp] at h
  norm_num at h
  exact h

private lemma hasDerivAt_const_sub (u v : ℝ) :
    HasDerivAt (fun x : ℝ ↦ u - x) (-1 : ℝ) v := by
  have h := (hasDerivAt_const v u).fun_sub (hasDerivAt_id v)
  simpa using h

private lemma tendsto_sub_nhdsGT_zero (u : ℝ) :
    Tendsto (fun ε : ℝ ↦ u - ε) (𝓝[>] 0) (𝓝 u) := by
  have h := (continuous_const.fun_sub continuous_id : Continuous (fun ε : ℝ ↦ u - ε)).continuousAt
    (x := (0 : ℝ))
  simpa using h.tendsto.mono_left nhdsWithin_le_nhds

private lemma integral_rpow_neg_half_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ v in a..b, v ^ (-(1 : ℝ) / 2) = 2 * Real.sqrt b - 2 * Real.sqrt a := by
  have hderiv : ∀ v ∈ Set.uIcc a b,
      HasDerivAt (fun x ↦ 2 * Real.sqrt x) (v ^ (-(1 : ℝ) / 2)) v := by
    intro v hv
    rw [Set.uIcc_of_le hab] at hv
    have hvpos : 0 < v := lt_of_lt_of_le ha hv.1
    have h1 := (Real.hasDerivAt_sqrt hvpos.ne').const_mul (2 : ℝ)
    convert h1 using 1
    rw [Real.sqrt_eq_rpow, neg_div, Real.rpow_neg hvpos.le]
    field_simp
  have hcont : ContinuousOn (fun v : ℝ ↦ v ^ (-(1 : ℝ) / 2)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact fun v hv ↦
      (Real.continuousAt_rpow_const v _ (Or.inl (lt_of_lt_of_le ha hv.1).ne')).continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable

private lemma integral_sub_rpow_neg_half_Icc {u a b : ℝ} (hab : a ≤ b) (hbu : b < u) :
    ∫ v in a..b, (u - v) ^ (-(1 : ℝ) / 2) = 2 * Real.sqrt (u - a) - 2 * Real.sqrt (u - b) := by
  have hderiv : ∀ v ∈ Set.uIcc a b,
      HasDerivAt (fun x ↦ -(2 * Real.sqrt (u - x))) ((u - v) ^ (-(1 : ℝ) / 2)) v := by
    intro v hv
    rw [Set.uIcc_of_le hab] at hv
    have hpos : 0 < u - v := by linarith [hv.2]
    have h1 :=
      (((Real.hasDerivAt_sqrt hpos.ne').comp v (hasDerivAt_const_sub u v)).const_mul
        (2 : ℝ)).fun_neg
    refine h1.congr_deriv ?_
    rw [Real.sqrt_eq_rpow, neg_div, Real.rpow_neg hpos.le]
    field_simp
  have hcont : ContinuousOn (fun v : ℝ ↦ (u - v) ^ (-(1 : ℝ) / 2)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro v hv
    have hpos : 0 < u - v := by linarith [hv.2]
    exact ((Real.continuousAt_rpow_const (u - v) _ (Or.inl hpos.ne')).comp
      (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  linarith

private lemma tendsto_heatOp_zero_apply {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {y : ℝ → H} {y₀ : H} (hy : Tendsto y (𝓝[>] 0) (𝓝 y₀)) :
    Tendsto (fun ε ↦ heatOp b lam ε (y ε)) (𝓝[>] 0) (𝓝 y₀) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hcont0 : Tendsto (fun ε ↦ heatOp b lam ε y₀) (𝓝[>] 0) (𝓝 y₀) := by
    have h := (continuousOn_heatOp_apply b lam y₀ 0 Set.self_mem_Ici).tendsto
    rw [heatOp_zero, one_apply_eq_self] at h
    exact h.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  filter_upwards [hy.eventually (Metric.ball_mem_nhds y₀ (half_pos hδ)),
    hcont0.eventually (Metric.ball_mem_nhds y₀ (half_pos hδ)),
    self_mem_nhdsWithin] with ε h1 h2 hε
  rw [dist_eq_norm] at h1 h2 ⊢
  have hle1 : ‖heatOp b lam ε (y ε - y₀)‖ ≤ ‖y ε - y₀‖ := by
    calc ‖heatOp b lam ε (y ε - y₀)‖
        ≤ ‖heatOp b lam ε‖ * ‖y ε - y₀‖ := (heatOp b lam ε).le_opNorm _
      _ ≤ 1 * ‖y ε - y₀‖ :=
          mul_le_mul_of_nonneg_right (norm_heatOp_le_one b lam ε) (norm_nonneg _)
      _ = ‖y ε - y₀‖ := one_mul _
  have hsplit : heatOp b lam ε (y ε) - y₀ =
      heatOp b lam ε (y ε - y₀) + (heatOp b lam ε y₀ - y₀) := by
    rw [map_sub]; abel
  rw [hsplit]
  calc ‖heatOp b lam ε (y ε - y₀) + (heatOp b lam ε y₀ - y₀)‖
      ≤ ‖heatOp b lam ε (y ε - y₀)‖ + ‖heatOp b lam ε y₀ - y₀‖ := norm_add_le _ _
    _ ≤ ‖y ε - y₀‖ + ‖heatOp b lam ε y₀ - y₀‖ := by linarith
    _ < δ / 2 + δ / 2 := add_lt_add h1 h2
    _ = δ := add_halves δ

private lemma tendsto_op_mul_heatOp_zero_apply {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {T : ℝ → (H →L[ℂ] H)} {T₀ : H →L[ℂ] H} (hT : Tendsto T (𝓝[>] 0) (𝓝 T₀)) (x : H) :
    Tendsto (fun ε ↦ (T ε * heatOp b lam ε) x) (𝓝[>] 0) (𝓝 (T₀ x)) := by
  have hH : Tendsto (fun ε ↦ heatOp b lam ε x) (𝓝[>] 0) (𝓝 x) := by
    have h := (continuousOn_heatOp_apply b lam x 0 Set.self_mem_Ici).tendsto
    rw [heatOp_zero, one_apply_eq_self] at h
    exact h.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
  exact isBoundedBilinearMap_apply.continuous.continuousAt.tendsto.comp (hT.prodMk_nhds hH)

/-- **Operator-norm Lipschitz bound for `heatOp` under bounded self-adjoint perturbation**:
if `D₂ = W +ᵥ D₁`, then `‖e^{-u D₂²} - e^{-u D₁²}‖ ≤ 8 √u ‖W‖` for all `u > 0`. -/
theorem norm_heatOp_sub_le_of_perturb {κ₁ κ₂ : Type*}
    {D₁ : H →ₗ.[ℂ] H} (hD₁ : IsSelfAdjoint D₁) (W : H →L[ℂ] H)
    (hD₂ : IsSelfAdjoint ((W : H →ₗ[ℂ] H) +ᵥ D₁))
    (b₁ : HilbertBasis κ₁ ℂ H) (lam₁ : κ₁ → ℝ)
    (heig₁ : ∀ k, ∃ hk : b₁ k ∈ D₁.domain, D₁ ⟨b₁ k, hk⟩ = (lam₁ k : ℂ) • b₁ k)
    (b₂ : HilbertBasis κ₂ ℂ H) (lam₂ : κ₂ → ℝ)
    (heig₂ : ∀ j, ∃ hj : b₂ j ∈ ((W : H →ₗ[ℂ] H) +ᵥ D₁).domain,
      ((W : H →ₗ[ℂ] H) +ᵥ D₁) ⟨b₂ j, hj⟩ = (lam₂ j : ℂ) • b₂ j)
    {u : ℝ} (hu : 0 < u) :
    ‖heatOp b₂ lam₂ u - heatOp b₁ lam₁ u‖ ≤ 8 * Real.sqrt u * ‖W‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  let g : ℝ → (H →L[ℂ] H) := fun v ↦
    diracHeat b₁ lam₁ v * W * heatOp b₂ lam₂ (u - v) +
      heatOp b₁ lam₁ v * W * diracHeat b₂ lam₂ (u - v)
  have hftc : ∀ ε ∈ Set.Ioo (0 : ℝ) (u / 4),
      (heatOp b₁ lam₁ (u - ε) * heatOp b₂ lam₂ ε -
        heatOp b₁ lam₁ ε * heatOp b₂ lam₂ (u - ε)) x =
      (∫ v in ε..(u - ε), g v) x := by
    intro ε hε
    have hle : ε ≤ u - ε := by linarith [hε.1, hε.2]
    have hderiv : ∀ v ∈ Set.uIcc ε (u - ε),
        HasDerivAt (fun r ↦ heatOp b₁ lam₁ r * heatOp b₂ lam₂ (u - r)) (g v) v := by
      intro v hv
      rw [Set.uIcc_of_le hle] at hv
      have hv1 : 0 < v := lt_of_lt_of_le hε.1 hv.1
      have hv2 : 0 < u - v := by linarith [hv.2, hε.1]
      have h1 := hasDerivAt_heatOp b₁ lam₁ hv1
      have h2 := (hasDerivAt_heatOp b₂ lam₂ hv2).scomp v (hasDerivAt_const_sub u v)
      have hmul := h1.fun_mul h2
      refine hmul.congr_deriv ?_
      have hneg : (-1 : ℝ) • (-absDiracPowHeat b₂ lam₂ 2 (u - v)) =
          absDiracPowHeat b₂ lam₂ 2 (u - v) := by simp
      dsimp only [Function.comp_apply]
      rw [hneg, neg_mul]
      exact neg_sqHeat_mul_heatOp_add_heatOp_mul_sqHeat_perturb hD₁ W hD₂
        b₁ lam₁ heig₁ b₂ lam₂ heig₂ hv1 hv2
    have hcont : ContinuousOn g (Set.uIcc ε (u - ε)) := by
      rw [Set.uIcc_of_le hle]
      intro v hv
      have hv1 : 0 < v := lt_of_lt_of_le hε.1 hv.1
      have hv2 : 0 < u - v := by linarith [hv.2, hε.1]
      have hc_sub : ContinuousAt (fun r ↦ u - r) v :=
        (continuous_const.sub continuous_id).continuousAt
      have hc1 := ((hasDerivAt_diracHeat b₁ lam₁ hv1).continuousAt.mul
        (continuousAt_const (y := W))).mul
        ((hasDerivAt_heatOp b₂ lam₂ hv2).continuousAt.comp hc_sub)
      have hc2 := ((hasDerivAt_heatOp b₁ lam₁ hv1).continuousAt.mul
        (continuousAt_const (y := W))).mul
        ((hasDerivAt_diracHeat b₂ lam₂ hv2).continuousAt.comp hc_sub)
      exact (hc1.add hc2).continuousWithinAt
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rw [sub_sub_cancel] at hint
    exact congrArg (fun T : H →L[ℂ] H ↦ T x) hint.symm
  have hnorm_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖(heatOp b₁ lam₁ (u - ε) * heatOp b₂ lam₂ ε -
        heatOp b₁ lam₁ ε * heatOp b₂ lam₂ (u - ε)) x‖ ≤
        8 * Real.sqrt u * ‖W‖ * ‖x‖ := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < u / 4 by positivity)] with ε hε
    rw [hftc ε hε]
    have hle : ε ≤ u - ε := by linarith [hε.1, hε.2]
    have hbd : ∀ v ∈ Set.Ioc ε (u - ε),
        ‖g v‖ ≤ 2 * ‖W‖ * (v ^ (-(1 : ℝ) / 2) + (u - v) ^ (-(1 : ℝ) / 2)) := by
      intro v hv
      have hv1 : 0 < v := lt_trans hε.1 hv.1
      have hv2 : 0 < u - v := by linarith [hv.2, hε.1]
      have h1 : ‖diracHeat b₁ lam₁ v * W * heatOp b₂ lam₂ (u - v)‖ ≤
          2 * ‖W‖ * v ^ (-(1 : ℝ) / 2) := by
        calc ‖diracHeat b₁ lam₁ v * W * heatOp b₂ lam₂ (u - v)‖
            ≤ ‖diracHeat b₁ lam₁ v‖ * ‖W‖ * ‖heatOp b₂ lam₂ (u - v)‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ (2 * v ^ (-(1 : ℝ) / 2)) * ‖W‖ * 1 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right (norm_diracHeat_le_two b₁ lam₁ hv1)
                (norm_nonneg _)) (norm_heatOp_le_one b₂ lam₂ _) (norm_nonneg _) (by positivity)
          _ = 2 * ‖W‖ * v ^ (-(1 : ℝ) / 2) := by ring
      have h2 : ‖heatOp b₁ lam₁ v * W * diracHeat b₂ lam₂ (u - v)‖ ≤
          2 * ‖W‖ * (u - v) ^ (-(1 : ℝ) / 2) := by
        calc ‖heatOp b₁ lam₁ v * W * diracHeat b₂ lam₂ (u - v)‖
            ≤ ‖heatOp b₁ lam₁ v‖ * ‖W‖ * ‖diracHeat b₂ lam₂ (u - v)‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ 1 * ‖W‖ * (2 * (u - v) ^ (-(1 : ℝ) / 2)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right (norm_heatOp_le_one b₁ lam₁ _)
                (norm_nonneg _)) (norm_diracHeat_le_two b₂ lam₂ hv2) (norm_nonneg _) (by positivity)
          _ = 2 * ‖W‖ * (u - v) ^ (-(1 : ℝ) / 2) := by ring
      calc ‖g v‖ ≤ ‖diracHeat b₁ lam₁ v * W * heatOp b₂ lam₂ (u - v)‖ +
            ‖heatOp b₁ lam₁ v * W * diracHeat b₂ lam₂ (u - v)‖ := norm_add_le _ _
        _ ≤ 2 * ‖W‖ * v ^ (-(1 : ℝ) / 2) + 2 * ‖W‖ * (u - v) ^ (-(1 : ℝ) / 2) := add_le_add h1 h2
        _ = 2 * ‖W‖ * (v ^ (-(1 : ℝ) / 2) + (u - v) ^ (-(1 : ℝ) / 2)) := by ring
    have hint_r : IntervalIntegrable
        (fun v ↦ 2 * ‖W‖ * (v ^ (-(1 : ℝ) / 2) + (u - v) ^ (-(1 : ℝ) / 2))) volume ε (u - ε) := by
      have hc1 : ContinuousOn (fun v : ℝ ↦ v ^ (-(1 : ℝ) / 2)) (Set.uIcc ε (u - ε)) := by
        rw [Set.uIcc_of_le hle]
        exact fun v hv ↦ (Real.continuousAt_rpow_const v _
          (Or.inl (lt_of_lt_of_le hε.1 hv.1).ne')).continuousWithinAt
      have hc2 : ContinuousOn (fun v : ℝ ↦ (u - v) ^ (-(1 : ℝ) / 2)) (Set.uIcc ε (u - ε)) := by
        rw [Set.uIcc_of_le hle]
        exact fun v hv ↦ ((Real.continuousAt_rpow_const (u - v) _
          (Or.inl (by linarith [hv.2, hε.1] : u - v ≠ 0))).comp
          ((continuous_const.sub continuous_id).continuousAt)).continuousWithinAt
      exact (continuousOn_const.mul (hc1.add hc2)).intervalIntegrable
    have hint_val : ∫ v in ε..(u - ε),
        2 * ‖W‖ * (v ^ (-(1 : ℝ) / 2) + (u - v) ^ (-(1 : ℝ) / 2)) ≤ 8 * Real.sqrt u * ‖W‖ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
      · rw [integral_rpow_neg_half_Icc hε.1 hle,
          integral_sub_rpow_neg_half_Icc hle (by linarith [hε.1]), sub_sub_cancel]
        have hsq_le : Real.sqrt (u - ε) ≤ Real.sqrt u := Real.sqrt_le_sqrt (by linarith [hε.1])
        have hsq_nn : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg _
        nlinarith [norm_nonneg W]
      · exact (ContinuousOn.intervalIntegrable fun v hv ↦ by
          rw [Set.uIcc_of_le hle] at hv
          exact (Real.continuousAt_rpow_const v _
            (Or.inl (lt_of_lt_of_le hε.1 hv.1).ne')).continuousWithinAt)
      · exact (ContinuousOn.intervalIntegrable fun v hv ↦ by
          rw [Set.uIcc_of_le hle] at hv
          exact ((Real.continuousAt_rpow_const (u - v) _
            (Or.inl (by linarith [hv.2, hε.1] : u - v ≠ 0))).comp
            ((continuous_const.sub continuous_id).continuousAt)).continuousWithinAt)
    have hnorm_int : ‖∫ v in ε..(u - ε), g v‖ ≤ 8 * Real.sqrt u * ‖W‖ :=
      (intervalIntegral.norm_integral_le_of_norm_le hle
        (ae_of_all _ hbd) hint_r).trans hint_val
    exact ((∫ v in ε..(u - ε), g v).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hnorm_int (norm_nonneg x))
  have htend1 : Tendsto (fun ε ↦ (heatOp b₁ lam₁ (u - ε) * heatOp b₂ lam₂ ε) x)
      (𝓝[>] 0) (𝓝 (heatOp b₁ lam₁ u x)) := by
    have hT : Tendsto (fun ε ↦ heatOp b₁ lam₁ (u - ε)) (𝓝[>] 0) (𝓝 (heatOp b₁ lam₁ u)) := by
      exact (hasDerivAt_heatOp b₁ lam₁ hu).continuousAt.tendsto.comp (tendsto_sub_nhdsGT_zero u)
    exact tendsto_op_mul_heatOp_zero_apply b₂ lam₂ hT x
  have htend2 : Tendsto (fun ε ↦ (heatOp b₁ lam₁ ε * heatOp b₂ lam₂ (u - ε)) x)
      (𝓝[>] 0) (𝓝 (heatOp b₂ lam₂ u x)) := by
    have hy : Tendsto (fun ε ↦ heatOp b₂ lam₂ (u - ε) x) (𝓝[>] 0) (𝓝 (heatOp b₂ lam₂ u x)) := by
      have hT : Tendsto (fun ε ↦ heatOp b₂ lam₂ (u - ε)) (𝓝[>] 0) (𝓝 (heatOp b₂ lam₂ u)) := by
        exact (hasDerivAt_heatOp b₂ lam₂ hu).continuousAt.tendsto.comp (tendsto_sub_nhdsGT_zero u)
      exact (ContinuousLinearMap.apply ℂ H x).continuous.continuousAt.tendsto.comp hT
    exact tendsto_heatOp_zero_apply b₁ lam₁ hy
  have htend_norm : Tendsto (fun ε ↦ ‖(heatOp b₁ lam₁ (u - ε) * heatOp b₂ lam₂ ε -
      heatOp b₁ lam₁ ε * heatOp b₂ lam₂ (u - ε)) x‖)
      (𝓝[>] 0) (𝓝 ‖(heatOp b₂ lam₂ u - heatOp b₁ lam₁ u) x‖) := by
    rw [sub_apply, norm_sub_rev]
    exact (htend1.sub htend2).norm
  exact le_of_tendsto htend_norm hnorm_ev

/-- **Uniform-in-time Lipschitz bound for `diracHeat` under bounded self-adjoint perturbation**:
if `D₂ = W +ᵥ D₁`, then `‖D₂ e^{-w D₂²} - D₁ e^{-w D₁²}‖ ≤ 21 ‖W‖` for ALL `w > 0`,
COMPLETELY INDEPENDENT OF `w`! -/
theorem norm_diracHeat_sub_le_of_perturb {κ₁ κ₂ : Type*}
    {D₁ : H →ₗ.[ℂ] H} (hD₁ : IsSelfAdjoint D₁) (W : H →L[ℂ] H)
    (hD₂ : IsSelfAdjoint ((W : H →ₗ[ℂ] H) +ᵥ D₁))
    (b₁ : HilbertBasis κ₁ ℂ H) (lam₁ : κ₁ → ℝ)
    (heig₁ : ∀ k, ∃ hk : b₁ k ∈ D₁.domain, D₁ ⟨b₁ k, hk⟩ = (lam₁ k : ℂ) • b₁ k)
    (b₂ : HilbertBasis κ₂ ℂ H) (lam₂ : κ₂ → ℝ)
    (heig₂ : ∀ j, ∃ hj : b₂ j ∈ ((W : H →ₗ[ℂ] H) +ᵥ D₁).domain,
      ((W : H →ₗ[ℂ] H) +ᵥ D₁) ⟨b₂ j, hj⟩ = (lam₂ j : ℂ) • b₂ j)
    {w : ℝ} (hw : 0 < w) :
    ‖diracHeat b₂ lam₂ w - diracHeat b₁ lam₁ w‖ ≤ 21 * ‖W‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hw2 : 0 < w / 2 := half_pos hw
  -- Part A: `[w / 2, w - ε]` gives `‖(DH₁(w) - DH₁(w/2) H₂(w/2)) x‖ ≤ 10 ‖W‖ ‖x‖`.
  let gA : ℝ → (H →L[ℂ] H) := fun v ↦
    absDiracPowHeat b₁ lam₁ 2 v * W * heatOp b₂ lam₂ (w - v) +
      diracHeat b₁ lam₁ v * W * diracHeat b₂ lam₂ (w - v)
  have hA_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖(diracHeat b₁ lam₁ (w - ε) * heatOp b₂ lam₂ ε -
        diracHeat b₁ lam₁ (w / 2) * heatOp b₂ lam₂ (w / 2)) x‖ ≤ 10 * ‖W‖ * ‖x‖ := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < w / 4 by positivity)] with ε hε
    have hle : w / 2 ≤ w - ε := by linarith [hε.1, hε.2]
    have hderiv : ∀ v ∈ Set.uIcc (w / 2) (w - ε),
        HasDerivAt (fun r ↦ diracHeat b₁ lam₁ r * heatOp b₂ lam₂ (w - r)) (gA v) v := by
      intro v hv
      rw [Set.uIcc_of_le hle] at hv
      have hv1 : 0 < v := lt_of_lt_of_le hw2 hv.1
      have hv2 : 0 < w - v := by linarith [hv.2, hε.1]
      have h1 := hasDerivAt_diracHeat b₁ lam₁ hv1
      have h2 := (hasDerivAt_heatOp b₂ lam₂ hv2).scomp v (hasDerivAt_const_sub w v)
      refine (h1.fun_mul h2).congr_deriv ?_
      have hneg : (-1 : ℝ) • (-absDiracPowHeat b₂ lam₂ 2 (w - v)) =
          absDiracPowHeat b₂ lam₂ 2 (w - v) := by simp
      dsimp only [Function.comp_apply]
      rw [hneg, neg_mul]
      exact neg_cubicHeat_mul_heatOp_add_diracHeat_mul_sqHeat_perturb hD₁ W hD₂
        b₁ lam₁ heig₁ b₂ lam₂ heig₂ hv1 hv2
    have hcont : ContinuousOn gA (Set.uIcc (w / 2) (w - ε)) := by
      rw [Set.uIcc_of_le hle]
      intro v hv
      have hv1 : 0 < v := lt_of_lt_of_le hw2 hv.1
      have hv2 : 0 < w - v := by linarith [hv.2, hε.1]
      have hc_sub : ContinuousAt (fun r ↦ w - r) v :=
        (continuous_const.sub continuous_id).continuousAt
      have hc1 := ((hasDerivAt_absDiracPowHeat b₁ lam₁ 2 hv1).continuousAt.mul
        (continuousAt_const (y := W))).mul
        ((hasDerivAt_heatOp b₂ lam₂ hv2).continuousAt.comp hc_sub)
      have hc2 := ((hasDerivAt_diracHeat b₁ lam₁ hv1).continuousAt.mul
        (continuousAt_const (y := W))).mul
        ((hasDerivAt_diracHeat b₂ lam₂ hv2).continuousAt.comp hc_sub)
      exact (hc1.add hc2).continuousWithinAt
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rw [sub_sub_cancel, show w - w / 2 = w / 2 by ring] at hint
    rw [show (diracHeat b₁ lam₁ (w - ε) * heatOp b₂ lam₂ ε -
        diracHeat b₁ lam₁ (w / 2) * heatOp b₂ lam₂ (w / 2)) x =
        (∫ v in (w / 2)..(w - ε), gA v) x from congrArg (fun T : H →L[ℂ] H ↦ T x) hint.symm]
    have hbd : ∀ v ∈ Set.Ioc (w / 2) (w - ε),
        ‖gA v‖ ≤ ‖W‖ * (2 * (w / 2)⁻¹ +
          4 * (w / 2) ^ (-(1 : ℝ) / 2) * (w - v) ^ (-(1 : ℝ) / 2)) := by
      intro v hv
      have hv1 : 0 < v := lt_trans hw2 hv.1
      have hv2 : 0 < w - v := by linarith [hv.2, hε.1]
      have hinv_le : v⁻¹ ≤ (w / 2)⁻¹ := inv_anti₀ hw2 hv.1.le
      have hrpow_le : v ^ (-(1 : ℝ) / 2) ≤ (w / 2) ^ (-(1 : ℝ) / 2) := by
        rw [neg_div, Real.rpow_neg hv1.le, Real.rpow_neg hw2.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hw2 _)
          (Real.rpow_le_rpow hw2.le hv.1.le (by positivity))
      have h1 : ‖absDiracPowHeat b₁ lam₁ 2 v * W * heatOp b₂ lam₂ (w - v)‖ ≤
          ‖W‖ * (2 * (w / 2)⁻¹) := by
        calc ‖absDiracPowHeat b₁ lam₁ 2 v * W * heatOp b₂ lam₂ (w - v)‖
            ≤ ‖absDiracPowHeat b₁ lam₁ 2 v‖ * ‖W‖ * ‖heatOp b₂ lam₂ (w - v)‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ (2 * (w / 2)⁻¹) * ‖W‖ * 1 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right
                ((norm_sqHeat_le_two b₁ lam₁ hv1).trans (by linarith)) (norm_nonneg _))
                (norm_heatOp_le_one b₂ lam₂ _) (norm_nonneg _) (by positivity)
          _ = ‖W‖ * (2 * (w / 2)⁻¹) := by ring
      have h2 : ‖diracHeat b₁ lam₁ v * W * diracHeat b₂ lam₂ (w - v)‖ ≤
          ‖W‖ * (4 * (w / 2) ^ (-(1 : ℝ) / 2) * (w - v) ^ (-(1 : ℝ) / 2)) := by
        calc ‖diracHeat b₁ lam₁ v * W * diracHeat b₂ lam₂ (w - v)‖
            ≤ ‖diracHeat b₁ lam₁ v‖ * ‖W‖ * ‖diracHeat b₂ lam₂ (w - v)‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ (2 * (w / 2) ^ (-(1 : ℝ) / 2)) * ‖W‖ * (2 * (w - v) ^ (-(1 : ℝ) / 2)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right
                ((norm_diracHeat_le_two b₁ lam₁ hv1).trans (by linarith)) (norm_nonneg _))
                (norm_diracHeat_le_two b₂ lam₂ hv2) (norm_nonneg _) (by positivity)
          _ = ‖W‖ * (4 * (w / 2) ^ (-(1 : ℝ) / 2) * (w - v) ^ (-(1 : ℝ) / 2)) := by ring
      calc ‖gA v‖ ≤ _ + _ := norm_add_le _ _
        _ ≤ _ + _ := add_le_add h1 h2
        _ = _ := by ring
    have hc_sub :
        ContinuousOn (fun v : ℝ ↦ (w - v) ^ (-(1 : ℝ) / 2)) (Set.uIcc (w / 2) (w - ε)) := by
      rw [Set.uIcc_of_le hle]
      exact fun v hv ↦ ((Real.continuousAt_rpow_const (w - v) _
        (Or.inl (by linarith [hv.2, hε.1] : w - v ≠ 0))).comp
        ((continuous_const.sub continuous_id).continuousAt)).continuousWithinAt
    have hint_r : IntervalIntegrable (fun v ↦ ‖W‖ * (2 * (w / 2)⁻¹ +
        4 * (w / 2) ^ (-(1 : ℝ) / 2) * (w - v) ^ (-(1 : ℝ) / 2))) volume (w / 2) (w - ε) :=
      (continuousOn_const.mul (continuousOn_const.add
        (continuousOn_const.mul hc_sub))).intervalIntegrable
    have hint_val : ∫ v in (w / 2)..(w - ε), ‖W‖ * (2 * (w / 2)⁻¹ +
        4 * (w / 2) ^ (-(1 : ℝ) / 2) * (w - v) ^ (-(1 : ℝ) / 2)) ≤ 10 * ‖W‖ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        intervalIntegrable_const (hc_sub.intervalIntegrable.const_mul _),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
        integral_sub_rpow_neg_half_Icc hle (by linarith [hε.1]),
        show w - w / 2 = w / 2 by ring, sub_sub_cancel]
      have hterm1 : (w - ε - w / 2) * (2 * (w / 2)⁻¹) ≤ 2 := by
        have h1 : w - ε - w / 2 ≤ w / 2 := by linarith [hε.1]
        calc (w - ε - w / 2) * (2 * (w / 2)⁻¹)
            ≤ (w / 2) * (2 * (w / 2)⁻¹) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 2 := by field_simp [hw2.ne']
      have hterm2 :
          4 * (w / 2) ^ (-(1 : ℝ) / 2) * (2 * Real.sqrt (w / 2) - 2 * Real.sqrt ε) ≤ 8 := by
        have hmul : (w / 2) ^ (-(1 : ℝ) / 2) * Real.sqrt (w / 2) = 1 := by
          rw [Real.sqrt_eq_rpow, neg_div, Real.rpow_neg hw2.le]
          exact inv_mul_cancel₀ (Real.rpow_pos_of_pos hw2 _).ne'
        have hle2 : 2 * Real.sqrt (w / 2) - 2 * Real.sqrt ε ≤ 2 * Real.sqrt (w / 2) := by
          linarith [Real.sqrt_nonneg ε]
        calc 4 * (w / 2) ^ (-(1 : ℝ) / 2) * (2 * Real.sqrt (w / 2) - 2 * Real.sqrt ε)
            ≤ 4 * (w / 2) ^ (-(1 : ℝ) / 2) * (2 * Real.sqrt (w / 2)) :=
              mul_le_mul_of_nonneg_left hle2 (by positivity)
          _ = 8 * ((w / 2) ^ (-(1 : ℝ) / 2) * Real.sqrt (w / 2)) := by ring
          _ = 8 := by rw [hmul, mul_one]
      nlinarith [norm_nonneg W]
    have hnorm_int : ‖∫ v in (w / 2)..(w - ε), gA v‖ ≤ 10 * ‖W‖ :=
      (intervalIntegral.norm_integral_le_of_norm_le hle
        (ae_of_all _ hbd) hint_r).trans hint_val
    exact ((∫ v in (w / 2)..(w - ε), gA v).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hnorm_int (norm_nonneg x))
  have hA : ‖(diracHeat b₁ lam₁ w - diracHeat b₁ lam₁ (w / 2) * heatOp b₂ lam₂ (w / 2)) x‖ ≤
      10 * ‖W‖ * ‖x‖ := by
    have hT : Tendsto (fun ε ↦ diracHeat b₁ lam₁ (w - ε)) (𝓝[>] 0) (𝓝 (diracHeat b₁ lam₁ w)) := by
      exact (hasDerivAt_diracHeat b₁ lam₁ hw).continuousAt.tendsto.comp (tendsto_sub_nhdsGT_zero w)
    have ht := ((tendsto_op_mul_heatOp_zero_apply b₂ lam₂ hT x).sub
      (tendsto_const_nhds (x := (diracHeat b₁ lam₁ (w / 2) * heatOp b₂ lam₂ (w / 2)) x))).norm
    exact le_of_tendsto ht hA_ev
  -- Part B: `[ε, w / 2]` gives `‖(H₁(w/2) DH₂(w/2) - DH₂(w)) x‖ ≤ 10 ‖W‖ ‖x‖`.
  let gB : ℝ → (H →L[ℂ] H) := fun v ↦
    diracHeat b₁ lam₁ v * W * diracHeat b₂ lam₂ (w - v) +
      heatOp b₁ lam₁ v * W * absDiracPowHeat b₂ lam₂ 2 (w - v)
  have hB_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖(heatOp b₁ lam₁ (w / 2) * diracHeat b₂ lam₂ (w / 2) -
        heatOp b₁ lam₁ ε * diracHeat b₂ lam₂ (w - ε)) x‖ ≤ 10 * ‖W‖ * ‖x‖ := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < w / 4 by positivity)] with ε hε
    have hle : ε ≤ w / 2 := by linarith [hε.1, hε.2]
    have hderiv : ∀ v ∈ Set.uIcc ε (w / 2),
        HasDerivAt (fun r ↦ heatOp b₁ lam₁ r * diracHeat b₂ lam₂ (w - r)) (gB v) v := by
      intro v hv
      rw [Set.uIcc_of_le hle] at hv
      have hv1 : 0 < v := lt_of_lt_of_le hε.1 hv.1
      have hv2 : 0 < w - v := by linarith [hv.2, hw2]
      have h1 := hasDerivAt_heatOp b₁ lam₁ hv1
      have h2 := (hasDerivAt_diracHeat b₂ lam₂ hv2).scomp v (hasDerivAt_const_sub w v)
      refine (h1.fun_mul h2).congr_deriv ?_
      have hneg : (-1 : ℝ) •
          (-(diracHeat b₂ lam₂ ((w - v) / 2) * absDiracPowHeat b₂ lam₂ 2 ((w - v) / 2))) =
          diracHeat b₂ lam₂ ((w - v) / 2) * absDiracPowHeat b₂ lam₂ 2 ((w - v) / 2) := by simp
      dsimp only [Function.comp_apply]
      rw [hneg, neg_mul]
      exact neg_sqHeat_mul_diracHeat_add_heatOp_mul_cubicHeat_perturb hD₁ W hD₂
        b₁ lam₁ heig₁ b₂ lam₂ heig₂ hv1 hv2
    have hcont : ContinuousOn gB (Set.uIcc ε (w / 2)) := by
      rw [Set.uIcc_of_le hle]
      intro v hv
      have hv1 : 0 < v := lt_of_lt_of_le hε.1 hv.1
      have hv2 : 0 < w - v := by linarith [hv.2, hw2]
      have hc_sub : ContinuousAt (fun r ↦ w - r) v :=
        (continuous_const.sub continuous_id).continuousAt
      have hc1 := ((hasDerivAt_diracHeat b₁ lam₁ hv1).continuousAt.mul
        (continuousAt_const (y := W))).mul
        ((hasDerivAt_diracHeat b₂ lam₂ hv2).continuousAt.comp hc_sub)
      have hc2 := ((hasDerivAt_heatOp b₁ lam₁ hv1).continuousAt.mul
        (continuousAt_const (y := W))).mul
        ((hasDerivAt_absDiracPowHeat b₂ lam₂ 2 hv2).continuousAt.comp hc_sub)
      exact (hc1.add hc2).continuousWithinAt
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rw [show w - w / 2 = w / 2 by ring] at hint
    rw [show (heatOp b₁ lam₁ (w / 2) * diracHeat b₂ lam₂ (w / 2) -
        heatOp b₁ lam₁ ε * diracHeat b₂ lam₂ (w - ε)) x =
        (∫ v in ε..(w / 2), gB v) x from congrArg (fun T : H →L[ℂ] H ↦ T x) hint.symm]
    have hbd : ∀ v ∈ Set.Ioc ε (w / 2),
        ‖gB v‖ ≤ ‖W‖ * (4 * (w / 2) ^ (-(1 : ℝ) / 2) * v ^ (-(1 : ℝ) / 2) +
          2 * (w / 2)⁻¹) := by
      intro v hv
      have hv1 : 0 < v := lt_trans hε.1 hv.1
      have hv2 : w / 2 ≤ w - v := by linarith [hv.2]
      have hv2_pos : 0 < w - v := lt_of_lt_of_le hw2 hv2
      have hinv_le : (w - v)⁻¹ ≤ (w / 2)⁻¹ := inv_anti₀ hw2 hv2
      have hrpow_le : (w - v) ^ (-(1 : ℝ) / 2) ≤ (w / 2) ^ (-(1 : ℝ) / 2) := by
        rw [neg_div, Real.rpow_neg hv2_pos.le, Real.rpow_neg hw2.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hw2 _)
          (Real.rpow_le_rpow hw2.le hv2 (by positivity))
      have h1 : ‖diracHeat b₁ lam₁ v * W * diracHeat b₂ lam₂ (w - v)‖ ≤
          ‖W‖ * (4 * (w / 2) ^ (-(1 : ℝ) / 2) * v ^ (-(1 : ℝ) / 2)) := by
        calc ‖diracHeat b₁ lam₁ v * W * diracHeat b₂ lam₂ (w - v)‖
            ≤ ‖diracHeat b₁ lam₁ v‖ * ‖W‖ * ‖diracHeat b₂ lam₂ (w - v)‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ (2 * v ^ (-(1 : ℝ) / 2)) * ‖W‖ * (2 * (w / 2) ^ (-(1 : ℝ) / 2)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right
                (norm_diracHeat_le_two b₁ lam₁ hv1) (norm_nonneg _))
                ((norm_diracHeat_le_two b₂ lam₂ hv2_pos).trans (by linarith))
                (norm_nonneg _) (by positivity)
          _ = ‖W‖ * (4 * (w / 2) ^ (-(1 : ℝ) / 2) * v ^ (-(1 : ℝ) / 2)) := by ring
      have h2 : ‖heatOp b₁ lam₁ v * W * absDiracPowHeat b₂ lam₂ 2 (w - v)‖ ≤
          ‖W‖ * (2 * (w / 2)⁻¹) := by
        calc ‖heatOp b₁ lam₁ v * W * absDiracPowHeat b₂ lam₂ 2 (w - v)‖
            ≤ ‖heatOp b₁ lam₁ v‖ * ‖W‖ * ‖absDiracPowHeat b₂ lam₂ 2 (w - v)‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ 1 * ‖W‖ * (2 * (w / 2)⁻¹) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right (norm_heatOp_le_one b₁ lam₁ _)
                (norm_nonneg _)) ((norm_sqHeat_le_two b₂ lam₂ hv2_pos).trans (by linarith))
                (norm_nonneg _) (by positivity)
          _ = ‖W‖ * (2 * (w / 2)⁻¹) := by ring
      calc ‖gB v‖ ≤ _ + _ := norm_add_le _ _
        _ ≤ _ + _ := add_le_add h1 h2
        _ = _ := by ring
    have hc_v : ContinuousOn (fun v : ℝ ↦ v ^ (-(1 : ℝ) / 2)) (Set.uIcc ε (w / 2)) := by
      rw [Set.uIcc_of_le hle]
      exact fun v hv ↦ (Real.continuousAt_rpow_const v _
        (Or.inl (lt_of_lt_of_le hε.1 hv.1).ne')).continuousWithinAt
    have hint_r : IntervalIntegrable (fun v ↦ ‖W‖ * (4 * (w / 2) ^ (-(1 : ℝ) / 2) *
        v ^ (-(1 : ℝ) / 2) + 2 * (w / 2)⁻¹)) volume ε (w / 2) :=
      (continuousOn_const.mul ((continuousOn_const.mul hc_v).add
        continuousOn_const)).intervalIntegrable
    have hint_val : ∫ v in ε..(w / 2), ‖W‖ * (4 * (w / 2) ^ (-(1 : ℝ) / 2) *
        v ^ (-(1 : ℝ) / 2) + 2 * (w / 2)⁻¹) ≤ 10 * ‖W‖ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (hc_v.intervalIntegrable.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
        integral_rpow_neg_half_Icc hε.1 hle]
      have hterm1 :
          4 * (w / 2) ^ (-(1 : ℝ) / 2) * (2 * Real.sqrt (w / 2) - 2 * Real.sqrt ε) ≤ 8 := by
        have hmul : (w / 2) ^ (-(1 : ℝ) / 2) * Real.sqrt (w / 2) = 1 := by
          rw [Real.sqrt_eq_rpow, neg_div, Real.rpow_neg hw2.le]
          exact inv_mul_cancel₀ (Real.rpow_pos_of_pos hw2 _).ne'
        have hle2 : 2 * Real.sqrt (w / 2) - 2 * Real.sqrt ε ≤ 2 * Real.sqrt (w / 2) := by
          linarith [Real.sqrt_nonneg ε]
        calc 4 * (w / 2) ^ (-(1 : ℝ) / 2) * (2 * Real.sqrt (w / 2) - 2 * Real.sqrt ε)
            ≤ 4 * (w / 2) ^ (-(1 : ℝ) / 2) * (2 * Real.sqrt (w / 2)) :=
              mul_le_mul_of_nonneg_left hle2 (by positivity)
          _ = 8 * ((w / 2) ^ (-(1 : ℝ) / 2) * Real.sqrt (w / 2)) := by ring
          _ = 8 := by rw [hmul, mul_one]
      have hterm2 : (w / 2 - ε) * (2 * (w / 2)⁻¹) ≤ 2 := by
        have h1 : w / 2 - ε ≤ w / 2 := by linarith [hε.1]
        calc (w / 2 - ε) * (2 * (w / 2)⁻¹)
            ≤ (w / 2) * (2 * (w / 2)⁻¹) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 2 := by field_simp [hw2.ne']
      nlinarith [norm_nonneg W]
    have hnorm_int : ‖∫ v in ε..(w / 2), gB v‖ ≤ 10 * ‖W‖ :=
      (intervalIntegral.norm_integral_le_of_norm_le hle
        (ae_of_all _ hbd) hint_r).trans hint_val
    exact ((∫ v in ε..(w / 2), gB v).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hnorm_int (norm_nonneg x))
  have hB : ‖(heatOp b₁ lam₁ (w / 2) * diracHeat b₂ lam₂ (w / 2) - diracHeat b₂ lam₂ w) x‖ ≤
      10 * ‖W‖ * ‖x‖ := by
    have hy : Tendsto (fun ε ↦ diracHeat b₂ lam₂ (w - ε) x)
        (𝓝[>] 0) (𝓝 (diracHeat b₂ lam₂ w x)) := by
      have hT : Tendsto (fun ε ↦ diracHeat b₂ lam₂ (w - ε))
          (𝓝[>] 0) (𝓝 (diracHeat b₂ lam₂ w)) :=
        (hasDerivAt_diracHeat b₂ lam₂ hw).continuousAt.tendsto.comp (tendsto_sub_nhdsGT_zero w)
      exact (ContinuousLinearMap.apply ℂ H x).continuous.continuousAt.tendsto.comp hT
    have ht := ((tendsto_const_nhds
      (x := (heatOp b₁ lam₁ (w / 2) * diracHeat b₂ lam₂ (w / 2)) x)).sub
      (tendsto_heatOp_zero_apply b₁ lam₁ hy)).norm
    exact le_of_tendsto ht hB_ev
  -- Part C: midpoint cancellation `DH₁(w/2) H₂(w/2) - H₁(w/2) DH₂(w/2) = -(H₁(w/2) W H₂(w/2))`.
  have hC_eq := diracHeat_mul_heatOp_sub_heatOp_mul_diracHeat_perturb hD₁ W hD₂
    b₁ lam₁ heig₁ b₂ lam₂ heig₂ hw2 hw2
  have hC : ‖(diracHeat b₁ lam₁ (w / 2) * heatOp b₂ lam₂ (w / 2) -
      heatOp b₁ lam₁ (w / 2) * diracHeat b₂ lam₂ (w / 2)) x‖ ≤ ‖W‖ * ‖x‖ := by
    rw [hC_eq, neg_apply, norm_neg]
    have hnorm : ‖heatOp b₁ lam₁ (w / 2) * W * heatOp b₂ lam₂ (w / 2)‖ ≤ ‖W‖ := by
      calc ‖heatOp b₁ lam₁ (w / 2) * W * heatOp b₂ lam₂ (w / 2)‖
          ≤ ‖heatOp b₁ lam₁ (w / 2)‖ * ‖W‖ * ‖heatOp b₂ lam₂ (w / 2)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * ‖W‖ * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (norm_heatOp_le_one b₁ lam₁ _)
              (norm_nonneg _)) (norm_heatOp_le_one b₂ lam₂ _) (norm_nonneg _) (by positivity)
        _ = ‖W‖ := by ring
    exact ((heatOp b₁ lam₁ (w / 2) * W * heatOp b₂ lam₂ (w / 2)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg x))
  have hsplit : (diracHeat b₂ lam₂ w - diracHeat b₁ lam₁ w) x =
      -((diracHeat b₁ lam₁ w - diracHeat b₁ lam₁ (w / 2) * heatOp b₂ lam₂ (w / 2)) x) -
      (heatOp b₁ lam₁ (w / 2) * diracHeat b₂ lam₂ (w / 2) - diracHeat b₂ lam₂ w) x -
      (diracHeat b₁ lam₁ (w / 2) * heatOp b₂ lam₂ (w / 2) -
        heatOp b₁ lam₁ (w / 2) * diracHeat b₂ lam₂ (w / 2)) x := by
    simp only [sub_apply]; abel
  rw [hsplit]
  have htri1 := norm_sub_le
    (-((diracHeat b₁ lam₁ w - diracHeat b₁ lam₁ (w / 2) * heatOp b₂ lam₂ (w / 2)) x) -
      (heatOp b₁ lam₁ (w / 2) * diracHeat b₂ lam₂ (w / 2) - diracHeat b₂ lam₂ w) x)
    ((diracHeat b₁ lam₁ (w / 2) * heatOp b₂ lam₂ (w / 2) -
      heatOp b₁ lam₁ (w / 2) * diracHeat b₂ lam₂ (w / 2)) x)
  have htri2 := norm_sub_le
    (-((diracHeat b₁ lam₁ w - diracHeat b₁ lam₁ (w / 2) * heatOp b₂ lam₂ (w / 2)) x))
    ((heatOp b₁ lam₁ (w / 2) * diracHeat b₂ lam₂ (w / 2) - diracHeat b₂ lam₂ w) x)
  rw [norm_neg] at htri2
  linarith

/-- Interval integrability of the operator-valued Duhamel integrand on `[0, u]`. -/
theorem intervalIntegrable_duhamel_op {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (W : H →L[ℂ] H) {u : ℝ} (hu : 0 < u) :
    IntervalIntegrable
      (fun v ↦ diracHeat b lam v * W * heatOp b lam (u - v) +
        heatOp b lam v * W * diracHeat b lam (u - v)) volume 0 u := by
  let f : ℝ → (H →L[ℂ] H) := fun v ↦
    diracHeat b lam v * W * heatOp b lam (u - v) + heatOp b lam v * W * diracHeat b lam (u - v)
  have hcont : ContinuousOn f (Set.Ioo 0 u) := by
    intro v hv
    have hv1 : 0 < v := hv.1
    have hv2 : 0 < u - v := sub_pos.mpr hv.2
    have hc_sub : ContinuousAt (fun r ↦ u - r) v :=
      (continuous_const.sub continuous_id).continuousAt
    have hc1 := ((hasDerivAt_diracHeat b lam hv1).continuousAt.mul
      (continuousAt_const (y := W))).mul
      ((hasDerivAt_heatOp b lam hv2).continuousAt.comp hc_sub)
    have hc2 := ((hasDerivAt_heatOp b lam hv1).continuousAt.mul
      (continuousAt_const (y := W))).mul
      ((hasDerivAt_diracHeat b lam hv2).continuousAt.comp hc_sub)
    exact (hc1.add hc2).continuousWithinAt
  have hmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 u)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact hcont.aestronglyMeasurable measurableSet_Ioo
  have hdom : IntervalIntegrable
      (fun v : ℝ ↦ 2 * ‖W‖ * (v ^ (-(1 : ℝ) / 2) + (u - v) ^ (-(1 : ℝ) / 2))) volume 0 u := by
    have h1 : IntervalIntegrable (fun v : ℝ ↦ v ^ (-(1 : ℝ) / 2)) volume 0 u :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 : IntervalIntegrable (fun v : ℝ ↦ (u - v) ^ (-(1 : ℝ) / 2)) volume 0 u := by
      simpa using (h1.comp_sub_left u).symm
    exact (h1.add h2).const_mul (2 * ‖W‖)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le] at hdom ⊢
  refine hdom.mono' hmeas ?_
  have hae_ioo : ∀ᵐ v ∂(volume.restrict (Set.Ioc (0 : ℝ) u)), v ∈ Set.Ioo (0 : ℝ) u := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    have hne : ∀ᵐ v : ℝ ∂volume, v ≠ u := by
      rw [ae_iff]; simp
    filter_upwards [hne] with v hv hmem
    exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hv⟩
  filter_upwards [hae_ioo] with v hv
  have hv1 : 0 < v := hv.1
  have hv2 : 0 < u - v := sub_pos.mpr hv.2
  have h1 : ‖diracHeat b lam v * W * heatOp b lam (u - v)‖ ≤ 2 * ‖W‖ * v ^ (-(1 : ℝ) / 2) := by
    calc ‖diracHeat b lam v * W * heatOp b lam (u - v)‖
        ≤ ‖diracHeat b lam v‖ * ‖W‖ * ‖heatOp b lam (u - v)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (2 * v ^ (-(1 : ℝ) / 2)) * ‖W‖ * 1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (norm_diracHeat_le_two b lam hv1)
            (norm_nonneg _)) (norm_heatOp_le_one b lam _) (norm_nonneg _) (by positivity)
      _ = 2 * ‖W‖ * v ^ (-(1 : ℝ) / 2) := by ring
  have h2 : ‖heatOp b lam v * W * diracHeat b lam (u - v)‖ ≤
      2 * ‖W‖ * (u - v) ^ (-(1 : ℝ) / 2) := by
    calc ‖heatOp b lam v * W * diracHeat b lam (u - v)‖
        ≤ ‖heatOp b lam v‖ * ‖W‖ * ‖diracHeat b lam (u - v)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖W‖ * (2 * (u - v) ^ (-(1 : ℝ) / 2)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (norm_heatOp_le_one b lam _)
            (norm_nonneg _)) (norm_diracHeat_le_two b lam hv2) (norm_nonneg _) (by positivity)
      _ = 2 * ‖W‖ * (u - v) ^ (-(1 : ℝ) / 2) := by ring
  calc ‖f v‖ ≤ _ + _ := norm_add_le _ _
    _ ≤ _ + _ := add_le_add h1 h2
    _ = 2 * ‖W‖ * (v ^ (-(1 : ℝ) / 2) + (u - v) ^ (-(1 : ℝ) / 2)) := by ring

/-- **Quadratic Duhamel remainder bound**: for `D₂ = W +ᵥ D₁` and `u > 0`,
`‖e^{-u D₂²} - e^{-u D₁²} + ∫_0^u (DH₁(v) W H₁(u-v) + H₁(v) W DH₁(u-v)) dv‖ ≤ 53 u ‖W‖²`. -/
theorem norm_heatOp_sub_add_duhamel_le_of_perturb {κ₁ κ₂ : Type*}
    {D₁ : H →ₗ.[ℂ] H} (hD₁ : IsSelfAdjoint D₁) (W : H →L[ℂ] H)
    (hD₂ : IsSelfAdjoint ((W : H →ₗ[ℂ] H) +ᵥ D₁))
    (b₁ : HilbertBasis κ₁ ℂ H) (lam₁ : κ₁ → ℝ)
    (heig₁ : ∀ k, ∃ hk : b₁ k ∈ D₁.domain, D₁ ⟨b₁ k, hk⟩ = (lam₁ k : ℂ) • b₁ k)
    (b₂ : HilbertBasis κ₂ ℂ H) (lam₂ : κ₂ → ℝ)
    (heig₂ : ∀ j, ∃ hj : b₂ j ∈ ((W : H →ₗ[ℂ] H) +ᵥ D₁).domain,
      ((W : H →ₗ[ℂ] H) +ᵥ D₁) ⟨b₂ j, hj⟩ = (lam₂ j : ℂ) • b₂ j)
    {u : ℝ} (hu : 0 < u) :
    ‖heatOp b₂ lam₂ u - heatOp b₁ lam₁ u +
        ∫ v in (0 : ℝ)..u,
          (diracHeat b₁ lam₁ v * W * heatOp b₁ lam₁ (u - v) +
            heatOp b₁ lam₁ v * W * diracHeat b₁ lam₁ (u - v))‖ ≤
      53 * u * ‖W‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  let g12 : ℝ → (H →L[ℂ] H) := fun v ↦
    diracHeat b₁ lam₁ v * W * heatOp b₂ lam₂ (u - v) +
      heatOp b₁ lam₁ v * W * diracHeat b₂ lam₂ (u - v)
  let g11 : ℝ → (H →L[ℂ] H) := fun v ↦
    diracHeat b₁ lam₁ v * W * heatOp b₁ lam₁ (u - v) +
      heatOp b₁ lam₁ v * W * diracHeat b₁ lam₁ (u - v)
  have hg11_int : IntervalIntegrable g11 volume 0 u := intervalIntegrable_duhamel_op b₁ lam₁ W hu
  have hnorm_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖(heatOp b₁ lam₁ ε * heatOp b₂ lam₂ (u - ε) -
          heatOp b₁ lam₁ (u - ε) * heatOp b₂ lam₂ ε +
          ∫ v in ε..(u - ε), g11 v) x‖ ≤
        53 * u * ‖W‖ ^ 2 * ‖x‖ := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < u / 4 by positivity)] with ε hε
    have hle : ε ≤ u - ε := by linarith [hε.1, hε.2]
    have hderiv : ∀ v ∈ Set.uIcc ε (u - ε),
        HasDerivAt (fun r ↦ heatOp b₁ lam₁ r * heatOp b₂ lam₂ (u - r)) (g12 v) v := by
      intro v hv
      rw [Set.uIcc_of_le hle] at hv
      have hv1 : 0 < v := lt_of_lt_of_le hε.1 hv.1
      have hv2 : 0 < u - v := by linarith [hv.2, hε.1]
      refine ((hasDerivAt_heatOp b₁ lam₁ hv1).fun_mul
        ((hasDerivAt_heatOp b₂ lam₂ hv2).scomp v (hasDerivAt_const_sub u v))).congr_deriv ?_
      have hneg : (-1 : ℝ) • (-absDiracPowHeat b₂ lam₂ 2 (u - v)) =
          absDiracPowHeat b₂ lam₂ 2 (u - v) := by simp
      dsimp only [Function.comp_apply]
      rw [hneg, neg_mul]
      exact neg_sqHeat_mul_heatOp_add_heatOp_mul_sqHeat_perturb hD₁ W hD₂
        b₁ lam₁ heig₁ b₂ lam₂ heig₂ hv1 hv2
    have hcont12 : ContinuousOn g12 (Set.uIcc ε (u - ε)) := by
      rw [Set.uIcc_of_le hle]
      intro v hv
      have hv1 : 0 < v := lt_of_lt_of_le hε.1 hv.1
      have hv2 : 0 < u - v := by linarith [hv.2, hε.1]
      have hc_sub : ContinuousAt (fun r ↦ u - r) v :=
        (continuous_const.sub continuous_id).continuousAt
      exact (((hasDerivAt_diracHeat b₁ lam₁ hv1).continuousAt.mul
        (continuousAt_const (y := W))).mul
        ((hasDerivAt_heatOp b₂ lam₂ hv2).continuousAt.comp hc_sub) |>.add
        (((hasDerivAt_heatOp b₁ lam₁ hv1).continuousAt.mul
        (continuousAt_const (y := W))).mul
        ((hasDerivAt_diracHeat b₂ lam₂ hv2).continuousAt.comp hc_sub))).continuousWithinAt
    have hcont11 : ContinuousOn g11 (Set.uIcc ε (u - ε)) := by
      rw [Set.uIcc_of_le hle]
      intro v hv
      have hv1 : 0 < v := lt_of_lt_of_le hε.1 hv.1
      have hv2 : 0 < u - v := by linarith [hv.2, hε.1]
      have hc_sub : ContinuousAt (fun r ↦ u - r) v :=
        (continuous_const.sub continuous_id).continuousAt
      exact (((hasDerivAt_diracHeat b₁ lam₁ hv1).continuousAt.mul
        (continuousAt_const (y := W))).mul
        ((hasDerivAt_heatOp b₁ lam₁ hv2).continuousAt.comp hc_sub) |>.add
        (((hasDerivAt_heatOp b₁ lam₁ hv1).continuousAt.mul
        (continuousAt_const (y := W))).mul
        ((hasDerivAt_diracHeat b₁ lam₁ hv2).continuousAt.comp hc_sub))).continuousWithinAt
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont12.intervalIntegrable
    rw [sub_sub_cancel] at hint
    have heq : heatOp b₁ lam₁ ε * heatOp b₂ lam₂ (u - ε) -
        heatOp b₁ lam₁ (u - ε) * heatOp b₂ lam₂ ε + ∫ v in ε..(u - ε), g11 v =
        ∫ v in ε..(u - ε), (g11 v - g12 v) := by
      rw [intervalIntegral.integral_sub hcont11.intervalIntegrable hcont12.intervalIntegrable,
        hint]
      abel
    rw [heq]
    have hbd : ∀ v ∈ Set.Ioc ε (u - ε),
        ‖g11 v - g12 v‖ ≤ ‖W‖ ^ 2 * (16 * Real.sqrt u * v ^ (-(1 : ℝ) / 2) + 21) := by
      intro v hv
      have hv1 : 0 < v := lt_trans hε.1 hv.1
      have hv2 : 0 < u - v := by linarith [hv.2, hε.1]
      have hdiff_eq : g11 v - g12 v =
          -(diracHeat b₁ lam₁ v * W * (heatOp b₂ lam₂ (u - v) - heatOp b₁ lam₁ (u - v))) -
          (heatOp b₁ lam₁ v * W * (diracHeat b₂ lam₂ (u - v) - diracHeat b₁ lam₁ (u - v))) := by
        dsimp only [g11, g12]; noncomm_ring
      have h1 : ‖diracHeat b₁ lam₁ v * W * (heatOp b₂ lam₂ (u - v) - heatOp b₁ lam₁ (u - v))‖ ≤
          ‖W‖ ^ 2 * (16 * Real.sqrt u * v ^ (-(1 : ℝ) / 2)) := by
        have hsq : Real.sqrt (u - v) ≤ Real.sqrt u := Real.sqrt_le_sqrt (by linarith)
        have hlip := norm_heatOp_sub_le_of_perturb hD₁ W hD₂ b₁ lam₁ heig₁ b₂ lam₂ heig₂ hv2
        calc ‖diracHeat b₁ lam₁ v * W * (heatOp b₂ lam₂ (u - v) - heatOp b₁ lam₁ (u - v))‖
            ≤ ‖diracHeat b₁ lam₁ v‖ * ‖W‖ * ‖heatOp b₂ lam₂ (u - v) - heatOp b₁ lam₁ (u - v)‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ (2 * v ^ (-(1 : ℝ) / 2)) * ‖W‖ * (8 * Real.sqrt u * ‖W‖) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right (norm_diracHeat_le_two b₁ lam₁ hv1)
                (norm_nonneg _))
                (hlip.trans (by nlinarith [norm_nonneg W])) (norm_nonneg _) (by positivity)
          _ = ‖W‖ ^ 2 * (16 * Real.sqrt u * v ^ (-(1 : ℝ) / 2)) := by ring
      have h2 : ‖heatOp b₁ lam₁ v * W * (diracHeat b₂ lam₂ (u - v) - diracHeat b₁ lam₁ (u - v))‖ ≤
          ‖W‖ ^ 2 * 21 := by
        have hlip := norm_diracHeat_sub_le_of_perturb hD₁ W hD₂ b₁ lam₁ heig₁ b₂ lam₂ heig₂ hv2
        calc ‖heatOp b₁ lam₁ v * W * (diracHeat b₂ lam₂ (u - v) - diracHeat b₁ lam₁ (u - v))‖
            ≤ ‖heatOp b₁ lam₁ v‖ * ‖W‖ * ‖diracHeat b₂ lam₂ (u - v) - diracHeat b₁ lam₁ (u - v)‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ 1 * ‖W‖ * (21 * ‖W‖) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right (norm_heatOp_le_one b₁ lam₁ _)
                (norm_nonneg _)) hlip (norm_nonneg _) (by positivity)
          _ = ‖W‖ ^ 2 * 21 := by ring
      rw [hdiff_eq]
      have htri := norm_sub_le
        (-(diracHeat b₁ lam₁ v * W * (heatOp b₂ lam₂ (u - v) - heatOp b₁ lam₁ (u - v))))
        (heatOp b₁ lam₁ v * W * (diracHeat b₂ lam₂ (u - v) - diracHeat b₁ lam₁ (u - v)))
      rw [norm_neg] at htri
      linarith
    have hc_v : ContinuousOn (fun v : ℝ ↦ v ^ (-(1 : ℝ) / 2)) (Set.uIcc ε (u - ε)) := by
      rw [Set.uIcc_of_le hle]
      exact fun v hv ↦ (Real.continuousAt_rpow_const v _
        (Or.inl (lt_of_lt_of_le hε.1 hv.1).ne')).continuousWithinAt
    have hint_r : IntervalIntegrable
        (fun v ↦ ‖W‖ ^ 2 * (16 * Real.sqrt u * v ^ (-(1 : ℝ) / 2) + 21)) volume ε (u - ε) :=
      (continuousOn_const.mul ((continuousOn_const.mul hc_v).add
        continuousOn_const)).intervalIntegrable
    have hint_val : ∫ v in ε..(u - ε),
        ‖W‖ ^ 2 * (16 * Real.sqrt u * v ^ (-(1 : ℝ) / 2) + 21) ≤ 53 * u * ‖W‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (hc_v.intervalIntegrable.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
        integral_rpow_neg_half_Icc hε.1 hle]
      have hsq_le : Real.sqrt (u - ε) ≤ Real.sqrt u := Real.sqrt_le_sqrt (by linarith [hε.1])
      have hsq_mul : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu.le
      have h1 : 16 * Real.sqrt u * (2 * Real.sqrt (u - ε) - 2 * Real.sqrt ε) ≤ 32 * u := by
        calc 16 * Real.sqrt u * (2 * Real.sqrt (u - ε) - 2 * Real.sqrt ε)
            ≤ 16 * Real.sqrt u * (2 * Real.sqrt u) := by
              refine mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg ε]) (by positivity)
          _ = 32 * (Real.sqrt u * Real.sqrt u) := by ring
          _ = 32 * u := by rw [hsq_mul]
      have h2 : (u - ε - ε) * 21 ≤ 21 * u := by linarith [hε.1]
      nlinarith [sq_nonneg ‖W‖]
    have hnorm_int : ‖∫ v in ε..(u - ε), (g11 v - g12 v)‖ ≤ 53 * u * ‖W‖ ^ 2 :=
      (intervalIntegral.norm_integral_le_of_norm_le hle
        (ae_of_all _ hbd) hint_r).trans hint_val
    exact ((∫ v in ε..(u - ε), (g11 v - g12 v)).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hnorm_int (norm_nonneg x))
  -- Take `ε → 0⁺`.
  have htend1 : Tendsto (fun ε ↦ (heatOp b₁ lam₁ (u - ε) * heatOp b₂ lam₂ ε) x)
      (𝓝[>] 0) (𝓝 (heatOp b₁ lam₁ u x)) := by
    have hT : Tendsto (fun ε ↦ heatOp b₁ lam₁ (u - ε)) (𝓝[>] 0) (𝓝 (heatOp b₁ lam₁ u)) := by
      exact (hasDerivAt_heatOp b₁ lam₁ hu).continuousAt.tendsto.comp (tendsto_sub_nhdsGT_zero u)
    exact tendsto_op_mul_heatOp_zero_apply b₂ lam₂ hT x
  have htend2 : Tendsto (fun ε ↦ (heatOp b₁ lam₁ ε * heatOp b₂ lam₂ (u - ε)) x)
      (𝓝[>] 0) (𝓝 (heatOp b₂ lam₂ u x)) := by
    have hy : Tendsto (fun ε ↦ heatOp b₂ lam₂ (u - ε) x) (𝓝[>] 0) (𝓝 (heatOp b₂ lam₂ u x)) := by
      have hT : Tendsto (fun ε ↦ heatOp b₂ lam₂ (u - ε)) (𝓝[>] 0) (𝓝 (heatOp b₂ lam₂ u)) := by
        exact (hasDerivAt_heatOp b₂ lam₂ hu).continuousAt.tendsto.comp (tendsto_sub_nhdsGT_zero u)
      exact (ContinuousLinearMap.apply ℂ H x).continuous.continuousAt.tendsto.comp hT
    exact tendsto_heatOp_zero_apply b₁ lam₁ hy
  have htend_int : Tendsto (fun ε ↦ (∫ v in ε..(u - ε), g11 v) x)
      (𝓝[>] 0) (𝓝 ((∫ v in (0 : ℝ)..u, g11 v) x)) := by
    have hg11_on : IntegrableOn g11 (Set.uIcc 0 u) volume := by
      rw [Set.uIcc_of_le hu.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hu.le).mp hg11_int
    have hprim : ContinuousOn (fun r ↦ ∫ v in (0 : ℝ)..r, g11 v) (Set.Icc 0 u) := by
      have h := intervalIntegral.continuousOn_primitive_interval hg11_on
      rwa [Set.uIcc_of_le hu.le] at h
    have h1 : Tendsto (fun ε ↦ ∫ v in (0 : ℝ)..(u - ε), g11 v)
        (𝓝[>] 0) (𝓝 (∫ v in (0 : ℝ)..u, g11 v)) := by
      have hmap : Tendsto (fun ε : ℝ ↦ u - ε) (𝓝[>] 0) (𝓝[Set.Icc 0 u] u) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_sub_nhdsGT_zero u) ?_
        filter_upwards [Ioo_mem_nhdsGT hu] with ε hε
        exact ⟨by linarith [hε.2], by linarith [hε.1]⟩
      exact (hprim u (Set.right_mem_Icc.mpr hu.le)).tendsto.comp hmap
    have h2 : Tendsto (fun ε ↦ ∫ v in (0 : ℝ)..ε, g11 v) (𝓝[>] 0) (𝓝 (0 : H →L[ℂ] H)) := by
      have hmap : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝[Set.Icc 0 u] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [Ioo_mem_nhdsGT hu] with ε hε
        exact ⟨hε.1.le, hε.2.le⟩
      simpa [Function.comp_def] using (hprim 0 (Set.left_mem_Icc.mpr hu.le)).tendsto.comp hmap
    have hsub : Tendsto (fun ε ↦ ∫ v in ε..(u - ε), g11 v)
        (𝓝[>] 0) (𝓝 (∫ v in (0 : ℝ)..u, g11 v)) := by
      have hdiff := h1.sub h2
      rw [sub_zero] at hdiff
      refine hdiff.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < u / 4 by positivity)] with ε hε
      have hsub1 : Set.uIcc (0 : ℝ) ε ⊆ Set.uIcc 0 u := by
        rw [Set.uIcc_of_le hε.1.le, Set.uIcc_of_le hu.le]
        exact Set.Icc_subset_Icc_right (by linarith [hε.2])
      have hsub2 : Set.uIcc ε (u - ε) ⊆ Set.uIcc 0 u := by
        rw [Set.uIcc_of_le (by linarith [hε.2]), Set.uIcc_of_le hu.le]
        exact Set.Icc_subset_Icc hε.1.le (by linarith [hε.1])
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hg11_int.mono_set hsub1) (hg11_int.mono_set hsub2)
      exact (eq_sub_of_add_eq' hadj).symm
    exact (ContinuousLinearMap.apply ℂ H x).continuous.continuousAt.tendsto.comp hsub
  exact le_of_tendsto (((htend2.sub htend1).add htend_int).norm) hnorm_ev


end DuhamelHeat

end ConnesMoscovici
end TauCeti
end
