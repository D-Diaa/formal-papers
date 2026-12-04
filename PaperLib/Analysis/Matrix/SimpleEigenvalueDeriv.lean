/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.Linearization
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Differentiability and Hadamard First Variation of Simple Top Eigenvalues

For a smooth family of self-adjoint operators `H : E → (F →L[ℝ] F)` on a nontrivial
finite-dimensional real inner product space `F`, this module establishes local differentiability
and `C^n` regularity of the top eigenvalue `x ↦ (H x).maxEigenvalue` at points where the top
eigenvalue is simple (`ContinuousLinearMap.IsSimpleTopEigenvalue`), together with the Fréchet
Hadamard first variation (Hellmann–Feynman) formula and Damian et al.'s third-order
self-stabilization gradient identity for the Hessian of a `C³` scalar objective.

## Main declarations

* `ContinuousLinearMap.maxEigenvalue`, `ContinuousLinearMap.IsSimpleTopEigenvalue`: top eigenvalue
  of a symmetric operator on a nontrivial finite-dimensional real inner product space, simplicity
  predicate, Rayleigh bound, orthogonal spectral-gap estimate, and matrix bridge.
* `ContinuousLinearMap.borderedEigenCLM`, `ContinuousLinearMap.isInvertible_borderedEigenCLM`:
  bordered eigenvalue–eigenvector linearization and invertibility under top-eigenvalue simplicity.
* `ContinuousLinearMap.exists_strictFDerivAt_topEigenpair`,
  `ContinuousLinearMap.hasStrictFDerivAt_maxEigenvalue`,
  `ContinuousLinearMap.contDiffAt_maxEigenvalue`,
  `ContinuousLinearMap.fderiv_maxEigenvalue_apply`: implicit-function eigenpair branches,
  `C^n` regularity, and Fréchet Hadamard first variation formula.
* `InnerProductSpace.gradient_maxEigenvalue_inner`,
  `InnerProductSpace.gradient_maxEigenvalue_hessian`: Hilbert-space gradient formula and the
  third-order Hessian sharpness gradient identity `⟪∇(λ_max ∘ ∇²L)(x₀), h⟫ = D³L(x₀)(u, u, h)`.
* `SimpleEigenvalueDeriv.twoByTwo_hadamard_witness`,
  `SimpleEigenvalueDeriv.twoByTwo_repeated_not_differentiable`: `2 × 2` simple variation witness
  and multiplicity-2 non-differentiability counterexample.
-/

@[expose] public section

noncomputable section

open Filter Module Topology
open scoped InnerProductSpace Matrix

namespace ContinuousLinearMap

/-! ### 1. Top Eigenvalue and Simplicity on Finite-Dimensional Inner Product Spaces -/

section TopEigenvalue

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [Nontrivial F]

/-- Largest real eigenvalue of a self-adjoint bounded linear operator on a nontrivial
finite-dimensional real inner product space (totalized to `0` when not symmetric). -/
def maxEigenvalue (T : F →L[ℝ] F) : ℝ :=
  let _ := Classical.dec (T.toLinearMap.IsSymmetric)
  if h : T.toLinearMap.IsSymmetric then h.eigenvalues rfl ⟨0, Module.finrank_pos⟩ else 0

theorem maxEigenvalue_def (T : F →L[ℝ] F) :
    T.maxEigenvalue =
      let _ := Classical.dec (T.toLinearMap.IsSymmetric)
      if h : T.toLinearMap.IsSymmetric then h.eigenvalues rfl ⟨0, Module.finrank_pos⟩ else 0 := rfl

@[simp, grind =]
theorem maxEigenvalue_of_isSymmetric {T : F →L[ℝ] F} (hT : T.toLinearMap.IsSymmetric) :
    T.maxEigenvalue = hT.eigenvalues rfl ⟨0, Module.finrank_pos⟩ := by
  classical simp [maxEigenvalue_def, hT]

theorem maxEigenvalue_of_not_isSymmetric {T : F →L[ℝ] F} (hT : ¬ T.toLinearMap.IsSymmetric) :
    T.maxEigenvalue = 0 := by
  classical simp [maxEigenvalue_def, hT]

/-- The top eigenvalue of a self-adjoint operator is an eigenvalue of `T.toLinearMap`. -/
theorem hasEigenvalue_maxEigenvalue {T : F →L[ℝ] F} (hT : T.toLinearMap.IsSymmetric) :
    Module.End.HasEigenvalue T.toLinearMap T.maxEigenvalue := by
  rw [maxEigenvalue_of_isSymmetric hT]
  exact hT.hasEigenvalue_eigenvalues rfl ⟨0, Module.finrank_pos⟩

/-- Every self-adjoint operator on a nontrivial finite-dimensional real inner product space
admits a unit eigenvector for its top eigenvalue. -/
theorem exists_unit_eigenvector_maxEigenvalue {T : F →L[ℝ] F} (hT : T.toLinearMap.IsSymmetric) :
    ∃ u : F, ‖u‖ = 1 ∧ T u = T.maxEigenvalue • u := by
  let b := hT.eigenvectorBasis rfl
  let i₀ : Fin (Module.finrank ℝ F) := ⟨0, Module.finrank_pos⟩
  refine ⟨b i₀, b.norm_eq_one i₀, ?_⟩
  rw [maxEigenvalue_of_isSymmetric hT]
  exact hT.apply_eigenvectorBasis rfl i₀

/-- Every real eigenvalue of a self-adjoint operator is at most `T.maxEigenvalue`. -/
theorem le_maxEigenvalue_of_hasEigenvalue {T : F →L[ℝ] F} (hT : T.toLinearMap.IsSymmetric)
    {μ : ℝ} (hμ : Module.End.HasEigenvalue T.toLinearMap μ) : μ ≤ T.maxEigenvalue := by
  have : NeZero (Module.finrank ℝ F) := ⟨Module.finrank_pos.ne'⟩
  obtain ⟨i, hi⟩ := hT.exists_eigenvalues_eq rfl hμ
  rw [maxEigenvalue_of_isSymmetric hT, ← hi]
  exact hT.eigenvalues_antitone rfl (Fin.zero_le i)

/-- Rayleigh upper bound: `⟪T x, x⟫_ℝ ≤ T.maxEigenvalue * ‖x‖ ^ 2` for self-adjoint `T`. -/
theorem inner_apply_self_le_maxEigenvalue {T : F →L[ℝ] F} (hT : T.toLinearMap.IsSymmetric)
    (x : F) : ⟪T x, x⟫_ℝ ≤ T.maxEigenvalue * ‖x‖ ^ 2 := by
  have : NeZero (Module.finrank ℝ F) := ⟨Module.finrank_pos.ne'⟩
  let b := hT.eigenvectorBasis rfl
  change RCLike.re ⟪T.toLinearMap x, x⟫_ℝ ≤ T.maxEigenvalue * ‖x‖ ^ 2
  rw [hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq rfl x]
  calc ∑ i : Fin (Module.finrank ℝ F), hT.eigenvalues rfl i * ‖b.repr x i‖ ^ 2
      ≤ ∑ i : Fin (Module.finrank ℝ F), T.maxEigenvalue * ‖b.repr x i‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [maxEigenvalue_of_isSymmetric hT]
        exact hT.eigenvalues_antitone rfl (Fin.zero_le i)
    _ = T.maxEigenvalue * ∑ i : Fin (Module.finrank ℝ F), ‖b.repr x i‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = T.maxEigenvalue * ‖x‖ ^ 2 := by
        congr 1; simp_rw [b.repr_apply_apply]; exact b.sum_sq_norm_inner_right x

/-- Shifting a symmetric operator by `c • id` adds `c` to its top eigenvalue. -/
theorem maxEigenvalue_add_smul_id {T : F →L[ℝ] F} (hT : T.toLinearMap.IsSymmetric) (c : ℝ) :
    (T + c • ContinuousLinearMap.id ℝ F).maxEigenvalue = T.maxEigenvalue + c := by
  have hTc : (T + c • ContinuousLinearMap.id ℝ F).toLinearMap.IsSymmetric := by
    intro x y
    change ⟪T x + c • x, y⟫_ℝ = ⟪x, T y + c • y⟫_ℝ
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [← coe_coe, hT x y]
  obtain ⟨u, hu_norm, hu_eig⟩ := exists_unit_eigenvector_maxEigenvalue hT
  obtain ⟨v, hv_norm, hv_eig⟩ := exists_unit_eigenvector_maxEigenvalue hTc
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv_norm]; exact one_ne_zero)
  have h1 : T.maxEigenvalue + c ≤ (T + c • ContinuousLinearMap.id ℝ F).maxEigenvalue := by
    apply le_maxEigenvalue_of_hasEigenvalue hTc
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_, hu_ne⟩
    change T u + c • u = (T.maxEigenvalue + c) • u
    rw [hu_eig, add_smul]
  have h2 : (T + c • ContinuousLinearMap.id ℝ F).maxEigenvalue - c ≤ T.maxEigenvalue := by
    apply le_maxEigenvalue_of_hasEigenvalue hT
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv_ne⟩
    have hv' : T v + c • v = (T + c • ContinuousLinearMap.id ℝ F).maxEigenvalue • v := by
      simpa using hv_eig
    rw [sub_smul]
    exact eq_sub_of_add_eq hv'
  linarith

end TopEigenvalue

section SimpleTopEigenvalue

/-- Predicate stating that `T` is self-adjoint and its top eigenvalue has geometric (hence
algebraic) multiplicity `1`. -/
def IsSimpleTopEigenvalue {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [Nontrivial F] (T : F →L[ℝ] F) : Prop :=
  T.toLinearMap.IsSymmetric ∧
    Module.finrank ℝ (Module.End.eigenspace T.toLinearMap T.maxEigenvalue) = 1

theorem isSimpleTopEigenvalue_def {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [Nontrivial F] (T : F →L[ℝ] F) :
    T.IsSimpleTopEigenvalue =
      (T.toLinearMap.IsSymmetric ∧
        Module.finrank ℝ (Module.End.eigenspace T.toLinearMap T.maxEigenvalue) = 1) := rfl

@[simp, grind =]
theorem isSimpleTopEigenvalue_iff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [Nontrivial F] (T : F →L[ℝ] F) :
    T.IsSimpleTopEigenvalue ↔
      T.toLinearMap.IsSymmetric ∧
        Module.finrank ℝ (Module.End.eigenspace T.toLinearMap T.maxEigenvalue) = 1 :=
  Iff.rfl

theorem IsSimpleTopEigenvalue.isSymmetric {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
    {T : F →L[ℝ] F} (h : T.IsSimpleTopEigenvalue) :
    T.toLinearMap.IsSymmetric := h.1

/-- When `T` has a simple top eigenvalue, any nonzero top eigenvector spans the top eigenspace. -/
theorem IsSimpleTopEigenvalue.eigenspace_eq_span {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
    {T : F →L[ℝ] F} (h : T.IsSimpleTopEigenvalue) {u : F}
    (hu_ne : u ≠ 0) (hu_eig : T u = T.maxEigenvalue • u) :
    Module.End.eigenspace T.toLinearMap T.maxEigenvalue = ℝ ∙ u := by
  refine (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (Module.End.mem_eigenspace_iff.mpr hu_eig))
    ?_).symm
  rw [h.2, finrank_span_singleton hu_ne]

/-- When `T` has a simple top eigenvalue and unit top eigenvector `u`, there is a positive
spectral gap `δ > 0` on `uᗮ`: `⟪T z, z⟫_ℝ ≤ (T.maxEigenvalue - δ) * ‖z‖ ^ 2` whenever
`⟪u, z⟫_ℝ = 0`. -/
theorem IsSimpleTopEigenvalue.exists_pos_orthogonal_gap {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
    {T : F →L[ℝ] F} (h : T.IsSimpleTopEigenvalue) {u : F} (hu_norm : ‖u‖ = 1)
    (hu_eig : T u = T.maxEigenvalue • u) :
    ∃ δ > 0, ∀ z : F, ⟪u, z⟫_ℝ = 0 → ⟪T z, z⟫_ℝ ≤ (T.maxEigenvalue - δ) * ‖z‖ ^ 2 := by
  have : NeZero (Module.finrank ℝ F) := ⟨Module.finrank_pos.ne'⟩
  have hT := h.1
  let b := hT.eigenvectorBasis rfl
  let i₀ : Fin (Module.finrank ℝ F) := ⟨0, Module.finrank_pos⟩
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  have hb0_eig : T (b i₀) = T.maxEigenvalue • b i₀ := by
    rw [maxEigenvalue_of_isSymmetric hT]
    exact hT.apply_eigenvectorBasis rfl i₀
  have hb0_mem : b i₀ ∈ ℝ ∙ u := by
    rw [← h.eigenspace_eq_span hu_ne hu_eig]
    exact Module.End.mem_eigenspace_iff.mpr hb0_eig
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hb0_mem
  have hc_ne : c ≠ 0 := by
    rintro rfl
    have h0 := b.norm_eq_one i₀
    rw [← hc, zero_smul, norm_zero] at h0
    exact zero_ne_one h0
  have hgap_all : ∀ i : Fin (Module.finrank ℝ F), i ≠ i₀ →
      hT.eigenvalues rfl i < T.maxEigenvalue := by
    intro i hi
    by_contra! hle
    have hanti : hT.eigenvalues rfl i ≤ T.maxEigenvalue := by
      rw [maxEigenvalue_of_isSymmetric hT]
      exact hT.eigenvalues_antitone rfl (Fin.zero_le i)
    have heq : hT.eigenvalues rfl i = T.maxEigenvalue := le_antisymm hanti hle
    have hcard : (Finset.univ.filter fun j : Fin (Module.finrank ℝ F) ↦
        hT.eigenvalues rfl j = T.maxEigenvalue).card = 1 := by
      simpa using hT.card_filter_eigenvalues_eq rfl T.maxEigenvalue ▸ h.2
    have hsub : ({i₀, i} : Finset (Fin (Module.finrank ℝ F))) ⊆
        Finset.univ.filter (fun j : Fin (Module.finrank ℝ F) ↦
          hT.eigenvalues rfl j = T.maxEigenvalue) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at hj ⊢
      rcases hj with rfl | rfl
      · exact (maxEigenvalue_of_isSymmetric hT).symm
      · exact heq
    have h2 : 2 ≤ ({i₀, i} : Finset (Fin (Module.finrank ℝ F))).card := by
      rw [Finset.card_pair hi.symm]
    have hle1 := (h2.trans (Finset.card_le_card hsub)).trans_eq hcard
    omega
  by_cases hdim : Module.finrank ℝ F = 1
  · refine ⟨1, zero_lt_one, fun z hz ↦ ?_⟩
    have hz0 : b.repr z i₀ = 0 := by
      rw [b.repr_apply_apply, ← hc, real_inner_smul_left, hz, mul_zero]
    have hz_eq : z = 0 := by
      apply b.repr.injective
      ext j
      simp [Fin.ext (by omega : j.1 = i₀.1), hz0]
    simp [hz_eq]
  · have hdim2 : 1 < Module.finrank ℝ F := lt_of_le_of_ne Module.finrank_pos (Ne.symm hdim)
    let i₁ : Fin (Module.finrank ℝ F) := ⟨1, hdim2⟩
    have hi₁0 : i₁ ≠ i₀ := Fin.ne_of_val_ne (by simp [i₁, i₀])
    refine ⟨T.maxEigenvalue - hT.eigenvalues rfl i₁, sub_pos.mpr (hgap_all i₁ hi₁0), fun z hz ↦ ?_⟩
    have hz0 : b.repr z i₀ = 0 := by
      rw [b.repr_apply_apply, ← hc, real_inner_smul_left, hz, mul_zero]
    change RCLike.re ⟪T.toLinearMap z, z⟫_ℝ ≤
      (T.maxEigenvalue - (T.maxEigenvalue - hT.eigenvalues rfl i₁)) * ‖z‖ ^ 2
    rw [hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq rfl z]
    calc ∑ i : Fin (Module.finrank ℝ F), hT.eigenvalues rfl i * ‖b.repr z i‖ ^ 2
        ≤ ∑ i : Fin (Module.finrank ℝ F),
            (T.maxEigenvalue - (T.maxEigenvalue - hT.eigenvalues rfl i₁)) *
              ‖b.repr z i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hi : i = i₀
          · rw [hi, hz0]; simp
          · have hi1 : i₁ ≤ i := Fin.mk_le_mk.mpr (by
              have hne : i.1 ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
              omega)
            have hle : hT.eigenvalues rfl i ≤ hT.eigenvalues rfl i₁ :=
              hT.eigenvalues_antitone rfl hi1
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            linarith
      _ = (T.maxEigenvalue - (T.maxEigenvalue - hT.eigenvalues rfl i₁)) *
            ∑ i : Fin (Module.finrank ℝ F), ‖b.repr z i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (T.maxEigenvalue - (T.maxEigenvalue - hT.eigenvalues rfl i₁)) * ‖z‖ ^ 2 := by
          congr 1; simp_rw [b.repr_apply_apply]; exact b.sum_sq_norm_inner_right z

/-- When `2 ≤ finrank ℝ F`, `T.IsSimpleTopEigenvalue` holds iff `λ₁ < λ₀`. -/
theorem isSimpleTopEigenvalue_iff_eigenvalues_one_lt {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
    {T : F →L[ℝ] F} (hdim : 2 ≤ Module.finrank ℝ F) :
    T.IsSimpleTopEigenvalue ↔
      ∃ h : T.toLinearMap.IsSymmetric,
        h.eigenvalues rfl ⟨1, lt_of_lt_of_le Nat.one_lt_two hdim⟩ <
          h.eigenvalues rfl ⟨0, Module.finrank_pos⟩ := by
  have : NeZero (Module.finrank ℝ F) := ⟨Module.finrank_pos.ne'⟩
  let i₀ : Fin (Module.finrank ℝ F) := ⟨0, Module.finrank_pos⟩
  let i₁ : Fin (Module.finrank ℝ F) := ⟨1, lt_of_lt_of_le Nat.one_lt_two hdim⟩
  constructor
  · rintro ⟨hT, hfin⟩
    refine ⟨hT, ?_⟩
    by_contra! hle
    have heq : hT.eigenvalues rfl i₁ = hT.eigenvalues rfl i₀ :=
      le_antisymm (hT.eigenvalues_antitone rfl (Fin.zero_le i₁)) hle
    have hcard : (Finset.univ.filter fun j : Fin (Module.finrank ℝ F) ↦
        hT.eigenvalues rfl j = T.maxEigenvalue).card = 1 := by
      simpa using hT.card_filter_eigenvalues_eq rfl T.maxEigenvalue ▸ hfin
    have hsub : ({i₀, i₁} : Finset (Fin (Module.finrank ℝ F))) ⊆
        Finset.univ.filter (fun j : Fin (Module.finrank ℝ F) ↦
          hT.eigenvalues rfl j = T.maxEigenvalue) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at hj ⊢
      rcases hj with rfl | rfl
      · exact (maxEigenvalue_of_isSymmetric hT).symm
      · rw [heq]; exact (maxEigenvalue_of_isSymmetric hT).symm
    have h2 : 2 ≤ ({i₀, i₁} : Finset (Fin (Module.finrank ℝ F))).card := by
      rw [Finset.card_pair (Fin.ne_of_val_ne (by simp [i₀, i₁]))]
    have hle1 := (h2.trans (Finset.card_le_card hsub)).trans_eq hcard
    omega
  · rintro ⟨hT, hlt⟩
    refine ⟨hT, ?_⟩
    have hcard := hT.card_filter_eigenvalues_eq rfl T.maxEigenvalue
    have hfilter : (Finset.univ.filter fun j : Fin (Module.finrank ℝ F) ↦
        hT.eigenvalues rfl j = T.maxEigenvalue) = {i₀} := by
      ext j
      rw [Finset.mem_filter, Finset.mem_singleton, and_iff_right (Finset.mem_univ _),
        maxEigenvalue_of_isSymmetric hT]
      constructor
      · intro hj
        by_contra hne
        have hi1 : i₁ ≤ j := Fin.mk_le_mk.mpr (by
          have h0 : j.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
          omega)
        have hle := (hT.eigenvalues_antitone rfl hi1).trans_lt hlt
        linarith
      · rintro rfl; rfl
    simpa [hfilter] using hcard.symm

/-- Matrix bridge: for a real symmetric matrix `M : Matrix n n ℝ` on `[Nonempty n]`,
`M.toEuclideanCLM.maxEigenvalue` equals `hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩`. -/
theorem maxEigenvalue_toEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).maxEigenvalue = hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  have : NeZero (Fintype.card n) := ⟨Fintype.card_pos.ne'⟩
  have hSymm : (Matrix.toEuclideanCLM (𝕜 := ℝ) M).toLinearMap.IsSymmetric := by
    simpa [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
      (Matrix.isSymmetric_toEuclideanLin_iff (A := M)).mpr hM
  rw [maxEigenvalue_of_isSymmetric hSymm]
  have hM' := (Matrix.isSymmetric_toEuclideanLin_iff (A := M)).mpr hM
  have hList : List.ofFn (hSymm.eigenvalues rfl) =
      List.ofFn (hM'.eigenvalues finrank_euclideanSpace) := by
    rw [← hSymm.sort_roots_charpoly_eq_eigenvalues rfl,
      ← hM'.sort_roots_charpoly_eq_eigenvalues finrank_euclideanSpace,
      Matrix.coe_toEuclideanCLM_eq_toEuclideanLin M]
  have hhead := congrArg (·[0]?) hList
  simp only [List.getElem?_ofFn, Module.finrank_pos, ↓reduceDIte, Fintype.card_pos,
    Option.some.injEq] at hhead
  simpa [Matrix.IsHermitian.eigenvalues₀] using hhead

end SimpleTopEigenvalue

/-! ### 2. Bordered Linearization and Implicit-Function Top Eigenpair Branches -/

section ImplicitEigenpair

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]

/-- Bordered continuous linear operator `(w, μ) ↦ (T w - lam₀ • w - μ • u, ⟪u, w⟫_ℝ)` on
`F × ℝ`, representing the partial derivative of `(H(x) w - μ w, ⟪u, w⟫_ℝ - 1)` in `(w, μ)`. -/
def borderedEigenCLM (T : F →L[ℝ] F) (lam₀ : ℝ) (u : F) : F × ℝ →L[ℝ] F × ℝ :=
  ContinuousLinearMap.prod
    (((T - lam₀ • ContinuousLinearMap.id ℝ F).comp (ContinuousLinearMap.fst ℝ F ℝ)) -
      ((ContinuousLinearMap.snd ℝ F ℝ).smulRight u))
    ((InnerProductSpace.toDual ℝ F u).comp (ContinuousLinearMap.fst ℝ F ℝ))

omit [Nontrivial F] in
@[simp]
theorem borderedEigenCLM_apply (T : F →L[ℝ] F) (lam₀ : ℝ) (u w : F) (μ : ℝ) :
    borderedEigenCLM T lam₀ u (w, μ) = (T w - lam₀ • w - μ • u, ⟪u, w⟫_ℝ) := rfl

/-- When `T` has a simple top eigenvalue `lam₀` with unit eigenvector `u`,
`borderedEigenCLM T lam₀ u` is injective and hence a continuous linear isomorphism of `F × ℝ`. -/
theorem isInvertible_borderedEigenCLM {T : F →L[ℝ] F} (h : T.IsSimpleTopEigenvalue)
    {u : F} (hu_norm : ‖u‖ = 1) (hu_eig : T u = T.maxEigenvalue • u) :
    (borderedEigenCLM T T.maxEigenvalue u).IsInvertible := by
  have hinj : Function.Injective (borderedEigenCLM T T.maxEigenvalue u).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨w, μ⟩ hzero
    rw [coe_coe, borderedEigenCLM_apply, Prod.mk_eq_zero] at hzero
    rcases hzero with ⟨hw, hμ⟩
    have hinner : ⟪u, T w - T.maxEigenvalue • w - μ • u⟫_ℝ = 0 := by rw [hw, inner_zero_right]
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right] at hinner
    have hsym : ⟪u, T w⟫_ℝ = T.maxEigenvalue * ⟪u, w⟫_ℝ := by
      change ⟪u, T.toLinearMap w⟫_ℝ = _
      rw [← h.1]
      change ⟪T u, w⟫_ℝ = _
      rw [hu_eig, real_inner_smul_left]
    rw [hsym, hμ, mul_zero, sub_self, zero_sub,
      real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one, neg_eq_zero] at hinner
    subst hinner
    rw [zero_smul, sub_zero, sub_eq_zero] at hw
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
    have hw_mem : w ∈ ℝ ∙ u := by
      rw [← h.eigenspace_eq_span hu_ne hu_eig]
      exact Module.End.mem_eigenspace_iff.mpr hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw_mem
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one] at hμ
    subst hμ
    simp
  exact ⟨(LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv, rfl⟩

private def eigenpairEquation (H : E → (F →L[ℝ] F)) (u : F) : E × (F × ℝ) → F × ℝ :=
  fun p ↦ (H p.1 p.2.1 - p.2.2 • p.2.1, ⟪u, p.2.1⟫_ℝ - 1)

omit [CompleteSpace E] [Nontrivial F] in
private lemma hasStrictFDerivAt_eigenpairEquation
    {H : E → (F →L[ℝ] F)} {H' : E →L[ℝ] (F →L[ℝ] F)} {x₀ : E} (u : F) (lam₀ : ℝ)
    (hH : HasStrictFDerivAt H H' x₀) :
    HasStrictFDerivAt (eigenpairEquation H u)
      (ContinuousLinearMap.prod
        ((H x₀ ∘L (ContinuousLinearMap.fst ℝ F ℝ ∘L ContinuousLinearMap.snd ℝ E (F × ℝ)) +
          (H' ∘L ContinuousLinearMap.fst ℝ E (F × ℝ)).flip u) -
          (lam₀ • (ContinuousLinearMap.fst ℝ F ℝ ∘L ContinuousLinearMap.snd ℝ E (F × ℝ)) +
            (ContinuousLinearMap.snd ℝ F ℝ ∘L ContinuousLinearMap.snd ℝ E (F × ℝ)).smulRight u))
        ((InnerProductSpace.toDual ℝ F u).comp
          (ContinuousLinearMap.fst ℝ F ℝ ∘L ContinuousLinearMap.snd ℝ E (F × ℝ))))
      (x₀, (u, lam₀)) := by
  have hf1 : HasStrictFDerivAt (fun p : E × (F × ℝ) ↦ H p.1)
      (H' ∘L ContinuousLinearMap.fst ℝ E (F × ℝ)) (x₀, (u, lam₀)) :=
    hH.comp (x₀, (u, lam₀)) hasStrictFDerivAt_fst
  have hf2 : HasStrictFDerivAt (fun p : E × (F × ℝ) ↦ p.2.1)
      (ContinuousLinearMap.fst ℝ F ℝ ∘L ContinuousLinearMap.snd ℝ E (F × ℝ)) (x₀, (u, lam₀)) :=
    hasStrictFDerivAt_fst.comp (x₀, (u, lam₀)) hasStrictFDerivAt_snd
  have hf3 : HasStrictFDerivAt (fun p : E × (F × ℝ) ↦ p.2.2)
      (ContinuousLinearMap.snd ℝ F ℝ ∘L ContinuousLinearMap.snd ℝ E (F × ℝ)) (x₀, (u, lam₀)) :=
    hasStrictFDerivAt_snd.comp (x₀, (u, lam₀)) hasStrictFDerivAt_snd
  have hterm1 := hf1.clm_apply hf2
  have hterm2 := hf3.smul hf2
  have hcomp2 :=
    ((InnerProductSpace.toDual ℝ F u).hasStrictFDerivAt.comp (x₀, (u, lam₀)) hf2).sub_const (1 : ℝ)
  exact (hterm1.sub hterm2).prodMk hcomp2

omit [CompleteSpace E] [FiniteDimensional ℝ F] [Nontrivial F] in
private lemma contDiffAt_eigenpairEquation
    {H : E → (F →L[ℝ] F)} {x₀ : E} {n : WithTop ℕ∞} (u : F) (lam₀ : ℝ)
    (hH : ContDiffAt ℝ n H x₀) :
    ContDiffAt ℝ n (eigenpairEquation H u) (x₀, (u, lam₀)) := by
  have hf1 : ContDiffAt ℝ n (fun p : E × (F × ℝ) ↦ H p.1) (x₀, (u, lam₀)) :=
    hH.comp (x₀, (u, lam₀)) contDiffAt_fst
  have hf2 : ContDiffAt ℝ n (fun p : E × (F × ℝ) ↦ p.2.1) (x₀, (u, lam₀)) :=
    contDiffAt_fst.comp (x₀, (u, lam₀)) contDiffAt_snd
  have hf3 : ContDiffAt ℝ n (fun p : E × (F × ℝ) ↦ p.2.2) (x₀, (u, lam₀)) :=
    contDiffAt_snd.comp (x₀, (u, lam₀)) contDiffAt_snd
  exact ((hf1.clm_apply hf2).sub (hf3.smul hf2)).prodMk
    ((contDiffAt_const.inner ℝ hf2).sub contDiffAt_const)

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma maxEigenvalue_eq_of_near
    {H : E → (F →L[ℝ] F)} {x₀ : E} {u : F}
    (hSymm : ∀ᶠ x in 𝓝 x₀, (H x).toLinearMap.IsSymmetric)
    (hSimple : (H x₀).IsSimpleTopEigenvalue)
    (hu_norm : ‖u‖ = 1) (hu_eig : H x₀ u = (H x₀).maxEigenvalue • u)
    {v : E → F} {lam : E → ℝ}
    (hv_cont : ContinuousAt v x₀) (hv0 : v x₀ = u)
    (hlam_cont : ContinuousAt lam x₀) (hlam0 : lam x₀ = (H x₀).maxEigenvalue)
    (hH_cont : ContinuousAt H x₀)
    (heig : ∀ᶠ x in 𝓝 x₀, H x (v x) = lam x • v x ∧ ⟪u, v x⟫_ℝ = 1) :
    ∀ᶠ x in 𝓝 x₀, (H x).maxEigenvalue = lam x := by
  obtain ⟨δ, hδ_pos, hgap⟩ := hSimple.exists_pos_orthogonal_gap hu_norm hu_eig
  have hH_ball : ∀ᶠ x in 𝓝 x₀, ‖H x - H x₀‖ < δ / 4 := by
    simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hH_cont.tendsto (δ / 4) (by positivity)
  have hlam_ball : ∀ᶠ x in 𝓝 x₀, |lam x - (H x₀).maxEigenvalue| < δ / 4 := by
    simpa [hlam0, Real.dist_eq] using
      Metric.tendsto_nhds.mp hlam_cont.tendsto (δ / 4) (by positivity)
  have hv_ball : ∀ᶠ x in 𝓝 x₀, ‖v x - u‖ < Real.sqrt (1 / 2) := by
    simpa [hv0, dist_eq_norm] using
      Metric.tendsto_nhds.mp hv_cont.tendsto (Real.sqrt (1 / 2))
        (Real.sqrt_pos.mpr (by norm_num))
  filter_upwards [hSymm, heig, hH_ball, hlam_ball, hv_ball] with
    x hx_symm ⟨hvx_eig, hvx_in⟩ hH_dist hlam_dist hv_dist
  have hvx_ne : v x ≠ 0 := fun h0 ↦ by
    rw [h0, inner_zero_right] at hvx_in
    exact zero_ne_one hvx_in
  have hle : lam x ≤ (H x).maxEigenvalue :=
    le_maxEigenvalue_of_hasEigenvalue hx_symm
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hvx_eig, hvx_ne⟩)
  refine le_antisymm ?_ hle
  by_contra! hgt
  obtain ⟨w, hw_norm, hw_eig⟩ := exists_unit_eigenvector_maxEigenvalue hx_symm
  have hvw_ortho : ⟪v x, w⟫_ℝ = 0 := by
    have hbal : (H x).maxEigenvalue * ⟪v x, w⟫_ℝ = lam x * ⟪v x, w⟫_ℝ := calc
      (H x).maxEigenvalue * ⟪v x, w⟫_ℝ = ⟪v x, (H x).maxEigenvalue • w⟫_ℝ := by
        rw [real_inner_smul_right]
      _ = ⟪v x, H x w⟫_ℝ := by rw [hw_eig]
      _ = ⟪H x (v x), w⟫_ℝ := (hx_symm (v x) w).symm
      _ = ⟪lam x • v x, w⟫_ℝ := by rw [hvx_eig]
      _ = lam x * ⟪v x, w⟫_ℝ := by rw [real_inner_smul_left]
    exact (mul_eq_zero.mp (by linear_combination hbal :
      ((H x).maxEigenvalue - lam x) * ⟪v x, w⟫_ℝ = 0)).resolve_left (sub_pos.mpr hgt).ne'
  set c : ℝ := ⟪u, w⟫_ℝ
  set z : F := w - c • u
  have hc_abs : |c| ≤ ‖v x - u‖ := by
    calc |c| = |⟪u - v x, w⟫_ℝ| := by
          simp only [c, inner_sub_left, hvw_ortho, sub_zero]
      _ ≤ ‖u - v x‖ * ‖w‖ := abs_real_inner_le_norm _ _
      _ = ‖v x - u‖ := by rw [hw_norm, mul_one, norm_sub_rev]
  have hc_sq : c ^ 2 ≤ 1 / 2 := by
    rw [← sq_abs]
    calc |c| ^ 2 ≤ ‖v x - u‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hc_abs 2
      _ ≤ (Real.sqrt (1 / 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_dist.le 2
      _ = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hz_ortho : ⟪u, z⟫_ℝ = 0 := by
    simp only [z, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm,
      one_pow, mul_one, c, sub_self]
  have hz_norm_sq : ‖z‖ ^ 2 = 1 - c ^ 2 := by
    have hnorm := norm_sub_sq_real w (c • u)
    rw [hw_norm, one_pow, real_inner_smul_right, show ⟪w, u⟫_ℝ = c from (real_inner_comm w u).symm,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu_norm, one_pow, mul_one] at hnorm
    linarith
  have hHx0_w : ⟪H x₀ w, w⟫_ℝ ≤ (H x₀).maxEigenvalue - δ / 2 := by
    have hw_eq : w = c • u + z := by simp [z]
    have hzu : ⟪H x₀ z, u⟫_ℝ = 0 := by
      change ⟪(H x₀).toLinearMap z, u⟫_ℝ = 0
      rw [hSimple.isSymmetric]
      change ⟪z, H x₀ u⟫_ℝ = 0
      rw [hu_eig, real_inner_smul_right]
      rw [real_inner_comm] at hz_ortho
      rw [hz_ortho, mul_zero]
    have hsplit : ⟪H x₀ w, w⟫_ℝ = c ^ 2 * (H x₀).maxEigenvalue + ⟪H x₀ z, z⟫_ℝ := by
      conv_lhs => rw [hw_eq]
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, hu_eig, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one,
        hz_ortho, hzu, mul_zero, zero_add]
      ring
    have hgap_z := hgap z hz_ortho
    rw [hz_norm_sq] at hgap_z
    nlinarith
  have hdiff : ⟪H x w, w⟫_ℝ - ⟪H x₀ w, w⟫_ℝ ≤ ‖H x - H x₀‖ := by
    calc ⟪H x w, w⟫_ℝ - ⟪H x₀ w, w⟫_ℝ = ⟪(H x - H x₀) w, w⟫_ℝ := by
          simp [inner_sub_left]
      _ ≤ ‖(H x - H x₀) w‖ * ‖w‖ := le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)
      _ ≤ (‖H x - H x₀‖ * ‖w‖) * ‖w‖ :=
          mul_le_mul_of_nonneg_right ((H x - H x₀).le_opNorm w) (norm_nonneg _)
      _ = ‖H x - H x₀‖ := by rw [hw_norm, mul_one, mul_one]
  have htop_eq : (H x).maxEigenvalue = ⟪H x w, w⟫_ℝ := by
    rw [hw_eig, real_inner_smul_left, real_inner_self_eq_norm_sq, hw_norm, one_pow, mul_one]
  linarith [(abs_lt.mp hlam_dist).1]

/-- **Implicit-function top eigenpair branch (strict Fréchet differentiability)**: if `H` is
self-adjoint near `x₀`, strictly differentiable at `x₀` with derivative `H'`, and `H x₀` has
simple top eigenvalue `λ₀` with unit eigenvector `u`, then there exist strictly differentiable
local branches `(v, lam)` with `v x₀ = u`, `lam x₀ = λ₀`, `H x (v x) = lam x • v x`,
`⟪u, v x⟫_ℝ = 1`, `(H x).maxEigenvalue = lam x`, and `D(lam)(x₀)(h) = ⟪u, (H' h) u⟫_ℝ`. -/
theorem exists_strictFDerivAt_topEigenpair
    {H : E → (F →L[ℝ] F)} {H' : E →L[ℝ] (F →L[ℝ] F)} {x₀ : E} {u : F}
    (hSymm : ∀ᶠ x in 𝓝 x₀, (H x).toLinearMap.IsSymmetric)
    (hH : HasStrictFDerivAt H H' x₀)
    (hSimple : (H x₀).IsSimpleTopEigenvalue)
    (hu_norm : ‖u‖ = 1) (hu_eig : H x₀ u = (H x₀).maxEigenvalue • u) :
    ∃ (v : E → F) (v' : E →L[ℝ] F) (lam : E → ℝ) (lam' : E →L[ℝ] ℝ),
      v x₀ = u ∧ lam x₀ = (H x₀).maxEigenvalue ∧
      HasStrictFDerivAt v v' x₀ ∧ HasStrictFDerivAt lam lam' x₀ ∧
      (∀ h : E, lam' h = ⟪u, (H' h) u⟫_ℝ) ∧
      ∀ᶠ x in 𝓝 x₀,
        H x (v x) = lam x • v x ∧ ⟪u, v x⟫_ℝ = 1 ∧ (H x).maxEigenvalue = lam x := by
  set lam₀ : ℝ := (H x₀).maxEigenvalue
  have hΦ := hasStrictFDerivAt_eigenpairEquation u lam₀ hH
  have hinr : ((ContinuousLinearMap.prod
      ((H x₀ ∘L (ContinuousLinearMap.fst ℝ F ℝ ∘L ContinuousLinearMap.snd ℝ E (F × ℝ)) +
        (H' ∘L ContinuousLinearMap.fst ℝ E (F × ℝ)).flip u) -
        (lam₀ • (ContinuousLinearMap.fst ℝ F ℝ ∘L ContinuousLinearMap.snd ℝ E (F × ℝ)) +
          (ContinuousLinearMap.snd ℝ F ℝ ∘L ContinuousLinearMap.snd ℝ E (F × ℝ)).smulRight u))
      ((InnerProductSpace.toDual ℝ F u).comp
        (ContinuousLinearMap.fst ℝ F ℝ ∘L ContinuousLinearMap.snd ℝ E (F × ℝ)))) ∘L
      ContinuousLinearMap.inr ℝ E (F × ℝ)).IsInvertible := by
    have heq : ((ContinuousLinearMap.prod
        ((H x₀ ∘L (ContinuousLinearMap.fst ℝ F ℝ ∘L ContinuousLinearMap.snd ℝ E (F × ℝ)) +
          (H' ∘L ContinuousLinearMap.fst ℝ E (F × ℝ)).flip u) -
          (lam₀ • (ContinuousLinearMap.fst ℝ F ℝ ∘L ContinuousLinearMap.snd ℝ E (F × ℝ)) +
            (ContinuousLinearMap.snd ℝ F ℝ ∘L ContinuousLinearMap.snd ℝ E (F × ℝ)).smulRight u))
        ((InnerProductSpace.toDual ℝ F u).comp
          (ContinuousLinearMap.fst ℝ F ℝ ∘L ContinuousLinearMap.snd ℝ E (F × ℝ)))) ∘L
        ContinuousLinearMap.inr ℝ E (F × ℝ)) = borderedEigenCLM (H x₀) lam₀ u := by
      refine ContinuousLinearMap.ext fun ⟨w, μ⟩ ↦ ?_
      ext <;> simp [InnerProductSpace.toDual_apply_apply, sub_add_eq_sub_sub]
    rw [heq]
    exact isInvertible_borderedEigenCLM hSimple hu_norm hu_eig
  let ψ := hΦ.implicitFunctionOfProdDomain hinr
  obtain ⟨ψ', hψ_deriv⟩ : ∃ ψ', HasStrictFDerivAt ψ ψ' x₀ :=
    ⟨_, hΦ.hasStrictFDerivAt_implicitFunctionOfProdDomain hinr⟩
  have hψ_self : ψ x₀ = (u, lam₀) :=
    eq_of_tendsto_nhds (hΦ.tendsto_implicitFunctionOfProdDomain hinr)
  have hψ_ev : ∀ᶠ x in 𝓝 x₀,
      eigenpairEquation H u (x, ψ x) = eigenpairEquation H u (x₀, (u, lam₀)) :=
    hΦ.eventually_apply_implicitFunctionOfProdDomain hinr
  have hΦ0 : eigenpairEquation H u (x₀, (u, lam₀)) = (0, 0) := by
    ext <;> simp [eigenpairEquation, hu_eig, hu_norm, lam₀]
  let v : E → F := fun x ↦ (ψ x).1
  let lam : E → ℝ := fun x ↦ (ψ x).2
  let v' : E →L[ℝ] F := ContinuousLinearMap.fst ℝ F ℝ ∘L ψ'
  let lam' : E →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ F ℝ ∘L ψ'
  have hv_deriv : HasStrictFDerivAt v v' x₀ := hasStrictFDerivAt_fst.comp x₀ hψ_deriv
  have hlam_deriv : HasStrictFDerivAt lam lam' x₀ := hasStrictFDerivAt_snd.comp x₀ hψ_deriv
  have hv0 : v x₀ = u := congrArg Prod.fst hψ_self
  have hlam0 : lam x₀ = lam₀ := congrArg Prod.snd hψ_self
  have heig_ev : ∀ᶠ x in 𝓝 x₀, H x (v x) = lam x • v x ∧ ⟪u, v x⟫_ℝ = 1 := by
    filter_upwards [hψ_ev] with x hx
    rw [hΦ0] at hx
    exact ⟨sub_eq_zero.mp (congrArg Prod.fst hx), sub_eq_zero.mp (congrArg Prod.snd hx)⟩
  have htop_ev := maxEigenvalue_eq_of_near hSymm hSimple hu_norm hu_eig
    hv_deriv.continuousAt hv0 hlam_deriv.continuousAt hlam0 hH.continuousAt heig_ev
  refine ⟨v, v', lam, lam', hv0, hlam0, hv_deriv, hlam_deriv, fun h ↦ ?_, ?_⟩
  · have hprod : HasStrictFDerivAt (fun x ↦ H x (v x)) (H x₀ ∘L v' + H'.flip u) x₀ := by
      simpa [hv0] using hH.clm_apply hv_deriv
    have hrhs : HasStrictFDerivAt (fun x ↦ lam x • v x) (lam₀ • v' + lam'.smulRight u) x₀ := by
      simpa only [hv0, hlam0] using
        (show HasStrictFDerivAt (fun x ↦ lam x • v x)
            (lam x₀ • v' + lam'.smulRight (v x₀)) x₀ from
          hlam_deriv.smul hv_deriv)
    have heq := hprod.hasFDerivAt.unique
      (hrhs.congr_of_eventuallyEq (heig_ev.mono fun x hx ↦ hx.1.symm)).hasFDerivAt
    have happ := congrArg (fun L : E →L[ℝ] F ↦ ⟪u, L h⟫_ℝ) heq
    simp only [add_apply, comp_apply, flip_apply, smul_apply, smulRight_apply,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu_norm, one_pow, mul_one] at happ
    have hsym : ⟪u, H x₀ (v' h)⟫_ℝ = lam₀ * ⟪u, v' h⟫_ℝ := by
      change ⟪u, (H x₀).toLinearMap (v' h)⟫_ℝ = _
      rw [← hSimple.isSymmetric]
      change ⟪H x₀ u, v' h⟫_ℝ = _
      rw [hu_eig, real_inner_smul_left]
    linarith
  · filter_upwards [heig_ev, htop_ev] with x ⟨h1, h2⟩ h3
    exact ⟨h1, h2, h3⟩

/-- **Fréchet Hadamard First Variation (Hellmann–Feynman theorem)**: under simplicity of the top
eigenvalue at `x₀`, `x ↦ (H x).maxEigenvalue` is strictly differentiable at `x₀` with derivative
`h ↦ ⟪u, (H' h) u⟫_ℝ`. -/
theorem hasStrictFDerivAt_maxEigenvalue
    {H : E → (F →L[ℝ] F)} {H' : E →L[ℝ] (F →L[ℝ] F)} {x₀ : E} {u : F}
    (hSymm : ∀ᶠ x in 𝓝 x₀, (H x).toLinearMap.IsSymmetric)
    (hH : HasStrictFDerivAt H H' x₀)
    (hSimple : (H x₀).IsSimpleTopEigenvalue)
    (hu_norm : ‖u‖ = 1) (hu_eig : H x₀ u = (H x₀).maxEigenvalue • u) :
    HasStrictFDerivAt (fun x ↦ (H x).maxEigenvalue)
      (ContinuousLinearMap.mk
        ({ toFun := fun h ↦ ⟪u, (H' h) u⟫_ℝ
           map_add' := fun h₁ h₂ ↦ by simp [map_add, inner_add_right]
           map_smul' := fun c h ↦ by simp [map_smul, real_inner_smul_right] } : E →ₗ[ℝ] ℝ)
        (by
          refine Continuous.inner (continuous_const (y := u)) ?_
          exact (ContinuousLinearMap.apply ℝ F u).continuous.comp H'.continuous))
      x₀ := by
  obtain ⟨_, _, lam, lam', _, _, _, hlam_deriv, hlam_eq, hev⟩ :=
    exists_strictFDerivAt_topEigenpair hSymm hH hSimple hu_norm hu_eig
  have hlam'_eq : lam' = ContinuousLinearMap.mk
      ({ toFun := fun h ↦ ⟪u, (H' h) u⟫_ℝ
         map_add' := fun h₁ h₂ ↦ by simp [map_add, inner_add_right]
         map_smul' := fun c h ↦ by simp [map_smul, real_inner_smul_right] } : E →ₗ[ℝ] ℝ)
      (by
        refine Continuous.inner (continuous_const (y := u)) ?_
        exact (ContinuousLinearMap.apply ℝ F u).continuous.comp H'.continuous) :=
    ContinuousLinearMap.ext hlam_eq
  rw [← hlam'_eq]
  exact hlam_deriv.congr_of_eventuallyEq (hev.mono fun x hx ↦ hx.2.2.symm)

/-- Directional Fréchet derivative evaluation of `x ↦ (H x).maxEigenvalue` at a simple top
eigenvalue. -/
theorem fderiv_maxEigenvalue_apply
    {H : E → (F →L[ℝ] F)} {H' : E →L[ℝ] (F →L[ℝ] F)} {x₀ : E} {u : F}
    (hSymm : ∀ᶠ x in 𝓝 x₀, (H x).toLinearMap.IsSymmetric)
    (hH : HasStrictFDerivAt H H' x₀)
    (hSimple : (H x₀).IsSimpleTopEigenvalue)
    (hu_norm : ‖u‖ = 1) (hu_eig : H x₀ u = (H x₀).maxEigenvalue • u) (h : E) :
    fderiv ℝ (fun x ↦ (H x).maxEigenvalue) x₀ h = ⟪u, (H' h) u⟫_ℝ := by
  rw [(hasStrictFDerivAt_maxEigenvalue hSymm hH hSimple hu_norm hu_eig).hasFDerivAt.fderiv]
  rfl

/-- **`C^n` regularity of a simple top eigenvalue**: if `H` is `C^n` at `x₀` (`n ≥ 1`),
self-adjoint near `x₀`, and `H x₀` has a simple top eigenvalue, then `x ↦ (H x).maxEigenvalue` is
`C^n` at `x₀`. -/
theorem contDiffAt_maxEigenvalue
    {H : E → (F →L[ℝ] F)} {x₀ : E} {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hSymm : ∀ᶠ x in 𝓝 x₀, (H x).toLinearMap.IsSymmetric)
    (hH : ContDiffAt ℝ n H x₀)
    (hSimple : (H x₀).IsSimpleTopEigenvalue) :
    ContDiffAt ℝ n (fun x ↦ (H x).maxEigenvalue) x₀ := by
  obtain ⟨u, hu_norm, hu_eig⟩ := exists_unit_eigenvector_maxEigenvalue hSimple.1
  set lam₀ : ℝ := (H x₀).maxEigenvalue
  have hΦ_cd : ContDiffAt ℝ n (eigenpairEquation H u) (x₀, (u, lam₀)) :=
    contDiffAt_eigenpairEquation u lam₀ hH
  have hΦ_st := hasStrictFDerivAt_eigenpairEquation u lam₀
    (hH.hasStrictFDerivAt_fderiv hn)
  have hinr : (fderiv ℝ (eigenpairEquation H u) (x₀, (u, lam₀)) ∘L
      ContinuousLinearMap.inr ℝ E (F × ℝ)).IsInvertible := by
    rw [hΦ_st.hasFDerivAt.fderiv]
    have heq : ((ContinuousLinearMap.prod
        ((H x₀ ∘L (ContinuousLinearMap.fst ℝ F ℝ ∘L ContinuousLinearMap.snd ℝ E (F × ℝ)) +
          (fderiv ℝ H x₀ ∘L ContinuousLinearMap.fst ℝ E (F × ℝ)).flip u) -
          (lam₀ • (ContinuousLinearMap.fst ℝ F ℝ ∘L ContinuousLinearMap.snd ℝ E (F × ℝ)) +
            (ContinuousLinearMap.snd ℝ F ℝ ∘L ContinuousLinearMap.snd ℝ E (F × ℝ)).smulRight u))
        ((InnerProductSpace.toDual ℝ F u).comp
          (ContinuousLinearMap.fst ℝ F ℝ ∘L ContinuousLinearMap.snd ℝ E (F × ℝ)))) ∘L
        ContinuousLinearMap.inr ℝ E (F × ℝ)) = borderedEigenCLM (H x₀) lam₀ u := by
      refine ContinuousLinearMap.ext fun ⟨w, μ⟩ ↦ ?_
      ext <;> simp [InnerProductSpace.toDual_apply_apply, sub_add_eq_sub_sub]
    rw [heq]
    exact isInvertible_borderedEigenCLM hSimple hu_norm hu_eig
  have hψ_cd := hΦ_cd.contDiffAt_implicitFunction hn hinr
  have hlam_cd : ContDiffAt ℝ n (fun x ↦ (hΦ_cd.implicitFunction hn hinr x).2) x₀ :=
    contDiffAt_snd.comp x₀ hψ_cd
  have hv_cd : ContDiffAt ℝ n (fun x ↦ (hΦ_cd.implicitFunction hn hinr x).1) x₀ :=
    contDiffAt_fst.comp x₀ hψ_cd
  have hψ_self := hΦ_cd.implicitFunction_apply_self hn hinr
  have hψ_ev := hΦ_cd.eventually_apply_implicitFunction hn hinr
  have hΦ0 : eigenpairEquation H u (x₀, (u, lam₀)) = (0, 0) := by
    ext <;> simp [eigenpairEquation, hu_eig, hu_norm, lam₀]
  have heig_ev : ∀ᶠ x in 𝓝 x₀,
      H x (hΦ_cd.implicitFunction hn hinr x).1 =
        (hΦ_cd.implicitFunction hn hinr x).2 • (hΦ_cd.implicitFunction hn hinr x).1 ∧
      ⟪u, (hΦ_cd.implicitFunction hn hinr x).1⟫_ℝ = 1 := by
    filter_upwards [hψ_ev] with x hx
    rw [hΦ0] at hx
    exact ⟨sub_eq_zero.mp (congrArg Prod.fst hx), sub_eq_zero.mp (congrArg Prod.snd hx)⟩
  have htop_ev := maxEigenvalue_eq_of_near hSymm hSimple hu_norm hu_eig
    hv_cd.continuousAt (congrArg Prod.fst hψ_self)
    hlam_cd.continuousAt (congrArg Prod.snd hψ_self)
    hH.continuousAt heig_ev
  exact hlam_cd.congr_of_eventuallyEq htop_ev

end ImplicitEigenpair

end ContinuousLinearMap

/-! ### 3. Hilbert-Space Gradient and Damian et al. Third-Order Self-Stabilization Identity -/

namespace InnerProductSpace

section HessianSharpnessGradient

/-- Hilbert-space gradient pairing for the simple top eigenvalue of a strictly differentiable
symmetric operator family: `⟪gradient (fun x ↦ (H x).maxEigenvalue) x₀, h⟫_ℝ = ⟪u, (H' h) u⟫_ℝ`. -/
theorem gradient_maxEigenvalue_inner
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
    {H : E → (F →L[ℝ] F)} {H' : E →L[ℝ] (F →L[ℝ] F)} {x₀ : E} {u : F}
    (hSymm : ∀ᶠ x in 𝓝 x₀, (H x).toLinearMap.IsSymmetric)
    (hH : HasStrictFDerivAt H H' x₀)
    (hSimple : (H x₀).IsSimpleTopEigenvalue)
    (hu_norm : ‖u‖ = 1) (hu_eig : H x₀ u = (H x₀).maxEigenvalue • u) (h : E) :
    ⟪gradient (fun x ↦ (H x).maxEigenvalue) x₀, h⟫_ℝ = ⟪u, (H' h) u⟫_ℝ := by
  have hfd := (ContinuousLinearMap.hasStrictFDerivAt_maxEigenvalue
    hSymm hH hSimple hu_norm hu_eig).hasFDerivAt
  rw [gradient, toDual_symm_apply]
  exact ContinuousLinearMap.fderiv_maxEigenvalue_apply hSymm hH hSimple hu_norm hu_eig h

/-- **Damian et al. third-order self-stabilization identity**: for a `C³` scalar function
`L : E → ℝ` on a nontrivial finite-dimensional real inner product space `E` whose Hessian
`H x := fderiv ℝ (gradient L) x` has simple top eigenvalue `S x₀` with unit eigenvector `u`,
`S x := (H x).maxEigenvalue` is `C¹` at `x₀` and
`⟪gradient S x₀, h⟫_ℝ = fderiv ℝ (fderiv ℝ (fderiv ℝ L)) x₀ u u h` for all `h : E`. -/
theorem gradient_maxEigenvalue_hessian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {L : E → ℝ} {x₀ u : E}
    (hL : ContDiffAt ℝ 3 L x₀)
    (hSimple : (fderiv ℝ (gradient L) x₀).IsSimpleTopEigenvalue)
    (hu_norm : ‖u‖ = 1)
    (hu_eig : fderiv ℝ (gradient L) x₀ u = (fderiv ℝ (gradient L) x₀).maxEigenvalue • u) :
    ContDiffAt ℝ 1 (fun x ↦ (fderiv ℝ (gradient L) x).maxEigenvalue) x₀ ∧
      (∀ h : E, ⟪gradient (fun x ↦ (fderiv ℝ (gradient L) x).maxEigenvalue) x₀, h⟫_ℝ =
        fderiv ℝ (fderiv ℝ (fderiv ℝ L)) x₀ u u h) ∧
      gradient (fun x ↦ (fderiv ℝ (gradient L) x).maxEigenvalue) x₀ =
        (toDual ℝ E).symm ((fderiv ℝ (fderiv ℝ (fderiv ℝ L)) x₀ u) u) := by
  have hH_eq : (fun x ↦ fderiv ℝ (gradient L) x) = TauCeti.hessianOperator L :=
    funext (TauCeti.fderiv_gradient L)
  have hH_cd : ContDiffAt ℝ 1 (fun x ↦ fderiv ℝ (gradient L) x) x₀ := by
    rw [hH_eq]
    exact hL.contDiffAt_hessianOperator (m := 1) (by norm_num)
  have hL_ev : ∀ᶠ x in 𝓝 x₀, ContDiffAt ℝ 3 L x := hL.eventually (by simp)
  have hSymm : ∀ᶠ x in 𝓝 x₀, (fderiv ℝ (gradient L) x).toLinearMap.IsSymmetric := by
    filter_upwards [hL_ev] with x hx
    rw [TauCeti.fderiv_gradient]
    exact (hx.of_le (by norm_num)).isSelfAdjoint_hessianOperator.isSymmetric
  have hS_cd : ContDiffAt ℝ 1 (fun x ↦ (fderiv ℝ (gradient L) x).maxEigenvalue) x₀ :=
    ContinuousLinearMap.contDiffAt_maxEigenvalue one_ne_zero hSymm hH_cd hSimple
  have hH_st := hH_cd.hasStrictFDerivAt_fderiv one_ne_zero
  have hinner : ∀ h : E, ⟪gradient (fun x ↦ (fderiv ℝ (gradient L) x).maxEigenvalue) x₀, h⟫_ℝ =
      fderiv ℝ (fderiv ℝ (fderiv ℝ L)) x₀ u u h := by
    intro h
    rw [gradient_maxEigenvalue_inner hSymm hH_st hSimple hu_norm hu_eig h, real_inner_comm]
    have hD : fderiv ℝ (fun x ↦ fderiv ℝ (gradient L) x) x₀ h =
        TauCeti.hessianOperator (fun y ↦ fderiv ℝ L y h) x₀ := by
      rw [hH_eq]
      exact hL.fderiv_hessianOperator_apply h
    rw [hD, TauCeti.inner_hessianOperator_left]
    exact TauCeti.fderiv_fderiv_fderiv_apply hL h u u
  refine ⟨hS_cd, hinner, ?_⟩
  apply (toDual ℝ E).injective
  ext h
  change ⟪gradient (fun x ↦ (fderiv ℝ (gradient L) x).maxEigenvalue) x₀, h⟫_ℝ =
    ⟪(toDual ℝ E).symm ((fderiv ℝ (fderiv ℝ (fderiv ℝ L)) x₀ u) u), h⟫_ℝ
  rw [toDual_symm_apply]
  exact hinner h

end HessianSharpnessGradient

end InnerProductSpace

/-! ### 4. Two-Dimensional Simple Variation and Repeated-Eigenvalue Witnesses -/

namespace SimpleEigenvalueDeriv

open ContinuousLinearMap

private def diagTwo (a b : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![a, b])

private lemma diagTwo_apply (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    diagTwo a b v = WithLp.toLp 2 ![a * v 0, b * v 1] := by
  ext k
  have h1 : (diagTwo a b v) k = (Matrix.diagonal ![a, b] *ᵥ WithLp.ofLp v) k := by
    rw [diagTwo, ← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      Matrix.toLpLin_apply (p := 2) (q := 2)]
  rw [h1]
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma diagTwo_isSymmetric (a b : ℝ) :
    (diagTwo a b).toLinearMap.IsSymmetric := by
  intro v w
  simp only [coe_coe, PiLp.inner_apply, diagTwo_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  ring

private lemma diagTwo_maxEigenvalue {a b : ℝ} (hab : b ≤ a) :
    (diagTwo a b).maxEigenvalue = a := by
  have hSymm := diagTwo_isSymmetric a b
  let e₀ := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0
  have he₀_eig : diagTwo a b e₀ = a • e₀ := by
    ext k; fin_cases k <;> simp [diagTwo_apply, e₀, EuclideanSpace.basisFun_apply]
  have hle : a ≤ (diagTwo a b).maxEigenvalue :=
    le_maxEigenvalue_of_hasEigenvalue hSymm
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr he₀_eig,
          norm_ne_zero_iff.mp (by rw [he₀_norm]; exact one_ne_zero)⟩)
  obtain ⟨w, hw_norm, hw_eig⟩ := exists_unit_eigenvector_maxEigenvalue hSymm
  have hge : (diagTwo a b).maxEigenvalue ≤ a := by
    have h1 : (diagTwo a b).maxEigenvalue = ⟪diagTwo a b w, w⟫_ℝ := by
      rw [hw_eig, real_inner_smul_left, real_inner_self_eq_norm_sq, hw_norm, one_pow, mul_one]
    have h2 : ⟪diagTwo a b w, w⟫_ℝ = a * w 0 ^ 2 + b * w 1 ^ 2 := by
      simp only [PiLp.inner_apply, diagTwo_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      ring
    have h3 : w 0 ^ 2 + w 1 ^ 2 = 1 := by
      have hn : ‖w‖ ^ 2 = 1 := by rw [hw_norm, one_pow]
      simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hn
    calc (diagTwo a b).maxEigenvalue
        = a * w 0 ^ 2 + b * w 1 ^ 2 := h1.trans h2
      _ ≤ a * w 0 ^ 2 + a * w 1 ^ 2 := by
          linarith [mul_le_mul_of_nonneg_right hab (sq_nonneg (w 1))]
      _ = a * (w 0 ^ 2 + w 1 ^ 2) := by ring
      _ = a := by rw [h3, mul_one]
  exact le_antisymm hge hle

/-- **Simple top eigenvalue variation witness**: for `H₁ x = diag(1 + x, -1)` at `x₀ = 0`,
`H₁ 0` has simple top eigenvalue `1` with unit eigenvector `e₀`, and
`HasDerivAt (fun x ↦ (H₁ x).maxEigenvalue) 1 0`. -/
theorem twoByTwo_hadamard_witness :
    let H₁ : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![1 + x, -1])
    (H₁ 0).IsSimpleTopEigenvalue ∧
      HasDerivAt (fun x ↦ (H₁ x).maxEigenvalue) 1 0 := by
  dsimp only
  change (diagTwo (1 + 0) (-1)).IsSimpleTopEigenvalue ∧
    HasDerivAt (fun x ↦ (diagTwo (1 + x) (-1)).maxEigenvalue) 1 0
  have hH₁_eq : ∀ᶠ x in 𝓝 (0 : ℝ), (diagTwo (1 + x) (-1)).maxEigenvalue = 1 + x := by
    filter_upwards
      [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with x hx
    exact diagTwo_maxEigenvalue (by linarith [hx.1])
  have hderiv : HasDerivAt (fun x ↦ (diagTwo (1 + x) (-1)).maxEigenvalue) 1 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).congr_of_eventuallyEq hH₁_eq
  have hSymm0 : (diagTwo (1 + 0) (-1)).toLinearMap.IsSymmetric := diagTwo_isSymmetric (1 + 0) (-1)
  have htop0 : (diagTwo (1 + 0) (-1)).maxEigenvalue = 1 := by
    simpa using diagTwo_maxEigenvalue (by norm_num)
  let e₀ := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0
  have heig : Module.End.eigenspace (diagTwo (1 + 0) (-1)).toLinearMap
      (diagTwo (1 + 0) (-1)).maxEigenvalue = ℝ ∙ e₀ := by
    apply le_antisymm
    · intro w hw
      rw [Module.End.mem_eigenspace_iff, htop0] at hw
      have hw1 : (diagTwo (1 + 0) (-1) w) 1 = ((1 : ℝ) • w) 1 :=
        congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hw
      simp only [diagTwo_apply, add_zero, neg_mul, one_mul, WithLp.ofLp_toLp,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul] at hw1
      have hw1_zero : w 1 = 0 := by linarith
      refine Submodule.mem_span_singleton.mpr ⟨w 0, ?_⟩
      ext k; fin_cases k
      · simp [e₀, EuclideanSpace.basisFun_apply]
      · simp [e₀, EuclideanSpace.basisFun_apply, hw1_zero]
    · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff, htop0]
      ext k; fin_cases k <;> simp [diagTwo_apply, e₀, EuclideanSpace.basisFun_apply]
  refine ⟨⟨hSymm0, ?_⟩, hderiv⟩
  rw [heig, finrank_span_singleton (norm_ne_zero_iff.mp (by rw [he₀_norm]; exact one_ne_zero))]

/-- **Sharpness counterexample at repeated top eigenvalue**: for `H₂ x = diag(x, -x)`,
`H₂ 0 = 0` has top eigenvalue `0` of multiplicity `2`, and `x ↦ (H₂ x).maxEigenvalue = |x|`
is not differentiable at `x₀ = 0`. -/
theorem twoByTwo_repeated_not_differentiable :
    let H₂ : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal ![x, -x])
    ¬ (H₂ 0).IsSimpleTopEigenvalue ∧
      ¬ DifferentiableAt ℝ (fun x ↦ (H₂ x).maxEigenvalue) 0 := by
  dsimp only
  change ¬ (diagTwo 0 (-0)).IsSimpleTopEigenvalue ∧
    ¬ DifferentiableAt ℝ (fun x ↦ (diagTwo x (-x)).maxEigenvalue) 0
  have hval : (fun x ↦ (diagTwo x (-x)).maxEigenvalue) = abs := by
    ext x
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      exact diagTwo_maxEigenvalue (by linarith)
    · rw [abs_of_nonpos hx]
      have hSymm := diagTwo_isSymmetric x (-x)
      let e₁ := EuclideanSpace.basisFun (Fin 2) ℝ 1
      have he₁_norm : ‖e₁‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 1
      have he₁_eig : diagTwo x (-x) e₁ = (-x) • e₁ := by
        ext k; fin_cases k <;> simp [diagTwo_apply, e₁, EuclideanSpace.basisFun_apply]
      have hle : -x ≤ (diagTwo x (-x)).maxEigenvalue :=
        le_maxEigenvalue_of_hasEigenvalue hSymm
          (Module.End.hasEigenvalue_of_hasEigenvector
            ⟨Module.End.mem_eigenspace_iff.mpr he₁_eig,
              norm_ne_zero_iff.mp (by rw [he₁_norm]; exact one_ne_zero)⟩)
      obtain ⟨w, hw_norm, hw_eig⟩ := exists_unit_eigenvector_maxEigenvalue hSymm
      have hge : (diagTwo x (-x)).maxEigenvalue ≤ -x := by
        have h1 : (diagTwo x (-x)).maxEigenvalue = ⟪diagTwo x (-x) w, w⟫_ℝ := by
          rw [hw_eig, real_inner_smul_left, real_inner_self_eq_norm_sq, hw_norm, one_pow, mul_one]
        have h2 : ⟪diagTwo x (-x) w, w⟫_ℝ = x * w 0 ^ 2 + (-x) * w 1 ^ 2 := by
          simp only [PiLp.inner_apply, diagTwo_apply, Fin.sum_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
          ring
        have h3 : w 0 ^ 2 + w 1 ^ 2 = 1 := by
          have hn : ‖w‖ ^ 2 = 1 := by rw [hw_norm, one_pow]
          simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hn
        calc (diagTwo x (-x)).maxEigenvalue
            = x * w 0 ^ 2 + (-x) * w 1 ^ 2 := h1.trans h2
          _ ≤ (-x) * w 0 ^ 2 + (-x) * w 1 ^ 2 := by
              linarith [mul_le_mul_of_nonneg_right (by linarith : x ≤ -x) (sq_nonneg (w 0))]
          _ = (-x) * (w 0 ^ 2 + w 1 ^ 2) := by ring
          _ = -x := by rw [h3, mul_one]
      exact le_antisymm hge hle
  refine ⟨?_, ?_⟩
  · rintro ⟨_, hfin⟩
    have h0 : diagTwo 0 (-0) = 0 := by
      ext v k; fin_cases k <;> simp [diagTwo_apply]
    have htop0 : (diagTwo 0 (-0)).maxEigenvalue = 0 := by
      have := congrFun hval 0
      simpa using this
    rw [htop0, h0] at hfin
    have heig_top : Module.End.eigenspace (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2)).toLinearMap 0 = ⊤ := by
      ext w; simp
    rw [heig_top, finrank_top, finrank_euclideanSpace_fin] at hfin
    omega
  · rw [hval]
    exact not_differentiableAt_abs_zero

end SimpleEigenvalueDeriv
