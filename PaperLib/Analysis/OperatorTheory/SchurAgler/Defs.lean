/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.InnerProductSpace.Positive

import Mathlib.Analysis.InnerProductSpace.Reproducing

/-!
# Test-Function Families, Admissible Kernels, and $\Psi$-Schur--Agler Spaces

Foundational layer for Agler-type test-function function theory on an abstract domain `Ω : Type*`,
following Dritschel--McCullough (2007), Ball--Guerra Huamán (2013), and
Bhattacharyya--Biswas--Chandel (2020):

1. **Test-function families and evaluation algebra**: `IsTestFunctionFamily Ψ`, `testRadius Ψ x`,
   and the canonical evaluation element `evalElt hΨ x : Ψ →ᵇ ℂ` with `‖evalElt hΨ x‖ < 1`.
2. **Positive kernels, Schur--tensor products, and $\Psi$-admissible kernels**: `IsPosKernel`,
   `IsScalarPosKernel`, `schurTensorProd` (`J ⊘ K` on `HilbertTensor ℂ Y E`),
   `IsAdmissibleKernel`, `IsScalarAdmissibleKernel`, positivity of `J ⊘ K`, Dirac admissibility
   `isScalarAdmissibleKernel_dirac`, and scalar-times-identity admissibility
   `IsScalarAdmissibleKernel.smul_id`.
3. **$\Psi$-Schur--Agler classes and $H^\infty_\Psi$ membership**: `IsSchurAgler`,
   `IsInPsiMultiplier`, `psiNorm`, scalar counterparts `IsScalarSchurAgler`,
   `IsInScalarPsiMultiplier`, `scalarPsiNorm`, their operator-multiplier bridges,
   and product closure `IsSchurAgler.comp`, `IsSchurAgler.comp_complex`,
   `IsScalarSchurAgler.mul`.

## Main declarations

* `PaperLib.SchurAgler.IsTestFunctionFamily`, `PaperLib.SchurAgler.testRadius`,
  `PaperLib.SchurAgler.evalElt`
* `PaperLib.SchurAgler.IsPosKernel`, `PaperLib.SchurAgler.IsScalarPosKernel`,
  `PaperLib.SchurAgler.schurTensorProd`
* `PaperLib.SchurAgler.IsAdmissibleKernel`, `PaperLib.SchurAgler.IsScalarAdmissibleKernel`,
  `PaperLib.SchurAgler.diracKernel`
* `PaperLib.SchurAgler.IsSchurAgler`, `PaperLib.SchurAgler.IsInPsiMultiplier`,
  `PaperLib.SchurAgler.psiNorm`
* `PaperLib.SchurAgler.IsScalarSchurAgler`, `PaperLib.SchurAgler.IsInScalarPsiMultiplier`,
  `PaperLib.SchurAgler.scalarPsiNorm`
-/

public section

namespace PaperLib.SchurAgler

open Complex ContinuousLinearMap Filter InnerProductSpace Topology
open scoped BoundedContinuousFunction ComplexOrder InnerProduct TensorProduct

section TestFunctions

variable {Ω : Type*}

/-- A collection `Ψ : Set (Ω → ℂ)` of test functions on `Ω` is nonempty and satisfies
`sup_{ψ ∈ Ψ} |ψ x| < 1` at every point `x : Ω`. -/
@[expose] def IsTestFunctionFamily (Ψ : Set (Ω → ℂ)) : Prop :=
  Ψ.Nonempty ∧ ∀ x : Ω, ∃ r : ℝ, r < 1 ∧ ∀ ψ ∈ Ψ, ‖ψ x‖ ≤ r

/-- Definitional formula for `PaperLib.SchurAgler.IsTestFunctionFamily`. -/
theorem isTestFunctionFamily_def (Ψ : Set (Ω → ℂ)) :
    IsTestFunctionFamily Ψ =
      (Ψ.Nonempty ∧ ∀ x : Ω, ∃ r : ℝ, r < 1 ∧ ∀ ψ ∈ Ψ, ‖ψ x‖ ≤ r) := rfl

/-- Characterization of `PaperLib.SchurAgler.IsTestFunctionFamily`. -/
@[grind =]
theorem isTestFunctionFamily_iff {Ψ : Set (Ω → ℂ)} :
    IsTestFunctionFamily Ψ ↔ Ψ.Nonempty ∧ ∀ x : Ω, ∃ r : ℝ, r < 1 ∧ ∀ ψ ∈ Ψ, ‖ψ x‖ ≤ r :=
  Iff.rfl

/-- Test radius `r_Ψ(x) = sup_{ψ ∈ Ψ} ‖ψ x‖` at `x : Ω`. -/
@[expose] noncomputable def testRadius (Ψ : Set (Ω → ℂ)) (x : Ω) : ℝ :=
  ⨆ ψ : Ψ, ‖ψ.1 x‖

/-- Definitional formula for `PaperLib.SchurAgler.testRadius`. -/
theorem testRadius_def (Ψ : Set (Ω → ℂ)) (x : Ω) :
    testRadius Ψ x = ⨆ ψ : Ψ, ‖ψ.1 x‖ := rfl

/-- Nonnegativity of `PaperLib.SchurAgler.testRadius`. -/
theorem testRadius_nonneg (Ψ : Set (Ω → ℂ)) (x : Ω) : 0 ≤ testRadius Ψ x :=
  Real.iSup_nonneg fun _ ↦ norm_nonneg _

/-- Any test-function family is nonempty. -/
theorem IsTestFunctionFamily.nonempty {Ψ : Set (Ω → ℂ)} (hΨ : IsTestFunctionFamily Ψ) :
    Ψ.Nonempty := hΨ.1

/-- For a test-function family, `‖ψ x‖` is bounded above uniformly in `ψ ∈ Ψ` at each `x`. -/
theorem IsTestFunctionFamily.bddAbove {Ψ : Set (Ω → ℂ)} (hΨ : IsTestFunctionFamily Ψ) (x : Ω) :
    BddAbove (Set.range fun ψ : Ψ ↦ ‖ψ.1 x‖) := by
  obtain ⟨r, _, hr⟩ := hΨ.2 x
  refine ⟨r, ?_⟩
  rintro _ ⟨ψ, rfl⟩
  exact hr ψ.1 ψ.2

/-- Pointwise bound `‖ψ x‖ ≤ testRadius Ψ x` for every `ψ ∈ Ψ`. -/
theorem IsTestFunctionFamily.norm_apply_le_testRadius {Ψ : Set (Ω → ℂ)}
    (hΨ : IsTestFunctionFamily Ψ) {ψ : Ω → ℂ} (hψ : ψ ∈ Ψ) (x : Ω) :
    ‖ψ x‖ ≤ testRadius Ψ x :=
  le_ciSup (hΨ.bddAbove x) ⟨ψ, hψ⟩

/-- Strict contraction radius `testRadius Ψ x < 1` at every point `x : Ω`. -/
theorem IsTestFunctionFamily.testRadius_lt_one {Ψ : Set (Ω → ℂ)}
    (hΨ : IsTestFunctionFamily Ψ) (x : Ω) : testRadius Ψ x < 1 := by
  have : Nonempty Ψ := hΨ.nonempty.to_subtype
  obtain ⟨r, hr1, hr⟩ := hΨ.2 x
  rw [testRadius_def]
  exact (ciSup_le fun ψ : Ψ ↦ hr ψ.1 ψ.2).trans_lt hr1

/-- Every test function takes values strictly inside the open unit disc. -/
theorem IsTestFunctionFamily.norm_lt_one {Ψ : Set (Ω → ℂ)} (hΨ : IsTestFunctionFamily Ψ)
    {ψ : Ω → ℂ} (hψ : ψ ∈ Ψ) (x : Ω) : ‖ψ x‖ < 1 :=
  (hΨ.norm_apply_le_testRadius hψ x).trans_lt (hΨ.testRadius_lt_one x)

/-- Evaluation element `E(x) ∈ Ψ →ᵇ ℂ` sending `ψ ↦ ψ x`, where `Ψ` carries the
pointwise-convergence subspace topology inherited from `Ω → ℂ`. -/
@[expose] noncomputable def evalElt {Ψ : Set (Ω → ℂ)}
    (hΨ : IsTestFunctionFamily Ψ) (x : Ω) : Ψ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ψ : Ψ ↦ ψ.1 x)
    ((continuous_apply x).comp continuous_subtype_val)
    (testRadius Ψ x)
    fun ψ ↦ hΨ.norm_apply_le_testRadius ψ.2 x

/-- Definitional formula for `PaperLib.SchurAgler.evalElt`. -/
theorem evalElt_def {Ψ : Set (Ω → ℂ)} (hΨ : IsTestFunctionFamily Ψ) (x : Ω) :
    evalElt hΨ x = BoundedContinuousFunction.ofNormedAddCommGroup
      (fun ψ : Ψ ↦ ψ.1 x)
      ((continuous_apply x).comp continuous_subtype_val)
      (testRadius Ψ x)
      fun ψ ↦ hΨ.norm_apply_le_testRadius ψ.2 x := rfl

/-- Evaluation of `evalElt hΨ x` at `ψ : Ψ`. -/
@[simp, grind =]
theorem evalElt_apply {Ψ : Set (Ω → ℂ)} (hΨ : IsTestFunctionFamily Ψ) (x : Ω) (ψ : Ψ) :
    evalElt hΨ x ψ = ψ.1 x := rfl

/-- Exact norm identity `‖evalElt hΨ x‖ = testRadius Ψ x`. -/
@[simp]
theorem norm_evalElt {Ψ : Set (Ω → ℂ)} (hΨ : IsTestFunctionFamily Ψ) (x : Ω) :
    ‖evalElt hΨ x‖ = testRadius Ψ x := by
  have : Nonempty Ψ := hΨ.nonempty.to_subtype
  rw [BoundedContinuousFunction.norm_eq_iSup_norm]
  simp [testRadius_def]

/-- Strict norm contraction `‖evalElt hΨ x‖ < 1`. -/
theorem norm_evalElt_lt_one {Ψ : Set (Ω → ℂ)} (hΨ : IsTestFunctionFamily Ψ) (x : Ω) :
    ‖evalElt hΨ x‖ < 1 := by
  rw [norm_evalElt]; exact hΨ.testRadius_lt_one x

end TestFunctions

section PositiveKernels

variable {Ω E Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- An operator-valued kernel `K : Ω → Ω → (E →L[ℂ] E)` is positive if every finite quadratic
form `∑ i, ∑ j, ⟪ξ i, K (x i) (x j) (ξ j)⟫_ℂ` is real and nonnegative. -/
@[expose] def IsPosKernel (K : Ω → Ω → (E →L[ℂ] E)) : Prop :=
  ∀ (n : ℕ) (x : Fin n → Ω) (ξ : Fin n → E),
    (0 : ℂ) ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, K (x i) (x j) (ξ j)⟫_ℂ

/-- Definitional formula for `PaperLib.SchurAgler.IsPosKernel`. -/
theorem isPosKernel_def (K : Ω → Ω → (E →L[ℂ] E)) :
    IsPosKernel K = ∀ (n : ℕ) (x : Fin n → Ω) (ξ : Fin n → E),
      (0 : ℂ) ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, K (x i) (x j) (ξ j)⟫_ℂ := rfl

/-- Characterization of `PaperLib.SchurAgler.IsPosKernel`. -/
@[grind =]
theorem isPosKernel_iff {K : Ω → Ω → (E →L[ℂ] E)} :
    IsPosKernel K ↔ ∀ (n : ℕ) (x : Fin n → Ω) (ξ : Fin n → E),
      (0 : ℂ) ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, K (x i) (x j) (ξ j)⟫_ℂ := Iff.rfl

private lemma complex_nonneg_iff {z : ℂ} : (0 : ℂ) ≤ z ↔ 0 ≤ z.re ∧ z.im = 0 := by
  rw [Complex.le_def, Complex.zero_re, Complex.zero_im, eq_comm]

private lemma finsupp_sum_fin_sum_single {α M : Type*} [AddCommMonoid M] {n : ℕ}
    (x : Fin n → α) (ξ : Fin n → M) (F : α → M → ℂ)
    (h0 : ∀ a, F a 0 = 0) (hadd : ∀ a m₁ m₂, F a (m₁ + m₂) = F a m₁ + F a m₂) :
    (∑ i : Fin n, Finsupp.single (x i) (ξ i)).sum F = ∑ i : Fin n, F (x i) (ξ i) := by
  classical
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finsupp.sum_add_index' h0 hadd,
      Finsupp.sum_single_index (h0 _)]
    exact congrArg (· + F (x (Fin.last k)) (ξ (Fin.last k)))
      (ih (x ∘ Fin.castSucc) (ξ ∘ Fin.castSucc))

/-- Nonnegativity of the real part of the quadratic form for a positive kernel. -/
theorem IsPosKernel.re_sum_nonneg {K : Ω → Ω → (E →L[ℂ] E)} (hK : IsPosKernel K)
    {n : ℕ} (x : Fin n → Ω) (ξ : Fin n → E) :
    0 ≤ (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, K (x i) (x j) (ξ j)⟫_ℂ).re :=
  (complex_nonneg_iff.mp (hK n x ξ)).1

/-- Vanishing of the imaginary part of the quadratic form for a positive kernel. -/
theorem IsPosKernel.im_sum_eq_zero {K : Ω → Ω → (E →L[ℂ] E)} (hK : IsPosKernel K)
    {n : ℕ} (x : Fin n → Ω) (ξ : Fin n → E) :
    (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, K (x i) (x j) (ξ j)⟫_ℂ).im = 0 :=
  (complex_nonneg_iff.mp (hK n x ξ)).2

/-- Polarization Hermitian symmetry `⟪v, K x y w⟫_ℂ = star ⟪w, K y x v⟫_ℂ` for positive kernels. -/
theorem IsPosKernel.inner_symm {K : Ω → Ω → (E →L[ℂ] E)} (hK : IsPosKernel K)
    (x y : Ω) (v w : E) : ⟪v, K x y w⟫_ℂ = star ⟪w, K y x v⟫_ℂ := by
  have hreal : ∀ a b : ℂ,
      (⟪a • v, K x x (a • v)⟫_ℂ + ⟪a • v, K x y (b • w)⟫_ℂ +
        ⟪b • w, K y x (a • v)⟫_ℂ + ⟪b • w, K y y (b • w)⟫_ℂ).im = 0 := fun a b ↦ by
    have him := hK.im_sum_eq_zero ![x, y] ![a • v, b • w]
    simpa [Fin.sum_univ_two, add_assoc] using him
  have hdiag : ∀ (z : Ω) (u : E), (⟪u, K z z u⟫_ℂ).im = 0 := fun z u ↦ by
    simpa using hK.im_sum_eq_zero ![z] ![u]
  have h1 := hreal 1 1
  have h2 := hreal 1 Complex.I
  simp only [one_smul, Complex.add_im, hdiag x v, hdiag y w, hdiag y (Complex.I • w),
    zero_add, add_zero] at h1 h2
  have hre : (⟪v, K x y w⟫_ℂ).re = (⟪w, K y x v⟫_ℂ).re := by
    have h2' : (⟪v, K x y (Complex.I • w)⟫_ℂ).im + (⟪Complex.I • w, K y x v⟫_ℂ).im = 0 := h2
    rw [(K x y).map_smul Complex.I w, inner_smul_right, inner_smul_left, Complex.conj_I] at h2'
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
      Complex.neg_im, neg_mul] at h2'
    linarith
  have him : (⟪v, K x y w⟫_ℂ).im = -(⟪w, K y x v⟫_ℂ).im := by linarith
  rw [RCLike.star_def]
  apply Complex.ext
  · rw [Complex.conj_re]; exact hre
  · rw [Complex.conj_im]; exact him

/-- Every positive kernel on a complete Hilbert space is Hermitian: `(K x y)† = K y x`. -/
theorem IsPosKernel.adjoint_eq [CompleteSpace E] {K : Ω → Ω → (E →L[ℂ] E)} (hK : IsPosKernel K)
    (x y : Ω) : (K x y).adjoint = K y x := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, hK.inner_symm x y u v, RCLike.star_def,
    inner_conj_symm]

/-- Characterization of `IsPosKernel` via Hermitian symmetry and real-part nonnegativity. -/
theorem isPosKernel_iff_isHermitian_and_re_nonneg [CompleteSpace E] {K : Ω → Ω → (E →L[ℂ] E)} :
    IsPosKernel K ↔ (∀ x y : Ω, (K x y).adjoint = K y x) ∧
      ∀ (n : ℕ) (x : Fin n → Ω) (ξ : Fin n → E),
        0 ≤ (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, K (x i) (x j) (ξ j)⟫_ℂ).re := by
  refine ⟨fun hK ↦ ⟨hK.adjoint_eq, fun _ x ξ ↦ hK.re_sum_nonneg x ξ⟩, fun ⟨hadj, hre⟩ n x ξ ↦ ?_⟩
  rw [complex_nonneg_iff]
  refine ⟨hre n x ξ, ?_⟩
  set S : ℂ := ∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, K (x i) (x j) (ξ j)⟫_ℂ
  have hconj : starRingEnd ℂ S = S := by
    simp only [S, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_right, hadj]
  have him := congrArg Complex.im hconj
  simp only [Complex.conj_im] at him
  linarith

/-- Bridge between `IsPosKernel K` and Mathlib's `Matrix.PosSemidef (Matrix.of K)`. -/
theorem isPosKernel_iff_matrixPosSemidef [CompleteSpace E] {K : Ω → Ω → (E →L[ℂ] E)} :
    IsPosKernel K ↔ (Matrix.of K).PosSemidef := by
  rw [isPosKernel_iff_isHermitian_and_re_nonneg, RKHS.posSemidef_iff_re_sum_kernel']
  have herm_iff : (∀ x y : Ω, (K x y).adjoint = K y x) ↔ (Matrix.of K).IsHermitian := by
    refine ⟨fun h ↦ Matrix.ext fun x y ↦ ?_, fun h x y ↦ ?_⟩
    · simpa [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint] using h y x
    · have := h.apply y x
      simpa [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint] using this
  rw [herm_iff]
  refine and_congr_right fun _ ↦ ⟨fun h vv ↦ ?_, fun h n x ξ ↦ ?_⟩
  · classical
    let s := vv.support
    let e := s.equivFin
    have hs := h s.card (fun i ↦ (e.symm i).1) (fun i ↦ vv (e.symm i).1)
    have heq : (∑ i : Fin s.card, ∑ j : Fin s.card,
        ⟪vv (e.symm i).1, K (e.symm i).1 (e.symm j).1 (vv (e.symm j).1)⟫_ℂ).re =
        RCLike.re (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪Matrix.of K x' x w, w'⟫_ℂ) := by
      simp only [Finsupp.sum, RCLike.re_eq_complex_re, Matrix.of_apply]
      simp_rw [Complex.re_sum]
      let F : Ω → Ω → ℝ := fun a b ↦ (⟪vv a, K a b (vv b)⟫_ℂ).re
      change (∑ i : Fin s.card, ∑ j : Fin s.card, F (e.symm i).1 (e.symm j).1) =
        ∑ x ∈ s, ∑ x' ∈ s, (⟪K x' x (vv x), vv x'⟫_ℂ).re
      rw [Equiv.sum_comp e.symm (fun a : s ↦ ∑ j : Fin s.card, F a.1 (e.symm j).1),
        Finset.sum_coe_sort s (fun a ↦ ∑ j : Fin s.card, F a (e.symm j).1)]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Equiv.sum_comp e.symm (fun b : s ↦ F a b.1), Finset.sum_coe_sort s (fun b ↦ F a b)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      dsimp only [F]
      rw [← Complex.conj_re, inner_conj_symm]
    exact heq ▸ hs
  · classical
    let vv : Ω →₀ E := ∑ i : Fin n, Finsupp.single (x i) (ξ i)
    have hvv := h vv
    have heq : (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, K (x i) (x j) (ξ j)⟫_ℂ).re =
        RCLike.re (vv.sum fun a w ↦ vv.sum fun b u ↦ ⟪Matrix.of K b a w, u⟫_ℂ) := by
      have h1 : (vv.sum fun a w ↦ vv.sum fun b u ↦ ⟪Matrix.of K b a w, u⟫_ℂ) =
          ∑ i : Fin n, ∑ j : Fin n, ⟪K (x j) (x i) (ξ i), ξ j⟫_ℂ := by
        rw [finsupp_sum_fin_sum_single x ξ (fun a w ↦ vv.sum fun b u ↦ ⟪Matrix.of K b a w, u⟫_ℂ)
          (fun a ↦ by simp) (fun a w₁ w₂ ↦ by simp [map_add, inner_add_left])]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact finsupp_sum_fin_sum_single x ξ (fun b u ↦ ⟪Matrix.of K b (x i) (ξ i), u⟫_ℂ)
          (fun b ↦ by simp) (fun b u₁ u₂ ↦ by simp [inner_add_right])
      rw [RCLike.re_eq_complex_re, h1]
      simp_rw [Complex.re_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Complex.conj_re, inner_conj_symm]
    exact heq ▸ hvv

/-- Zero kernel is positive. -/
theorem isPosKernel_zero : IsPosKernel (fun (_ _ : Ω) ↦ (0 : E →L[ℂ] E)) := fun _ _ _ ↦ by simp

/-- Pointwise sum of positive kernels is positive. -/
theorem IsPosKernel.add {K₁ K₂ : Ω → Ω → (E →L[ℂ] E)} (h₁ : IsPosKernel K₁)
    (h₂ : IsPosKernel K₂) : IsPosKernel (fun x y ↦ K₁ x y + K₂ x y) := by
  intro n x ξ
  have heq : (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, (K₁ (x i) (x j) + K₂ (x i) (x j)) (ξ j)⟫_ℂ) =
      (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, K₁ (x i) (x j) (ξ j)⟫_ℂ) +
      (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, K₂ (x i) (x j) (ξ j)⟫_ℂ) := by
    simp only [add_apply, inner_add_right, Finset.sum_add_distrib]
  rw [heq]
  exact add_nonneg (h₁ n x ξ) (h₂ n x ξ)

/-- Nonnegative real scalar multiple of a positive kernel is positive. -/
theorem IsPosKernel.smul_real {c : ℝ} (hc : 0 ≤ c) {K : Ω → Ω → (E →L[ℂ] E)}
    (hK : IsPosKernel K) : IsPosKernel (fun x y ↦ (c : ℂ) • K x y) := by
  intro n x ξ
  have heq : (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, ((c : ℂ) • K (x i) (x j)) (ξ j)⟫_ℂ) =
      (c : ℂ) * ∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, K (x i) (x j) (ξ j)⟫_ℂ := by
    simp only [smul_apply, inner_smul_right, ← Finset.mul_sum]
  rw [heq]
  exact mul_nonneg (Complex.zero_le_real.mpr hc) (hK n x ξ)

/-- Outer-product kernel `x, y ↦ (T x)† ∘L T y` is positive. -/
theorem isPosKernel_outer {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [CompleteSpace E] (T : Ω → (E →L[ℂ] H)) :
    IsPosKernel (fun x y ↦ (T x).adjoint.comp (T y)) := by
  intro n x ξ
  have heq : (∑ i : Fin n, ∑ j : Fin n,
        ⟪ξ i, ((T (x i)).adjoint.comp (T (x j))) (ξ j)⟫_ℂ) =
      ((‖∑ j : Fin n, T (x j) (ξ j)‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ∀ i j : Fin n, ⟪ξ i, ((T (x i)).adjoint.comp (T (x j))) (ξ j)⟫_ℂ =
        ⟪T (x i) (ξ i), T (x j) (ξ j)⟫_ℂ := fun i j ↦ by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    simp_rw [h1, ← inner_sum, ← sum_inner, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [heq]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

/-- Congruence `x, y ↦ (T x)† ∘L K(x, y) ∘L T y` preserves kernel positivity. -/
theorem IsPosKernel.comp_left_right {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [CompleteSpace E] {K : Ω → Ω → (E →L[ℂ] E)} (hK : IsPosKernel K)
    (T : Ω → (F →L[ℂ] E)) :
    IsPosKernel (fun x y ↦ (T x).adjoint.comp ((K x y).comp (T y))) := by
  intro n x ξ
  have heq : (∑ i : Fin n, ∑ j : Fin n,
        ⟪ξ i, ((T (x i)).adjoint.comp ((K (x i) (x j)).comp (T (x j)))) (ξ j)⟫_ℂ) =
      ∑ i : Fin n, ∑ j : Fin n, ⟪T (x i) (ξ i), K (x i) (x j) (T (x j) (ξ j))⟫_ℂ := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
  rw [heq]
  exact hK n x (fun i ↦ T (x i) (ξ i))

/-- Right-adjoint congruence `x, y ↦ T x ∘L K(x, y) ∘L (T y)†` preserves kernel positivity. -/
theorem IsPosKernel.comp_right_adjoint {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [CompleteSpace E] {K : Ω → Ω → (E →L[ℂ] E)} (hK : IsPosKernel K)
    (T : Ω → (E →L[ℂ] F)) :
    IsPosKernel (fun x y ↦ (T x).comp ((K x y).comp (T y).adjoint)) := by
  simpa only [ContinuousLinearMap.adjoint_adjoint] using hK.comp_left_right (fun x ↦ (T x).adjoint)

/-- Constant identity kernel `(x, y) ↦ id` is positive. -/
theorem isPosKernel_const_id [CompleteSpace E] :
    IsPosKernel (fun (_ _ : Ω) ↦ ContinuousLinearMap.id ℂ E) := by
  simpa [ContinuousLinearMap.adjoint_id] using
    isPosKernel_outer (fun _ : Ω ↦ ContinuousLinearMap.id ℂ E)

/-- Restricting a positive kernel along a map `ι : X → Ω` preserves positivity. -/
theorem IsPosKernel.comap {X : Type*} {K : Ω → Ω → (E →L[ℂ] E)} (hK : IsPosKernel K)
    (ι : X → Ω) : IsPosKernel (fun x y ↦ K (ι x) (ι y)) :=
  fun n x ξ ↦ hK n (fun i ↦ ι (x i)) ξ

/-- Extending an operator-valued kernel on a subset `X : Set Ω` by zero outside `X × X`. -/
@[expose] noncomputable def zeroExtendKernel (X : Set Ω) (K : X → X → (E →L[ℂ] E)) (x y : Ω) :
    E →L[ℂ] E := by
  classical exact if hx : x ∈ X then if hy : y ∈ X then K ⟨x, hx⟩ ⟨y, hy⟩ else 0 else 0

/-- Definitional formula for `PaperLib.SchurAgler.zeroExtendKernel`. -/
theorem zeroExtendKernel_def (X : Set Ω) (K : X → X → (E →L[ℂ] E)) (x y : Ω) :
    zeroExtendKernel X K x y =
      by classical exact if hx : x ∈ X then if hy : y ∈ X then K ⟨x, hx⟩ ⟨y, hy⟩ else 0 else 0 :=
  rfl

/-- Evaluation of `zeroExtendKernel` inside `X × X`. -/
@[simp, grind =]
theorem zeroExtendKernel_apply_mem {X : Set Ω} (K : X → X → (E →L[ℂ] E)) {x y : Ω}
    (hx : x ∈ X) (hy : y ∈ X) : zeroExtendKernel X K x y = K ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical simp [zeroExtendKernel_def, hx, hy]

/-- Evaluation of `zeroExtendKernel` when the left point lies outside `X`. -/
@[simp, grind =]
theorem zeroExtendKernel_of_notMem_left {X : Set Ω} (K : X → X → (E →L[ℂ] E)) {x y : Ω}
    (hx : x ∉ X) : zeroExtendKernel X K x y = 0 := by
  classical simp [zeroExtendKernel_def, hx]

/-- Evaluation of `zeroExtendKernel` when the right point lies outside `X`. -/
@[simp, grind =]
theorem zeroExtendKernel_of_notMem_right {X : Set Ω} (K : X → X → (E →L[ℂ] E)) {x y : Ω}
    (hy : y ∉ X) : zeroExtendKernel X K x y = 0 := by
  classical by_cases hx : x ∈ X <;> simp [zeroExtendKernel_def, hx, hy]

/-- Extending a positive kernel on a subset `X : Set Ω` by zero outside `X × X` preserves
positivity. -/
theorem IsPosKernel.zeroExtend {X : Set Ω} {K : X → X → (E →L[ℂ] E)} (hK : IsPosKernel K) :
    IsPosKernel (zeroExtendKernel X K) := by
  classical
  intro n x ξ
  by_cases hX : X.Nonempty
  · have : Nonempty X := hX.to_subtype
    let x' : Fin n → X := fun i ↦ if hx : x i ∈ X then ⟨x i, hx⟩ else Classical.arbitrary X
    let ξ' : Fin n → E := fun i ↦ if x i ∈ X then ξ i else 0
    have heq : (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, zeroExtendKernel X K (x i) (x j) (ξ j)⟫_ℂ) =
        ∑ i : Fin n, ∑ j : Fin n, ⟪ξ' i, K (x' i) (x' j) (ξ' j)⟫_ℂ := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hi : x i ∈ X <;> by_cases hj : x j ∈ X <;> simp [x', ξ', hi, hj]
    rw [heq]
    exact hK n x' ξ'
  · have hnone : ∀ y : Ω, y ∉ X := fun y hy ↦ hX ⟨y, hy⟩
    simp [hnone]

/-- A scalar kernel `k : Ω → Ω → ℂ` is positive if `∑ i, ∑ j, star (c i) * c j * k (x i) (x j)`
is real and nonnegative for all finite tuples. -/
@[expose] def IsScalarPosKernel (k : Ω → Ω → ℂ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → Ω) (c : Fin n → ℂ),
    (0 : ℂ) ≤ ∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * k (x i) (x j)

/-- Definitional formula for `PaperLib.SchurAgler.IsScalarPosKernel`. -/
theorem isScalarPosKernel_def (k : Ω → Ω → ℂ) :
    IsScalarPosKernel k = ∀ (n : ℕ) (x : Fin n → Ω) (c : Fin n → ℂ),
      (0 : ℂ) ≤ ∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * k (x i) (x j) := rfl

/-- Characterization of `PaperLib.SchurAgler.IsScalarPosKernel`. -/
@[grind =]
theorem isScalarPosKernel_iff {k : Ω → Ω → ℂ} :
    IsScalarPosKernel k ↔ ∀ (n : ℕ) (x : Fin n → Ω) (c : Fin n → ℂ),
      (0 : ℂ) ≤ ∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * k (x i) (x j) := Iff.rfl

/-- Bridge between scalar positive kernels and `ℂ →L[ℂ] ℂ` operator positive kernels. -/
theorem isScalarPosKernel_iff_isPosKernel_mul {k : Ω → Ω → ℂ} :
    IsScalarPosKernel k ↔ IsPosKernel (fun x y ↦ ContinuousLinearMap.mul ℂ ℂ (k x y)) := by
  refine ⟨fun hk n x c ↦ ?_, fun hk n x c ↦ ?_⟩
  · have h := hk n x c
    simpa [ContinuousLinearMap.mul_apply', RCLike.inner_apply', mul_comm, mul_assoc,
      mul_left_comm] using h
  · have h := hk n x c
    simpa [ContinuousLinearMap.mul_apply', RCLike.inner_apply', mul_comm, mul_assoc,
      mul_left_comm] using h

/-- Conjugate symmetry `star (k x y) = k y x` for scalar positive kernels. -/
theorem IsScalarPosKernel.conj_symm {k : Ω → Ω → ℂ} (hk : IsScalarPosKernel k) (x y : Ω) :
    star (k x y) = k y x := by
  have h1 := (isScalarPosKernel_iff_isPosKernel_mul.mp hk).inner_symm y x 1 1
  simpa [ContinuousLinearMap.mul_apply', RCLike.inner_apply'] using h1.symm

/-- Real nonnegativity on the diagonal for scalar positive kernels. -/
theorem IsScalarPosKernel.diag_nonneg {k : Ω → Ω → ℂ} (hk : IsScalarPosKernel k) (x : Ω) :
    0 ≤ k x x := by
  simpa using hk 1 ![x] ![1]

/-- Bridge between `IsScalarPosKernel k` and Mathlib's `Matrix.PosSemidef (Matrix.of k)`. -/
theorem isScalarPosKernel_iff_matrixPosSemidef {k : Ω → Ω → ℂ} :
    IsScalarPosKernel k ↔ (Matrix.of k).PosSemidef := by
  refine ⟨fun hk ↦ ⟨Matrix.ext fun x y ↦ ?_, fun c ↦ ?_⟩, fun ⟨_, hc⟩ n x c ↦ ?_⟩
  · simpa [Matrix.conjTranspose_apply] using hk.conj_symm y x
  · classical
    let s := c.support
    let e := s.equivFin
    have h := hk s.card (fun i ↦ (e.symm i).1) (fun i ↦ c (e.symm i).1)
    have heq : (∑ i : Fin s.card, ∑ j : Fin s.card,
        star (c (e.symm i).1) * c (e.symm j).1 * k (e.symm i).1 (e.symm j).1) =
        c.sum fun a z ↦ c.sum fun b w ↦ star z * Matrix.of k a b * w := by
      simp only [Finsupp.sum]
      rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.of_apply]; ring
    exact heq ▸ h
  · classical
    let c₀ : Ω →₀ ℂ := ∑ i : Fin n, Finsupp.single (x i) (c i)
    have h := hc c₀
    have heq : (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * k (x i) (x j)) =
        c₀.sum fun a z ↦ c₀.sum fun b w ↦ star z * Matrix.of k a b * w := by
      have h1 := finsupp_sum_fin_sum_single x c
        (fun a z ↦ c₀.sum fun b w ↦ star z * Matrix.of k a b * w)
        (fun a ↦ by simp) (fun a z₁ z₂ ↦ by simp [star_add, add_mul, Finsupp.sum_add])
      rw [h1]
      symm
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h2 := finsupp_sum_fin_sum_single x c
        (fun b w ↦ star (c i) * Matrix.of k (x i) b * w)
        (fun b ↦ by simp) (fun b w₁ w₂ ↦ by simp [mul_add])
      rw [h2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.of_apply]; ring
    exact heq ▸ h

/-- Zero scalar kernel is positive. -/
theorem isScalarPosKernel_zero : IsScalarPosKernel (fun (_ _ : Ω) ↦ (0 : ℂ)) :=
  fun _ _ _ ↦ by simp

/-- Sum of scalar positive kernels is positive. -/
theorem IsScalarPosKernel.add {k₁ k₂ : Ω → Ω → ℂ} (h₁ : IsScalarPosKernel k₁)
    (h₂ : IsScalarPosKernel k₂) : IsScalarPosKernel (fun x y ↦ k₁ x y + k₂ x y) := by
  rw [isScalarPosKernel_iff_isPosKernel_mul] at h₁ h₂ ⊢
  simpa [map_add] using h₁.add h₂

/-- Nonnegative real multiple of a scalar positive kernel is positive. -/
theorem IsScalarPosKernel.smul_real {c : ℝ} (hc : 0 ≤ c) {k : Ω → Ω → ℂ}
    (hk : IsScalarPosKernel k) : IsScalarPosKernel (fun x y ↦ (c : ℂ) * k x y) := by
  intro n x a
  have heq : (∑ i : Fin n, ∑ j : Fin n, star (a i) * a j * ((c : ℂ) * k (x i) (x j))) =
      (c : ℂ) * ∑ i : Fin n, ∑ j : Fin n, star (a i) * a j * k (x i) (x j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  exact mul_nonneg (Complex.zero_le_real.mpr hc) (hk n x a)

/-- Scalar rank-one kernel `(x, y) ↦ f x * star (f y)` is positive. -/
theorem isScalarPosKernel_rankOne (f : Ω → ℂ) :
    IsScalarPosKernel (fun x y ↦ f x * star (f y)) := by
  intro n x c
  have heq : (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * (f (x i) * star (f (x j)))) =
      (‖∑ i : Fin n, c i * star (f (x i))‖ ^ 2 : ℝ) := by
    have h1 : (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * (f (x i) * star (f (x j)))) =
        star (∑ i : Fin n, c i * star (f (x i))) * (∑ j : Fin n, c j * star (f (x j))) := by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [star_mul]; ring
    rw [h1, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [heq]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

/-- Constant scalar kernel `1` is positive. -/
theorem isScalarPosKernel_const_one : IsScalarPosKernel (fun (_ _ : Ω) ↦ (1 : ℂ)) := by
  simpa using isScalarPosKernel_rankOne (fun _ : Ω ↦ (1 : ℂ))

/-- Scalar Dirac kernel `δ_{x₀}` supported at `(x₀, x₀)`. -/
@[expose] noncomputable def diracKernel (x₀ : Ω) (x y : Ω) : ℂ :=
  by classical exact if x = x₀ ∧ y = x₀ then 1 else 0

/-- Definitional formula for `PaperLib.SchurAgler.diracKernel`. -/
theorem diracKernel_def (x₀ x y : Ω) :
    diracKernel x₀ x y = by classical exact if x = x₀ ∧ y = x₀ then 1 else 0 := rfl

/-- Evaluation of `diracKernel x₀` on the diagonal `(x₀, x₀)`. -/
@[simp, grind =]
theorem diracKernel_self (x₀ : Ω) : diracKernel x₀ x₀ x₀ = 1 := by
  classical simp [diracKernel_def]

/-- Evaluation of `diracKernel x₀` away from `(x₀, x₀)`. -/
@[simp, grind =]
theorem diracKernel_of_ne {x₀ x y : Ω} (h : x ≠ x₀ ∨ y ≠ x₀) : diracKernel x₀ x y = 0 := by
  classical
  rw [diracKernel_def]
  split_ifs with hxy
  · exact absurd hxy.1 (h.elim id fun hy ↦ False.elim (hy hxy.2))
  · rfl

/-- Every Dirac kernel `diracKernel x₀` is a scalar positive kernel. -/
theorem isScalarPosKernel_dirac (x₀ : Ω) : IsScalarPosKernel (diracKernel x₀) := by
  classical
  have heq : diracKernel x₀ = fun x y ↦
      (if x = x₀ then (1 : ℂ) else 0) * star (if y = x₀ then (1 : ℂ) else 0) := by
    ext x y
    by_cases hx : x = x₀ <;> by_cases hy : y = x₀ <;> simp [hx, hy]
  rw [heq]
  exact isScalarPosKernel_rankOne _

/-- Schur--tensor product `(J ⊘ K)(x, y) := HilbertTensor.mapL (J x y) (K x y)` on
`HilbertTensor ℂ Y E`. -/
@[expose] noncomputable def schurTensorProd (J : Ω → Ω → (Y →L[ℂ] Y)) (K : Ω → Ω → (E →L[ℂ] E))
    (x y : Ω) : HilbertTensor ℂ Y E →L[ℂ] HilbertTensor ℂ Y E :=
  HilbertTensor.mapL (J x y) (K x y)

/-- Definitional formula for `PaperLib.SchurAgler.schurTensorProd`. -/
theorem schurTensorProd_def (J : Ω → Ω → (Y →L[ℂ] Y)) (K : Ω → Ω → (E →L[ℂ] E)) (x y : Ω) :
    schurTensorProd J K x y = HilbertTensor.mapL (J x y) (K x y) := rfl

/-- Pure-tensor action of `PaperLib.SchurAgler.schurTensorProd`. -/
@[simp, grind =]
theorem schurTensorProd_tmul (J : Ω → Ω → (Y →L[ℂ] Y)) (K : Ω → Ω → (E →L[ℂ] E))
    (x y : Ω) (u : Y) (v : E) :
    schurTensorProd J K x y (HilbertTensor.tmul ℂ u v) =
      HilbertTensor.tmul ℂ (J x y u) (K x y v) := by
  rw [schurTensorProd_def, HilbertTensor.mapL_tmul]

/-- Additivity in the left kernel of `schurTensorProd`. -/
theorem schurTensorProd_add_left (J₁ J₂ : Ω → Ω → (Y →L[ℂ] Y)) (K : Ω → Ω → (E →L[ℂ] E))
    (x y : Ω) :
    schurTensorProd (fun a b ↦ J₁ a b + J₂ a b) K x y =
      schurTensorProd J₁ K x y + schurTensorProd J₂ K x y :=
  HilbertTensor.mapL_add_left _ _ _

/-- Left scalar compatibility of `schurTensorProd`. -/
theorem schurTensorProd_smul_left (c : ℂ) (J : Ω → Ω → (Y →L[ℂ] Y)) (K : Ω → Ω → (E →L[ℂ] E))
    (x y : Ω) :
    schurTensorProd (fun a b ↦ c • J a b) K x y = c • schurTensorProd J K x y :=
  HilbertTensor.mapL_smul_left c _ _

/-- Operator-valued Schur product theorem: the Schur--tensor product of two positive kernels on
complete Hilbert spaces is positive. -/
theorem IsPosKernel.schurTensorProd [CompleteSpace Y] [CompleteSpace E]
    {J : Ω → Ω → (Y →L[ℂ] Y)} {K : Ω → Ω → (E →L[ℂ] E)}
    (hJ : IsPosKernel J) (hK : IsPosKernel K) :
    IsPosKernel (PaperLib.SchurAgler.schurTensorProd J K) := by
  let : Fact (Matrix.of J).PosSemidef := ⟨isPosKernel_iff_matrixPosSemidef.mp hJ⟩
  let : Fact (Matrix.of K).PosSemidef := ⟨isPosKernel_iff_matrixPosSemidef.mp hK⟩
  let H₁ := RKHS.OfKernel (Matrix.of J)
  let H₂ := RKHS.OfKernel (Matrix.of K)
  let A : Ω → (Y →L[ℂ] H₁) := fun x ↦ RKHS.kerFun H₁ x
  let B : Ω → (E →L[ℂ] H₂) := fun x ↦ RKHS.kerFun H₂ x
  have hAB : PaperLib.SchurAgler.schurTensorProd J K =
      fun x y ↦ (HilbertTensor.mapL (A x) (B x)).adjoint.comp (HilbertTensor.mapL (A y) (B y)) := by
    ext x y
    rw [HilbertTensor.adjoint_mapL, ← HilbertTensor.mapL_comp, schurTensorProd_def]
    have h1 : (A x).adjoint.comp (A y) = J x y := by
      have := congrArg (fun M : Matrix Ω Ω (Y →L[ℂ] Y) ↦ M x y)
        (RKHS.OfKernel.kernel_ofKernel (K := Matrix.of J))
      simpa [RKHS.kernel_apply, A] using this
    have h2 : (B x).adjoint.comp (B y) = K x y := by
      have := congrArg (fun M : Matrix Ω Ω (E →L[ℂ] E) ↦ M x y)
        (RKHS.OfKernel.kernel_ofKernel (K := Matrix.of K))
      simpa [RKHS.kernel_apply, B] using this
    rw [h1, h2]
  rw [hAB]
  exact isPosKernel_outer _

/-- Scalar-kernel Schur multiplication of an operator-valued positive kernel is positive. -/
theorem IsPosKernel.smul_scalar [CompleteSpace E] {k : Ω → Ω → ℂ} {K : Ω → Ω → (E →L[ℂ] E)}
    (hk : IsScalarPosKernel k) (hK : IsPosKernel K) :
    IsPosKernel (fun x y ↦ k x y • K x y) := by
  have hk_op := isScalarPosKernel_iff_isPosKernel_mul.mp hk
  have hprod := IsPosKernel.schurTensorProd hk_op hK
  let e : E →ₗᵢ[ℂ] HilbertTensor ℂ ℂ E := (HilbertTensor.lidIsometry ℂ E).symm.toLinearIsometry
  have he : (fun x y : Ω ↦ k x y • K x y) =
      fun x y : Ω ↦ (e.toContinuousLinearMap).adjoint.comp
        ((PaperLib.SchurAgler.schurTensorProd
          (fun a b : Ω ↦ ContinuousLinearMap.mul ℂ ℂ (k a b)) K x y).comp
            e.toContinuousLinearMap) := by
    ext x y u
    simp only [smul_apply, ContinuousLinearMap.comp_apply]
    refine ext_inner_right ℂ fun v ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪k x y • K x y u, v⟫_ℂ =
      ⟪(PaperLib.SchurAgler.schurTensorProd
          (fun a b : Ω ↦ ContinuousLinearMap.mul ℂ ℂ (k a b)) K x y)
        ((HilbertTensor.lidIsometry ℂ E).symm u),
        (HilbertTensor.lidIsometry ℂ E).symm v⟫_ℂ
    simp [ContinuousLinearMap.mul_apply', inner_smul_left]
  rw [he]
  exact hprod.comp_left_right _

/-- Classical scalar Schur product theorem: pointwise product of two scalar positive kernels
is positive. -/
theorem IsScalarPosKernel.mul {k₁ k₂ : Ω → Ω → ℂ} (h₁ : IsScalarPosKernel k₁)
    (h₂ : IsScalarPosKernel k₂) : IsScalarPosKernel (fun x y ↦ k₁ x y * k₂ x y) := by
  rw [isScalarPosKernel_iff_isPosKernel_mul]
  have h := IsPosKernel.smul_scalar h₁ (isScalarPosKernel_iff_isPosKernel_mul.mp h₂)
  have heq : (fun x y : Ω ↦ k₁ x y • ContinuousLinearMap.mul ℂ ℂ (k₂ x y)) =
      (fun x y : Ω ↦ ContinuousLinearMap.mul ℂ ℂ (k₁ x y * k₂ x y) : Ω → Ω → (ℂ →L[ℂ] ℂ)) := by
    funext x y
    ext1
    simp [ContinuousLinearMap.mul_apply']
  exact heq ▸ h

end PositiveKernels

section AdmissibleKernels

variable {Ω E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- An operator-valued kernel `K : Ω → Ω → (E →L[ℂ] E)` is `Ψ`-admissible if `K` is positive
and `(x, y) ↦ (1 - ψ x * star (ψ y)) • K x y` is positive for every `ψ ∈ Ψ`. -/
@[expose] def IsAdmissibleKernel (Ψ : Set (Ω → ℂ)) (K : Ω → Ω → (E →L[ℂ] E)) : Prop :=
  IsPosKernel K ∧ ∀ ψ ∈ Ψ, IsPosKernel (fun x y ↦ (1 - ψ x * star (ψ y)) • K x y)

/-- Definitional formula for `PaperLib.SchurAgler.IsAdmissibleKernel`. -/
theorem isAdmissibleKernel_def (Ψ : Set (Ω → ℂ)) (K : Ω → Ω → (E →L[ℂ] E)) :
    IsAdmissibleKernel Ψ K =
      (IsPosKernel K ∧ ∀ ψ ∈ Ψ, IsPosKernel (fun x y ↦ (1 - ψ x * star (ψ y)) • K x y)) := rfl

/-- Characterization of `PaperLib.SchurAgler.IsAdmissibleKernel`. -/
@[grind =]
theorem isAdmissibleKernel_iff {Ψ : Set (Ω → ℂ)} {K : Ω → Ω → (E →L[ℂ] E)} :
    IsAdmissibleKernel Ψ K ↔
      IsPosKernel K ∧ ∀ ψ ∈ Ψ, IsPosKernel (fun x y ↦ (1 - ψ x * star (ψ y)) • K x y) :=
  Iff.rfl

/-- A scalar kernel `k : Ω → Ω → ℂ` is `Ψ`-admissible if `k` is positive and
`(x, y) ↦ (1 - ψ x * star (ψ y)) * k x y` is positive for every `ψ ∈ Ψ`. -/
@[expose] def IsScalarAdmissibleKernel (Ψ : Set (Ω → ℂ)) (k : Ω → Ω → ℂ) : Prop :=
  IsScalarPosKernel k ∧ ∀ ψ ∈ Ψ, IsScalarPosKernel (fun x y ↦ (1 - ψ x * star (ψ y)) * k x y)

/-- Definitional formula for `PaperLib.SchurAgler.IsScalarAdmissibleKernel`. -/
theorem isScalarAdmissibleKernel_def (Ψ : Set (Ω → ℂ)) (k : Ω → Ω → ℂ) :
    IsScalarAdmissibleKernel Ψ k =
      (IsScalarPosKernel k ∧
        ∀ ψ ∈ Ψ, IsScalarPosKernel (fun x y ↦ (1 - ψ x * star (ψ y)) * k x y)) := rfl

/-- Characterization of `PaperLib.SchurAgler.IsScalarAdmissibleKernel`. -/
@[grind =]
theorem isScalarAdmissibleKernel_iff {Ψ : Set (Ω → ℂ)} {k : Ω → Ω → ℂ} :
    IsScalarAdmissibleKernel Ψ k ↔
      IsScalarPosKernel k ∧
        ∀ ψ ∈ Ψ, IsScalarPosKernel (fun x y ↦ (1 - ψ x * star (ψ y)) * k x y) := Iff.rfl

/-- Bridge between scalar `Ψ`-admissible kernels and `ℂ →L[ℂ] ℂ` admissible kernels. -/
theorem isScalarAdmissibleKernel_iff_isAdmissibleKernel_mul {Ψ : Set (Ω → ℂ)}
    {k : Ω → Ω → ℂ} :
    IsScalarAdmissibleKernel Ψ k ↔
      IsAdmissibleKernel Ψ (fun x y ↦ ContinuousLinearMap.mul ℂ ℂ (k x y)) := by
  simp only [isScalarAdmissibleKernel_iff, isAdmissibleKernel_iff,
    isScalarPosKernel_iff_isPosKernel_mul]
  refine and_congr_right fun _ ↦ forall₂_congr fun ψ _ ↦ ?_
  have heq : (fun x y : Ω ↦ (1 - ψ x * star (ψ y)) • ContinuousLinearMap.mul ℂ ℂ (k x y)) =
      (fun x y : Ω ↦ ContinuousLinearMap.mul ℂ ℂ ((1 - ψ x * star (ψ y)) * k x y) :
        Ω → Ω → (ℂ →L[ℂ] ℂ)) := by
    funext x y
    ext1
    simp [ContinuousLinearMap.mul_apply']
  rw [heq]

/-- Zero kernel is `Ψ`-admissible. -/
theorem isAdmissibleKernel_zero (Ψ : Set (Ω → ℂ)) :
    IsAdmissibleKernel Ψ (fun (_ _ : Ω) ↦ (0 : E →L[ℂ] E)) :=
  ⟨isPosKernel_zero, fun _ _ ↦ by simpa only [smul_zero] using isPosKernel_zero⟩

/-- Sum of `Ψ`-admissible kernels is `Ψ`-admissible. -/
theorem IsAdmissibleKernel.add {Ψ : Set (Ω → ℂ)} {K₁ K₂ : Ω → Ω → (E →L[ℂ] E)}
    (h₁ : IsAdmissibleKernel Ψ K₁) (h₂ : IsAdmissibleKernel Ψ K₂) :
    IsAdmissibleKernel Ψ (fun x y ↦ K₁ x y + K₂ x y) :=
  ⟨h₁.1.add h₂.1, fun ψ hψ ↦ by
    simpa only [smul_add] using (h₁.2 ψ hψ).add (h₂.2 ψ hψ)⟩

/-- Nonnegative real scalar multiple of a `Ψ`-admissible kernel is `Ψ`-admissible. -/
theorem IsAdmissibleKernel.smul_real {Ψ : Set (Ω → ℂ)} {c : ℝ} (hc : 0 ≤ c)
    {K : Ω → Ω → (E →L[ℂ] E)} (hK : IsAdmissibleKernel Ψ K) :
    IsAdmissibleKernel Ψ (fun x y ↦ (c : ℂ) • K x y) := by
  refine ⟨hK.1.smul_real hc, fun ψ hψ ↦ ?_⟩
  have heq : (fun x y ↦ (1 - ψ x * star (ψ y)) • ((c : ℂ) • K x y)) =
      fun x y ↦ (c : ℂ) • ((1 - ψ x * star (ψ y)) • K x y) := by
    ext x y; rw [smul_comm]
  rw [heq]
  exact (hK.2 ψ hψ).smul_real hc

/-- Constant conjugation `x, y ↦ A ∘L K(x, y) ∘L A†` preserves `Ψ`-admissibility. -/
theorem IsAdmissibleKernel.comp_const_right_adjoint {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [CompleteSpace E] {Ψ : Set (Ω → ℂ)}
    {K : Ω → Ω → (E →L[ℂ] E)} (hK : IsAdmissibleKernel Ψ K) (A : E →L[ℂ] F) :
    IsAdmissibleKernel Ψ (fun x y ↦ A.comp ((K x y).comp A.adjoint)) := by
  refine ⟨hK.1.comp_right_adjoint (fun _ ↦ A), fun ψ hψ ↦ ?_⟩
  have h := (hK.2 ψ hψ).comp_right_adjoint (fun _ : Ω ↦ A)
  simpa only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp] using h

/-- Constant congruence `x, y ↦ A† ∘L K(x, y) ∘L A` preserves `Ψ`-admissibility. -/
theorem IsAdmissibleKernel.comp_const_left_right {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [CompleteSpace E] {Ψ : Set (Ω → ℂ)}
    {K : Ω → Ω → (E →L[ℂ] E)} (hK : IsAdmissibleKernel Ψ K) (A : F →L[ℂ] E) :
    IsAdmissibleKernel Ψ (fun x y ↦ A.adjoint.comp ((K x y).comp A)) := by
  simpa only [ContinuousLinearMap.adjoint_adjoint] using
    hK.comp_const_right_adjoint A.adjoint

/-- Extending a restricted admissible kernel by zero preserves `Ψ`-admissibility. -/
theorem IsAdmissibleKernel.zeroExtend {X : Set Ω} {Ψ : Set (Ω → ℂ)}
    {K : X → X → (E →L[ℂ] E)}
    (hK : IsAdmissibleKernel ((fun ψ (x : X) ↦ ψ x.1) '' Ψ) K) :
    IsAdmissibleKernel Ψ (zeroExtendKernel X K) := by
  classical
  refine ⟨hK.1.zeroExtend, fun ψ hψ ↦ ?_⟩
  have hmem : (fun x : X ↦ ψ x.1) ∈ (fun φ (x : X) ↦ φ x.1) '' Ψ := ⟨ψ, hψ, rfl⟩
  have hpos := (hK.2 _ hmem).zeroExtend
  have heq : (fun x y : Ω ↦ (1 - ψ x * star (ψ y)) • zeroExtendKernel X K x y) =
      zeroExtendKernel X (fun x y ↦ (1 - ψ x.1 * star (ψ y.1)) • K x y) := by
    ext x y
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;> simp [hx, hy]
  rw [heq]
  exact hpos

/-- Scalar-times-identity admissibility (`\label{lem:sa-product}(i)`): if `k` is a scalar
`Ψ`-admissible kernel and `E` is a Hilbert space, then `(x, y) ↦ k x y • id` belongs to
`K_Ψ(E)`. -/
theorem IsScalarAdmissibleKernel.smul_id [CompleteSpace E] {Ψ : Set (Ω → ℂ)}
    {k : Ω → Ω → ℂ} (hk : IsScalarAdmissibleKernel Ψ k) :
    IsAdmissibleKernel Ψ (fun x y ↦ k x y • ContinuousLinearMap.id ℂ E) := by
  refine ⟨IsPosKernel.smul_scalar hk.1 isPosKernel_const_id, fun ψ hψ ↦ ?_⟩
  have hpos := IsPosKernel.smul_scalar (hk.2 ψ hψ) (isPosKernel_const_id (Ω := Ω) (E := E))
  simpa only [smul_smul] using hpos

/-- Every Dirac kernel `diracKernel x₀` is scalar `Ψ`-admissible for a test-function family
`Ψ`. -/
theorem isScalarAdmissibleKernel_dirac {Ψ : Set (Ω → ℂ)} (hΨ : IsTestFunctionFamily Ψ)
    (x₀ : Ω) : IsScalarAdmissibleKernel Ψ (diracKernel x₀) := by
  refine ⟨isScalarPosKernel_dirac x₀, fun ψ hψ ↦ ?_⟩
  have hlt := hΨ.norm_lt_one hψ x₀
  have hpos : 0 ≤ 1 - ‖ψ x₀‖ ^ 2 := by nlinarith [norm_nonneg (ψ x₀)]
  have heq : (fun x y ↦ (1 - ψ x * star (ψ y)) * diracKernel x₀ x y) =
      fun x y ↦ ((1 - ‖ψ x₀‖ ^ 2 : ℝ) : ℂ) * diracKernel x₀ x y := by
    classical
    ext x y
    by_cases hx : x = x₀ <;> by_cases hy : y = x₀
    · subst hx hy
      rw [diracKernel_self, mul_one, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      push_cast; ring
    · simp [hx, hy]
    · simp [hx, hy]
    · simp [hx, hy]
  rw [heq]
  exact (isScalarPosKernel_dirac x₀).smul_real hpos

end AdmissibleKernels

section SchurAglerAndMultipliers

variable {Ω U V W Y H : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An operator-valued function `f : Ω → (U →L[ℂ] Y)` belongs to the `Ψ`-Schur--Agler class
`SA_Ψ(U, Y)` if `(id_Y - f x ∘L (f y)†) ⊘ K` is a positive kernel for every `Ψ`-admissible
`B(Y)`-valued kernel `K`. -/
@[expose] def IsSchurAgler (Ψ : Set (Ω → ℂ)) (f : Ω → (U →L[ℂ] Y)) : Prop :=
  ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
    IsPosKernel
      (schurTensorProd (fun x y ↦ ContinuousLinearMap.id ℂ Y - (f x).comp (f y).adjoint) K)

/-- Definitional formula for `PaperLib.SchurAgler.IsSchurAgler`. -/
theorem isSchurAgler_def (Ψ : Set (Ω → ℂ)) (f : Ω → (U →L[ℂ] Y)) :
    IsSchurAgler Ψ f = ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel
        (schurTensorProd (fun x y ↦ ContinuousLinearMap.id ℂ Y - (f x).comp (f y).adjoint) K) :=
  rfl

/-- Characterization of `PaperLib.SchurAgler.IsSchurAgler`. -/
@[grind =]
theorem isSchurAgler_iff {Ψ : Set (Ω → ℂ)} {f : Ω → (U →L[ℂ] Y)} :
    IsSchurAgler Ψ f ↔ ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel
        (schurTensorProd (fun x y ↦ ContinuousLinearMap.id ℂ Y - (f x).comp (f y).adjoint) K) :=
  Iff.rfl

/-- An operator-valued function `f : Ω → (U →L[ℂ] Y)` belongs to `H^∞_Ψ(U, Y)` if there exists
`M ≥ 0` such that `(M^2 • id_Y - f x ∘L (f y)†) ⊘ K` is positive for every `Ψ`-admissible
`B(Y)`-valued kernel `K`. -/
@[expose] def IsInPsiMultiplier (Ψ : Set (Ω → ℂ)) (f : Ω → (U →L[ℂ] Y)) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
    IsPosKernel
      (schurTensorProd
        (fun x y ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - (f x).comp (f y).adjoint) K)

/-- Definitional formula for `PaperLib.SchurAgler.IsInPsiMultiplier`. -/
theorem isInPsiMultiplier_def (Ψ : Set (Ω → ℂ)) (f : Ω → (U →L[ℂ] Y)) :
    IsInPsiMultiplier Ψ f = ∃ M : ℝ, 0 ≤ M ∧ ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel
        (schurTensorProd
          (fun x y ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - (f x).comp (f y).adjoint) K) :=
  rfl

/-- Characterization of `PaperLib.SchurAgler.IsInPsiMultiplier`. -/
@[grind =]
theorem isInPsiMultiplier_iff {Ψ : Set (Ω → ℂ)} {f : Ω → (U →L[ℂ] Y)} :
    IsInPsiMultiplier Ψ f ↔ ∃ M : ℝ, 0 ≤ M ∧ ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel
        (schurTensorProd
          (fun x y ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - (f x).comp (f y).adjoint) K) :=
  Iff.rfl

/-- The `H^∞_Ψ` norm of `f : Ω → (U →L[ℂ] Y)`, defined as the infimum of admissible bounds
`M ≥ 0`. (Returns `0` when the admissible set is empty.) -/
@[expose] noncomputable def psiNorm (Ψ : Set (Ω → ℂ)) (f : Ω → (U →L[ℂ] Y)) : ℝ :=
  sInf {M : ℝ | 0 ≤ M ∧ ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
    IsPosKernel
      (schurTensorProd
        (fun x y ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - (f x).comp (f y).adjoint) K)}

/-- Definitional formula for `PaperLib.SchurAgler.psiNorm`. -/
theorem psiNorm_def (Ψ : Set (Ω → ℂ)) (f : Ω → (U →L[ℂ] Y)) :
    psiNorm Ψ f =
      sInf {M : ℝ | 0 ≤ M ∧ ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
        IsPosKernel
          (schurTensorProd
            (fun x y ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - (f x).comp (f y).adjoint) K)} :=
  rfl

private lemma isInPsiMultiplier_bound_iff_smul (Ψ : Set (Ω → ℂ)) (f : Ω → (U →L[ℂ] Y))
    {M : ℝ} (hM : 0 < M) :
    (∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd
        (fun x y ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - (f x).comp (f y).adjoint) K)) ↔
    IsSchurAgler Ψ (fun x ↦ ((M⁻¹ : ℝ) : ℂ) • f x) := by
  have hM2 : (0 : ℝ) < M ^ 2 := sq_pos_of_pos hM
  have hMinv2 : (0 : ℝ) < (M ^ 2)⁻¹ := inv_pos.mpr hM2
  have hid (x y : Ω) : ContinuousLinearMap.id ℂ Y -
      (((M⁻¹ : ℝ) : ℂ) • f x).comp (((M⁻¹ : ℝ) : ℂ) • f y).adjoint =
      (((M ^ 2)⁻¹ : ℝ) : ℂ) •
        ((M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - (f x).comp (f y).adjoint) := by
    rw [map_smulₛₗ ContinuousLinearMap.adjoint, Complex.conj_ofReal,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
      ← Complex.ofReal_mul, ← mul_inv, ← sq, smul_sub, smul_smul, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hM2.ne', Complex.ofReal_one, one_smul]
  have hid2 (x y : Ω) : (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - (f x).comp (f y).adjoint =
      ((M ^ 2 : ℝ) : ℂ) • (ContinuousLinearMap.id ℂ Y -
        (((M⁻¹ : ℝ) : ℂ) • f x).comp (((M⁻¹ : ℝ) : ℂ) • f y).adjoint) := by
    rw [hid, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hM2.ne', Complex.ofReal_one, one_smul]
  refine ⟨fun h K hK ↦ ?_, fun h K hK ↦ ?_⟩
  · have hpos := (h K hK).smul_real hMinv2.le
    have heq : schurTensorProd (fun x y ↦ ContinuousLinearMap.id ℂ Y -
        (((M⁻¹ : ℝ) : ℂ) • f x).comp (((M⁻¹ : ℝ) : ℂ) • f y).adjoint) K =
        fun x y ↦ (((M ^ 2)⁻¹ : ℝ) : ℂ) • schurTensorProd
          (fun a b ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y -
            (f a).comp (f b).adjoint) K x y := by
      ext x y
      rw [← schurTensorProd_smul_left]
      congr 2; funext a b; exact hid a b
    exact heq ▸ hpos
  · have hpos := (h K hK).smul_real hM2.le
    have heq : schurTensorProd
        (fun x y ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - (f x).comp (f y).adjoint) K =
        fun x y ↦ ((M ^ 2 : ℝ) : ℂ) • schurTensorProd (fun a b ↦ ContinuousLinearMap.id ℂ Y -
          (((M⁻¹ : ℝ) : ℂ) • f a).comp (((M⁻¹ : ℝ) : ℂ) • f b).adjoint) K x y := by
      ext x y
      rw [← schurTensorProd_smul_left]
      congr 2; funext a b; exact hid2 a b
    exact heq ▸ hpos

omit [CompleteSpace H] in
/-- Product closure (`\label{lem:sa-product}(ii)`): pointwise composition of two families
satisfying the Schur--Agler inequality against all `H`-valued admissible kernels. -/
theorem isPosKernel_schurTensorProd_comp {Ψ : Set (Ω → ℂ)} {f : Ω → (V →L[ℂ] W)}
    {g : Ω → (U →L[ℂ] V)}
    (hf : ∀ K : Ω → Ω → (H →L[ℂ] H), IsAdmissibleKernel Ψ K → IsPosKernel
      (schurTensorProd (fun x y ↦ ContinuousLinearMap.id ℂ W - (f x).comp (f y).adjoint) K))
    (hg : ∀ K : Ω → Ω → (H →L[ℂ] H), IsAdmissibleKernel Ψ K → IsPosKernel
      (schurTensorProd (fun x y ↦ ContinuousLinearMap.id ℂ V - (g x).comp (g y).adjoint) K))
    {K : Ω → Ω → (H →L[ℂ] H)} (hK : IsAdmissibleKernel Ψ K) :
    IsPosKernel (schurTensorProd (fun x y ↦ ContinuousLinearMap.id ℂ W -
      ((f x).comp (g x)).comp ((f y).comp (g y)).adjoint) K) := by
  let F : Ω → (HilbertTensor ℂ V H →L[ℂ] HilbertTensor ℂ W H) :=
    fun x ↦ HilbertTensor.mapL (f x) (ContinuousLinearMap.id ℂ H)
  have hident : schurTensorProd (fun x y ↦ ContinuousLinearMap.id ℂ W -
      ((f x).comp (g x)).comp ((f y).comp (g y)).adjoint) K =
      fun x y ↦ schurTensorProd (fun a b ↦ ContinuousLinearMap.id ℂ W - (f a).comp (f b).adjoint)
        K x y + (F x).comp ((schurTensorProd
          (fun a b ↦ ContinuousLinearMap.id ℂ V - (g a).comp (g b).adjoint) K x y).comp
            (F y).adjoint) := by
    ext x y
    rw [schurTensorProd_def, schurTensorProd_def, schurTensorProd_def]
    have hF : (F x).comp ((HilbertTensor.mapL (ContinuousLinearMap.id ℂ V -
        (g x).comp (g y).adjoint) (K x y)).comp (F y).adjoint) =
        HilbertTensor.mapL
          ((f x).comp ((ContinuousLinearMap.id ℂ V - (g x).comp (g y).adjoint).comp
            (f y).adjoint)) (K x y) := by
      dsimp only [F]
      rw [HilbertTensor.adjoint_mapL_id_right, ← HilbertTensor.mapL_comp,
        ContinuousLinearMap.comp_id, ← HilbertTensor.mapL_comp, ContinuousLinearMap.id_comp]
    rw [hF, ← HilbertTensor.mapL_add_left]
    congr 1
    simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_assoc]
    abel_nf
  rw [hident]
  exact (hf K hK).add ((hg K hK).comp_right_adjoint F)

/-- Endomorphism composition closure of the Schur--Agler class `SA_Ψ`. -/
theorem IsSchurAgler.comp {Ψ : Set (Ω → ℂ)} {f : Ω → (V →L[ℂ] Y)} {g : Ω → (U →L[ℂ] V)}
    (hf : IsSchurAgler Ψ f) (hg : ∀ K : Ω → Ω → (Y →L[ℂ] Y), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd (fun x y ↦ ContinuousLinearMap.id ℂ V -
        (g x).comp (g y).adjoint) K)) :
    IsSchurAgler Ψ (fun x ↦ (f x).comp (g x)) :=
  fun _ hK ↦ isPosKernel_schurTensorProd_comp hf hg hK

/-- Composition closure `SA_Ψ(Y, ℂ) × SA_Ψ(U, Y) → SA_Ψ(U, ℂ)`. -/
theorem IsSchurAgler.comp_complex {Ψ : Set (Ω → ℂ)} {f : Ω → (Y →L[ℂ] ℂ)} {g : Ω → (U →L[ℂ] Y)}
    (hf : IsSchurAgler Ψ f) (hg : IsSchurAgler Ψ g) :
    IsSchurAgler Ψ (fun x ↦ (f x).comp (g x)) := by
  intro K hK
  refine isPosKernel_schurTensorProd_comp hf (fun K' hK' ↦ ?_) hK
  rcases subsingleton_or_nontrivial Y with hY | _
  · have hzero : schurTensorProd (fun x y ↦ ContinuousLinearMap.id ℂ Y -
        (g x).comp (g y).adjoint) K' = fun _ _ ↦ 0 := by
      ext x y
      rw [schurTensorProd_def, Subsingleton.elim
        (ContinuousLinearMap.id ℂ Y - (g x).comp (g y).adjoint) 0, HilbertTensor.mapL_zero_left]
    rw [hzero]
    exact isPosKernel_zero
  · obtain ⟨y₀, hy₀⟩ := exists_ne (0 : Y)
    let e : Y := ‖y₀‖⁻¹ • y₀
    have he : ‖e‖ = 1 := norm_smul_inv_norm hy₀
    have hK'_sc : IsScalarAdmissibleKernel Ψ (fun x y ↦ K' x y 1) := by
      rw [isScalarAdmissibleKernel_iff_isAdmissibleKernel_mul]
      have heq : (fun x y : Ω ↦ ContinuousLinearMap.mul ℂ ℂ (K' x y 1)) = K' := by
        funext x y; ext1
        simp [ContinuousLinearMap.mul_apply']
      rw [heq]; exact hK'
    have hKY : IsAdmissibleKernel Ψ (fun x y ↦ K' x y 1 • ContinuousLinearMap.id ℂ Y) :=
      hK'_sc.smul_id
    have hpos := hg _ hKY
    let P : Y →L[ℂ] ℂ := innerSL ℂ e
    let S : HilbertTensor ℂ Y Y →L[ℂ] HilbertTensor ℂ Y ℂ :=
      HilbertTensor.mapL (ContinuousLinearMap.id ℂ Y) P
    have hPK : ∀ x y : Ω, P.comp ((K' x y 1 • ContinuousLinearMap.id ℂ Y).comp P.adjoint) =
        K' x y := by
      intro x y
      refine ContinuousLinearMap.ext fun c ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply]
      have hPadj : P.adjoint c = c • e := by
        refine ext_inner_right ℂ fun v ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left, inner_smul_left]
        simpa [P, innerSL_apply_apply, RCLike.inner_apply'] using
          mul_comm ⟪e, v⟫_ℂ (starRingEnd ℂ c)
      rw [hPadj, map_smul, map_smul]
      change K' x y 1 • (c • innerSL ℂ e e) = K' x y c
      rw [innerSL_apply_apply, inner_self_eq_norm_sq_to_K, he]
      have hKc : K' x y c = c • K' x y 1 := by simpa using map_smul (K' x y) c 1
      rw [hKc, smul_eq_mul]
      simp [smul_eq_mul, mul_comm]
    have heq : schurTensorProd (fun x y ↦ ContinuousLinearMap.id ℂ Y -
          (g x).comp (g y).adjoint) K' =
        fun x y ↦ S.comp ((schurTensorProd
          (fun a b ↦ ContinuousLinearMap.id ℂ Y - (g a).comp (g b).adjoint)
            (fun a b ↦ K' a b 1 • ContinuousLinearMap.id ℂ Y) x y).comp S.adjoint) := by
      ext x y
      dsimp only [S]
      rw [HilbertTensor.adjoint_mapL_id_left, schurTensorProd_def, schurTensorProd_def,
        ← HilbertTensor.mapL_comp, ← HilbertTensor.mapL_comp, ContinuousLinearMap.comp_id,
        ContinuousLinearMap.id_comp, hPK x y]
    rw [heq]
    exact hpos.comp_right_adjoint (fun _ ↦ S)

/-- Constant identity function belongs to `SA_Ψ(Y, Y)`. -/
theorem isSchurAgler_const_id (Ψ : Set (Ω → ℂ)) :
    IsSchurAgler Ψ (fun _ : Ω ↦ ContinuousLinearMap.id ℂ Y) := by
  intro K _
  have heq : schurTensorProd (fun (_ _ : Ω) ↦ ContinuousLinearMap.id ℂ Y -
      (ContinuousLinearMap.id ℂ Y).comp (ContinuousLinearMap.id ℂ Y).adjoint) K =
      fun _ _ ↦ 0 := by
    ext x y
    rw [schurTensorProd_def, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_comp, sub_self,
      HilbertTensor.mapL_zero_left]
  rw [heq]
  exact isPosKernel_zero

/-- Every element of `SA_Ψ(U, Y)` belongs to `H^∞_Ψ(U, Y)`. -/
theorem IsSchurAgler.isInPsiMultiplier {Ψ : Set (Ω → ℂ)} {f : Ω → (U →L[ℂ] Y)}
    (hf : IsSchurAgler Ψ f) : IsInPsiMultiplier Ψ f :=
  ⟨1, zero_le_one, by simpa [isSchurAgler_iff] using hf⟩

/-- The zero function belongs to `H^∞_Ψ(U, Y)`. -/
theorem isInPsiMultiplier_zero (Ψ : Set (Ω → ℂ)) :
    IsInPsiMultiplier Ψ (fun _ : Ω ↦ (0 : U →L[ℂ] Y)) := by
  refine ⟨0, le_rfl, fun K _ ↦ ?_⟩
  have heq : schurTensorProd (fun (_ _ : Ω) ↦ ((0 : ℝ) ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y -
      ((0 : U →L[ℂ] Y)).comp (0 : U →L[ℂ] Y).adjoint) K = fun _ _ ↦ 0 := by
    funext x y; simp [schurTensorProd_def]
  rw [heq]
  exact isPosKernel_zero

/-- The constant identity function belongs to `H^∞_Ψ(Y, Y)`. -/
theorem isInPsiMultiplier_const_id (Ψ : Set (Ω → ℂ)) :
    IsInPsiMultiplier Ψ (fun _ : Ω ↦ ContinuousLinearMap.id ℂ Y) :=
  (isSchurAgler_const_id Ψ).isInPsiMultiplier

end SchurAglerAndMultipliers

section ScalarSchurAgler

variable {Ω : Type*}

/-- A scalar function `φ : Ω → ℂ` belongs to the scalar `Ψ`-Schur--Agler class `SA_Ψ(ℂ)` if
`(1 - φ x * star (φ y)) * k x y` is a positive kernel for every `k ∈ K_Ψ(ℂ)`. -/
@[expose] def IsScalarSchurAgler (Ψ : Set (Ω → ℂ)) (φ : Ω → ℂ) : Prop :=
  ∀ (k : Ω → Ω → ℂ), IsScalarAdmissibleKernel Ψ k →
    IsScalarPosKernel (fun x y ↦ (1 - φ x * star (φ y)) * k x y)

/-- Definitional formula for `PaperLib.SchurAgler.IsScalarSchurAgler`. -/
theorem isScalarSchurAgler_def (Ψ : Set (Ω → ℂ)) (φ : Ω → ℂ) :
    IsScalarSchurAgler Ψ φ = ∀ (k : Ω → Ω → ℂ), IsScalarAdmissibleKernel Ψ k →
      IsScalarPosKernel (fun x y ↦ (1 - φ x * star (φ y)) * k x y) := rfl

/-- Characterization of `PaperLib.SchurAgler.IsScalarSchurAgler`. -/
@[grind =]
theorem isScalarSchurAgler_iff {Ψ : Set (Ω → ℂ)} {φ : Ω → ℂ} :
    IsScalarSchurAgler Ψ φ ↔ ∀ (k : Ω → Ω → ℂ), IsScalarAdmissibleKernel Ψ k →
      IsScalarPosKernel (fun x y ↦ (1 - φ x * star (φ y)) * k x y) := Iff.rfl

/-- A scalar function `φ : Ω → ℂ` belongs to `H^∞_Ψ(ℂ)` if there exists `M ≥ 0` such that
`(M ^ 2 - φ x * star (φ y)) * k x y` is a positive kernel for every `k ∈ K_Ψ(ℂ)`. -/
@[expose] def IsInScalarPsiMultiplier (Ψ : Set (Ω → ℂ)) (φ : Ω → ℂ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ (k : Ω → Ω → ℂ), IsScalarAdmissibleKernel Ψ k →
    IsScalarPosKernel (fun x y ↦ ((M ^ 2 : ℂ) - φ x * star (φ y)) * k x y)

/-- Definitional formula for `PaperLib.SchurAgler.IsInScalarPsiMultiplier`. -/
theorem isInScalarPsiMultiplier_def (Ψ : Set (Ω → ℂ)) (φ : Ω → ℂ) :
    IsInScalarPsiMultiplier Ψ φ = ∃ M : ℝ, 0 ≤ M ∧ ∀ (k : Ω → Ω → ℂ),
      IsScalarAdmissibleKernel Ψ k →
        IsScalarPosKernel (fun x y ↦ ((M ^ 2 : ℂ) - φ x * star (φ y)) * k x y) := rfl

/-- Characterization of `PaperLib.SchurAgler.IsInScalarPsiMultiplier`. -/
@[grind =]
theorem isInScalarPsiMultiplier_iff {Ψ : Set (Ω → ℂ)} {φ : Ω → ℂ} :
    IsInScalarPsiMultiplier Ψ φ ↔ ∃ M : ℝ, 0 ≤ M ∧ ∀ (k : Ω → Ω → ℂ),
      IsScalarAdmissibleKernel Ψ k →
        IsScalarPosKernel (fun x y ↦ ((M ^ 2 : ℂ) - φ x * star (φ y)) * k x y) := Iff.rfl

/-- The scalar `H^∞_Ψ(ℂ)` norm of `φ : Ω → ℂ`. -/
@[expose] noncomputable def scalarPsiNorm (Ψ : Set (Ω → ℂ)) (φ : Ω → ℂ) : ℝ :=
  sInf {M : ℝ | 0 ≤ M ∧ ∀ (k : Ω → Ω → ℂ), IsScalarAdmissibleKernel Ψ k →
    IsScalarPosKernel (fun x y ↦ ((M ^ 2 : ℂ) - φ x * star (φ y)) * k x y)}

/-- Definitional formula for `PaperLib.SchurAgler.scalarPsiNorm`. -/
theorem scalarPsiNorm_def (Ψ : Set (Ω → ℂ)) (φ : Ω → ℂ) :
    scalarPsiNorm Ψ φ = sInf {M : ℝ | 0 ≤ M ∧ ∀ (k : Ω → Ω → ℂ), IsScalarAdmissibleKernel Ψ k →
      IsScalarPosKernel (fun x y ↦ ((M ^ 2 : ℂ) - φ x * star (φ y)) * k x y)} := rfl

private lemma mul_adjoint (c : ℂ) :
    (ContinuousLinearMap.mul ℂ ℂ c).adjoint = ContinuousLinearMap.mul ℂ ℂ (star c) := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp [ContinuousLinearMap.mul_apply']
  ring

/-- Bridge between positivity of `schurTensorProd` on `ℂ →L[ℂ] ℂ` and scalar kernel positivity
of the pointwise product. -/
theorem isPosKernel_schurTensorProd_mul_iff {J k : Ω → Ω → ℂ} :
    IsPosKernel (schurTensorProd (fun x y ↦ ContinuousLinearMap.mul ℂ ℂ (J x y))
      (fun x y ↦ ContinuousLinearMap.mul ℂ ℂ (k x y))) ↔
    IsScalarPosKernel (fun x y ↦ J x y * k x y) := by
  let e : ℂ → HilbertTensor ℂ ℂ ℂ := fun z ↦ (HilbertTensor.lidIsometry ℂ ℂ).symm z
  have he (x y : Ω) (a b : ℂ) :
      ⟪e a, schurTensorProd (fun u v ↦ ContinuousLinearMap.mul ℂ ℂ (J u v))
        (fun u v ↦ ContinuousLinearMap.mul ℂ ℂ (k u v)) x y (e b)⟫_ℂ =
        star a * b * (J x y * k x y) := by
    have ha : e a = a • HilbertTensor.tmul ℂ (1 : ℂ) (1 : ℂ) := by
      dsimp only [e]
      rw [HilbertTensor.lidIsometry_symm_apply]
      simpa only [smul_eq_mul, mul_one] using HilbertTensor.tmul_smul a (1 : ℂ) (1 : ℂ)
    have hb : e b = b • HilbertTensor.tmul ℂ (1 : ℂ) (1 : ℂ) := by
      dsimp only [e]
      rw [HilbertTensor.lidIsometry_symm_apply]
      simpa only [smul_eq_mul, mul_one] using HilbertTensor.tmul_smul b (1 : ℂ) (1 : ℂ)
    rw [ha, hb, map_smul, schurTensorProd_tmul, inner_smul_left, inner_smul_right,
      HilbertTensor.inner_tmul, ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_apply',
      mul_one, mul_one, RCLike.inner_apply', RCLike.inner_apply', RCLike.star_def]
    simp only [map_one]
    ring
  refine ⟨fun h n x c ↦ ?_, fun h n x w ↦ ?_⟩
  · have hw := h n x (fun i ↦ e (c i))
    have heq : (∑ i : Fin n, ∑ j : Fin n,
        ⟪e (c i), schurTensorProd (fun u v ↦ ContinuousLinearMap.mul ℂ ℂ (J u v))
          (fun u v ↦ ContinuousLinearMap.mul ℂ ℂ (k u v)) (x i) (x j) (e (c j))⟫_ℂ) =
        ∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * (J (x i) (x j) * k (x i) (x j)) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        he (x i) (x j) (c i) (c j)
    exact heq ▸ hw
  · let c : Fin n → ℂ := fun i ↦ HilbertTensor.lidIsometry ℂ ℂ (w i)
    have hwc : ∀ i : Fin n, w i = e (c i) := fun i ↦
      ((HilbertTensor.lidIsometry ℂ ℂ).symm_apply_apply (w i)).symm
    have heq : (∑ i : Fin n, ∑ j : Fin n,
        ⟪w i, schurTensorProd (fun u v ↦ ContinuousLinearMap.mul ℂ ℂ (J u v))
          (fun u v ↦ ContinuousLinearMap.mul ℂ ℂ (k u v)) (x i) (x j) (w j)⟫_ℂ) =
        ∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * (J (x i) (x j) * k (x i) (x j)) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hwc i, hwc j, he]
    exact heq ▸ h n x c

private lemma clm_mul_kernel_eq (g : Ω → ℂ) (c : ℂ) (x y : Ω) :
    c • ContinuousLinearMap.id ℂ ℂ -
      (ContinuousLinearMap.mul ℂ ℂ (g x)).comp (ContinuousLinearMap.mul ℂ ℂ (g y)).adjoint =
      ContinuousLinearMap.mul ℂ ℂ (c - g x * star (g y)) := by
  ext1
  simp [ContinuousLinearMap.mul_apply', mul_adjoint]

private lemma scalar_kernel_pos_iff {Ψ : Set (Ω → ℂ)} {φ : Ω → ℂ} (c : ℂ) :
    (∀ (k : Ω → Ω → ℂ), IsScalarAdmissibleKernel Ψ k →
      IsScalarPosKernel (fun x y ↦ (c - φ x * star (φ y)) * k x y)) ↔
    (∀ (K : Ω → Ω → (ℂ →L[ℂ] ℂ)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd (fun x y ↦ c • ContinuousLinearMap.id ℂ ℂ -
        (ContinuousLinearMap.mul ℂ ℂ (φ x)).comp
          (ContinuousLinearMap.mul ℂ ℂ (φ y)).adjoint) K)) := by
  refine ⟨fun h K hK ↦ ?_, fun h k hk ↦ ?_⟩
  · have hKeq : K = fun x y ↦ ContinuousLinearMap.mul ℂ ℂ (K x y 1) := by
      funext x y; ext1; simp [ContinuousLinearMap.mul_apply']
    have hk : IsScalarAdmissibleKernel Ψ (fun x y ↦ K x y 1) := by
      rw [isScalarAdmissibleKernel_iff_isAdmissibleKernel_mul, ← hKeq]; exact hK
    have heq1 : schurTensorProd (fun x y ↦ c • ContinuousLinearMap.id ℂ ℂ -
        (ContinuousLinearMap.mul ℂ ℂ (φ x)).comp (ContinuousLinearMap.mul ℂ ℂ (φ y)).adjoint) K =
        schurTensorProd (fun x y ↦ ContinuousLinearMap.mul ℂ ℂ (c - φ x * star (φ y)))
          (fun x y ↦ ContinuousLinearMap.mul ℂ ℂ (K x y 1)) := by
      funext x y
      rw [schurTensorProd_def, schurTensorProd_def, clm_mul_kernel_eq φ c x y]
      exact congrArg (HilbertTensor.mapL _) (congrFun (congrFun hKeq x) y)
    rw [heq1, isPosKernel_schurTensorProd_mul_iff]
    exact h _ hk
  · have hpos := h _ (isScalarAdmissibleKernel_iff_isAdmissibleKernel_mul.mp hk)
    rw [← isPosKernel_schurTensorProd_mul_iff]
    have heq1 : schurTensorProd
        (fun x y ↦ ContinuousLinearMap.mul ℂ ℂ (c - φ x * star (φ y)))
        (fun x y ↦ ContinuousLinearMap.mul ℂ ℂ (k x y)) =
        schurTensorProd (fun x y ↦ c • ContinuousLinearMap.id ℂ ℂ -
          (ContinuousLinearMap.mul ℂ ℂ (φ x)).comp (ContinuousLinearMap.mul ℂ ℂ (φ y)).adjoint)
          (fun x y ↦ ContinuousLinearMap.mul ℂ ℂ (k x y)) := by
      funext x y
      rw [schurTensorProd_def, schurTensorProd_def, clm_mul_kernel_eq φ c x y]
    exact heq1 ▸ hpos

/-- Scalar `Ψ`-Schur--Agler membership is equivalent to operator `Ψ`-Schur--Agler membership
for `x ↦ ContinuousLinearMap.mul ℂ ℂ (φ x)`. -/
theorem isScalarSchurAgler_iff_isSchurAgler_mul {Ψ : Set (Ω → ℂ)} {φ : Ω → ℂ} :
    IsScalarSchurAgler Ψ φ ↔ IsSchurAgler Ψ (fun x ↦ ContinuousLinearMap.mul ℂ ℂ (φ x)) := by
  simpa [isScalarSchurAgler_iff, isSchurAgler_iff] using
    scalar_kernel_pos_iff (Ψ := Ψ) (φ := φ) 1

/-- Scalar `H^∞_Ψ(ℂ)` membership is equivalent to `IsInPsiMultiplier` for
`x ↦ ContinuousLinearMap.mul ℂ ℂ (φ x)`. -/
theorem isInScalarPsiMultiplier_iff_isInPsiMultiplier_mul {Ψ : Set (Ω → ℂ)} {φ : Ω → ℂ} :
    IsInScalarPsiMultiplier Ψ φ ↔
      IsInPsiMultiplier Ψ (fun x ↦ ContinuousLinearMap.mul ℂ ℂ (φ x)) := by
  simp only [isInScalarPsiMultiplier_iff, isInPsiMultiplier_iff]
  exact exists_congr fun M ↦ and_congr_right fun _ ↦
    scalar_kernel_pos_iff (Ψ := Ψ) (φ := φ) (M ^ 2 : ℂ)

/-- Equality of scalar and operator `H^∞_Ψ` norms under `φ ↦ mul ℂ ℂ (φ ·)`. -/
theorem scalarPsiNorm_eq_psiNorm_mul (Ψ : Set (Ω → ℂ)) (φ : Ω → ℂ) :
    scalarPsiNorm Ψ φ = psiNorm Ψ (fun x ↦ ContinuousLinearMap.mul ℂ ℂ (φ x)) := by
  rw [scalarPsiNorm_def, psiNorm_def]
  congr 1; ext M
  exact and_congr_right fun _ ↦ scalar_kernel_pos_iff (Ψ := Ψ) (φ := φ) (M ^ 2 : ℂ)

/-- Product closure of the scalar Schur--Agler class `SA_Ψ(ℂ)`. -/
theorem IsScalarSchurAgler.mul {Ψ : Set (Ω → ℂ)} {f g : Ω → ℂ}
    (hf : IsScalarSchurAgler Ψ f) (hg : IsScalarSchurAgler Ψ g) :
    IsScalarSchurAgler Ψ (fun x ↦ f x * g x) := by
  rw [isScalarSchurAgler_iff_isSchurAgler_mul] at hf hg ⊢
  have heq : (fun x : Ω ↦ ContinuousLinearMap.mul ℂ ℂ (f x * g x)) =
      fun x ↦ (ContinuousLinearMap.mul ℂ ℂ (f x)).comp (ContinuousLinearMap.mul ℂ ℂ (g x)) := by
    funext x; ext1; simp [ContinuousLinearMap.mul_apply']
  rw [heq]
  exact hf.comp fun K hK ↦ hg K hK

/-- Every test function `ψ ∈ Ψ` belongs to the scalar Schur--Agler class `SA_Ψ(ℂ)`. -/
theorem mem_scalarSchurAgler_testFun {Ψ : Set (Ω → ℂ)} {ψ : Ω → ℂ} (hψ : ψ ∈ Ψ) :
    IsScalarSchurAgler Ψ ψ :=
  fun _ hk ↦ hk.2 ψ hψ

/-- Every element of `SA_Ψ(ℂ)` belongs to `H^∞_Ψ(ℂ)`. -/
theorem IsScalarSchurAgler.isInScalarPsiMultiplier {Ψ : Set (Ω → ℂ)} {φ : Ω → ℂ}
    (hφ : IsScalarSchurAgler Ψ φ) : IsInScalarPsiMultiplier Ψ φ :=
  ⟨1, zero_le_one, by simpa [isScalarSchurAgler_iff] using hφ⟩

end ScalarSchurAgler

end PaperLib.SchurAgler
