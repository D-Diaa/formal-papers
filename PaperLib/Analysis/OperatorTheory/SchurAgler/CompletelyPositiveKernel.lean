/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorTheory.SchurAgler.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Completely Positive Kernels, Kolmogorov--Stinespring Factorization, and Takesaki Factorization

Foundational operator-algebraic factorization results for $\Psi$-Schur--Agler realization theory
following Dritschel--McCullough (2007) and Takesaki:

1. **Completely positive operator-valued kernels**: `IsCompletelyPositiveKernel` for kernels
   `Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))` on a unital $C^*$-algebra `A` and complex inner product
   space `Y`, scalar specialization `IsScalarCompletelyPositiveKernel`, Hermitian symmetry, and
   closure under zero, addition, nonnegative real scaling, constant congruence, pullbacks,
   zero-extension, and Stinespring outer products `isCompletelyPositiveKernel_outer`.
2. **Kolmogorov--Stinespring factorization theorem**:
   `IsCompletelyPositiveKernel.exists_kolmogorovStinespring` factorizes every completely positive
   kernel as `Γ x y a = (L x)† ∘L ρ a ∘L L y` for a unital $^*$-representation
   `ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)` on a Hilbert space `H` and a map `L : Ω → (Y →L[ℂ] H)`, together with
   its scalar specialization `IsScalarCompletelyPositiveKernel.exists_kolmogorovStinespring` and
   kernel norm estimate `IsCompletelyPositiveKernel.norm_apply_le`.
3. **Takesaki positive-matrix factorization over $C_b(\Psi)$**:
   `exists_conjTranspose_mul_self_of_forall_posSemidef` factors any matrix
   `A : Matrix (Fin n) (Fin n) (Ψ →ᵇ ℂ)` whose pointwise evaluations `A(ψ)` are positive
   semidefinite for all `ψ : Ψ` as `A = Bᴴ * B` for some `B : Matrix (Fin n) (Fin n) (Ψ →ᵇ ℂ)`
   via Stone--Weierstrass polynomial approximation to `Real.sqrt` on `[0, R]`.

## Main declarations

* `PaperLib.SchurAgler.IsCompletelyPositiveKernel`
* `PaperLib.SchurAgler.IsScalarCompletelyPositiveKernel`
* `PaperLib.SchurAgler.isCompletelyPositiveKernel_outer`
* `PaperLib.SchurAgler.kolmogorovStinespringKernel`
* `PaperLib.SchurAgler.IsCompletelyPositiveKernel.exists_kolmogorovStinespring`
* `PaperLib.SchurAgler.IsScalarCompletelyPositiveKernel.exists_kolmogorovStinespring`
* `PaperLib.SchurAgler.IsCompletelyPositiveKernel.norm_apply_le`
* `PaperLib.SchurAgler.exists_conjTranspose_mul_self_of_forall_posSemidef`
-/

public section

namespace PaperLib.SchurAgler

open Complex ContinuousLinearMap Filter InnerProductSpace Topology Unitary
open scoped BoundedContinuousFunction ComplexOrder InnerProduct Matrix Polynomial

section CStarHelpers

private lemma starAlgHom_opNorm_le {A H : Type*} [CStarAlgebra A]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (a : A) : ‖ρ a‖ ≤ ‖a‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  simp only [sq, ← CStarRing.norm_star_mul_self, ← map_star, ← map_mul]
  have ha : IsSelfAdjoint (star a * a) := .star_mul_self a
  have hρa : IsSelfAdjoint (ρ (star a * a)) := ha.map ρ
  rw [← IsSelfAdjoint.toReal_spectralRadius_eq_norm (a := ρ (star a * a)) hρa,
    ← IsSelfAdjoint.toReal_spectralRadius_eq_norm (a := star a * a) ha]
  have hne : spectralRadius ℝ (star a * a) ≠ ⊤ := by
    simp [ha.spectrumRestricts.spectralRadius_eq, ha.spectralRadius_eq_nnNorm]
  refine ENNReal.toReal_mono hne ?_
  simp only [spectralRadius_eq_of_unital]
  refine iSup₂_le fun r hr ↦ ?_
  exact le_iSup₂ (f := fun r (_ : r ∈ spectrum ℝ (star a * a)) ↦ (‖r‖₊ : ENNReal)) r
    (AlgHom.spectrum_apply_subset (ρ.restrictScalars ℝ) _ hr)

private lemma starAlgHom_aeval {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    [Star A] [Star B] [Algebra R A] [Algebra R B] (φ : A →⋆ₐ[R] B) (x : A) (p : R[X]) :
    φ (Polynomial.aeval x p) = Polynomial.aeval (φ x) p := by
  simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum, map_mul,
    map_pow, AlgHomClass.commutes]

end CStarHelpers

section CompletelyPositiveKernels

variable {Ω A Y : Type*} [CStarAlgebra A] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- A kernel `Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))` on a unital $C^*$-algebra `A` is completely
positive if `∑ i, ∑ j, ⟪ξ i, Γ (x i) (x j) (star (a i) * a j) (ξ j)⟫_ℂ` is real and nonnegative
for all finite tuples `(x, a, ξ)`. -/
@[expose] def IsCompletelyPositiveKernel (Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))) : Prop :=
  ∀ (n : ℕ) (x : Fin n → Ω) (a : Fin n → A) (ξ : Fin n → Y),
    (0 : ℂ) ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, Γ (x i) (x j) (star (a i) * a j) (ξ j)⟫_ℂ

/-- Definitional formula for `PaperLib.SchurAgler.IsCompletelyPositiveKernel`. -/
theorem isCompletelyPositiveKernel_def (Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))) :
    IsCompletelyPositiveKernel Γ =
      ∀ (n : ℕ) (x : Fin n → Ω) (a : Fin n → A) (ξ : Fin n → Y),
        (0 : ℂ) ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, Γ (x i) (x j) (star (a i) * a j) (ξ j)⟫_ℂ :=
  rfl

/-- Characterization of `PaperLib.SchurAgler.IsCompletelyPositiveKernel`. -/
@[grind =]
theorem isCompletelyPositiveKernel_iff {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))} :
    IsCompletelyPositiveKernel Γ ↔
      ∀ (n : ℕ) (x : Fin n → Ω) (a : Fin n → A) (ξ : Fin n → Y),
        (0 : ℂ) ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, Γ (x i) (x j) (star (a i) * a j) (ξ j)⟫_ℂ :=
  Iff.rfl

private lemma cp_complex_nonneg_iff {z : ℂ} : (0 : ℂ) ≤ z ↔ 0 ≤ z.re ∧ z.im = 0 := by
  rw [Complex.le_def, Complex.zero_re, Complex.zero_im, eq_comm]

/-- Nonnegativity of the real part of the quadratic form for a completely positive kernel. -/
theorem IsCompletelyPositiveKernel.re_sum_nonneg {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))}
    (hΓ : IsCompletelyPositiveKernel Γ) {n : ℕ} (x : Fin n → Ω) (a : Fin n → A)
    (ξ : Fin n → Y) :
    0 ≤ (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, Γ (x i) (x j) (star (a i) * a j) (ξ j)⟫_ℂ).re :=
  (cp_complex_nonneg_iff.mp (hΓ n x a ξ)).1

/-- Vanishing of the imaginary part of the quadratic form for a completely positive kernel. -/
theorem IsCompletelyPositiveKernel.im_sum_eq_zero {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))}
    (hΓ : IsCompletelyPositiveKernel Γ) {n : ℕ} (x : Fin n → Ω) (a : Fin n → A)
    (ξ : Fin n → Y) :
    (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, Γ (x i) (x j) (star (a i) * a j) (ξ j)⟫_ℂ).im = 0 :=
  (cp_complex_nonneg_iff.mp (hΓ n x a ξ)).2

/-- Evaluating a completely positive kernel at `star a * a` yields an operator-valued positive
kernel. -/
theorem IsCompletelyPositiveKernel.isPosKernel_star_mul_self {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))}
    (hΓ : IsCompletelyPositiveKernel Γ) (a : A) :
    IsPosKernel (fun x y ↦ Γ x y (star a * a)) :=
  fun n x ξ ↦ hΓ n x (fun _ ↦ a) ξ

/-- Evaluating a completely positive kernel at `1 : A` yields an operator-valued positive
kernel. -/
theorem IsCompletelyPositiveKernel.isPosKernel_one {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))}
    (hΓ : IsCompletelyPositiveKernel Γ) : IsPosKernel (fun x y ↦ Γ x y 1) := by
  simpa using hΓ.isPosKernel_star_mul_self (1 : A)

/-- Polarization Hermitian symmetry for completely positive kernels:
`⟪v, Γ x y (star a * b) w⟫_ℂ = star ⟪w, Γ y x (star b * a) v⟫_ℂ`. -/
theorem IsCompletelyPositiveKernel.inner_symm {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))}
    (hΓ : IsCompletelyPositiveKernel Γ) (x y : Ω) (a b : A) (v w : Y) :
    ⟪v, Γ x y (star a * b) w⟫_ℂ = star ⟪w, Γ y x (star b * a) v⟫_ℂ := by
  have hreal : ∀ c d : ℂ,
      (⟪c • v, Γ x x (star a * a) (c • v)⟫_ℂ + ⟪c • v, Γ x y (star a * b) (d • w)⟫_ℂ +
        ⟪d • w, Γ y x (star b * a) (c • v)⟫_ℂ + ⟪d • w, Γ y y (star b * b) (d • w)⟫_ℂ).im = 0 :=
    fun c d ↦ by
      have him := hΓ.im_sum_eq_zero ![x, y] ![a, b] ![c • v, d • w]
      simpa [Fin.sum_univ_two, add_assoc] using him
  have hdiag : ∀ (z : Ω) (e : A) (u : Y), (⟪u, Γ z z (star e * e) u⟫_ℂ).im = 0 :=
    fun z e u ↦ by simpa using hΓ.im_sum_eq_zero ![z] ![e] ![u]
  have h1 := hreal 1 1
  have h2 := hreal 1 Complex.I
  simp only [one_smul, Complex.add_im, hdiag x a v, hdiag y b w, hdiag y b (Complex.I • w),
    zero_add, add_zero] at h1 h2
  have hre : (⟪v, Γ x y (star a * b) w⟫_ℂ).re = (⟪w, Γ y x (star b * a) v⟫_ℂ).re := by
    have h2' : (⟪v, Γ x y (star a * b) (Complex.I • w)⟫_ℂ).im +
        (⟪Complex.I • w, Γ y x (star b * a) v⟫_ℂ).im = 0 := h2
    rw [(Γ x y (star a * b)).map_smul Complex.I w, inner_smul_right, inner_smul_left,
      Complex.conj_I] at h2'
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
      Complex.neg_im, neg_mul] at h2'
    linarith
  have him : (⟪v, Γ x y (star a * b) w⟫_ℂ).im = -(⟪w, Γ y x (star b * a) v⟫_ℂ).im := by linarith
  rw [RCLike.star_def]
  apply Complex.ext
  · rw [Complex.conj_re]; exact hre
  · rw [Complex.conj_im]; exact him

/-- Adjoint identity `(Γ x y a)† = Γ y x (star a)` for a completely positive kernel on a
complete Hilbert space. -/
theorem IsCompletelyPositiveKernel.adjoint_apply [CompleteSpace Y]
    {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))} (hΓ : IsCompletelyPositiveKernel Γ)
    (x y : Ω) (a : A) : (Γ x y a).adjoint = Γ y x (star a) := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
  have hs := hΓ.inner_symm x y 1 a u v
  simp only [star_one, one_mul, mul_one] at hs
  rw [ContinuousLinearMap.adjoint_inner_left, hs, RCLike.star_def, inner_conj_symm]

/-- Zero kernel is completely positive. -/
theorem isCompletelyPositiveKernel_zero :
    IsCompletelyPositiveKernel (fun (_ _ : Ω) ↦ (0 : A →L[ℂ] (Y →L[ℂ] Y))) :=
  fun _ _ _ _ ↦ by simp

/-- Pointwise sum of completely positive kernels is completely positive. -/
theorem IsCompletelyPositiveKernel.add {Γ₁ Γ₂ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))}
    (h₁ : IsCompletelyPositiveKernel Γ₁) (h₂ : IsCompletelyPositiveKernel Γ₂) :
    IsCompletelyPositiveKernel (fun x y ↦ Γ₁ x y + Γ₂ x y) := by
  intro n x a ξ
  have heq : (∑ i : Fin n, ∑ j : Fin n,
        ⟪ξ i, (Γ₁ (x i) (x j) + Γ₂ (x i) (x j)) (star (a i) * a j) (ξ j)⟫_ℂ) =
      (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, Γ₁ (x i) (x j) (star (a i) * a j) (ξ j)⟫_ℂ) +
      (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, Γ₂ (x i) (x j) (star (a i) * a j) (ξ j)⟫_ℂ) := by
    simp only [add_apply, inner_add_right, Finset.sum_add_distrib]
  rw [heq]
  exact add_nonneg (h₁ n x a ξ) (h₂ n x a ξ)

/-- Nonnegative real scalar multiple of a completely positive kernel is completely positive. -/
theorem IsCompletelyPositiveKernel.smul_real {c : ℝ} (hc : 0 ≤ c)
    {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))} (hΓ : IsCompletelyPositiveKernel Γ) :
    IsCompletelyPositiveKernel (fun x y ↦ (c : ℂ) • Γ x y) := by
  intro n x a ξ
  have heq : (∑ i : Fin n, ∑ j : Fin n,
        ⟪ξ i, ((c : ℂ) • Γ (x i) (x j)) (star (a i) * a j) (ξ j)⟫_ℂ) =
      (c : ℂ) * ∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, Γ (x i) (x j) (star (a i) * a j) (ξ j)⟫_ℂ := by
    simp only [smul_apply, inner_smul_right, ← Finset.mul_sum]
  rw [heq]
  exact mul_nonneg (Complex.zero_le_real.mpr hc) (hΓ n x a ξ)

/-- Constant congruence `x, y, a ↦ T† ∘L Γ(x, y)(a) ∘L T` preserves complete positivity. -/
theorem IsCompletelyPositiveKernel.comp_const_left_right {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [CompleteSpace Y]
    {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))} (hΓ : IsCompletelyPositiveKernel Γ)
    (T : F →L[ℂ] Y) :
    IsCompletelyPositiveKernel (fun x y ↦
      ((ContinuousLinearMap.compL ℂ F Y F T.adjoint).comp
        ((ContinuousLinearMap.compL ℂ F Y Y).flip T)).comp (Γ x y)) := by
  intro n x a ξ
  have heq : (∑ i : Fin n, ∑ j : Fin n,
        ⟪ξ i, (((ContinuousLinearMap.compL ℂ F Y F T.adjoint).comp
          ((ContinuousLinearMap.compL ℂ F Y Y).flip T)).comp (Γ (x i) (x j)))
            (star (a i) * a j) (ξ j)⟫_ℂ) =
      ∑ i : Fin n, ∑ j : Fin n,
        ⟪T (ξ i), Γ (x i) (x j) (star (a i) * a j) (T (ξ j))⟫_ℂ := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply]
    rw [ContinuousLinearMap.adjoint_inner_right]
  rw [heq]
  exact hΓ n x a (fun i ↦ T (ξ i))

/-- Restricting a completely positive kernel along `ι : X → Ω` preserves complete positivity. -/
theorem IsCompletelyPositiveKernel.comap {X : Type*} {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))}
    (hΓ : IsCompletelyPositiveKernel Γ) (ι : X → Ω) :
    IsCompletelyPositiveKernel (fun x y ↦ Γ (ι x) (ι y)) :=
  fun n x a ξ ↦ hΓ n (fun i ↦ ι (x i)) a ξ

/-- Extending a kernel `Γ : X → X → (A →L[ℂ] (Y →L[ℂ] Y))` on `X : Set Ω` by zero outside
`X × X`. -/
@[expose] noncomputable def zeroExtendCPKernel (X : Set Ω) (Γ : X → X → (A →L[ℂ] (Y →L[ℂ] Y)))
    (x y : Ω) : A →L[ℂ] (Y →L[ℂ] Y) := by
  classical exact if hx : x ∈ X then if hy : y ∈ X then Γ ⟨x, hx⟩ ⟨y, hy⟩ else 0 else 0

/-- Definitional formula for `PaperLib.SchurAgler.zeroExtendCPKernel`. -/
theorem zeroExtendCPKernel_def (X : Set Ω) (Γ : X → X → (A →L[ℂ] (Y →L[ℂ] Y))) (x y : Ω) :
    zeroExtendCPKernel X Γ x y =
      by classical exact if hx : x ∈ X then if hy : y ∈ X then Γ ⟨x, hx⟩ ⟨y, hy⟩ else 0 else 0 :=
  rfl

/-- Evaluation of `zeroExtendCPKernel` inside `X × X`. -/
@[simp, grind =]
theorem zeroExtendCPKernel_apply_mem {X : Set Ω} (Γ : X → X → (A →L[ℂ] (Y →L[ℂ] Y)))
    {x y : Ω} (hx : x ∈ X) (hy : y ∈ X) :
    zeroExtendCPKernel X Γ x y = Γ ⟨x, hx⟩ ⟨y, hy⟩ := by
  classical simp [zeroExtendCPKernel_def, hx, hy]

/-- Evaluation of `zeroExtendCPKernel` when the left point lies outside `X`. -/
@[simp, grind =]
theorem zeroExtendCPKernel_of_notMem_left {X : Set Ω} (Γ : X → X → (A →L[ℂ] (Y →L[ℂ] Y)))
    {x y : Ω} (hx : x ∉ X) : zeroExtendCPKernel X Γ x y = 0 := by
  classical simp [zeroExtendCPKernel_def, hx]

/-- Evaluation of `zeroExtendCPKernel` when the right point lies outside `X`. -/
@[simp, grind =]
theorem zeroExtendCPKernel_of_notMem_right {X : Set Ω} (Γ : X → X → (A →L[ℂ] (Y →L[ℂ] Y)))
    {x y : Ω} (hy : y ∉ X) : zeroExtendCPKernel X Γ x y = 0 := by
  classical by_cases hx : x ∈ X <;> simp [zeroExtendCPKernel_def, hx, hy]

/-- Extending a completely positive kernel on `X : Set Ω` by zero outside `X × X` preserves
complete positivity. -/
theorem IsCompletelyPositiveKernel.zeroExtend {X : Set Ω}
    {Γ : X → X → (A →L[ℂ] (Y →L[ℂ] Y))} (hΓ : IsCompletelyPositiveKernel Γ) :
    IsCompletelyPositiveKernel (zeroExtendCPKernel X Γ) := by
  classical
  intro n x a ξ
  by_cases hX : X.Nonempty
  · have : Nonempty X := hX.to_subtype
    let x' : Fin n → X := fun i ↦ if hx : x i ∈ X then ⟨x i, hx⟩ else Classical.arbitrary X
    let ξ' : Fin n → Y := fun i ↦ if x i ∈ X then ξ i else 0
    have heq : (∑ i : Fin n, ∑ j : Fin n,
          ⟪ξ i, zeroExtendCPKernel X Γ (x i) (x j) (star (a i) * a j) (ξ j)⟫_ℂ) =
        ∑ i : Fin n, ∑ j : Fin n, ⟪ξ' i, Γ (x' i) (x' j) (star (a i) * a j) (ξ' j)⟫_ℂ := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hi : x i ∈ X <;> by_cases hj : x j ∈ X <;> simp [x', ξ', hi, hj]
    rw [heq]
    exact hΓ n x' a ξ'
  · have hnone : ∀ y : Ω, y ∉ X := fun y hy ↦ hX ⟨y, hy⟩
    simp [hnone]

/-- Kolmogorov--Stinespring outer-product kernel `(x, y) ↦ (a ↦ (L x)† ∘L ρ a ∘L L y)`. -/
@[expose] noncomputable def kolmogorovStinespringKernel {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [CompleteSpace Y]
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (L : Ω → (Y →L[ℂ] H)) (x y : Ω) :
    A →L[ℂ] (Y →L[ℂ] Y) :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ (L x).adjoint.comp ((ρ a).comp (L y))
      map_add' := fun a b ↦ by
        simp only [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      map_smul' := fun c a ↦ by
        simp only [map_smul, RingHom.id_apply, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.comp_smul] }
    (‖(L x).adjoint‖ * ‖L y‖)
    fun a ↦ by
      calc ‖(L x).adjoint.comp ((ρ a).comp (L y))‖
        _ ≤ ‖(L x).adjoint‖ * ‖(ρ a).comp (L y)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖(L x).adjoint‖ * (‖ρ a‖ * ‖L y‖) := by
          gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖(L x).adjoint‖ * (‖a‖ * ‖L y‖) := by gcongr; exact starAlgHom_opNorm_le ρ a
        _ = ‖(L x).adjoint‖ * ‖L y‖ * ‖a‖ := by ring

/-- Definitional formula for `PaperLib.SchurAgler.kolmogorovStinespringKernel`. -/
theorem kolmogorovStinespringKernel_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [CompleteSpace Y]
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (L : Ω → (Y →L[ℂ] H)) (x y : Ω) :
    kolmogorovStinespringKernel ρ L x y =
      LinearMap.mkContinuous
        { toFun := fun a ↦ (L x).adjoint.comp ((ρ a).comp (L y))
          map_add' := fun a b ↦ by
            simp only [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
          map_smul' := fun c a ↦ by
            simp only [map_smul, RingHom.id_apply, ContinuousLinearMap.smul_comp,
              ContinuousLinearMap.comp_smul] }
        (‖(L x).adjoint‖ * ‖L y‖)
        fun a ↦ by
          calc ‖(L x).adjoint.comp ((ρ a).comp (L y))‖
            _ ≤ ‖(L x).adjoint‖ * ‖(ρ a).comp (L y)‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖(L x).adjoint‖ * (‖ρ a‖ * ‖L y‖) := by
              gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖(L x).adjoint‖ * (‖a‖ * ‖L y‖) := by gcongr; exact starAlgHom_opNorm_le ρ a
            _ = ‖(L x).adjoint‖ * ‖L y‖ * ‖a‖ := by ring := rfl

/-- Evaluation of `kolmogorovStinespringKernel` at `a : A`. -/
@[simp, grind =]
theorem kolmogorovStinespringKernel_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [CompleteSpace Y]
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (L : Ω → (Y →L[ℂ] H)) (x y : Ω) (a : A) :
    kolmogorovStinespringKernel ρ L x y a = (L x).adjoint.comp ((ρ a).comp (L y)) := rfl

/-- Every Kolmogorov--Stinespring outer-product kernel `a ↦ (L x)† ∘L ρ a ∘L L y` is completely
positive. -/
theorem isCompletelyPositiveKernel_outer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [CompleteSpace Y]
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (L : Ω → (Y →L[ℂ] H)) :
    IsCompletelyPositiveKernel (kolmogorovStinespringKernel ρ L) := by
  intro n x a ξ
  have heq : (∑ i : Fin n, ∑ j : Fin n,
        ⟪ξ i, kolmogorovStinespringKernel ρ L (x i) (x j) (star (a i) * a j) (ξ j)⟫_ℂ) =
      ((‖∑ j : Fin n, ρ (a j) (L (x j) (ξ j))‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : ∀ i j : Fin n,
        ⟪ξ i, kolmogorovStinespringKernel ρ L (x i) (x j) (star (a i) * a j) (ξ j)⟫_ℂ =
        ⟪ρ (a i) (L (x i) (ξ i)), ρ (a j) (L (x j) (ξ j))⟫_ℂ := fun i j ↦ by
      rw [kolmogorovStinespringKernel_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        map_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
      change ⟪L (x i) (ξ i), (ρ (a i)).adjoint (ρ (a j) (L (x j) (ξ j)))⟫_ℂ = _
      rw [ContinuousLinearMap.adjoint_inner_right]
    simp_rw [h1, ← inner_sum, ← sum_inner, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [heq]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

/-- A scalar-functional kernel `Γ : Ω → Ω → (A →L[ℂ] ℂ)` on a unital $C^*$-algebra `A` is
completely positive if `∑ i, ∑ j, star (c i) * c j * Γ (x i) (x j) (star (a i) * a j)` is real
and nonnegative for all finite tuples `(x, a, c)`. -/
@[expose] def IsScalarCompletelyPositiveKernel (Γ : Ω → Ω → (A →L[ℂ] ℂ)) : Prop :=
  ∀ (n : ℕ) (x : Fin n → Ω) (a : Fin n → A) (c : Fin n → ℂ),
    (0 : ℂ) ≤ ∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * Γ (x i) (x j) (star (a i) * a j)

/-- Definitional formula for `PaperLib.SchurAgler.IsScalarCompletelyPositiveKernel`. -/
theorem isScalarCompletelyPositiveKernel_def (Γ : Ω → Ω → (A →L[ℂ] ℂ)) :
    IsScalarCompletelyPositiveKernel Γ =
      ∀ (n : ℕ) (x : Fin n → Ω) (a : Fin n → A) (c : Fin n → ℂ),
        (0 : ℂ) ≤ ∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * Γ (x i) (x j) (star (a i) * a j) :=
  rfl

/-- Characterization of `PaperLib.SchurAgler.IsScalarCompletelyPositiveKernel`. -/
@[grind =]
theorem isScalarCompletelyPositiveKernel_iff {Γ : Ω → Ω → (A →L[ℂ] ℂ)} :
    IsScalarCompletelyPositiveKernel Γ ↔
      ∀ (n : ℕ) (x : Fin n → Ω) (a : Fin n → A) (c : Fin n → ℂ),
        (0 : ℂ) ≤ ∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * Γ (x i) (x j) (star (a i) * a j) :=
  Iff.rfl

/-- Bridge between scalar completely positive kernels and `ℂ →L[ℂ] ℂ`-valued completely positive
kernels. -/
theorem isScalarCompletelyPositiveKernel_iff_isCompletelyPositiveKernel_mul
    {Γ : Ω → Ω → (A →L[ℂ] ℂ)} :
    IsScalarCompletelyPositiveKernel Γ ↔
      IsCompletelyPositiveKernel (fun x y ↦ (ContinuousLinearMap.mul ℂ ℂ).comp (Γ x y)) := by
  refine ⟨fun hΓ n x a c ↦ ?_, fun hΓ n x a c ↦ ?_⟩
  · simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', RCLike.inner_apply',
      mul_comm, mul_assoc, mul_left_comm] using hΓ n x a c
  · simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', RCLike.inner_apply',
      mul_comm, mul_assoc, mul_left_comm] using hΓ n x a c

/-- Zero scalar-functional kernel is completely positive. -/
theorem isScalarCompletelyPositiveKernel_zero :
    IsScalarCompletelyPositiveKernel (fun (_ _ : Ω) ↦ (0 : A →L[ℂ] ℂ)) :=
  fun _ _ _ _ ↦ by simp

/-- Pointwise sum of scalar completely positive kernels is completely positive. -/
theorem IsScalarCompletelyPositiveKernel.add {Γ₁ Γ₂ : Ω → Ω → (A →L[ℂ] ℂ)}
    (h₁ : IsScalarCompletelyPositiveKernel Γ₁) (h₂ : IsScalarCompletelyPositiveKernel Γ₂) :
    IsScalarCompletelyPositiveKernel (fun x y ↦ Γ₁ x y + Γ₂ x y) := by
  rw [isScalarCompletelyPositiveKernel_iff_isCompletelyPositiveKernel_mul] at h₁ h₂ ⊢
  simpa [ContinuousLinearMap.comp_add] using h₁.add h₂

/-- Nonnegative real scalar multiple of a scalar completely positive kernel is completely
positive. -/
theorem IsScalarCompletelyPositiveKernel.smul_real {c : ℝ} (hc : 0 ≤ c)
    {Γ : Ω → Ω → (A →L[ℂ] ℂ)} (hΓ : IsScalarCompletelyPositiveKernel Γ) :
    IsScalarCompletelyPositiveKernel (fun x y ↦ (c : ℂ) • Γ x y) := by
  rw [isScalarCompletelyPositiveKernel_iff_isCompletelyPositiveKernel_mul] at hΓ ⊢
  simpa [ContinuousLinearMap.comp_smul] using hΓ.smul_real hc

/-- Restricting a scalar completely positive kernel along `ι : X → Ω` preserves complete
positivity. -/
theorem IsScalarCompletelyPositiveKernel.comap {X : Type*} {Γ : Ω → Ω → (A →L[ℂ] ℂ)}
    (hΓ : IsScalarCompletelyPositiveKernel Γ) (ι : X → Ω) :
    IsScalarCompletelyPositiveKernel (fun x y ↦ Γ (ι x) (ι y)) :=
  fun n x a c ↦ hΓ n (fun i ↦ ι (x i)) a c

end CompletelyPositiveKernels

section KolmogorovStinespring

universe u v w

variable {Ω : Type u} {A : Type v} {Y : Type w}
  [CStarAlgebra A] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

private abbrev PreKS {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))}
    (_hΓ : IsCompletelyPositiveKernel Γ) := (Ω × A × Y) →₀ ℂ

private noncomputable abbrev toFinsupp {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))}
    {hΓ : IsCompletelyPositiveKernel Γ} (f : PreKS hΓ) : (Ω × A × Y) →₀ ℂ := f

private noncomputable abbrev ofFinsupp {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))}
    (hΓ : IsCompletelyPositiveKernel Γ) (f : (Ω × A × Y) →₀ ℂ) : PreKS hΓ := f

@[instance_reducible]
private noncomputable def preKSCore {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))}
    (hΓ : IsCompletelyPositiveKernel Γ) :
    PreInnerProductSpace.Core ℂ (PreKS hΓ) where
  inner f g := (toFinsupp f).sum fun ⟨x, a, ξ⟩ z ↦ (toFinsupp g).sum fun ⟨y, b, η⟩ w ↦
    star z * w * ⟪ξ, Γ x y (star a * b) η⟫_ℂ
  conj_inner_symm f g := by
    rw [Finsupp.sum_comm]; simp only [map_finsuppSum]
    congr! 6 with p z q w; rcases p with ⟨x, a, ξ⟩; rcases q with ⟨y, b, η⟩
    simp only [← RCLike.star_def]
    rw [star_mul, star_mul, star_star, mul_comm (star z),
      hΓ.inner_symm y x b a η ξ, star_star]
    ring
  add_left _ _ _ := by rw [Finsupp.sum_add_index'] <;> simp [← Finsupp.sum_add, add_mul]
  smul_left _ _ _ := by rw [Finsupp.sum_smul_index] <;> simp [Finsupp.mul_sum, ← mul_assoc]
  re_inner_nonneg f := by
    classical
    let s := (toFinsupp f).support
    let e := s.equivFin
    have h := hΓ.re_sum_nonneg (fun i : Fin s.card ↦ (e.symm i).1.1)
      (fun i : Fin s.card ↦ (e.symm i).1.2.1)
      (fun i : Fin s.card ↦ toFinsupp f (e.symm i).1 • (e.symm i).1.2.2)
    have heq : RCLike.re ((toFinsupp f).sum fun ⟨x, a, ξ⟩ z ↦
        (toFinsupp f).sum fun ⟨y, b, η⟩ w ↦ star z * w * ⟪ξ, Γ x y (star a * b) η⟫_ℂ) =
        (∑ i : Fin s.card, ∑ j : Fin s.card,
          ⟪toFinsupp f (e.symm i).1 • (e.symm i).1.2.2,
            Γ (e.symm i).1.1 (e.symm j).1.1
              (star (e.symm i).1.2.1 * (e.symm j).1.2.1)
              (toFinsupp f (e.symm j).1 • (e.symm j).1.2.2)⟫_ℂ).re := by
      rw [RCLike.re_eq_complex_re]
      simp only [Finsupp.sum]
      rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp e.symm]
      refine congrArg Complex.re (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.star_def]; ring
    rw [heq]; exact h

private noncomputable instance instSeminormedAddCommGroupPreKS
    {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))} (hΓ : IsCompletelyPositiveKernel Γ) :
    SeminormedAddCommGroup (PreKS hΓ) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := preKSCore hΓ)

private noncomputable instance instInnerProductSpacePreKS
    {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))} (hΓ : IsCompletelyPositiveKernel Γ) :
    InnerProductSpace ℂ (PreKS hΓ) :=
  .ofCore (preKSCore hΓ)

private lemma preKS_inner_def {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))}
    (hΓ : IsCompletelyPositiveKernel Γ) (f g : PreKS hΓ) :
    ⟪f, g⟫_ℂ = (toFinsupp f).sum fun ⟨x, a, ξ⟩ z ↦ (toFinsupp g).sum fun ⟨y, b, η⟩ w ↦
      star z * w * ⟪ξ, Γ x y (star a * b) η⟫_ℂ := rfl

private lemma preKS_inner_single_single {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))}
    (hΓ : IsCompletelyPositiveKernel Γ) (x y : Ω) (a b : A) (ξ η : Y) (z w : ℂ) :
    ⟪ofFinsupp hΓ (Finsupp.single (x, a, ξ) z), ofFinsupp hΓ (Finsupp.single (y, b, η) w)⟫_ℂ =
      star z * w * ⟪ξ, Γ x y (star a * b) η⟫_ℂ := by
  simp [preKS_inner_def]

private lemma coe_preKS_eq_of_inner_single {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))}
    (hΓ : IsCompletelyPositiveKernel Γ) {f₁ f₂ : PreKS hΓ}
    (h : ∀ (y : Ω) (b : A) (η : Y),
      ⟪f₁, ofFinsupp hΓ (Finsupp.single (y, b, η) 1)⟫_ℂ =
        ⟪f₂, ofFinsupp hΓ (Finsupp.single (y, b, η) 1)⟫_ℂ) :
    (UniformSpace.Completion.coe' f₁ : UniformSpace.Completion (PreKS hΓ)) =
      UniformSpace.Completion.coe' f₂ := by
  refine UniformSpace.Completion.denseRange_coe.eq_of_inner_left ℂ fun g ↦ ?_
  rw [UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe]
  induction g using Finsupp.induction with
  | zero => simp
  | single_add q w g' _ _ ih =>
    rcases q with ⟨y, b, η⟩
    have hsingle : (Finsupp.single (y, b, η) w : PreKS hΓ) =
        w • ofFinsupp hΓ (Finsupp.single (y, b, η) 1) := by
      change Finsupp.single (y, b, η) w = w • Finsupp.single (y, b, η) (1 : ℂ)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [inner_add_right, inner_add_right, hsingle, inner_smul_right, inner_smul_right,
      h y b η, ih]

private noncomputable def preKSLeftMulLinear {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))}
    (hΓ : IsCompletelyPositiveKernel Γ) (c : A) : PreKS hΓ →ₗ[ℂ] PreKS hΓ :=
  Finsupp.linearCombination ℂ fun p : Ω × A × Y ↦ Finsupp.single (p.1, c * p.2.1, p.2.2) (1 : ℂ)

private lemma preKSLeftMulLinear_single {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))}
    (hΓ : IsCompletelyPositiveKernel Γ) (c : A) (x : Ω) (a : A) (ξ : Y) (z : ℂ) :
    preKSLeftMulLinear hΓ c (ofFinsupp hΓ (Finsupp.single (x, a, ξ) z)) =
      ofFinsupp hΓ (Finsupp.single (x, c * a, ξ) z) := by
  simp [preKSLeftMulLinear, Finsupp.linearCombination_single, Finsupp.smul_single]

private lemma preKSLeftMul_norm_le {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))}
    (hΓ : IsCompletelyPositiveKernel Γ) (c : A) (f : PreKS hΓ) :
    ‖preKSLeftMulLinear hΓ c f‖ ≤ ‖c‖ * ‖f‖ := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, ← RCLike.ofReal_le_ofReal (K := ℂ)]
  push_cast
  rw [← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (preKSLeftMulLinear hΓ c f),
    ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f]
  have hnonneg : (0 : A) ≤ ‖c‖ ^ 2 • 1 - star c * c := by
    rw [sub_nonneg]
    calc star c * c ≤ algebraMap ℝ A ‖star c * c‖ :=
          (IsSelfAdjoint.star_mul_self c).le_algebraMap_norm_self
      _ = ‖c‖ ^ 2 • 1 := by
          rw [CStarRing.norm_star_mul_self, ← sq, Algebra.algebraMap_eq_smul_one]
  let d : A := CFC.sqrt (‖c‖ ^ 2 • 1 - star c * c)
  have hd_sq : star d * d = ‖c‖ ^ 2 • 1 - star c * c := by
    rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq]; exact CFC.sqrt_mul_sqrt_self _
  have hmul_inner (e : A) :
      ⟪preKSLeftMulLinear hΓ e f, preKSLeftMulLinear hΓ e f⟫_ℂ =
        (toFinsupp f).sum fun ⟨x, a, ξ⟩ z ↦ (toFinsupp f).sum fun ⟨y, b, η⟩ w ↦
          star z * w * ⟪ξ, Γ x y (star a * (star e * e) * b) η⟫_ℂ := by
    have hf_eq : f = (toFinsupp f).sum fun p z ↦ ofFinsupp hΓ (Finsupp.single p z) :=
      (Finsupp.sum_single (toFinsupp f)).symm
    conv_lhs => rw [hf_eq]
    simp only [Finsupp.sum, map_sum]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rcases p with ⟨x, a, ξ⟩; rcases q with ⟨y, b, η⟩
    rw [preKSLeftMulLinear_single, preKSLeftMulLinear_single, preKS_inner_single_single,
      star_mul, mul_assoc (star a), ← mul_assoc (star e), ← mul_assoc (star a) (star e * e) b,
      ← mul_assoc]
  have hdiff : ((‖c‖ ^ 2 : ℝ) : ℂ) * ⟪f, f⟫_ℂ -
      ⟪preKSLeftMulLinear hΓ c f, preKSLeftMulLinear hΓ c f⟫_ℂ =
      ⟪preKSLeftMulLinear hΓ d f, preKSLeftMulLinear hΓ d f⟫_ℂ := by
    rw [hmul_inner c, hmul_inner d, hd_sq, preKS_inner_def]
    simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rcases p with ⟨x, a, ξ⟩; rcases q with ⟨y, b, η⟩
    have hlin : Γ x y (star a * (‖c‖ ^ 2 • 1 - star c * c) * b) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) • Γ x y (star a * b) - Γ x y (star a * (star c * c) * b) := by
      have h1 : star a * (‖c‖ ^ 2 • (1 : A) - star c * c) * b =
          ((‖c‖ ^ 2 : ℝ) : ℂ) • (star a * b) - star a * (star c * c) * b := by
        rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, ← Complex.coe_smul]
      rw [h1, map_sub, map_smul]
    rw [hlin, sub_apply, smul_apply, inner_sub_right, inner_smul_right]; ring
  rw [← sub_nonneg, ← RCLike.ofReal_pow, RCLike.ofReal_eq_complex_ofReal, hdiff,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_eq_complex_ofReal]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

private noncomputable def preKSLeftMulCLM {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))}
    (hΓ : IsCompletelyPositiveKernel Γ) (c : A) : PreKS hΓ →L[ℂ] PreKS hΓ :=
  (preKSLeftMulLinear hΓ c).mkContinuous ‖c‖ (preKSLeftMul_norm_le hΓ c)

private noncomputable def ksStarAlgHom {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))}
    (hΓ : IsCompletelyPositiveKernel Γ) :
    A →⋆ₐ[ℂ] (UniformSpace.Completion (PreKS hΓ) →L[ℂ]
      UniformSpace.Completion (PreKS hΓ)) where
  toFun c := (preKSLeftMulCLM hΓ c).completion
  map_one' := by
    ext u
    induction u using UniformSpace.Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih f =>
      change (preKSLeftMulCLM hΓ 1).completion (UniformSpace.Completion.coe' f) =
        UniformSpace.Completion.coe' f
      rw [ContinuousLinearMap.completion_apply_coe]
      congr 1
      induction f using Finsupp.induction with
      | zero => simp
      | single_add p z g _ _ ih =>
        rcases p with ⟨x, a, ξ⟩
        change preKSLeftMulLinear hΓ 1 g = g at ih
        change preKSLeftMulLinear hΓ 1 (ofFinsupp hΓ (Finsupp.single (x, a, ξ) z) + g) =
          ofFinsupp hΓ (Finsupp.single (x, a, ξ) z) + g
        rw [map_add, preKSLeftMulLinear_single, one_mul, ih]
  map_mul' c₁ c₂ := by
    ext u
    induction u using UniformSpace.Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih f =>
      change (preKSLeftMulCLM hΓ (c₁ * c₂)).completion (UniformSpace.Completion.coe' f) =
        (preKSLeftMulCLM hΓ c₁).completion
          ((preKSLeftMulCLM hΓ c₂).completion (UniformSpace.Completion.coe' f))
      rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
        ContinuousLinearMap.completion_apply_coe]
      congr 1
      induction f using Finsupp.induction with
      | zero => simp
      | single_add p z g _ _ ih =>
        rcases p with ⟨x, a, ξ⟩
        change preKSLeftMulLinear hΓ (c₁ * c₂) g =
          preKSLeftMulLinear hΓ c₁ (preKSLeftMulLinear hΓ c₂ g) at ih
        change preKSLeftMulLinear hΓ (c₁ * c₂) (ofFinsupp hΓ (Finsupp.single (x, a, ξ) z) + g) =
          preKSLeftMulLinear hΓ c₁
            (preKSLeftMulLinear hΓ c₂ (ofFinsupp hΓ (Finsupp.single (x, a, ξ) z) + g))
        simp only [map_add, preKSLeftMulLinear_single, mul_assoc, ih]
  map_zero' := by
    ext u
    induction u using UniformSpace.Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih f =>
      change (preKSLeftMulCLM hΓ 0).completion (UniformSpace.Completion.coe' f) = 0
      rw [ContinuousLinearMap.completion_apply_coe, ← UniformSpace.Completion.coe_zero]
      refine coe_preKS_eq_of_inner_single hΓ fun y b η ↦ ?_
      simp only [inner_zero_left]
      induction f using Finsupp.induction with
      | zero => simp
      | single_add p z g _ _ ih =>
        rcases p with ⟨x, a, ξ⟩
        change ⟪preKSLeftMulLinear hΓ 0 g, ofFinsupp hΓ (Finsupp.single (y, b, η) 1)⟫_ℂ = 0 at ih
        change ⟪preKSLeftMulLinear hΓ 0 (ofFinsupp hΓ (Finsupp.single (x, a, ξ) z) + g),
          ofFinsupp hΓ (Finsupp.single (y, b, η) 1)⟫_ℂ = 0
        rw [map_add, inner_add_left, preKSLeftMulLinear_single, zero_mul,
          preKS_inner_single_single, star_zero, zero_mul, map_zero]
        simp [ih]
  map_add' c₁ c₂ := by
    ext u
    induction u using UniformSpace.Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih f =>
      change (preKSLeftMulCLM hΓ (c₁ + c₂)).completion (UniformSpace.Completion.coe' f) =
        (preKSLeftMulCLM hΓ c₁).completion (UniformSpace.Completion.coe' f) +
        (preKSLeftMulCLM hΓ c₂).completion (UniformSpace.Completion.coe' f)
      rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
        ContinuousLinearMap.completion_apply_coe, ← UniformSpace.Completion.coe_add]
      refine coe_preKS_eq_of_inner_single hΓ fun y b η ↦ ?_
      rw [inner_add_left]
      induction f using Finsupp.induction with
      | zero => simp
      | single_add p z g _ _ ih =>
        rcases p with ⟨x, a, ξ⟩
        change ⟪preKSLeftMulLinear hΓ (c₁ + c₂) g,
            ofFinsupp hΓ (Finsupp.single (y, b, η) 1)⟫_ℂ =
          ⟪preKSLeftMulLinear hΓ c₁ g, ofFinsupp hΓ (Finsupp.single (y, b, η) 1)⟫_ℂ +
          ⟪preKSLeftMulLinear hΓ c₂ g, ofFinsupp hΓ (Finsupp.single (y, b, η) 1)⟫_ℂ at ih
        change ⟪preKSLeftMulLinear hΓ (c₁ + c₂) (ofFinsupp hΓ (Finsupp.single (x, a, ξ) z) + g),
          ofFinsupp hΓ (Finsupp.single (y, b, η) 1)⟫_ℂ =
          ⟪preKSLeftMulLinear hΓ c₁ (ofFinsupp hΓ (Finsupp.single (x, a, ξ) z) + g),
            ofFinsupp hΓ (Finsupp.single (y, b, η) 1)⟫_ℂ +
          ⟪preKSLeftMulLinear hΓ c₂ (ofFinsupp hΓ (Finsupp.single (x, a, ξ) z) + g),
            ofFinsupp hΓ (Finsupp.single (y, b, η) 1)⟫_ℂ
        simp only [map_add, inner_add_left, preKSLeftMulLinear_single,
          preKS_inner_single_single, ih]
        rw [add_mul, star_add, add_mul, map_add, add_apply, inner_add_right, mul_add]
        ring
  commutes' r := by
    ext u
    induction u using UniformSpace.Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih f =>
      change (preKSLeftMulCLM hΓ (algebraMap ℂ A r)).completion (UniformSpace.Completion.coe' f) =
        r • (UniformSpace.Completion.coe' f : UniformSpace.Completion (PreKS hΓ))
      rw [ContinuousLinearMap.completion_apply_coe, ← UniformSpace.Completion.coe_smul]
      refine coe_preKS_eq_of_inner_single hΓ fun y b η ↦ ?_
      rw [inner_smul_left]
      induction f using Finsupp.induction with
      | zero => simp
      | single_add p z g _ _ ih =>
        rcases p with ⟨x, a, ξ⟩
        change @inner ℂ (PreKS hΓ) _ (preKSLeftMulLinear hΓ (algebraMap ℂ A r) g)
            (ofFinsupp hΓ (Finsupp.single (y, b, η) 1)) =
          starRingEnd ℂ r *
            @inner ℂ (PreKS hΓ) _ g (ofFinsupp hΓ (Finsupp.single (y, b, η) 1)) at ih
        change @inner ℂ (PreKS hΓ) _
            (preKSLeftMulLinear hΓ (algebraMap ℂ A r)
              (ofFinsupp hΓ (Finsupp.single (x, a, ξ) z) + g))
            (ofFinsupp hΓ (Finsupp.single (y, b, η) 1)) =
          starRingEnd ℂ r *
            @inner ℂ (PreKS hΓ) _ (ofFinsupp hΓ (Finsupp.single (x, a, ξ) z) + g)
              (ofFinsupp hΓ (Finsupp.single (y, b, η) 1))
        rw [map_add, inner_add_left, inner_add_left, mul_add, ih,
          Algebra.algebraMap_eq_smul_one, preKSLeftMulLinear_single, smul_mul_assoc,
          one_mul, preKS_inner_single_single, preKS_inner_single_single]
        congr 1
        rw [star_smul, smul_mul_assoc, map_smul, smul_apply, inner_smul_right,
          ← RCLike.star_def]
        ring
  map_star' c := by
    refine (eq_adjoint_iff (preKSLeftMulCLM hΓ (star c)).completion
      (preKSLeftMulCLM hΓ c).completion).mpr fun u v ↦ ?_
    induction u, v using UniformSpace.Completion.induction_on₂ with
    | hp => apply isClosed_eq <;> fun_prop
    | ih f g =>
      rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
        UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe]
      induction f using Finsupp.induction with
      | zero => simp
      | single_add p z f' _ _ ihf =>
        rcases p with ⟨x, a, ξ⟩
        change @inner ℂ (PreKS hΓ) _ (preKSLeftMulLinear hΓ (star c) f') g =
          @inner ℂ (PreKS hΓ) _ f' (preKSLeftMulLinear hΓ c g) at ihf
        change @inner ℂ (PreKS hΓ) _
            (preKSLeftMulLinear hΓ (star c)
              (ofFinsupp hΓ (Finsupp.single (x, a, ξ) z) + f')) g =
          @inner ℂ (PreKS hΓ) _ (ofFinsupp hΓ (Finsupp.single (x, a, ξ) z) + f')
            (preKSLeftMulLinear hΓ c g)
        rw [map_add, inner_add_left, inner_add_left, ihf]
        clear ihf
        congr 1
        induction g using Finsupp.induction with
        | zero => simp
        | single_add q w g' _ _ ihg =>
          rcases q with ⟨y, b, η⟩
          change @inner ℂ (PreKS hΓ) _
              (preKSLeftMulLinear hΓ (star c) (ofFinsupp hΓ (Finsupp.single (x, a, ξ) z))) g' =
            @inner ℂ (PreKS hΓ) _ (ofFinsupp hΓ (Finsupp.single (x, a, ξ) z))
              (preKSLeftMulLinear hΓ c g') at ihg
          change @inner ℂ (PreKS hΓ) _
              (preKSLeftMulLinear hΓ (star c) (ofFinsupp hΓ (Finsupp.single (x, a, ξ) z)))
              (ofFinsupp hΓ (Finsupp.single (y, b, η) w) + g') =
            @inner ℂ (PreKS hΓ) _ (ofFinsupp hΓ (Finsupp.single (x, a, ξ) z))
              (preKSLeftMulLinear hΓ c
                (ofFinsupp hΓ (Finsupp.single (y, b, η) w) + g'))
          rw [map_add, inner_add_right, inner_add_right, ihg]
          congr 1
          rw [preKSLeftMulLinear_single, preKSLeftMulLinear_single,
            preKS_inner_single_single, preKS_inner_single_single, star_mul, star_star,
            mul_assoc (star a) c b]

private noncomputable def ksOp {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))}
    (hΓ : IsCompletelyPositiveKernel Γ) (x : Ω) :
    Y →L[ℂ] UniformSpace.Completion (PreKS hΓ) :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ UniformSpace.Completion.coe' (ofFinsupp hΓ (Finsupp.single (x, 1, ξ) 1))
      map_add' := fun ξ₁ ξ₂ ↦ by
        rw [← UniformSpace.Completion.coe_add]
        refine coe_preKS_eq_of_inner_single hΓ fun y b η ↦ ?_
        rw [inner_add_left, preKS_inner_single_single, preKS_inner_single_single,
          preKS_inner_single_single, star_one, one_mul, one_mul, one_mul, one_mul,
          inner_add_left]
      map_smul' := fun c ξ ↦ by
        rw [RingHom.id_apply, ← UniformSpace.Completion.coe_smul]
        refine coe_preKS_eq_of_inner_single hΓ fun y b η ↦ ?_
        rw [inner_smul_left, preKS_inner_single_single, preKS_inner_single_single,
          star_one, one_mul, one_mul, one_mul, inner_smul_left] }
    (Real.sqrt ‖Γ x x 1‖)
    fun ξ ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _), ← RCLike.ofReal_le_ofReal (K := ℂ),
        RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K]
      change ⟪UniformSpace.Completion.coe' (ofFinsupp hΓ (Finsupp.single (x, 1, ξ) 1)),
          UniformSpace.Completion.coe' (ofFinsupp hΓ (Finsupp.single (x, 1, ξ) 1))⟫_ℂ ≤ _
      rw [UniformSpace.Completion.inner_coe, preKS_inner_single_single, star_one, one_mul,
        mul_one, one_mul, star_one]
      have hre : 0 ≤ (⟪ξ, Γ x x 1 ξ⟫_ℂ).re := by simpa using hΓ.re_sum_nonneg ![x] ![1] ![ξ]
      have him : (⟪ξ, Γ x x 1 ξ⟫_ℂ).im = 0 := by simpa using hΓ.im_sum_eq_zero ![x] ![1] ![ξ]
      have heq_norm : ⟪ξ, Γ x x 1 ξ⟫_ℂ = ((‖⟪ξ, Γ x x 1 ξ⟫_ℂ‖ : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [Complex.norm_def, Complex.normSq, him, ← sq, Real.sqrt_sq hre]
        · simp [him]
      rw [heq_norm]
      simp only [← RCLike.ofReal_eq_complex_ofReal]
      rw [RCLike.ofReal_le_ofReal (K := ℂ)]
      calc ‖⟪ξ, Γ x x 1 ξ⟫_ℂ‖
        _ ≤ ‖ξ‖ * ‖Γ x x 1 ξ‖ := norm_inner_le_norm _ _
        _ ≤ ‖ξ‖ * (‖Γ x x 1‖ * ‖ξ‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ = ‖Γ x x 1‖ * ‖ξ‖ ^ 2 := by ring

private lemma ksOp_factor [CompleteSpace Y] {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))}
    (hΓ : IsCompletelyPositiveKernel Γ) (x y : Ω) (a : A) :
    (ksOp hΓ x).adjoint.comp ((ksStarAlgHom hΓ a).comp (ksOp hΓ y)) = Γ x y a := by
  refine ContinuousLinearMap.ext fun η ↦ ext_inner_left ℂ fun ξ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  change ⟪UniformSpace.Completion.coe' (ofFinsupp hΓ (Finsupp.single (x, 1, ξ) 1)),
      (preKSLeftMulCLM hΓ a).completion
        (UniformSpace.Completion.coe' (ofFinsupp hΓ (Finsupp.single (y, 1, η) 1)))⟫_ℂ =
    ⟪ξ, Γ x y a η⟫_ℂ
  rw [ContinuousLinearMap.completion_apply_coe]
  change ⟪UniformSpace.Completion.coe' (ofFinsupp hΓ (Finsupp.single (x, 1, ξ) 1)),
      UniformSpace.Completion.coe'
        (preKSLeftMulLinear hΓ a (ofFinsupp hΓ (Finsupp.single (y, 1, η) 1)))⟫_ℂ =
    ⟪ξ, Γ x y a η⟫_ℂ
  rw [preKSLeftMulLinear_single, UniformSpace.Completion.inner_coe, preKS_inner_single_single,
    star_one, one_mul, star_one, one_mul, one_mul, mul_one]

/-- **Kolmogorov--Stinespring factorization theorem** (Dritschel--McCullough): every completely
positive kernel `Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))` on a unital $C^*$-algebra `A` and Hilbert
space `Y` factors as `Γ x y a = (L x)† ∘L ρ a ∘L L y` for a unital $^*$-homomorphism
`ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)` on a Hilbert space `H` and a map `L : Ω → (Y →L[ℂ] H)`. -/
theorem IsCompletelyPositiveKernel.exists_kolmogorovStinespring [CompleteSpace Y]
    {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))} (hΓ : IsCompletelyPositiveKernel Γ) :
    ∃ (H : Type (max u v w)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (L : Ω → (Y →L[ℂ] H)),
      ∀ (x y : Ω) (a : A), Γ x y a = (L x).adjoint.comp ((ρ a).comp (L y)) :=
  ⟨UniformSpace.Completion (PreKS hΓ), inferInstance, inferInstance, inferInstance,
    ksStarAlgHom hΓ, ksOp hΓ, fun x y a ↦ (ksOp_factor hΓ x y a).symm⟩

/-- Norm bound `‖Γ x y a‖ ≤ √‖Γ x x 1‖ · √‖Γ y y 1‖ · ‖a‖` for any completely positive kernel
on a complete Hilbert space. -/
theorem IsCompletelyPositiveKernel.norm_apply_le [CompleteSpace Y]
    {Γ : Ω → Ω → (A →L[ℂ] (Y →L[ℂ] Y))} (hΓ : IsCompletelyPositiveKernel Γ)
    (x y : Ω) (a : A) :
    ‖Γ x y a‖ ≤ Real.sqrt ‖Γ x x 1‖ * Real.sqrt ‖Γ y y 1‖ * ‖a‖ := by
  obtain ⟨H, _, _, _, ρ, L, hfact⟩ := hΓ.exists_kolmogorovStinespring
  have hdiag (z : Ω) : Real.sqrt ‖Γ z z 1‖ = ‖L z‖ := by
    rw [hfact z z 1, map_one]
    have hcomp : (L z).adjoint.comp ((1 : H →L[ℂ] H).comp (L z)) = (L z).adjoint.comp (L z) := rfl
    rw [hcomp, ContinuousLinearMap.norm_adjoint_comp_self, ← sq,
      Real.sqrt_sq (norm_nonneg _)]
  rw [hdiag x, hdiag y, hfact x y a]
  calc ‖(L x).adjoint.comp ((ρ a).comp (L y))‖
    _ ≤ ‖(L x).adjoint‖ * ‖(ρ a).comp (L y)‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖L x‖ * (‖ρ a‖ * ‖L y‖) := by
      have hadj : ‖(L x).adjoint‖ = ‖L x‖ := LinearIsometryEquiv.norm_map _ _
      rw [hadj]; gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖L x‖ * (‖a‖ * ‖L y‖) := by gcongr; exact starAlgHom_opNorm_le ρ a
    _ = ‖L x‖ * ‖L y‖ * ‖a‖ := by ring

/-- Scalar Kolmogorov--Stinespring factorization theorem: every scalar-functional completely
positive kernel `Γ : Ω → Ω → (A →L[ℂ] ℂ)` factors as `Γ x y a = ⟪v x, ρ a (v y)⟫_ℂ` for a
unital $^*$-homomorphism `ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)` on a Hilbert space `H` and a map
`v : Ω → H`. -/
theorem IsScalarCompletelyPositiveKernel.exists_kolmogorovStinespring
    {Γ : Ω → Ω → (A →L[ℂ] ℂ)} (hΓ : IsScalarCompletelyPositiveKernel Γ) :
    ∃ (H : Type (max u v)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (v : Ω → H),
      ∀ (x y : Ω) (a : A), Γ x y a = ⟪v x, ρ a (v y)⟫_ℂ := by
  have hΓ' := isScalarCompletelyPositiveKernel_iff_isCompletelyPositiveKernel_mul.mp hΓ
  obtain ⟨H, _, _, _, ρ, L, hfact⟩ := hΓ'.exists_kolmogorovStinespring
  refine ⟨H, inferInstance, inferInstance, inferInstance, ρ, fun x ↦ L x (1 : ℂ),
    fun x y a ↦ ?_⟩
  have h1 := congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T (1 : ℂ)) (hfact x y a)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', mul_one] at h1
  calc Γ x y a = ⟪(1 : ℂ), (L x).adjoint (ρ a (L y 1))⟫_ℂ := by rw [h1]; simp
    _ = ⟪L x 1, ρ a (L y 1)⟫_ℂ := ContinuousLinearMap.adjoint_inner_right _ _ _

/-- Norm bound `‖Γ x y a‖ ≤ √‖Γ x x 1‖ · √‖Γ y y 1‖ · ‖a‖` for a scalar completely positive
kernel. -/
theorem IsScalarCompletelyPositiveKernel.norm_apply_le
    {Γ : Ω → Ω → (A →L[ℂ] ℂ)} (hΓ : IsScalarCompletelyPositiveKernel Γ)
    (x y : Ω) (a : A) :
    ‖Γ x y a‖ ≤ Real.sqrt ‖Γ x x 1‖ * Real.sqrt ‖Γ y y 1‖ * ‖a‖ := by
  obtain ⟨H, _, _, _, ρ, v, hfact⟩ := hΓ.exists_kolmogorovStinespring
  have hdiag (z : Ω) : Real.sqrt ‖Γ z z 1‖ = ‖v z‖ := by
    rw [hfact z z 1, map_one]
    have h1 : (1 : H →L[ℂ] H) (v z) = v z := rfl
    rw [h1, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [hdiag x, hdiag y, hfact x y a]
  calc ‖⟪v x, ρ a (v y)⟫_ℂ‖
    _ ≤ ‖v x‖ * ‖ρ a (v y)‖ := norm_inner_le_norm _ _
    _ ≤ ‖v x‖ * (‖ρ a‖ * ‖v y‖) := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖v x‖ * (‖a‖ * ‖v y‖) := by gcongr; exact starAlgHom_opNorm_le ρ a
    _ = ‖v x‖ * ‖v y‖ * ‖a‖ := by ring

end KolmogorovStinespring

section TakesakiFactorization

variable {Ψ : Type*} [TopologicalSpace Ψ]

private noncomputable def evalMatrixStarAlgHom {n : ℕ} (ψ : Ψ) :
    Matrix (Fin n) (Fin n) (Ψ →ᵇ ℂ) →⋆ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun M := M.map (fun g ↦ g ψ)
  map_one' := by ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  map_mul' M N := by ext i j; simp [Matrix.mul_apply]
  map_zero' := by ext i j; simp
  map_add' M N := by ext i j; simp
  commutes' r := by ext i j; by_cases h : i = j <;> simp [h, Algebra.algebraMap_eq_smul_one]
  map_star' M := by ext i j; simp [Matrix.star_apply]

private lemma hermitian_eigenvalue_mem_Icc_entrySum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (k : Fin n) :
    hA.1.eigenvalues k ∈ Set.Icc (0 : ℝ) (∑ i : Fin n, ∑ j : Fin n, ‖A i j‖) := by
  refine ⟨hA.eigenvalues_nonneg k, ?_⟩
  rw [hA.1.eigenvalues_eq k]
  let v : Fin n → ℂ := ⇑(hA.1.eigenvectorBasis k)
  have hv_norm : ‖hA.1.eigenvectorBasis k‖ = 1 := hA.1.eigenvectorBasis.orthonormal.1 k
  have hv_entry (i : Fin n) : ‖v i‖ ≤ 1 := by
    have h1 : ‖v i‖ ≤ ‖hA.1.eigenvectorBasis k‖ := PiLp.norm_apply_le _ i; linarith
  refine (le_trans (le_abs_self _) (Complex.abs_re_le_norm _)).trans ?_
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  calc ‖∑ i : Fin n, ∑ j : Fin n, star (v i) * (A i j * v j)‖
    _ ≤ ∑ i : Fin n, ‖∑ j : Fin n, star (v i) * (A i j * v j)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖star (v i) * (A i j * v j)‖ :=
      Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_mul, norm_mul, norm_star]
      calc ‖v i‖ * (‖A i j‖ * ‖v j‖)
        _ ≤ 1 * (‖A i j‖ * 1) := by
          gcongr
          · exact hv_entry i
          · exact hv_entry j
        _ = ‖A i j‖ := by ring

private lemma hermitian_cfc_entry_norm_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (f : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ k : Fin n, |f (hA.eigenvalues k)| ≤ C) (i j : Fin n) :
    ‖hA.cfc f i j‖ ≤ (n : ℝ) * C := by
  let U := hA.eigenvectorUnitary
  have hU_entry (a b : Fin n) : ‖(U : Matrix (Fin n) (Fin n) ℂ) a b‖ ≤ 1 := by
    have hcol : ∑ r : Fin n,
        star ((U : Matrix (Fin n) (Fin n) ℂ) r b) * (U : Matrix (Fin n) (Fin n) ℂ) r b = 1 := by
      simpa [Matrix.mul_apply, Matrix.star_apply] using
        congrFun (congrFun (Unitary.coe_star_mul_self U) b) b
    have hre : ∑ r : Fin n, ‖(U : Matrix (Fin n) (Fin n) ℂ) r b‖ ^ 2 = 1 := by
      have h2 := congrArg Complex.re hcol
      simp only [Complex.re_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re, Complex.one_re] at h2
      exact h2
    have hsq : ‖(U : Matrix (Fin n) (Fin n) ℂ) a b‖ ^ 2 ≤ 1 := by
      calc ‖(U : Matrix (Fin n) (Fin n) ℂ) a b‖ ^ 2
        _ ≤ ∑ r : Fin n, ‖(U : Matrix (Fin n) (Fin n) ℂ) r b‖ ^ 2 :=
          Finset.single_le_sum (f := fun r ↦ ‖(U : Matrix (Fin n) (Fin n) ℂ) r b‖ ^ 2)
            (fun r _ ↦ sq_nonneg _) (Finset.mem_univ a)
        _ = 1 := hre
    by_contra! hgt
    have hpow : 1 < ‖(U : Matrix (Fin n) (Fin n) ℂ) a b‖ ^ 2 := one_lt_pow₀ hgt (by decide)
    linarith
  have hexp : hA.cfc f i j = ∑ k : Fin n,
      (U : Matrix (Fin n) (Fin n) ℂ) i k *
        ((f (hA.eigenvalues k) : ℂ) * star ((U : Matrix (Fin n) (Fin n) ℂ) j k)) := by
    rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.star_apply, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, U]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp]
  calc ‖∑ k : Fin n, (U : Matrix (Fin n) (Fin n) ℂ) i k *
        ((f (hA.eigenvalues k) : ℂ) * star ((U : Matrix (Fin n) (Fin n) ℂ) j k))‖
    _ ≤ ∑ k : Fin n, ‖(U : Matrix (Fin n) (Fin n) ℂ) i k *
        ((f (hA.eigenvalues k) : ℂ) * star ((U : Matrix (Fin n) (Fin n) ℂ) j k))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _k : Fin n, C := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
      calc ‖(U : Matrix (Fin n) (Fin n) ℂ) i k‖ *
            (|f (hA.eigenvalues k)| * ‖(U : Matrix (Fin n) (Fin n) ℂ) j k‖)
        _ ≤ 1 * (C * 1) := by
          gcongr
          · exact hU_entry i k
          · exact hf k
          · exact hU_entry j k
        _ = C := by ring
    _ = (n : ℝ) * C := by simp

private lemma hermitian_cfc_sub {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    hA.cfc f - hA.cfc g = hA.cfc (fun t ↦ f t - g t) := by
  ext i j
  rw [Matrix.sub_apply, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply,
    Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.star_apply, Function.comp_apply,
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma hermitian_aeval_eq_cfc {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (p : ℝ[X]) :
    Polynomial.aeval A p = hA.cfc (fun t ↦ p.eval t) := by
  have hid : Polynomial.aeval A p =
      Polynomial.aeval (hA.cfcAux (.restrict (spectrum ℝ A) (.id ℝ))) p := by rw [hA.cfcAux_id]
  rw [hid, ← starAlgHom_aeval hA.cfcAux]
  simp only [Matrix.IsHermitian.cfcAux_apply, Matrix.IsHermitian.cfc, Polynomial.aeval_def,
    Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- **Takesaki positive-matrix factorization over $C_b(\Psi)$**: if a matrix
`A : Matrix (Fin n) (Fin n) (Ψ →ᵇ ℂ)` is pointwise positive semidefinite at every `ψ : Ψ`,
then `A = Bᴴ * B` for some `B : Matrix (Fin n) (Fin n) (Ψ →ᵇ ℂ)`. -/
theorem exists_conjTranspose_mul_self_of_forall_posSemidef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Ψ →ᵇ ℂ))
    (hA : ∀ ψ : Ψ, (A.map (fun g ↦ g ψ)).PosSemidef) :
    ∃ B : Matrix (Fin n) (Fin n) (Ψ →ᵇ ℂ), A = Bᴴ * B := by
  let R : ℝ := ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖
  have hpoly : ∀ m : ℕ, ∃ p : ℝ[X],
      ∀ t ∈ Set.Icc (0 : ℝ) R, |p.eval t - Real.sqrt t| < 1 / ((m : ℝ) + 1) :=
    fun m ↦ exists_polynomial_near_of_continuousOn 0 R Real.sqrt
      Real.continuous_sqrt.continuousOn (1 / ((m : ℝ) + 1)) (by positivity)
  choose p hp using hpoly
  let P : ℕ → Matrix (Fin n) (Fin n) (Ψ →ᵇ ℂ) := fun m ↦ Polynomial.aeval A (p m)
  have heval_P (m : ℕ) (ψ : Ψ) :
      evalMatrixStarAlgHom ψ (P m) = (hA ψ).1.cfc (fun t ↦ (p m).eval t) := by
    change evalMatrixStarAlgHom ψ (Polynomial.aeval A (p m)) = _
    rw [starAlgHom_aeval (evalMatrixStarAlgHom ψ)]
    exact hermitian_aeval_eq_cfc (hA ψ).1 (p m)
  have hlam_mem (ψ : Ψ) (k : Fin n) : (hA ψ).1.eigenvalues k ∈ Set.Icc (0 : ℝ) R := by
    have hmem := hermitian_eigenvalue_mem_Icc_entrySum (hA ψ) k
    exact ⟨hmem.1, hmem.2.trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      BoundedContinuousFunction.norm_coe_le_norm (A i j) ψ)⟩
  have hdiff_bound (m₁ m₂ : ℕ) (i j : Fin n) :
      ‖P m₁ i j - P m₂ i j‖ ≤ (n : ℝ) * (1 / ((m₁ : ℝ) + 1) + 1 / ((m₂ : ℝ) + 1)) := by
    rw [BoundedContinuousFunction.norm_le (by positivity)]
    intro ψ
    have hsub : (P m₁ i j - P m₂ i j) ψ =
        (hA ψ).1.cfc (fun t ↦ (p m₁).eval t - (p m₂).eval t) i j := by
      have h1 : (P m₁ i j - P m₂ i j) ψ =
          (evalMatrixStarAlgHom ψ (P m₁) - evalMatrixStarAlgHom ψ (P m₂)) i j := rfl
      rw [h1, heval_P m₁ ψ, heval_P m₂ ψ, hermitian_cfc_sub]
    rw [hsub]
    refine hermitian_cfc_entry_norm_le (hA ψ).1 _ _ (by positivity) (fun k ↦ ?_) i j
    have hk := hlam_mem ψ k
    have h1 := (hp m₁ _ hk).le
    have h2 := (hp m₂ _ hk).le
    have htri := abs_sub_le ((p m₁).eval ((hA ψ).1.eigenvalues k))
      (Real.sqrt ((hA ψ).1.eigenvalues k)) ((p m₂).eval ((hA ψ).1.eigenvalues k))
    rw [abs_sub_comm (Real.sqrt _)] at htri
    linarith
  have hcauchy (i j : Fin n) : CauchySeq (fun m ↦ P m i j) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (n : ℝ) / ε)
    refine ⟨N, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
    rw [dist_eq_norm]
    have hm₁' : (N : ℝ) ≤ (m₁ : ℝ) := Nat.cast_le.mpr hm₁
    have hm₂' : (N : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hm₂
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hb₁ : 1 / ((m₁ : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le hN_pos (by linarith)
    have hb₂ : 1 / ((m₂ : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le hN_pos (by linarith)
    calc ‖P m₁ i j - P m₂ i j‖
      _ ≤ (n : ℝ) * (1 / ((m₁ : ℝ) + 1) + 1 / ((m₂ : ℝ) + 1)) := hdiff_bound m₁ m₂ i j
      _ ≤ (n : ℝ) * (1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1)) := by gcongr
      _ = (2 * (n : ℝ)) / ((N : ℝ) + 1) := by ring
      _ < ε := by rw [div_lt_iff₀ hN_pos]; have hmul := (div_lt_iff₀ hε).mp hN; linarith
  choose B hB using fun i j ↦ cauchySeq_tendsto_of_complete (hcauchy i j)
  refine ⟨Matrix.of B, ?_⟩
  ext i j ψ
  have hB_eval (a b : Fin n) :
      Tendsto (fun m ↦ (P m a b) ψ) atTop (𝓝 ((Matrix.of B a b) ψ)) :=
    ((continuous_apply ψ).comp BoundedContinuousFunction.continuous_coe).continuousAt.tendsto.comp
      (hB a b)
  have hcfc_eval (a b : Fin n) :
      Tendsto (fun m ↦ (P m a b) ψ) atTop (𝓝 ((hA ψ).1.cfc Real.sqrt a b)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((n : ℝ) / ε)
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub : (P m a b) ψ - (hA ψ).1.cfc Real.sqrt a b =
        (hA ψ).1.cfc (fun t ↦ (p m).eval t - Real.sqrt t) a b := by
      have h1 : (P m a b) ψ = (evalMatrixStarAlgHom ψ (P m)) a b := rfl
      rw [h1, heval_P m ψ, ← Matrix.sub_apply, hermitian_cfc_sub]
    rw [hsub]
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hbound := hermitian_cfc_entry_norm_le (hA ψ).1 (fun t ↦ (p m).eval t - Real.sqrt t)
      (1 / ((m : ℝ) + 1)) (by positivity) (fun k ↦ (hp m _ (hlam_mem ψ k)).le) a b
    have hm' : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    calc ‖(hA ψ).1.cfc (fun t ↦ (p m).eval t - Real.sqrt t) a b‖
      _ ≤ (n : ℝ) * (1 / ((m : ℝ) + 1)) := hbound
      _ = (n : ℝ) / ((m : ℝ) + 1) := by ring
      _ < ε := by
        rw [div_lt_iff₀ hm_pos]
        have hmul := (div_lt_iff₀ hε).mp hN
        have hNε : (N : ℝ) * ε ≤ (m : ℝ) * ε := mul_le_mul_of_nonneg_right hm' hε.le
        linarith
  have hmat_eq : evalMatrixStarAlgHom ψ (Matrix.of B) = (hA ψ).1.cfc Real.sqrt := by
    ext a b; exact tendsto_nhds_unique (hB_eval a b) (hcfc_eval a b)
  have hsq : (hA ψ).1.cfc Real.sqrt * (hA ψ).1.cfc Real.sqrt = A.map (fun g ↦ g ψ) := by
    ext a b
    simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    have hmul4 :
        (hA ψ).1.eigenvectorUnitary.1 *
            Matrix.diagonal (RCLike.ofReal ∘ Real.sqrt ∘ (hA ψ).1.eigenvalues) *
            star (hA ψ).1.eigenvectorUnitary.1 *
          ((hA ψ).1.eigenvectorUnitary.1 *
            Matrix.diagonal (RCLike.ofReal ∘ Real.sqrt ∘ (hA ψ).1.eigenvalues) *
            star (hA ψ).1.eigenvectorUnitary.1) =
        (hA ψ).1.eigenvectorUnitary.1 *
          (Matrix.diagonal (RCLike.ofReal ∘ Real.sqrt ∘ (hA ψ).1.eigenvalues) *
            Matrix.diagonal (RCLike.ofReal ∘ Real.sqrt ∘ (hA ψ).1.eigenvalues)) *
          star (hA ψ).1.eigenvectorUnitary.1 := by
      have hU : star (hA ψ).1.eigenvectorUnitary.1 * (hA ψ).1.eigenvectorUnitary.1 = 1 :=
        Unitary.coe_star_mul_self _
      calc _ = (hA ψ).1.eigenvectorUnitary.1 *
              (Matrix.diagonal (RCLike.ofReal ∘ Real.sqrt ∘ (hA ψ).1.eigenvalues) *
                ((star (hA ψ).1.eigenvectorUnitary.1 * (hA ψ).1.eigenvectorUnitary.1) *
                  (Matrix.diagonal (RCLike.ofReal ∘ Real.sqrt ∘ (hA ψ).1.eigenvalues) *
                    star (hA ψ).1.eigenvectorUnitary.1))) := by simp only [mul_assoc]
        _ = (hA ψ).1.eigenvectorUnitary.1 *
              (Matrix.diagonal (RCLike.ofReal ∘ Real.sqrt ∘ (hA ψ).1.eigenvalues) *
                (Matrix.diagonal (RCLike.ofReal ∘ Real.sqrt ∘ (hA ψ).1.eigenvalues) *
                  star (hA ψ).1.eigenvectorUnitary.1)) := by rw [hU, one_mul]
        _ = _ := by simp only [mul_assoc]
    have hdiag :
        Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ Real.sqrt ∘ (hA ψ).1.eigenvalues) *
          Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ Real.sqrt ∘ (hA ψ).1.eigenvalues) =
        Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ (hA ψ).1.eigenvalues) := by
      ext r c
      by_cases hrc : r = c
      · subst hrc
        simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Function.comp_apply,
          RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt ((hA ψ).eigenvalues_nonneg r)]
      · simp [hrc]
    rw [hmul4, hdiag]
    conv_rhs => rw [(hA ψ).1.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
  have hprod : evalMatrixStarAlgHom ψ ((Matrix.of B)ᴴ * Matrix.of B) =
      evalMatrixStarAlgHom ψ A := by
    rw [map_mul, ← Matrix.star_eq_conjTranspose, map_star, hmat_eq]
    have hsa : star ((hA ψ).1.cfc Real.sqrt) = (hA ψ).1.cfc Real.sqrt := by
      simp only [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_mul, star_star,
        mul_assoc]
      congr 2; ext r c
      by_cases hrc : r = c
      · simp [Matrix.star_apply, hrc]
      · simp [Matrix.star_apply, hrc, Ne.symm hrc]
    rw [hsa, hsq]; rfl
  exact (congrFun (congrFun hprod i) j).symm

/-- Entrywise form of Takesaki's positive-matrix factorization over $C_b(\Psi)$:
`A i j = ∑ k, star (B k i) * B k j` for all `i, j : Fin n`. -/
theorem exists_entrywise_sum_star_mul_of_forall_posSemidef {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Ψ →ᵇ ℂ))
    (hA : ∀ ψ : Ψ, (A.map (fun g ↦ g ψ)).PosSemidef) :
    ∃ B : Matrix (Fin n) (Fin n) (Ψ →ᵇ ℂ),
      ∀ i j : Fin n, A i j = ∑ k : Fin n, star (B k i) * B k j := by
  obtain ⟨B, hB⟩ := exists_conjTranspose_mul_self_of_forall_posSemidef A hA
  refine ⟨B, fun i j ↦ ?_⟩
  have h1 := congrFun (congrFun hB i) j
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h1

end TakesakiFactorization

end PaperLib.SchurAgler
