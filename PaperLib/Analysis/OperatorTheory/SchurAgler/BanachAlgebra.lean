/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorTheory.SchurAgler.Defs

/-!
# Banach Space and Unital Banach Algebra Structure of $\Psi$-Multipliers

Norm properties, infimum attainment, and complete normed algebraic structures for operator-valued
and scalar-valued $H^\infty_\Psi$-multipliers on a domain `Ω : Type*` with test-function family
`Ψ : Set (Ω → ℂ)`:

1. **Attainment of `psiNorm` and `scalarPsiNorm`**: `IsInPsiMultiplier.psiNorm_nonneg`,
   `IsInPsiMultiplier.has_psiNorm`, `IsInScalarPsiMultiplier.scalarPsiNorm_nonneg`,
   `IsInScalarPsiMultiplier.has_scalarPsiNorm`, and the unit-ball characterizations
   `isSchurAgler_iff_isInPsiMultiplier_and_psiNorm_le_one` and
   `isScalarSchurAgler_iff_isInScalarPsiMultiplier_and_scalarPsiNorm_le_one`.
2. **Pointwise norm domination**: `IsInPsiMultiplier.norm_apply_le_psiNorm` and
   `IsInScalarPsiMultiplier.norm_apply_le_scalarPsiNorm`.
3. **Norm axioms and product bounds**: `psiNorm_zero`,
   `IsInPsiMultiplier.eq_zero_of_psiNorm_eq_zero`, `IsInPsiMultiplier.smul`, `psiNorm_smul`,
   `IsInPsiMultiplier.add`, `psiNorm_add_le`, `IsInPsiMultiplier.comp`, `psiNorm_comp_le`,
   `IsInScalarPsiMultiplier.mul`, `scalarPsiNorm_mul_le`, `isInScalarPsiMultiplier_one`,
   `scalarPsiNorm_one_le`, and `scalarPsiNorm_le_one_of_mem`.
4. **Bundled Banach space and unital Banach algebras**: `PsiMultiplierSpace Ψ U Y` as a complex
   Banach space, `PsiEndoMultiplierAlgebra Ψ Y` as a unital complex Banach algebra with unit norm
   `1` when `[Nontrivial Y] [Nonempty Ω]`, and `ScalarPsiMultiplierAlgebra Ψ` as a commutative
   unital complex Banach algebra containing `ofTestFun hψ` for every `ψ ∈ Ψ`.

## Main declarations

* `PaperLib.SchurAgler.IsInPsiMultiplier.has_psiNorm`,
  `PaperLib.SchurAgler.IsInPsiMultiplier.psiNorm_nonneg`
* `PaperLib.SchurAgler.IsInScalarPsiMultiplier.has_scalarPsiNorm`,
  `PaperLib.SchurAgler.IsInScalarPsiMultiplier.scalarPsiNorm_nonneg`
* `PaperLib.SchurAgler.isSchurAgler_iff_isInPsiMultiplier_and_psiNorm_le_one`,
  `PaperLib.SchurAgler.isScalarSchurAgler_iff_isInScalarPsiMultiplier_and_scalarPsiNorm_le_one`
* `PaperLib.SchurAgler.IsInPsiMultiplier.norm_apply_le_psiNorm`,
  `PaperLib.SchurAgler.IsInScalarPsiMultiplier.norm_apply_le_scalarPsiNorm`
* `PaperLib.SchurAgler.psiNorm_zero`, `PaperLib.SchurAgler.psiNorm_smul`,
  `PaperLib.SchurAgler.psiNorm_add_le`, `PaperLib.SchurAgler.psiNorm_comp_le`,
  `PaperLib.SchurAgler.scalarPsiNorm_mul_le`, `PaperLib.SchurAgler.scalarPsiNorm_one_le`,
  `PaperLib.SchurAgler.scalarPsiNorm_le_one_of_mem`
* `PaperLib.SchurAgler.PsiMultiplierSpace`, `PaperLib.SchurAgler.PsiEndoMultiplierAlgebra`,
  `PaperLib.SchurAgler.ScalarPsiMultiplierAlgebra`,
  `PaperLib.SchurAgler.ScalarPsiMultiplierAlgebra.ofTestFun`
-/

public section

namespace PaperLib.SchurAgler

open Complex ContinuousLinearMap Filter InnerProductSpace Topology
open scoped BoundedContinuousFunction ComplexOrder InnerProduct TensorProduct

section NormAttainment

variable {Ω U Y : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- Nonnegativity of `psiNorm Ψ f` for every `f ∈ H^∞_Ψ(U, Y)`. -/
theorem IsInPsiMultiplier.psiNorm_nonneg {Ψ : Set (Ω → ℂ)} {f : Ω → (U →L[ℂ] Y)}
    (hf : IsInPsiMultiplier Ψ f) : 0 ≤ psiNorm Ψ f := by
  rw [psiNorm_def]
  exact le_csInf ((isInPsiMultiplier_iff).mp hf) fun _ hM ↦ hM.1

/-- Upper bound `psiNorm Ψ f ≤ M` from any admissible nonnegative constant `M`. -/
theorem psiNorm_le_of_bound {Ψ : Set (Ω → ℂ)} {f : Ω → (U →L[ℂ] Y)} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd
        (fun x y ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - (f x).comp (f y).adjoint) K)) :
    psiNorm Ψ f ≤ M := by
  rw [psiNorm_def]
  exact csInf_le ⟨0, fun _ hN ↦ hN.1⟩ ⟨hM, hb⟩

/-- Attainment of the infimum in `psiNorm Ψ f`: for `f ∈ H^∞_Ψ(U, Y)`, the defining kernel
positivity holds at `M = psiNorm Ψ f`. -/
theorem IsInPsiMultiplier.has_psiNorm {Ψ : Set (Ω → ℂ)} {f : Ω → (U →L[ℂ] Y)}
    (hf : IsInPsiMultiplier Ψ f) :
    ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd
        (fun x y ↦ (psiNorm Ψ f ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y -
          (f x).comp (f y).adjoint) K) := by
  let S : Set ℝ := {M : ℝ | 0 ≤ M ∧ ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
    IsPosKernel (schurTensorProd
      (fun x y ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - (f x).comp (f y).adjoint) K)}
  have hne : S.Nonempty := (isInPsiMultiplier_iff).mp hf
  have hbdd : BddBelow S := ⟨0, fun _ hM ↦ hM.1⟩
  have hclosed : IsClosed S := by
    have hS : S = {M : ℝ | 0 ≤ M} ∩
        ⋂ (K : Ω → Ω → (Y →L[ℂ] Y)) (_ : IsAdmissibleKernel Ψ K) (n : ℕ) (x : Fin n → Ω)
          (ξ : Fin n → HilbertTensor ℂ Y Y),
          {M : ℝ | (0 : ℂ) ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, schurTensorProd
            (fun a b ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - (f a).comp (f b).adjoint)
              K (x i) (x j) (ξ j)⟫_ℂ} := by
      ext M
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, isPosKernel_iff]
    rw [hS]
    refine IsClosed.inter (isClosed_le continuous_const continuous_id) ?_
    refine isClosed_iInter fun K ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun n ↦
      isClosed_iInter fun x ↦ isClosed_iInter fun ξ ↦ ?_
    let A : ℂ := ∑ i : Fin n, ∑ j : Fin n, ⟪ξ i,
      schurTensorProd (fun _ _ ↦ ContinuousLinearMap.id ℂ Y) K (x i) (x j) (ξ j)⟫_ℂ
    let B : ℂ := ∑ i : Fin n, ∑ j : Fin n, ⟪ξ i,
      schurTensorProd (fun a b ↦ (f a).comp (f b).adjoint) K (x i) (x j) (ξ j)⟫_ℂ
    have hformula : ∀ M : ℝ, (∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, schurTensorProd
        (fun a b ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - (f a).comp (f b).adjoint)
          K (x i) (x j) (ξ j)⟫_ℂ) = (M ^ 2 : ℂ) * A - B := by
      intro M
      have hterm : ∀ i j : Fin n, ⟪ξ i, schurTensorProd
          (fun a b ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - (f a).comp (f b).adjoint)
            K (x i) (x j) (ξ j)⟫_ℂ =
          (M ^ 2 : ℂ) * ⟪ξ i, schurTensorProd (fun _ _ ↦ ContinuousLinearMap.id ℂ Y)
            K (x i) (x j) (ξ j)⟫_ℂ -
          ⟪ξ i, schurTensorProd (fun a b ↦ (f a).comp (f b).adjoint)
            K (x i) (x j) (ξ j)⟫_ℂ := by
        intro i j
        have hker : schurTensorProd
            (fun a b ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - (f a).comp (f b).adjoint)
              K (x i) (x j) =
            (M ^ 2 : ℂ) • schurTensorProd (fun _ _ ↦ ContinuousLinearMap.id ℂ Y) K (x i) (x j) -
              schurTensorProd (fun a b ↦ (f a).comp (f b).adjoint) K (x i) (x j) := by
          have hsub : (fun a b ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y -
              (f a).comp (f b).adjoint) =
              fun a b ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y +
                (-1 : ℂ) • (f a).comp (f b).adjoint := by
            funext a b; simp [sub_eq_add_neg]
          rw [hsub, schurTensorProd_add_left, schurTensorProd_smul_left, schurTensorProd_smul_left]
          simp [sub_eq_add_neg]
        rw [hker, sub_apply, smul_apply, inner_sub_right, inner_smul_right]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    have hset : {M : ℝ | (0 : ℂ) ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪ξ i, schurTensorProd
        (fun a b ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - (f a).comp (f b).adjoint)
          K (x i) (x j) (ξ j)⟫_ℂ} =
        {M : ℝ | 0 ≤ M ^ 2 * A.re - B.re} ∩ {M : ℝ | M ^ 2 * A.im - B.im = 0} := by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      rw [hformula M, Complex.le_def, Complex.zero_re, Complex.zero_im, eq_comm]
      simp [← Complex.ofReal_pow]
    rw [hset]
    exact IsClosed.inter
      (isClosed_le continuous_const (by fun_prop))
      (isClosed_eq (by fun_prop) continuous_const)
  rw [psiNorm_def]
  exact (hclosed.csInf_mem hne hbdd).2

/-- Monotonicity of the multiplier kernel positivity for any `M ≥ psiNorm Ψ f`. -/
theorem IsInPsiMultiplier.posKernel_of_psiNorm_le {Ψ : Set (Ω → ℂ)} {f : Ω → (U →L[ℂ] Y)}
    (hf : IsInPsiMultiplier Ψ f) {M : ℝ} (hM : psiNorm Ψ f ≤ M) :
    ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd
        (fun x y ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - (f x).comp (f y).adjoint) K) := by
  intro K hK
  have hdiff : 0 ≤ M ^ 2 - psiNorm Ψ f ^ 2 := by
    nlinarith [hf.psiNorm_nonneg]
  have hid : schurTensorProd
      (fun x y ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - (f x).comp (f y).adjoint) K =
      fun x y ↦ schurTensorProd
        (fun a b ↦ (psiNorm Ψ f ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y -
          (f a).comp (f b).adjoint) K x y +
        ((M ^ 2 - psiNorm Ψ f ^ 2 : ℝ) : ℂ) •
          schurTensorProd (fun _ _ ↦ ContinuousLinearMap.id ℂ Y) K x y := by
    ext x y
    rw [← schurTensorProd_smul_left, ← schurTensorProd_add_left]
    congr 2
    funext a b
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_sub, sub_smul]
    abel
  rw [hid]
  exact (hf.has_psiNorm K hK).add
    ((isPosKernel_const_id.schurTensorProd hK.1).smul_real hdiff)

/-- Nonnegativity of `scalarPsiNorm Ψ φ` for every `φ ∈ H^∞_Ψ(ℂ)`. -/
theorem IsInScalarPsiMultiplier.scalarPsiNorm_nonneg {Ψ : Set (Ω → ℂ)} {φ : Ω → ℂ}
    (hφ : IsInScalarPsiMultiplier Ψ φ) : 0 ≤ scalarPsiNorm Ψ φ := by
  rw [scalarPsiNorm_def]
  exact le_csInf ((isInScalarPsiMultiplier_iff).mp hφ) fun _ hM ↦ hM.1

/-- Upper bound `scalarPsiNorm Ψ φ ≤ M` from any admissible nonnegative constant `M`. -/
theorem scalarPsiNorm_le_of_bound {Ψ : Set (Ω → ℂ)} {φ : Ω → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ (k : Ω → Ω → ℂ), IsScalarAdmissibleKernel Ψ k →
      IsScalarPosKernel (fun x y ↦ ((M ^ 2 : ℂ) - φ x * star (φ y)) * k x y)) :
    scalarPsiNorm Ψ φ ≤ M := by
  rw [scalarPsiNorm_def]
  exact csInf_le ⟨0, fun _ hN ↦ hN.1⟩ ⟨hM, hb⟩

private lemma mul_adjoint_eq (c : ℂ) :
    (ContinuousLinearMap.mul ℂ ℂ c).adjoint = ContinuousLinearMap.mul ℂ ℂ (star c) := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp [ContinuousLinearMap.mul_apply']
  ring

/-- Attainment of the infimum in `scalarPsiNorm Ψ φ`: for `φ ∈ H^∞_Ψ(ℂ)`, the defining kernel
positivity holds at `M = scalarPsiNorm Ψ φ`. -/
theorem IsInScalarPsiMultiplier.has_scalarPsiNorm {Ψ : Set (Ω → ℂ)} {φ : Ω → ℂ}
    (hφ : IsInScalarPsiMultiplier Ψ φ) :
    ∀ (k : Ω → Ω → ℂ), IsScalarAdmissibleKernel Ψ k →
      IsScalarPosKernel (fun x y ↦ ((scalarPsiNorm Ψ φ ^ 2 : ℂ) - φ x * star (φ y)) * k x y) := by
  intro k hk
  have hop := (isInScalarPsiMultiplier_iff_isInPsiMultiplier_mul.mp hφ).has_psiNorm
    (fun x y ↦ ContinuousLinearMap.mul ℂ ℂ (k x y))
    (isScalarAdmissibleKernel_iff_isAdmissibleKernel_mul.mp hk)
  rw [← scalarPsiNorm_eq_psiNorm_mul] at hop
  rw [← isPosKernel_schurTensorProd_mul_iff]
  have heq : schurTensorProd
      (fun x y ↦ ContinuousLinearMap.mul ℂ ℂ
        ((scalarPsiNorm Ψ φ ^ 2 : ℂ) - φ x * star (φ y)))
      (fun x y ↦ ContinuousLinearMap.mul ℂ ℂ (k x y)) =
      schurTensorProd
        (fun x y ↦ (scalarPsiNorm Ψ φ ^ 2 : ℂ) • ContinuousLinearMap.id ℂ ℂ -
          (ContinuousLinearMap.mul ℂ ℂ (φ x)).comp
            (ContinuousLinearMap.mul ℂ ℂ (φ y)).adjoint)
        (fun x y ↦ ContinuousLinearMap.mul ℂ ℂ (k x y)) := by
    funext x y
    rw [schurTensorProd_def, schurTensorProd_def]
    congr 1
    ext1
    simp [ContinuousLinearMap.mul_apply', mul_adjoint_eq]
  exact heq ▸ hop

/-- Monotonicity of the scalar multiplier kernel positivity for any `M ≥ scalarPsiNorm Ψ φ`. -/
theorem IsInScalarPsiMultiplier.posKernel_of_scalarPsiNorm_le {Ψ : Set (Ω → ℂ)} {φ : Ω → ℂ}
    (hφ : IsInScalarPsiMultiplier Ψ φ) {M : ℝ} (hM : scalarPsiNorm Ψ φ ≤ M) :
    ∀ (k : Ω → Ω → ℂ), IsScalarAdmissibleKernel Ψ k →
      IsScalarPosKernel (fun x y ↦ ((M ^ 2 : ℂ) - φ x * star (φ y)) * k x y) := by
  intro k hk
  have hdiff : 0 ≤ M ^ 2 - scalarPsiNorm Ψ φ ^ 2 := by
    nlinarith [hφ.scalarPsiNorm_nonneg]
  have heq : (fun x y ↦ ((M ^ 2 : ℂ) - φ x * star (φ y)) * k x y) =
      fun x y ↦ ((scalarPsiNorm Ψ φ ^ 2 : ℂ) - φ x * star (φ y)) * k x y +
        ((M ^ 2 - scalarPsiNorm Ψ φ ^ 2 : ℝ) : ℂ) * k x y := by
    funext x y
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_sub]
    ring
  rw [heq]
  exact (hφ.has_scalarPsiNorm k hk).add (hk.1.smul_real hdiff)

/-- Unit-ball characterization of the `Ψ`-Schur--Agler class `SA_Ψ(U, Y)`. -/
theorem isSchurAgler_iff_isInPsiMultiplier_and_psiNorm_le_one {Ψ : Set (Ω → ℂ)}
    {f : Ω → (U →L[ℂ] Y)} :
    IsSchurAgler Ψ f ↔ IsInPsiMultiplier Ψ f ∧ psiNorm Ψ f ≤ 1 := by
  refine ⟨fun hf ↦ ⟨hf.isInPsiMultiplier,
      psiNorm_le_of_bound zero_le_one (by simpa using isSchurAgler_iff.mp hf)⟩,
    fun ⟨hf, hle⟩ ↦ ?_⟩
  rw [isSchurAgler_iff]
  simpa using hf.posKernel_of_psiNorm_le hle

/-- Unit-ball characterization of the scalar `Ψ`-Schur--Agler class `SA_Ψ(ℂ)`. -/
theorem isScalarSchurAgler_iff_isInScalarPsiMultiplier_and_scalarPsiNorm_le_one
    {Ψ : Set (Ω → ℂ)} {φ : Ω → ℂ} :
    IsScalarSchurAgler Ψ φ ↔ IsInScalarPsiMultiplier Ψ φ ∧ scalarPsiNorm Ψ φ ≤ 1 := by
  refine ⟨fun hφ ↦ ⟨hφ.isInScalarPsiMultiplier,
      scalarPsiNorm_le_of_bound zero_le_one (by simpa using isScalarSchurAgler_iff.mp hφ)⟩,
    fun ⟨hφ, hle⟩ ↦ ?_⟩
  rw [isScalarSchurAgler_iff]
  simpa using hφ.posKernel_of_scalarPsiNorm_le hle

end NormAttainment

section PointwiseAndNormAxioms

variable {Ω U V Y : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- Pointwise operator-norm bound `‖f x‖ ≤ psiNorm Ψ f` for every `f ∈ H^∞_Ψ(U, Y)`. -/
theorem IsInPsiMultiplier.norm_apply_le_psiNorm {Ψ : Set (Ω → ℂ)}
    (hΨ : IsTestFunctionFamily Ψ) {f : Ω → (U →L[ℂ] Y)}
    (hf : IsInPsiMultiplier Ψ f) (x : Ω) :
    ‖f x‖ ≤ psiNorm Ψ f := by
  rcases subsingleton_or_nontrivial Y with hY | _
  · rw [Subsingleton.elim (f x) 0, norm_zero]
    exact hf.psiNorm_nonneg
  · obtain ⟨y₀, hy₀⟩ := exists_ne (0 : Y)
    let e : Y := ‖y₀‖⁻¹ • y₀
    have he : ‖e‖ = 1 := norm_smul_inv_norm hy₀
    let K : Ω → Ω → (Y →L[ℂ] Y) := fun a b ↦ diracKernel x a b • ContinuousLinearMap.id ℂ Y
    have hK : IsAdmissibleKernel Ψ K := (isScalarAdmissibleKernel_dirac hΨ x).smul_id
    have hpos := hf.has_psiNorm K hK
    rw [← ContinuousLinearMap.adjoint.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _ hf.psiNorm_nonneg fun y ↦ ?_
    have h1 := hpos 1 ![x] ![HilbertTensor.tmul ℂ y e]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, schurTensorProd_tmul,
      HilbertTensor.inner_tmul, K, diracKernel_self, one_smul, ContinuousLinearMap.id_apply,
      inner_self_eq_norm_sq_to_K, he] at h1
    rw [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_right, inner_smul_right,
      ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq_to_K] at h1
    rw [Complex.le_def, Complex.zero_re] at h1
    have hre : 0 ≤ psiNorm Ψ f ^ 2 * ‖y‖ ^ 2 - ‖(f x).adjoint y‖ ^ 2 := by
      simpa [← Complex.ofReal_pow] using h1.1
    have hsq : ‖(f x).adjoint y‖ ^ 2 ≤ (psiNorm Ψ f * ‖y‖) ^ 2 := by
      linarith only [hre, show (psiNorm Ψ f * ‖y‖) ^ 2 = psiNorm Ψ f ^ 2 * ‖y‖ ^ 2 by ring]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hf.psiNorm_nonneg (norm_nonneg _))).mp hsq

/-- Pointwise modulus bound `‖φ x‖ ≤ scalarPsiNorm Ψ φ` for every `φ ∈ H^∞_Ψ(ℂ)`. -/
theorem IsInScalarPsiMultiplier.norm_apply_le_scalarPsiNorm {Ψ : Set (Ω → ℂ)}
    (hΨ : IsTestFunctionFamily Ψ) {φ : Ω → ℂ}
    (hφ : IsInScalarPsiMultiplier Ψ φ) (x : Ω) :
    ‖φ x‖ ≤ scalarPsiNorm Ψ φ := by
  have hop := (isInScalarPsiMultiplier_iff_isInPsiMultiplier_mul.mp hφ).norm_apply_le_psiNorm hΨ x
  rw [← scalarPsiNorm_eq_psiNorm_mul] at hop
  simpa using hop

/-- The zero multiplier has `psiNorm` equal to `0`. -/
@[simp]
theorem psiNorm_zero (Ψ : Set (Ω → ℂ)) :
    psiNorm Ψ (fun _ : Ω ↦ (0 : U →L[ℂ] Y)) = 0 :=
  le_antisymm
    (psiNorm_le_of_bound le_rfl fun K _ ↦ by
      have heq : schurTensorProd (fun (_ _ : Ω) ↦ ((0 : ℝ) ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y -
          ((0 : U →L[ℂ] Y)).comp (0 : U →L[ℂ] Y).adjoint) K = fun _ _ ↦ 0 := by
        funext x y; simp [schurTensorProd_def]
      rw [heq]; exact isPosKernel_zero)
    (isInPsiMultiplier_zero Ψ).psiNorm_nonneg

/-- The zero multiplier `(0 : Ω → (U →L[ℂ] Y))` has `psiNorm` equal to `0`. -/
@[simp]
theorem psiNorm_zero' (Ψ : Set (Ω → ℂ)) :
    psiNorm Ψ (0 : Ω → (U →L[ℂ] Y)) = 0 :=
  psiNorm_zero Ψ

/-- Definiteness of `psiNorm`: if `f ∈ H^∞_Ψ(U, Y)` satisfies `psiNorm Ψ f = 0`, then `f = 0`. -/
theorem IsInPsiMultiplier.eq_zero_of_psiNorm_eq_zero {Ψ : Set (Ω → ℂ)}
    (hΨ : IsTestFunctionFamily Ψ) {f : Ω → (U →L[ℂ] Y)}
    (hf : IsInPsiMultiplier Ψ f) (h0 : psiNorm Ψ f = 0) :
    f = 0 := by
  funext x
  apply norm_le_zero_iff.mp
  rw [← h0]
  exact hf.norm_apply_le_psiNorm hΨ x

private lemma smul_kernel_bound {Ψ : Set (Ω → ℂ)} (c : ℂ) (f : Ω → (U →L[ℂ] Y)) (M : ℝ)
    (hb : ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd
        (fun x y ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - (f x).comp (f y).adjoint) K)) :
    ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd
        (fun x y ↦ (((‖c‖ * M : ℝ) : ℂ) ^ 2) • ContinuousLinearMap.id ℂ Y -
          ((fun z ↦ c • f z) x).comp ((fun z ↦ c • f z) y).adjoint) K) := by
  intro K hK
  have heq : schurTensorProd
      (fun x y ↦ (((‖c‖ * M : ℝ) : ℂ) ^ 2) • ContinuousLinearMap.id ℂ Y -
        ((fun z ↦ c • f z) x).comp ((fun z ↦ c • f z) y).adjoint) K =
      fun x y ↦ ((‖c‖ ^ 2 : ℝ) : ℂ) • schurTensorProd
        (fun a b ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y -
          (f a).comp (f b).adjoint) K x y := by
    ext x y
    rw [← schurTensorProd_smul_left]
    congr 2
    funext a b
    dsimp only
    rw [Complex.ofReal_mul, mul_pow, map_smulₛₗ ContinuousLinearMap.adjoint,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
      Complex.mul_conj', ← Complex.ofReal_pow, smul_sub, smul_smul]
  rw [heq]
  exact (hb K hK).smul_real (sq_nonneg ‖c‖)

/-- Scalar multiplication closure of `H^∞_Ψ(U, Y)`. -/
theorem IsInPsiMultiplier.smul {Ψ : Set (Ω → ℂ)} (c : ℂ) {f : Ω → (U →L[ℂ] Y)}
    (hf : IsInPsiMultiplier Ψ f) :
    IsInPsiMultiplier Ψ (fun x ↦ c • f x) := by
  have hM0 : 0 ≤ psiNorm Ψ f := hf.psiNorm_nonneg
  have hMpos := hf.has_psiNorm
  generalize psiNorm Ψ f = M at hM0 hMpos
  exact ⟨‖c‖ * M, mul_nonneg (norm_nonneg c) hM0, smul_kernel_bound c f M hMpos⟩

private lemma psiNorm_eq_zero_of_notMem {Ψ : Set (Ω → ℂ)} {f : Ω → (U →L[ℂ] Y)}
    (hf : ¬ IsInPsiMultiplier Ψ f) : psiNorm Ψ f = 0 := by
  rw [psiNorm_def]
  have hempty : {M : ℝ | 0 ≤ M ∧ ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd
        (fun x y ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y -
          (f x).comp (f y).adjoint) K)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun M hM ↦ hf ⟨M, hM⟩
  rw [hempty, Real.sInf_empty]

/-- Absolute homogeneity `psiNorm Ψ (c • f) = ‖c‖ * psiNorm Ψ f`. -/
theorem psiNorm_smul (Ψ : Set (Ω → ℂ)) (c : ℂ) (f : Ω → (U →L[ℂ] Y)) :
    psiNorm Ψ (fun x ↦ c • f x) = ‖c‖ * psiNorm Ψ f := by
  by_cases hc : c = 0
  · subst hc
    simp
  · by_cases hf : IsInPsiMultiplier Ψ f
    · have hM0 : 0 ≤ psiNorm Ψ f := hf.psiNorm_nonneg
      have hMpos := hf.has_psiNorm
      have hcf := hf.smul c
      have hN0 : 0 ≤ psiNorm Ψ (fun x ↦ c • f x) := hcf.psiNorm_nonneg
      have hNpos := hcf.has_psiNorm
      have hle1 : psiNorm Ψ (fun x ↦ c • f x) ≤ ‖c‖ * psiNorm Ψ f := by
        generalize psiNorm Ψ f = M at hM0 hMpos
        exact psiNorm_le_of_bound (f := fun x ↦ c • f x) (mul_nonneg (norm_nonneg c) hM0)
          (smul_kernel_bound c f M hMpos)
      have hinv : psiNorm Ψ (fun x ↦ c⁻¹ • (c • f x)) ≤
          ‖c⁻¹‖ * psiNorm Ψ (fun x ↦ c • f x) := by
        generalize psiNorm Ψ (fun x ↦ c • f x) = N at hN0 hNpos
        exact psiNorm_le_of_bound (f := fun x ↦ c⁻¹ • (c • f x))
          (mul_nonneg (norm_nonneg c⁻¹) hN0)
          (smul_kernel_bound c⁻¹ (fun x ↦ c • f x) N hNpos)
      have hfinv : (fun x ↦ c⁻¹ • (c • f x)) = f := by
        funext x; rw [inv_smul_smul₀ hc]
      rw [hfinv, norm_inv] at hinv
      have hmul := mul_le_mul_of_nonneg_left hinv (norm_pos_iff.mpr hc).le
      rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul] at hmul
      exact le_antisymm hle1 hmul
    · have hnot : ¬ IsInPsiMultiplier Ψ (fun x ↦ c • f x) := by
        intro hcf
        have hfinv : (fun x ↦ c⁻¹ • (c • f x)) = f := by
          funext x; rw [inv_smul_smul₀ hc]
        exact hf (hfinv ▸ hcf.smul c⁻¹)
      rw [psiNorm_eq_zero_of_notMem hnot, psiNorm_eq_zero_of_notMem hf, mul_zero]

private lemma convex_op_identity
    (A₁ A₂ B₁ B₂ : U →L[ℂ] Y) {M N : ℝ} (hM : 0 < M) (hN : 0 < N) :
    let t : ℝ := M / (M + N)
    let h₁ : U →L[ℂ] Y := (Real.sqrt ((1 - t) / t) : ℂ) • A₁ - (Real.sqrt (t / (1 - t)) : ℂ) • B₁
    let h₂ : U →L[ℂ] Y := (Real.sqrt ((1 - t) / t) : ℂ) • A₂ - (Real.sqrt (t / (1 - t)) : ℂ) • B₂
    ((M + N) ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - (A₁ + B₁).comp (A₂ + B₂).adjoint =
      ((t⁻¹ : ℝ) : ℂ) • ((M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - A₁.comp A₂.adjoint) +
      (((1 - t)⁻¹ : ℝ) : ℂ) • ((N ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - B₁.comp B₂.adjoint) +
      h₁.comp h₂.adjoint := by
  intro t h₁ h₂
  have hMN : 0 < M + N := add_pos hM hN
  have ht0 : 0 < t := div_pos hM hMN
  have h1t : 1 - t = N / (M + N) := by dsimp only [t]; field_simp; ring
  have h1t0 : 0 < 1 - t := by rw [h1t]; exact div_pos hN hMN
  set α : ℝ := Real.sqrt ((1 - t) / t)
  set β : ℝ := Real.sqrt (t / (1 - t))
  have hα2 : α ^ 2 = (1 - t) / t := Real.sq_sqrt (div_nonneg h1t0.le ht0.le)
  have hβ2 : β ^ 2 = t / (1 - t) := Real.sq_sqrt (div_nonneg ht0.le h1t0.le)
  have hαβ : α * β = 1 := by
    dsimp only [α, β]
    rw [← Real.sqrt_mul (div_nonneg h1t0.le ht0.le)]
    have h1 : (1 - t) / t * (t / (1 - t)) = 1 := by field_simp
    rw [h1, Real.sqrt_one]
  have hh : h₁.comp h₂.adjoint =
      ((α ^ 2 : ℝ) : ℂ) • A₁.comp A₂.adjoint -
      ((α * β : ℝ) : ℂ) • A₁.comp B₂.adjoint -
      ((β * α : ℝ) : ℂ) • B₁.comp A₂.adjoint +
      ((β ^ 2 : ℝ) : ℂ) • B₁.comp B₂.adjoint := by
    change ((α : ℂ) • A₁ - (β : ℂ) • B₁).comp ((α : ℂ) • A₂ - (β : ℂ) • B₂).adjoint = _
    simp only [map_sub, map_smulₛₗ ContinuousLinearMap.adjoint, Complex.conj_ofReal,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      smul_sub, smul_smul, ← Complex.ofReal_mul, ← sq]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, mul_comm β α]
    abel
  have hAB : (A₁ + B₁).comp (A₂ + B₂).adjoint =
      A₁.comp A₂.adjoint + A₁.comp B₂.adjoint + B₁.comp A₂.adjoint + B₁.comp B₂.adjoint := by
    simp only [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
    abel
  have cid : t⁻¹ * M ^ 2 + (1 - t)⁻¹ * N ^ 2 = (M + N) ^ 2 := by
    rw [h1t]; dsimp only [t]; field_simp
  have cf : t⁻¹ - α ^ 2 = 1 := by rw [hα2]; field_simp; ring
  have cg : (1 - t)⁻¹ - β ^ 2 = 1 := by rw [hβ2]; field_simp
  have hba : β * α = 1 := by rw [mul_comm, hαβ]
  rw [hh, hAB, hαβ, hba, Complex.ofReal_one, one_smul, one_smul,
    smul_sub, smul_sub, smul_smul, smul_smul,
    ← Complex.ofReal_add, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  have h1 : (((t⁻¹ * M ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ Y -
        ((t⁻¹ : ℝ) : ℂ) • A₁.comp A₂.adjoint) +
      ((((1 - t)⁻¹ * N ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ Y -
        (((1 - t)⁻¹ : ℝ) : ℂ) • B₁.comp B₂.adjoint) +
      (((α ^ 2 : ℝ) : ℂ) • A₁.comp A₂.adjoint - A₁.comp B₂.adjoint -
        B₁.comp A₂.adjoint + ((β ^ 2 : ℝ) : ℂ) • B₁.comp B₂.adjoint) =
      (((t⁻¹ * M ^ 2 + (1 - t)⁻¹ * N ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ Y) -
        (((t⁻¹ - α ^ 2 : ℝ) : ℂ) • A₁.comp A₂.adjoint) -
        ((((1 - t)⁻¹ - β ^ 2 : ℝ) : ℂ) • B₁.comp B₂.adjoint) -
        A₁.comp B₂.adjoint - B₁.comp A₂.adjoint := by
    rw [Complex.ofReal_add, add_smul, Complex.ofReal_sub, sub_smul,
      Complex.ofReal_sub, sub_smul]
    abel
  rw [h1, cid, cf, cg, Complex.ofReal_one, one_smul, one_smul]
  abel

private lemma add_kernel_bound_of_pos {Ψ : Set (Ω → ℂ)} (f g : Ω → (U →L[ℂ] Y))
    (M N : ℝ) (hM : 0 < M) (hN : 0 < N)
    (hf : ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd
        (fun x y ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - (f x).comp (f y).adjoint) K))
    (hg : ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd
        (fun x y ↦ (N ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - (g x).comp (g y).adjoint) K)) :
    ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd
        (fun x y ↦ (((M + N : ℝ) : ℂ) ^ 2) • ContinuousLinearMap.id ℂ Y -
          ((fun z ↦ f z + g z) x).comp ((fun z ↦ f z + g z) y).adjoint) K) := by
  intro K hK
  have hMN : 0 < M + N := add_pos hM hN
  let t : ℝ := M / (M + N)
  have ht0 : 0 < t := div_pos hM hMN
  have h1t : 1 - t = N / (M + N) := by dsimp only [t]; field_simp; ring
  have h1t0 : 0 < 1 - t := by rw [h1t]; exact div_pos hN hMN
  let h : Ω → (U →L[ℂ] Y) := fun x ↦
    (Real.sqrt ((1 - t) / t) : ℂ) • f x - (Real.sqrt (t / (1 - t)) : ℂ) • g x
  have hker : schurTensorProd
      (fun x y ↦ (((M + N : ℝ) : ℂ) ^ 2) • ContinuousLinearMap.id ℂ Y -
        ((fun z ↦ f z + g z) x).comp ((fun z ↦ f z + g z) y).adjoint) K =
      fun x y ↦ ((t⁻¹ : ℝ) : ℂ) • schurTensorProd
          (fun a b ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - (f a).comp (f b).adjoint) K x y +
        (((1 - t)⁻¹ : ℝ) : ℂ) • schurTensorProd
          (fun a b ↦ (N ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - (g a).comp (g b).adjoint) K x y +
        schurTensorProd (fun a b ↦ (h a).comp (h b).adjoint) K x y := by
    ext x y
    rw [← schurTensorProd_smul_left, ← schurTensorProd_smul_left,
      ← schurTensorProd_add_left, ← schurTensorProd_add_left]
    congr 2
    funext a b
    rw [Complex.ofReal_add]
    exact convex_op_identity (f a) (f b) (g a) (g b) hM hN
  rw [hker]
  have houter : IsPosKernel (schurTensorProd (fun a b ↦ (h a).comp (h b).adjoint) K) := by
    have hrew : (fun a b ↦ (h a).comp (h b).adjoint) =
        fun a b ↦ ((h a).adjoint).adjoint.comp (h b).adjoint := by
      funext a b; rw [ContinuousLinearMap.adjoint_adjoint]
    rw [hrew]
    exact (isPosKernel_outer (fun a ↦ (h a).adjoint)).schurTensorProd hK.1
  exact (((hf K hK).smul_real (inv_nonneg.mpr ht0.le)).add
    ((hg K hK).smul_real (inv_nonneg.mpr h1t0.le))).add houter

/-- Addition closure of `H^∞_Ψ(U, Y)`. -/
theorem IsInPsiMultiplier.add {Ψ : Set (Ω → ℂ)} {f g : Ω → (U →L[ℂ] Y)}
    (hf : IsInPsiMultiplier Ψ f) (hg : IsInPsiMultiplier Ψ g) :
    IsInPsiMultiplier Ψ (fun x ↦ f x + g x) := by
  obtain ⟨M, hM0, hM⟩ := hf
  obtain ⟨N, hN0, hN⟩ := hg
  have hM1 : 0 < M + 1 := add_pos_of_nonneg_of_pos hM0 zero_lt_one
  have hN1 : 0 < N + 1 := add_pos_of_nonneg_of_pos hN0 zero_lt_one
  have hf1 : IsInPsiMultiplier Ψ f := ⟨M, hM0, hM⟩
  have hg1 : IsInPsiMultiplier Ψ g := ⟨N, hN0, hN⟩
  have hleM : psiNorm Ψ f ≤ M + 1 :=
    (psiNorm_le_of_bound hM0 hM).trans (le_add_of_nonneg_right zero_le_one)
  have hleN : psiNorm Ψ g ≤ N + 1 :=
    (psiNorm_le_of_bound hN0 hN).trans (le_add_of_nonneg_right zero_le_one)
  have hposM := hf1.posKernel_of_psiNorm_le hleM
  have hposN := hg1.posKernel_of_psiNorm_le hleN
  exact ⟨(M + 1) + (N + 1), (add_pos hM1 hN1).le,
    add_kernel_bound_of_pos f g (M + 1) (N + 1) hM1 hN1 hposM hposN⟩

/-- Subadditivity `psiNorm Ψ (f + g) ≤ psiNorm Ψ f + psiNorm Ψ g`. -/
theorem psiNorm_add_le {Ψ : Set (Ω → ℂ)} {f g : Ω → (U →L[ℂ] Y)}
    (hf : IsInPsiMultiplier Ψ f) (hg : IsInPsiMultiplier Ψ g) :
    psiNorm Ψ (fun x ↦ f x + g x) ≤ psiNorm Ψ f + psiNorm Ψ g := by
  have hM0 : 0 ≤ psiNorm Ψ f := hf.psiNorm_nonneg
  have hN0 : 0 ≤ psiNorm Ψ g := hg.psiNorm_nonneg
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  have hM : 0 < psiNorm Ψ f + ε / 2 := add_pos_of_nonneg_of_pos hM0 hε2
  have hN : 0 < psiNorm Ψ g + ε / 2 := add_pos_of_nonneg_of_pos hN0 hε2
  have hposM := hf.posKernel_of_psiNorm_le (le_add_of_nonneg_right hε2.le)
  have hposN := hg.posKernel_of_psiNorm_le (le_add_of_nonneg_right hε2.le)
  generalize psiNorm Ψ f = M at hM0 hM hposM ⊢
  generalize psiNorm Ψ g = N at hN0 hN hposN ⊢
  have hle := psiNorm_le_of_bound (f := fun x ↦ f x + g x) (add_pos hM hN).le
    (add_kernel_bound_of_pos f g (M + ε / 2) (N + ε / 2) hM hN hposM hposN)
  linarith only [hle, add_halves ε]

private lemma comp_kernel_bound_of_pos {Ψ : Set (Ω → ℂ)} (f : Ω → (V →L[ℂ] Y))
    (g : Ω → (U →L[ℂ] V)) (M N : ℝ) (hM : 0 < M) (hN : 0 < N)
    (hf : ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd
        (fun x y ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y - (f x).comp (f y).adjoint) K))
    (hg : ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd
        (fun x y ↦ (N ^ 2 : ℂ) • ContinuousLinearMap.id ℂ V - (g x).comp (g y).adjoint) K)) :
    ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd
        (fun x y ↦ (((M * N : ℝ) : ℂ) ^ 2) • ContinuousLinearMap.id ℂ Y -
          ((fun z ↦ (f z).comp (g z)) x).comp ((fun z ↦ (f z).comp (g z)) y).adjoint) K) := by
  intro K hK
  have hM2 : (0 : ℝ) < M ^ 2 := sq_pos_of_pos hM
  have hN2 : (0 : ℝ) < N ^ 2 := sq_pos_of_pos hN
  let f₁ : Ω → (V →L[ℂ] Y) := fun x ↦ ((M⁻¹ : ℝ) : ℂ) • f x
  let g₁ : Ω → (U →L[ℂ] V) := fun x ↦ ((N⁻¹ : ℝ) : ℂ) • g x
  have hf₁ : IsSchurAgler Ψ f₁ := by
    intro K' hK'
    have hpos := (hf K' hK').smul_real (inv_nonneg.mpr hM2.le)
    have heq : schurTensorProd (fun x y ↦ ContinuousLinearMap.id ℂ Y -
        (f₁ x).comp (f₁ y).adjoint) K' =
        fun x y ↦ (((M ^ 2)⁻¹ : ℝ) : ℂ) • schurTensorProd
          (fun a b ↦ (M ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y -
            (f a).comp (f b).adjoint) K' x y := by
      ext x y
      rw [← schurTensorProd_smul_left]
      congr 2; funext a b
      dsimp only [f₁]
      rw [map_smulₛₗ ContinuousLinearMap.adjoint, Complex.conj_ofReal,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
        ← Complex.ofReal_mul, ← mul_inv, ← sq, smul_sub, smul_smul, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hM2.ne', Complex.ofReal_one, one_smul]
    exact heq ▸ hpos
  have hg₁ : ∀ (K' : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K' →
      IsPosKernel (schurTensorProd (fun x y ↦ ContinuousLinearMap.id ℂ V -
        (g₁ x).comp (g₁ y).adjoint) K') := by
    intro K' hK'
    have hpos := (hg K' hK').smul_real (inv_nonneg.mpr hN2.le)
    have heq : schurTensorProd (fun x y ↦ ContinuousLinearMap.id ℂ V -
        (g₁ x).comp (g₁ y).adjoint) K' =
        fun x y ↦ (((N ^ 2)⁻¹ : ℝ) : ℂ) • schurTensorProd
          (fun a b ↦ (N ^ 2 : ℂ) • ContinuousLinearMap.id ℂ V -
            (g a).comp (g b).adjoint) K' x y := by
      ext x y
      rw [← schurTensorProd_smul_left]
      congr 2; funext a b
      dsimp only [g₁]
      rw [map_smulₛₗ ContinuousLinearMap.adjoint, Complex.conj_ofReal,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
        ← Complex.ofReal_mul, ← mul_inv, ← sq, smul_sub, smul_smul, ← Complex.ofReal_pow,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hN2.ne', Complex.ofReal_one, one_smul]
    exact heq ▸ hpos
  have hcomp := isPosKernel_schurTensorProd_comp hf₁ hg₁ hK
  have hMN2 : (0 : ℝ) < (M * N) ^ 2 := sq_pos_of_pos (mul_pos hM hN)
  have hpos := hcomp.smul_real hMN2.le
  have heq : schurTensorProd
      (fun x y ↦ (((M * N : ℝ) : ℂ) ^ 2) • ContinuousLinearMap.id ℂ Y -
        ((fun z ↦ (f z).comp (g z)) x).comp ((fun z ↦ (f z).comp (g z)) y).adjoint) K =
      fun x y ↦ (((M * N) ^ 2 : ℝ) : ℂ) • schurTensorProd
        (fun a b ↦ ContinuousLinearMap.id ℂ Y - (f₁ a).comp (g₁ a) ∘L ((f₁ b).comp (g₁ b)).adjoint)
        K x y := by
    ext x y
    rw [← schurTensorProd_smul_left]
    congr 2; funext a b
    simp only [f₁, g₁, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      map_smulₛₗ ContinuousLinearMap.adjoint, Complex.conj_ofReal,
      smul_sub, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_pow]
    have hinv_eq : (M * N) ^ 2 * (N⁻¹ * M⁻¹ * (N⁻¹ * M⁻¹)) = 1 := by field_simp
    rw [hinv_eq, Complex.ofReal_one, one_smul]
  exact heq ▸ hpos

/-- Endomorphism composition closure of `H^∞_Ψ(Y, Y)`. -/
theorem IsInPsiMultiplier.comp {Ψ : Set (Ω → ℂ)} {f g : Ω → (Y →L[ℂ] Y)}
    (hf : IsInPsiMultiplier Ψ f) (hg : IsInPsiMultiplier Ψ g) :
    IsInPsiMultiplier Ψ (fun x ↦ (f x).comp (g x)) := by
  obtain ⟨M, hM0, hM⟩ := hf
  obtain ⟨N, hN0, hN⟩ := hg
  have hM1 : 0 < M + 1 := add_pos_of_nonneg_of_pos hM0 zero_lt_one
  have hN1 : 0 < N + 1 := add_pos_of_nonneg_of_pos hN0 zero_lt_one
  have hf1 : IsInPsiMultiplier Ψ f := ⟨M, hM0, hM⟩
  have hg1 : IsInPsiMultiplier Ψ g := ⟨N, hN0, hN⟩
  have hleM : psiNorm Ψ f ≤ M + 1 :=
    (psiNorm_le_of_bound hM0 hM).trans (le_add_of_nonneg_right zero_le_one)
  have hleN : psiNorm Ψ g ≤ N + 1 :=
    (psiNorm_le_of_bound hN0 hN).trans (le_add_of_nonneg_right zero_le_one)
  have hposM := hf1.posKernel_of_psiNorm_le hleM
  have hposN := hg1.posKernel_of_psiNorm_le hleN
  exact ⟨(M + 1) * (N + 1), (mul_pos hM1 hN1).le,
    comp_kernel_bound_of_pos f g (M + 1) (N + 1) hM1 hN1 hposM hposN⟩

/-- Submultiplicativity `psiNorm Ψ (f ∘ g) ≤ psiNorm Ψ f * psiNorm Ψ g` for endomorphisms. -/
theorem psiNorm_comp_le {Ψ : Set (Ω → ℂ)} {f g : Ω → (Y →L[ℂ] Y)}
    (hf : IsInPsiMultiplier Ψ f) (hg : IsInPsiMultiplier Ψ g) :
    psiNorm Ψ (fun x ↦ (f x).comp (g x)) ≤ psiNorm Ψ f * psiNorm Ψ g := by
  have hM0 : 0 ≤ psiNorm Ψ f := hf.psiNorm_nonneg
  have hN0 : 0 ≤ psiNorm Ψ g := hg.psiNorm_nonneg
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hdenom : 0 < psiNorm Ψ f + psiNorm Ψ g + 1 := by linarith only [hM0, hN0]
  let δ : ℝ := min 1 (ε / (psiNorm Ψ f + psiNorm Ψ g + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε hdenom)
  have hMδ : 0 < psiNorm Ψ f + δ := add_pos_of_nonneg_of_pos hM0 hδ
  have hNδ : 0 < psiNorm Ψ g + δ := add_pos_of_nonneg_of_pos hN0 hδ
  have hposM := hf.posKernel_of_psiNorm_le (le_add_of_nonneg_right hδ.le)
  have hposN := hg.posKernel_of_psiNorm_le (le_add_of_nonneg_right hδ.le)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (psiNorm Ψ f + psiNorm Ψ g + 1) ≤ ε :=
    (le_div_iff₀ hdenom).mp (min_le_right _ _)
  generalize psiNorm Ψ f = M at hM0 hMδ hposM hδ2 ⊢
  generalize psiNorm Ψ g = N at hN0 hNδ hposN hδ2 ⊢
  have hle := psiNorm_le_of_bound (f := fun x ↦ (f x).comp (g x)) (mul_nonneg hMδ.le hNδ.le)
    (comp_kernel_bound_of_pos f g (M + δ) (N + δ) hMδ hNδ hposM hposN)
  have hquad : (M + δ) * (N + δ) ≤ M * N + ε := by
    nlinarith only [hM0, hN0, hδ.le, hδ1, hδ2]
  exact hle.trans hquad

/-- Pointwise multiplication closure of `H^∞_Ψ(ℂ)`. -/
theorem IsInScalarPsiMultiplier.mul {Ψ : Set (Ω → ℂ)} {φ₁ φ₂ : Ω → ℂ}
    (h₁ : IsInScalarPsiMultiplier Ψ φ₁) (h₂ : IsInScalarPsiMultiplier Ψ φ₂) :
    IsInScalarPsiMultiplier Ψ (fun x ↦ φ₁ x * φ₂ x) := by
  rw [isInScalarPsiMultiplier_iff_isInPsiMultiplier_mul] at h₁ h₂ ⊢
  have heq : (fun x : Ω ↦ ContinuousLinearMap.mul ℂ ℂ (φ₁ x * φ₂ x)) =
      fun x ↦ (ContinuousLinearMap.mul ℂ ℂ (φ₁ x)).comp (ContinuousLinearMap.mul ℂ ℂ (φ₂ x)) := by
    funext x; ext1; simp [ContinuousLinearMap.mul_apply']
  rw [heq]
  exact h₁.comp h₂

/-- Submultiplicativity `scalarPsiNorm Ψ (φ₁ * φ₂) ≤ scalarPsiNorm Ψ φ₁ * scalarPsiNorm Ψ φ₂`. -/
theorem scalarPsiNorm_mul_le {Ψ : Set (Ω → ℂ)} {φ₁ φ₂ : Ω → ℂ}
    (h₁ : IsInScalarPsiMultiplier Ψ φ₁) (h₂ : IsInScalarPsiMultiplier Ψ φ₂) :
    scalarPsiNorm Ψ (fun x ↦ φ₁ x * φ₂ x) ≤ scalarPsiNorm Ψ φ₁ * scalarPsiNorm Ψ φ₂ := by
  rw [scalarPsiNorm_eq_psiNorm_mul, scalarPsiNorm_eq_psiNorm_mul, scalarPsiNorm_eq_psiNorm_mul]
  have heq : (fun x : Ω ↦ ContinuousLinearMap.mul ℂ ℂ (φ₁ x * φ₂ x)) =
      fun x ↦ (ContinuousLinearMap.mul ℂ ℂ (φ₁ x)).comp (ContinuousLinearMap.mul ℂ ℂ (φ₂ x)) := by
    funext x; ext1; simp [ContinuousLinearMap.mul_apply']
  rw [heq]
  exact psiNorm_comp_le
    (isInScalarPsiMultiplier_iff_isInPsiMultiplier_mul.mp h₁)
    (isInScalarPsiMultiplier_iff_isInPsiMultiplier_mul.mp h₂)

/-- The constant function `1` belongs to `H^∞_Ψ(ℂ)`. -/
theorem isInScalarPsiMultiplier_one (Ψ : Set (Ω → ℂ)) :
    IsInScalarPsiMultiplier Ψ (fun _ : Ω ↦ (1 : ℂ)) :=
  ⟨1, zero_le_one, fun _ _ ↦ by simpa using isScalarPosKernel_zero⟩

/-- Upper bound `scalarPsiNorm Ψ 1 ≤ 1` for the constant function `1`. -/
theorem scalarPsiNorm_one_le (Ψ : Set (Ω → ℂ)) :
    scalarPsiNorm Ψ (fun _ : Ω ↦ (1 : ℂ)) ≤ 1 :=
  scalarPsiNorm_le_of_bound zero_le_one fun _ _ ↦ by simpa using isScalarPosKernel_zero

/-- Every test function `ψ ∈ Ψ` has `scalarPsiNorm Ψ ψ ≤ 1`. -/
theorem scalarPsiNorm_le_one_of_mem {Ψ : Set (Ω → ℂ)} {ψ : Ω → ℂ} (hψ : ψ ∈ Ψ) :
    scalarPsiNorm Ψ ψ ≤ 1 :=
  (isScalarSchurAgler_iff_isInScalarPsiMultiplier_and_scalarPsiNorm_le_one.mp
    (mem_scalarSchurAgler_testFun hψ)).2

/-- Zero scalar multiplier has `scalarPsiNorm` equal to `0`. -/
@[simp]
theorem scalarPsiNorm_zero (Ψ : Set (Ω → ℂ)) :
    scalarPsiNorm Ψ (fun _ : Ω ↦ (0 : ℂ)) = 0 := by
  rw [scalarPsiNorm_eq_psiNorm_mul]
  have heq : (fun _ : Ω ↦ ContinuousLinearMap.mul ℂ ℂ (0 : ℂ)) = fun _ ↦ 0 := by
    funext _; ext1; simp
  rw [heq, psiNorm_zero]

/-- The zero scalar multiplier `(0 : Ω → ℂ)` has `scalarPsiNorm` equal to `0`. -/
@[simp]
theorem scalarPsiNorm_zero' (Ψ : Set (Ω → ℂ)) :
    scalarPsiNorm Ψ (0 : Ω → ℂ) = 0 :=
  scalarPsiNorm_zero Ψ

/-- Definiteness of `scalarPsiNorm`: if `φ ∈ H^∞_Ψ(ℂ)` has `scalarPsiNorm Ψ φ = 0`, then `φ = 0`. -/
theorem IsInScalarPsiMultiplier.eq_zero_of_scalarPsiNorm_eq_zero {Ψ : Set (Ω → ℂ)}
    (hΨ : IsTestFunctionFamily Ψ) {φ : Ω → ℂ}
    (hφ : IsInScalarPsiMultiplier Ψ φ) (h0 : scalarPsiNorm Ψ φ = 0) :
    φ = 0 := by
  funext x
  apply norm_le_zero_iff.mp
  rw [← h0]
  exact hφ.norm_apply_le_scalarPsiNorm hΨ x

/-- Scalar multiplication closure of `H^∞_Ψ(ℂ)`. -/
theorem IsInScalarPsiMultiplier.smul {Ψ : Set (Ω → ℂ)} (c : ℂ) {φ : Ω → ℂ}
    (hφ : IsInScalarPsiMultiplier Ψ φ) :
    IsInScalarPsiMultiplier Ψ (fun x ↦ c * φ x) := by
  rw [isInScalarPsiMultiplier_iff_isInPsiMultiplier_mul] at hφ ⊢
  have heq : (fun x : Ω ↦ ContinuousLinearMap.mul ℂ ℂ (c * φ x)) =
      fun x ↦ c • ContinuousLinearMap.mul ℂ ℂ (φ x) := by
    funext x; ext1; simp [ContinuousLinearMap.mul_apply']
  rw [heq]
  exact hφ.smul c

/-- Absolute homogeneity `scalarPsiNorm Ψ (c • φ) = ‖c‖ * scalarPsiNorm Ψ φ`. -/
theorem scalarPsiNorm_smul (Ψ : Set (Ω → ℂ)) (c : ℂ) (φ : Ω → ℂ) :
    scalarPsiNorm Ψ (fun x ↦ c * φ x) = ‖c‖ * scalarPsiNorm Ψ φ := by
  rw [scalarPsiNorm_eq_psiNorm_mul, scalarPsiNorm_eq_psiNorm_mul]
  have heq : (fun x : Ω ↦ ContinuousLinearMap.mul ℂ ℂ (c * φ x)) =
      fun x ↦ c • ContinuousLinearMap.mul ℂ ℂ (φ x) := by
    funext x; ext1; simp [ContinuousLinearMap.mul_apply']
  rw [heq, psiNorm_smul]

/-- Addition closure of `H^∞_Ψ(ℂ)`. -/
theorem IsInScalarPsiMultiplier.add {Ψ : Set (Ω → ℂ)} {φ₁ φ₂ : Ω → ℂ}
    (h₁ : IsInScalarPsiMultiplier Ψ φ₁) (h₂ : IsInScalarPsiMultiplier Ψ φ₂) :
    IsInScalarPsiMultiplier Ψ (fun x ↦ φ₁ x + φ₂ x) := by
  rw [isInScalarPsiMultiplier_iff_isInPsiMultiplier_mul] at h₁ h₂ ⊢
  have heq : (fun x : Ω ↦ ContinuousLinearMap.mul ℂ ℂ (φ₁ x + φ₂ x)) =
      fun x ↦ ContinuousLinearMap.mul ℂ ℂ (φ₁ x) + ContinuousLinearMap.mul ℂ ℂ (φ₂ x) := by
    funext x; ext1; simp [ContinuousLinearMap.mul_apply']
  rw [heq]
  exact h₁.add h₂

/-- Subadditivity `scalarPsiNorm Ψ (φ₁ + φ₂) ≤ scalarPsiNorm Ψ φ₁ + scalarPsiNorm Ψ φ₂`. -/
theorem scalarPsiNorm_add_le {Ψ : Set (Ω → ℂ)} {φ₁ φ₂ : Ω → ℂ}
    (h₁ : IsInScalarPsiMultiplier Ψ φ₁) (h₂ : IsInScalarPsiMultiplier Ψ φ₂) :
    scalarPsiNorm Ψ (fun x ↦ φ₁ x + φ₂ x) ≤ scalarPsiNorm Ψ φ₁ + scalarPsiNorm Ψ φ₂ := by
  rw [scalarPsiNorm_eq_psiNorm_mul, scalarPsiNorm_eq_psiNorm_mul, scalarPsiNorm_eq_psiNorm_mul]
  have heq : (fun x : Ω ↦ ContinuousLinearMap.mul ℂ ℂ (φ₁ x + φ₂ x)) =
      fun x ↦ ContinuousLinearMap.mul ℂ ℂ (φ₁ x) + ContinuousLinearMap.mul ℂ ℂ (φ₂ x) := by
    funext x; ext1; simp [ContinuousLinearMap.mul_apply']
  rw [heq]
  exact psiNorm_add_le
    (isInScalarPsiMultiplier_iff_isInPsiMultiplier_mul.mp h₁)
    (isInScalarPsiMultiplier_iff_isInPsiMultiplier_mul.mp h₂)

end PointwiseAndNormAxioms

section BundledBanachAlgebras

/-- The complex Banach space `H^∞_Ψ(U, Y)` of operator-valued `Ψ`-multipliers. -/
@[expose]
def PsiMultiplierSpace {Ω : Type*} (Ψ : Set (Ω → ℂ)) (U Y : Type*)
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] : Type _ :=
  {f : Ω → (U →L[ℂ] Y) // IsInPsiMultiplier Ψ f}

/-- The unital Banach algebra `H^∞_Ψ(Y, Y)` of endomorphism-valued `Ψ`-multipliers. -/
abbrev PsiEndoMultiplierAlgebra {Ω : Type*} (Ψ : Set (Ω → ℂ)) (Y : Type*)
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y] : Type _ :=
  PsiMultiplierSpace Ψ Y Y

variable {Ω U Y : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- Extensionality for `PsiMultiplierSpace Ψ U Y`. -/
@[ext]
theorem PsiMultiplierSpace.ext {Ψ : Set (Ω → ℂ)} {f g : PsiMultiplierSpace Ψ U Y}
    (h : ∀ x : Ω, f.1 x = g.1 x) : f = g :=
  Subtype.ext (funext h)

instance instZeroPsiMultiplierSpace {Ψ : Set (Ω → ℂ)} : Zero (PsiMultiplierSpace Ψ U Y) where
  zero := ⟨0, isInPsiMultiplier_zero Ψ⟩

instance instAddPsiMultiplierSpace {Ψ : Set (Ω → ℂ)} : Add (PsiMultiplierSpace Ψ U Y) where
  add f g := ⟨f.1 + g.1, f.2.add g.2⟩

instance instNegPsiMultiplierSpace {Ψ : Set (Ω → ℂ)} : Neg (PsiMultiplierSpace Ψ U Y) where
  neg f := ⟨-f.1, by simpa [Pi.neg_def] using f.2.smul (-1 : ℂ)⟩

instance instSubPsiMultiplierSpace {Ψ : Set (Ω → ℂ)} : Sub (PsiMultiplierSpace Ψ U Y) where
  sub f g := ⟨f.1 - g.1, by
    rw [sub_eq_add_neg]
    exact f.2.add (by simpa [Pi.neg_def] using g.2.smul (-1 : ℂ))⟩

instance instSMulComplexPsiMultiplierSpace {Ψ : Set (Ω → ℂ)} :
    SMul ℂ (PsiMultiplierSpace Ψ U Y) where
  smul c f := ⟨fun x ↦ c • f.1 x, f.2.smul c⟩

noncomputable instance instNormPsiMultiplierSpace {Ψ : Set (Ω → ℂ)} :
    Norm (PsiMultiplierSpace Ψ U Y) where
  norm f := psiNorm Ψ f.1

theorem PsiMultiplierSpace.coe_zero (Ψ : Set (Ω → ℂ)) :
    ((0 : PsiMultiplierSpace Ψ U Y).1) = 0 := rfl

@[simp, grind =]
theorem PsiMultiplierSpace.coe_add {Ψ : Set (Ω → ℂ)} (f g : PsiMultiplierSpace Ψ U Y) :
    (f + g).1 = f.1 + g.1 := rfl

@[simp, grind =]
theorem PsiMultiplierSpace.coe_neg {Ψ : Set (Ω → ℂ)} (f : PsiMultiplierSpace Ψ U Y) :
    (-f).1 = -f.1 := rfl

@[simp, grind =]
theorem PsiMultiplierSpace.coe_sub {Ψ : Set (Ω → ℂ)} (f g : PsiMultiplierSpace Ψ U Y) :
    (f - g).1 = f.1 - g.1 := rfl

@[simp, grind =]
theorem PsiMultiplierSpace.coe_smul {Ψ : Set (Ω → ℂ)} (c : ℂ) (f : PsiMultiplierSpace Ψ U Y) :
    (c • f).1 = fun x ↦ c • f.1 x := rfl

theorem PsiMultiplierSpace.norm_def {Ψ : Set (Ω → ℂ)} (f : PsiMultiplierSpace Ψ U Y) :
    ‖f‖ = psiNorm Ψ f.1 := rfl

/-- Unit-ball membership in `PsiMultiplierSpace Ψ U Y` characterizes `SA_Ψ(U, Y)`. -/
theorem PsiMultiplierSpace.norm_le_one_iff_isSchurAgler {Ψ : Set (Ω → ℂ)}
    (f : PsiMultiplierSpace Ψ U Y) :
    ‖f‖ ≤ 1 ↔ IsSchurAgler Ψ f.1 := by
  rw [PsiMultiplierSpace.norm_def, isSchurAgler_iff_isInPsiMultiplier_and_psiNorm_le_one]
  exact ⟨fun h ↦ ⟨f.2, h⟩, fun h ↦ h.2⟩

instance instAddCommGroupPsiMultiplierSpace {Ψ : Set (Ω → ℂ)} :
    AddCommGroup (PsiMultiplierSpace Ψ U Y) where
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (zero_add a.1)
  add_zero a := Subtype.ext (add_zero a.1)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  sub_eq_add_neg a b := Subtype.ext (sub_eq_add_neg a.1 b.1)

instance instModuleComplexPsiMultiplierSpace {Ψ : Set (Ω → ℂ)} :
    Module ℂ (PsiMultiplierSpace Ψ U Y) where
  one_smul a := by ext x; simp
  mul_smul c₁ c₂ a := by ext x; simp [mul_smul]
  smul_zero c := by ext x; simp [PsiMultiplierSpace.coe_zero]
  smul_add c a b := by ext x; simp [smul_add]
  add_smul c₁ c₂ a := by ext x; simp [add_smul]
  zero_smul a := by ext x; simp [PsiMultiplierSpace.coe_zero]

/-- `NormedAddCommGroup` structure on `PsiMultiplierSpace Ψ U Y` for a test-function family `Ψ`. -/
@[expose, instance_reducible]
noncomputable def PsiMultiplierSpace.normedAddCommGroup {Ψ : Set (Ω → ℂ)}
    (hΨ : IsTestFunctionFamily Ψ) :
    NormedAddCommGroup (PsiMultiplierSpace Ψ U Y) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun f ↦ f.2.psiNorm_nonneg
      norm_smul := fun c f ↦ psiNorm_smul Ψ c f.1
      norm_triangle := fun f g ↦ psiNorm_add_le f.2 g.2
      norm_eq_zero_iff := fun f ↦
        ⟨fun h0 ↦ Subtype.ext (f.2.eq_zero_of_psiNorm_eq_zero hΨ h0),
         fun h0 ↦ by subst h0; exact psiNorm_zero Ψ⟩ }

noncomputable instance instNormedAddCommGroupPsiMultiplierSpace {Ψ : Set (Ω → ℂ)}
    [Fact (IsTestFunctionFamily Ψ)] :
    NormedAddCommGroup (PsiMultiplierSpace Ψ U Y) :=
  PsiMultiplierSpace.normedAddCommGroup Fact.out

noncomputable instance instNormedSpaceComplexPsiMultiplierSpace {Ψ : Set (Ω → ℂ)}
    [Fact (IsTestFunctionFamily Ψ)] :
    NormedSpace ℂ (PsiMultiplierSpace Ψ U Y) :=
  NormedSpace.ofCore
    { norm_nonneg := fun f ↦ f.2.psiNorm_nonneg
      norm_smul := fun c f ↦ psiNorm_smul Ψ c f.1
      norm_triangle := fun f g ↦ psiNorm_add_le f.2 g.2
      norm_eq_zero_iff := fun f ↦
        ⟨fun h0 ↦ Subtype.ext (f.2.eq_zero_of_psiNorm_eq_zero Fact.out h0),
         fun h0 ↦ by subst h0; exact psiNorm_zero Ψ⟩ }

private lemma tendsto_fin_sum {m : ℕ} (a : Fin m → ℕ → ℂ) (l : Fin m → ℂ)
    (h : ∀ i : Fin m, Tendsto (a i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i : Fin m, a i n) atTop (𝓝 (∑ i : Fin m, l i)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    simp_rw [Fin.sum_univ_succ]
    exact (h 0).add (ih (fun i ↦ a i.succ) (fun i ↦ l i.succ) (fun i ↦ h i.succ))

private lemma isPosKernel_schurTensorProd_of_tendsto {Ψ : Set (Ω → ℂ)}
    {g : ℕ → Ω → (U →L[ℂ] Y)} {g_lim : Ω → (U →L[ℂ] Y)}
    {M : ℕ → ℝ} {M_lim : ℝ}
    (hg : ∀ x : Ω, Tendsto (fun n ↦ g n x) atTop (𝓝 (g_lim x)))
    (hM : Tendsto M atTop (𝓝 M_lim))
    (hb : ∀ (n : ℕ) (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd
        (fun x y ↦ ((M n) ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y -
          (g n x).comp (g n y).adjoint) K)) :
    ∀ (K : Ω → Ω → (Y →L[ℂ] Y)), IsAdmissibleKernel Ψ K →
      IsPosKernel (schurTensorProd
        (fun x y ↦ (M_lim ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y -
          (g_lim x).comp (g_lim y).adjoint) K) := by
  intro K hK m x ξ
  let q : ℕ → ℂ := fun n ↦ ∑ i : Fin m, ∑ j : Fin m, ⟪ξ i, schurTensorProd
    (fun a b ↦ ((M n) ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y -
      (g n a).comp (g n b).adjoint) K (x i) (x j) (ξ j)⟫_ℂ
  let q_lim : ℂ := ∑ i : Fin m, ∑ j : Fin m, ⟪ξ i, schurTensorProd
    (fun a b ↦ (M_lim ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y -
      (g_lim a).comp (g_lim b).adjoint) K (x i) (x j) (ξ j)⟫_ℂ
  have hq_nonneg : ∀ n : ℕ, (0 : ℂ) ≤ q n := fun n ↦ hb n K hK m x ξ
  have hq_tendsto : Tendsto q atTop (𝓝 q_lim) := by
    refine tendsto_fin_sum _ _ fun i ↦ tendsto_fin_sum _ _ fun j ↦ ?_
    refine (Continuous.tendsto (continuous_const.inner continuous_id) _).comp ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdiff_le : ∀ n : ℕ,
        ‖schurTensorProd (fun a b ↦ ((M n) ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y -
            (g n a).comp (g n b).adjoint) K (x i) (x j) (ξ j) -
          schurTensorProd (fun a b ↦ (M_lim ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y -
            (g_lim a).comp (g_lim b).adjoint) K (x i) (x j) (ξ j)‖ ≤
        (‖((M n) ^ 2 : ℂ) - (M_lim ^ 2 : ℂ)‖ +
          ‖(g n (x i)).comp (g n (x j)).adjoint -
            (g_lim (x i)).comp (g_lim (x j)).adjoint‖) *
          ‖K (x i) (x j)‖ * ‖ξ j‖ := by
      intro n
      have hop : schurTensorProd (fun a b ↦ ((M n) ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y -
            (g n a).comp (g n b).adjoint) K (x i) (x j) -
          schurTensorProd (fun a b ↦ (M_lim ^ 2 : ℂ) • ContinuousLinearMap.id ℂ Y -
            (g_lim a).comp (g_lim b).adjoint) K (x i) (x j) =
          HilbertTensor.mapL
            ((((M n) ^ 2 : ℂ) - (M_lim ^ 2 : ℂ)) • ContinuousLinearMap.id ℂ Y -
              ((g n (x i)).comp (g n (x j)).adjoint -
                (g_lim (x i)).comp (g_lim (x j)).adjoint))
            (K (x i) (x j)) := by
        rw [schurTensorProd_def, schurTensorProd_def, sub_eq_add_neg,
          ← neg_one_smul ℂ (HilbertTensor.mapL _ _),
          ← HilbertTensor.mapL_smul_left (-1 : ℂ), ← HilbertTensor.mapL_add_left]
        congr 1
        simp [sub_smul]
        abel
      rw [← sub_apply, hop]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (HilbertTensor.norm_mapL_le _ _).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (norm_sub_le _ _).trans ?_
      gcongr
      refine (norm_smul_le (((M n) ^ 2 : ℂ) - (M_lim ^ 2 : ℂ))
        (ContinuousLinearMap.id ℂ Y)).trans ?_
      by_cases hY : Nontrivial Y
      · rw [ContinuousLinearMap.norm_id, mul_one]
      · rw [not_nontrivial_iff_subsingleton] at hY
        simp [Subsingleton.elim (ContinuousLinearMap.id ℂ Y) 0]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hdiff_le ?_
    have hM_sq : Tendsto (fun n ↦ ‖((M n) ^ 2 : ℂ) - (M_lim ^ 2 : ℂ)‖) atTop (𝓝 0) := by
      rw [← tendsto_iff_norm_sub_tendsto_zero]
      exact ((continuous_pow 2).tendsto (M_lim : ℂ)).comp
        ((Complex.continuous_ofReal.tendsto M_lim).comp hM)
    have hadj : Tendsto (fun n ↦ (g n (x j)).adjoint) atTop (𝓝 (g_lim (x j)).adjoint) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h_eq : (fun n ↦ ‖(g n (x j)).adjoint - (g_lim (x j)).adjoint‖) =
          fun n ↦ ‖g n (x j) - g_lim (x j)‖ := by
        funext n
        rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
      rw [h_eq, ← tendsto_iff_norm_sub_tendsto_zero]
      exact hg (x j)
    have hcomp : Tendsto (fun n ↦ (g n (x i)).comp (g n (x j)).adjoint) atTop
        (𝓝 ((g_lim (x i)).comp (g_lim (x j)).adjoint)) :=
      ((ContinuousLinearMap.compL ℂ Y U Y).continuous₂.tendsto
        (g_lim (x i), (g_lim (x j)).adjoint)).comp ((hg (x i)).prodMk_nhds hadj)
    have hcomp_norm : Tendsto (fun n ↦ ‖(g n (x i)).comp (g n (x j)).adjoint -
        (g_lim (x i)).comp (g_lim (x j)).adjoint‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hcomp
    have hsum : Tendsto (fun n ↦ (‖((M n) ^ 2 : ℂ) - (M_lim ^ 2 : ℂ)‖ +
        ‖(g n (x i)).comp (g n (x j)).adjoint -
          (g_lim (x i)).comp (g_lim (x j)).adjoint‖) *
        ‖K (x i) (x j)‖ * ‖ξ j‖) atTop (𝓝 ((0 + 0) * ‖K (x i) (x j)‖ * ‖ξ j‖)) :=
      ((hM_sq.add hcomp_norm).mul tendsto_const_nhds).mul tendsto_const_nhds
    simpa using hsum
  have hclosed_nonneg : IsClosed {z : ℂ | (0 : ℂ) ≤ z} := by
    have hset : {z : ℂ | (0 : ℂ) ≤ z} = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | z.im = 0} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      rw [Complex.le_def, Complex.zero_re, Complex.zero_im, eq_comm]
    rw [hset]
    exact IsClosed.inter
      (isClosed_le continuous_const Complex.continuous_re)
      (isClosed_eq Complex.continuous_im continuous_const)
  exact hclosed_nonneg.mem_of_tendsto hq_tendsto (Filter.Eventually.of_forall hq_nonneg)

@[expose]
noncomputable instance instCompleteSpacePsiMultiplierSpace {Ψ : Set (Ω → ℂ)}
    [Fact (IsTestFunctionFamily Ψ)] :
    CompleteSpace (PsiMultiplierSpace Ψ U Y) := by
  have hΨ : IsTestFunctionFamily Ψ := Fact.out
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy_pt : ∀ x : Ω, CauchySeq (fun n ↦ (u n).1 x) := by
    intro x
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hsub : (u m).1 x - (u n).1 x = (u m - u n).1 x := rfl
    have hdist := hN m hm n hn
    rw [dist_eq_norm, PsiMultiplierSpace.norm_def] at hdist
    rw [dist_eq_norm, hsub]
    exact ((u m - u n).2.norm_apply_le_psiNorm hΨ x).trans_lt hdist
  have hconv_pt : ∀ x : Ω, ∃ Lx : U →L[ℂ] Y, Tendsto (fun n ↦ (u n).1 x) atTop (𝓝 Lx) :=
    fun x ↦ cauchySeq_tendsto_of_complete (hcauchy_pt x)
  let f : Ω → (U →L[ℂ] Y) := fun x ↦ Classical.choose (hconv_pt x)
  have hf_tendsto : ∀ x : Ω, Tendsto (fun n ↦ (u n).1 x) atTop (𝓝 (f x)) :=
    fun x ↦ Classical.choose_spec (hconv_pt x)
  obtain ⟨M₀, hM₀⟩ := hu.isBounded_range.exists_norm_le
  have hf_mem : IsInPsiMultiplier Ψ f := by
    refine ⟨max M₀ 0, le_max_right _ _, isPosKernel_schurTensorProd_of_tendsto hf_tendsto
      tendsto_const_nhds fun n K hK ↦ ?_⟩
    have hle : psiNorm Ψ (u n).1 ≤ max M₀ 0 := by
      rw [← PsiMultiplierSpace.norm_def]
      exact (hM₀ (u n) (Set.mem_range_self n)).trans (le_max_left _ _)
    exact (u n).2.posKernel_of_psiNorm_le hle K hK
  let f_lim : PsiMultiplierSpace Ψ U Y := ⟨f, hf_mem⟩
  refine ⟨f_lim, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [dist_eq_norm, PsiMultiplierSpace.norm_def]
  have hbound := isPosKernel_schurTensorProd_of_tendsto
    (g := fun k x ↦ (u m).1 x - (u (k + N)).1 x)
    (g_lim := fun x ↦ (u m).1 x - f x)
    (M := fun _ ↦ ε / 2) (M_lim := ε / 2)
    (fun x ↦ tendsto_const_nhds.sub ((hf_tendsto x).comp (tendsto_add_atTop_nat N)))
    tendsto_const_nhds
    (fun k K hK ↦ by
      have hle : psiNorm Ψ ((u m - u (k + N)).1) ≤ ε / 2 := by
        rw [← PsiMultiplierSpace.norm_def, ← dist_eq_norm]
        exact (hN m hm (k + N) (Nat.le_add_left N k)).le
      exact (u m - u (k + N)).2.posKernel_of_psiNorm_le hle K hK)
  exact (psiNorm_le_of_bound (half_pos hε).le hbound).trans_lt (half_lt_self hε)

instance instOnePsiEndoMultiplierAlgebra {Ψ : Set (Ω → ℂ)} :
    One (PsiEndoMultiplierAlgebra Ψ Y) where
  one := ⟨fun _ ↦ ContinuousLinearMap.id ℂ Y, isInPsiMultiplier_const_id Ψ⟩

instance instMulPsiEndoMultiplierAlgebra {Ψ : Set (Ω → ℂ)} :
    Mul (PsiEndoMultiplierAlgebra Ψ Y) where
  mul f g := ⟨fun x ↦ (f.1 x).comp (g.1 x), f.2.comp g.2⟩

theorem PsiEndoMultiplierAlgebra.coe_one (Ψ : Set (Ω → ℂ)) :
    ((1 : PsiEndoMultiplierAlgebra Ψ Y).1) = fun _ ↦ ContinuousLinearMap.id ℂ Y := rfl

@[simp, grind =]
theorem PsiEndoMultiplierAlgebra.coe_mul {Ψ : Set (Ω → ℂ)} (f g : PsiEndoMultiplierAlgebra Ψ Y) :
    (f * g).1 = fun x ↦ (f.1 x).comp (g.1 x) := rfl

instance instRingPsiEndoMultiplierAlgebra {Ψ : Set (Ω → ℂ)} :
    Ring (PsiEndoMultiplierAlgebra Ψ Y) where
  mul_assoc a b c := by ext x; simp [ContinuousLinearMap.comp_assoc]
  one_mul a := by ext x; simp [PsiEndoMultiplierAlgebra.coe_one]
  mul_one a := by ext x; simp [PsiEndoMultiplierAlgebra.coe_one]
  left_distrib a b c := by ext x; simp [ContinuousLinearMap.comp_add]
  right_distrib a b c := by ext x; simp [ContinuousLinearMap.add_comp]
  zero_mul a := by ext x; simp [PsiMultiplierSpace.coe_zero]
  mul_zero a := by ext x; simp [PsiMultiplierSpace.coe_zero]

instance instAlgebraComplexPsiEndoMultiplierAlgebra {Ψ : Set (Ω → ℂ)} :
    Algebra ℂ (PsiEndoMultiplierAlgebra Ψ Y) :=
  Algebra.ofModule
    (fun c f g ↦ by ext x y; simp [ContinuousLinearMap.smul_comp])
    (fun c f g ↦ by ext x y; simp)

noncomputable instance instNormedRingPsiEndoMultiplierAlgebra {Ψ : Set (Ω → ℂ)}
    [Fact (IsTestFunctionFamily Ψ)] :
    NormedRing (PsiEndoMultiplierAlgebra Ψ Y) where
  dist_eq _ _ := NormedAddCommGroup.dist_eq _ _
  norm_mul_le f g := psiNorm_comp_le f.2 g.2

noncomputable instance instNormedAlgebraComplexPsiEndoMultiplierAlgebra {Ψ : Set (Ω → ℂ)}
    [Fact (IsTestFunctionFamily Ψ)] :
    NormedAlgebra ℂ (PsiEndoMultiplierAlgebra Ψ Y) where
  norm_smul_le c f := by
    change psiNorm Ψ (fun x ↦ c • f.1 x) ≤ ‖c‖ * psiNorm Ψ f.1
    exact (psiNorm_smul Ψ c f.1).le

/-- Unit norm identity `‖(1 : PsiEndoMultiplierAlgebra Ψ Y)‖ = 1` when `Y` is nontrivial and
`Ω` is nonempty. -/
theorem PsiEndoMultiplierAlgebra.norm_one {Ψ : Set (Ω → ℂ)}
    (hΨ : IsTestFunctionFamily Ψ) [Nontrivial Y] [Nonempty Ω] :
    ‖(1 : PsiEndoMultiplierAlgebra Ψ Y)‖ = 1 := by
  rw [PsiMultiplierSpace.norm_def]
  refine le_antisymm
    ((isSchurAgler_iff_isInPsiMultiplier_and_psiNorm_le_one.mp
      (isSchurAgler_const_id (Y := Y) Ψ)).2) ?_
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  have h1 := (isInPsiMultiplier_const_id (Y := Y) Ψ).norm_apply_le_psiNorm hΨ x₀
  rwa [ContinuousLinearMap.norm_id] at h1

/-- The unital commutative Banach algebra `H^∞_Ψ(ℂ)` of scalar-valued `Ψ`-multipliers. -/
@[expose]
def ScalarPsiMultiplierAlgebra (Ψ : Set (Ω → ℂ)) : Type _ :=
  {φ : Ω → ℂ // IsInScalarPsiMultiplier Ψ φ}

/-- Extensionality for `ScalarPsiMultiplierAlgebra Ψ`. -/
@[ext]
theorem ScalarPsiMultiplierAlgebra.ext {Ψ : Set (Ω → ℂ)} {φ₁ φ₂ : ScalarPsiMultiplierAlgebra Ψ}
    (h : ∀ x : Ω, φ₁.1 x = φ₂.1 x) : φ₁ = φ₂ :=
  Subtype.ext (funext h)

instance instZeroScalarPsiMultiplierAlgebra {Ψ : Set (Ω → ℂ)} :
    Zero (ScalarPsiMultiplierAlgebra Ψ) where
  zero := ⟨0, ⟨0, le_rfl, fun _ _ _ _ _ ↦ by simp⟩⟩

instance instOneScalarPsiMultiplierAlgebra {Ψ : Set (Ω → ℂ)} :
    One (ScalarPsiMultiplierAlgebra Ψ) where
  one := ⟨fun _ ↦ 1, isInScalarPsiMultiplier_one Ψ⟩

instance instAddScalarPsiMultiplierAlgebra {Ψ : Set (Ω → ℂ)} :
    Add (ScalarPsiMultiplierAlgebra Ψ) where
  add φ₁ φ₂ := ⟨fun x ↦ φ₁.1 x + φ₂.1 x, φ₁.2.add φ₂.2⟩

instance instNegScalarPsiMultiplierAlgebra {Ψ : Set (Ω → ℂ)} :
    Neg (ScalarPsiMultiplierAlgebra Ψ) where
  neg φ := ⟨fun x ↦ -φ.1 x, by simpa using φ.2.smul (-1 : ℂ)⟩

instance instSubScalarPsiMultiplierAlgebra {Ψ : Set (Ω → ℂ)} :
    Sub (ScalarPsiMultiplierAlgebra Ψ) where
  sub φ₁ φ₂ := ⟨fun x ↦ φ₁.1 x - φ₂.1 x, by
    have heq : (fun x ↦ φ₁.1 x - φ₂.1 x) = fun x ↦ φ₁.1 x + (-1 : ℂ) * φ₂.1 x := by
      funext x; ring
    rw [heq]
    exact φ₁.2.add (φ₂.2.smul (-1 : ℂ))⟩

instance instMulScalarPsiMultiplierAlgebra {Ψ : Set (Ω → ℂ)} :
    Mul (ScalarPsiMultiplierAlgebra Ψ) where
  mul φ₁ φ₂ := ⟨fun x ↦ φ₁.1 x * φ₂.1 x, φ₁.2.mul φ₂.2⟩

instance instSMulComplexScalarPsiMultiplierAlgebra {Ψ : Set (Ω → ℂ)} :
    SMul ℂ (ScalarPsiMultiplierAlgebra Ψ) where
  smul c φ := ⟨fun x ↦ c * φ.1 x, φ.2.smul c⟩

noncomputable instance instNormScalarPsiMultiplierAlgebra {Ψ : Set (Ω → ℂ)} :
    Norm (ScalarPsiMultiplierAlgebra Ψ) where
  norm φ := scalarPsiNorm Ψ φ.1

theorem ScalarPsiMultiplierAlgebra.coe_zero (Ψ : Set (Ω → ℂ)) :
    ((0 : ScalarPsiMultiplierAlgebra Ψ).1) = 0 := rfl

theorem ScalarPsiMultiplierAlgebra.coe_one (Ψ : Set (Ω → ℂ)) :
    ((1 : ScalarPsiMultiplierAlgebra Ψ).1) = fun _ ↦ 1 := rfl

@[simp, grind =]
theorem ScalarPsiMultiplierAlgebra.coe_add {Ψ : Set (Ω → ℂ)}
    (φ₁ φ₂ : ScalarPsiMultiplierAlgebra Ψ) :
    (φ₁ + φ₂).1 = fun x ↦ φ₁.1 x + φ₂.1 x := rfl

@[simp, grind =]
theorem ScalarPsiMultiplierAlgebra.coe_neg {Ψ : Set (Ω → ℂ)}
    (φ : ScalarPsiMultiplierAlgebra Ψ) :
    (-φ).1 = fun x ↦ -φ.1 x := rfl

@[simp, grind =]
theorem ScalarPsiMultiplierAlgebra.coe_sub {Ψ : Set (Ω → ℂ)}
    (φ₁ φ₂ : ScalarPsiMultiplierAlgebra Ψ) :
    (φ₁ - φ₂).1 = fun x ↦ φ₁.1 x - φ₂.1 x := rfl

@[simp, grind =]
theorem ScalarPsiMultiplierAlgebra.coe_mul {Ψ : Set (Ω → ℂ)}
    (φ₁ φ₂ : ScalarPsiMultiplierAlgebra Ψ) :
    (φ₁ * φ₂).1 = fun x ↦ φ₁.1 x * φ₂.1 x := rfl

@[simp, grind =]
theorem ScalarPsiMultiplierAlgebra.coe_smul {Ψ : Set (Ω → ℂ)} (c : ℂ)
    (φ : ScalarPsiMultiplierAlgebra Ψ) :
    (c • φ).1 = fun x ↦ c * φ.1 x := rfl

theorem ScalarPsiMultiplierAlgebra.norm_def {Ψ : Set (Ω → ℂ)}
    (φ : ScalarPsiMultiplierAlgebra Ψ) :
    ‖φ‖ = scalarPsiNorm Ψ φ.1 := rfl

/-- Embed a test function `ψ ∈ Ψ` into `ScalarPsiMultiplierAlgebra Ψ`. -/
@[expose]
def ScalarPsiMultiplierAlgebra.ofTestFun {Ψ : Set (Ω → ℂ)} {ψ : Ω → ℂ} (hψ : ψ ∈ Ψ) :
    ScalarPsiMultiplierAlgebra Ψ :=
  ⟨ψ, (mem_scalarSchurAgler_testFun hψ).isInScalarPsiMultiplier⟩

@[simp, grind =]
theorem ScalarPsiMultiplierAlgebra.coe_ofTestFun {Ψ : Set (Ω → ℂ)} {ψ : Ω → ℂ} (hψ : ψ ∈ Ψ) :
    (ScalarPsiMultiplierAlgebra.ofTestFun hψ).1 = ψ := rfl

/-- Every test function `ψ ∈ Ψ` has norm at most `1` in `ScalarPsiMultiplierAlgebra Ψ`. -/
theorem ScalarPsiMultiplierAlgebra.norm_ofTestFun_le {Ψ : Set (Ω → ℂ)} {ψ : Ω → ℂ} (hψ : ψ ∈ Ψ) :
    ‖ScalarPsiMultiplierAlgebra.ofTestFun hψ‖ ≤ 1 :=
  scalarPsiNorm_le_one_of_mem hψ

/-- Unit-ball membership in `ScalarPsiMultiplierAlgebra Ψ` characterizes `SA_Ψ(ℂ)`. -/
theorem ScalarPsiMultiplierAlgebra.norm_le_one_iff_isScalarSchurAgler {Ψ : Set (Ω → ℂ)}
    (φ : ScalarPsiMultiplierAlgebra Ψ) :
    ‖φ‖ ≤ 1 ↔ IsScalarSchurAgler Ψ φ.1 := by
  rw [ScalarPsiMultiplierAlgebra.norm_def,
    isScalarSchurAgler_iff_isInScalarPsiMultiplier_and_scalarPsiNorm_le_one]
  exact ⟨fun h ↦ ⟨φ.2, h⟩, fun h ↦ h.2⟩

instance instAddCommGroupScalarPsiMultiplierAlgebra {Ψ : Set (Ω → ℂ)} :
    AddCommGroup (ScalarPsiMultiplierAlgebra Ψ) where
  add_assoc a b c := by ext x; exact add_assoc (a.1 x) (b.1 x) (c.1 x)
  zero_add a := by ext x; exact zero_add (a.1 x)
  add_zero a := by ext x; exact add_zero (a.1 x)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; exact neg_add_cancel (a.1 x)
  add_comm a b := by ext x; exact add_comm (a.1 x) (b.1 x)
  sub_eq_add_neg a b := by ext x; exact sub_eq_add_neg (a.1 x) (b.1 x)

instance instCommRingScalarPsiMultiplierAlgebra {Ψ : Set (Ω → ℂ)} :
    CommRing (ScalarPsiMultiplierAlgebra Ψ) where
  mul_assoc a b c := by ext x; exact mul_assoc (a.1 x) (b.1 x) (c.1 x)
  one_mul a := by ext x; exact one_mul (a.1 x)
  mul_one a := by ext x; exact mul_one (a.1 x)
  left_distrib a b c := by ext x; exact left_distrib (a.1 x) (b.1 x) (c.1 x)
  right_distrib a b c := by ext x; exact right_distrib (a.1 x) (b.1 x) (c.1 x)
  zero_mul a := by ext x; exact zero_mul (a.1 x)
  mul_zero a := by ext x; exact mul_zero (a.1 x)
  mul_comm a b := by ext x; exact mul_comm (a.1 x) (b.1 x)

instance instModuleComplexScalarPsiMultiplierAlgebra {Ψ : Set (Ω → ℂ)} :
    Module ℂ (ScalarPsiMultiplierAlgebra Ψ) where
  one_smul a := by ext x; exact one_mul (a.1 x)
  mul_smul c₁ c₂ a := by ext x; exact mul_assoc c₁ c₂ (a.1 x)
  smul_zero c := by ext _; exact mul_zero c
  smul_add c a b := by ext x; exact mul_add c (a.1 x) (b.1 x)
  add_smul c₁ c₂ a := by ext x; exact add_mul c₁ c₂ (a.1 x)
  zero_smul a := by ext x; exact zero_mul (a.1 x)

instance instAlgebraComplexScalarPsiMultiplierAlgebra {Ψ : Set (Ω → ℂ)} :
    Algebra ℂ (ScalarPsiMultiplierAlgebra Ψ) :=
  Algebra.ofModule
    (fun c φ₁ φ₂ ↦ by ext x; exact mul_assoc c (φ₁.1 x) (φ₂.1 x))
    (fun c φ₁ φ₂ ↦ by ext x; exact mul_left_comm (φ₁.1 x) c (φ₂.1 x))

/-- `NormedAddCommGroup` structure on `ScalarPsiMultiplierAlgebra Ψ` for a test-function family
`Ψ`. -/
@[expose, instance_reducible]
noncomputable def ScalarPsiMultiplierAlgebra.normedAddCommGroup {Ψ : Set (Ω → ℂ)}
    (hΨ : IsTestFunctionFamily Ψ) :
    NormedAddCommGroup (ScalarPsiMultiplierAlgebra Ψ) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun φ ↦ φ.2.scalarPsiNorm_nonneg
      norm_smul := fun c φ ↦ scalarPsiNorm_smul Ψ c φ.1
      norm_triangle := fun φ₁ φ₂ ↦ scalarPsiNorm_add_le φ₁.2 φ₂.2
      norm_eq_zero_iff := fun φ ↦
        ⟨fun h0 ↦ Subtype.ext (φ.2.eq_zero_of_scalarPsiNorm_eq_zero hΨ h0),
         fun h0 ↦ by subst h0; exact scalarPsiNorm_zero Ψ⟩ }

noncomputable instance instNormedAddCommGroupScalarPsiMultiplierAlgebra {Ψ : Set (Ω → ℂ)}
    [Fact (IsTestFunctionFamily Ψ)] :
    NormedAddCommGroup (ScalarPsiMultiplierAlgebra Ψ) :=
  ScalarPsiMultiplierAlgebra.normedAddCommGroup Fact.out

noncomputable instance instNormedCommRingScalarPsiMultiplierAlgebra {Ψ : Set (Ω → ℂ)}
    [Fact (IsTestFunctionFamily Ψ)] :
    NormedCommRing (ScalarPsiMultiplierAlgebra Ψ) where
  dist_eq _ _ := NormedAddCommGroup.dist_eq _ _
  norm_mul_le φ₁ φ₂ := scalarPsiNorm_mul_le φ₁.2 φ₂.2

noncomputable instance instNormedAlgebraComplexScalarPsiMultiplierAlgebra {Ψ : Set (Ω → ℂ)}
    [Fact (IsTestFunctionFamily Ψ)] :
    NormedAlgebra ℂ (ScalarPsiMultiplierAlgebra Ψ) where
  norm_smul_le c φ := by
    change scalarPsiNorm Ψ (fun x ↦ c * φ.1 x) ≤ ‖c‖ * scalarPsiNorm Ψ φ.1
    exact (scalarPsiNorm_smul Ψ c φ.1).le

@[expose]
noncomputable instance instCompleteSpaceScalarPsiMultiplierAlgebra {Ψ : Set (Ω → ℂ)}
    [Fact (IsTestFunctionFamily Ψ)] :
    CompleteSpace (ScalarPsiMultiplierAlgebra Ψ) := by
  let toOp : ScalarPsiMultiplierAlgebra Ψ → PsiMultiplierSpace Ψ ℂ ℂ := fun φ ↦
    ⟨fun x ↦ ContinuousLinearMap.mul ℂ ℂ (φ.1 x),
      isInScalarPsiMultiplier_iff_isInPsiMultiplier_mul.mp φ.2⟩
  have hiso : Isometry toOp := by
    refine Isometry.of_dist_eq fun φ₁ φ₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, PsiMultiplierSpace.norm_def,
      ScalarPsiMultiplierAlgebra.norm_def, scalarPsiNorm_eq_psiNorm_mul]
    congr 1
    funext x
    ext1
    rw [PsiMultiplierSpace.coe_sub]
    simp [toOp, ContinuousLinearMap.mul_apply']
  have hrange : Set.range toOp =
      {f : PsiMultiplierSpace Ψ ℂ ℂ | ∀ x : Ω, f.1 x = ContinuousLinearMap.mul ℂ ℂ (f.1 x 1)} := by
    ext f
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨?_, fun hf ↦ ?_⟩
    · rintro ⟨φ, rfl⟩ x
      ext1
      simp [toOp, ContinuousLinearMap.mul_apply']
    · have hmem : IsInScalarPsiMultiplier Ψ (fun x ↦ f.1 x 1) := by
        rw [isInScalarPsiMultiplier_iff_isInPsiMultiplier_mul]
        have heq : (fun x : Ω ↦ ContinuousLinearMap.mul ℂ ℂ (f.1 x 1)) = f.1 := by
          funext x; exact (hf x).symm
        rw [heq]; exact f.2
      refine ⟨⟨fun x ↦ f.1 x 1, hmem⟩, ?_⟩
      ext x
      have hx : ContinuousLinearMap.mul ℂ ℂ (f.1 x 1) = f.1 x := (hf x).symm
      exact DFunLike.congr_fun hx _
  have hclosed : IsClosed (Set.range toOp) := by
    rw [hrange]
    have hset : {f : PsiMultiplierSpace Ψ ℂ ℂ |
        ∀ x : Ω, f.1 x = ContinuousLinearMap.mul ℂ ℂ (f.1 x 1)} =
        ⋂ x : Ω, {f : PsiMultiplierSpace Ψ ℂ ℂ |
          f.1 x = ContinuousLinearMap.mul ℂ ℂ (f.1 x 1)} := by
      ext f; simp
    rw [hset]
    refine isClosed_iInter fun x ↦ ?_
    have hev : Continuous (fun f : PsiMultiplierSpace Ψ ℂ ℂ ↦ f.1 x) := by
      rw [continuous_iff_continuousAt]
      intro f
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun {g} hg ↦ ?_⟩
      rw [dist_eq_norm, PsiMultiplierSpace.norm_def] at hg
      rw [dist_eq_norm]
      exact ((g - f).2.norm_apply_le_psiNorm Fact.out x).trans_lt hg
    exact isClosed_eq hev
      ((ContinuousLinearMap.mul ℂ ℂ).continuous.comp
        ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).continuous.comp hev))
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchy : CauchySeq (fun n ↦ toOp (u n)) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn ↦ by rw [hiso.dist_eq]; exact hN m hm n hn⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hLmem : L ∈ Set.range toOp :=
    hclosed.mem_of_tendsto hL (Filter.Eventually.of_forall fun n ↦ ⟨u n, rfl⟩)
  obtain ⟨φ, rfl⟩ := hLmem
  refine ⟨φ, ?_⟩
  rw [Metric.tendsto_atTop] at hL ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hL ε hε
  exact ⟨N, fun n hn ↦ by rw [← hiso.dist_eq]; exact hN n hn⟩

end BundledBanachAlgebras

end PaperLib.SchurAgler
