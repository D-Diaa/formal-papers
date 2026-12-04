/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup

import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Trace.Partial
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.Topology.Instances.Matrix

/-!
# Conditional Expectation as Subsystem Haar Twirling

Unitary `ℓ²` operator-norm invariance, exact representation of the quantum spin conditional
expectation `inclusion ∘ expectation` onto `Λ \ X` as the normalized Haar-measure unitary twirl
over `X`, and an `ℓ²` operator-norm proximity bound from approximate unitary commutativity under
standard Lean axioms.

## Main declarations

* `QuantumSpin.l2_opNorm_unitary_le_one`, `QuantumSpin.l2_opNorm_mul_unitary_eq`,
  `QuantumSpin.l2_opNorm_unitary_conj_eq`: `ℓ²` operator-norm bound and invariance under
  multiplication and conjugation by elements of `Matrix.unitaryGroup`.
* `QuantumSpin.inclusion_expectation_eq_integral_unitary_conj`: representation of
  `TauCeti.QuantumSpin.inclusion ∘ TauCeti.QuantumSpin.expectation` onto `Λ \ X` as the Bochner
  integral over `Matrix.unitaryGroup (X → S) ℂ` against `TauCeti.haarProb`.
* `QuantumSpin.l2_opNorm_sub_inclusion_expectation_le`: `ℓ²` operator-norm error bound between `O`
  and its conditional expectation onto `X ⊆ Λ` in terms of commutators with unitaries on `Λ \ X`.
-/

public section

noncomputable section

open MeasureTheory
open scoped Kronecker Matrix Matrix.Norms.L2Operator

namespace QuantumSpin

/-! ### 1. Unitary operator-norm invariance -/

section UnitaryNorm

/-- Every unitary matrix has `ℓ²` operator norm at most `1`, including in dimension zero. -/
theorem l2_opNorm_unitary_le_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n 𝕜) : ‖(U : Matrix n n 𝕜)‖ ≤ 1 := by
  have hmul : ‖(U : Matrix n n 𝕜)‖ * ‖(U : Matrix n n 𝕜)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self (U : Matrix n n 𝕜),
      ← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.2]
    exact Matrix.l2_opNorm_one_le
  by_contra! h
  nlinarith

private lemma l2_opNorm_unitary_mul_eq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (U : Matrix.unitaryGroup m 𝕜) (A : Matrix m n 𝕜) :
    ‖(U : Matrix m m 𝕜) * A‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · calc
      ‖(U : Matrix m m 𝕜) * A‖ ≤ ‖(U : Matrix m m 𝕜)‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right (l2_opNorm_unitary_le_one U) (norm_nonneg A)
      _ = ‖A‖ := one_mul _
  · have hA : A = (U : Matrix m m 𝕜)ᴴ * ((U : Matrix m m 𝕜) * A) := by
      rw [← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.2,
        Matrix.one_mul]
    have hUs : ‖(U : Matrix m m 𝕜)ᴴ‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact l2_opNorm_unitary_le_one U
    calc
      ‖A‖ = ‖(U : Matrix m m 𝕜)ᴴ * ((U : Matrix m m 𝕜) * A)‖ := congrArg norm hA
      _ ≤ ‖(U : Matrix m m 𝕜)ᴴ‖ * ‖(U : Matrix m m 𝕜) * A‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ 1 * ‖(U : Matrix m m 𝕜) * A‖ := mul_le_mul_of_nonneg_right hUs (norm_nonneg _)
      _ = ‖(U : Matrix m m 𝕜) * A‖ := one_mul _

/-- Right multiplication by a unitary matrix preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_mul_unitary_eq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) (U : Matrix.unitaryGroup n 𝕜) :
    ‖A * (U : Matrix n n 𝕜)‖ = ‖A‖ := by
  refine le_antisymm ?_ ?_
  · calc
      ‖A * (U : Matrix n n 𝕜)‖ ≤ ‖A‖ * ‖(U : Matrix n n 𝕜)‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left (l2_opNorm_unitary_le_one U) (norm_nonneg A)
      _ = ‖A‖ := mul_one _
  · have hA : A = (A * (U : Matrix n n 𝕜)) * (U : Matrix n n 𝕜)ᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem U.2,
        Matrix.mul_one]
    have hUs : ‖(U : Matrix n n 𝕜)ᴴ‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact l2_opNorm_unitary_le_one U
    calc
      ‖A‖ = ‖(A * (U : Matrix n n 𝕜)) * (U : Matrix n n 𝕜)ᴴ‖ := congrArg norm hA
      _ ≤ ‖A * (U : Matrix n n 𝕜)‖ * ‖(U : Matrix n n 𝕜)ᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ ‖A * (U : Matrix n n 𝕜)‖ * 1 := mul_le_mul_of_nonneg_left hUs (norm_nonneg _)
      _ = ‖A * (U : Matrix n n 𝕜)‖ := mul_one _

/-- Conjugation by a unitary matrix preserves the `ℓ²` operator norm. -/
theorem l2_opNorm_unitary_conj_eq {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n 𝕜) (A : Matrix n n 𝕜) :
    ‖(U : Matrix n n 𝕜) * A * (U : Matrix n n 𝕜)ᴴ‖ = ‖A‖ := by
  have hUs : (U : Matrix n n 𝕜)ᴴ = ((star U : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜) := rfl
  rw [hUs, l2_opNorm_mul_unitary_eq, l2_opNorm_unitary_mul_eq]

end UnitaryNorm

/-! ### 2. Haar-twirl formula for conditional expectation -/

section ConditionalExpectationTwirl

private def applyCLM {m : Type*} [Fintype m] [DecidableEq m] (i j : m) : Matrix m m ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact Matrix.norm_apply_le_l2_opNorm M i j

private lemma integral_apply_eq {α m : Type*} [MeasurableSpace α] [Fintype m] [DecidableEq m]
    {μ : Measure α} {f : α → Matrix m m ℂ} (hf : Integrable f μ) (i j : m) :
    (∫ x, f x ∂μ) i j = ∫ x, f x i j ∂μ := ((applyCLM i j).integral_comp_comm hf).symm

private lemma integrable_kroneckerLeft_conj {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (M : Matrix (m × n) (m × n) ℂ) :
    Integrable (fun U : Matrix.unitaryGroup m ℂ ↦
      ((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ)) * M *
        ((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ))ᴴ)
      (TauCeti.haarProb (Matrix.unitaryGroup m ℂ)) :=
  TauCeti.integrable_continuousMap _ ⟨_,
    ((continuous_subtype_val.matrix_kronecker continuous_const).mul continuous_const).mul
      (continuous_subtype_val.matrix_kronecker continuous_const).matrix_conjTranspose⟩

private lemma kroneckerLeft_conj_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℂ) (M : Matrix (m × n) (m × n) ℂ) (i j : m) (a b : n) :
    ((A ⊗ₖ (1 : Matrix n n ℂ)) * M * (A ⊗ₖ (1 : Matrix n n ℂ))ᴴ) (i, a) (j, b) =
      (A * M.submatrix (·, a) (·, b) * Aᴴ) i j := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, Matrix.submatrix_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, apply_ite star, star_zero]
  rw [Finset.sum_comm, Finset.sum_eq_single b]
  · simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_eq_single a]
    · simp
    · intro c _ hca; simp [hca.symm]
    · exact fun ha ↦ (ha (Finset.mem_univ a)).elim
  · intro c _ hcb; simp [hcb.symm]
  · exact fun hb ↦ (hb (Finset.mem_univ b)).elim

private lemma integral_kroneckerLeft_conj_eq {m n : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] [Fintype n] [DecidableEq n] (M : Matrix (m × n) (m × n) ℂ) :
    (∫ U : Matrix.unitaryGroup m ℂ,
      ((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ)) * M *
        ((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ))ᴴ
          ∂TauCeti.haarProb (Matrix.unitaryGroup m ℂ)) =
      ((Fintype.card m : ℂ)⁻¹ • (1 : Matrix m m ℂ)) ⊗ₖ M.partialTraceLeft := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [integral_apply_eq (integrable_kroneckerLeft_conj M) (i, a) (j, b),
    show (fun U : Matrix.unitaryGroup m ℂ ↦ (((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ)) * M *
        ((U : Matrix m m ℂ) ⊗ₖ (1 : Matrix n n ℂ))ᴴ) (i, a) (j, b)) =
      fun U : Matrix.unitaryGroup m ℂ ↦
        ((U : Matrix m m ℂ) * M.submatrix (·, a) (·, b) * (U : Matrix m m ℂ)ᴴ) i j from
      funext fun U ↦ kroneckerLeft_conj_apply (U : Matrix m m ℂ) M i j a b,
    ← integral_apply_eq (Matrix.integrable_unitaryGroup_conj (M.submatrix (·, a) (·, b))) i j,
    ← Matrix.haarTwirl_def, Matrix.haarTwirl_eq_trace_smul_one]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply,
    Matrix.partialTraceLeft_apply, Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply,
    div_eq_mul_inv]
  ring

private lemma continuous_inclusion_unitary_conj {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] {X Λ : Finset L} (h : X ⊆ Λ) (O : Matrix (Λ → S) (Λ → S) ℂ) :
    Continuous (fun U : Matrix.unitaryGroup (X → S) ℂ ↦
      TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ) * O *
        (TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ))ᴴ) := by
  have hinc : Continuous (TauCeti.QuantumSpin.inclusion (R := ℂ) (S := S) h) := by
    refine continuous_matrix fun σ τ ↦ ?_
    simp only [TauCeti.QuantumSpin.inclusion_apply]
    split_ifs <;> [exact continuous_id.matrix_elem _ _; exact continuous_const]
  have hc : Continuous (fun U : Matrix.unitaryGroup (X → S) ℂ ↦
      TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ)) :=
    hinc.comp continuous_subtype_val
  exact (hc.mul continuous_const).mul hc.matrix_conjTranspose

private lemma integrable_inclusion_unitary_conj {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] {X Λ : Finset L} (h : X ⊆ Λ) (O : Matrix (Λ → S) (Λ → S) ℂ) :
    Integrable (fun U : Matrix.unitaryGroup (X → S) ℂ ↦
      TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ) * O *
        (TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ))ᴴ)
      (TauCeti.haarProb (Matrix.unitaryGroup (X → S) ℂ)) :=
  TauCeti.integrable_continuousMap _ ⟨_, continuous_inclusion_unitary_conj h O⟩

private lemma inclusion_mem_unitaryGroup {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]
    {X Λ : Finset L} (h : X ⊆ Λ) (U : Matrix.unitaryGroup (X → S) ℂ) :
    TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ) ∈
      Matrix.unitaryGroup (Λ → S) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', ← map_star, ← map_mul, Unitary.star_mul_self_of_mem U.2,
    map_one]

private def glueConfig {L S : Type*} [DecidableEq L] {X Λ : Finset L} (σ : Λ → S) (x : X → S) :
    Λ → S :=
  fun i ↦ if hi : (i : L) ∈ X then x ⟨i.1, hi⟩ else σ i

private lemma configurationEquiv_symm_glue {L S : Type*} [DecidableEq L] {X Λ : Finset L}
    (h : X ⊆ Λ) (σ : Λ → S) (x : X → S) :
    (TauCeti.QuantumSpin.configurationEquiv h).symm
        (x, (TauCeti.QuantumSpin.configurationEquiv h σ).2) = glueConfig σ x := by
  ext i
  by_cases hi : (i : L) ∈ X
  · simp [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem h _ hi, glueConfig, hi]
  · simp [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem h _ hi, glueConfig, hi]

private lemma integral_inclusion_unitary_conj_apply {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] [Nonempty S] {X Λ : Finset L} (h : X ⊆ Λ) (O : Matrix (Λ → S) (Λ → S) ℂ)
    (σ τ : Λ → S) :
    (∫ U : Matrix.unitaryGroup (X → S) ℂ,
      TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ) * O *
        (TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ))ᴴ
          ∂TauCeti.haarProb (Matrix.unitaryGroup (X → S) ℂ)) σ τ =
      if ∀ i : Λ, (i : L) ∈ X → σ i = τ i then
        (Fintype.card (X → S) : ℂ)⁻¹ * ∑ x : X → S, O (glueConfig σ x) (glueConfig τ x)
      else 0 := by
  let e := TauCeti.QuantumSpin.configurationEquiv (S := S) h
  let T : Matrix (Λ → S) (Λ → S) ℂ := ∫ U : Matrix.unitaryGroup (X → S) ℂ,
    TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ) * O *
      (TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ))ᴴ
        ∂TauCeti.haarProb (Matrix.unitaryGroup (X → S) ℂ)
  have hsub : T.submatrix e.symm e.symm =
      ∫ U : Matrix.unitaryGroup (X → S) ℂ,
        ((U : Matrix (X → S) (X → S) ℂ) ⊗ₖ (1 : Matrix ({i : Λ // (i : L) ∉ X} → S) _ ℂ)) *
          O.submatrix e.symm e.symm * ((U : Matrix (X → S) (X → S) ℂ) ⊗ₖ
            (1 : Matrix ({i : Λ // (i : L) ∉ X} → S) _ ℂ))ᴴ
          ∂TauCeti.haarProb (Matrix.unitaryGroup (X → S) ℂ) := by
    ext p q
    dsimp only [T]
    rw [Matrix.submatrix_apply,
      integral_apply_eq (integrable_inclusion_unitary_conj h O) (e.symm p) (e.symm q),
      integral_apply_eq (integrable_kroneckerLeft_conj (O.submatrix e.symm e.symm)) p q]
    congr 1
    funext U
    have hconj : ((TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ) * O *
        (TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ))ᴴ).submatrix
          e.symm e.symm) =
        ((U : Matrix (X → S) (X → S) ℂ) ⊗ₖ (1 : Matrix ({i : Λ // (i : L) ∉ X} → S) _ ℂ)) *
          O.submatrix e.symm e.symm * ((U : Matrix (X → S) (X → S) ℂ) ⊗ₖ
            (1 : Matrix ({i : Λ // (i : L) ∉ X} → S) _ ℂ))ᴴ := by
      rw [← Matrix.submatrix_mul_equiv _ _ _ e.symm, ← Matrix.submatrix_mul_equiv _ _ _ e.symm,
        ← Matrix.conjTranspose_submatrix, TauCeti.QuantumSpin.submatrix_inclusion h,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    exact congr_fun₂ hconj p q
  have hentry : T σ τ = (T.submatrix e.symm e.symm) (e σ) (e τ) := by
    simp [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  change T σ τ = _
  rw [hentry, hsub, integral_kroneckerLeft_conj_eq]
  simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.partialTraceLeft_apply, Matrix.submatrix_apply]
  simp_rw [show ∀ ρ x, e.symm (x, (e ρ).2) = glueConfig ρ x from configurationEquiv_symm_glue h]
  by_cases hagree : ∀ i : Λ, (i : L) ∈ X → σ i = τ i
  · have he1 : (e σ).1 = (e τ).1 := funext fun i ↦ by simp [e, hagree ⟨i.1, h i.2⟩ i.2]
    rw [he1, Matrix.one_apply_eq, mul_one]
    exact (ite_eq_left_iff.mpr fun hfalse ↦ (hfalse hagree).elim).symm
  · have he1 : (e σ).1 ≠ (e τ).1 := fun heq ↦ hagree fun i hi ↦ by
      have := congr_fun heq ⟨i.1, hi⟩
      simpa [e] using this
    rw [Matrix.one_apply_ne he1, mul_zero, zero_mul]
    exact (ite_eq_right_iff.mpr fun htrue ↦ (hagree htrue).elim).symm

private def sdiffComplementEquiv {L : Type*} [DecidableEq L] {X Λ : Finset L} (h : X ⊆ Λ) :
    ↥X ≃ {i : Λ // (i : L) ∉ Λ \ X} where
  toFun i := ⟨⟨i.1, h i.2⟩, fun hi ↦ (Finset.mem_sdiff.mp hi).2 i.2⟩
  invFun i := ⟨i.1.1, by have hmem := i.1.2; have hn := i.2; simp_all⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Conditional expectation via subsystem Haar twirl:** when `S` is nonempty, the conditional
expectation onto `Λ \ X` embedded into `Λ` equals the normalized Haar average of unitary
conjugations supported in `X ⊆ Λ`. -/
theorem inclusion_expectation_eq_integral_unitary_conj {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] [Nonempty S] {X Λ : Finset L} (h : X ⊆ Λ) (O : Matrix (Λ → S) (Λ → S) ℂ) :
    TauCeti.QuantumSpin.inclusion (Finset.sdiff_subset (s := Λ) (t := X))
        (TauCeti.QuantumSpin.expectation (Finset.sdiff_subset (s := Λ) (t := X)) O) =
      ∫ U : Matrix.unitaryGroup (X → S) ℂ,
        TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ) * O *
          (TauCeti.QuantumSpin.inclusion h (U : Matrix (X → S) (X → S) ℂ))ᴴ
            ∂TauCeti.haarProb (Matrix.unitaryGroup (X → S) ℂ) := by
  let hs : Λ \ X ⊆ Λ := Finset.sdiff_subset
  let c := TauCeti.QuantumSpin.configurationEquiv (S := S) hs
  let eComp : (X → S) ≃ ({i : Λ // (i : L) ∉ Λ \ X} → S) :=
    Equiv.arrowCongr (sdiffComplementEquiv h) (Equiv.refl S)
  ext σ τ
  rw [integral_inclusion_unitary_conj_apply h O σ τ, TauCeti.QuantumSpin.inclusion_apply,
    TauCeti.QuantumSpin.expectation_apply, Matrix.smul_apply, smul_eq_mul,
    TauCeti.QuantumSpin.partialTrace_apply]
  have hagree : (∀ i : Λ, (i : L) ∉ Λ \ X → σ i = τ i) ↔
      (∀ i : Λ, (i : L) ∈ X → σ i = τ i) := forall_congr' fun i ↦ by simp [i.2]
  have hglue (ρ : Λ → S) (x : X → S) :
      glueConfig ρ x = c.symm (Finset.restrict₂ (π := fun _ ↦ S) hs ρ, eComp x) := by
    ext i
    by_cases hi : (i : L) ∈ X
    · rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem _ _
        fun hmem ↦ (Finset.mem_sdiff.mp hmem).2 hi]
      simp [glueConfig, hi, eComp, sdiffComplementEquiv]
    · rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem _ _
        (Finset.mem_sdiff.mpr ⟨i.2, hi⟩)]
      simp [glueConfig, hi]
  refine if_congr hagree ?_ rfl
  rw [Fintype.card_congr eComp]
  congr 1
  simp_rw [hglue]
  exact (eComp.sum_comp fun ζ ↦
    O (c.symm (Finset.restrict₂ (π := fun _ ↦ S) hs σ, ζ))
      (c.symm (Finset.restrict₂ (π := fun _ ↦ S) hs τ, ζ))).symm

/-- **Approximate unitary invariance implies conditional-expectation localization:** if `O`
commutes with every unitary supported in `Λ \ X` up to `ℓ²` operator-norm error `δ`, then
`‖O - inclusion h (expectation h O)‖ ≤ δ`. -/
theorem l2_opNorm_sub_inclusion_expectation_le {L S : Type*} [DecidableEq L] [Fintype S]
    [DecidableEq S] [Nonempty S] {X Λ : Finset L} (h : X ⊆ Λ) (O : Matrix (Λ → S) (Λ → S) ℂ)
    {δ : ℝ}
    (hcomm : ∀ U : Matrix.unitaryGroup (↥(Λ \ X) → S) ℂ,
      ‖O * TauCeti.QuantumSpin.inclusion (Finset.sdiff_subset (s := Λ) (t := X))
          (U : Matrix (↥(Λ \ X) → S) (↥(Λ \ X) → S) ℂ) -
        TauCeti.QuantumSpin.inclusion (Finset.sdiff_subset (s := Λ) (t := X))
          (U : Matrix (↥(Λ \ X) → S) (↥(Λ \ X) → S) ℂ) * O‖ ≤ δ) :
    ‖O - TauCeti.QuantumSpin.inclusion h (TauCeti.QuantumSpin.expectation h O)‖ ≤ δ := by
  let hs : Λ \ X ⊆ Λ := Finset.sdiff_subset
  have hcongr : ∀ {X₁ X₂ : Finset L} (heq : X₁ = X₂) (h₁ : X₁ ⊆ Λ) (h₂ : X₂ ⊆ Λ),
      TauCeti.QuantumSpin.inclusion h₁ (TauCeti.QuantumSpin.expectation h₁ O) =
        TauCeti.QuantumSpin.inclusion h₂ (TauCeti.QuantumSpin.expectation h₂ O) := by
    intro X₁ X₂ heq h₁ h₂
    subst heq
    rfl
  have hexp : TauCeti.QuantumSpin.inclusion h (TauCeti.QuantumSpin.expectation h O) =
      ∫ U : Matrix.unitaryGroup (↥(Λ \ X) → S) ℂ,
        TauCeti.QuantumSpin.inclusion hs
            (U : Matrix (↥(Λ \ X) → S) (↥(Λ \ X) → S) ℂ) * O *
          (TauCeti.QuantumSpin.inclusion hs
            (U : Matrix (↥(Λ \ X) → S) (↥(Λ \ X) → S) ℂ))ᴴ
            ∂TauCeti.haarProb (Matrix.unitaryGroup (↥(Λ \ X) → S) ℂ) := by
    rw [← hcongr (Finset.sdiff_sdiff_eq_self h)
      (Finset.sdiff_subset (s := Λ) (t := Λ \ X)) h]
    exact inclusion_expectation_eq_integral_unitary_conj hs O
  rw [hexp, show O - ∫ U : Matrix.unitaryGroup (↥(Λ \ X) → S) ℂ,
        TauCeti.QuantumSpin.inclusion hs
            (U : Matrix (↥(Λ \ X) → S) (↥(Λ \ X) → S) ℂ) * O *
          (TauCeti.QuantumSpin.inclusion hs
            (U : Matrix (↥(Λ \ X) → S) (↥(Λ \ X) → S) ℂ))ᴴ
            ∂TauCeti.haarProb (Matrix.unitaryGroup (↥(Λ \ X) → S) ℂ) =
      (∫ _ : Matrix.unitaryGroup (↥(Λ \ X) → S) ℂ, O ∂TauCeti.haarProb _) -
        ∫ U : Matrix.unitaryGroup (↥(Λ \ X) → S) ℂ,
          TauCeti.QuantumSpin.inclusion hs
              (U : Matrix (↥(Λ \ X) → S) (↥(Λ \ X) → S) ℂ) * O *
            (TauCeti.QuantumSpin.inclusion hs
              (U : Matrix (↥(Λ \ X) → S) (↥(Λ \ X) → S) ℂ))ᴴ
              ∂TauCeti.haarProb (Matrix.unitaryGroup (↥(Λ \ X) → S) ℂ) by
      rw [integral_const, probReal_univ, one_smul],
    ← integral_sub (integrable_const O) (integrable_inclusion_unitary_conj hs O)]
  refine (MeasureTheory.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun U ↦ ?_))
    |>.trans_eq (by rw [probReal_univ, mul_one])
  let V : Matrix.unitaryGroup (Λ → S) ℂ := ⟨_, inclusion_mem_unitaryGroup hs U⟩
  have hid : O - (V : Matrix (Λ → S) (Λ → S) ℂ) * O * (V : Matrix (Λ → S) (Λ → S) ℂ)ᴴ =
      (O * (V : Matrix (Λ → S) (Λ → S) ℂ) - (V : Matrix (Λ → S) (Λ → S) ℂ) * O) *
        (V : Matrix (Λ → S) (Λ → S) ℂ)ᴴ := by
    rw [sub_mul, Matrix.mul_assoc O, ← Matrix.star_eq_conjTranspose,
      Unitary.mul_star_self_of_mem V.2, Matrix.mul_one]
  have hVs : (V : Matrix (Λ → S) (Λ → S) ℂ)ᴴ =
      ((star V : Matrix.unitaryGroup (Λ → S) ℂ) : Matrix (Λ → S) (Λ → S) ℂ) := rfl
  change ‖O - (V : Matrix (Λ → S) (Λ → S) ℂ) * O * (V : Matrix (Λ → S) (Λ → S) ℂ)ᴴ‖ ≤ δ
  rw [hid, hVs, l2_opNorm_mul_unitary_eq]
  exact hcomm U

end ConditionalExpectationTwirl

end QuantumSpin
