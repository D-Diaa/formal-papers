module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Topology.Algebra.UnitaryGroup

import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Normalized Unitary Haar Measure, Weingarten Moments, and Spectral Convergence in Probability

Normalized Haar probability measure on `Matrix.unitaryGroup n ℂ`, exact first- and second-degree
unitary Weingarten conjugation moments proved by elementary subgroup invariance under standard
Lean axioms, and convergence in probability of random probability measures on `ℝ` with respect to
the Lévy–Prokhorov metric.

## Main declarations

* `Matrix.unitaryHaarMeasure`, `Matrix.unitaryHaarMeasure_def`,
  `Matrix.isProbabilityMeasure_unitaryHaarMeasure`, `Matrix.isHaarMeasure_unitaryHaarMeasure`,
  `Matrix.isMulLeftInvariant_unitaryHaarMeasure`, `Matrix.isMulRightInvariant_unitaryHaarMeasure`,
  `Matrix.isInvInvariant_unitaryHaarMeasure`,
  `Matrix.eq_unitaryHaarMeasure_of_isMulLeftInvariant`,
  `Matrix.measurePreserving_mul_left_unitaryHaarMeasure`,
  `Matrix.measurePreserving_mul_right_unitaryHaarMeasure`,
  `Matrix.measurePreserving_inv_unitaryHaarMeasure`,
  `Matrix.integral_unitaryHaarMeasure_mul_left`,
  `Matrix.integral_unitaryHaarMeasure_mul_right`, `Matrix.integral_unitaryHaarMeasure_inv`.
* `Matrix.integral_unitaryHaarMeasure_conjTranspose_mul_self_apply`,
  `Matrix.integral_unitaryHaarMeasure_mul_conjTranspose_self_apply`,
  `Matrix.integral_unitaryHaarMeasure_conjTranspose_mul_self`,
  `Matrix.integral_unitaryHaarMeasure_mul_conjTranspose_self`,
  `Matrix.integral_unitaryHaarMeasure_trace_mul_conjTranspose_mul`,
  `Matrix.integral_unitaryHaarMeasure_trace_mul_mul_conjTranspose`.
* `Matrix.weingartenAlpha`, `Matrix.weingartenBeta`,
  `Matrix.integral_unitaryHaarMeasure_trace_mul_conj_mul_conj`,
  `Matrix.integral_unitaryHaarMeasure_trace_mul_conj_mul_trace_mul_conj`,
  `Matrix.integral_unitaryHaarMeasure_trace_mul_conj_sq`, and `IsStarProjection` specializations
  including `Matrix.integral_unitaryHaarMeasure_norm_trace_mul_conj_sub_sq_of_isStarProjection`.
* `ProbabilityTheory.TendstoSpectralMeasureInProb` and its congruence, deterministic-limit,
  `MeasureTheory.TendstoInMeasure`, Slutsky perturbation, and uniqueness theorems.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal

namespace Matrix

/-! ### Normalized Haar probability measure on `Matrix.unitaryGroup n ℂ` -/

section UnitaryHaarMeasure

variable (n : Type*) [Fintype n] [DecidableEq n]

/-- The normalized Haar probability measure on the compact unitary matrix group
`Matrix.unitaryGroup n ℂ`, normalized so the whole group `⊤` has measure `1`. -/
noncomputable def unitaryHaarMeasure : Measure (Matrix.unitaryGroup n ℂ) :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup n ℂ))

/-- Definitional unfolding of `Matrix.unitaryHaarMeasure`. -/
theorem unitaryHaarMeasure_def :
    unitaryHaarMeasure n =
      Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup n ℂ)) := by
  rfl

/-- `Matrix.unitaryHaarMeasure n` is a Haar measure on `Matrix.unitaryGroup n ℂ`. -/
instance isHaarMeasure_unitaryHaarMeasure : Measure.IsHaarMeasure (unitaryHaarMeasure n) := by
  rw [unitaryHaarMeasure_def]; infer_instance

/-- `Matrix.unitaryHaarMeasure n` is invariant under left multiplication on
`Matrix.unitaryGroup n ℂ`. -/
instance isMulLeftInvariant_unitaryHaarMeasure :
    Measure.IsMulLeftInvariant (unitaryHaarMeasure n) := by
  rw [unitaryHaarMeasure_def]; infer_instance

/-- `Matrix.unitaryHaarMeasure n` is a probability measure (`unitaryHaarMeasure n Set.univ = 1`).
-/
instance isProbabilityMeasure_unitaryHaarMeasure :
    IsProbabilityMeasure (unitaryHaarMeasure n) where
  measure_univ := by
    rw [unitaryHaarMeasure_def, ← TopologicalSpace.PositiveCompacts.coe_top]
    exact Measure.haarMeasure_self

/-- `Matrix.unitaryHaarMeasure n` is invariant under right multiplication on the compact group
`Matrix.unitaryGroup n ℂ`. -/
instance isMulRightInvariant_unitaryHaarMeasure :
    Measure.IsMulRightInvariant (unitaryHaarMeasure n) :=
  Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure (unitaryHaarMeasure n)

/-- `Matrix.unitaryHaarMeasure n` is invariant under group inversion `U ↦ U⁻¹` on
`Matrix.unitaryGroup n ℂ`. -/
instance isInvInvariant_unitaryHaarMeasure :
    Measure.IsInvInvariant (unitaryHaarMeasure n) :=
  Measure.isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure (unitaryHaarMeasure n)

variable {n}

/-- Any left-translation-invariant probability measure on `Matrix.unitaryGroup n ℂ` coincides with
`Matrix.unitaryHaarMeasure n`. -/
theorem eq_unitaryHaarMeasure_of_isMulLeftInvariant
    (μ : Measure (Matrix.unitaryGroup n ℂ)) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ] :
    μ = unitaryHaarMeasure n :=
  Measure.isMulLeftInvariant_eq_of_measure_univ_eq μ (unitaryHaarMeasure n) (by simp)

/-- Left multiplication by `V : Matrix.unitaryGroup n ℂ` preserves
`Matrix.unitaryHaarMeasure n`. -/
theorem measurePreserving_mul_left_unitaryHaarMeasure (V : Matrix.unitaryGroup n ℂ) :
    MeasurePreserving (V * ·) (unitaryHaarMeasure n) (unitaryHaarMeasure n) :=
  measurePreserving_mul_left (unitaryHaarMeasure n) V

/-- Right multiplication by `V : Matrix.unitaryGroup n ℂ` preserves
`Matrix.unitaryHaarMeasure n`. -/
theorem measurePreserving_mul_right_unitaryHaarMeasure (V : Matrix.unitaryGroup n ℂ) :
    MeasurePreserving (· * V) (unitaryHaarMeasure n) (unitaryHaarMeasure n) :=
  measurePreserving_mul_right (unitaryHaarMeasure n) V

/-- Group inversion `U ↦ U⁻¹` preserves `Matrix.unitaryHaarMeasure n`. -/
theorem measurePreserving_inv_unitaryHaarMeasure :
    MeasurePreserving Inv.inv (unitaryHaarMeasure n) (unitaryHaarMeasure n) :=
  Measure.measurePreserving_inv (unitaryHaarMeasure n)

/-- Left-translation invariance of Bochner integrals against `Matrix.unitaryHaarMeasure n`. -/
theorem integral_unitaryHaarMeasure_mul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Matrix.unitaryGroup n ℂ) (f : Matrix.unitaryGroup n ℂ → E) :
    ∫ U, f (V * U) ∂unitaryHaarMeasure n = ∫ U, f U ∂unitaryHaarMeasure n :=
  integral_mul_left_eq_self f V

/-- Right-translation invariance of Bochner integrals against `Matrix.unitaryHaarMeasure n`. -/
theorem integral_unitaryHaarMeasure_mul_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Matrix.unitaryGroup n ℂ) (f : Matrix.unitaryGroup n ℂ → E) :
    ∫ U, f (U * V) ∂unitaryHaarMeasure n = ∫ U, f U ∂unitaryHaarMeasure n :=
  integral_mul_right_eq_self f V

/-- Inversion invariance of Bochner integrals against `Matrix.unitaryHaarMeasure n`. -/
theorem integral_unitaryHaarMeasure_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Matrix.unitaryGroup n ℂ → E) :
    ∫ U, f U⁻¹ ∂unitaryHaarMeasure n = ∫ U, f U ∂unitaryHaarMeasure n :=
  integral_inv_eq_self f (unitaryHaarMeasure n)

end UnitaryHaarMeasure

/-! ### Exact first unitary conjugation moment -/

private lemma integrable_finset_sum_eq {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (s : Finset ι)
    {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_eq {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} (s : Finset ι)
    {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s)) (integrable_finset_sum_eq s hs), ih hs]

section FirstMoment

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma unitary_mul_conjTranspose (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := by
  simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp U.2

private lemma unitary_conjTranspose_mul (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
  simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.2

private lemma integrable_unitaryHaarMeasure_of_continuous {E : Type*}
    [NormedAddCommGroup E] {f : Matrix.unitaryGroup n ℂ → E} (hf : Continuous f) :
    Integrable f (unitaryHaarMeasure n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma continuous_conjMatrix (P : Matrix n n ℂ) :
    Continuous (fun U : Matrix.unitaryGroup n ℂ ↦
      (U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) :=
  ((continuous_subtype_val.matrix_conjTranspose.mul continuous_const).mul continuous_subtype_val)

private lemma continuous_conjMatrix_apply (P : Matrix n n ℂ) (i j : n) :
    Continuous (fun U : Matrix.unitaryGroup n ℂ ↦
      ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) i j) :=
  (continuous_apply_apply i j).comp (continuous_conjMatrix P)

private noncomputable def firstMomentEntryMatrix (P : Matrix n n ℂ) : Matrix n n ℂ :=
  fun i j ↦ ∫ U : Matrix.unitaryGroup n ℂ,
    ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) i j ∂unitaryHaarMeasure n

private lemma conj_firstMomentEntryMatrix (P : Matrix n n ℂ) (V : Matrix.unitaryGroup n ℂ) :
    (V : Matrix n n ℂ)ᴴ * firstMomentEntryMatrix P * (V : Matrix n n ℂ) =
      firstMomentEntryMatrix P := by
  refine Matrix.ext fun i j ↦ ?_
  let g (a b : n) (U : Matrix.unitaryGroup n ℂ) : ℂ :=
    ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) a b
  have hint : ∀ a b : n, Integrable (g a b) (unitaryHaarMeasure n) :=
    fun a b ↦ integrable_unitaryHaarMeasure_of_continuous (continuous_conjMatrix_apply P a b)
  have hint2 : ∀ b a : n, Integrable
      (fun U ↦ (V : Matrix n n ℂ)ᴴ i a * g a b U * (V : Matrix n n ℂ) b j)
      (unitaryHaarMeasure n) := fun b a ↦ ((hint a b).const_mul _).mul_const _
  rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply]
  change (∑ b : n, (∑ a : n, (V : Matrix n n ℂ)ᴴ i a * ∫ U, g a b U ∂unitaryHaarMeasure n) *
      (V : Matrix n n ℂ) b j) = ∫ U, g i j U ∂unitaryHaarMeasure n
  have hrow : ∀ b : n,
      (∑ a : n, (V : Matrix n n ℂ)ᴴ i a * ∫ U, g a b U ∂unitaryHaarMeasure n) *
          (V : Matrix n n ℂ) b j =
        ∫ U, (∑ a : n, (V : Matrix n n ℂ)ᴴ i a * g a b U * (V : Matrix n n ℂ) b j)
          ∂unitaryHaarMeasure n := fun b ↦ by
    rw [Finset.sum_mul]
    have hcongr : (∑ a : n, ((V : Matrix n n ℂ)ᴴ i a * ∫ U, g a b U ∂unitaryHaarMeasure n) *
          (V : Matrix n n ℂ) b j) =
        ∑ a : n, ∫ U, (V : Matrix n n ℂ)ᴴ i a * g a b U * (V : Matrix n n ℂ) b j
          ∂unitaryHaarMeasure n :=
      Finset.sum_congr rfl fun a _ ↦ by rw [← integral_const_mul, ← integral_mul_const]
    rw [hcongr, ← integral_finset_sum_eq Finset.univ fun a _ ↦ hint2 b a]
  simp_rw [hrow]
  rw [← integral_finset_sum_eq Finset.univ fun b _ ↦
    integrable_finset_sum_eq Finset.univ fun a _ ↦ hint2 b a]
  rw [← integral_unitaryHaarMeasure_mul_right V (g i j)]
  refine congrArg (integral (unitaryHaarMeasure n)) (funext fun U ↦ ?_)
  have hUV : (((U * V : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)ᴴ * P *
      ((U * V : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)) =
      (V : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) *
        (V : Matrix n n ℂ) := by simp [Submonoid.coe_mul, conjTranspose_mul, Matrix.mul_assoc]
  dsimp only [g]; rw [hUV, Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Finset.sum_mul]

private lemma commute_firstMomentEntryMatrix (P : Matrix n n ℂ) (V : Matrix.unitaryGroup n ℂ) :
    (V : Matrix n n ℂ) * firstMomentEntryMatrix P =
      firstMomentEntryMatrix P * (V : Matrix n n ℂ) := by
  have h := congrArg ((V : Matrix n n ℂ) * ·) (conj_firstMomentEntryMatrix P V)
  simpa [← Matrix.mul_assoc, unitary_mul_conjTranspose V] using h.symm

private lemma signFlip_mem_unitaryGroup (i : n) :
    diagonal (fun k : n ↦ if k = i then (-1 : ℂ) else 1) ∈ Matrix.unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have hdiag : (diagonal fun k : n ↦ if k = i then (-1 : ℂ) else 1)ᴴ =
      diagonal fun k : n ↦ if k = i then (-1 : ℂ) else 1 := by
    refine Matrix.ext fun a b ↦ ?_
    by_cases hab : a = b
    · subst hab; by_cases hai : a = i <;> simp [hai]
    · simp [diagonal_apply_ne _ hab, diagonal_apply_ne _ (Ne.symm hab)]
  rw [hdiag, diagonal_mul_diagonal]
  convert diagonal_one (n := n) (α := ℂ) with k
  by_cases hki : k = i <;> simp [hki]

private lemma firstMomentEntryMatrix_offDiag (P : Matrix n n ℂ) {i j : n} (hij : i ≠ j) :
    firstMomentEntryMatrix P i j = 0 := by
  let V : Matrix.unitaryGroup n ℂ := ⟨_, signFlip_mem_unitaryGroup i⟩
  have hcomm := congrArg (fun M : Matrix n n ℂ ↦ M i j) (commute_firstMomentEntryMatrix P V)
  change ((diagonal fun k : n ↦ if k = i then (-1 : ℂ) else 1) * firstMomentEntryMatrix P) i j =
    (firstMomentEntryMatrix P * diagonal fun k : n ↦ if k = i then (-1 : ℂ) else 1) i j at hcomm
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hcomm
  have hji : j ≠ i := hij.symm
  simp only [↓reduceIte, hji, mul_one] at hcomm
  linear_combination -hcomm / 2

private lemma firstMomentEntryMatrix_diag_eq (P : Matrix n n ℂ) (i j : n) :
    firstMomentEntryMatrix P i i = firstMomentEntryMatrix P j j := by
  let σ : Equiv.Perm n := Equiv.swap i j
  let V : Matrix.unitaryGroup n ℂ := ⟨σ.permMatrix ℂ, permMatrix_mem_unitary σ⟩
  have hcomm := congrArg (fun M : Matrix n n ℂ ↦ M i j) (commute_firstMomentEntryMatrix P V)
  change (σ.permMatrix ℂ * firstMomentEntryMatrix P) i j =
    (firstMomentEntryMatrix P * σ.permMatrix ℂ) i j at hcomm
  rw [Matrix.mul_apply, Matrix.mul_apply] at hcomm
  have hL : (∑ x : n, σ.permMatrix ℂ i x * firstMomentEntryMatrix P x j) =
      firstMomentEntryMatrix P j j := by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, σ]
  have hR : (∑ x : n, firstMomentEntryMatrix P i x * σ.permMatrix ℂ x j) =
      firstMomentEntryMatrix P i i := by
    have hswap : ∀ x : n, (σ x = j) ↔ (x = i) := fun x ↦ by rw [← σ.injective.eq_iff]; simp [σ]
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hswap]
  rw [hL, hR] at hcomm; exact hcomm.symm

private lemma trace_conj_unitary (P : Matrix n n ℂ) (U : Matrix.unitaryGroup n ℂ) :
    ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)).trace = P.trace := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, unitary_mul_conjTranspose U, one_mul]

private lemma trace_firstMomentEntryMatrix (P : Matrix n n ℂ) :
    (firstMomentEntryMatrix P).trace = P.trace := by
  change (∑ i : n, ∫ U : Matrix.unitaryGroup n ℂ,
    ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) i i ∂unitaryHaarMeasure n) = P.trace
  rw [← integral_finset_sum_eq Finset.univ fun i _ ↦
    integrable_unitaryHaarMeasure_of_continuous (continuous_conjMatrix_apply P i i)]
  have htr : ∀ U : Matrix.unitaryGroup n ℂ,
      (∑ i : n, ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) i i) = P.trace :=
    fun U ↦ trace_conj_unitary P U
  simp [htr]

private lemma firstMomentEntryMatrix_eq [Nonempty n] (P : Matrix n n ℂ) :
    firstMomentEntryMatrix P = (((Fintype.card n : ℕ) : ℂ)⁻¹ * P.trace) • (1 : Matrix n n ℂ) := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have hM : firstMomentEntryMatrix P = firstMomentEntryMatrix P i₀ i₀ • (1 : Matrix n n ℂ) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [firstMomentEntryMatrix_diag_eq P i i₀]
    · simp [firstMomentEntryMatrix_offDiag P hij, one_apply_ne hij]
  have htr := trace_firstMomentEntryMatrix P
  rw [hM, trace_smul, trace_one, smul_eq_mul] at htr
  have hcard : ((Fintype.card n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hi₀ : firstMomentEntryMatrix P i₀ i₀ = ((Fintype.card n : ℕ) : ℂ)⁻¹ * P.trace := by
    rw [← htr]; field_simp
  rwa [hi₀] at hM

/-- Entrywise first conjugation moment of `Matrix.unitaryHaarMeasure n`: for `[Nonempty n]` and
any `P : Matrix n n ℂ`, the Haar average of `(Uᴴ * P * U) i j` equals
`(((Fintype.card n : ℂ)⁻¹ * P.trace) • 1) i j`. -/
theorem integral_unitaryHaarMeasure_conjTranspose_mul_self_apply [Nonempty n]
    (P : Matrix n n ℂ) (i j : n) :
    ∫ U : Matrix.unitaryGroup n ℂ,
      ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) i j ∂unitaryHaarMeasure n =
      ((((Fintype.card n : ℕ) : ℂ)⁻¹ * P.trace) • (1 : Matrix n n ℂ)) i j :=
  congrArg (fun M : Matrix n n ℂ ↦ M i j) (firstMomentEntryMatrix_eq P)

/-- Entrywise first conjugation moment of `U * P * Uᴴ` under `Matrix.unitaryHaarMeasure n`. -/
theorem integral_unitaryHaarMeasure_mul_conjTranspose_self_apply [Nonempty n]
    (P : Matrix n n ℂ) (i j : n) :
    ∫ U : Matrix.unitaryGroup n ℂ,
      ((U : Matrix n n ℂ) * P * (U : Matrix n n ℂ)ᴴ) i j ∂unitaryHaarMeasure n =
      ((((Fintype.card n : ℕ) : ℂ)⁻¹ * P.trace) • (1 : Matrix n n ℂ)) i j := by
  rw [← integral_unitaryHaarMeasure_inv]
  have hinv : ∀ U : Matrix.unitaryGroup n ℂ,
      ((U⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) = (U : Matrix n n ℂ)ᴴ := fun _ ↦ rfl
  simpa [hinv] using integral_unitaryHaarMeasure_conjTranspose_mul_self_apply P i j

open scoped Matrix.Norms.L2Operator in
private lemma integral_matrix_apply (f : Matrix.unitaryGroup n ℂ → Matrix n n ℂ)
    (hf : Continuous f) (i j : n) :
    (∫ U, f U ∂unitaryHaarMeasure n) i j = ∫ U, f U i j ∂unitaryHaarMeasure n := by
  let L₀ : Matrix n n ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let L : Matrix n n ℂ →L[ℂ] ℂ := { L₀ with cont := continuous_apply_apply i j }
  exact (L.integral_comp_comm (integrable_unitaryHaarMeasure_of_continuous hf)).symm

open scoped Matrix.Norms.L2Operator in
/-- **First unitary conjugation moment (`Uᴴ * P * U`)**: on a nonempty finite index type `n`,
integrating `Uᴴ * P * U` over `Matrix.unitaryHaarMeasure n` (with respect to the `ℓ²` operator
norm `Matrix.Norms.L2Operator` on `Matrix n n ℂ`) yields `((Fintype.card n)⁻¹ * P.trace) • 1`. -/
theorem integral_unitaryHaarMeasure_conjTranspose_mul_self [Nonempty n] (P : Matrix n n ℂ) :
    ∫ U : Matrix.unitaryGroup n ℂ,
      (U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ) ∂unitaryHaarMeasure n =
      (((Fintype.card n : ℕ) : ℂ)⁻¹ * P.trace) • (1 : Matrix n n ℂ) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [integral_matrix_apply _ (continuous_conjMatrix P),
    integral_unitaryHaarMeasure_conjTranspose_mul_self_apply]

open scoped Matrix.Norms.L2Operator in
/-- **First unitary conjugation moment (`U * P * Uᴴ`)**: on a nonempty finite index type `n`,
integrating `U * P * Uᴴ` over `Matrix.unitaryHaarMeasure n` yields
`((Fintype.card n)⁻¹ * P.trace) • 1`. -/
theorem integral_unitaryHaarMeasure_mul_conjTranspose_self [Nonempty n] (P : Matrix n n ℂ) :
    ∫ U : Matrix.unitaryGroup n ℂ,
      (U : Matrix n n ℂ) * P * (U : Matrix n n ℂ)ᴴ ∂unitaryHaarMeasure n =
      (((Fintype.card n : ℕ) : ℂ)⁻¹ * P.trace) • (1 : Matrix n n ℂ) := by
  rw [← integral_unitaryHaarMeasure_inv]
  have hinv : ∀ U : Matrix.unitaryGroup n ℂ,
      ((U⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) = (U : Matrix n n ℂ)ᴴ := fun _ ↦ rfl
  simpa [hinv] using integral_unitaryHaarMeasure_conjTranspose_mul_self P

/-- Scalar trace form of the first unitary conjugation moment for `Uᴴ * P * U`. -/
theorem integral_unitaryHaarMeasure_trace_mul_conjTranspose_mul [Nonempty n]
    (X P : Matrix n n ℂ) :
    ∫ U : Matrix.unitaryGroup n ℂ,
      (X * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ))).trace ∂unitaryHaarMeasure n =
      (((Fintype.card n : ℕ) : ℂ)⁻¹ * P.trace) * X.trace := by
  have hint : ∀ i j : n, Integrable
      (fun U : Matrix.unitaryGroup n ℂ ↦
        X i j * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) j i) (unitaryHaarMeasure n) :=
    fun i j ↦ (integrable_unitaryHaarMeasure_of_continuous
      (continuous_conjMatrix_apply P j i)).const_mul _
  have hpt : ∀ U : Matrix.unitaryGroup n ℂ,
      (X * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ))).trace =
        ∑ i : n, ∑ j : n, X i j * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) j i :=
    fun _ ↦ by simp only [trace, diag, Matrix.mul_apply]
  simp_rw [hpt]
  rw [integral_finset_sum_eq Finset.univ fun i _ ↦
    integrable_finset_sum_eq Finset.univ fun j _ ↦ hint i j]
  have hrow : ∀ i : n,
      ∫ U : Matrix.unitaryGroup n ℂ,
        (∑ j : n, X i j * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) j i)
          ∂unitaryHaarMeasure n =
        (((Fintype.card n : ℕ) : ℂ)⁻¹ * P.trace) * X i i := fun i ↦ by
    rw [integral_finset_sum_eq Finset.univ fun j _ ↦ hint i j]
    have hterm : ∀ j : n,
        ∫ U : Matrix.unitaryGroup n ℂ,
          X i j * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) j i ∂unitaryHaarMeasure n =
          if j = i then (((Fintype.card n : ℕ) : ℂ)⁻¹ * P.trace) * X i i else 0 := fun j ↦ by
      rw [integral_const_mul, integral_unitaryHaarMeasure_conjTranspose_mul_self_apply]
      by_cases hji : j = i
      · subst hji
        rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Matrix.smul_apply, one_apply_eq]
        rw [smul_eq_mul]; ring
      · rw [Matrix.smul_apply, one_apply_ne hji, smul_zero, mul_zero,
          ite_eq_right_iff.mpr fun h ↦ (hji h).elim]
    simp_rw [hterm]; simp
  simp_rw [hrow, ← Finset.mul_sum]; rfl

/-- Scalar trace form of the first unitary conjugation moment for `U * P * Uᴴ`. -/
theorem integral_unitaryHaarMeasure_trace_mul_mul_conjTranspose [Nonempty n]
    (X P : Matrix n n ℂ) :
    ∫ U : Matrix.unitaryGroup n ℂ,
      (X * ((U : Matrix n n ℂ) * P * (U : Matrix n n ℂ)ᴴ)).trace ∂unitaryHaarMeasure n =
      (((Fintype.card n : ℕ) : ℂ)⁻¹ * P.trace) * X.trace := by
  rw [← integral_unitaryHaarMeasure_inv]
  have hinv : ∀ U : Matrix.unitaryGroup n ℂ,
      ((U⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) = (U : Matrix n n ℂ)ᴴ := fun _ ↦ rfl
  simpa [hinv] using integral_unitaryHaarMeasure_trace_mul_conjTranspose_mul X P

end FirstMoment

/-! ### Exact second unitary Weingarten conjugation trace moments -/

section WeingartenCoeffs

/-- The first Weingarten 2-design coefficient
`\alpha_{N, M} = M (M N - 1) / (N (N^2 - 1))` governing second-moment unitary conjugation
averages of a rank-`M` orthogonal projection in dimension `N`. -/
noncomputable def weingartenAlpha (N M : ℕ) : ℝ :=
  (M : ℝ) * ((M : ℝ) * (N : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) ^ 2 - 1))

/-- Definitional unfolding of `Matrix.weingartenAlpha`. -/
theorem weingartenAlpha_def (N M : ℕ) :
    weingartenAlpha N M =
      (M : ℝ) * ((M : ℝ) * (N : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) ^ 2 - 1)) := by rfl

/-- The second Weingarten 2-design coefficient
`\beta_{N, M} = M (N - M) / (N (N^2 - 1))` governing second-moment unitary conjugation averages
of a rank-`M` orthogonal projection in dimension `N`. -/
noncomputable def weingartenBeta (N M : ℕ) : ℝ :=
  (M : ℝ) * ((N : ℝ) - (M : ℝ)) / ((N : ℝ) * ((N : ℝ) ^ 2 - 1))

/-- Definitional unfolding of `Matrix.weingartenBeta`. -/
theorem weingartenBeta_def (N M : ℕ) :
    weingartenBeta N M =
      (M : ℝ) * ((N : ℝ) - (M : ℝ)) / ((N : ℝ) * ((N : ℝ) ^ 2 - 1)) := by rfl

@[simp, grind =]
theorem weingartenAlpha_zero_right (N : ℕ) : weingartenAlpha N 0 = 0 := by simp [weingartenAlpha]

@[simp, grind =]
theorem weingartenBeta_zero_right (N : ℕ) : weingartenBeta N 0 = 0 := by simp [weingartenBeta]

@[simp, grind =]
theorem weingartenBeta_self (N : ℕ) : weingartenBeta N N = 0 := by simp [weingartenBeta]

/-- At full rank `M = N` (`2 ≤ N`), `weingartenAlpha N N = 1`. -/
theorem weingartenAlpha_self {N : ℕ} (hN : 2 ≤ N) : weingartenAlpha N N = 1 := by
  rw [weingartenAlpha_def]
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hden : (N : ℝ) * ((N : ℝ) ^ 2 - 1) ≠ 0 := by nlinarith
  rw [show (N : ℝ) * ((N : ℝ) * (N : ℝ) - 1) = (N : ℝ) * ((N : ℝ) ^ 2 - 1) by ring]
  exact div_self hden

/-- Nonnegativity of `weingartenAlpha N M` for `2 ≤ N`. -/
theorem weingartenAlpha_nonneg {N M : ℕ} (hN : 2 ≤ N) : 0 ≤ weingartenAlpha N M := by
  rw [weingartenAlpha_def]
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hM)
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
    exact div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by nlinarith)

/-- Nonnegativity of `weingartenBeta N M` for `2 ≤ N` and `M ≤ N`. -/
theorem weingartenBeta_nonneg {N M : ℕ} (hN : 2 ≤ N) (hMN : M ≤ N) :
    0 ≤ weingartenBeta N M := by
  rw [weingartenBeta_def]
  have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hMN' : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMN
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  exact div_nonneg (mul_nonneg hM (sub_nonneg.mpr hMN')) (by nlinarith)

/-- Linear relation `α_{N, M} + N β_{N, M} = M / N` for `2 ≤ N`. -/
theorem weingartenAlpha_add_mul_weingartenBeta {N : ℕ} (hN : 2 ≤ N) (M : ℕ) :
    weingartenAlpha N M + (N : ℝ) * weingartenBeta N M = (M : ℝ) / (N : ℝ) := by
  rw [weingartenAlpha_def, weingartenBeta_def]
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hNsq : (N : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp; ring

/-- Linear relation `N α_{N, M} + β_{N, M} = M^2 / N` for `2 ≤ N`. -/
theorem mul_weingartenAlpha_add_weingartenBeta {N : ℕ} (hN : 2 ≤ N) (M : ℕ) :
    (N : ℝ) * weingartenAlpha N M + weingartenBeta N M = (M : ℝ) ^ 2 / (N : ℝ) := by
  rw [weingartenAlpha_def, weingartenBeta_def]
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hNsq : (N : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp; ring

end WeingartenCoeffs

private lemma exists_perm_map_pair {α : Type*} {i₀ i₁ a c : α} (hi : i₀ ≠ i₁) (hac : a ≠ c) :
    ∃ σ : Equiv.Perm α, σ i₀ = a ∧ σ i₁ = c := by
  classical
  let τ₁ : Equiv.Perm α := Equiv.swap i₀ a
  have hne : τ₁ i₁ ≠ a := by rw [← Equiv.swap_apply_left i₀ a]; exact τ₁.injective.ne hi.symm
  exact ⟨Equiv.swap (τ₁ i₁) c * τ₁,
    by simp [τ₁, Equiv.swap_apply_of_ne_of_ne hne.symm hac], by simp [τ₁]⟩

section SecondMoment

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma single_one_mul_single_one (a b c d : n) :
    single a b (1 : ℂ) * single c d (1 : ℂ) = if b = c then single a d 1 else 0 := by
  by_cases hbc : b = c
  · subst hbc; simp
  · simp [hbc]

private lemma single_one_mul_apply (a b : n) (M : Matrix n n ℂ) (i j : n) :
    (single a b (1 : ℂ) * M) i j = if i = a then M b j else 0 := by
  rw [Matrix.mul_apply]; by_cases hia : i = a
  · subst hia; simp [single_apply]
  · simp [Ne.symm hia, hia]

private lemma mul_single_one_mul_apply (M N : Matrix n n ℂ) (a b i j : n) :
    (M * single a b (1 : ℂ) * N) i j = M i a * N b j := by
  rw [Matrix.mul_apply]
  have hL : ∀ x : n, (M * single a b (1 : ℂ)) i x = if x = b then M i a else 0 := fun x ↦ by
    rw [Matrix.mul_apply]; by_cases hxb : x = b
    · subst hxb; simp [single_apply]
    · simp [Ne.symm hxb, hxb]
  simp [hL]

private noncomputable def secondTraceForm (P X Y : Matrix n n ℂ) : ℂ :=
  ∫ U : Matrix.unitaryGroup n ℂ,
    (X * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) *
      Y * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ))).trace ∂unitaryHaarMeasure n

private lemma integrable_secondTraceIntegrand (P X Y : Matrix n n ℂ) :
    Integrable (fun U : Matrix.unitaryGroup n ℂ ↦
      (X * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) *
        Y * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ))).trace) (unitaryHaarMeasure n) := by
  have hQ := continuous_conjMatrix P
  exact integrable_unitaryHaarMeasure_of_continuous
    ((((continuous_const.mul hQ).mul continuous_const).mul hQ).matrix_trace)

private lemma secondTraceForm_add_left (P X₁ X₂ Y : Matrix n n ℂ) :
    secondTraceForm P (X₁ + X₂) Y = secondTraceForm P X₁ Y + secondTraceForm P X₂ Y := by
  simp only [secondTraceForm]
  rw [← integral_add (integrable_secondTraceIntegrand P X₁ Y)
    (integrable_secondTraceIntegrand P X₂ Y)]
  exact congrArg (integral (unitaryHaarMeasure n)) (funext fun _ ↦ by simp [add_mul, trace_add])

private lemma secondTraceForm_add_right (P X Y₁ Y₂ : Matrix n n ℂ) :
    secondTraceForm P X (Y₁ + Y₂) = secondTraceForm P X Y₁ + secondTraceForm P X Y₂ := by
  simp only [secondTraceForm]
  rw [← integral_add (integrable_secondTraceIntegrand P X Y₁)
    (integrable_secondTraceIntegrand P X Y₂)]
  exact congrArg (integral (unitaryHaarMeasure n))
    (funext fun _ ↦ by simp [mul_add, add_mul, trace_add])

private lemma secondTraceForm_smul_left (P : Matrix n n ℂ) (c : ℂ) (X Y : Matrix n n ℂ) :
    secondTraceForm P (c • X) Y = c * secondTraceForm P X Y := by
  simp only [secondTraceForm, smul_mul_assoc, trace_smul, smul_eq_mul, integral_const_mul]

private lemma secondTraceForm_smul_right (P : Matrix n n ℂ) (c : ℂ) (X Y : Matrix n n ℂ) :
    secondTraceForm P X (c • Y) = c * secondTraceForm P X Y := by
  simp only [secondTraceForm, mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul,
    integral_const_mul]

private lemma secondTraceForm_sum_left {ι : Type*} (s : Finset ι)
    (P : Matrix n n ℂ) (f : ι → Matrix n n ℂ) (Y : Matrix n n ℂ) :
    secondTraceForm P (∑ i ∈ s, f i) Y = ∑ i ∈ s, secondTraceForm P (f i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [secondTraceForm]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, secondTraceForm_add_left, ih, Finset.sum_insert ha]

private lemma secondTraceForm_sum_right {ι : Type*} (s : Finset ι)
    (P X : Matrix n n ℂ) (g : ι → Matrix n n ℂ) :
    secondTraceForm P X (∑ j ∈ s, g j) = ∑ j ∈ s, secondTraceForm P X (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [secondTraceForm]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, secondTraceForm_add_right, ih, Finset.sum_insert ha]

private lemma secondTraceForm_conj (P X Y : Matrix n n ℂ) (V : Matrix.unitaryGroup n ℂ) :
    secondTraceForm P ((V : Matrix n n ℂ) * X * (V : Matrix n n ℂ)ᴴ)
      ((V : Matrix n n ℂ) * Y * (V : Matrix n n ℂ)ᴴ) = secondTraceForm P X Y := by
  simp only [secondTraceForm]; rw [← integral_unitaryHaarMeasure_mul_right V⁻¹]
  refine congrArg (integral (unitaryHaarMeasure n)) (funext fun U ↦ ?_)
  set W : Matrix n n ℂ := (V : Matrix n n ℂ)
  set Q : Matrix n n ℂ := (U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)
  have hW : Wᴴ * W = 1 := unitary_conjTranspose_mul V
  have hVinv : (((U * V⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)ᴴ * P *
      ((U * V⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)) = W * Q * Wᴴ := by
    change ((U : Matrix n n ℂ) * Wᴴ)ᴴ * P * ((U : Matrix n n ℂ) * Wᴴ) = W * Q * Wᴴ
    simp [Q, conjTranspose_mul, Matrix.mul_assoc]
  have hprod : W * X * Wᴴ * (W * Q * Wᴴ) * (W * Y * Wᴴ) * (W * Q * Wᴴ) =
      W * (X * Q * Y * Q) * Wᴴ := by
    calc
      W * X * Wᴴ * (W * Q * Wᴴ) * (W * Y * Wᴴ) * (W * Q * Wᴴ)
        = W * X * (Wᴴ * W) * Q * (Wᴴ * W) * Y * (Wᴴ * W) * Q * Wᴴ := by
          simp only [Matrix.mul_assoc]
      _ = W * (X * Q * Y * Q) * Wᴴ := by simp [hW, Matrix.mul_assoc]
  rw [hVinv, hprod, trace_mul_comm, ← Matrix.mul_assoc, hW, one_mul]

private lemma phaseGate_mem_unitaryGroup (k : n) :
    diagonal (fun i : n ↦ if i = k then Complex.I else 1) ∈ Matrix.unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have hdiag : (diagonal fun i : n ↦ if i = k then Complex.I else 1)ᴴ =
      diagonal fun i : n ↦ star (if i = k then Complex.I else 1) := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j; · subst hij; simp
    · simp [diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]
  rw [hdiag, diagonal_mul_diagonal]
  convert diagonal_one (n := n) (α := ℂ) with i
  by_cases hik : i = k <;> simp [hik]

private lemma conj_phaseGate_single (k a b : n) :
    (diagonal fun i : n ↦ if i = k then Complex.I else 1) * single a b (1 : ℂ) *
      (diagonal fun i : n ↦ if i = k then Complex.I else 1)ᴴ =
      ((if a = k then Complex.I else 1) * star (if b = k then Complex.I else 1)) •
        single a b (1 : ℂ) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [mul_single_one_mul_apply, Matrix.smul_apply, smul_eq_mul, conjTranspose_apply]
  by_cases hia : a = i
  · subst hia; by_cases hjb : b = j
    · subst hjb; simp
    · simp [hjb, diagonal_apply_ne _ (Ne.symm hjb)]
  · simp [hia, diagonal_apply_ne _ (Ne.symm hia)]

private lemma phase_factor_eq_one_iff (p q r s : Prop) [Decidable p] [Decidable q]
    [Decidable r] [Decidable s] :
    (if p then Complex.I else 1) * star (if q then Complex.I else 1) *
      ((if r then Complex.I else 1) * star (if s then Complex.I else 1)) = 1 ↔
      ((if p then (1 : ℤ) else 0) + (if r then 1 else 0) =
        (if q then 1 else 0) + (if s then 1 else 0)) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> by_cases hs : s <;>
    simp [hp, hq, hr, hs, Complex.ext_iff] <;> norm_num

private lemma secondTraceForm_single_eq_zero_of_unbalanced (P : Matrix n n ℂ) {a b c d : n}
    (h : ¬ ((a = b ∧ c = d) ∨ (a = d ∧ b = c ∧ a ≠ b))) :
    secondTraceForm P (single a b 1) (single c d 1) = 0 := by
  by_contra hne
  have hbal : ∀ k : n,
      (if a = k then (1 : ℤ) else 0) + (if c = k then 1 else 0) =
        (if b = k then 1 else 0) + (if d = k then 1 else 0) := fun k ↦ by
    refine (phase_factor_eq_one_iff (a = k) (b = k) (c = k) (d = k)).mp ?_
    let V : Matrix.unitaryGroup n ℂ := ⟨_, phaseGate_mem_unitaryGroup k⟩
    have hk := secondTraceForm_conj P (single a b 1) (single c d 1) V
    simp only [V, conj_phaseGate_single, secondTraceForm_smul_left,
      secondTraceForm_smul_right] at hk
    exact mul_right_cancel₀ hne (by linear_combination hk)
  have ha := hbal a; have hc := hbal c
  by_cases hab : a = b
  · subst hab; by_cases hca : c = a
    · subst hca; exact h (Or.inl ⟨rfl, by by_contra hcd; simp [Ne.symm hcd] at ha⟩)
    · exact h (Or.inl ⟨rfl, by by_contra hcd; simp [Ne.symm hca, Ne.symm hcd] at hc⟩)
  · have had : a = d := by
      by_contra had; by_cases hca : c = a
      · subst hca; simp [Ne.symm hab, Ne.symm had] at ha
      · simp [hca, Ne.symm hab, Ne.symm had] at ha
    subst had
    have hbc : b = c := by
      by_contra hbc
      have hca : c ≠ a := fun hca ↦ by subst hca; simp [Ne.symm hab] at ha
      simp [Ne.symm hca, hbc] at hc
    exact h (Or.inr ⟨rfl, hbc, hab⟩)

private lemma conj_permMatrix_single (σ : Equiv.Perm n) (a b : n) :
    σ.permMatrix ℂ * single a b (1 : ℂ) * (σ.permMatrix ℂ)ᴴ =
      single (σ⁻¹ a) (σ⁻¹ b) (1 : ℂ) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [mul_single_one_mul_apply, conjTranspose_apply, Equiv.Perm.inv_def]
  by_cases hi : i = σ.symm a
  · subst hi; by_cases hj : j = σ.symm b
    · subst hj; simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    · have hjb : σ j ≠ b := fun h ↦ hj (by rw [← h, σ.symm_apply_apply])
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Ne.symm hj, hjb]
  · have hia : σ i ≠ a := fun h ↦ hi (by rw [← h, σ.symm_apply_apply])
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Ne.symm hi, hia]

private lemma secondTraceForm_single_perm (P : Matrix n n ℂ) (σ : Equiv.Perm n)
    (a b c d : n) :
    secondTraceForm P (single (σ a) (σ b) 1) (single (σ c) (σ d) 1) =
      secondTraceForm P (single a b 1) (single c d 1) := by
  let V : Matrix.unitaryGroup n ℂ := ⟨σ⁻¹.permMatrix ℂ, permMatrix_mem_unitary σ⁻¹⟩
  have h := secondTraceForm_conj P (single a b 1) (single c d 1) V
  have h1 : (V : Matrix n n ℂ) * single a b 1 * (V : Matrix n n ℂ)ᴴ = single (σ a) (σ b) 1 := by
    simpa [V] using conj_permMatrix_single σ⁻¹ a b
  have h2 : (V : Matrix n n ℂ) * single c d 1 * (V : Matrix n n ℂ)ᴴ = single (σ c) (σ d) 1 := by
    simpa [V] using conj_permMatrix_single σ⁻¹ c d
  rwa [h1, h2] at h

private noncomputable def hadamardTwoMatrix (i₀ i₁ : n) : Matrix n n ℂ :=
  (1 - (single i₀ i₀ 1 + single i₁ i₁ 1)) +
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) •
      (single i₀ i₀ 1 + single i₀ i₁ 1 + single i₁ i₀ 1 - single i₁ i₁ 1)

omit [Fintype n] in
private lemma hadamardTwoMatrix_conjTranspose (i₀ i₁ : n) :
    (hadamardTwoMatrix i₀ i₁)ᴴ = hadamardTwoMatrix i₀ i₁ := by
  simp only [hadamardTwoMatrix, conjTranspose_add, conjTranspose_sub, conjTranspose_one,
    conjTranspose_smul, conjTranspose_single, star_one]
  have hs : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by simp
  rw [hs]; abel_nf

private lemma hadamardTwoMatrix_mul_self {i₀ i₁ : n} (hi : i₀ ≠ i₁) :
    hadamardTwoMatrix i₀ i₁ * hadamardTwoMatrix i₀ i₁ = 1 := by
  set P₂ : Matrix n n ℂ := single i₀ i₀ 1 + single i₁ i₁ 1
  set K : Matrix n n ℂ := single i₀ i₀ 1 + single i₀ i₁ 1 + single i₁ i₀ 1 - single i₁ i₁ 1
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hP₂sq : (1 - P₂) * (1 - P₂) = 1 - P₂ := by
    simp only [P₂, sub_mul, mul_sub, one_mul, mul_one, add_mul, mul_add,
      single_one_mul_single_one, hi, hi.symm, ↓reduceIte]; abel
  have hP₂K : (1 - P₂) * K = 0 := by
    simp only [P₂, K, sub_mul, one_mul, add_mul, mul_sub, mul_add,
      single_one_mul_single_one, hi, hi.symm, ↓reduceIte]; abel
  have hKP₂ : K * (1 - P₂) = 0 := by
    simp only [P₂, K, mul_sub, mul_one, sub_mul, add_mul, mul_add,
      single_one_mul_single_one, hi, hi.symm, ↓reduceIte]; abel
  have hKsq : K * K = (2 : ℂ) • P₂ := by
    simp only [P₂, K, sub_mul, mul_sub, add_mul, mul_add,
      single_one_mul_single_one, hi, hi.symm, ↓reduceIte]; rw [two_smul]; abel
  have hs2 : s * s * 2 = 1 := by
    have hsqrt2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      by exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
    have h1 : s * s * ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 1 := by simp only [s, sq]; field_simp
    rwa [hsqrt2] at h1
  change ((1 - P₂) + s • K) * ((1 - P₂) + s • K) = 1
  rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, smul_smul, hP₂sq, hP₂K, hKP₂, hKsq, smul_zero, smul_smul, hs2, one_smul]; abel

private lemma conj_hadamardTwoMatrix_single {i₀ i₁ : n} (hi : i₀ ≠ i₁) :
    hadamardTwoMatrix i₀ i₁ * single i₀ i₀ (1 : ℂ) * (hadamardTwoMatrix i₀ i₁)ᴴ =
      (2 : ℂ)⁻¹ • (single i₀ i₀ 1 + single i₀ i₁ 1 + single i₁ i₀ 1 + single i₁ i₁ 1) := by
  rw [hadamardTwoMatrix_conjTranspose]
  set P₂ : Matrix n n ℂ := single i₀ i₀ 1 + single i₁ i₁ 1
  set K : Matrix n n ℂ := single i₀ i₀ 1 + single i₀ i₁ 1 + single i₁ i₀ 1 - single i₁ i₁ 1
  set s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hL : ((1 - P₂) + s • K) * single i₀ i₀ (1 : ℂ) =
      s • (single i₀ i₀ 1 + single i₁ i₀ 1) := by
    simp only [P₂, K, add_mul, sub_mul, one_mul, smul_mul_assoc,
      single_one_mul_single_one, hi.symm, ↓reduceIte]; abel_nf
  have hR1 : (single i₀ i₀ (1 : ℂ) + single i₁ i₀ 1) * (1 - P₂) = 0 := by
    simp only [P₂, mul_sub, mul_one, add_mul, mul_add,
      single_one_mul_single_one, hi, ↓reduceIte]; abel
  have hR2 : (single i₀ i₀ (1 : ℂ) + single i₁ i₀ 1) * K =
      single i₀ i₀ 1 + single i₀ i₁ 1 + single i₁ i₀ 1 + single i₁ i₁ 1 := by
    simp only [K, add_mul, mul_sub, mul_add, single_one_mul_single_one, hi, ↓reduceIte]; abel
  have hs2 : s * s = (2 : ℂ)⁻¹ := by
    have hsqrt2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
    rw [show s * s = (((Real.sqrt 2 : ℝ) : ℂ) ^ 2)⁻¹ by simp [s, sq], hsqrt2]
  change ((1 - P₂) + s • K) * single i₀ i₀ 1 * ((1 - P₂) + s • K) = _
  rw [hL, smul_mul_assoc, mul_add, mul_smul_comm, hR1, zero_add, hR2, smul_smul, hs2]

private lemma secondTraceForm_hadamard_relation (P : Matrix n n ℂ) {i₀ i₁ : n} (hi : i₀ ≠ i₁) :
    secondTraceForm P (single i₀ i₀ 1) (single i₀ i₀ 1) =
      secondTraceForm P (single i₀ i₀ 1) (single i₁ i₁ 1) +
        secondTraceForm P (single i₀ i₁ 1) (single i₁ i₀ 1) := by
  have hmem : hadamardTwoMatrix i₀ i₁ ∈ Matrix.unitaryGroup n ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hadamardTwoMatrix_conjTranspose,
      hadamardTwoMatrix_mul_self hi]
  let V : Matrix.unitaryGroup n ℂ := ⟨hadamardTwoMatrix i₀ i₁, hmem⟩
  have h := secondTraceForm_conj P (single i₀ i₀ 1) (single i₀ i₀ 1) V
  simp only [V, conj_hadamardTwoMatrix_single hi, secondTraceForm_smul_left,
    secondTraceForm_smul_right, secondTraceForm_add_left, secondTraceForm_add_right] at h
  have h11 : secondTraceForm P (single i₁ i₁ 1) (single i₁ i₁ 1) =
      secondTraceForm P (single i₀ i₀ 1) (single i₀ i₀ 1) := by
    simpa [Equiv.swap_apply_left] using
      secondTraceForm_single_perm P (Equiv.swap i₀ i₁) i₀ i₀ i₀ i₀
  have h10 : secondTraceForm P (single i₁ i₁ 1) (single i₀ i₀ 1) =
      secondTraceForm P (single i₀ i₀ 1) (single i₁ i₁ 1) := by
    simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using
      secondTraceForm_single_perm P (Equiv.swap i₀ i₁) i₀ i₀ i₁ i₁
  have h1001 : secondTraceForm P (single i₁ i₀ 1) (single i₀ i₁ 1) =
      secondTraceForm P (single i₀ i₁ 1) (single i₁ i₀ 1) := by
    simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using
      secondTraceForm_single_perm P (Equiv.swap i₀ i₁) i₀ i₁ i₁ i₀
  have hz := @secondTraceForm_single_eq_zero_of_unbalanced n _ _ P
  rw [h11, h10, h1001, hz (a := i₀) (b := i₀) (c := i₀) (d := i₁) (by tauto),
    hz (a := i₀) (b := i₀) (c := i₁) (d := i₀) (by tauto),
    hz (a := i₀) (b := i₁) (c := i₀) (d := i₀) (by tauto),
    hz (a := i₀) (b := i₁) (c := i₀) (d := i₁) (by tauto),
    hz (a := i₀) (b := i₁) (c := i₁) (d := i₁) (by tauto),
    hz (a := i₁) (b := i₀) (c := i₀) (d := i₀) (by tauto),
    hz (a := i₁) (b := i₀) (c := i₁) (d := i₀) (by tauto),
    hz (a := i₁) (b := i₀) (c := i₁) (d := i₁) (by tauto),
    hz (a := i₁) (b := i₁) (c := i₀) (d := i₁) (by tauto),
    hz (a := i₁) (b := i₁) (c := i₁) (d := i₀) (by tauto)] at h
  linear_combination -2 * h

private lemma secondTraceForm_single_formula (P : Matrix n n ℂ) {i₀ i₁ : n} (hi : i₀ ≠ i₁)
    (a b c d : n) :
    secondTraceForm P (single a b 1) (single c d 1) =
      secondTraceForm P (single i₀ i₁ 1) (single i₁ i₀ 1) *
          (if a = d ∧ b = c then 1 else 0) +
        secondTraceForm P (single i₀ i₀ 1) (single i₁ i₁ 1) *
          (if a = b ∧ c = d then 1 else 0) := by
  by_cases hab : a = b
  · subst hab
    by_cases hcd : c = d
    · subst hcd
      by_cases hac : a = c
      · subst hac
        have hdiag : secondTraceForm P (single a a 1) (single a a 1) =
            secondTraceForm P (single i₀ i₀ 1) (single i₀ i₀ 1) := by
          simpa [Equiv.swap_apply_left] using
            secondTraceForm_single_perm P (Equiv.swap i₀ a) i₀ i₀ i₀ i₀
        rw [hdiag, secondTraceForm_hadamard_relation P hi]; simp [add_comm]
      · obtain ⟨σ, hσ₀, hσ₁⟩ := exists_perm_map_pair hi hac
        have hp := secondTraceForm_single_perm P σ i₀ i₀ i₁ i₁
        rw [hσ₀, hσ₁] at hp; simp [hp, hac]
    · rw [secondTraceForm_single_eq_zero_of_unbalanced P (by simp [hcd])]
      have hnot : ¬ (a = d ∧ a = c) := fun ⟨had, hac⟩ ↦ hcd (hac.symm.trans had)
      simp [hcd, hnot]
  · by_cases hswap_idx : a = d ∧ b = c
    · rcases hswap_idx with ⟨rfl, rfl⟩
      obtain ⟨σ, hσ₀, hσ₁⟩ := exists_perm_map_pair hi hab
      have hp := secondTraceForm_single_perm P σ i₀ i₁ i₁ i₀
      rw [hσ₀, hσ₁] at hp; simp [hp, hab]
    · rw [secondTraceForm_single_eq_zero_of_unbalanced P (by tauto)]; simp [hab, hswap_idx]

private lemma secondTraceForm_linear_comb (P X Y : Matrix n n ℂ) {i₀ i₁ : n} (hi : i₀ ≠ i₁) :
    secondTraceForm P X Y =
      secondTraceForm P (single i₀ i₁ 1) (single i₁ i₀ 1) * (X * Y).trace +
        secondTraceForm P (single i₀ i₀ 1) (single i₁ i₁ 1) * (X.trace * Y.trace) := by
  set cSwap : ℂ := secondTraceForm P (single i₀ i₁ 1) (single i₁ i₀ 1)
  set cOff : ℂ := secondTraceForm P (single i₀ i₀ 1) (single i₁ i₁ 1)
  conv_lhs => rw [matrix_eq_sum_single X, matrix_eq_sum_single Y]
  simp_rw [secondTraceForm_sum_left, secondTraceForm_sum_right]
  have hrow : ∀ a b : n,
      (∑ c : n, ∑ d : n, secondTraceForm P (single a b (X a b)) (single c d (Y c d))) =
        cSwap * (X a b * Y b a) + cOff * (if a = b then X a a * Y.trace else 0) := fun a b ↦ by
    have hterm : ∀ c d : n,
        secondTraceForm P (single a b (X a b)) (single c d (Y c d)) =
          (if c = b ∧ d = a then cSwap * (X a b * Y b a) else 0) +
            (if a = b ∧ c = d then cOff * (X a a * Y c c) else 0) := fun c d ↦ by
      have hx : single a b (X a b) = X a b • single a b (1 : ℂ) := by simp [smul_single]
      have hy : single c d (Y c d) = Y c d • single c d (1 : ℂ) := by simp [smul_single]
      rw [hx, hy, secondTraceForm_smul_left, secondTraceForm_smul_right,
        secondTraceForm_single_formula P hi]
      change X a b * (Y c d * (cSwap * (if a = d ∧ b = c then 1 else 0) +
        cOff * (if a = b ∧ c = d then 1 else 0))) = _
      by_cases h1 : a = d ∧ b = c
      · rcases h1 with ⟨rfl, rfl⟩; by_cases h2 : a = b <;> simp [h2] <;> ring
      · have h1' : ¬ (c = b ∧ d = a) := fun ⟨hc, hd⟩ ↦ h1 ⟨hd.symm, hc.symm⟩
        by_cases h2 : a = b ∧ c = d
        · rcases h2 with ⟨rfl, rfl⟩
          have hac : a ≠ c := fun hac ↦ h1 ⟨hac, hac⟩
          simp [hac, hac.symm]; ring
        · simp [h1, h1', h2]
    simp_rw [hterm, Finset.sum_add_distrib]
    congr 1
    · have h1 : ∀ c : n,
          (∑ d : n, if c = b ∧ d = a then cSwap * (X a b * Y b a) else 0) =
            if c = b then cSwap * (X a b * Y b a) else 0 :=
        fun c ↦ by by_cases hcb : c = b <;> simp [hcb]
      simp [h1]
    · by_cases hab : a = b
      · subst hab
        have h2 : (∑ c : n, ∑ d : n, if a = a ∧ c = d then cOff * (X a a * Y c c) else 0) =
            ∑ c : n, (cOff * X a a) * Y c c :=
          Finset.sum_congr rfl fun _ _ ↦ by simp [mul_assoc]
        rw [h2, ← Finset.mul_sum]; change (cOff * X a a) * Y.trace = _
        rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, mul_assoc]
      · simp [hab]
  simp_rw [hrow, Finset.sum_add_distrib]
  congr 1
  · simp only [trace, diag, Matrix.mul_apply, Finset.mul_sum]
  · have hcol : ∀ a : n,
        (∑ b : n, cOff * (if a = b then X a a * Y.trace else 0)) =
          cOff * (X a a * Y.trace) := fun _ ↦ by simp
    simp_rw [hcol, ← Finset.mul_sum, ← Finset.sum_mul]; rfl

private lemma trace_single_mul_single_mul (a b : n) (M₁ M₂ : Matrix n n ℂ) :
    (single a b (1 : ℂ) * M₁ * single b a (1 : ℂ) * M₂).trace = M₁ b b * M₂ a a := by
  have hmid : single a b (1 : ℂ) * M₁ * single b a (1 : ℂ) = M₁ b b • single a a (1 : ℂ) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]; simp_rw [single_one_mul_apply]
    by_cases hia : i = a
    · subst hia; by_cases hji : j = i
      · subst hji; simp [single_apply]
      · simp [Ne.symm hji]
    · simp [hia, Ne.symm hia]
  rw [hmid, smul_mul_assoc, trace_smul, smul_eq_mul]; congr 1
  change (∑ i : n, (single a a (1 : ℂ) * M₂) i i) = M₂ a a
  simp_rw [single_one_mul_apply]; simp

private lemma sum_secondTraceForm_single_mul (P X Y : Matrix n n ℂ) :
    (∑ a : n, ∑ b : n,
      secondTraceForm P (single a b (1 : ℂ) * X) (single b a (1 : ℂ) * Y)) =
      ∫ U : Matrix.unitaryGroup n ℂ,
        (X * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ))).trace *
          (Y * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ))).trace ∂unitaryHaarMeasure n := by
  have hinner : ∀ a : n,
      (∑ b : n, secondTraceForm P (single a b (1 : ℂ) * X) (single b a (1 : ℂ) * Y)) =
      ∫ U : Matrix.unitaryGroup n ℂ,
        (∑ b : n,
          ((single a b (1 : ℂ) * X) * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) *
            (single b a (1 : ℂ) * Y) * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ))).trace)
          ∂unitaryHaarMeasure n :=
    fun _ ↦ (integral_finset_sum_eq Finset.univ
      fun _ _ ↦ integrable_secondTraceIntegrand P _ _).symm
  simp_rw [hinner]
  rw [← integral_finset_sum_eq Finset.univ fun _ _ ↦
    integrable_finset_sum_eq Finset.univ fun _ _ ↦ integrable_secondTraceIntegrand P _ _]
  refine congrArg (integral (unitaryHaarMeasure n)) (funext fun U ↦ ?_)
  set Q : Matrix n n ℂ := (U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)
  have hterm : ∀ a b : n,
      ((single a b (1 : ℂ) * X) * Q * (single b a (1 : ℂ) * Y) * Q).trace =
        (X * Q) b b * (Y * Q) a a := fun a b ↦ by
    have hassoc : (single a b (1 : ℂ) * X) * Q * (single b a (1 : ℂ) * Y) * Q =
        single a b (1 : ℂ) * (X * Q) * single b a (1 : ℂ) * (Y * Q) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, trace_single_mul_single_mul]
  simp_rw [hterm]; simp only [trace, diag, Finset.sum_mul]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]

/-- **General bilinear second unitary conjugation moment**: for `2 ≤ Fintype.card n` and ANY
matrices `P X Y : Matrix n n ℂ`, integrating `Tr(X (Uᴴ P U) Y (Uᴴ P U))` against
`Matrix.unitaryHaarMeasure n` yields an explicit linear combination of `(X * Y).trace` and
`X.trace * Y.trace` with rational coefficients in `Fintype.card n`, `P.trace`, and
`(P * P).trace`. -/
theorem integral_unitaryHaarMeasure_trace_mul_conj_mul_conj
    (hn : 2 ≤ Fintype.card n) (P X Y : Matrix n n ℂ) :
    ∫ U : Matrix.unitaryGroup n ℂ,
      (X * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) *
        Y * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ))).trace ∂unitaryHaarMeasure n =
      (((Fintype.card n : ℂ) * P.trace ^ 2 - (P * P).trace) /
        ((Fintype.card n : ℂ) * ((Fintype.card n : ℂ) ^ 2 - 1))) * (X * Y).trace +
      (((Fintype.card n : ℂ) * (P * P).trace - P.trace ^ 2) /
        ((Fintype.card n : ℂ) * ((Fintype.card n : ℂ) ^ 2 - 1))) * (X.trace * Y.trace) := by
  obtain ⟨i₀, i₁, hi⟩ := Fintype.one_lt_card_iff.mp (Nat.one_lt_two.trans_le hn)
  set cSwap : ℂ := secondTraceForm P (single i₀ i₁ 1) (single i₁ i₀ 1)
  set cOff : ℂ := secondTraceForm P (single i₀ i₀ 1) (single i₁ i₁ 1)
  set N : ℂ := (Fintype.card n : ℂ)
  have hlin : ∀ A B : Matrix n n ℂ,
      secondTraceForm P A B = cSwap * (A * B).trace + cOff * (A.trace * B.trace) :=
    fun A B ↦ secondTraceForm_linear_comb P A B hi
  have heq1 : cSwap * N + cOff * N ^ 2 = (P * P).trace := by
    have h11 := hlin 1 1
    have hL : secondTraceForm P 1 1 = (P * P).trace := by
      simp only [secondTraceForm, one_mul]
      have hsq : ∀ U : Matrix.unitaryGroup n ℂ,
          (((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) *
            ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ))).trace = (P * P).trace := fun U ↦ by
        have hUU : (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 := unitary_mul_conjTranspose U
        have hprod : ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) *
            ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) =
            (U : Matrix n n ℂ)ᴴ * (P * P) * (U : Matrix n n ℂ) := by
          calc
            (U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ) *
                ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ))
              = (U : Matrix n n ℂ)ᴴ * P *
                  ((U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ) * P * (U : Matrix n n ℂ) := by
                simp only [Matrix.mul_assoc]
            _ = (U : Matrix n n ℂ)ᴴ * (P * P) * (U : Matrix n n ℂ) := by
                simp [hUU, Matrix.mul_assoc]
        rw [hprod, trace_conj_unitary (P * P) U]
      simp [hsq]
    rw [hL] at h11; simpa [N, sq] using h11.symm
  have heq2 : cSwap * N ^ 2 + cOff * N = P.trace ^ 2 := by
    have hsumL : (∑ a : n, ∑ b : n,
        secondTraceForm P (single a b (1 : ℂ)) (single b a (1 : ℂ))) = P.trace ^ 2 := by
      have h1 := sum_secondTraceForm_single_mul P 1 1
      simp only [mul_one, one_mul, trace_conj_unitary P] at h1; simpa [sq] using h1
    have hsumR : (∑ a : n, ∑ b : n,
        secondTraceForm P (single a b (1 : ℂ)) (single b a (1 : ℂ))) =
        cSwap * N ^ 2 + cOff * N := by
      simp_rw [hlin]
      have htr1 : ∀ a b : n, (single a b (1 : ℂ) * single b a (1 : ℂ)).trace = 1 :=
        fun _ _ ↦ by simp
      have htr2 : ∀ a b : n,
          (single a b (1 : ℂ)).trace * (single b a (1 : ℂ)).trace =
            if b = a then 1 else 0 := fun a b ↦ by
        by_cases hab : b = a
        · subst hab; simp
        · have h0 : (single a b (1 : ℂ)).trace = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              rw [diag_apply, single_apply]
              exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ (hab (h2.trans h1.symm)).elim
          simp [h0, hab]
      simp_rw [htr1, htr2, mul_one, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, N]; ring
    exact hsumR.symm.trans hsumL
  have hden : N * (N ^ 2 - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (sub_ne_zero.mpr (by dsimp only [N]; norm_cast; nlinarith))
  have hcSwap : cSwap = (N * P.trace ^ 2 - (P * P).trace) / (N * (N ^ 2 - 1)) := by
    rw [eq_div_iff hden]; linear_combination N * heq2 - heq1
  have hcOff : cOff = (N * (P * P).trace - P.trace ^ 2) / (N * (N ^ 2 - 1)) := by
    rw [eq_div_iff hden]; linear_combination N * heq1 - heq2
  change secondTraceForm P X Y = _; rw [hlin X Y, hcSwap, hcOff]

/-- **General product-of-traces second unitary conjugation moment**: for `2 ≤ Fintype.card n` and
ANY matrices `P X Y : Matrix n n ℂ`, integrating `Tr(X (Uᴴ P U)) * Tr(Y (Uᴴ P U))` against
`Matrix.unitaryHaarMeasure n` swaps the roles of `(X * Y).trace` and `X.trace * Y.trace` relative
to `Matrix.integral_unitaryHaarMeasure_trace_mul_conj_mul_conj`. -/
theorem integral_unitaryHaarMeasure_trace_mul_conj_mul_trace_mul_conj
    (hn : 2 ≤ Fintype.card n) (P X Y : Matrix n n ℂ) :
    ∫ U : Matrix.unitaryGroup n ℂ,
      (X * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ))).trace *
        (Y * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ))).trace ∂unitaryHaarMeasure n =
      (((Fintype.card n : ℂ) * P.trace ^ 2 - (P * P).trace) /
        ((Fintype.card n : ℂ) * ((Fintype.card n : ℂ) ^ 2 - 1))) * (X.trace * Y.trace) +
      (((Fintype.card n : ℂ) * (P * P).trace - P.trace ^ 2) /
        ((Fintype.card n : ℂ) * ((Fintype.card n : ℂ) ^ 2 - 1))) * (X * Y).trace := by
  rw [← sum_secondTraceForm_single_mul P X Y]
  simp_rw [secondTraceForm, integral_unitaryHaarMeasure_trace_mul_conj_mul_conj hn,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · congr 1
    have h1 : ∀ a b : n,
        ((single a b (1 : ℂ) * X) * (single b a (1 : ℂ) * Y)).trace = X b b * Y a a :=
      fun a b ↦ by rw [← Matrix.mul_assoc]; exact trace_single_mul_single_mul a b X Y
    simp_rw [h1]
    simp only [trace, diag, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  · congr 1
    have htr : ∀ (M : Matrix n n ℂ) (x y : n), (single x y (1 : ℂ) * M).trace = M y x := by
      intro M x y; change (∑ i : n, (single x y (1 : ℂ) * M) i i) = M y x
      simp_rw [single_one_mul_apply]; simp
    simp_rw [htr]; rw [Finset.sum_comm]; rfl

/-- **General squared-trace second unitary conjugation moment**: for `2 ≤ Fintype.card n` and ANY
matrices `P A : Matrix n n ℂ`, integrating `(Tr(A (Uᴴ P U)))^2` against
`Matrix.unitaryHaarMeasure n` yields an explicit linear combination of `A.trace ^ 2` and
`(A ^ 2).trace`. -/
theorem integral_unitaryHaarMeasure_trace_mul_conj_sq
    (hn : 2 ≤ Fintype.card n) (P A : Matrix n n ℂ) :
    ∫ U : Matrix.unitaryGroup n ℂ,
      ((A * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ))).trace) ^ 2 ∂unitaryHaarMeasure n =
      (((Fintype.card n : ℂ) * P.trace ^ 2 - (P * P).trace) /
        ((Fintype.card n : ℂ) * ((Fintype.card n : ℂ) ^ 2 - 1))) * A.trace ^ 2 +
      (((Fintype.card n : ℂ) * (P * P).trace - P.trace ^ 2) /
        ((Fintype.card n : ℂ) * ((Fintype.card n : ℂ) ^ 2 - 1))) * (A ^ 2).trace := by
  simpa only [sq] using
    integral_unitaryHaarMeasure_trace_mul_conj_mul_trace_mul_conj hn P A A

omit [DecidableEq n] in
private lemma trace_eq_rank_of_isStarProjection {P : Matrix n n ℂ} (hP : IsStarProjection P) :
    P.trace = (P.rank : ℂ) := by
  classical
  have hH : P.IsHermitian := by
    rw [IsHermitian, ← star_eq_conjTranspose]; exact hP.isSelfAdjoint.star_eq
  have heig : ∀ i : n, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := fun i ↦ by
    set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
    set D : Matrix n n ℂ := diagonal (Complex.ofReal ∘ hH.eigenvalues)
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hspec : P = U * D * star U := by
      simpa [U, D, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
    have hPU : P * U = U * D := by
      calc
        P * U = (U * D * star U) * U := by conv_lhs => rw [hspec]
        _ = U * D * (star U * U) := by simp only [Matrix.mul_assoc]
        _ = U * D := by rw [hUU, mul_one]
    have hP2U : P * P * U = U * (D * D) := by
      rw [Matrix.mul_assoc, hPU, ← Matrix.mul_assoc, hPU, Matrix.mul_assoc]
    rw [hP.isIdempotentElem.eq] at hP2U
    have hDD : D * D = D := by
      simpa [← Matrix.mul_assoc, hUU] using congrArg (star U * ·) (hP2U.symm.trans hPU)
    have hii := congrArg (fun M : Matrix n n ℂ ↦ M i i) hDD
    simp only [D, diagonal_mul_diagonal, diagonal_apply_eq, Function.comp_apply] at hii
    have hii_real : hH.eigenvalues i * hH.eigenvalues i = hH.eigenvalues i := by
      exact_mod_cast hii
    have h01 : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by linear_combination hii_real
    exact (mul_eq_zero.mp h01).imp id sub_eq_zero.mp
  rw [hH.trace_eq_sum_eigenvalues, hH.rank_eq_card_non_zero_eigs]
  have hsum : (∑ i : n, (hH.eigenvalues i : ℂ)) =
      ∑ i : n, if hH.eigenvalues i ≠ 0 then (1 : ℂ) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by rcases heig i with h | h <;> simp [h]
  change (∑ i : n, (hH.eigenvalues i : ℂ)) = _
  rw [hsum, Finset.sum_boole]; congr 1; rw [Fintype.card_subtype]

/-- **Bilinear Weingarten second conjugation moment for an orthogonal projection**: for
`2 ≤ Fintype.card n` and `hP : IsStarProjection P`, integrating `Tr(X (Uᴴ P U) Y (Uᴴ P U))`
against `Matrix.unitaryHaarMeasure n` gives `α_{N, r} Tr(X Y) + β_{N, r} Tr(X) Tr(Y)` with
`N = Fintype.card n` and `r = P.rank`. -/
theorem integral_unitaryHaarMeasure_trace_mul_conj_mul_conj_of_isStarProjection
    (hn : 2 ≤ Fintype.card n) {P : Matrix n n ℂ} (hP : IsStarProjection P)
    (X Y : Matrix n n ℂ) :
    ∫ U : Matrix.unitaryGroup n ℂ,
      (X * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) *
        Y * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ))).trace ∂unitaryHaarMeasure n =
      (weingartenAlpha (Fintype.card n) P.rank : ℂ) * (X * Y).trace +
      (weingartenBeta (Fintype.card n) P.rank : ℂ) * (X.trace * Y.trace) := by
  rw [integral_unitaryHaarMeasure_trace_mul_conj_mul_conj hn P X Y,
    hP.isIdempotentElem.eq, trace_eq_rank_of_isStarProjection hP]
  congr 2
  · rw [weingartenAlpha_def]; push_cast; ring
  · rw [weingartenBeta_def]; push_cast; ring

/-- **Alternating-square Weingarten second moment for an orthogonal projection**: setting
`X = Y = A`, `∫ U, ((A * (Uᴴ P U)) ^ 2).trace = α_{N, r} (A ^ 2).trace + β_{N, r} A.trace ^ 2`. -/
theorem integral_unitaryHaarMeasure_trace_mul_conj_pow_two_of_isStarProjection
    (hn : 2 ≤ Fintype.card n) {P : Matrix n n ℂ} (hP : IsStarProjection P) (A : Matrix n n ℂ) :
    ∫ U : Matrix.unitaryGroup n ℂ,
      ((A * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ))) ^ 2).trace ∂unitaryHaarMeasure n =
      (weingartenAlpha (Fintype.card n) P.rank : ℂ) * (A ^ 2).trace +
      (weingartenBeta (Fintype.card n) P.rank : ℂ) * A.trace ^ 2 := by
  have hsq : ∀ U : Matrix.unitaryGroup n ℂ,
      ((A * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ))) ^ 2) =
        A * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) *
          A * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ)) :=
    fun _ ↦ by simp [sq, Matrix.mul_assoc]
  simp_rw [hsq]
  simpa [sq] using
    integral_unitaryHaarMeasure_trace_mul_conj_mul_conj_of_isStarProjection hn hP A A

/-- **Product-of-traces Weingarten second moment for an orthogonal projection**: for
`2 ≤ Fintype.card n` and `hP : IsStarProjection P`,
`∫ U, Tr(X (Uᴴ P U)) * Tr(Y (Uᴴ P U)) = α_{N, r} Tr(X) Tr(Y) + β_{N, r} Tr(X Y)`. -/
theorem integral_unitaryHaarMeasure_trace_mul_conj_mul_trace_of_isStarProjection
    (hn : 2 ≤ Fintype.card n) {P : Matrix n n ℂ} (hP : IsStarProjection P)
    (X Y : Matrix n n ℂ) :
    ∫ U : Matrix.unitaryGroup n ℂ,
      (X * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ))).trace *
        (Y * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ))).trace ∂unitaryHaarMeasure n =
      (weingartenAlpha (Fintype.card n) P.rank : ℂ) * (X.trace * Y.trace) +
      (weingartenBeta (Fintype.card n) P.rank : ℂ) * (X * Y).trace := by
  rw [integral_unitaryHaarMeasure_trace_mul_conj_mul_trace_mul_conj hn P X Y,
    hP.isIdempotentElem.eq, trace_eq_rank_of_isStarProjection hP]
  congr 2
  · rw [weingartenAlpha_def]; push_cast; ring
  · rw [weingartenBeta_def]; push_cast; ring

/-- **Squared-trace Weingarten second moment for an orthogonal projection**: for
`2 ≤ Fintype.card n` and `hP : IsStarProjection P`,
`∫ U, ((A * (Uᴴ P U)).trace) ^ 2 = α_{N, r} A.trace ^ 2 + β_{N, r} (A ^ 2).trace`. -/
theorem integral_unitaryHaarMeasure_trace_mul_conj_sq_of_isStarProjection
    (hn : 2 ≤ Fintype.card n) {P : Matrix n n ℂ} (hP : IsStarProjection P) (A : Matrix n n ℂ) :
    ∫ U : Matrix.unitaryGroup n ℂ,
      ((A * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ))).trace) ^ 2 ∂unitaryHaarMeasure n =
      (weingartenAlpha (Fintype.card n) P.rank : ℂ) * A.trace ^ 2 +
      (weingartenBeta (Fintype.card n) P.rank : ℂ) * (A ^ 2).trace := by
  simpa only [sq] using
    integral_unitaryHaarMeasure_trace_mul_conj_mul_trace_of_isStarProjection hn hP A A

/-- **Centered `L²` variance of `Tr(A (Uᴴ P U))` for an orthogonal projection**: for
`2 ≤ Fintype.card n`, `hP : IsStarProjection P`, and ANY complex matrix `A : Matrix n n ℂ`,
the centered second moment of `(A * (Uᴴ * P * U)).trace` around its Haar expectation
`((P.rank : ℂ) / (Fintype.card n : ℂ)) * A.trace` equals
`weingartenBeta (Fintype.card n) P.rank *
  ((Aᴴ * A).trace.re - (Fintype.card n)⁻¹ * ‖A.trace‖ ^ 2)`. -/
theorem integral_unitaryHaarMeasure_norm_trace_mul_conj_sub_sq_of_isStarProjection
    (hn : 2 ≤ Fintype.card n) {P : Matrix n n ℂ} (hP : IsStarProjection P) (A : Matrix n n ℂ) :
    ∫ U : Matrix.unitaryGroup n ℂ,
      ‖(A * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ))).trace -
          ((P.rank : ℂ) / (Fintype.card n : ℂ)) * A.trace‖ ^ 2 ∂unitaryHaarMeasure n =
      weingartenBeta (Fintype.card n) P.rank *
        ((Aᴴ * A).trace.re - (Fintype.card n : ℝ)⁻¹ * ‖A.trace‖ ^ 2) := by
  have : Nonempty n := Fintype.card_pos_iff.mp (Nat.zero_lt_two.trans_le hn)
  set N : ℕ := Fintype.card n; set M : ℕ := P.rank
  set μc : ℂ := ((M : ℂ) / (N : ℂ)) * A.trace
  set Z : Matrix.unitaryGroup n ℂ → ℂ :=
    fun U ↦ (A * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ))).trace
  have hPconj : Pᴴ = P := by rw [← star_eq_conjTranspose]; exact hP.isSelfAdjoint.star_eq
  have hZstar : ∀ U : Matrix.unitaryGroup n ℂ,
      star (Z U) = (Aᴴ * ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ))).trace := fun U ↦ by
    have hQ : ((U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ))ᴴ =
        (U : Matrix n n ℂ)ᴴ * P * (U : Matrix n n ℂ) := by
      simp [conjTranspose_mul, hPconj, Matrix.mul_assoc]
    rw [← trace_conjTranspose, conjTranspose_mul, hQ, trace_mul_comm _ Aᴴ]
  have hZcont : Continuous Z := (continuous_const.mul (continuous_conjMatrix P)).matrix_trace
  have hZint : Integrable Z (unitaryHaarMeasure n) :=
    integrable_unitaryHaarMeasure_of_continuous hZcont
  have hZstar_int : Integrable (fun U ↦ star (Z U)) (unitaryHaarMeasure n) :=
    integrable_unitaryHaarMeasure_of_continuous (continuous_star.comp hZcont)
  have hZZ_int : Integrable (fun U ↦ star (Z U) * Z U) (unitaryHaarMeasure n) :=
    integrable_unitaryHaarMeasure_of_continuous ((continuous_star.comp hZcont).mul hZcont)
  have hmean : ∫ U, Z U ∂unitaryHaarMeasure n = μc := by
    simp only [Z, μc, M, N]
    rw [integral_unitaryHaarMeasure_trace_mul_conjTranspose_mul A P,
      trace_eq_rank_of_isStarProjection hP, div_eq_mul_inv, mul_comm (P.rank : ℂ)]
  have hmean_star : ∫ U, star (Z U) ∂unitaryHaarMeasure n = star μc := by
    change ∫ U, (starRingEnd ℂ) (Z U) ∂unitaryHaarMeasure n = (starRingEnd ℂ) μc
    rw [integral_conj, hmean]
  have hsecond : ∫ U, star (Z U) * Z U ∂unitaryHaarMeasure n =
      (weingartenAlpha N M : ℂ) * (Aᴴ.trace * A.trace) +
        (weingartenBeta N M : ℂ) * (Aᴴ * A).trace := by
    simp_rw [hZstar]
    exact integral_unitaryHaarMeasure_trace_mul_conj_mul_trace_of_isStarProjection hn hP Aᴴ A
  have hcoeff : weingartenAlpha N M - ((M : ℝ) / (N : ℝ)) ^ 2 =
      -weingartenBeta N M * (N : ℝ)⁻¹ := by
    rw [weingartenAlpha_def, weingartenBeta_def]
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hn
    have hN0 : (N : ℝ) ≠ 0 := by linarith
    have hNsq : (N : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp; ring
  have hnorm_re : ∀ w : ℂ, ‖w‖ ^ 2 = (star w * w).re := fun w ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [Complex.mul_re]
  have hlhs : (∫ U, ‖Z U - μc‖ ^ 2 ∂unitaryHaarMeasure n) =
      Complex.re (∫ U, star (Z U - μc) * (Z U - μc) ∂unitaryHaarMeasure n) := by
    simp_rw [hnorm_re]
    have hsub_cont : Continuous (fun U ↦ star (Z U - μc) * (Z U - μc)) :=
      (continuous_star.comp (hZcont.sub continuous_const)).mul (hZcont.sub continuous_const)
    exact Complex.reCLM.integral_comp_comm (integrable_unitaryHaarMeasure_of_continuous hsub_cont)
  change (∫ U, ‖Z U - μc‖ ^ 2 ∂unitaryHaarMeasure n) = _; rw [hlhs]
  have hexp : (∫ U, star (Z U - μc) * (Z U - μc) ∂unitaryHaarMeasure n) =
      (weingartenBeta N M : ℂ) *
        ((Aᴴ * A).trace - ((N : ℝ) : ℂ)⁻¹ * (Aᴴ.trace * A.trace)) := by
    have h1 : Integrable (fun U ↦ star (Z U) * Z U + -star μc * Z U)
        (unitaryHaarMeasure n) := hZZ_int.add (hZint.const_mul _)
    have h2 : Integrable (fun U ↦ -μc * star (Z U) + star μc * μc)
        (unitaryHaarMeasure n) := (hZstar_int.const_mul _).add (integrable_const _)
    have huniv : (unitaryHaarMeasure n).real Set.univ = 1 := by simp [Measure.real]
    have hpt2 : (fun U ↦ star (Z U - μc) * (Z U - μc)) =
        fun U ↦ (star (Z U) * Z U + -star μc * Z U) + (-μc * star (Z U) + star μc * μc) :=
      funext fun _ ↦ by rw [star_sub]; ring
    rw [hpt2, integral_add h1 h2, integral_add hZZ_int (hZint.const_mul _),
      integral_add (hZstar_int.const_mul _) (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const, huniv,
      one_smul, hsecond, hmean, hmean_star]
    have hμstar : star μc = ((M : ℂ) / (N : ℂ)) * Aᴴ.trace := by
      simp only [μc, star_mul', star_div₀, star_natCast, ← trace_conjTranspose, mul_comm]
    rw [hμstar]; dsimp only [μc]
    have hcoeffC : (weingartenAlpha N M : ℂ) - ((M : ℂ) / (N : ℂ)) ^ 2 =
        -(weingartenBeta N M : ℂ) * ((N : ℝ) : ℂ)⁻¹ := by
      simpa using congrArg (Complex.ofReal : ℝ → ℂ) hcoeff
    linear_combination hcoeffC * (Aᴴ.trace * A.trace)
  rw [hexp]
  have htr_norm : (Aᴴ.trace * A.trace).re = ‖A.trace‖ ^ 2 := by
    rw [trace_conjTranspose, ← hnorm_re]
  rw [Complex.re_ofReal_mul, Complex.sub_re, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    htr_norm]

end SecondMoment

end Matrix

namespace ProbabilityTheory

/-! ### Convergence in probability of empirical spectral measures -/

section SpectralConvergenceInProb

/-- **Convergence in probability of random probability measures on `ℝ`** (in particular empirical
spectral measures of random Hermitian matrices) along a filter `l : Filter ι` on a family of
measurable spaces `(Ω i, P i)`, measured in the Lévy–Prokhorov distance
`MeasureTheory.levyProkhorovDist`. -/
def TendstoSpectralMeasureInProb {ι : Type*} (l : Filter ι)
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) (Ξ : ∀ i, Ω i → ProbabilityMeasure ℝ)
    (μ : ProbabilityMeasure ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun i ↦ P i {ω | ε ≤ levyProkhorovDist (Ξ i ω : Measure ℝ) (μ : Measure ℝ)}) l (𝓝 0)

/-- Definitional unfolding of `ProbabilityTheory.TendstoSpectralMeasureInProb`. -/
theorem tendstoSpectralMeasureInProb_def {ι : Type*} (l : Filter ι)
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) (Ξ : ∀ i, Ω i → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ) :
    TendstoSpectralMeasureInProb l P Ξ μ =
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun i ↦ P i {ω | ε ≤ levyProkhorovDist (Ξ i ω : Measure ℝ) (μ : Measure ℝ)})
          l (𝓝 0) := by rfl

@[simp, grind =]
theorem tendstoSpectralMeasureInProb_iff {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {Ξ : ∀ i, Ω i → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} :
    TendstoSpectralMeasureInProb l P Ξ μ ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun i ↦ P i {ω | ε ≤ levyProkhorovDist (Ξ i ω : Measure ℝ) (μ : Measure ℝ)})
          l (𝓝 0) := by rw [tendstoSpectralMeasureInProb_def]

/-- Real-valued probability characterization of `TendstoSpectralMeasureInProb` on a family of
probability spaces. -/
theorem tendstoSpectralMeasureInProb_iff_measureReal {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {Ξ : ∀ i, Ω i → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} :
    TendstoSpectralMeasureInProb l P Ξ μ ↔
      ∀ ε : ℝ, 0 < ε → Tendsto
        (fun i ↦ (P i).real {ω | ε ≤ levyProkhorovDist (Ξ i ω : Measure ℝ) (μ : Measure ℝ)})
        l (𝓝 0) := by
  rw [tendstoSpectralMeasureInProb_iff]
  refine forall₂_congr fun ε _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  · have hreal := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
    have hcongr : (fun i ↦ ENNReal.ofReal
        ((P i).real {ω | ε ≤ levyProkhorovDist (Ξ i ω : Measure ℝ) (μ : Measure ℝ)})) =
        fun i ↦ P i {ω | ε ≤ levyProkhorovDist (Ξ i ω : Measure ℝ) (μ : Measure ℝ)} :=
      funext fun i ↦ ENNReal.ofReal_toReal (measure_ne_top (P i) _)
    rwa [Function.comp_def, hcongr, ENNReal.ofReal_zero] at hreal

/-- Filter monotonicity of `TendstoSpectralMeasureInProb`. -/
theorem TendstoSpectralMeasureInProb.mono_left {ι : Type*} {l₁ l₂ : Filter ι} (hl : l₁ ≤ l₂)
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {Ξ : ∀ i, Ω i → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (h : TendstoSpectralMeasureInProb l₂ P Ξ μ) : TendstoSpectralMeasureInProb l₁ P Ξ μ := by
  rw [tendstoSpectralMeasureInProb_iff] at h ⊢; exact fun ε hε ↦ (h ε hε).mono_left hl

/-- Reindexing `TendstoSpectralMeasureInProb` along `Tendsto φ l' l`. -/
theorem TendstoSpectralMeasureInProb.comp {ι κ : Type*} {l : Filter ι} {l' : Filter κ}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {Ξ : ∀ i, Ω i → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (h : TendstoSpectralMeasureInProb l P Ξ μ) {φ : κ → ι} (hφ : Tendsto φ l' l) :
    TendstoSpectralMeasureInProb l' (fun k ↦ P (φ k)) (fun k ↦ Ξ (φ k)) μ := by
  rw [tendstoSpectralMeasureInProb_iff] at h ⊢; exact fun ε hε ↦ (h ε hε).comp hφ

/-- Eventual almost-everywhere congruence for `TendstoSpectralMeasureInProb`. -/
theorem TendstoSpectralMeasureInProb.congr {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {Ξ Ξ' : ∀ i, Ω i → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (h : TendstoSpectralMeasureInProb l P Ξ μ)
    (hΞ : ∀ᶠ i in l, ∀ᵐ ω ∂P i, Ξ i ω = Ξ' i ω) : TendstoSpectralMeasureInProb l P Ξ' μ := by
  rw [tendstoSpectralMeasureInProb_iff] at h ⊢; intro ε hε; refine (h ε hε).congr' ?_
  filter_upwards [hΞ] with i hi; refine measure_congr ?_; filter_upwards [hi] with ω hω; simp [hω]

/-- Symmetric almost-everywhere congruence equivalence for `TendstoSpectralMeasureInProb`. -/
theorem tendstoSpectralMeasureInProb_congr {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {Ξ Ξ' : ∀ i, Ω i → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hΞ : ∀ᶠ i in l, ∀ᵐ ω ∂P i, Ξ i ω = Ξ' i ω) :
    TendstoSpectralMeasureInProb l P Ξ μ ↔ TendstoSpectralMeasureInProb l P Ξ' μ :=
  ⟨fun h ↦ h.congr hΞ, fun h ↦ h.congr (hΞ.mono fun _ hi ↦ hi.mono fun _ hω ↦ hω.symm)⟩

/-- **Deterministic specialization**: on a family of probability spaces `(Ω i, P i)`, a
deterministic family `fun i _ ↦ ν i` converges in probability in `TendstoSpectralMeasureInProb`
if and only if `ν` converges weakly to `μ` (`Tendsto ν l (𝓝 μ)`). -/
theorem tendstoSpectralMeasureInProb_const {ι : Type*} {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    (ν : ι → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ) :
    TendstoSpectralMeasureInProb l P (fun i _ ↦ ν i) μ ↔ Tendsto ν l (𝓝 μ) := by
  rw [tendstoSpectralMeasureInProb_iff]
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ)
  have he_iff : Tendsto ν l (𝓝 μ) ↔ Tendsto (fun i ↦ e (ν i)) l (𝓝 (e μ)) :=
    ⟨e.continuous.continuousAt.tendsto.comp, fun h ↦ by
      have hcomp : (fun i ↦ e.symm (e (ν i))) = ν := funext fun i ↦ e.symm_apply_apply (ν i)
      rw [← hcomp]
      have hsymm : Tendsto (e.symm ∘ fun i ↦ e (ν i)) l (𝓝 (e.symm (e μ))) :=
        e.symm.continuous.continuousAt.tendsto.comp h
      rwa [e.symm_apply_apply μ] at hsymm⟩
  rw [he_iff, Metric.tendsto_nhds]
  have hdist : ∀ i, dist (e (ν i)) (e μ) = levyProkhorovDist (ν i : Measure ℝ) (μ : Measure ℝ) :=
    fun i ↦ LevyProkhorov.dist_probabilityMeasure_def (e (ν i)) (e μ)
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · have hlt1 : ∀ᶠ i in l,
        P i {ω | ε / 2 ≤ levyProkhorovDist (ν i : Measure ℝ) (μ : Measure ℝ)} < 1 :=
      (h (ε / 2) (half_pos hε)).eventually (Iio_mem_nhds zero_lt_one)
    filter_upwards [hlt1] with i hi; rw [hdist i]
    have hlt : levyProkhorovDist (ν i : Measure ℝ) (μ : Measure ℝ) < ε / 2 := by
      by_contra hge; push Not at hge
      have huniv : {ω : Ω i | ε / 2 ≤ levyProkhorovDist (ν i : Measure ℝ) (μ : Measure ℝ)} =
          Set.univ := eq_univ_of_forall fun _ ↦ hge
      rw [huniv, measure_univ] at hi; exact lt_irrefl _ hi
    linarith
  · have hzero : ∀ᶠ i in l,
        P i {ω | ε ≤ levyProkhorovDist (ν i : Measure ℝ) (μ : Measure ℝ)} = 0 := by
      filter_upwards [h ε hε] with i hi; rw [hdist i] at hi
      have hemp : {ω : Ω i | ε ≤ levyProkhorovDist (ν i : Measure ℝ) (μ : Measure ℝ)} = ∅ :=
        eq_empty_of_forall_notMem fun _ hge ↦ not_le_of_gt hi hge
      simp [hemp]
    exact tendsto_const_nhds.congr' (hzero.mono fun _ hi ↦ hi.symm)

/-- **Bridge to `MeasureTheory.TendstoInMeasure`** on a constant measurable space `(Ω₀, P₀)` via
the Lévy–Prokhorov metric wrapper `MeasureTheory.LevyProkhorov.ofMeasure`. -/
theorem tendstoSpectralMeasureInProb_iff_tendstoInMeasure
    {ι : Type*} (l : Filter ι) {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
    (Ξ : ι → Ω₀ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ) :
    TendstoSpectralMeasureInProb l (fun _ ↦ P₀) Ξ μ ↔
      TendstoInMeasure P₀ (fun i ω ↦ LevyProkhorov.ofMeasure (Ξ i ω)) l
        (fun _ ↦ LevyProkhorov.ofMeasure μ) := by
  rw [tendstoSpectralMeasureInProb_iff, tendstoInMeasure_iff_dist]; rfl

/-- **Perturbation / Slutsky lemma for `TendstoSpectralMeasureInProb`**: if `Ξ` converges in
probability to `μ` and the Lévy–Prokhorov distance between `Ξ'` and `Ξ` tends to `0` in
probability, then `Ξ'` also converges in probability to `μ`. -/
theorem TendstoSpectralMeasureInProb.of_levyProkhorovDist_tendsto_zero
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} {Ξ Ξ' : ∀ i, Ω i → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hΞ : TendstoSpectralMeasureInProb l P Ξ μ)
    (hpert : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ P i {ω | ε ≤ levyProkhorovDist (Ξ' i ω : Measure ℝ) (Ξ i ω : Measure ℝ)})
        l (𝓝 0)) : TendstoSpectralMeasureInProb l P Ξ' μ := by
  rw [tendstoSpectralMeasureInProb_iff] at hΞ ⊢; intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  have hsum : Tendsto
      (fun i ↦ P i {ω | ε / 2 ≤ levyProkhorovDist (Ξ' i ω : Measure ℝ) (Ξ i ω : Measure ℝ)} +
        P i {ω | ε / 2 ≤ levyProkhorovDist (Ξ i ω : Measure ℝ) (μ : Measure ℝ)})
      l (𝓝 0) := by simpa using (hpert (ε / 2) hhalf).add (hΞ (ε / 2) hhalf)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Filter.Eventually.of_forall fun _ ↦ bot_le) (Filter.Eventually.of_forall fun i ↦ ?_)
  have hsub : {ω : Ω i | ε ≤ levyProkhorovDist (Ξ' i ω : Measure ℝ) (μ : Measure ℝ)} ⊆
      {ω : Ω i | ε / 2 ≤ levyProkhorovDist (Ξ' i ω : Measure ℝ) (Ξ i ω : Measure ℝ)} ∪
        {ω : Ω i | ε / 2 ≤ levyProkhorovDist (Ξ i ω : Measure ℝ) (μ : Measure ℝ)} := fun ω hω ↦ by
    have htri :=
      levyProkhorovDist_triangle (Ξ' i ω : Measure ℝ) (Ξ i ω : Measure ℝ) (μ : Measure ℝ)
    by_contra hnot; simp only [mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot hω; linarith
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- **Uniqueness of in-probability spectral limits** along any nontrivial filter `[l.NeBot]` on a
family of probability spaces. -/
theorem TendstoSpectralMeasureInProb.unique {ι : Type*} {l : Filter ι} [l.NeBot]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {Ξ : ∀ i, Ω i → ProbabilityMeasure ℝ} {μ₁ μ₂ : ProbabilityMeasure ℝ}
    (h₁ : TendstoSpectralMeasureInProb l P Ξ μ₁)
    (h₂ : TendstoSpectralMeasureInProb l P Ξ μ₂) : μ₁ = μ₂ := by
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ℝ)
  suffices e μ₁ = e μ₂ from e.injective this
  by_contra hne
  set ε : ℝ := dist (e μ₁) (e μ₂) / 2 with hε_def
  have hε : 0 < ε := half_pos (dist_pos.mpr hne)
  rw [tendstoSpectralMeasureInProb_iff] at h₁ h₂
  have hsum : Tendsto
      (fun i ↦ P i {ω | ε ≤ levyProkhorovDist (Ξ i ω : Measure ℝ) (μ₁ : Measure ℝ)} +
        P i {ω | ε ≤ levyProkhorovDist (Ξ i ω : Measure ℝ) (μ₂ : Measure ℝ)})
      l (𝓝 0) := by simpa using (h₁ ε hε).add (h₂ ε hε)
  obtain ⟨i, hi⟩ := (hsum.eventually (Iio_mem_nhds zero_lt_one)).exists
  have huniv : (Set.univ : Set (Ω i)) ⊆
      {ω | ε ≤ levyProkhorovDist (Ξ i ω : Measure ℝ) (μ₁ : Measure ℝ)} ∪
        {ω | ε ≤ levyProkhorovDist (Ξ i ω : Measure ℝ) (μ₂ : Measure ℝ)} := fun ω _ ↦ by
    have hd12 : dist (e μ₁) (e μ₂) = levyProkhorovDist (μ₁ : Measure ℝ) (μ₂ : Measure ℝ) :=
      LevyProkhorov.dist_probabilityMeasure_def (e μ₁) (e μ₂)
    have htri := levyProkhorovDist_triangle (μ₁ : Measure ℝ) (Ξ i ω : Measure ℝ) (μ₂ : Measure ℝ)
    rw [levyProkhorovDist_comm (μ₁ : Measure ℝ) (Ξ i ω : Measure ℝ)] at htri
    by_contra hnot; simp only [mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    linarith [hε_def, hd12, htri, hnot.1, hnot.2]
  have h1le :=
    ((measure_univ (μ := P i)).symm.trans_le (measure_mono huniv)).trans (measure_union_le _ _)
  exact not_lt_of_ge h1le hi

end SpectralConvergenceInProb

end ProbabilityTheory
