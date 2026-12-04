module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace

import PaperLib.Analysis.VonNeumannAlgebra.EquatorAverageHarmonic
import PaperLib.Analysis.VonNeumannAlgebra.FrameFunctionContinuity
import PaperLib.Analysis.VonNeumannAlgebra.GleasonComplexReduction
import PaperLib.Analysis.VonNeumannAlgebra.JordanStarHom
import PaperLib.Analysis.VonNeumannAlgebra.ProjectionComparison
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.InnerProductSpace.Trace.Free
import TauCeti.LinearAlgebra.Basis.SumExtend

/-!
# Gleason's Theorem on Finite-Dimensional Complex Hilbert Spaces

This module formalizes projection probability measures and finite additive projection measures on
bounded operators `H →L[ℂ] H`, proves **Gleason's theorem** (Gleason 1957) unconditionally under
standard Lean axioms for finite-dimensional complex Hilbert spaces of dimension at least `3`,
derives its unnormalized and positive-linear-functional consequences, and establishes base-case
(`dim = 1`), joint non-vacuity (`dim = 3`), dimension-sharpness (`dim = 2`), and
positivity-sharpness (`dim = 3` without nonnegativity) witnesses.

## Main declarations

* `VonNeumannAlgebra.IsProjMeasure`, `VonNeumannAlgebra.IsFiniteProjMeasure`:
  nonnegative orthogonally additive (probability and finite) measures on
  `{p : H →L[ℂ] H // IsStarProjection p}`.
* `VonNeumannAlgebra.span_starProjection_eq_top`,
  `VonNeumannAlgebra.trace_comp_eq_zero_of_forall_proj`: spanning of `H →L[ℂ] H` by
  `*`-projections and unconditional trace-uniqueness.
* `VonNeumannAlgebra.gleason_theorem`: Gleason's theorem (1957) for `3 ≤ Module.finrank ℂ H`.
* `VonNeumannAlgebra.existsUnique_densityOperator_of_isFiniteProjMeasure`,
  `VonNeumannAlgebra.existsUnique_linearMap_of_isProjMeasure`,
  `VonNeumannAlgebra.existsUnique_linearMap_of_isFiniteProjMeasure`:
  unnormalized and positive-linear-functional consequences.
* `VonNeumannAlgebra.existsUnique_densityOperator_of_finrank_eq_one`,
  `VonNeumannAlgebra.existsUnique_densityOperator_maximallyMixed_fin_three`,
  `VonNeumannAlgebra.exists_isProjMeasure_not_trace_fin_two`,
  `VonNeumannAlgebra.exists_orthAdditive_not_trace_fin_three`:
  standard-Lean-axioms base-case, joint non-vacuity, and hypothesis-sharpness theorems.
-/

public section

noncomputable section

open scoped InnerProductSpace ComplexOrder

namespace VonNeumannAlgebra

open PaperLib.VonNeumannAlgebra

universe u

section ProjMeasures

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A real-valued function `μ` on the $*$-projections of `H →L[ℂ] H` is a **finite projection
measure** if it is everywhere nonnegative and additive on orthogonal projections (`p * q = 0`). -/
@[expose] def IsFiniteProjMeasure (μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ) : Prop :=
  (∀ p, 0 ≤ μ p) ∧
  ∀ (p q : {p : H →L[ℂ] H // IsStarProjection p}) (hpq : p.1 * q.1 = 0),
    μ ⟨p.1 + q.1, p.2.add q.2 hpq⟩ = μ p + μ q

/-- Definitional unfolding of `VonNeumannAlgebra.IsFiniteProjMeasure`. -/
theorem isFiniteProjMeasure_def (μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ) :
    IsFiniteProjMeasure μ =
      ((∀ p, 0 ≤ μ p) ∧
        ∀ (p q : {p : H →L[ℂ] H // IsStarProjection p}) (hpq : p.1 * q.1 = 0),
          μ ⟨p.1 + q.1, p.2.add q.2 hpq⟩ = μ p + μ q) := rfl

@[simp, grind =]
theorem isFiniteProjMeasure_iff (μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ) :
    IsFiniteProjMeasure μ ↔
      (∀ p, 0 ≤ μ p) ∧
      ∀ (p q : {p : H →L[ℂ] H // IsStarProjection p}) (hpq : p.1 * q.1 = 0),
        μ ⟨p.1 + q.1, p.2.add q.2 hpq⟩ = μ p + μ q := Iff.rfl

/-- Every value of a finite projection measure is nonnegative. -/
theorem IsFiniteProjMeasure.nonneg {μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ}
    (hμ : IsFiniteProjMeasure μ) (p : {p : H →L[ℂ] H // IsStarProjection p}) :
    0 ≤ μ p := hμ.1 p

/-- A finite projection measure is additive on orthogonal projections. -/
theorem IsFiniteProjMeasure.map_add {μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ}
    (hμ : IsFiniteProjMeasure μ) {p q : {p : H →L[ℂ] H // IsStarProjection p}}
    (hpq : p.1 * q.1 = 0) :
    μ ⟨p.1 + q.1, p.2.add q.2 hpq⟩ = μ p + μ q := hμ.2 p q hpq

/-- A finite projection measure vanishes on the zero projection. -/
theorem IsFiniteProjMeasure.map_zero {μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ}
    (hμ : IsFiniteProjMeasure μ) :
    μ ⟨0, IsStarProjection.zero _⟩ = 0 := by
  have h := hμ.map_add (p := ⟨0, IsStarProjection.zero _⟩)
    (q := ⟨0, IsStarProjection.zero _⟩) (mul_zero 0)
  have hz : (⟨(0 : H →L[ℂ] H) + 0,
      (IsStarProjection.zero _).add (IsStarProjection.zero _) (mul_zero 0)⟩ :
      {p : H →L[ℂ] H // IsStarProjection p}) = ⟨0, IsStarProjection.zero _⟩ := by
    ext x; simp
  rw [hz] at h; linarith

/-- Complementarity identity `μ (1 - p) = μ 1 - μ p` for a finite projection measure. -/
theorem IsFiniteProjMeasure.map_one_sub {μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ}
    (hμ : IsFiniteProjMeasure μ) (p : {p : H →L[ℂ] H // IsStarProjection p}) :
    μ ⟨1 - p.1, p.2.one_sub⟩ = μ ⟨1, IsStarProjection.one _⟩ - μ p := by
  have h := hμ.map_add (p := p) (q := ⟨1 - p.1, p.2.one_sub⟩) p.2.mul_one_sub_self
  have h1 : (⟨p.1 + (1 - p.1), p.2.add p.2.one_sub p.2.mul_one_sub_self⟩ :
      {p : H →L[ℂ] H // IsStarProjection p}) = ⟨1, IsStarProjection.one _⟩ := by
    apply Subtype.ext; exact add_sub_cancel p.1 1
  rw [h1] at h; linarith

/-- Monotonicity bound `μ p ≤ μ 1` for every projection `p`. -/
theorem IsFiniteProjMeasure.le_map_one {μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ}
    (hμ : IsFiniteProjMeasure μ) (p : {p : H →L[ℂ] H // IsStarProjection p}) :
    μ p ≤ μ ⟨1, IsStarProjection.one _⟩ := by
  have hsub := hμ.nonneg ⟨1 - p.1, p.2.one_sub⟩
  rw [hμ.map_one_sub p] at hsub; linarith

/-- Scaling a finite projection measure by a nonnegative real scalar. -/
theorem IsFiniteProjMeasure.smul {μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ}
    (hμ : IsFiniteProjMeasure μ) {c : ℝ} (hc : 0 ≤ c) :
    IsFiniteProjMeasure (fun p ↦ c * μ p) :=
  ⟨fun p ↦ mul_nonneg hc (hμ.nonneg p),
    fun p q hpq ↦ by dsimp only; rw [hμ.map_add hpq, mul_add]⟩

/-- A real-valued function `μ` on the $*$-projections of `H →L[ℂ] H` is a **projection probability
measure** if it is nonnegative, normalized by `μ 1 = 1`, and additive on orthogonal projections. -/
@[expose] def IsProjMeasure (μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ) : Prop :=
  (∀ p, 0 ≤ μ p) ∧
  μ ⟨1, IsStarProjection.one _⟩ = 1 ∧
  ∀ (p q : {p : H →L[ℂ] H // IsStarProjection p}) (hpq : p.1 * q.1 = 0),
    μ ⟨p.1 + q.1, p.2.add q.2 hpq⟩ = μ p + μ q

/-- Definitional unfolding of `VonNeumannAlgebra.IsProjMeasure`. -/
theorem isProjMeasure_def (μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ) :
    IsProjMeasure μ =
      ((∀ p, 0 ≤ μ p) ∧
        μ ⟨1, IsStarProjection.one _⟩ = 1 ∧
        ∀ (p q : {p : H →L[ℂ] H // IsStarProjection p}) (hpq : p.1 * q.1 = 0),
          μ ⟨p.1 + q.1, p.2.add q.2 hpq⟩ = μ p + μ q) := rfl

@[simp, grind =]
theorem isProjMeasure_iff (μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ) :
    IsProjMeasure μ ↔
      (∀ p, 0 ≤ μ p) ∧
      μ ⟨1, IsStarProjection.one _⟩ = 1 ∧
      ∀ (p q : {p : H →L[ℂ] H // IsStarProjection p}) (hpq : p.1 * q.1 = 0),
        μ ⟨p.1 + q.1, p.2.add q.2 hpq⟩ = μ p + μ q := Iff.rfl

/-- Every projection probability measure is a finite projection measure. -/
theorem IsProjMeasure.isFiniteProjMeasure {μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ}
    (hμ : IsProjMeasure μ) : IsFiniteProjMeasure μ :=
  ⟨hμ.1, hμ.2.2⟩

/-- Every value of a projection probability measure is nonnegative. -/
theorem IsProjMeasure.nonneg {μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ}
    (hμ : IsProjMeasure μ) (p : {p : H →L[ℂ] H // IsStarProjection p}) : 0 ≤ μ p :=
  hμ.1 p

/-- Normalization `μ 1 = 1` for a projection probability measure. -/
theorem IsProjMeasure.map_one {μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ}
    (hμ : IsProjMeasure μ) : μ ⟨1, IsStarProjection.one _⟩ = 1 :=
  hμ.2.1

/-- Orthogonal additivity of a projection probability measure. -/
theorem IsProjMeasure.map_add {μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ}
    (hμ : IsProjMeasure μ) {p q : {p : H →L[ℂ] H // IsStarProjection p}}
    (hpq : p.1 * q.1 = 0) :
    μ ⟨p.1 + q.1, p.2.add q.2 hpq⟩ = μ p + μ q :=
  hμ.2.2 p q hpq

/-- A projection probability measure vanishes on `0`. -/
theorem IsProjMeasure.map_zero {μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ}
    (hμ : IsProjMeasure μ) : μ ⟨0, IsStarProjection.zero _⟩ = 0 :=
  hμ.isFiniteProjMeasure.map_zero

/-- Complementarity identity `μ (1 - p) = 1 - μ p` for a projection probability measure. -/
theorem IsProjMeasure.map_one_sub {μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ}
    (hμ : IsProjMeasure μ) (p : {p : H →L[ℂ] H // IsStarProjection p}) :
    μ ⟨1 - p.1, p.2.one_sub⟩ = 1 - μ p := by
  rw [hμ.isFiniteProjMeasure.map_one_sub, hμ.map_one]

/-- Every value of a projection probability measure is at most `1`. -/
theorem IsProjMeasure.le_one {μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ}
    (hμ : IsProjMeasure μ) (p : {p : H →L[ℂ] H // IsStarProjection p}) :
    μ p ≤ 1 := by
  simpa [hμ.map_one] using hμ.isFiniteProjMeasure.le_map_one p

/-- Normalizing a finite projection measure with `0 < μ 1` yields a projection probability
measure. -/
theorem IsFiniteProjMeasure.normalize {μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ}
    (hμ : IsFiniteProjMeasure μ) (hpos : 0 < μ ⟨1, IsStarProjection.one _⟩) :
    IsProjMeasure (fun p ↦ (μ ⟨1, IsStarProjection.one _⟩)⁻¹ * μ p) := by
  have hsc := hμ.smul (inv_nonneg.mpr hpos.le)
  exact ⟨hsc.1, inv_mul_cancel₀ hpos.ne', hsc.2⟩

end ProjMeasures

section FiniteDimensionalSpanAndTrace

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

private lemma mem_span_starProjection_matrix (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) :
    M ∈ Submodule.span ℂ {P : Matrix (Fin n) (Fin n) ℂ | IsStarProjection P} := by
  have hM : M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : ℂ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a
      (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi])
      (fun ha ↦ (ha (Finset.mem_univ a)).elim)]
    rw [Finset.sum_eq_single b
      (fun j _ hj ↦ by simp [hj])
      (fun hb ↦ (hb (Finset.mem_univ b)).elim)]
    simp
  have he : IsMatrixUnitSystem (fun i j : Fin n ↦ Matrix.single i j (1 : ℂ)) := by
    refine ⟨fun i j ↦ ?_, fun i j k l ↦ ?_, ?_⟩
    · ext a b
      change star (Matrix.single i j (1 : ℂ) b a) = Matrix.single j i (1 : ℂ) a b
      simp [Matrix.single_apply, and_comm]
    · by_cases hjk : j = k
      · subst hjk; simp [Matrix.single_mul_single_same]
      · simp [Matrix.single_mul_single_of_ne, hjk]
    · ext a b
      simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
  rw [hM]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (he.mem_span_starProjection i j)

/-- The complex linear span of all `*`-projections in `H →L[ℂ] H` is the whole space `⊤` when `H`
is finite-dimensional. -/
theorem span_starProjection_eq_top :
    Submodule.span ℂ {p : H →L[ℂ] H | IsStarProjection p} = ⊤ := by
  rw [eq_top_iff]
  intro T _
  let b := stdOrthonormalBasis ℂ H
  let mEquiv := LinearMap.toMatrixOrthonormal b
  let e : Matrix (Fin (Module.finrank ℂ H)) (Fin (Module.finrank ℂ H)) ℂ ≃⋆ₐ[ℂ]
      (H →L[ℂ] H) :=
    { toFun := fun M ↦ (mEquiv.symm M).toContinuousLinearMap
      invFun := fun S ↦ mEquiv (S : H →ₗ[ℂ] H)
      left_inv := fun M ↦ mEquiv.apply_symm_apply M
      right_inv := fun S ↦ ContinuousLinearMap.coe_inj.mp (mEquiv.symm_apply_apply _)
      map_mul' := fun M N ↦ ContinuousLinearMap.coe_inj.mp (map_mul mEquiv.symm M N)
      map_add' := fun M N ↦ ContinuousLinearMap.coe_inj.mp (map_add mEquiv.symm M N)
      map_smul' := fun c M ↦ ContinuousLinearMap.coe_inj.mp (map_smul mEquiv.symm c M)
      map_star' := fun M ↦ by
        apply ContinuousLinearMap.ext
        intro x
        apply ext_inner_left ℂ
        intro y
        have h1 : ⟪y, (LinearMap.toContinuousLinearMap (mEquiv.symm (star M))) x⟫_ℂ =
            ⟪y, LinearMap.adjoint (mEquiv.symm M) x⟫_ℂ := by
          change ⟪y, (mEquiv.symm (star M)) x⟫_ℂ = _
          rw [map_star mEquiv.symm M, LinearMap.star_eq_adjoint]
        have h2 : ⟪y, (star ((mEquiv.symm M).toContinuousLinearMap)) x⟫_ℂ =
            ⟪(mEquiv.symm M) y, x⟫_ℂ := by
          change ⟪y, ContinuousLinearMap.adjoint ((mEquiv.symm M).toContinuousLinearMap) x⟫_ℂ = _
          exact ContinuousLinearMap.adjoint_inner_right _ _ _
        rw [h1, LinearMap.adjoint_inner_right, h2] }
  let eL : Matrix (Fin (Module.finrank ℂ H)) (Fin (Module.finrank ℂ H)) ℂ →ₗ[ℂ]
      (H →L[ℂ] H) :=
    { toFun := e
      map_add' := map_add e
      map_smul' := map_smul e }
  have hmem := mem_span_starProjection_matrix (Module.finrank ℂ H) (e.symm T)
  have him : eL (e.symm T) ∈
      (Submodule.span ℂ {P : Matrix (Fin (Module.finrank ℂ H)) (Fin (Module.finrank ℂ H)) ℂ |
        IsStarProjection P}).map eL :=
    Submodule.mem_map_of_mem hmem
  change e (e.symm T) ∈ _ at him
  rw [e.apply_symm_apply, Submodule.map_span] at him
  refine Submodule.span_mono ?_ him
  rintro _ ⟨P, hP, rfl⟩
  exact hP.map e

/-- Unconditional trace uniqueness on finite-dimensional `H`: if
`LinearMap.trace ℂ H ((T : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H)) = 0` for every $*$-projection `p`,
then `T = 0`. -/
theorem trace_comp_eq_zero_of_forall_proj {T : H →L[ℂ] H}
    (hT : ∀ p : {p : H →L[ℂ] H // IsStarProjection p},
      LinearMap.trace ℂ H ((T : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H)) = 0) :
    T = 0 := by
  let L : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
    { toFun := fun A ↦ LinearMap.trace ℂ H ((T : H →ₗ[ℂ] H) ∘ₗ (A : H →ₗ[ℂ] H))
      map_add' := fun A B ↦ by
        change LinearMap.trace ℂ H ((T : H →ₗ[ℂ] H) ∘ₗ ((A : H →ₗ[ℂ] H) + B)) = _
        rw [LinearMap.comp_add, map_add]
      map_smul' := fun c A ↦ by
        change LinearMap.trace ℂ H ((T : H →ₗ[ℂ] H) ∘ₗ (c • (A : H →ₗ[ℂ] H))) = _
        rw [LinearMap.comp_smul, map_smul]; rfl }
  have hLzero : ∀ A : H →L[ℂ] H, L A = 0 := fun A ↦ by
    have hmem : A ∈ Submodule.span ℂ {p : H →L[ℂ] H | IsStarProjection p} := by
      rw [span_starProjection_eq_top]; trivial
    exact Submodule.span_induction (fun p hp ↦ hT ⟨p, hp⟩) (map_zero L)
      (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [map_smul, hx, smul_zero]) hmem
  ext x
  apply ext_inner_left ℂ
  intro y
  have hxy : LinearMap.trace ℂ H ((T : H →ₗ[ℂ] H) ∘ₗ
      ((InnerProductSpace.rankOne ℂ x y : H →L[ℂ] H) : H →ₗ[ℂ] H)) = 0 :=
    hLzero (InnerProductSpace.rankOne ℂ x y)
  rw [← Module.End.mul_eq_comp, InnerProductSpace.trace_mul_rankOne] at hxy
  simp [hxy]

omit [CompleteSpace H] in
/-- Trace against a positive operator is nonnegative and real (`0 ≤ trace (ρ ∘ₗ a)` in
`ComplexOrder`) whenever both `ρ` and `a` are positive. -/
theorem trace_comp_nonneg_of_isPositive {ρ a : H →L[ℂ] H} (hρ : ρ.IsPositive) (ha : a.IsPositive) :
    0 ≤ LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) ∘ₗ (a : H →ₗ[ℂ] H)) := by
  obtain ⟨m, u, rfl⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp hρ
  have hcomp : ((∑ i : Fin m, InnerProductSpace.rankOne ℂ (u i) (u i) : H →L[ℂ] H) : H →ₗ[ℂ] H) ∘ₗ
        (a : H →ₗ[ℂ] H) =
      ∑ i : Fin m, ((InnerProductSpace.rankOne ℂ (u i) (u i) : H →L[ℂ] H) : H →ₗ[ℂ] H) ∘ₗ
        (a : H →ₗ[ℂ] H) := by
    ext x; simp [LinearMap.sum_apply]
  rw [hcomp, map_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have htr : LinearMap.trace ℂ H
      (((InnerProductSpace.rankOne ℂ (u i) (u i) : H →L[ℂ] H) : H →ₗ[ℂ] H) ∘ₗ
        (a : H →ₗ[ℂ] H)) =
      ⟪u i, a (u i)⟫_ℂ := InnerProductSpace.trace_rankOne_mul (u i) (u i) a
  rw [htr]
  exact ha.inner_nonneg_right (u i)

/-- Every positive operator `ρ : H →L[ℂ] H` defines a finite projection measure
`p ↦ (trace (ρ ∘ₗ p)).re` via the Born trace formula. -/
theorem IsFiniteProjMeasure.of_positiveOperator {ρ : H →L[ℂ] H} (hρ : ρ.IsPositive) :
    IsFiniteProjMeasure (fun p : {p : H →L[ℂ] H // IsStarProjection p} ↦
      (LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H))).re) ∧
    ∀ p : {p : H →L[ℂ] H // IsStarProjection p},
      ((LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H))).re : ℂ) =
        LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H)) := by
  have hreal : ∀ p : {p : H →L[ℂ] H // IsStarProjection p},
      0 ≤ LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H)) :=
    fun p ↦ trace_comp_nonneg_of_isPositive hρ (.of_isStarProjection p.2)
  refine ⟨⟨fun p ↦ (Complex.nonneg_iff.mp (hreal p)).1, fun p q hpq ↦ ?_⟩, fun p ↦ ?_⟩
  · have hcomp : ((ρ : H →ₗ[ℂ] H) ∘ₗ ((p.1 + q.1 : H →L[ℂ] H) : H →ₗ[ℂ] H)) =
        ((ρ : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H)) + ((ρ : H →ₗ[ℂ] H) ∘ₗ (q.1 : H →ₗ[ℂ] H)) := by
      ext x; simp
    change (LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) ∘ₗ ((p.1 + q.1 : H →L[ℂ] H) : H →ₗ[ℂ] H))).re =
      (LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H))).re +
      (LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) ∘ₗ (q.1 : H →ₗ[ℂ] H))).re
    rw [hcomp, _root_.map_add, Complex.add_re]
  · have him := (Complex.nonneg_iff.mp (hreal p)).2
    apply Complex.ext <;> simp [him]

/-- Every positive unit-trace operator `ρ : H →L[ℂ] H` defines a projection probability measure
`p ↦ (trace (ρ ∘ₗ p)).re` via the Born rule. -/
theorem IsProjMeasure.of_densityOperator {ρ : H →L[ℂ] H} (hρ : ρ.IsPositive)
    (htr : LinearMap.trace ℂ H (ρ : H →ₗ[ℂ] H) = 1) :
    IsProjMeasure (fun p : {p : H →L[ℂ] H // IsStarProjection p} ↦
      (LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H))).re) := by
  have hfin := (IsFiniteProjMeasure.of_positiveOperator hρ).1
  refine ⟨hfin.1, ?_, hfin.2⟩
  have h1 : ((ρ : H →ₗ[ℂ] H) ∘ₗ ((1 : H →L[ℂ] H) : H →ₗ[ℂ] H)) = (ρ : H →ₗ[ℂ] H) := by
    ext x; simp
  change (LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) ∘ₗ ((1 : H →L[ℂ] H) : H →ₗ[ℂ] H))).re = 1
  rw [h1, htr, Complex.one_re]

end FiniteDimensionalSpanAndTrace

section GleasonTheorem

/-- **Gleason's Theorem** (A. M. Gleason, 1957, *Measures on the closed subspaces of a Hilbert
space*, *J. Math. Mech.* 6, 885–893): for every finite-dimensional complex Hilbert space `H` with
`3 ≤ Module.finrank ℂ H`, every projection probability measure `μ` on the $*$-projections of
`H →L[ℂ] H` is represented by a unique positive trace-one operator `ρ : H →L[ℂ] H` via the Born
rule `μ p = tr(ρ p)`.

Requires `3 ≤ Module.finrank ℂ H` (falsified in dimension `2`; see
`exists_isProjMeasure_not_trace_fin_two`) and nonnegativity `0 ≤ μ p` (falsified by discontinuous
`ℚ`-linear functionals; see `exists_orthAdditive_not_trace_fin_three`). -/
theorem gleason_theorem
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H]
    (hdim : 3 ≤ Module.finrank ℂ H)
    {μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ}
    (hμ : IsProjMeasure μ) :
    ∃! ρ : H →L[ℂ] H,
      ρ.IsPositive ∧
        LinearMap.trace ℂ H (ρ : H →ₗ[ℂ] H) = 1 ∧
        ∀ p : {p : H →L[ℂ] H // IsStarProjection p},
          (μ p : ℂ) = LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H)) := by
  let F : H → ℝ := projMeasureQuad μ
  have hF_nonneg : ∀ x : H, 0 ≤ F x := fun x ↦ projMeasureQuad_nonneg hμ.nonneg x
  have hF_scale : ∀ (c : ℂ) (x : H), F (c • x) = ‖c‖ ^ 2 * F x :=
    fun c x ↦ projMeasureQuad_smul μ c x
  have hF_real_para : ∀ x y : H, (⟪x, y⟫_ℂ).im = 0 →
      F (x + y) + F (x - y) = 2 * F x + 2 * F y := by
    intro x y hxy
    obtain ⟨e, he, a₀, a₁, b₀, b₁, hx, hy⟩ :=
      exists_orthonormal_triple_containing_real_pair hdim hxy
    let embed : EuclideanSpace ℝ (Fin 3) → H := fun v ↦ ∑ i : Fin 3, (v i : ℂ) • e i
    have hembed_add : ∀ v w : EuclideanSpace ℝ (Fin 3),
        embed (v + w) = embed v + embed w := fun v w ↦ by
      simp [embed, add_smul, Finset.sum_add_distrib]
    have hembed_sub : ∀ v w : EuclideanSpace ℝ (Fin 3),
        embed (v - w) = embed v - embed w := fun v w ↦ by
      simp [embed, sub_smul, Finset.sum_sub_distrib]
    have hembed_smul : ∀ (r : ℝ) (v : EuclideanSpace ℝ (Fin 3)),
        embed (r • v) = (r : ℂ) • embed v := fun r v ↦ by
      simp [embed, Finset.smul_sum, smul_smul]
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun u ↦ F (embed u.1)
    let W : ℝ := F (e 0) + F (e 1) + F (e 2)
    have hf_frame : IsRealFrameFunction f W := by
      have htri := projMeasureQuad_sum_orthonormal_triple
        hμ.nonneg (fun p q hpq ↦ hμ.map_add hpq) he
      exact ⟨htri.1, htri.2.1, htri.2.2⟩
    have hf_cont : Continuous f := hf_frame.continuous
    let fC : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ℝ) := ⟨f, hf_cont⟩
    obtain ⟨T, hT_symm, hT_eq⟩ := exists_symmCLM_of_continuous_frameFunction (f := fC) hf_frame.2.2
    have hF_embed : ∀ v : EuclideanSpace ℝ (Fin 3), F (embed v) = ⟪v, T v⟫_ℝ := by
      intro v
      by_cases hv : v = 0
      · subst hv
        have he0 : embed 0 = 0 := by simp [embed]
        rw [he0, show F 0 = 0 from projMeasureQuad_zero μ, map_zero, inner_zero_left]
      · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
        let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
          ⟨‖v‖⁻¹ • v, by simp [norm_smul, hnv]⟩
        have hv_eq : v = ‖v‖ • u.1 := by
          simp [u, smul_smul, hnv]
        calc F (embed v)
            = F ((‖v‖ : ℂ) • embed u.1) := by
                conv_lhs => rw [hv_eq]
                rw [hembed_smul]
          _ = ‖(‖v‖ : ℂ)‖ ^ 2 * F (embed u.1) := hF_scale (‖v‖ : ℂ) (embed u.1)
          _ = ‖v‖ ^ 2 * ⟪u.1, T u.1⟫_ℝ := by
              rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v),
                show F (embed u.1) = fC u from rfl, hT_eq u]
          _ = ⟪‖v‖ • u.1, T (‖v‖ • u.1)⟫_ℝ := by
              conv_rhs => rw [map_smul, real_inner_smul_left, real_inner_smul_right]
              ring
          _ = ⟪v, T v⟫_ℝ := by rw [← hv_eq]
    let vx : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a₀, a₁, 0]
    let vy : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![b₀, b₁, 0]
    have hvx : embed vx = x := by
      simp [embed, vx, Fin.sum_univ_three, hx]
    have hvy : embed vy = y := by
      simp [embed, vy, Fin.sum_univ_three, hy]
    rw [← hvx, ← hvy, ← hembed_add, ← hembed_sub,
      hF_embed (vx + vy), hF_embed (vx - vy), hF_embed vx, hF_embed vy]
    have hsym : ⟪vy, T vx⟫_ℝ = ⟪vx, T vy⟫_ℝ :=
      (hT_symm vy vx).symm.trans (real_inner_comm vx (T vy))
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    linarith
  have hF_para : ∀ x y : H, F (x + y) + F (x - y) = 2 * F x + 2 * F y :=
    parallelogram_of_real_inner_parallelogram hF_nonneg hF_scale hF_real_para
  obtain ⟨ρ, hρ_pos, hρ_quad⟩ := exists_isPositive_of_parallelogram hF_nonneg hF_scale hF_para
  have hρ_proj : ∀ p : {p : H →L[ℂ] H // IsStarProjection p},
      (μ p : ℂ) = LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H)) :=
    trace_comp_eq_of_projMeasureQuad_eq_inner (fun p q hpq ↦ hμ.map_add hpq) hρ_quad
  have hρ_tr : LinearMap.trace ℂ H (ρ : H →ₗ[ℂ] H) = 1 := by
    have h1 := hρ_proj ⟨1, IsStarProjection.one _⟩
    have hcomp : ((ρ : H →ₗ[ℂ] H) ∘ₗ ((1 : H →L[ℂ] H) : H →ₗ[ℂ] H)) = (ρ : H →ₗ[ℂ] H) := by
      ext z; simp
    rw [hμ.map_one, Complex.ofReal_one, hcomp] at h1
    exact h1.symm
  refine ⟨ρ, ⟨hρ_pos, hρ_tr, hρ_proj⟩, fun σ ⟨_, _, hσ_proj⟩ ↦ ?_⟩
  have hdiff : σ - ρ = 0 := by
    apply trace_comp_eq_zero_of_forall_proj
    intro p
    have hcomp : (((σ - ρ : H →L[ℂ] H) : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H)) =
        ((σ : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H)) - ((ρ : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H)) := by
      ext z; simp
    rw [hcomp, map_sub, ← hσ_proj p, ← hρ_proj p, sub_self]
  exact sub_eq_zero.mp hdiff

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

/-- Unnormalized finite version of Gleason's theorem: every finite projection measure `μ` on a
complex Hilbert space of finite dimension `≥ 3` arises uniquely as `tr(ρ p)` for a positive
operator `ρ : H →L[ℂ] H`. -/
theorem existsUnique_densityOperator_of_isFiniteProjMeasure
    (hdim : 3 ≤ Module.finrank ℂ H)
    {μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ}
    (hμ : IsFiniteProjMeasure μ) :
    ∃! ρ : H →L[ℂ] H,
      ρ.IsPositive ∧
        ∀ p : {p : H →L[ℂ] H // IsStarProjection p},
          (μ p : ℂ) = LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H)) := by
  by_cases h1 : μ ⟨1, IsStarProjection.one _⟩ = 0
  · refine ⟨0, ⟨ContinuousLinearMap.isPositive_zero, fun p ↦ ?_⟩, fun ρ ⟨_, hρ⟩ ↦ ?_⟩
    · have hle := hμ.le_map_one p
      have hge := hμ.nonneg p
      have hp0 : μ p = 0 := le_antisymm (hle.trans_eq h1) hge
      simp [hp0]
    · apply trace_comp_eq_zero_of_forall_proj
      intro p
      have hle := hμ.le_map_one p
      have hge := hμ.nonneg p
      have hp0 : μ p = 0 := le_antisymm (hle.trans_eq h1) hge
      rw [← hρ p, hp0, Complex.ofReal_zero]
  · have hpos : 0 < μ ⟨1, IsStarProjection.one _⟩ :=
      lt_of_le_of_ne (hμ.nonneg ⟨1, IsStarProjection.one _⟩) (Ne.symm h1)
    let c : ℝ := μ ⟨1, IsStarProjection.one _⟩
    obtain ⟨ρ₀, ⟨hρ₀_pos, _, hρ₀_tr⟩, huniq⟩ :=
      gleason_theorem H hdim (hμ.normalize hpos)
    refine ⟨(c : ℂ) • ρ₀, ⟨hρ₀_pos.smul_of_nonneg (by exact_mod_cast hpos.le), fun p ↦ ?_⟩, ?_⟩
    · have hsmul : ((((c : ℂ) • ρ₀ : H →L[ℂ] H) : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H)) =
          (c : ℂ) • ((ρ₀ : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H)) := by
        ext x; simp
      rw [hsmul, map_smul, ← hρ₀_tr p, smul_eq_mul, ← Complex.ofReal_mul]
      congr 1
      dsimp [c]
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    · intro ρ ⟨hρ_pos, hρ_tr⟩
      have htr1 : LinearMap.trace ℂ H (((c⁻¹ : ℂ) • ρ : H →L[ℂ] H) : H →ₗ[ℂ] H) = 1 := by
        have hcomp : (((ρ : H →ₗ[ℂ] H) ∘ₗ ((1 : H →L[ℂ] H) : H →ₗ[ℂ] H))) = (ρ : H →ₗ[ℂ] H) := by
          ext x; simp
        have h1eq := hρ_tr ⟨1, IsStarProjection.one _⟩
        rw [hcomp] at h1eq
        have heq : ((((c⁻¹ : ℂ) • ρ : H →L[ℂ] H) : H →ₗ[ℂ] H)) =
            (c⁻¹ : ℂ) • (ρ : H →ₗ[ℂ] H) := by
          ext x; simp
        rw [heq, map_smul, ← h1eq, smul_eq_mul]
        have hinv : (c⁻¹ : ℂ) * (μ ⟨1, IsStarProjection.one _⟩ : ℂ) = 1 := by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
          exact_mod_cast inv_mul_cancel₀ hpos.ne'
        exact hinv
      have hprob := huniq ((c⁻¹ : ℂ) • ρ) ⟨hρ_pos.smul_of_nonneg
        (by exact_mod_cast (inv_nonneg.mpr hpos.le)), htr1, fun p ↦ ?_⟩
      · have hmul := congrArg ((c : ℂ) • ·) hprob
        rw [smul_smul] at hmul
        have hcc : (c : ℂ) * (c⁻¹ : ℂ) = 1 := by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
          exact_mod_cast mul_inv_cancel₀ hpos.ne'
        rwa [hcc, one_smul] at hmul
      · have heq : ((((c⁻¹ : ℂ) • ρ : H →L[ℂ] H) : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H)) =
            (c⁻¹ : ℂ) • ((ρ : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H)) := by
          ext x; simp
        rw [heq, map_smul, ← hρ_tr p, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]

/-- Positive-linear-functional form of Gleason's theorem: every projection probability measure on
a complex Hilbert space of finite dimension `≥ 3` extends uniquely to a unital positive complex
linear functional on `H →L[ℂ] H`. -/
theorem existsUnique_linearMap_of_isProjMeasure
    (hdim : 3 ≤ Module.finrank ℂ H)
    {μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ}
    (hμ : IsProjMeasure μ) :
    ∃! f : (H →L[ℂ] H) →ₗ[ℂ] ℂ,
      (∀ a : H →L[ℂ] H, a.IsPositive → 0 ≤ f a) ∧
        f 1 = 1 ∧
        ∀ p : {p : H →L[ℂ] H // IsStarProjection p}, f p.1 = (μ p : ℂ) := by
  obtain ⟨ρ, ⟨hρ_pos, hρ_tr, hρ_eq⟩, _⟩ := gleason_theorem H hdim hμ
  let f : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
    { toFun := fun a ↦ LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) ∘ₗ (a : H →ₗ[ℂ] H))
      map_add' := fun a b ↦ by
        change LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) ∘ₗ ((a : H →ₗ[ℂ] H) + b)) = _
        rw [LinearMap.comp_add, map_add]
      map_smul' := fun c a ↦ by
        change LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) ∘ₗ (c • (a : H →ₗ[ℂ] H))) = _
        rw [LinearMap.comp_smul, map_smul]; rfl }
  refine ⟨f, ⟨fun a ha ↦ trace_comp_nonneg_of_isPositive hρ_pos ha, ?_, fun p ↦ (hρ_eq p).symm⟩,
    fun g ⟨_, _, hg_eq⟩ ↦ ?_⟩
  · change LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) ∘ₗ ((1 : H →L[ℂ] H) : H →ₗ[ℂ] H)) = 1
    have h1 : ((ρ : H →ₗ[ℂ] H) ∘ₗ ((1 : H →L[ℂ] H) : H →ₗ[ℂ] H)) = (ρ : H →ₗ[ℂ] H) := by
      ext x; simp
    rw [h1, hρ_tr]
  · ext a
    have hmem : a ∈ Submodule.span ℂ {p : H →L[ℂ] H | IsStarProjection p} := by
      rw [span_starProjection_eq_top]; trivial
    exact Submodule.span_induction
      (fun p hp ↦ by
        change g p = f p
        rw [hg_eq ⟨p, hp⟩, hρ_eq ⟨p, hp⟩]; rfl)
      (by rw [map_zero, map_zero])
      (fun x y _ _ hx hy ↦ by simp only [map_add, hx, hy])
      (fun c x _ hx ↦ by simp only [map_smul, hx]) hmem

/-- Unnormalized positive-linear-functional form of Gleason's theorem: every finite projection
measure on a complex Hilbert space of finite dimension `≥ 3` extends uniquely to a positive
complex linear functional on `H →L[ℂ] H`. -/
theorem existsUnique_linearMap_of_isFiniteProjMeasure
    (hdim : 3 ≤ Module.finrank ℂ H)
    {μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ}
    (hμ : IsFiniteProjMeasure μ) :
    ∃! f : (H →L[ℂ] H) →ₗ[ℂ] ℂ,
      (∀ a : H →L[ℂ] H, a.IsPositive → 0 ≤ f a) ∧
        ∀ p : {p : H →L[ℂ] H // IsStarProjection p}, f p.1 = (μ p : ℂ) := by
  obtain ⟨ρ, ⟨hρ_pos, hρ_eq⟩, _⟩ :=
    existsUnique_densityOperator_of_isFiniteProjMeasure hdim hμ
  let f : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
    { toFun := fun a ↦ LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) ∘ₗ (a : H →ₗ[ℂ] H))
      map_add' := fun a b ↦ by
        change LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) ∘ₗ ((a : H →ₗ[ℂ] H) + b)) = _
        rw [LinearMap.comp_add, map_add]
      map_smul' := fun c a ↦ by
        change LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) ∘ₗ (c • (a : H →ₗ[ℂ] H))) = _
        rw [LinearMap.comp_smul, map_smul]; rfl }
  refine ⟨f, ⟨fun a ha ↦ trace_comp_nonneg_of_isPositive hρ_pos ha, fun p ↦ (hρ_eq p).symm⟩,
    fun g ⟨_, hg_eq⟩ ↦ ?_⟩
  ext a
  have hmem : a ∈ Submodule.span ℂ {p : H →L[ℂ] H | IsStarProjection p} := by
    rw [span_starProjection_eq_top]; trivial
  exact Submodule.span_induction
    (fun p hp ↦ by
      change g p = f p
      rw [hg_eq ⟨p, hp⟩, hρ_eq ⟨p, hp⟩]; rfl)
    (by rw [map_zero, map_zero])
    (fun x y _ _ hx hy ↦ by simp only [map_add, hx, hy])
    (fun c x _ hx ↦ by simp only [map_smul, hx]) hmem

end GleasonTheorem

section BaseCaseAndSharpness

private lemma eq_zero_or_one_of_isStarProjection_of_finrank_eq_one
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] (hdim : Module.finrank ℂ H = 1)
    {p : H →L[ℂ] H} (hp : IsStarProjection p) : p = 0 ∨ p = 1 := by
  have hpos : 0 < Module.finrank ℂ H := by omega
  have hnt : Nontrivial H := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hspan : Submodule.span ℂ {v} = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      ((finrank_span_singleton hv).trans hdim.symm)
  have hmem : p v ∈ Submodule.span ℂ {v} := hspan ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hpv : p v = c • v := hc.symm
  have hidem : p (p v) = p v := by
    change (p * p) v = p v; rw [hp.isIdempotentElem.eq]
  rw [hpv, map_smul, hpv, smul_smul] at hidem
  have hc2 : (c * c - c) • v = 0 := by rw [sub_smul, hidem, sub_self]
  have hc01 : c = 0 ∨ c = 1 := by
    have hmul : c * c - c = 0 := (smul_eq_zero.mp hc2).resolve_right hv
    have hfac : c * (c - 1) = 0 := by linear_combination hmul
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases hc01 with rfl | rfl
  · left
    ext x
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : x ∈ _)
    simp [hpv]
  · right
    ext x
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : x ∈ _)
    simp [hpv]

/-- **One-dimensional base case** (under standard Lean axioms): when `Module.finrank ℂ H = 1`, the
only `*`-projections are `0` and `1`, so every projection probability measure is uniquely
represented by the identity operator `1 : H →L[ℂ] H`. -/
theorem existsUnique_densityOperator_of_finrank_eq_one
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [FiniteDimensional ℂ H] (hdim : Module.finrank ℂ H = 1)
    {μ : {p : H →L[ℂ] H // IsStarProjection p} → ℝ} (hμ : IsProjMeasure μ) :
    ∃! ρ : H →L[ℂ] H,
      ρ.IsPositive ∧
        LinearMap.trace ℂ H (ρ : H →ₗ[ℂ] H) = 1 ∧
        ∀ p : {p : H →L[ℂ] H // IsStarProjection p},
          (μ p : ℂ) = LinearMap.trace ℂ H ((ρ : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H)) := by
  have htr1 : LinearMap.trace ℂ H ((1 : H →L[ℂ] H) : H →ₗ[ℂ] H) = 1 := by
    change LinearMap.trace ℂ H (LinearMap.id : H →ₗ[ℂ] H) = 1
    rw [LinearMap.trace_id, hdim, Nat.cast_one]
  refine ⟨1, ⟨ContinuousLinearMap.isPositive_one, htr1, fun p ↦ ?_⟩, fun ρ ⟨_, _, hρ_eq⟩ ↦ ?_⟩
  · rcases eq_zero_or_one_of_isStarProjection_of_finrank_eq_one hdim p.2 with hp0 | hp1
    · have hp_eq : p = ⟨0, IsStarProjection.zero _⟩ := Subtype.ext hp0
      rw [hp_eq, hμ.map_zero]
      simp
    · have hp_eq : p = ⟨1, IsStarProjection.one _⟩ := Subtype.ext hp1
      rw [hp_eq, hμ.map_one]
      have hid : ((1 : H →L[ℂ] H) : H →ₗ[ℂ] H) ∘ₗ ((1 : H →L[ℂ] H) : H →ₗ[ℂ] H) =
          (LinearMap.id : H →ₗ[ℂ] H) := by ext x; simp
      change (1 : ℂ) = LinearMap.trace ℂ H (((1 : H →L[ℂ] H) : H →ₗ[ℂ] H) ∘ₗ
        ((1 : H →L[ℂ] H) : H →ₗ[ℂ] H))
      rw [hid, LinearMap.trace_id, hdim, Nat.cast_one]
  · rw [← sub_eq_zero]
    apply trace_comp_eq_zero_of_forall_proj
    intro p
    have hsub : ((ρ - 1 : H →L[ℂ] H) : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H) =
        ((ρ : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H)) -
          (((1 : H →L[ℂ] H) : H →ₗ[ℂ] H) ∘ₗ (p.1 : H →ₗ[ℂ] H)) := by
      ext x; simp
    rw [hsub, map_sub, ← hρ_eq p]
    rcases eq_zero_or_one_of_isStarProjection_of_finrank_eq_one hdim p.2 with hp0 | hp1
    · have hp_eq : p = ⟨0, IsStarProjection.zero _⟩ := Subtype.ext hp0
      rw [hp_eq, hμ.map_zero]; simp
    · have hp_eq : p = ⟨1, IsStarProjection.one _⟩ := Subtype.ext hp1
      rw [hp_eq, hμ.map_one]
      have hid : ((1 : H →L[ℂ] H) : H →ₗ[ℂ] H) ∘ₗ ((1 : H →L[ℂ] H) : H →ₗ[ℂ] H) =
          (LinearMap.id : H →ₗ[ℂ] H) := by ext x; simp
      change (1 : ℂ) - LinearMap.trace ℂ H (((1 : H →L[ℂ] H) : H →ₗ[ℂ] H) ∘ₗ
        ((1 : H →L[ℂ] H) : H →ₗ[ℂ] H)) = 0
      rw [hid, LinearMap.trace_id, hdim, Nat.cast_one, sub_self]

/-- **Joint non-vacuity witness** (under standard Lean axioms): the hypotheses and conclusion of
`gleason_theorem` hold simultaneously for the maximally mixed state `ρ = (3⁻¹ : ℂ) • 1` on
`EuclideanSpace ℂ (Fin 3)`. -/
theorem existsUnique_densityOperator_maximallyMixed_fin_three :
    ∃ (μ : {p : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) //
        IsStarProjection p} → ℝ),
      3 ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin 3)) ∧
      IsProjMeasure μ ∧
      ∃! ρ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3),
        ρ.IsPositive ∧
          LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 3)) (ρ :
            EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) = 1 ∧
          ∀ p : {p : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) //
              IsStarProjection p},
            (μ p : ℂ) = LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 3))
              ((ρ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) ∘ₗ
                (p.1 : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))) := by
  let ρ₀ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    ((3⁻¹ : ℝ) : ℂ) • (1 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))
  have hρ₀_pos : ρ₀.IsPositive :=
    ContinuousLinearMap.isPositive_one.smul_of_nonneg (Complex.zero_le_real.mpr (by norm_num))
  have hρ₀_tr : LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 3))
      (ρ₀ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) = 1 := by
    have hid : (ρ₀ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) =
        ((3⁻¹ : ℝ) : ℂ) • (LinearMap.id :
          EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) := by
      ext x; simp [ρ₀]
    rw [hid, map_smul, LinearMap.trace_id, finrank_euclideanSpace_fin]
    norm_num
  let μ : {p : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) //
      IsStarProjection p} → ℝ := fun p ↦
    (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 3))
      ((ρ₀ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) ∘ₗ
        (p.1 : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)))).re
  have hμ : IsProjMeasure μ := IsProjMeasure.of_densityOperator hρ₀_pos hρ₀_tr
  have hreal := (IsFiniteProjMeasure.of_positiveOperator hρ₀_pos).2
  refine ⟨μ, by rw [finrank_euclideanSpace_fin], hμ, ρ₀,
    ⟨hρ₀_pos, hρ₀_tr, fun p ↦ hreal p⟩, fun ρ ⟨_, _, hρ_eq⟩ ↦ ?_⟩
  rw [← sub_eq_zero]
  apply trace_comp_eq_zero_of_forall_proj
  intro p
  have hsub : ((ρ - ρ₀ : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) :
        EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) ∘ₗ
        (p.1 : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) =
      ((ρ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) ∘ₗ
        (p.1 : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))) -
        ((ρ₀ : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) ∘ₗ
          (p.1 : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))) := by
    ext x; simp
  rw [hsub, map_sub, ← hρ_eq p, ← hreal p, sub_self]

private lemma isStarProjection_rankOne_unit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {v : H} (hv : ‖v‖ = 1) :
    IsStarProjection (InnerProductSpace.rankOne ℂ v v) := by
  refine ⟨?_, (InnerProductSpace.isSymmetric_rankOne_self v).isSelfAdjoint⟩
  change InnerProductSpace.rankOne ℂ v v * InnerProductSpace.rankOne ℂ v v =
    InnerProductSpace.rankOne ℂ v v
  ext x
  have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; norm_num
  change InnerProductSpace.rankOne ℂ v v (InnerProductSpace.rankOne ℂ v v x) =
    InnerProductSpace.rankOne ℂ v v x
  rw [InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply, inner_smul_right, hvv,
    mul_one]

/-- **Dimension sharpness (`dim = 2`)**: on `EuclideanSpace ℂ (Fin 2)` (so `finrank = 2 < 3`),
there exists a genuine projection probability measure `μ` that is not given by `tr(T p)` for any
operator `T : H →L[ℂ] H`. -/
theorem exists_isProjMeasure_not_trace_fin_two :
    ∃ (μ : {p : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) //
        IsStarProjection p} → ℝ),
      IsProjMeasure μ ∧
      ¬ ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
          ∀ p : {p : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) //
              IsStarProjection p},
            (μ p : ℂ) = LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2))
              ((T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) ∘ₗ
                (p.1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))) := by
  classical
  let H2 := EuclideanSpace ℂ (Fin 2)
  let e0 : H2 := EuclideanSpace.single 0 (1 : ℂ)
  let e1 : H2 := EuclideanSpace.single 1 (1 : ℂ)
  have he0_norm : ‖e0‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0
  have he1_norm : ‖e1‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 1
  have he01 : ⟪e0, e1⟫_ℂ = 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2 (by decide : (0 : Fin 2) ≠ 1)
  have he10 : ⟪e1, e0⟫_ℂ = 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).2 (by decide : (1 : Fin 2) ≠ 0)
  have h00 : ⟪e0, e0⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he0_norm]; norm_num
  have h11 : ⟪e1, e1⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he1_norm]; norm_num
  let c2 : ℝ := 1 / 2
  let c3 : ℝ := Real.sqrt 3 / 2
  let v0 : H2 := (c2 : ℂ) • e0 + (c3 : ℂ) • e1
  have hv0_norm : ‖v0‖ = 1 := by
    have hv0_sq : ‖v0‖ ^ 2 = (1 : ℝ) := by
      have hre : ⟪v0, v0⟫_ℂ = 1 := by
        simp only [v0, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          h00, h11, he01, he10, mul_zero, add_zero, zero_add, Complex.conj_ofReal]
        have hc2sq : (c2 : ℂ) * (c2 : ℂ) = (1 / 4 : ℂ) := by dsimp [c2]; norm_num
        have hc3sq : (c3 : ℂ) * (c3 : ℂ) = (3 / 4 : ℂ) := by
          rw [← Complex.ofReal_mul]
          have hr : c3 * c3 = (3 / 4 : ℝ) := by
            dsimp [c3]; nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
          rw [hr]; norm_num
        rw [mul_one, mul_one, hc2sq, hc3sq]
        norm_num
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v0, hre]; norm_num
    nlinarith [norm_nonneg v0]
  let p0 : H2 →L[ℂ] H2 := InnerProductSpace.rankOne ℂ v0 v0
  let μ : {p : H2 →L[ℂ] H2 // IsStarProjection p} → ℝ := fun p ↦
    if p.1 = 0 then 0
    else if p.1 = 1 then 1
    else if p.1 = p0 then 1
    else if p.1 = 1 - p0 then 0
    else (1 / 2 : ℝ)
  have h1ne0 : (1 : H2 →L[ℂ] H2) ≠ 0 := fun h ↦ by
    have := congrArg (fun T : H2 →L[ℂ] H2 ↦ ⟪e0, T e0⟫_ℂ) h
    rw [one_apply_eq_self, zero_apply, inner_zero_right, h00] at this
    norm_num at this
  have hp0_00 : ⟪e0, p0 e0⟫_ℂ = (1 / 4 : ℂ) := by
    have h0 : ⟪v0, e0⟫_ℂ = (c2 : ℂ) := by
      simp only [v0, inner_add_left, inner_smul_left, h00, he10, mul_zero, mul_one, add_zero,
        Complex.conj_ofReal]
    have h0' : ⟪e0, v0⟫_ℂ = (c2 : ℂ) := by
      rw [← inner_conj_symm, h0]; exact Complex.conj_ofReal c2
    rw [show p0 e0 = ⟪v0, e0⟫_ℂ • v0 from InnerProductSpace.rankOne_apply v0 v0 e0,
      inner_smul_right, h0, h0']
    dsimp [c2]; norm_num
  have hp0_ne0 : p0 ≠ 0 := fun h ↦ by
    have := congrArg (fun T : H2 →L[ℂ] H2 ↦ ⟪e0, T e0⟫_ℂ) h
    rw [hp0_00, zero_apply, inner_zero_right] at this
    norm_num at this
  have hp0_ne1 : p0 ≠ 1 := fun h ↦ by
    have := congrArg (fun T : H2 →L[ℂ] H2 ↦ ⟪e0, T e0⟫_ℂ) h
    rw [hp0_00, one_apply_eq_self, h00] at this
    norm_num at this
  have hp0_ne_comp : p0 ≠ 1 - p0 := fun h ↦ by
    have := congrArg (fun T : H2 →L[ℂ] H2 ↦ ⟪e0, T e0⟫_ℂ) h
    rw [sub_apply, one_apply_eq_self, inner_sub_right, h00, hp0_00] at this
    norm_num at this
  have hμ_zero : μ ⟨0, IsStarProjection.zero _⟩ = 0 := by
    dsimp only [μ]; split_ifs <;> first | rfl | contradiction
  have hμ_one : μ ⟨1, IsStarProjection.one _⟩ = 1 := by
    dsimp only [μ]; split_ifs <;> first | rfl | exact (h1ne0 ‹_›).elim | contradiction
  have hμ_of_ne : ∀ p : {p : H2 →L[ℂ] H2 // IsStarProjection p},
      p.1 ≠ 0 → p.1 ≠ 1 → p.1 ≠ p0 → p.1 ≠ 1 - p0 → μ p = (1 / 2 : ℝ) := by
    intro p h0 h1 h2 h3
    dsimp only [μ]; split_ifs <;> first | contradiction | rfl
  have hdim2_sum_one : ∀ p q : {p : H2 →L[ℂ] H2 // IsStarProjection p},
      p.1 ≠ 0 → q.1 ≠ 0 → p.1 * q.1 = 0 → p.1 + q.1 = 1 := by
    intro p q hpne hqne hpq
    have hqp : q.1 * p.1 = 0 :=
      StarProjection.mul_eq_zero_symm_of_isStarProjection p.2 q.2 hpq
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : H2, p.1 x₀ ≠ 0 := by
      by_contra h; push Not at h; exact hpne (ContinuousLinearMap.ext h)
    obtain ⟨y₀, hy₀⟩ : ∃ y₀ : H2, q.1 y₀ ≠ 0 := by
      by_contra h; push Not at h; exact hqne (ContinuousLinearMap.ext h)
    let u : H2 := p.1 x₀
    let v : H2 := q.1 y₀
    have huv : ⟪u, v⟫_ℂ = 0 := by
      calc ⟪u, v⟫_ℂ = ⟪p.1 x₀, q.1 y₀⟫_ℂ := rfl
        _ = ⟪x₀, p.1.adjoint (q.1 y₀)⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
        _ = ⟪x₀, (p.1 * q.1) y₀⟫_ℂ := by
              rw [show p.1.adjoint = star p.1 from rfl, p.2.isSelfAdjoint.star_eq]; rfl
        _ = 0 := by rw [hpq]; simp
    have hli : LinearIndependent ℂ ![u, v] := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      have ha0 : a 0 • u + a 1 • v = 0 := by simpa [Fin.sum_univ_two] using ha
      have h0 : ⟪u, a 0 • u + a 1 • v⟫_ℂ = 0 := by rw [ha0, inner_zero_right]
      have h1 : ⟪v, a 0 • u + a 1 • v⟫_ℂ = 0 := by rw [ha0, inner_zero_right]
      have huv' : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huv, map_zero]
      simp only [inner_add_right, inner_smul_right, huv, huv', mul_zero, add_zero, zero_add]
        at h0 h1
      intro i
      fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_right (inner_self_ne_zero.mpr hx₀)
      · exact (mul_eq_zero.mp h1).resolve_right (inner_self_ne_zero.mpr hy₀)
    have hspan : Submodule.span ℂ (Set.range ![u, v]) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        ((finrank_span_eq_card hli).trans (by simp [H2]))
    have hpu : (p.1 + q.1) u = u := by
      have hp1 : p.1 (p.1 x₀) = p.1 x₀ :=
        congrArg (fun T : H2 →L[ℂ] H2 ↦ T x₀) p.2.isIdempotentElem.eq
      have hq1 : q.1 (p.1 x₀) = 0 :=
        congrArg (fun T : H2 →L[ℂ] H2 ↦ T x₀) hqp
      simp [u, hp1, hq1]
    have hqv : (p.1 + q.1) v = v := by
      have hp1 : p.1 (q.1 y₀) = 0 :=
        congrArg (fun T : H2 →L[ℂ] H2 ↦ T y₀) hpq
      have hq1 : q.1 (q.1 y₀) = q.1 y₀ :=
        congrArg (fun T : H2 →L[ℂ] H2 ↦ T y₀) q.2.isIdempotentElem.eq
      simp [v, hp1, hq1]
    apply ContinuousLinearMap.ext
    intro z
    have hz : z ∈ Submodule.span ℂ (Set.range ![u, v]) := hspan ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by
        change (p.1 + q.1) (a + b) = a + b
        rw [map_add]
        have ha' : (p.1 + q.1) a = a := ha
        have hb' : (p.1 + q.1) b = b := hb
        rw [ha', hb'])
      (fun c a _ ha ↦ by
        change (p.1 + q.1) (c • a) = c • a
        rw [map_smul]
        have ha' : (p.1 + q.1) a = a := ha
        rw [ha']) hz
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact hpu
    · exact hqv
  have hμ : IsProjMeasure μ := by
    refine ⟨fun p ↦ ?_, hμ_one, fun p q hpq ↦ ?_⟩
    · dsimp only [μ]; split_ifs <;> norm_num
    · by_cases hp0 : p.1 = 0
      · have hsum_eq : (⟨p.1 + q.1, p.2.add q.2 hpq⟩ :
            {p : H2 →L[ℂ] H2 // IsStarProjection p}) = q := Subtype.ext (by simp [hp0])
        have hp_eq : p = ⟨0, IsStarProjection.zero _⟩ := Subtype.ext hp0
        rw [hsum_eq, hp_eq, hμ_zero, zero_add]
      · by_cases hq0 : q.1 = 0
        · have hsum_eq : (⟨p.1 + q.1, p.2.add q.2 hpq⟩ :
              {p : H2 →L[ℂ] H2 // IsStarProjection p}) = p := Subtype.ext (by simp [hq0])
          have hq_eq : q = ⟨0, IsStarProjection.zero _⟩ := Subtype.ext hq0
          rw [hsum_eq, hq_eq, hμ_zero, add_zero]
        · have hsum1 := hdim2_sum_one p q hp0 hq0 hpq
          have hsum_eq : (⟨p.1 + q.1, p.2.add q.2 hpq⟩ :
              {p : H2 →L[ℂ] H2 // IsStarProjection p}) = ⟨1, IsStarProjection.one _⟩ :=
            Subtype.ext hsum1
          have hq_eq : q.1 = 1 - p.1 := eq_sub_of_add_eq' hsum1
          have hp1 : p.1 ≠ 1 := fun h ↦ hq0 (by rw [hq_eq, h, sub_self])
          have hq1 : q.1 ≠ 1 := fun h ↦ by
            rw [h] at hsum1
            exact hp0 (by simpa using eq_sub_of_add_eq hsum1)
          rw [hsum_eq, hμ_one]
          by_cases hpp0 : p.1 = p0
          · have hqp0 : q.1 = 1 - p0 := by rw [hq_eq, hpp0]
            have hq_not_p0 : q.1 ≠ p0 := hqp0 ▸ hp0_ne_comp.symm
            dsimp only [μ]; split_ifs <;> try contradiction
            norm_num
          · by_cases hpc : p.1 = 1 - p0
            · have hqp0 : q.1 = p0 := by rw [hq_eq, hpc, sub_sub_cancel]
              dsimp only [μ]; split_ifs <;> try contradiction
              norm_num
            · have hq_not_p0 : q.1 ≠ p0 := fun h ↦ hpc <| by
                have h1 : 1 = p0 + p.1 := sub_eq_iff_eq_add.mp (hq_eq.symm.trans h)
                exact eq_sub_of_add_eq' h1.symm
              have hq_not_c : q.1 ≠ 1 - p0 := fun h ↦ hpp0 <| by
                have h1 : 1 = (1 - p0) + p.1 := sub_eq_iff_eq_add.mp (hq_eq.symm.trans h)
                have h2 : p.1 = 1 - (1 - p0) := eq_sub_of_add_eq' h1.symm
                rwa [sub_sub_cancel] at h2
              rw [hμ_of_ne p hp0 hp1 hpp0 hpc, hμ_of_ne q hq0 hq1 hq_not_p0 hq_not_c]
              norm_num
  refine ⟨μ, hμ, fun ⟨T, hT⟩ ↦ ?_⟩
  have htr_rank : ∀ w : H2, ‖w‖ = 1 →
      LinearMap.trace ℂ H2 ((T : H2 →ₗ[ℂ] H2) ∘ₗ
        ((InnerProductSpace.rankOne ℂ w w : H2 →L[ℂ] H2) : H2 →ₗ[ℂ] H2)) = ⟪w, T w⟫_ℂ :=
    fun w _ ↦ by
      rw [← Module.End.mul_eq_comp, ← ContinuousLinearMap.toLinearMap_mul]
      exact InnerProductSpace.trace_mul_rankOne T w w
  have hval_e0 : ⟪e0, T e0⟫_ℂ = (1 / 2 : ℂ) := by
    let p : {p : H2 →L[ℂ] H2 // IsStarProjection p} :=
      ⟨InnerProductSpace.rankOne ℂ e0 e0, isStarProjection_rankOne_unit he0_norm⟩
    have h00p : ⟪e0, p.1 e0⟫_ℂ = 1 := by
      simp [p, InnerProductSpace.rankOne_apply, he0_norm]
    have hne0 : p.1 ≠ 0 := fun h ↦ by
      have := congrArg (fun A : H2 →L[ℂ] H2 ↦ ⟪e0, A e0⟫_ℂ) h
      rw [h00p, zero_apply, inner_zero_right] at this
      norm_num at this
    have hne1 : p.1 ≠ 1 := fun h ↦ by
      have := congrArg (fun A : H2 →L[ℂ] H2 ↦ ⟪e1, A e1⟫_ℂ) h
      have he1p : ⟪e1, p.1 e1⟫_ℂ = 0 := by
        simp [p, InnerProductSpace.rankOne_apply, he01]
      rw [he1p, one_apply_eq_self, h11] at this
      norm_num at this
    have hnep0 : p.1 ≠ p0 := fun h ↦ by
      have := congrArg (fun A : H2 →L[ℂ] H2 ↦ ⟪e0, A e0⟫_ℂ) h
      rw [h00p, hp0_00] at this; norm_num at this
    have hnec : p.1 ≠ 1 - p0 := fun h ↦ by
      have := congrArg (fun A : H2 →L[ℂ] H2 ↦ ⟪e0, A e0⟫_ℂ) h
      rw [h00p, sub_apply, one_apply_eq_self, inner_sub_right, h00, hp0_00] at this
      norm_num at this
    have hμp : μ p = (1 / 2 : ℝ) := hμ_of_ne p hne0 hne1 hnep0 hnec
    have ht := (hT p).symm
    rw [htr_rank e0 he0_norm, hμp] at ht
    simpa using ht
  have hval_e1 : ⟪e1, T e1⟫_ℂ = (1 / 2 : ℂ) := by
    let p : {p : H2 →L[ℂ] H2 // IsStarProjection p} :=
      ⟨InnerProductSpace.rankOne ℂ e1 e1, isStarProjection_rankOne_unit he1_norm⟩
    have h00p : ⟪e0, p.1 e0⟫_ℂ = 0 := by
      simp [p, InnerProductSpace.rankOne_apply, he10]
    have h11p : ⟪e1, p.1 e1⟫_ℂ = 1 := by
      simp [p, InnerProductSpace.rankOne_apply, he1_norm]
    have hne0 : p.1 ≠ 0 := fun h ↦ by
      have := congrArg (fun A : H2 →L[ℂ] H2 ↦ ⟪e1, A e1⟫_ℂ) h
      rw [h11p, zero_apply, inner_zero_right] at this
      norm_num at this
    have hne1 : p.1 ≠ 1 := fun h ↦ by
      have := congrArg (fun A : H2 →L[ℂ] H2 ↦ ⟪e0, A e0⟫_ℂ) h
      rw [h00p, one_apply_eq_self, h00] at this; norm_num at this
    have hnep0 : p.1 ≠ p0 := fun h ↦ by
      have := congrArg (fun A : H2 →L[ℂ] H2 ↦ ⟪e0, A e0⟫_ℂ) h
      rw [h00p, hp0_00] at this; norm_num at this
    have hnec : p.1 ≠ 1 - p0 := fun h ↦ by
      have := congrArg (fun A : H2 →L[ℂ] H2 ↦ ⟪e0, A e0⟫_ℂ) h
      rw [h00p, sub_apply, one_apply_eq_self, inner_sub_right, h00, hp0_00] at this
      norm_num at this
    have hμp : μ p = (1 / 2 : ℝ) := hμ_of_ne p hne0 hne1 hnep0 hnec
    have ht := (hT p).symm
    rw [htr_rank e1 he1_norm, hμp] at ht
    simpa using ht
  let r2i : ℝ := (Real.sqrt 2)⁻¹
  have hr2sq : r2i * r2i = (1 / 2 : ℝ) := by
    dsimp [r2i]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hr2inv : (r2i : ℂ) * (r2i : ℂ) = (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, hr2sq]; norm_num
  let vp : H2 := (r2i : ℂ) • (e0 + e1)
  let vi : H2 := (r2i : ℂ) • (e0 + Complex.I • e1)
  have hvp_norm : ‖vp‖ = 1 := by
    have hsq : ‖vp‖ ^ 2 = (1 : ℝ) := by
      have hre : ⟪vp, vp⟫_ℂ = 1 := by
        simp only [vp, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
          h00, h11, he01, he10, mul_one, add_zero, zero_add, Complex.conj_ofReal]
        rw [mul_add, hr2inv]
        norm_num
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) vp, hre]; norm_num
    nlinarith [norm_nonneg vp]
  have hvi_norm : ‖vi‖ = 1 := by
    have hsq : ‖vi‖ ^ 2 = (1 : ℝ) := by
      have hre : ⟪vi, vi⟫_ℂ = 1 := by
        simp only [vi, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
          h00, h11, he01, he10, mul_zero, add_zero, zero_add, Complex.conj_ofReal, Complex.conj_I]
        have halg : (r2i : ℂ) * ((r2i : ℂ) * 1 + Complex.I * ((r2i : ℂ) * (-Complex.I * 1))) =
            ((r2i : ℂ) * (r2i : ℂ)) * (1 - Complex.I * Complex.I) := by ring
        rw [halg, hr2inv, Complex.I_mul_I]; norm_num
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) vi, hre]; norm_num
    nlinarith [norm_nonneg vi]
  have h_helper_offdiag : ∀ (w : H2), ‖w‖ = 1 →
      ⟪e0, InnerProductSpace.rankOne ℂ w w e0⟫_ℂ = (1 / 2 : ℂ) →
      ⟪w, T w⟫_ℂ = (1 / 2 : ℂ) := fun w hw h00w ↦ by
    let p : {p : H2 →L[ℂ] H2 // IsStarProjection p} :=
      ⟨InnerProductSpace.rankOne ℂ w w, isStarProjection_rankOne_unit hw⟩
    have hne0 : p.1 ≠ 0 := fun h ↦ by
      have := congrArg (fun A : H2 →L[ℂ] H2 ↦ ⟪e0, A e0⟫_ℂ) h
      rw [h00w, zero_apply, inner_zero_right] at this
      norm_num at this
    have hne1 : p.1 ≠ 1 := fun h ↦ by
      have := congrArg (fun A : H2 →L[ℂ] H2 ↦ ⟪e0, A e0⟫_ℂ) h
      rw [h00w, one_apply_eq_self, h00] at this; norm_num at this
    have hnep0 : p.1 ≠ p0 := fun h ↦ by
      have := congrArg (fun A : H2 →L[ℂ] H2 ↦ ⟪e0, A e0⟫_ℂ) h
      rw [h00w, hp0_00] at this; norm_num at this
    have hnec : p.1 ≠ 1 - p0 := fun h ↦ by
      have := congrArg (fun A : H2 →L[ℂ] H2 ↦ ⟪e0, A e0⟫_ℂ) h
      rw [h00w, sub_apply, one_apply_eq_self, inner_sub_right, h00, hp0_00] at this
      norm_num at this
    have hμp : μ p = (1 / 2 : ℝ) := hμ_of_ne p hne0 hne1 hnep0 hnec
    have ht := (hT p).symm
    rw [htr_rank w hw, hμp] at ht
    simpa using ht
  have hvp_00 : ⟪e0, InnerProductSpace.rankOne ℂ vp vp e0⟫_ℂ = (1 / 2 : ℂ) := by
    simp only [vp, InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, h00, he10, he01, mul_one, add_zero, Complex.conj_ofReal]
    rw [hr2inv]; norm_num
  have hvi_00 : ⟪e0, InnerProductSpace.rankOne ℂ vi vi e0⟫_ℂ = (1 / 2 : ℂ) := by
    simp only [vi, InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right,
      inner_add_left, inner_add_right, h00, he10, he01, mul_zero, mul_one, add_zero,
      Complex.conj_ofReal]
    rw [hr2inv]; norm_num
  have hval_vp := h_helper_offdiag vp hvp_norm hvp_00
  have hval_vi := h_helper_offdiag vi hvi_norm hvi_00
  have hsum_off : ⟪e0, T e1⟫_ℂ + ⟪e1, T e0⟫_ℂ = 0 := by
    simp only [vp, map_smul, map_add, inner_smul_left, inner_smul_right, inner_add_left,
      inner_add_right, hval_e0, hval_e1, Complex.conj_ofReal] at hval_vp
    have hmul : (2⁻¹ : ℂ) * ((1 / 2 : ℂ) + ⟪e1, T e0⟫_ℂ + (⟪e0, T e1⟫_ℂ + 1 / 2)) =
        (1 / 2 : ℂ) := by
      calc (2⁻¹ : ℂ) * ((1 / 2 : ℂ) + ⟪e1, T e0⟫_ℂ + (⟪e0, T e1⟫_ℂ + 1 / 2))
          = ((r2i : ℂ) * (r2i : ℂ)) *
              ((1 / 2 : ℂ) + ⟪e1, T e0⟫_ℂ + (⟪e0, T e1⟫_ℂ + 1 / 2)) := by rw [hr2inv]
        _ = (1 / 2 : ℂ) := by linear_combination hval_vp
    linear_combination 2 * hmul
  have hdiff_off : ⟪e0, T e1⟫_ℂ - ⟪e1, T e0⟫_ℂ = 0 := by
    simp only [vi, map_smul, map_add, inner_smul_left, inner_smul_right, inner_add_left,
      inner_add_right, hval_e0, hval_e1, Complex.conj_ofReal, Complex.conj_I]
      at hval_vi
    have hmul : (2⁻¹ : ℂ) * ((1 / 2 : ℂ) + -Complex.I * ⟪e1, T e0⟫_ℂ +
        Complex.I * (⟪e0, T e1⟫_ℂ + -Complex.I * (1 / 2 : ℂ))) = (1 / 2 : ℂ) := by
      calc (2⁻¹ : ℂ) * ((1 / 2 : ℂ) + -Complex.I * ⟪e1, T e0⟫_ℂ +
            Complex.I * (⟪e0, T e1⟫_ℂ + -Complex.I * (1 / 2 : ℂ)))
          = ((r2i : ℂ) * (r2i : ℂ)) * ((1 / 2 : ℂ) + -Complex.I * ⟪e1, T e0⟫_ℂ +
            Complex.I * (⟪e0, T e1⟫_ℂ + -Complex.I * (1 / 2 : ℂ))) := by rw [hr2inv]
        _ = (1 / 2 : ℂ) := by linear_combination hval_vi
    have hmul2 : Complex.I * (⟪e0, T e1⟫_ℂ - ⟪e1, T e0⟫_ℂ) = 0 := by
      linear_combination 2 * hmul + (1 / 2 : ℂ) * Complex.I_mul_I
    exact (mul_eq_zero.mp hmul2).resolve_left Complex.I_ne_zero
  have h01_T : ⟪e0, T e1⟫_ℂ = 0 := by linear_combination (hsum_off + hdiff_off) / 2
  have h10_T : ⟪e1, T e0⟫_ℂ = 0 := by linear_combination (hsum_off - hdiff_off) / 2
  have hv0_T : ⟪v0, T v0⟫_ℂ = (1 / 2 : ℂ) := by
    simp only [v0, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, hval_e0, hval_e1, h01_T, h10_T, mul_zero, add_zero, zero_add,
      Complex.conj_ofReal]
    have hc2sq : (c2 : ℂ) * (c2 : ℂ) = (1 / 4 : ℂ) := by dsimp [c2]; norm_num
    have hc3sq : (c3 : ℂ) * (c3 : ℂ) = (3 / 4 : ℂ) := by
      rw [← Complex.ofReal_mul]
      have hr : c3 * c3 = (3 / 4 : ℝ) := by
        dsimp [c3]; nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      rw [hr]; norm_num
    calc (c2 : ℂ) * ((c2 : ℂ) * (1 / 2 : ℂ)) + (c3 : ℂ) * ((c3 : ℂ) * (1 / 2 : ℂ))
        = ((c2 : ℂ) * (c2 : ℂ) + (c3 : ℂ) * (c3 : ℂ)) * (1 / 2 : ℂ) := by ring
      _ = (1 / 2 : ℂ) := by rw [hc2sq, hc3sq]; norm_num
  have hμp0 : μ ⟨p0, isStarProjection_rankOne_unit hv0_norm⟩ = 1 := by
    dsimp only [μ]
    split_ifs <;> first | rfl | exact (hp0_ne0 ‹_›).elim | exact (‹p0 ≠ p0› rfl).elim
  have hcontra := (hT ⟨p0, isStarProjection_rankOne_unit hv0_norm⟩).symm
  rw [htr_rank v0 hv0_norm, hv0_T, hμp0] at hcontra
  norm_num at hcontra

private lemma linearIndependent_one_sqrt_two :
    LinearIndependent ℚ ![ (1 : ℝ), Real.sqrt 2 ] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hc0 : (c 0 : ℝ) + (c 1 : ℝ) * Real.sqrt 2 = 0 := by
    simpa [Fin.sum_univ_two, Rat.smul_def] using hc
  have hc1_zero : c 1 = 0 := by
    by_contra h1
    have hrat : Real.sqrt 2 = ((-c 0 / c 1 : ℚ) : ℝ) := by
      have h1r : (c 1 : ℝ) ≠ 0 := by exact_mod_cast h1
      push_cast; field_simp; linear_combination hc0
    exact irrational_sqrt_two ⟨-c 0 / c 1, hrat.symm⟩
  have hc0_zero : c 0 = 0 := by
    rw [hc1_zero, Rat.cast_zero, zero_mul, add_zero] at hc0
    exact_mod_cast hc0
  fin_cases i <;> [exact hc0_zero; exact hc1_zero]

/-- **Positivity sharpness (`dim = 3` without nonnegativity)**: on `EuclideanSpace ℂ (Fin 3)`,
dropping the nonnegativity hypothesis `0 ≤ μ p` produces a signed additive map
(`μ 1 = 1` and `p * q = 0 → μ (p + q) = μ p + μ q`) that cannot be represented as `tr(T p)`
for any operator `T : H →L[ℂ] H`. -/
theorem exists_orthAdditive_not_trace_fin_three :
    ∃ (μ : {p : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) //
        IsStarProjection p} → ℝ),
      μ ⟨1, IsStarProjection.one _⟩ = 1 ∧
      (∀ (p q : {p : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) //
          IsStarProjection p}) (hpq : p.1 * q.1 = 0),
        μ ⟨p.1 + q.1, p.2.add q.2 hpq⟩ = μ p + μ q) ∧
      ¬ ∃ T : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3),
          ∀ p : {p : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) //
              IsStarProjection p},
            (μ p : ℂ) = LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 3))
              ((T : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) ∘ₗ
                (p.1 : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3))) := by
  let H3 := EuclideanSpace ℂ (Fin 3)
  let B := Module.Basis.sumExtend linearIndependent_one_sqrt_two
  let f0 : Fin 2 ⊕ ↑(Module.Basis.sumExtendIndex linearIndependent_one_sqrt_two) → ℝ :=
    Sum.elim ![(1 : ℝ), (-1 : ℝ)] (fun _ ↦ 0)
  let g : ℝ →ₗ[ℚ] ℝ := B.constr ℚ f0
  have hg1 : g 1 = 1 := by
    have h0 : B (Sum.inl 0) = 1 := Module.Basis.sumExtend_apply_inl linearIndependent_one_sqrt_two 0
    have hc := B.constr_basis ℚ f0 (Sum.inl 0)
    simpa [g, f0, h0] using hc
  have hgs : g (Real.sqrt 2) = -1 := by
    have h1 : B (Sum.inl 1) = Real.sqrt 2 :=
      Module.Basis.sumExtend_apply_inl linearIndependent_one_sqrt_two 1
    have hc := B.constr_basis ℚ f0 (Sum.inl 1)
    simpa [g, f0, h1] using hc
  let e0 : H3 := EuclideanSpace.single 0 (1 : ℂ)
  let e1 : H3 := EuclideanSpace.single 1 (1 : ℂ)
  have he0_norm : ‖e0‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 3)).1 0
  have he1_norm : ‖e1‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 3)).1 1
  have he01 : ⟪e0, e1⟫_ℂ = 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 3)).2 (by decide : (0 : Fin 3) ≠ 1)
  have he10 : ⟪e1, e0⟫_ℂ = 0 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 3)).2 (by decide : (1 : Fin 3) ≠ 0)
  have h00 : ⟪e0, e0⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he0_norm]; norm_num
  have h11 : ⟪e1, e1⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he1_norm]; norm_num
  let μ : {p : H3 →L[ℂ] H3 // IsStarProjection p} → ℝ := fun p ↦
    g (⟪e0, p.1 e0⟫_ℂ).re
  refine ⟨μ, ?_, fun p q hpq ↦ ?_, fun ⟨T, hT⟩ ↦ ?_⟩
  · have h00re : (⟪e0, e0⟫_ℂ).re = 1 := by rw [h00]; norm_num
    change g (⟪e0, (1 : H3 →L[ℂ] H3) e0⟫_ℂ).re = 1
    rw [one_apply_eq_self, h00re, hg1]
  · change g (⟪e0, (p.1 + q.1) e0⟫_ℂ).re = g (⟪e0, p.1 e0⟫_ℂ).re + g (⟪e0, q.1 e0⟫_ℂ).re
    rw [add_apply, inner_add_right, Complex.add_re, map_add]
  · have htr_rank : ∀ w : H3, ∀ hw : ‖w‖ = 1,
        (μ ⟨InnerProductSpace.rankOne ℂ w w, isStarProjection_rankOne_unit hw⟩ : ℂ) =
          ⟪w, T w⟫_ℂ := fun w hw ↦ by
      rw [hT ⟨InnerProductSpace.rankOne ℂ w w, isStarProjection_rankOne_unit hw⟩,
        ← Module.End.mul_eq_comp, ← ContinuousLinearMap.toLinearMap_mul]
      exact InnerProductSpace.trace_mul_rankOne T w w
    let x : ℝ := Real.sqrt 2 - 1
    have hx_pos : 0 < x := by
      have : (1 : ℝ) < Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hx_lt : x < 1 := by
      have : Real.sqrt 2 < 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    let a : ℝ := Real.sqrt x
    let b : ℝ := Real.sqrt (1 - x)
    have ha2 : a * a = x := Real.mul_self_sqrt hx_pos.le
    have hb2 : b * b = 1 - x := Real.mul_self_sqrt (by linarith)
    let vp : H3 := (a : ℂ) • e0 + (b : ℂ) • e1
    let vm : H3 := (a : ℂ) • e0 - (b : ℂ) • e1
    have hvp_norm : ‖vp‖ = 1 := by
      have hsq : ‖vp‖ ^ 2 = (1 : ℝ) := by
        have hre : ⟪vp, vp⟫_ℂ = 1 := by
          simp only [vp, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            h00, h11, he01, he10, mul_zero, add_zero, zero_add, Complex.conj_ofReal]
          rw [mul_one, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ha2, hb2]
          push_cast; ring
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ) vp, hre]; norm_num
      nlinarith [norm_nonneg vp]
    have hvm_norm : ‖vm‖ = 1 := by
      have hsq : ‖vm‖ ^ 2 = (1 : ℝ) := by
        have hre : ⟪vm, vm⟫_ℂ = 1 := by
          simp only [vm, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            h00, h11, he01, he10, mul_zero, sub_zero, zero_sub, Complex.conj_ofReal]
          rw [mul_one, mul_one, mul_neg, sub_neg_eq_add,
            ← Complex.ofReal_mul, ← Complex.ofReal_mul, ha2, hb2]
          push_cast; ring
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ) vm, hre]; norm_num
      nlinarith [norm_nonneg vm]
    have hve0 :
        μ ⟨InnerProductSpace.rankOne ℂ e0 e0, isStarProjection_rankOne_unit he0_norm⟩ = 1 := by
      change g (⟪e0, InnerProductSpace.rankOne ℂ e0 e0 e0⟫_ℂ).re = 1
      rw [InnerProductSpace.rankOne_apply, h00, one_smul, h00, Complex.one_re, hg1]
    have hve1 :
        μ ⟨InnerProductSpace.rankOne ℂ e1 e1, isStarProjection_rankOne_unit he1_norm⟩ = 0 := by
      change g (⟪e0, InnerProductSpace.rankOne ℂ e1 e1 e0⟫_ℂ).re = 0
      rw [InnerProductSpace.rankOne_apply, he10, zero_smul, inner_zero_right, Complex.zero_re,
        map_zero]
    have hTe0 : ⟪e0, T e0⟫_ℂ = 1 := by
      have ht := htr_rank e0 he0_norm; rw [hve0] at ht; simpa using ht.symm
    have hTe1 : ⟪e1, T e1⟫_ℂ = 0 := by
      have ht := htr_rank e1 he1_norm; rw [hve1] at ht; simpa using ht.symm
    have hμ_vp : μ ⟨InnerProductSpace.rankOne ℂ vp vp, isStarProjection_rankOne_unit hvp_norm⟩ =
        -2 := by
      have hre : (⟪e0, InnerProductSpace.rankOne ℂ vp vp e0⟫_ℂ).re = x := by
        simp only [vp, InnerProductSpace.rankOne_apply, inner_add_left, inner_add_right,
          inner_smul_left, inner_smul_right, h00, he10, he01, mul_zero, add_zero,
          Complex.conj_ofReal]
        rw [mul_one, ← Complex.ofReal_mul, ha2, Complex.ofReal_re]
      change g (⟪e0, InnerProductSpace.rankOne ℂ vp vp e0⟫_ℂ).re = -2
      rw [hre]; simp only [x, map_sub, hgs, hg1]; norm_num
    have hμ_vm : μ ⟨InnerProductSpace.rankOne ℂ vm vm, isStarProjection_rankOne_unit hvm_norm⟩ =
        -2 := by
      have hre : (⟪e0, InnerProductSpace.rankOne ℂ vm vm e0⟫_ℂ).re = x := by
        simp only [vm, InnerProductSpace.rankOne_apply, inner_sub_left, inner_sub_right,
          inner_smul_left, inner_smul_right, h00, he10, he01, mul_zero, sub_zero,
          Complex.conj_ofReal]
        rw [mul_one, ← Complex.ofReal_mul, ha2, Complex.ofReal_re]
      change g (⟪e0, InnerProductSpace.rankOne ℂ vm vm e0⟫_ℂ).re = -2
      rw [hre]; simp only [x, map_sub, hgs, hg1]; norm_num
    have hsumT : ⟪vp, T vp⟫_ℂ + ⟪vm, T vm⟫_ℂ = (2 * a * a : ℝ) := by
      simp only [vp, vm, map_add, map_sub, map_smul, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hTe0, hTe1,
        Complex.conj_ofReal]
      push_cast; ring
    have h1 := (htr_rank vp hvp_norm).symm
    have h2 := (htr_rank vm hvm_norm).symm
    rw [hμ_vp] at h1; rw [hμ_vm] at h2
    have hcontra : ((2 * a * a : ℝ) : ℂ) = (-4 : ℂ) := by
      rw [← hsumT, h1, h2]; norm_num
    have hcontraR : 2 * a * a = -4 := by exact_mod_cast hcontra
    have hcontraX : 2 * x = -4 := by nlinarith [ha2]
    linarith

end BaseCaseAndSharpness

end VonNeumannAlgebra
