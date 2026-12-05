module

public import PaperLib.NumericalAnalysis.DomainDecomposition.XuZikatanovSchwarz
public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin

import PaperLib.Analysis.InnerProductSpace.BlockOperator
import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic
import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Brezzi
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.InnerProductSpace.WeakSolution
import TauCeti.Analysis.Normed.Operator.Coercive

/-!
# Schur Complements, BDDC/FETI-DP Preconditioning, and Lions Robin–Schwarz Methods

Operator-theoretic Hilbert-space foundations of nonoverlapping domain decomposition under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
1. Operator coercivity (`norm_inverse_le_of_coercive`), generalized condition numbers
   (`genCondNumber`, `genCondNumber_id_eq_symmConditionNumber`, `rayleighConditionBound`), and
   Loewner order reversal (`loewner_inverse_le_inverse`, `spectralEquiv_inverse_iff`).
2. Dirichlet-to-Neumann Schur complements, Pythagorean energy splitting, and harmonic extension
   (`dirichletToNeumann_schurComplement_spd`, `blockSystem_existsUnique_of_coercive`).
3. Neumann–Neumann, BDDC, FETI-DP, Kato–Szyld projection invariance, and partition-of-unity
   scaling (`neumannNeumann_balancing_conditionBound`).
4. Lions's Robin–Schwarz convergence (`lionsRobinSchwarz_energyIdentity_converge`).
5. Concrete `2×2` and two-subdomain witnesses on `ℝ` and `EuclideanSpace ℝ (Fin 2)`.
-/

public section
noncomputable section
universe u
open scoped InnerProductSpace
open Filter Topology
namespace PaperLib.NumericalAnalysis.DomainDecomposition

/-! ### 1. Operator Coercivity, Self-Adjoint Inverses, Loewner Order, and Condition Numbers -/

section ConditionDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma nonneg_of_coercive {A : E →L[ℝ] E} {α : ℝ} (hα : 0 < α)
    (hA : ∀ x : E, α * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) (x : E) : 0 ≤ ⟪A x, x⟫_ℝ :=
  (mul_nonneg hα.le (sq_nonneg _)).trans (hA x)

private lemma max_norm_pos {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : E →L[ℝ] F) : 0 < max ‖A‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)

private lemma le_max_norm_mul {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : E →L[ℝ] F) (x : E) : ‖A x‖ ≤ max ‖A‖ 1 * ‖x‖ :=
  (A.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x))

/-- Generalized preconditioned Rayleigh condition number of `A` relative to `M`. -/
def genCondNumber (M A : E →L[ℝ] E) : ℝ :=
  (⨆ x : {x : E // x ≠ 0}, ⟪A x.1, x.1⟫_ℝ / ⟪M x.1, x.1⟫_ℝ) /
    (⨅ x : {x : E // x ≠ 0}, ⟪A x.1, x.1⟫_ℝ / ⟪M x.1, x.1⟫_ℝ)

/-- Definitional unfolding of `genCondNumber`. -/
theorem genCondNumber_def (M A : E →L[ℝ] E) : genCondNumber M A =
    (⨆ x : {x : E // x ≠ 0}, ⟪A x.1, x.1⟫_ℝ / ⟪M x.1, x.1⟫_ℝ) /
      (⨅ x : {x : E // x ≠ 0}, ⟪A x.1, x.1⟫_ℝ / ⟪M x.1, x.1⟫_ℝ) := by rfl

/-- Generalized condition-number bound `genCondNumber M A ≤ c₂ / c₁` from spectral equivalence. -/
theorem genCondNumber_le_of_spectralEquiv {M A : E →L[ℝ] E} {α_M c₁ c₂ : ℝ}
    (hαM : 0 < α_M) (hM : ∀ x : E, α_M * ‖x‖ ^ 2 ≤ ⟪M x, x⟫_ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hlow : ∀ x : E, c₁ * ⟪M x, x⟫_ℝ ≤ ⟪A x, x⟫_ℝ)
    (hhigh : ∀ x : E, ⟪A x, x⟫_ℝ ≤ c₂ * ⟪M x, x⟫_ℝ) : genCondNumber M A ≤ c₂ / c₁ := by
  rw [genCondNumber_def]; by_cases hE : Nontrivial E
  · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E); have : Nonempty {x : E // x ≠ 0} := ⟨⟨x₀, hx₀⟩⟩
    have hMp : ∀ x : {x : E // x ≠ 0}, 0 < ⟪M x.1, x.1⟫_ℝ := fun x ↦
      lt_of_lt_of_le (mul_pos hαM (sq_pos_of_pos (norm_pos_iff.mpr x.2))) (hM x.1)
    exact div_le_div₀ hc₂ (ciSup_le fun x ↦ (div_le_iff₀ (hMp x)).mpr (hhigh x.1))
      hc₁ (le_ciInf fun x ↦ (le_div_iff₀ (hMp x)).mpr (hlow x.1))
  · rw [not_nontrivial_iff_subsingleton] at hE
    have : IsEmpty {x : E // x ≠ 0} := ⟨fun x ↦ x.2 (Subsingleton.elim x.1 0)⟩
    simp only [Real.iSup_of_isEmpty, Real.iInf_of_isEmpty, div_zero]; exact div_nonneg hc₂ hc₁.le

/-- Equivalence between `genCondNumber (.id ℝ E) A` and the canonical symmetric Rayleigh condition
number `symmConditionNumber A`. -/
theorem genCondNumber_id_eq_symmConditionNumber (A : E →L[ℝ] E) :
    genCondNumber (ContinuousLinearMap.id ℝ E) A = symmConditionNumber A := by
  have hset :
      Set.range (fun x : {x : E // x ≠ 0} ↦
          ⟪A x.1, x.1⟫_ℝ / ⟪ContinuousLinearMap.id ℝ E x.1, x.1⟫_ℝ) =
        {r : ℝ | ∃ u : E, ‖u‖ = 1 ∧ r = ⟪A u, u⟫_ℝ} := by
    ext r; constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      have hnx : ‖x‖ ≠ 0 := (norm_pos_iff.mpr hx).ne'
      refine ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ hnx], ?_⟩
      simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, map_smul,
        real_inner_smul_left, real_inner_smul_right]
      field_simp [hnx]
    · rintro ⟨u, hu, rfl⟩
      have hu_ne : u ≠ 0 := by intro h; simp [h] at hu
      exact ⟨⟨u, hu_ne⟩, by simp [hu]⟩
  rw [genCondNumber_def, symmConditionNumber_def, maxRayleigh_def, minRayleigh_def,
    iSup, iInf, hset]

/-- Rayleigh condition-number bound `symmConditionNumber A ≤ c₂ / c₁` (without requiring
`[Nontrivial E]`). -/
theorem rayleighConditionBound {A : E →L[ℝ] E} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hlow : ∀ x : E, c₁ * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ)
    (hhigh : ∀ x : E, ⟪A x, x⟫_ℝ ≤ c₂ * ‖x‖ ^ 2) :
    symmConditionNumber A ≤ c₂ / c₁ := by
  rw [← genCondNumber_id_eq_symmConditionNumber]
  exact genCondNumber_le_of_spectralEquiv zero_lt_one (fun _ ↦ by simp) hc₁ hc₂
    (fun x ↦ by simpa [real_inner_self_eq_norm_sq] using hlow x)
    (fun x ↦ by simpa [real_inner_self_eq_norm_sq] using hhigh x)

/-- Nonnegativity of `genCondNumber M A` for nonnegative operators `M, A`. -/
theorem genCondNumber_nonneg {M A : E →L[ℝ] E}
    (hM : ∀ x : E, 0 ≤ ⟪M x, x⟫_ℝ) (hA : ∀ x : E, 0 ≤ ⟪A x, x⟫_ℝ) : 0 ≤ genCondNumber M A :=
  div_nonneg (Real.iSup_nonneg fun x ↦ div_nonneg (hA x.1) (hM x.1))
    (Real.iInf_nonneg fun x ↦ div_nonneg (hA x.1) (hM x.1))

/-- Continuous bilinear form `(x, y) ↦ ⟪A x, y⟫_ℝ` associated with `A : E →L[ℝ] E`. -/
def opForm (A : E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ : E →L[ℝ] StrongDual ℝ E).comp A

/-- Definitional unfolding of `opForm`. -/
theorem opForm_def (A : E →L[ℝ] E) :
    opForm A = (innerSL ℝ : E →L[ℝ] StrongDual ℝ E).comp A := by rfl

/-- Evaluation formula `opForm A x y = ⟪A x, y⟫_ℝ`. -/
@[simp, grind =]
theorem opForm_apply (A : E →L[ℝ] E) (x y : E) : opForm A x y = ⟪A x, y⟫_ℝ := by rfl

/-- An `α`-coercive operator (`α > 0`) induces a coercive bilinear form `opForm A`. -/
theorem isCoercive_opForm {A : E →L[ℝ] E} {α : ℝ} (hα : 0 < α)
    (hA : ∀ x : E, α * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) : IsCoercive (opForm A) :=
  ⟨α, hα, fun x ↦ by rw [opForm_apply, mul_assoc, ← sq]; exact hA x⟩

/-- Equivalence between `IsCoercive (opForm A)` and an explicit coercivity constant `α > 0`. -/
theorem isCoercive_opForm_iff {A : E →L[ℝ] E} :
    IsCoercive (opForm A) ↔ ∃ α > 0, ∀ x : E, α * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ :=
  ⟨fun ⟨α, hα, hc⟩ ↦ ⟨α, hα, fun x ↦ by simpa [opForm_apply, sq, mul_assoc] using hc x⟩,
    fun ⟨_, hα, hA⟩ ↦ isCoercive_opForm hα hA⟩

end ConditionDefs

section OperatorAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma selfAdjoint_inner {A : E →L[ℝ] E} (hA : IsSelfAdjoint A) (x y : E) :
    ⟪A x, y⟫_ℝ = ⟪A y, x⟫_ℝ := by rw [← A.adjoint_inner_right, hA.adjoint_eq, real_inner_comm]

/-- Weighted Cauchy–Schwarz `⟪S x, y⟫_ℝ ^ 2 ≤ ⟪S x, x⟫_ℝ * ⟪S y, y⟫_ℝ` for positive `S`. -/
theorem sq_inner_le_mul_of_nonneg {S : E →L[ℝ] E} (hSymm : IsSelfAdjoint S)
    (hnonneg : ∀ x : E, 0 ≤ ⟪S x, x⟫_ℝ) (x y : E) :
    ⟪S x, y⟫_ℝ ^ 2 ≤ ⟪S x, x⟫_ℝ * ⟪S y, y⟫_ℝ := by
  have hpoly : ∀ a b : ℝ,
      0 ≤ a ^ 2 * ⟪S x, x⟫_ℝ + 2 * a * b * ⟪S x, y⟫_ℝ + b ^ 2 * ⟪S y, y⟫_ℝ := fun a b ↦ by
    have h0 := hnonneg (a • x + b • y)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_trivial, selfAdjoint_inner hSymm y x] at h0
    linarith
  rcases eq_or_lt_of_le (hnonneg x) with h0 | hpos
  · have hxy0 : ⟪S x, y⟫_ℝ = 0 := by
      by_contra hne
      have ht := hpoly ((-⟪S y, y⟫_ℝ - 1) / (2 * ⟪S x, y⟫_ℝ)) 1
      rw [mul_one, show 2 * ((-⟪S y, y⟫_ℝ - 1) / (2 * ⟪S x, y⟫_ℝ)) * ⟪S x, y⟫_ℝ = -⟪S y, y⟫_ℝ - 1
        by field_simp [hne], ← h0] at ht; linarith
    rw [hxy0, ← h0]; simp
  · have h := hpoly (-⟪S x, y⟫_ℝ) ⟪S x, x⟫_ℝ
    rw [show (-⟪S x, y⟫_ℝ) ^ 2 * ⟪S x, x⟫_ℝ + 2 * (-⟪S x, y⟫_ℝ) * ⟪S x, x⟫_ℝ * ⟪S x, y⟫_ℝ +
        ⟪S x, x⟫_ℝ ^ 2 * ⟪S y, y⟫_ℝ =
        ⟪S x, x⟫_ℝ * (⟪S x, x⟫_ℝ * ⟪S y, y⟫_ℝ - ⟪S x, y⟫_ℝ ^ 2) by ring] at h
    linarith [nonneg_of_mul_nonneg_right h hpos]

/-- Any coercive operator on a real Hilbert space is continuously invertible via Lax–Milgram. -/
theorem isInvertible_of_coercive {A : E →L[ℝ] E} {α : ℝ} (hα : 0 < α)
    (hA : ∀ x : E, α * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) : A.IsInvertible := by
  have hcoer := isCoercive_opForm hα hA
  rw [show A = (hcoer.continuousLinearEquivOfBilin : E →L[ℝ] E) from ContinuousLinearMap.ext fun x ↦
    (ext_inner_right ℝ fun y ↦ hcoer.continuousLinearEquivOfBilin_apply x y).symm]
  exact ContinuousLinearMap.isInvertible_equiv

/-- Characterization of `A.inverse` via `IsCoercive.solutionOfInner`. -/
theorem inverse_eq_solutionOfInner {A : E →L[ℝ] E} {α : ℝ} (hα : 0 < α)
    (hA : ∀ x : E, α * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) (y : E) :
    A.inverse y = (isCoercive_opForm hα hA).solutionOfInner y :=
  (isCoercive_opForm hα hA).eq_solutionOfInner fun _ ↦ by
    rw [opForm_apply, (isInvertible_of_coercive hα hA).self_apply_inverse]

/-- Pointwise a priori norm bound `‖A.inverse y‖ ≤ α⁻¹ * ‖y‖` for coercive `A`. -/
theorem norm_inverse_apply_le_of_coercive {A : E →L[ℝ] E} {α : ℝ} (hα : 0 < α)
    (hA : ∀ x : E, α * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) (y : E) : ‖A.inverse y‖ ≤ α⁻¹ * ‖y‖ := by
  set u := A.inverse y; rcases eq_or_lt_of_le (norm_nonneg u) with hu | hu
  · rw [← hu]; positivity
  · have hu2 : α * ‖u‖ * ‖u‖ ≤ ⟪A u, u⟫_ℝ := by rw [mul_assoc, ← sq]; exact hA u
    rw [(isInvertible_of_coercive hα hA).self_apply_inverse y] at hu2
    exact (le_inv_mul_iff₀ hα).mpr
      (le_of_mul_le_mul_right (hu2.trans (real_inner_le_norm y u)) hu)

/-- Operator norm bound `‖A.inverse‖ ≤ α⁻¹` for coercive `A`. -/
theorem norm_inverse_le_of_coercive {A : E →L[ℝ] E} {α : ℝ} (hα : 0 < α)
    (hA : ∀ x : E, α * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) : ‖A.inverse‖ ≤ α⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hα.le)
    (norm_inverse_apply_le_of_coercive hα hA)

/-- The inverse of a self-adjoint coercive operator is self-adjoint. -/
theorem isSelfAdjoint_inverse_of_coercive {A : E →L[ℝ] E} {α : ℝ} (hα : 0 < α)
    (hA : ∀ x : E, α * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) (hSymm : IsSelfAdjoint A) :
    IsSelfAdjoint A.inverse := by
  have hinv := isInvertible_of_coercive hα hA
  rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y; conv_lhs => rw [← hinv.self_apply_inverse y, real_inner_comm]
  rw [selfAdjoint_inner hSymm, hinv.self_apply_inverse]

/-- Coercivity inheritance for `A.inverse` with explicit operator upper bound `M > 0`. -/
theorem inverse_coercive_of_bound {A : E →L[ℝ] E} {α M : ℝ} (hα : 0 < α)
    (hA : ∀ x : E, α * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) (hM : 0 < M)
    (hbdd : ∀ x : E, ‖A x‖ ≤ M * ‖x‖) (y : E) : (α / M ^ 2) * ‖y‖ ^ 2 ≤ ⟪A.inverse y, y⟫_ℝ := by
  set u := A.inverse y; have hAu : A u = y := (isInvertible_of_coercive hα hA).self_apply_inverse y
  conv_rhs => rw [real_inner_comm, ← hAu]
  refine (mul_le_mul_of_nonneg_left (show ‖y‖ ^ 2 ≤ M ^ 2 * ‖u‖ ^ 2 by
    rw [← hAu, ← mul_pow]; exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hbdd u))
    (by positivity)).trans ?_
  rw [← mul_assoc, div_mul_cancel₀ _ (sq_pos_of_pos hM).ne']; exact hA u

/-- Coercivity of `A.inverse` without `[Nontrivial E]`, using `max ‖A‖ 1`. -/
theorem inverse_coercive {A : E →L[ℝ] E} {α : ℝ} (hα : 0 < α)
    (hA : ∀ x : E, α * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) (y : E) :
    (α / (max ‖A‖ 1) ^ 2) * ‖y‖ ^ 2 ≤ ⟪A.inverse y, y⟫_ℝ :=
  inverse_coercive_of_bound hα hA (max_norm_pos A) (le_max_norm_mul A) y

private lemma isSelfAdjoint_smul_real {A : E →L[ℝ] E} (hA : IsSelfAdjoint A) (c : ℝ) :
    IsSelfAdjoint (c • A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y; simp only [smul_apply, inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_trivial, selfAdjoint_inner hA x y, real_inner_comm]

/-- **Loewner order reversal under inversion**: `⟪A x, x⟫ ≤ ⟪B x, x⟫` implies
`⟪B.inverse r, r⟫ ≤ ⟪A.inverse r, r⟫`. -/
theorem loewner_inverse_le_inverse {A B : E →L[ℝ] E} {α_A α_B : ℝ}
    (hαA : 0 < α_A) (hA : ∀ x : E, α_A * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) (hSymmA : IsSelfAdjoint A)
    (hαB : 0 < α_B) (hB : ∀ x : E, α_B * ‖x‖ ^ 2 ≤ ⟪B x, x⟫_ℝ)
    (hle : ∀ x : E, ⟪A x, x⟫_ℝ ≤ ⟪B x, x⟫_ℝ) (r : E) :
    ⟪B.inverse r, r⟫_ℝ ≤ ⟪A.inverse r, r⟫_ℝ := by
  set u := A.inverse r; set v := B.inverse r
  have hAu : A u = r := (isInvertible_of_coercive hαA hA).self_apply_inverse r
  have hBv : B v = r := (isInvertible_of_coercive hαB hB).self_apply_inverse r
  have hdiff := nonneg_of_coercive hαA hA (u - v)
  simp only [map_sub, inner_sub_left, inner_sub_right, selfAdjoint_inner hSymmA v u,
    show ⟪A u, v⟫_ℝ = ⟪B v, v⟫_ℝ by rw [hAu, hBv]] at hdiff
  linarith [hle v,
    show ⟪B.inverse r, r⟫_ℝ = ⟪B v, v⟫_ℝ by change ⟪v, r⟫_ℝ = _; rw [← hBv, real_inner_comm],
    show ⟪A.inverse r, r⟫_ℝ = ⟪A u, u⟫_ℝ by change ⟪u, r⟫_ℝ = _; rw [← hAu, real_inner_comm]]

private lemma loewner_inverse_smul {A B : E →L[ℝ] E} {α_A α_B c : ℝ}
    (hαA : 0 < α_A) (hA : ∀ x : E, α_A * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) (hSymmA : IsSelfAdjoint A)
    (hαB : 0 < α_B) (hB : ∀ x : E, α_B * ‖x‖ ^ 2 ≤ ⟪B x, x⟫_ℝ) (hSymmB : IsSelfAdjoint B)
    (hc : 0 < c) :
    ((∀ x, ⟪A x, x⟫_ℝ ≤ c * ⟪B x, x⟫_ℝ) → ∀ r, c⁻¹ * ⟪B.inverse r, r⟫_ℝ ≤ ⟪A.inverse r, r⟫_ℝ) ∧
      ((∀ x, c * ⟪B x, x⟫_ℝ ≤ ⟪A x, x⟫_ℝ) →
        ∀ r, ⟪A.inverse r, r⟫_ℝ ≤ c⁻¹ * ⟪B.inverse r, r⟫_ℝ) := by
  have hinvB := isInvertible_of_coercive hαB hB
  have hsmul : (c • B).inverse = c⁻¹ • B.inverse := ContinuousLinearMap.inverse_eq
    (by ext x; simp [hinvB.self_apply_inverse, smul_smul, hc.ne'])
    (by ext x; simp [hinvB.inverse_apply_self, smul_smul, hc.ne'])
  have hcB : ∀ x : E, (c * α_B) * ‖x‖ ^ 2 ≤ ⟪(c • B) x, x⟫_ℝ := fun x ↦ by
    rw [smul_apply, inner_smul_left, starRingEnd_apply, star_trivial, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB x) hc.le
  refine ⟨fun h r ↦ ?_, fun h r ↦ ?_⟩
  · simpa [hsmul, smul_apply, inner_smul_left] using loewner_inverse_le_inverse hαA hA hSymmA
      (mul_pos hc hαB) hcB (fun x ↦ by simpa [inner_smul_left] using h x) r
  · simpa [hsmul, smul_apply, inner_smul_left] using loewner_inverse_le_inverse (mul_pos hc hαB)
      hcB (isSelfAdjoint_smul_real hSymmB c) hαA hA (fun x ↦ by simpa [inner_smul_left] using h x) r

/-- Two-sided Loewner spectral equivalence passes between forward operators and inverses. -/
theorem spectralEquiv_inverse_iff {A B : E →L[ℝ] E} {α_A α_B c₁ c₂ : ℝ}
    (hαA : 0 < α_A) (hA : ∀ x : E, α_A * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ) (hSymmA : IsSelfAdjoint A)
    (hαB : 0 < α_B) (hB : ∀ x : E, α_B * ‖x‖ ^ 2 ≤ ⟪B x, x⟫_ℝ) (hSymmB : IsSelfAdjoint B)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (∀ u : E, c₁ * ⟪B u, u⟫_ℝ ≤ ⟪A u, u⟫_ℝ ∧ ⟪A u, u⟫_ℝ ≤ c₂ * ⟪B u, u⟫_ℝ) ↔
      (∀ r : E, c₂⁻¹ * ⟪B.inverse r, r⟫_ℝ ≤ ⟪A.inverse r, r⟫_ℝ ∧
        ⟪A.inverse r, r⟫_ℝ ≤ c₁⁻¹ * ⟪B.inverse r, r⟫_ℝ) := by
  have hinvA := isInvertible_of_coercive hαA hA; have hinvB := isInvertible_of_coercive hαB hB
  refine ⟨fun h r ↦ ⟨(loewner_inverse_smul hαA hA hSymmA hαB hB hSymmB hc₂).1 (fun x ↦ (h x).2) r,
      (loewner_inverse_smul hαA hA hSymmA hαB hB hSymmB hc₁).2 (fun x ↦ (h x).1) r⟩, fun h u ↦ ?_⟩
  have hαAi : 0 < α_A / (max ‖A‖ 1) ^ 2 := div_pos hαA (sq_pos_of_pos (max_norm_pos A))
  have hαBi : 0 < α_B / (max ‖B‖ 1) ^ 2 := div_pos hαB (sq_pos_of_pos (max_norm_pos B))
  have h1 := (loewner_inverse_smul hαAi (inverse_coercive hαA hA)
    (isSelfAdjoint_inverse_of_coercive hαA hA hSymmA) hαBi (inverse_coercive hαB hB)
    (isSelfAdjoint_inverse_of_coercive hαB hB hSymmB) (inv_pos.mpr hc₁)).1 (fun x ↦ (h x).2) u
  have h2 := (loewner_inverse_smul hαAi (inverse_coercive hαA hA)
    (isSelfAdjoint_inverse_of_coercive hαA hA hSymmA) hαBi (inverse_coercive hαB hB)
    (isSelfAdjoint_inverse_of_coercive hαB hB hSymmB) (inv_pos.mpr hc₂)).2 (fun x ↦ (h x).1) u
  rw [hinvA.inverse_inverse, hinvB.inverse_inverse, inv_inv] at h1 h2; exact ⟨h1, h2⟩

end OperatorAPI

/-! ### 2. Dirichlet-to-Neumann Schur Complement and Variational Splitting -/

section HarmonicDef

variable {V_I : Type*} [NormedAddCommGroup V_I] [InnerProductSpace ℝ V_I]
variable {V_G : Type*} [NormedAddCommGroup V_G] [InnerProductSpace ℝ V_G]

/-- Harmonic extension operator `H = -A_II⁻¹ ∘L A_IG : V_G →L[ℝ] V_I`. -/
def harmonicExtension (A_II : V_I →L[ℝ] V_I) (A_IG : V_G →L[ℝ] V_I) : V_G →L[ℝ] V_I :=
  -(A_II.inverse ∘L A_IG)

/-- Definitional unfolding of `harmonicExtension`. -/
theorem harmonicExtension_def (A_II : V_I →L[ℝ] V_I) (A_IG : V_G →L[ℝ] V_I) :
    harmonicExtension A_II A_IG = -(A_II.inverse ∘L A_IG) := by rfl

/-- Evaluation formula `harmonicExtension A_II A_IG u_G = -A_II.inverse (A_IG u_G)`. -/
@[simp, grind =]
theorem harmonicExtension_apply (A_II : V_I →L[ℝ] V_I) (A_IG : V_G →L[ℝ] V_I) (u_G : V_G) :
    harmonicExtension A_II A_IG u_G = -A_II.inverse (A_IG u_G) := by rfl

end HarmonicDef

section SchurComplement

variable {V_I : Type*} [NormedAddCommGroup V_I] [InnerProductSpace ℝ V_I] [CompleteSpace V_I]
variable {V_G : Type*} [NormedAddCommGroup V_G] [InnerProductSpace ℝ V_G] [CompleteSpace V_G]

/-- Dirichlet-to-Neumann Schur complement `S = A_GG - A_IG^* ∘L A_II⁻¹ ∘L A_IG`. -/
def dirichletToNeumannSchur (A_II : V_I →L[ℝ] V_I) (A_IG : V_G →L[ℝ] V_I)
    (A_GG : V_G →L[ℝ] V_G) : V_G →L[ℝ] V_G := A_GG - A_IG.adjoint ∘L A_II.inverse ∘L A_IG

/-- Definitional unfolding of `dirichletToNeumannSchur`. -/
theorem dirichletToNeumannSchur_def (A_II : V_I →L[ℝ] V_I) (A_IG : V_G →L[ℝ] V_I)
    (A_GG : V_G →L[ℝ] V_G) :
    dirichletToNeumannSchur A_II A_IG A_GG = A_GG - A_IG.adjoint ∘L A_II.inverse ∘L A_IG := by rfl

/-- Evaluation formula for `dirichletToNeumannSchur`. -/
@[simp, grind =]
theorem dirichletToNeumannSchur_apply (A_II : V_I →L[ℝ] V_I) (A_IG : V_G →L[ℝ] V_I)
    (A_GG : V_G →L[ℝ] V_G) (u_G : V_G) : dirichletToNeumannSchur A_II A_IG A_GG u_G =
      A_GG u_G - A_IG.adjoint (A_II.inverse (A_IG u_G)) := by rfl

/-- Block quadratic energy form `⟪A_II u_I + A_IG u_G, u_I⟫_ℝ + ⟪A_IG^* u_I + A_GG u_G, u_G⟫_ℝ`. -/
def blockEnergyForm (A_II : V_I →L[ℝ] V_I) (A_IG : V_G →L[ℝ] V_I)
    (A_GG : V_G →L[ℝ] V_G) (u_I : V_I) (u_G : V_G) : ℝ :=
  ⟪A_II u_I + A_IG u_G, u_I⟫_ℝ + ⟪A_IG.adjoint u_I + A_GG u_G, u_G⟫_ℝ

/-- Definitional unfolding of `blockEnergyForm`. -/
theorem blockEnergyForm_def (A_II : V_I →L[ℝ] V_I) (A_IG : V_G →L[ℝ] V_I)
    (A_GG : V_G →L[ℝ] V_G) (u_I : V_I) (u_G : V_G) : blockEnergyForm A_II A_IG A_GG u_I u_G =
      ⟪A_II u_I + A_IG u_G, u_I⟫_ℝ + ⟪A_IG.adjoint u_I + A_GG u_G, u_G⟫_ℝ := by rfl

/-- Evaluating `blockEnergyForm` at `u_I = 0` yields `⟪A_GG u_G, u_G⟫_ℝ`. -/
@[simp, grind =]
theorem blockEnergyForm_zero_left (A_II : V_I →L[ℝ] V_I) (A_IG : V_G →L[ℝ] V_I)
    (A_GG : V_G →L[ℝ] V_G) (u_G : V_G) :
    blockEnergyForm A_II A_IG A_GG 0 u_G = ⟪A_GG u_G, u_G⟫_ℝ := by simp [blockEnergyForm_def]

/-- Evaluating `blockEnergyForm` at `u_G = 0` yields `⟪A_II u_I, u_I⟫_ℝ`. -/
@[simp, grind =]
theorem blockEnergyForm_zero_right (A_II : V_I →L[ℝ] V_I) (A_IG : V_G →L[ℝ] V_I)
    (A_GG : V_G →L[ℝ] V_G) (u_I : V_I) :
    blockEnergyForm A_II A_IG A_GG u_I 0 = ⟪A_II u_I, u_I⟫_ℝ := by simp [blockEnergyForm_def]

/-- Block coercivity on `V_I × V_G` implies `α`-coercivity of the interior block `A_II`. -/
theorem isCoercive_interior_of_blockCoercive {A_II : V_I →L[ℝ] V_I} {A_IG : V_G →L[ℝ] V_I}
    {A_GG : V_G →L[ℝ] V_G} {α : ℝ} (hcoer : ∀ (u_I : V_I) (u_G : V_G),
      α * (‖u_I‖ ^ 2 + ‖u_G‖ ^ 2) ≤ blockEnergyForm A_II A_IG A_GG u_I u_G) (u_I : V_I) :
    α * ‖u_I‖ ^ 2 ≤ ⟪A_II u_I, u_I⟫_ℝ := by simpa [blockEnergyForm_zero_right] using hcoer u_I 0

/-- Exact Pythagorean splitting of `blockEnergyForm` into Schur and interior energies. -/
theorem blockEnergyForm_pythagorean {A_II : V_I →L[ℝ] V_I} {A_IG : V_G →L[ℝ] V_I}
    {A_GG : V_G →L[ℝ] V_G} {α : ℝ} (hα : 0 < α) (hSymmII : IsSelfAdjoint A_II)
    (hcoer : ∀ (u_I : V_I) (u_G : V_G),
      α * (‖u_I‖ ^ 2 + ‖u_G‖ ^ 2) ≤ blockEnergyForm A_II A_IG A_GG u_I u_G)
    (u_I : V_I) (u_G : V_G) : blockEnergyForm A_II A_IG A_GG u_I u_G =
      ⟪dirichletToNeumannSchur A_II A_IG A_GG u_G, u_G⟫_ℝ +
        ⟪A_II (u_I - harmonicExtension A_II A_IG u_G),
          u_I - harmonicExtension A_II A_IG u_G⟫_ℝ := by
  set z : V_I := A_II.inverse (A_IG u_G)
  have hAz : A_II z = A_IG u_G := (isInvertible_of_coercive hα
    (isCoercive_interior_of_blockCoercive hcoer)).self_apply_inverse _
  rw [show u_I - harmonicExtension A_II A_IG u_G = u_I + z by
      rw [harmonicExtension_apply, sub_neg_eq_add],
    dirichletToNeumannSchur_apply, blockEnergyForm_def]
  simp only [map_add, inner_add_left, inner_add_right, inner_sub_left, hAz,
    show ⟪A_II u_I, z⟫_ℝ = ⟪A_IG.adjoint u_I, u_G⟫_ℝ by
      rw [selfAdjoint_inner hSymmII u_I z, hAz, real_inner_comm, ← A_IG.adjoint_inner_left],
    show ⟪A_IG u_G, z⟫_ℝ = ⟪A_IG.adjoint z, u_G⟫_ℝ by
      rw [real_inner_comm, ← A_IG.adjoint_inner_left]]; ring

/-- **Dirichlet-to-Neumann Schur Complement SPD Theorem.** -/
theorem dirichletToNeumann_schurComplement_spd {A_II : V_I →L[ℝ] V_I} {A_IG : V_G →L[ℝ] V_I}
    {A_GG : V_G →L[ℝ] V_G} {α : ℝ} (hα : 0 < α)
    (hSymmII : IsSelfAdjoint A_II) (hSymmGG : IsSelfAdjoint A_GG)
    (hcoer : ∀ (u_I : V_I) (u_G : V_G),
      α * (‖u_I‖ ^ 2 + ‖u_G‖ ^ 2) ≤ blockEnergyForm A_II A_IG A_GG u_I u_G) :
    IsSelfAdjoint (dirichletToNeumannSchur A_II A_IG A_GG) ∧
      ((∀ u_G : V_G, α * ‖u_G‖ ^ 2 ≤ ⟪dirichletToNeumannSchur A_II A_IG A_GG u_G, u_G⟫_ℝ) ∧
        IsCoercive (opForm (dirichletToNeumannSchur A_II A_IG A_GG))) ∧
      (∀ (u_I : V_I) (u_G : V_G), blockEnergyForm A_II A_IG A_GG u_I u_G =
          ⟪dirichletToNeumannSchur A_II A_IG A_GG u_G, u_G⟫_ℝ +
            ⟪A_II (u_I - harmonicExtension A_II A_IG u_G),
              u_I - harmonicExtension A_II A_IG u_G⟫_ℝ) ∧
      ((∀ u_G : V_G,
          IsLeast {e : ℝ | ∃ u_I : V_I, blockEnergyForm A_II A_IG A_GG u_I u_G = e}
            ⟪dirichletToNeumannSchur A_II A_IG A_GG u_G, u_G⟫_ℝ) ∧
        (∀ (u_I : V_I) (u_G : V_G), blockEnergyForm A_II A_IG A_GG u_I u_G =
              ⟪dirichletToNeumannSchur A_II A_IG A_GG u_G, u_G⟫_ℝ ↔
            u_I = harmonicExtension A_II A_IG u_G) ∧
        (∀ (f_I : V_I) (f_G : V_G) (u_I : V_I) (u_G : V_G),
          (A_II u_I + A_IG u_G = f_I ∧ A_IG.adjoint u_I + A_GG u_G = f_G) ↔
            (dirichletToNeumannSchur A_II A_IG A_GG u_G = f_G - A_IG.adjoint (A_II.inverse f_I) ∧
              u_I = A_II.inverse (f_I - A_IG u_G)))) := by
  have hII := isCoercive_interior_of_blockCoercive hcoer
  have hinvII := isInvertible_of_coercive hα hII
  have hSymmS : IsSelfAdjoint (dirichletToNeumannSchur A_II A_IG A_GG) := by
    rw [dirichletToNeumannSchur_def]; exact hSymmGG.sub (((ContinuousLinearMap.isPositive_iff'
      A_II.inverse).mpr ⟨isSelfAdjoint_inverse_of_coercive hα hII hSymmII, nonneg_of_coercive
        (div_pos hα (sq_pos_of_pos (max_norm_pos A_II))) (inverse_coercive hα hII)⟩).adjoint_conj
      A_IG).isSelfAdjoint
  have hScoer : ∀ u_G : V_G,
      α * ‖u_G‖ ^ 2 ≤ ⟪dirichletToNeumannSchur A_II A_IG A_GG u_G, u_G⟫_ℝ := fun u_G ↦ by
    have hpy := blockEnergyForm_pythagorean hα hSymmII hcoer (harmonicExtension A_II A_IG u_G) u_G
    rw [sub_self, map_zero, inner_zero_left, add_zero] at hpy
    exact (by nlinarith [sq_nonneg ‖harmonicExtension A_II A_IG u_G‖] :
      α * ‖u_G‖ ^ 2 ≤ α * (‖harmonicExtension A_II A_IG u_G‖ ^ 2 + ‖u_G‖ ^ 2)).trans
        (hpy ▸ hcoer (harmonicExtension A_II A_IG u_G) u_G)
  refine ⟨hSymmS, ⟨hScoer, isCoercive_opForm hα hScoer⟩,
    blockEnergyForm_pythagorean hα hSymmII hcoer, fun u_G ↦ ⟨⟨harmonicExtension A_II A_IG u_G, by
      rw [blockEnergyForm_pythagorean hα hSymmII hcoer, sub_self, map_zero, inner_zero_left,
        add_zero]⟩, fun _ hmem ↦ by
      rcases hmem with ⟨u_I, rfl⟩; rw [blockEnergyForm_pythagorean hα hSymmII hcoer]
      linarith [nonneg_of_coercive hα hII (u_I - harmonicExtension A_II A_IG u_G)]⟩,
    fun u_I u_G ↦ ⟨fun heq ↦ by
      by_contra hne; have hp := (isCoercive_opForm hα hII).apply_self_pos (sub_ne_zero.mpr hne)
      rw [blockEnergyForm_pythagorean hα hSymmII hcoer] at heq; rw [opForm_apply] at hp; linarith,
      fun h ↦ by rw [blockEnergyForm_pythagorean hα hSymmII hcoer, h, sub_self, map_zero,
        inner_zero_left, add_zero]⟩, fun f_I f_G u_I u_G ↦ ⟨fun ⟨h1, h2⟩ ↦ by
      have huI : u_I = A_II.inverse (f_I - A_IG u_G) := by
        rw [← eq_sub_of_add_eq h1, hinvII.inverse_apply_self]
      refine ⟨?_, huI⟩; rw [dirichletToNeumannSchur_apply, ← h2, huI, map_sub, map_sub]; abel,
      fun ⟨hS, huI⟩ ↦ ⟨by rw [huI, hinvII.self_apply_inverse, sub_add_cancel], by
        rw [huI, map_sub, map_sub]; rw [dirichletToNeumannSchur_apply, eq_sub_iff_add_eq] at hS
        rw [← hS]; abel⟩⟩⟩

/-- Unique solvability of the coupled coercive block system on `V_I × V_G`. -/
theorem blockSystem_existsUnique_of_coercive
    {A_II : V_I →L[ℝ] V_I} {A_IG : V_G →L[ℝ] V_I} {A_GG : V_G →L[ℝ] V_G} {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ (u_I : V_I) (u_G : V_G),
      α * (‖u_I‖ ^ 2 + ‖u_G‖ ^ 2) ≤ blockEnergyForm A_II A_IG A_GG u_I u_G)
    (f_I : V_I) (f_G : V_G) :
    ∃! u : V_I × V_G, A_II u.1 + A_IG u.2 = f_I ∧ A_IG.adjoint u.1 + A_GG u.2 = f_G := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ V_I V_G
  let Ablk : WithLp 2 (V_I × V_G) →L[ℝ] WithLp 2 (V_I × V_G) :=
    ContinuousLinearMap.blockOp A_II A_IG A_IG.adjoint A_GG
  have hinv := isInvertible_of_coercive (A := Ablk) hα fun x ↦ by
    rw [WithLp.prod_inner_apply, ContinuousLinearMap.blockOp_apply,
      WithLp.prod_norm_sq_eq_of_L2]
    exact hcoer (WithLp.ofLp x).1 (WithLp.ofLp x).2
  let rhs : WithLp 2 (V_I × V_G) := e.symm (f_I, f_G)
  refine ⟨e (Ablk.inverse rhs),
    by simpa [Ablk, e, rhs, Prod.ext_iff] using congr_arg e (hinv.self_apply_inverse rhs),
    fun u hu ↦ ?_⟩
  have hAu : Ablk (e.symm u) = rhs := by
    apply e.injective; simpa [Ablk, e, rhs, Prod.ext_iff] using hu
  simpa [e, hinv.inverse_apply_self] using congr_arg e (congr_arg Ablk.inverse hAu)

end SchurComplement

/-! ### 3. Neumann–Neumann, BDDC, FETI-DP, and Partition-of-Unity Scaling -/

section BDDCDefs

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
variable (W_hat : Submodule ℝ W) [CompleteSpace W_hat]

/-- Assembled continuous trace Schur operator `S_hat = ι^* ∘L S ∘L ι : W_hat →L[ℝ] W_hat`. -/
def assembledSchur (S : W →L[ℝ] W) : W_hat →L[ℝ] W_hat :=
  W_hat.subtypeL.adjoint ∘L S ∘L W_hat.subtypeL

/-- Definitional unfolding of `assembledSchur`. -/
theorem assembledSchur_def (S : W →L[ℝ] W) :
    assembledSchur W_hat S = W_hat.subtypeL.adjoint ∘L S ∘L W_hat.subtypeL := by rfl

/-- Evaluation formula for `assembledSchur`. -/
@[simp, grind =]
theorem assembledSchur_apply (S : W →L[ℝ] W) (u : W_hat) :
    assembledSchur W_hat S u = W_hat.subtypeL.adjoint (S (W_hat.subtypeL u)) := by rfl

/-- Quadratic/bilinear pairing identity for `assembledSchur`. -/
theorem inner_assembledSchur (S : W →L[ℝ] W) (u v : W_hat) :
    ⟪assembledSchur W_hat S u, v⟫_ℝ = ⟪S (W_hat.subtypeL u), W_hat.subtypeL v⟫_ℝ := by
  rw [assembledSchur_apply, W_hat.subtypeL.adjoint_inner_left]

/-- `assembledSchur W_hat S` inherits coercivity with the same constant `α_S`. -/
theorem assembledSchur_coercive {S : W →L[ℝ] W} {α_S : ℝ}
    (hS : ∀ w : W, α_S * ‖w‖ ^ 2 ≤ ⟪S w, w⟫_ℝ) (u : W_hat) :
    α_S * ‖u‖ ^ 2 ≤ ⟪assembledSchur W_hat S u, u⟫_ℝ := by
  rw [inner_assembledSchur, ← Submodule.norm_coe]; exact hS (W_hat.subtypeL u)

/-- Inverse BDDC / Neumann–Neumann preconditioner `M_BDDC⁻¹ = E_D ∘L S⁻¹ ∘L E_D^*`. -/
def bddcPrecondInv (S : W →L[ℝ] W) (E_D : W →L[ℝ] W_hat) : W_hat →L[ℝ] W_hat :=
  E_D ∘L S.inverse ∘L E_D.adjoint

/-- Definitional unfolding of `bddcPrecondInv`. -/
theorem bddcPrecondInv_def (S : W →L[ℝ] W) (E_D : W →L[ℝ] W_hat) :
    bddcPrecondInv W_hat S E_D = E_D ∘L S.inverse ∘L E_D.adjoint := by rfl

/-- Evaluation formula for `bddcPrecondInv`. -/
@[simp, grind =]
theorem bddcPrecondInv_apply (S : W →L[ℝ] W) (E_D : W →L[ℝ] W_hat) (r : W_hat) :
    bddcPrecondInv W_hat S E_D r = E_D (S.inverse (E_D.adjoint r)) := by rfl

/-- Pairing identity for `bddcPrecondInv`. -/
theorem inner_bddcPrecondInv (S : W →L[ℝ] W) (E_D : W →L[ℝ] W_hat) (r r' : W_hat) :
    ⟪bddcPrecondInv W_hat S E_D r, r'⟫_ℝ = ⟪S.inverse (E_D.adjoint r), E_D.adjoint r'⟫_ℝ := by
  rw [bddcPrecondInv_apply, ← E_D.adjoint_inner_right]

/-- Primal BDDC preconditioner `M_BDDC := (E_D ∘L S⁻¹ ∘L E_D^*)⁻¹`. -/
def bddcPrecond (S : W →L[ℝ] W) (E_D : W →L[ℝ] W_hat) : W_hat →L[ℝ] W_hat :=
  (bddcPrecondInv W_hat S E_D).inverse

/-- Definitional unfolding of `bddcPrecond`. -/
theorem bddcPrecond_def (S : W →L[ℝ] W) (E_D : W →L[ℝ] W_hat) :
    bddcPrecond W_hat S E_D = (bddcPrecondInv W_hat S E_D).inverse := by rfl

end BDDCDefs

section FETIDefs

variable {W M : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
variable [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]

/-- Dual-primal FETI-DP operator `F = B ∘L S⁻¹ ∘L B^* : M →L[ℝ] M`. -/
def fetiDualSchur (S : W →L[ℝ] W) (B : W →L[ℝ] M) : M →L[ℝ] M := B ∘L S.inverse ∘L B.adjoint

/-- Definitional unfolding of `fetiDualSchur`. -/
theorem fetiDualSchur_def (S : W →L[ℝ] W) (B : W →L[ℝ] M) :
    fetiDualSchur S B = B ∘L S.inverse ∘L B.adjoint := by rfl

/-- Evaluation formula for `fetiDualSchur`. -/
@[simp, grind =]
theorem fetiDualSchur_apply (S : W →L[ℝ] W) (B : W →L[ℝ] M) (μ : M) :
    fetiDualSchur S B μ = B (S.inverse (B.adjoint μ)) := by rfl

/-- Pairing identity for `fetiDualSchur`. -/
theorem inner_fetiDualSchur (S : W →L[ℝ] W) (B : W →L[ℝ] M) (μ ν : M) :
    ⟪fetiDualSchur S B μ, ν⟫_ℝ = ⟪S.inverse (B.adjoint μ), B.adjoint ν⟫_ℝ := by
  rw [fetiDualSchur_apply, ← B.adjoint_inner_right]

/-- FETI-DP Dirichlet preconditioner `M_FETI⁻¹ = Q_D^* ∘L S ∘L Q_D : M →L[ℝ] M`. -/
def fetiDirichletPrecond (S : W →L[ℝ] W) (Q_D : M →L[ℝ] W) : M →L[ℝ] M := Q_D.adjoint ∘L S ∘L Q_D

/-- Definitional unfolding of `fetiDirichletPrecond`. -/
theorem fetiDirichletPrecond_def (S : W →L[ℝ] W) (Q_D : M →L[ℝ] W) :
    fetiDirichletPrecond S Q_D = Q_D.adjoint ∘L S ∘L Q_D := by rfl

/-- Evaluation formula for `fetiDirichletPrecond`. -/
@[simp, grind =]
theorem fetiDirichletPrecond_apply (S : W →L[ℝ] W) (Q_D : M →L[ℝ] W) (μ : M) :
    fetiDirichletPrecond S Q_D μ = Q_D.adjoint (S (Q_D μ)) := by rfl

/-- Pairing identity for `fetiDirichletPrecond`. -/
theorem inner_fetiDirichletPrecond (S : W →L[ℝ] W) (Q_D : M →L[ℝ] W) (μ ν : M) :
    ⟪fetiDirichletPrecond S Q_D μ, ν⟫_ℝ = ⟪S (Q_D μ), Q_D ν⟫_ℝ := by
  rw [fetiDirichletPrecond_apply, Q_D.adjoint_inner_left]

end FETIDefs

section BalancingAveragingDef

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Weighted averaging projection `E_D = ∑ i ∈ s, δ_i ∘L E_i : W →L[ℝ] W_hat`. -/
def balancedAveraging {ι : Type*} {W_hat : Submodule ℝ W} (s : Finset ι)
    (E : ι → (W →L[ℝ] W_hat)) (δ : ι → (W_hat →L[ℝ] W_hat)) : W →L[ℝ] W_hat :=
  ∑ i ∈ s, δ i ∘L E i

/-- Definitional unfolding of `balancedAveraging`. -/
theorem balancedAveraging_def {ι : Type*} {W_hat : Submodule ℝ W} (s : Finset ι)
    (E : ι → (W →L[ℝ] W_hat)) (δ : ι → (W_hat →L[ℝ] W_hat)) :
    balancedAveraging s E δ = ∑ i ∈ s, δ i ∘L E i := by rfl

/-- Pointwise evaluation formula for `balancedAveraging`. -/
@[simp, grind =]
theorem balancedAveraging_apply {ι : Type*} {W_hat : Submodule ℝ W} (s : Finset ι)
    (E : ι → (W →L[ℝ] W_hat)) (δ : ι → (W_hat →L[ℝ] W_hat)) (w : W) :
    balancedAveraging s E δ w = ∑ i ∈ s, δ i (E i w) := by
  rw [balancedAveraging_def, FunLike.coe_sum, Finset.sum_apply]; rfl

/-- Partition-of-unity consistency: `∑ δ_i = id` and `E_i ∘ ι = id` yield `E_D ∘ ι = id`. -/
theorem balancedAveraging_proj {ι : Type*} (W_hat : Submodule ℝ W) (s : Finset ι)
    (E : ι → (W →L[ℝ] W_hat)) (δ : ι → (W_hat →L[ℝ] W_hat))
    (hδ : ∑ i ∈ s, δ i = ContinuousLinearMap.id ℝ W_hat)
    (hE : ∀ i ∈ s, ∀ u : W_hat, E i (W_hat.subtypeL u) = u) (u : W_hat) :
    balancedAveraging s E δ (W_hat.subtypeL u) = u := by
  rw [balancedAveraging_apply, Finset.sum_congr rfl fun i hi ↦ by rw [hE i hi u],
    ← Finset.sum_apply, ← FunLike.coe_sum, hδ, ContinuousLinearMap.id_apply]

end BalancingAveragingDef

section NeumannNeumannTheorems

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

private lemma inner_sum_le_sq_sum_sqrt {ι : Type*} {S : W →L[ℝ] W}
    (hSymmS : IsSelfAdjoint S) (hSnonneg : ∀ w : W, 0 ≤ ⟪S w, w⟫_ℝ) (s : Finset ι) (v : ι → W) :
    ⟪S (∑ i ∈ s, v i), ∑ i ∈ s, v i⟫_ℝ ≤ (∑ i ∈ s, Real.sqrt ⟪S (v i), v i⟫_ℝ) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; set x := v a; set y := ∑ i ∈ s, v i
    have hexp : ⟪S (x + y), x + y⟫_ℝ = ⟪S x, x⟫_ℝ + 2 * ⟪S x, y⟫_ℝ + ⟪S y, y⟫_ℝ := by
      simp only [map_add, inner_add_left, inner_add_right, selfAdjoint_inner hSymmS y x]; ring
    have hcross : ⟪S x, y⟫_ℝ ≤ Real.sqrt ⟪S x, x⟫_ℝ * Real.sqrt ⟪S y, y⟫_ℝ := by
      rw [← Real.sqrt_mul (hSnonneg x)]
      exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm ▸
        Real.sqrt_le_sqrt (sq_inner_le_mul_of_nonneg hSymmS hSnonneg x y))
    have hSy : Real.sqrt ⟪S y, y⟫_ℝ ≤ ∑ i ∈ s, Real.sqrt ⟪S (v i), v i⟫_ℝ :=
      (Real.sqrt_le_sqrt ih).trans
        (by rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)])
    have hsq := add_sq (Real.sqrt ⟪S x, x⟫_ℝ) (∑ i ∈ s, Real.sqrt ⟪S (v i), v i⟫_ℝ)
    rw [Real.sq_sqrt (hSnonneg x)] at hsq; nlinarith [Real.sqrt_nonneg ⟪S x, x⟫_ℝ]

/-- Energy stability bound for balanced averaging over a finite family of subdomain weights. -/
theorem balancedAveraging_energy_bound {ι : Type*} (W_hat : Submodule ℝ W)
    {S : W →L[ℝ] W} (hSymmS : IsSelfAdjoint S) (hSnonneg : ∀ w : W, 0 ≤ ⟪S w, w⟫_ℝ)
    (s : Finset ι) (E : ι → (W →L[ℝ] W_hat)) (δ : ι → (W_hat →L[ℝ] W_hat))
    (ω_i : ι → ℝ) (hωi : ∀ i ∈ s, 0 ≤ ω_i i)
    (hstab : ∀ i ∈ s, ∀ w : W,
      ⟪S (W_hat.subtypeL (δ i (E i w))), W_hat.subtypeL (δ i (E i w))⟫_ℝ ≤ ω_i i * ⟪S w, w⟫_ℝ)
    (w : W) : ⟪S (W_hat.subtypeL (balancedAveraging s E δ w)),
        W_hat.subtypeL (balancedAveraging s E δ w)⟫_ℝ ≤
      (∑ i ∈ s, Real.sqrt (ω_i i)) ^ 2 * ⟪S w, w⟫_ℝ := by
  have h1 := inner_sum_le_sq_sum_sqrt hSymmS hSnonneg s (fun i ↦ W_hat.subtypeL (δ i (E i w)))
  rw [← map_sum, ← balancedAveraging_apply s E δ w] at h1
  have hs : ∑ i ∈ s, Real.sqrt ⟪S (W_hat.subtypeL (δ i (E i w))),
      W_hat.subtypeL (δ i (E i w))⟫_ℝ ≤ (∑ i ∈ s, Real.sqrt (ω_i i)) * Real.sqrt ⟪S w, w⟫_ℝ :=
    (Finset.sum_le_sum fun i hi ↦ by
      rw [← Real.sqrt_mul (hωi i hi)]; exact Real.sqrt_le_sqrt (hstab i hi w)).trans_eq
      (Finset.sum_mul _ _ _).symm
  exact h1.trans (((sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
    (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr
      hs).trans_eq (by rw [mul_pow, Real.sq_sqrt (hSnonneg w)]))

/-- Partition-of-unity energy splitting: `∑ δ_i = id` gives
`⟪S w, w⟫ ≤ s.card * ∑ ⟪S (δ_i w), δ_i w⟫`. -/
theorem partitionOfUnity_energy_splitting {ι : Type*} {S : W →L[ℝ] W}
    (hSymmS : IsSelfAdjoint S) (hSnonneg : ∀ w : W, 0 ≤ ⟪S w, w⟫_ℝ)
    (s : Finset ι) (δ : ι → (W →L[ℝ] W))
    (hδ : ∑ i ∈ s, δ i = ContinuousLinearMap.id ℝ W) (w : W) :
    ⟪S w, w⟫_ℝ ≤ (s.card : ℝ) * ∑ i ∈ s, ⟪S (δ i w), δ i w⟫_ℝ := by
  have h1 := inner_sum_le_sq_sum_sqrt hSymmS hSnonneg s (fun i ↦ δ i w)
  rw [show ∑ i ∈ s, δ i w = w by rw [← Finset.sum_apply, ← FunLike.coe_sum, hδ]; simp] at h1
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i ↦ Real.sqrt ⟪S (δ i w), δ i w⟫_ℝ)
  rw [Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hSnonneg (δ i w))] at hcs; exact h1.trans hcs

/-- Dual BDDC spectral equivalence:
`⟪S_hat⁻¹ r, r⟫_ℝ ≤ ⟪M_BDDC_inv r, r⟫_ℝ ≤ ω * ⟪S_hat⁻¹ r, r⟫_ℝ`. -/
theorem bddcPrecondInv_spectralBounds (W_hat : Submodule ℝ W) [CompleteSpace W_hat]
    {S : W →L[ℝ] W} {α_S : ℝ} (hαS : 0 < α_S) (hS : ∀ w : W, α_S * ‖w‖ ^ 2 ≤ ⟪S w, w⟫_ℝ)
    (hSymmS : IsSelfAdjoint S) {E_D : W →L[ℝ] W_hat}
    (hED_proj : ∀ u : W_hat, E_D (W_hat.subtypeL u) = u) {ω : ℝ} (hω : 1 ≤ ω)
    (hED_stab : ∀ w : W,
      ⟪S (W_hat.subtypeL (E_D w)), W_hat.subtypeL (E_D w)⟫_ℝ ≤ ω * ⟪S w, w⟫_ℝ) (r : W_hat) :
    ⟪(assembledSchur W_hat S).inverse r, r⟫_ℝ ≤ ⟪bddcPrecondInv W_hat S E_D r, r⟫_ℝ ∧
      ⟪bddcPrecondInv W_hat S E_D r, r⟫_ℝ ≤ ω * ⟪(assembledSchur W_hat S).inverse r, r⟫_ℝ := by
  have hSnn := nonneg_of_coercive hαS hS
  set u := (assembledSchur W_hat S).inverse r; set z := S.inverse (E_D.adjoint r)
  have hShatu : assembledSchur W_hat S u = r :=
    (isInvertible_of_coercive hαS (assembledSchur_coercive W_hat hS)).self_apply_inverse r
  have hSz : S z = E_D.adjoint r := (isInvertible_of_coercive hαS hS).self_apply_inverse _
  have hShat_eq :
      ⟪(assembledSchur W_hat S).inverse r, r⟫_ℝ = ⟪S (W_hat.subtypeL u), W_hat.subtypeL u⟫_ℝ := by
    change ⟪u, r⟫_ℝ = _; rw [← hShatu, real_inner_comm, inner_assembledSchur]
  have hM_eq : ⟪bddcPrecondInv W_hat S E_D r, r⟫_ℝ = ⟪S z, z⟫_ℝ := by
    rw [inner_bddcPrecondInv, hSz, real_inner_comm]
  refine ⟨?_, ?_⟩
  · have hcs := sq_inner_le_mul_of_nonneg hSymmS hSnn z (W_hat.subtypeL u)
    rw [show ⟪S z, W_hat.subtypeL u⟫_ℝ = ⟪(assembledSchur W_hat S).inverse r, r⟫_ℝ by
      rw [hSz, E_D.adjoint_inner_left, hED_proj u, real_inner_comm], ← hM_eq, ← hShat_eq] at hcs
    rcases eq_or_lt_of_le (hShat_eq ▸ hSnn (W_hat.subtypeL u)) with h0 | _
    · rw [← h0, hM_eq]; exact hSnn z
    · nlinarith
  · have hcs := sq_inner_le_mul_of_nonneg hSymmS hSnn (W_hat.subtypeL u) (W_hat.subtypeL (E_D z))
    rw [show ⟪S (W_hat.subtypeL u), W_hat.subtypeL (E_D z)⟫_ℝ = ⟪bddcPrecondInv W_hat S E_D r,
        r⟫_ℝ by rw [← inner_assembledSchur, hShatu, ← E_D.adjoint_inner_left, ← hSz, hM_eq],
      ← hShat_eq] at hcs
    have hle := hcs.trans (mul_le_mul_of_nonneg_left (hED_stab z) (hShat_eq ▸ hSnn _))
    rw [← hM_eq] at hle
    rcases eq_or_lt_of_le (hM_eq ▸ hSnn z) with h0 | _
    · rw [← h0]; exact mul_nonneg (zero_le_one.trans hω) (hShat_eq ▸ hSnn _)
    · nlinarith

/-- Primal BDDC spectral equivalence and Rayleigh condition-number bound `≤ ω`. -/
theorem bddcPrecond_spectralBounds (W_hat : Submodule ℝ W) [CompleteSpace W_hat]
    {S : W →L[ℝ] W} {α_S : ℝ} (hαS : 0 < α_S) (hS : ∀ w : W, α_S * ‖w‖ ^ 2 ≤ ⟪S w, w⟫_ℝ)
    (hSymmS : IsSelfAdjoint S) {E_D : W →L[ℝ] W_hat}
    (hED_proj : ∀ u : W_hat, E_D (W_hat.subtypeL u) = u) {ω : ℝ} (hω : 1 ≤ ω)
    (hED_stab : ∀ w : W,
      ⟪S (W_hat.subtypeL (E_D w)), W_hat.subtypeL (E_D w)⟫_ℝ ≤ ω * ⟪S w, w⟫_ℝ) :
    (∀ u : W_hat, ⟪bddcPrecond W_hat S E_D u, u⟫_ℝ ≤ ⟪assembledSchur W_hat S u, u⟫_ℝ ∧
        ⟪assembledSchur W_hat S u, u⟫_ℝ ≤ ω * ⟪bddcPrecond W_hat S E_D u, u⟫_ℝ) ∧
      genCondNumber (bddcPrecond W_hat S E_D) (assembledSchur W_hat S) ≤ ω := by
  have hShat_coer := assembledSchur_coercive W_hat hS
  set α_Mi := α_S / (max ‖assembledSchur W_hat S‖ 1) ^ 2
  have hαMi : 0 < α_Mi := div_pos hαS (sq_pos_of_pos (max_norm_pos (assembledSchur W_hat S)))
  have hMi_coer : ∀ r : W_hat, α_Mi * ‖r‖ ^ 2 ≤ ⟪bddcPrecondInv W_hat S E_D r, r⟫_ℝ := fun r ↦
    (inverse_coercive hαS hShat_coer r).trans
      (bddcPrecondInv_spectralBounds W_hat hαS hS hSymmS hED_proj hω hED_stab r).1
  have hM_coer := inverse_coercive hαMi hMi_coer; have hωp : 0 < ω := zero_lt_one.trans_le hω
  have hprimal : ∀ u : W_hat,
      1 * ⟪bddcPrecond W_hat S E_D u, u⟫_ℝ ≤ ⟪assembledSchur W_hat S u, u⟫_ℝ ∧
        ⟪assembledSchur W_hat S u, u⟫_ℝ ≤ ω * ⟪bddcPrecond W_hat S E_D u, u⟫_ℝ := by
    rw [bddcPrecond_def]
    refine (spectralEquiv_inverse_iff hαS hShat_coer (hSymmS.adjoint_conj W_hat.subtypeL)
      (div_pos hαMi (sq_pos_of_pos (max_norm_pos (bddcPrecondInv W_hat S E_D)))) hM_coer
      (isSelfAdjoint_inverse_of_coercive hαMi hMi_coer
        ((isSelfAdjoint_inverse_of_coercive hαS hS hSymmS).conj_adjoint E_D))
      zero_lt_one hωp).mpr fun r ↦ ?_
    have hb := bddcPrecondInv_spectralBounds W_hat hαS hS hSymmS hED_proj hω hED_stab r
    have hinv_Mi := isInvertible_of_coercive hαMi hMi_coer
    exact ⟨(inv_mul_le_iff₀ hωp).mpr (by rw [hinv_Mi.inverse_inverse]; exact hb.2),
      by simpa [hinv_Mi.inverse_inverse] using hb.1⟩
  refine ⟨fun u ↦ ⟨by simpa using (hprimal u).1, (hprimal u).2⟩, ?_⟩
  rw [bddcPrecond_def]; simpa using genCondNumber_le_of_spectralEquiv
    (div_pos hαMi (sq_pos_of_pos (max_norm_pos (bddcPrecondInv W_hat S E_D))))
    hM_coer zero_lt_one hωp.le (fun u ↦ (hprimal u).1) (fun u ↦ (hprimal u).2)

section FETIDP

variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]

/-- Existence of a bounded right inverse `Q_D : M →L[ℝ] W` from `c * ‖μ‖ ≤ ‖B.adjoint μ‖`. -/
theorem exists_rightInverse_of_adjoint_bound (B : W →L[ℝ] M) {c : ℝ} (hc : 0 < c)
    (hB : ∀ μ : M, c * ‖μ‖ ≤ ‖B.adjoint μ‖) :
    ∃ Q_D : M →L[ℝ] W, ‖Q_D‖ ≤ c⁻¹ ∧ B ∘L Q_D = ContinuousLinearMap.id ℝ M := by
  obtain ⟨Q_D, hnorm, -, heq⟩ := LinearMap.exists_continuousLinearMap_inner_apply_eq_of_mul_norm_le
    B.adjoint.toLinearMap (LinearMap.id : M →ₗ[ℝ] M) hc hB
  exact ⟨Q_D, hnorm, ContinuousLinearMap.ext fun μ ↦
    ext_inner_right ℝ fun η ↦ (B.adjoint_inner_right (Q_D μ) η).symm.trans (heq μ η)⟩

/-- Coercivity of the FETI-DP dual Schur operator `F` given `B ∘L Q_D = id`. -/
theorem fetiDualSchur_coercive {S : W →L[ℝ] W} {α_S : ℝ} (hαS : 0 < α_S)
    (hS : ∀ w : W, α_S * ‖w‖ ^ 2 ≤ ⟪S w, w⟫_ℝ) {B : W →L[ℝ] M} {Q_D : M →L[ℝ] W}
    (hBQ : B ∘L Q_D = ContinuousLinearMap.id ℝ M) (μ : M) :
    ((α_S / (max ‖S‖ 1) ^ 2) / (max ‖Q_D‖ 1) ^ 2) * ‖μ‖ ^ 2 ≤ ⟪fetiDualSchur S B μ, μ⟫_ℝ := by
  set α_Si := α_S / (max ‖S‖ 1) ^ 2; set C := max ‖Q_D‖ 1
  have hC : 0 < C := max_norm_pos Q_D; have hαSi : 0 < α_Si :=
    div_pos hαS (sq_pos_of_pos (max_norm_pos S))
  have hnorm_adj : ‖μ‖ ≤ C * ‖B.adjoint μ‖ := by
    rcases eq_or_lt_of_le (norm_nonneg μ) with h0 | hpos
    · rw [← h0]; positivity
    · have h1 : ‖μ‖ * ‖μ‖ ≤ C * ‖B.adjoint μ‖ * ‖μ‖ := by
        have hm : ‖μ‖ * ‖μ‖ = ⟪B (Q_D μ), μ⟫_ℝ := by
          rw [← sq, ← real_inner_self_eq_norm_sq, show B (Q_D μ) = μ from congr($hBQ μ)]
        rw [hm, ← B.adjoint_inner_right]
        exact (real_inner_le_norm _ _).trans
          (by nlinarith [le_max_norm_mul Q_D μ, norm_nonneg (B.adjoint μ)])
      exact le_of_mul_le_mul_right h1 hpos
  have hsq : ‖μ‖ ^ 2 / C ^ 2 ≤ ‖B.adjoint μ‖ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hC)).mpr (by
    rw [mul_comm _ (C ^ 2), ← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC.le (norm_nonneg _))).mpr hnorm_adj)
  rw [show (α_Si / C ^ 2) * ‖μ‖ ^ 2 = α_Si * (‖μ‖ ^ 2 / C ^ 2) by ring, inner_fetiDualSchur]
  exact (mul_le_mul_of_nonneg_left hsq hαSi.le).trans (inverse_coercive hαS hS (B.adjoint μ))

/-- **FETI-DP Saddle-Point / Brezzi Equivalence**: under `B ∘L Q_D = id`, `S w + B^* μ = f,
B w = g` satisfies Brezzi's conditions and reduces equivalently to `F μ = B (S⁻¹ f) - g`. -/
theorem fetiDP_brezzi_saddlePoint {S : W →L[ℝ] W} {α_S : ℝ} (hαS : 0 < α_S)
    (hS : ∀ w : W, α_S * ‖w‖ ^ 2 ≤ ⟪S w, w⟫_ℝ) {B : W →L[ℝ] M} {Q_D : M →L[ℝ] W}
    (hBQ : B ∘L Q_D = ContinuousLinearMap.id ℝ M) (f : W) (g : M) :
    (∃! wμ : W × M, S wμ.1 + B.adjoint wμ.2 = f ∧ B wμ.1 = g) ∧
      (∀ (w : W) (μ : M), (S w + B.adjoint μ = f ∧ B w = g) ↔
        (fetiDualSchur S B μ = B (S.inverse f) - g ∧ w = S.inverse (f - B.adjoint μ))) := by
  let a := opForm S; let b := (innerSL ℝ : M →L[ℝ] StrongDual ℝ M).comp B
  let C := max ‖Q_D‖ 1; have hC : 0 < C := max_norm_pos Q_D
  have hb_infsup : b.flip.SatisfiesInfSupWith C⁻¹ := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨inv_pos.mpr hC, fun μ ↦ ?_⟩; rw [inv_mul_le_iff₀ hC]
    rcases eq_or_lt_of_le (norm_nonneg μ) with h0 | hpos
    · rw [← h0]; positivity
    · refine le_of_mul_le_mul_right ?_ hpos
      rw [show ‖μ‖ * ‖μ‖ = b.flip μ (Q_D μ) by
        change ‖μ‖ * ‖μ‖ = ⟪B (Q_D μ), μ⟫_ℝ
        rw [← sq, ← real_inner_self_eq_norm_sq, show B (Q_D μ) = μ from congr($hBQ μ)]]
      exact ((le_abs_self _).trans ((b.flip μ).le_opNorm (Q_D μ))).trans
        (by nlinarith [le_max_norm_mul Q_D μ, norm_nonneg (b.flip μ)])
  have hvar : ∀ (w : W) (μ : M), (S w + B.adjoint μ = f ∧ B w = g) ↔
      ((∀ v : W, a w v + b v μ = ⟪f, v⟫_ℝ) ∧ (∀ q : M, b w q = ⟪g, q⟫_ℝ)) := fun w μ ↦
    ⟨fun ⟨h1, h2⟩ ↦ ⟨fun v ↦ by
        change ⟪S w, v⟫_ℝ + ⟪B v, μ⟫_ℝ = ⟪f, v⟫_ℝ
        rw [← B.adjoint_inner_right, real_inner_comm (B.adjoint μ) v, ← inner_add_left, h1],
      fun q ↦ by change ⟪B w, q⟫_ℝ = ⟪g, q⟫_ℝ; rw [h2]⟩, fun ⟨h1, h2⟩ ↦
      ⟨ext_inner_right ℝ fun v ↦ by
        rw [inner_add_left, B.adjoint_inner_left, real_inner_comm (B v) μ]; exact h1 v,
      ext_inner_right ℝ fun q ↦ h2 q⟩⟩
  refine ⟨?_, fun w μ ↦ ?_⟩
  · obtain ⟨wμ, hwμ, hu⟩ := ContinuousLinearMap.existsUnique_saddlePoint hαS
      (fun v _ ↦ by rw [opForm_apply]; exact hS v) hb_infsup
      ((innerSL ℝ : W →L[ℝ] StrongDual ℝ W) f) ((innerSL ℝ : M →L[ℝ] StrongDual ℝ M) g)
    exact ⟨wμ, (hvar wμ.1 wμ.2).mpr hwμ, fun y hy ↦ hu y ((hvar y.1 y.2).mp hy)⟩
  · have hinvS := isInvertible_of_coercive hαS hS
    refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hF, hw⟩ ↦ ?_⟩
    · have hw : w = S.inverse (f - B.adjoint μ) := by
        rw [← eq_sub_of_add_eq h1, hinvS.inverse_apply_self]
      exact ⟨by rw [fetiDualSchur_apply, ← h2, hw, ← map_sub, ← map_sub, sub_sub_cancel], hw⟩
    · refine ⟨by rw [hw, hinvS.self_apply_inverse, sub_add_cancel], ?_⟩
      rw [hw, map_sub, map_sub]; rw [fetiDualSchur_apply, eq_sub_iff_add_eq] at hF; rw [← hF]; abel

/-- **Exact FETI-DP Spectral Equivalence**:
`⟪F⁻¹ μ, μ⟫_ℝ ≤ ⟪M_FETI_inv μ, μ⟫_ℝ ≤ ω' * ⟪F⁻¹ μ, μ⟫_ℝ`. -/
theorem fetiDP_spectralBounds (W_hat : Submodule ℝ W)
    {S : W →L[ℝ] W} {α_S : ℝ} (hαS : 0 < α_S) (hS : ∀ w : W, α_S * ‖w‖ ^ 2 ≤ ⟪S w, w⟫_ℝ)
    (hSymmS : IsSelfAdjoint S) {E_D : W →L[ℝ] W_hat} {B : W →L[ℝ] M} {Q_D : M →L[ℝ] W}
    (hBQ : B ∘L Q_D = ContinuousLinearMap.id ℝ M)
    (hQB : Q_D ∘L B = ContinuousLinearMap.id ℝ W - W_hat.subtypeL ∘L E_D) {ω' : ℝ}
    (h_stab' : ∀ w : W,
      ⟪S (w - W_hat.subtypeL (E_D w)), w - W_hat.subtypeL (E_D w)⟫_ℝ ≤ ω' * ⟪S w, w⟫_ℝ) (μ : M) :
    ⟪(fetiDualSchur S B).inverse μ, μ⟫_ℝ ≤ ⟪fetiDirichletPrecond S Q_D μ, μ⟫_ℝ ∧
      ⟪fetiDirichletPrecond S Q_D μ, μ⟫_ℝ ≤ ω' * ⟪(fetiDualSchur S B).inverse μ, μ⟫_ℝ := by
  have hαF : 0 < (α_S / (max ‖S‖ 1) ^ 2) / (max ‖Q_D‖ 1) ^ 2 :=
    div_pos (div_pos hαS (sq_pos_of_pos (max_norm_pos S))) (sq_pos_of_pos (max_norm_pos Q_D))
  set ν := (fetiDualSchur S B).inverse μ; set w₀ := S.inverse (B.adjoint ν)
  have hSw₀ : S w₀ = B.adjoint ν := (isInvertible_of_coercive hαS hS).self_apply_inverse _
  have hBw₀ : B w₀ = μ := by
    dsimp only [w₀]; rw [← fetiDualSchur_apply S B ν]
    exact (isInvertible_of_coercive hαF (fetiDualSchur_coercive hαS hS hBQ)).self_apply_inverse μ
  have hFinv : ⟪(fetiDualSchur S B).inverse μ, μ⟫_ℝ = ⟪S w₀, w₀⟫_ℝ := by
    change ⟪ν, μ⟫_ℝ = _; rw [← hBw₀, ← B.adjoint_inner_left, hSw₀]
  rw [hFinv, inner_fetiDirichletPrecond]; refine ⟨?_, ?_⟩
  · have horth : ⟪S w₀, Q_D μ - w₀⟫_ℝ = 0 := by
      rw [hSw₀, B.adjoint_inner_left, map_sub, show B (Q_D μ) = μ from congr($hBQ μ), hBw₀,
        sub_self, inner_zero_right]
    have hpy : ⟪S (Q_D μ), Q_D μ⟫_ℝ = ⟪S w₀, w₀⟫_ℝ + ⟪S (Q_D μ - w₀), Q_D μ - w₀⟫_ℝ := by
      conv_lhs => rw [(add_sub_cancel w₀ (Q_D μ)).symm]
      simp only [map_add, inner_add_left, inner_add_right, horth,
        show ⟪S (Q_D μ - w₀), w₀⟫_ℝ = 0 by rw [selfAdjoint_inner hSymmS, horth]]; ring
    linarith [hpy, nonneg_of_coercive hαS hS (Q_D μ - w₀)]
  · rw [show Q_D μ = w₀ - W_hat.subtypeL (E_D w₀) by
      have hQBw₀ : Q_D (B w₀) = w₀ - W_hat.subtypeL (E_D w₀) := congr($hQB w₀); rwa [hBw₀] at hQBw₀]
    exact h_stab' w₀

/-- **Kato–Szyld Complementary Projection Energy Invariance**:
`⟪S (P w), P w⟫_ℝ ≤ ω * ⟪S w, w⟫_ℝ` (`1 ≤ ω`) implies
`⟪S (w - P w), w - P w⟫_ℝ ≤ ω * ⟪S w, w⟫_ℝ` for `P = W_hat.subtypeL ∘L E_D`. -/
theorem katoSzyld_projection_energy_bound (W_hat : Submodule ℝ W)
    {S : W →L[ℝ] W} {α_S : ℝ} (hαS : 0 < α_S) (hS : ∀ w : W, α_S * ‖w‖ ^ 2 ≤ ⟪S w, w⟫_ℝ)
    (hSymmS : IsSelfAdjoint S) {E_D : W →L[ℝ] W_hat}
    (hED_proj : ∀ u : W_hat, E_D (W_hat.subtypeL u) = u) {ω : ℝ} (hω : 1 ≤ ω)
    (hED_stab : ∀ w : W,
      ⟪S (W_hat.subtypeL (E_D w)), W_hat.subtypeL (E_D w)⟫_ℝ ≤ ω * ⟪S w, w⟫_ℝ) (w : W) :
    ⟪S (w - W_hat.subtypeL (E_D w)), w - W_hat.subtypeL (E_D w)⟫_ℝ ≤ ω * ⟪S w, w⟫_ℝ := by
  set y := W_hat.subtypeL (E_D w); set z := w - y
  have hPy : E_D y = E_D w := hED_proj (E_D w); have hPz : E_D z = 0 := by simp [z, hPy]
  have hSyz : ⟪S z, y⟫_ℝ = ⟪S y, z⟫_ℝ := selfAdjoint_inner hSymmS z y
  have hSw : ⟪S w, w⟫_ℝ = ⟪S y, y⟫_ℝ + 2 * ⟪S y, z⟫_ℝ + ⟪S z, z⟫_ℝ := by
    rw [show w = y + z by simp [z]]
    simp only [map_add, inner_add_left, inner_add_right, hSyz]; ring
  have hpoly : ∀ a b : ℝ, 0 ≤ (ω - 1) * ⟪S y, y⟫_ℝ * a ^ 2 +
      2 * ω * ⟪S y, z⟫_ℝ * a * b + ω * ⟪S z, z⟫_ℝ * b ^ 2 := fun a b ↦ by
    have hstab := hED_stab (a • y + b • z)
    rw [show W_hat.subtypeL (E_D (a • y + b • z)) = a • y by
      simp only [map_add, map_smul, hPy, hPz, smul_zero, add_zero]; rfl] at hstab
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, starRingEnd_apply, star_trivial, hSyz] at hstab; linarith
  rcases eq_or_lt_of_le (nonneg_of_coercive hαS hS y) with hy0 | hypos
  · have hy_zero : y = 0 := by
      by_contra hne; rw [← opForm_apply S y y] at hy0
      linarith [(isCoercive_opForm hαS hS).apply_self_pos hne]
    rw [show z = w by simp [z, hy_zero]]; nlinarith [nonneg_of_coercive hαS hS w]
  · rcases eq_or_lt_of_le hω with rfl | hωgt
    · have hyz0 : ⟪S y, z⟫_ℝ = 0 := by
        by_contra hne; have hp := hpoly ((-⟪S z, z⟫_ℝ - 1) / (2 * ⟪S y, z⟫_ℝ)) 1
        rw [show 2 * 1 * ⟪S y, z⟫_ℝ * ((-⟪S z, z⟫_ℝ - 1) / (2 * ⟪S y, z⟫_ℝ)) * 1 =
          -⟪S z, z⟫_ℝ - 1 by field_simp [hne]] at hp; linarith
      rw [hSw, hyz0]; linarith
    · have hdisc := hpoly (-ω * ⟪S y, z⟫_ℝ) ((ω - 1) * ⟪S y, y⟫_ℝ)
      rw [show (ω - 1) * ⟪S y, y⟫_ℝ * (-ω * ⟪S y, z⟫_ℝ) ^ 2 +
          2 * ω * ⟪S y, z⟫_ℝ * (-ω * ⟪S y, z⟫_ℝ) * ((ω - 1) * ⟪S y, y⟫_ℝ) +
          ω * ⟪S z, z⟫_ℝ * ((ω - 1) * ⟪S y, y⟫_ℝ) ^ 2 = ω * (ω - 1) * ⟪S y, y⟫_ℝ *
            ((ω - 1) * ⟪S y, y⟫_ℝ * ⟪S z, z⟫_ℝ - ω * ⟪S y, z⟫_ℝ ^ 2) by ring] at hdisc
      have hωpos : 0 < ω := lt_trans zero_lt_one hωgt
      have hquad := nonneg_of_mul_nonneg_right hdisc
        (mul_pos (mul_pos hωpos (sub_pos.mpr hωgt)) hypos)
      have hprod : 0 ≤ ⟪S y, y⟫_ℝ * (ω * ⟪S w, w⟫_ℝ - ⟪S z, z⟫_ℝ) := by
        rw [show ⟪S y, y⟫_ℝ * (ω * ⟪S w, w⟫_ℝ - ⟪S z, z⟫_ℝ) = ω * (⟪S y, y⟫_ℝ + ⟪S y, z⟫_ℝ) ^ 2 +
          ((ω - 1) * ⟪S y, y⟫_ℝ * ⟪S z, z⟫_ℝ - ω * ⟪S y, z⟫_ℝ ^ 2) by rw [hSw]; ring]
        exact add_nonneg (mul_nonneg hωpos.le (sq_nonneg _)) hquad
      linarith [nonneg_of_mul_nonneg_right hprod hypos]

/-- **Neumann–Neumann / BDDC / FETI-DP Spectral Equivalence and Balancing Theorem.** -/
theorem neumannNeumann_balancing_conditionBound (W_hat : Submodule ℝ W) [CompleteSpace W_hat]
    {S : W →L[ℝ] W} {α_S : ℝ} (hαS : 0 < α_S) (hS : ∀ w : W, α_S * ‖w‖ ^ 2 ≤ ⟪S w, w⟫_ℝ)
    (hSymmS : IsSelfAdjoint S) {E_D : W →L[ℝ] W_hat}
    (hED_proj : ∀ u : W_hat, E_D (W_hat.subtypeL u) = u) {ω : ℝ} (hω : 1 ≤ ω)
    (hED_stab : ∀ w : W,
      ⟪S (W_hat.subtypeL (E_D w)), W_hat.subtypeL (E_D w)⟫_ℝ ≤ ω * ⟪S w, w⟫_ℝ)
    {B : W →L[ℝ] M} {Q_D : M →L[ℝ] W} (hBQ : B ∘L Q_D = ContinuousLinearMap.id ℝ M)
    (hQB : Q_D ∘L B = ContinuousLinearMap.id ℝ W - W_hat.subtypeL ∘L E_D)
    (hker : LinearMap.ker (B : W →ₗ[ℝ] M) = LinearMap.range (W_hat.subtypeL : W_hat →ₗ[ℝ] W))
    {ω' : ℝ} (hω' : 1 ≤ ω')
    (h_stab' : ∀ w : W,
      ⟪S (w - W_hat.subtypeL (E_D w)), w - W_hat.subtypeL (E_D w)⟫_ℝ ≤ ω' * ⟪S w, w⟫_ℝ) :
    ((∀ r : W_hat,
        ⟪(assembledSchur W_hat S).inverse r, r⟫_ℝ ≤ ⟪bddcPrecondInv W_hat S E_D r, r⟫_ℝ ∧
          ⟪bddcPrecondInv W_hat S E_D r, r⟫_ℝ ≤ ω * ⟪(assembledSchur W_hat S).inverse r, r⟫_ℝ) ∧
      (∀ u : W_hat,
        ⟪bddcPrecond W_hat S E_D u, u⟫_ℝ ≤ ⟪assembledSchur W_hat S u, u⟫_ℝ ∧
          ⟪assembledSchur W_hat S u, u⟫_ℝ ≤ ω * ⟪bddcPrecond W_hat S E_D u, u⟫_ℝ) ∧
      genCondNumber (bddcPrecond W_hat S E_D) (assembledSchur W_hat S) ≤ ω) ∧
    ((∀ μ : M,
        ⟪(fetiDualSchur S B).inverse μ, μ⟫_ℝ ≤ ⟪fetiDirichletPrecond S Q_D μ, μ⟫_ℝ ∧
          ⟪fetiDirichletPrecond S Q_D μ, μ⟫_ℝ ≤ ω' * ⟪(fetiDualSchur S B).inverse μ, μ⟫_ℝ) ∧
      genCondNumber (fetiDualSchur S B).inverse (fetiDirichletPrecond S Q_D) ≤ ω' ∧
      B ∘L W_hat.subtypeL = 0) ∧
    ((∀ {ι : Type u} (s : Finset ι) (δ : ι → (W →L[ℝ] W)),
        ∑ i ∈ s, δ i = ContinuousLinearMap.id ℝ W →
        ∀ w : W, ⟪S w, w⟫_ℝ ≤ (s.card : ℝ) * ∑ i ∈ s, ⟪S (δ i w), δ i w⟫_ℝ) ∧
      (∀ {ι : Type u} (s : Finset ι) (E : ι → (W →L[ℝ] W_hat)) (δ : ι → (W_hat →L[ℝ] W_hat))
        (ω_i : ι → ℝ), ∑ i ∈ s, δ i = ContinuousLinearMap.id ℝ W_hat →
        (∀ i ∈ s, ∀ u : W_hat, E i (W_hat.subtypeL u) = u) → (∀ i ∈ s, 0 ≤ ω_i i) →
        (∀ i ∈ s, ∀ w : W,
          ⟪S (W_hat.subtypeL (δ i (E i w))), W_hat.subtypeL (δ i (E i w))⟫_ℝ ≤
            ω_i i * ⟪S w, w⟫_ℝ) →
        (∀ u : W_hat, balancedAveraging s E δ (W_hat.subtypeL u) = u) ∧
          (∀ w : W, ⟪S (W_hat.subtypeL (balancedAveraging s E δ w)),
                W_hat.subtypeL (balancedAveraging s E δ w)⟫_ℝ ≤
              (∑ i ∈ s, Real.sqrt (ω_i i)) ^ 2 * ⟪S w, w⟫_ℝ))) := by
  have hFETI := fetiDP_spectralBounds W_hat hαS hS hSymmS hBQ hQB h_stab'
  set α_F := (α_S / (max ‖S‖ 1) ^ 2) / (max ‖Q_D‖ 1) ^ 2
  have hαF : 0 < α_F :=
    div_pos (div_pos hαS (sq_pos_of_pos (max_norm_pos S))) (sq_pos_of_pos (max_norm_pos Q_D))
  refine ⟨⟨bddcPrecondInv_spectralBounds W_hat hαS hS hSymmS hED_proj hω hED_stab,
      bddcPrecond_spectralBounds W_hat hαS hS hSymmS hED_proj hω hED_stab⟩,
    ⟨hFETI, by simpa using (genCondNumber_le_of_spectralEquiv
        (div_pos hαF (sq_pos_of_pos (max_norm_pos (fetiDualSchur S B))))
        (inverse_coercive hαF (fetiDualSchur_coercive hαS hS hBQ)) zero_lt_one
        (zero_le_one.trans hω') (fun μ ↦ by simpa using (hFETI μ).1) (fun μ ↦ (hFETI μ).2)),
      by ext u; change W_hat.subtypeL u ∈ LinearMap.ker (B : W →ₗ[ℝ] M)
         rw [hker]; exact ⟨u, rfl⟩⟩,
    ⟨fun s δ hδ w ↦
        partitionOfUnity_energy_splitting hSymmS (nonneg_of_coercive hαS hS) s δ hδ w,
      fun s E δ ω_i hδ hE hωi hstab ↦ ⟨balancedAveraging_proj W_hat s E δ hδ hE,
        balancedAveraging_energy_bound W_hat hSymmS (nonneg_of_coercive hαS hS)
          s E δ ω_i hωi hstab⟩⟩⟩

end FETIDP

end NeumannNeumannTheorems

/-! ### 4. Lions's Robin–Schwarz Nonoverlapping Domain Decomposition -/

section LionsRobinDefs

variable {V_G : Type*} [NormedAddCommGroup V_G] [InnerProductSpace ℝ V_G]

/-- Lions Robin scattering operator `T(S, λ) := (λ I - S) ∘L (λ I + S)⁻¹`. -/
def lionsRobinScattering (S : V_G →L[ℝ] V_G) (lam : ℝ) : V_G →L[ℝ] V_G :=
  (lam • ContinuousLinearMap.id ℝ V_G - S) ∘L (lam • ContinuousLinearMap.id ℝ V_G + S).inverse

/-- Definitional unfolding of `lionsRobinScattering`. -/
theorem lionsRobinScattering_def (S : V_G →L[ℝ] V_G) (lam : ℝ) : lionsRobinScattering S lam =
    (lam • ContinuousLinearMap.id ℝ V_G - S) ∘L
      (lam • ContinuousLinearMap.id ℝ V_G + S).inverse := by rfl

/-- Evaluation formula for `lionsRobinScattering`. -/
@[simp, grind =]
theorem lionsRobinScattering_apply (S : V_G →L[ℝ] V_G) (lam : ℝ) (g : V_G) :
    lionsRobinScattering S lam g = (lam • ContinuousLinearMap.id ℝ V_G - S)
      ((lam • ContinuousLinearMap.id ℝ V_G + S).inverse g) := by rfl

/-- Lions Robin contraction factor `ρ(S, α, λ) := √(1 - 4 λ α / (λ + ‖S‖)^2)`. -/
def lionsContractionFactor (S : V_G →L[ℝ] V_G) (α lam : ℝ) : ℝ :=
  Real.sqrt (1 - 4 * lam * α / (lam + ‖S‖) ^ 2)

/-- Definitional unfolding of `lionsContractionFactor`. -/
theorem lionsContractionFactor_def (S : V_G →L[ℝ] V_G) (α lam : ℝ) :
    lionsContractionFactor S α lam = Real.sqrt (1 - 4 * lam * α / (lam + ‖S‖) ^ 2) := by rfl

/-- One full two-subdomain alternating Robin–Schwarz sweep `Φ(g₁) = T₂ (T₁ g₁ + f) + f`. -/
def lionsRobinSweep (S₁ S₂ : V_G →L[ℝ] V_G) (lam : ℝ) (f g₁ : V_G) : V_G :=
  lionsRobinScattering S₂ lam (lionsRobinScattering S₁ lam g₁ + f) + f

/-- Definitional unfolding of `lionsRobinSweep`. -/
theorem lionsRobinSweep_def (S₁ S₂ : V_G →L[ℝ] V_G) (lam : ℝ) (f g₁ : V_G) :
    lionsRobinSweep S₁ S₂ lam f g₁ =
      lionsRobinScattering S₂ lam (lionsRobinScattering S₁ lam g₁ + f) + f := by rfl

/-- **Lions's Energy Identity**: `‖λ u + S u‖² - ‖λ u - S u‖² = 4 λ ⟪S u, u⟫_ℝ`. -/
theorem lionsRobin_energyIdentity (S : V_G →L[ℝ] V_G) (lam : ℝ) (u : V_G) :
    ‖lam • u + S u‖ ^ 2 - ‖lam • u - S u‖ ^ 2 = 4 * lam * ⟪S u, u⟫_ℝ := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  simp only [inner_smul_left, starRingEnd_apply, star_trivial, real_inner_comm u (S u)]; ring

private lemma lionsShift_coercive {S : V_G →L[ℝ] V_G} {α lam : ℝ}
    (hS : ∀ u : V_G, α * ‖u‖ ^ 2 ≤ ⟪S u, u⟫_ℝ) (u : V_G) :
    (lam + α) * ‖u‖ ^ 2 ≤ ⟪(lam • ContinuousLinearMap.id ℝ V_G + S) u, u⟫_ℝ := by
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
    inner_smul_left, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq]; linarith [hS u]

/-- Strict contraction factor bound `0 ≤ ρ < 1` for every `λ > 0`, `α > 0`, and `α ≤ ‖S‖`
(ensuring `0 ≤ 1 - 4 * λ * α / (λ + ‖S‖) ^ 2`). -/
theorem lionsContractionFactor_lt_one (S : V_G →L[ℝ] V_G) {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hαS : α ≤ ‖S‖) :
    0 ≤ lionsContractionFactor S α lam ∧ lionsContractionFactor S α lam < 1 := by
  rw [lionsContractionFactor_def]
  have hden : 0 < lam + ‖S‖ := add_pos_of_pos_of_nonneg hlam (norm_nonneg S)
  have _hrad_nn : 0 ≤ 1 - 4 * lam * α / (lam + ‖S‖) ^ 2 := by
    rw [sub_nonneg, div_le_one (sq_pos_of_pos hden)]; nlinarith [sq_nonneg (lam - α), hαS]
  refine ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' zero_lt_one).mpr ?_⟩
  linarith [div_pos (by positivity : 0 < 4 * lam * α) (sq_pos_of_pos hden)]

private lemma coercive_le_opNorm [Nontrivial V_G] {S : V_G →L[ℝ] V_G} {α : ℝ}
    (hS : ∀ u : V_G, α * ‖u‖ ^ 2 ≤ ⟪S u, u⟫_ℝ) : α ≤ ‖S‖ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V_G)
  exact le_of_mul_le_mul_right ((hS v₀).trans
    ((real_inner_le_norm _ _).trans (by nlinarith [S.le_opNorm v₀, norm_nonneg v₀])))
    (sq_pos_of_pos (norm_pos_iff.mpr hv₀))

end LionsRobinDefs

section LionsRobinTheorems

variable {V_G : Type*} [NormedAddCommGroup V_G] [InnerProductSpace ℝ V_G] [CompleteSpace V_G]

/-- Strict scattering contraction: `‖T(S, λ) g‖ ≤ ρ(S, α, λ) * ‖g‖`. -/
theorem norm_lionsRobinScattering_le {S : V_G →L[ℝ] V_G} {α lam : ℝ}
    (hα : 0 < α) (hS : ∀ u : V_G, α * ‖u‖ ^ 2 ≤ ⟪S u, u⟫_ℝ) (hlam : 0 < lam) (g : V_G) :
    ‖lionsRobinScattering S lam g‖ ≤ lionsContractionFactor S α lam * ‖g‖ := by
  set u := (lam • ContinuousLinearMap.id ℝ V_G + S).inverse g
  have hgu : lam • u + S u = g :=
    (isInvertible_of_coercive (add_pos hlam hα) (lionsShift_coercive hS)).self_apply_inverse g
  have hid := lionsRobin_energyIdentity S lam u
  rw [hgu, show lam • u - S u = lionsRobinScattering S lam g from rfl] at hid
  by_cases hV : Nontrivial V_G
  · have hα_le : α ≤ ‖S‖ := coercive_le_opNorm hS
    have hden : 0 < lam + ‖S‖ := add_pos_of_pos_of_nonneg hlam (norm_nonneg S)
    have hng : ‖g‖ ≤ (lam + ‖S‖) * ‖u‖ := by
      rw [← hgu]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hlam.le]; nlinarith [S.le_opNorm u]
    have hu_sq : ‖g‖ ^ 2 / (lam + ‖S‖) ^ 2 ≤ ‖u‖ ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hden)).mpr (by
        nlinarith [(sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hng,
          mul_pow (lam + ‖S‖) ‖u‖ 2])
    have h1 : 4 * lam * α * (‖g‖ ^ 2 / (lam + ‖S‖) ^ 2) ≤ 4 * lam * ⟪S u, u⟫_ℝ := by
      rw [mul_assoc (4 * lam) α]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hu_sq hα.le).trans (hS u))
        (by positivity)
    have hT_sq : ‖lionsRobinScattering S lam g‖ ^ 2 ≤
        (lionsContractionFactor S α lam * ‖g‖) ^ 2 := by
      rw [mul_pow, lionsContractionFactor_def, Real.sq_sqrt (by
        rw [sub_nonneg, div_le_one (sq_pos_of_pos hden)]; nlinarith [sq_nonneg (lam - α), hα_le])]
      linarith [show 4 * lam * α / (lam + ‖S‖) ^ 2 * ‖g‖ ^ 2 =
        4 * lam * α * (‖g‖ ^ 2 / (lam + ‖S‖) ^ 2) by ring]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hT_sq
  · rw [not_nontrivial_iff_subsingleton] at hV; simp [Subsingleton.elim g 0]

/-- Fixed-point equivalence between the Robin transmission system and `(S₁ + S₂) u = f`. -/
theorem lionsRobinTransmission_iff_steklovPoincare {S₁ S₂ : V_G →L[ℝ] V_G} {α₁ α₂ lam : ℝ}
    (hα₁ : 0 < α₁) (hS₁ : ∀ u : V_G, α₁ * ‖u‖ ^ 2 ≤ ⟪S₁ u, u⟫_ℝ)
    (hα₂ : 0 < α₂) (hS₂ : ∀ u : V_G, α₂ * ‖u‖ ^ 2 ≤ ⟪S₂ u, u⟫_ℝ) (hlam : 0 < lam)
    (f g₁ g₂ : V_G) :
    (g₂ = lionsRobinScattering S₁ lam g₁ + f ∧ g₁ = lionsRobinScattering S₂ lam g₂ + f) ↔
      ((lam • ContinuousLinearMap.id ℝ V_G + S₁).inverse g₁ =
          (lam • ContinuousLinearMap.id ℝ V_G + S₂).inverse g₂ ∧
        (S₁ + S₂) ((lam • ContinuousLinearMap.id ℝ V_G + S₁).inverse g₁) = f) := by
  set u₁ := (lam • ContinuousLinearMap.id ℝ V_G + S₁).inverse g₁
  set u₂ := (lam • ContinuousLinearMap.id ℝ V_G + S₂).inverse g₂
  have hg₁ : lam • u₁ + S₁ u₁ = g₁ :=
    (isInvertible_of_coercive (add_pos hlam hα₁) (lionsShift_coercive hS₁)).self_apply_inverse g₁
  have hg₂ : lam • u₂ + S₂ u₂ = g₂ :=
    (isInvertible_of_coercive (add_pos hlam hα₂) (lionsShift_coercive hS₂)).self_apply_inverse g₂
  change (g₂ = lam • u₁ - S₁ u₁ + f ∧ g₁ = lam • u₂ - S₂ u₂ + f) ↔ _
  refine ⟨fun ⟨h12, h21⟩ ↦ ?_, fun ⟨hu_eq, hSP⟩ ↦ ?_⟩
  · have hdiff : (2 * lam) • (u₂ - u₁) = 0 := by
      rw [two_mul, add_smul, smul_sub, show (lam • u₂ - lam • u₁) + (lam • u₂ - lam • u₁) =
        (lam • u₂ + S₂ u₂ - (lam • u₁ + S₁ u₁)) - ((lam • u₁ - S₁ u₁ + f) -
          (lam • u₂ - S₂ u₂ + f)) by abel, hg₂, hg₁, h12, h21, sub_self]
    have hu_eq : u₁ = u₂ :=
      ((smul_eq_zero.mp hdiff).resolve_left (by linarith) |> sub_eq_zero.mp).symm
    refine ⟨hu_eq, ?_⟩
    have h2 : (2 : ℝ) • (S₁ u₁ + S₂ u₁ - f) = 0 := by
      have hsum : (lam • u₂ + S₂ u₂) + (lam • u₁ + S₁ u₁) =
          (lam • u₁ - S₁ u₁ + f) + (lam • u₂ - S₂ u₂ + f) := by rw [hg₂, hg₁, h12, h21]
      rw [← hu_eq] at hsum; rw [two_smul, show (S₁ u₁ + S₂ u₁ - f) + (S₁ u₁ + S₂ u₁ - f) =
        ((lam • u₁ + S₂ u₁) + (lam • u₁ + S₁ u₁)) - ((lam • u₁ - S₁ u₁ + f) +
          (lam • u₁ - S₂ u₁ + f)) by abel, hsum, sub_self]
    simpa [add_apply, sub_eq_zero] using (smul_eq_zero.mp h2).resolve_left (by norm_num)
  · rw [← hu_eq] at hg₂ ⊢; simp only [add_apply] at hSP
    exact ⟨by rw [← hg₂, ← hSP]; abel, by rw [← hg₁, ← hSP]; abel⟩

/-- **Lions Robin–Schwarz Convergence Theorem.** -/
theorem lionsRobinSchwarz_energyIdentity_converge [Nontrivial V_G]
    {S₁ S₂ : V_G →L[ℝ] V_G} {α₁ α₂ lam : ℝ}
    (hα₁ : 0 < α₁) (hS₁ : ∀ u : V_G, α₁ * ‖u‖ ^ 2 ≤ ⟪S₁ u, u⟫_ℝ)
    (hα₂ : 0 < α₂) (hS₂ : ∀ u : V_G, α₂ * ‖u‖ ^ 2 ≤ ⟪S₂ u, u⟫_ℝ) (hlam : 0 < lam) :
    (∀ (S : V_G →L[ℝ] V_G) (u : V_G),
        ‖lam • u + S u‖ ^ 2 - ‖lam • u - S u‖ ^ 2 = 4 * lam * ⟪S u, u⟫_ℝ) ∧
      ((0 ≤ lionsContractionFactor S₁ α₁ lam ∧ lionsContractionFactor S₁ α₁ lam < 1) ∧
        (0 ≤ lionsContractionFactor S₂ α₂ lam ∧ lionsContractionFactor S₂ α₂ lam < 1) ∧
        (∀ g : V_G, ‖lionsRobinScattering S₁ lam g‖ ≤ lionsContractionFactor S₁ α₁ lam * ‖g‖) ∧
        (∀ g : V_G, ‖lionsRobinScattering S₂ lam g‖ ≤ lionsContractionFactor S₂ α₂ lam * ‖g‖)) ∧
      (∀ f g₁ g₂ : V_G,
        (g₂ = lionsRobinScattering S₁ lam g₁ + f ∧ g₁ = lionsRobinScattering S₂ lam g₂ + f) ↔
          ((lam • ContinuousLinearMap.id ℝ V_G + S₁).inverse g₁ =
              (lam • ContinuousLinearMap.id ℝ V_G + S₂).inverse g₂ ∧
            (S₁ + S₂) ((lam • ContinuousLinearMap.id ℝ V_G + S₁).inverse g₁) = f)) ∧
      (∀ (f g₁₀ : V_G),
        let uStar := (S₁ + S₂).inverse f
        let g₁Star := lam • uStar + S₁ uStar
        let g₁Seq := fun n : ℕ ↦ (lionsRobinSweep S₁ S₂ lam f)^[n] g₁₀
        let g₂Seq := fun n : ℕ ↦ lionsRobinScattering S₁ lam (g₁Seq n) + f
        let u₁Seq := fun n : ℕ ↦ (lam • ContinuousLinearMap.id ℝ V_G + S₁).inverse (g₁Seq n)
        let u₂Seq := fun n : ℕ ↦ (lam • ContinuousLinearMap.id ℝ V_G + S₂).inverse (g₂Seq n)
        (∀ n : ℕ, ‖g₁Seq n - g₁Star‖ ≤
            (lionsContractionFactor S₁ α₁ lam * lionsContractionFactor S₂ α₂ lam) ^ n *
              ‖g₁₀ - g₁Star‖) ∧
          Tendsto u₁Seq atTop (𝓝 uStar) ∧ Tendsto u₂Seq atTop (𝓝 uStar)) := by
  have hρ₁ := lionsContractionFactor_lt_one S₁ hα₁ hlam (coercive_le_opNorm hS₁)
  have hρ₂ := lionsContractionFactor_lt_one S₂ hα₂ hlam (coercive_le_opNorm hS₂)
  have hT₁ := norm_lionsRobinScattering_le hα₁ hS₁ hlam
  have hT₂ := norm_lionsRobinScattering_le hα₂ hS₂ hlam
  refine ⟨fun S u ↦ lionsRobin_energyIdentity S lam u, ⟨hρ₁, hρ₂, hT₁, hT₂⟩,
    lionsRobinTransmission_iff_steklovPoincare hα₁ hS₁ hα₂ hS₂ hlam, fun f g₁₀ ↦ ?_⟩
  set uStar := (S₁ + S₂).inverse f
  set g₁Star := lam • uStar + S₁ uStar; set g₂Star := lam • uStar + S₂ uStar
  have huStar_eq : (S₁ + S₂) uStar = f := (isInvertible_of_coercive (add_pos hα₁ hα₂) fun u ↦ by
    rw [add_apply, inner_add_left]; linarith [hS₁ u, hS₂ u]).self_apply_inverse f
  have hu₁_eq : (lam • ContinuousLinearMap.id ℝ V_G + S₁).inverse g₁Star = uStar :=
    (isInvertible_of_coercive (add_pos hlam hα₁) (lionsShift_coercive hS₁)).inverse_apply_self _
  have hu₂_eq : (lam • ContinuousLinearMap.id ℝ V_G + S₂).inverse g₂Star = uStar :=
    (isInvertible_of_coercive (add_pos hlam hα₂) (lionsShift_coercive hS₂)).inverse_apply_self _
  have hfix : lionsRobinSweep S₁ S₂ lam f g₁Star = g₁Star := by
    have hiff := (lionsRobinTransmission_iff_steklovPoincare
      hα₁ hS₁ hα₂ hS₂ hlam f g₁Star g₂Star).mpr ⟨hu₁_eq.trans hu₂_eq.symm, hu₁_eq ▸ huStar_eq⟩
    rw [lionsRobinSweep_def, ← hiff.1, ← hiff.2]
  set K_val := lionsContractionFactor S₁ α₁ lam * lionsContractionFactor S₂ α₂ lam
  have hK_nn : 0 ≤ K_val := mul_nonneg hρ₁.1 hρ₂.1
  have hstep : ∀ x y : V_G,
      ‖lionsRobinSweep S₁ S₂ lam f x - lionsRobinSweep S₁ S₂ lam f y‖ ≤ K_val * ‖x - y‖ :=
    fun x y ↦ by
      rw [show lionsRobinSweep S₁ S₂ lam f x - lionsRobinSweep S₁ S₂ lam f y =
          lionsRobinScattering S₂ lam (lionsRobinScattering S₁ lam (x - y)) by
        rw [lionsRobinSweep_def, lionsRobinSweep_def]; simp only [map_sub, map_add]; abel]
      exact (hT₂ _).trans ((mul_le_mul_of_nonneg_left (hT₁ _) hρ₂.1).trans_eq (by ring))
  have hContr : ContractingWith ⟨K_val, hK_nn⟩ (lionsRobinSweep S₁ S₂ lam f) :=
    ⟨by exact_mod_cast (by nlinarith [hρ₁.1, hρ₁.2, hρ₂.1, hρ₂.2] : K_val < 1),
      LipschitzWith.of_dist_le_mul fun x y ↦ by rw [dist_eq_norm, dist_eq_norm]; exact hstep x y⟩
  have hgeom : ∀ n : ℕ,
      ‖(lionsRobinSweep S₁ S₂ lam f)^[n] g₁₀ - g₁Star‖ ≤ K_val ^ n * ‖g₁₀ - g₁Star‖ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      have h1 := hstep ((lionsRobinSweep S₁ S₂ lam f)^[n] g₁₀) g₁Star; rw [hfix] at h1
      exact h1.trans (by nlinarith [mul_le_mul_of_nonneg_left ih hK_nn])
  have hg₁_tend : Tendsto (fun n : ℕ ↦ (lionsRobinSweep S₁ S₂ lam f)^[n] g₁₀) atTop (𝓝 g₁Star) :=
    hContr.fixedPoint_unique hfix ▸ hContr.tendsto_iterate_fixedPoint g₁₀
  have hg₂_eq : lionsRobinScattering S₁ lam g₁Star + f = g₂Star := by
    rw [show lionsRobinScattering S₁ lam g₁Star = lam • uStar - S₁ uStar by
      rw [lionsRobinScattering_apply, hu₁_eq]; rfl, ← huStar_eq]
    dsimp [g₂Star]; simp only [add_apply]; abel
  exact ⟨hgeom, hu₁_eq ▸ (ContinuousLinearMap.continuous _).tendsto g₁Star |>.comp hg₁_tend,
    hu₂_eq ▸ (ContinuousLinearMap.continuous _).tendsto g₂Star |>.comp
      (hg₂_eq ▸ ((ContinuousLinearMap.continuous _).tendsto g₁Star |>.comp hg₁_tend).add
        tendsto_const_nhds)⟩

end LionsRobinTheorems

/-! ### 5. Concrete Non-Degenerate Finite-Dimensional Witnesses -/

section ConcreteWitnesses

/-- Diagonal continuous linear operator `diag(a, b)` on `EuclideanSpace ℝ (Fin 2)`. -/
def diagFin2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  a • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
    b • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single 1 (1 : ℝ))

/-- Definitional unfolding of `diagFin2`. -/
theorem diagFin2_def (a b : ℝ) : diagFin2 a b =
    a • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
      b • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
        (EuclideanSpace.single 1 (1 : ℝ)) := by rfl

/-- First-coordinate evaluation of `diagFin2`. -/
@[simp, grind =]
theorem diagFin2_apply_zero (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diagFin2 a b x 0 = a * x 0 := by simp [diagFin2_def, PiLp.proj_apply]

/-- Second-coordinate evaluation of `diagFin2`. -/
@[simp, grind =]
theorem diagFin2_apply_one (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diagFin2 a b x 1 = b * x 1 := by simp [diagFin2_def, PiLp.proj_apply]

/-- Inner product formula for `diagFin2`. -/
@[simp, grind =]
theorem inner_diagFin2 (a b : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪diagFin2 a b x, y⟫_ℝ = a * x 0 * y 0 + b * x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, diagFin2_apply_zero, diagFin2_apply_one]; ring

/-- Self-adjointness of `diagFin2 a b`. -/
theorem isSelfAdjoint_diagFin2 (a b : ℝ) : IsSelfAdjoint (diagFin2 a b) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro x y; rw [inner_diagFin2, real_inner_comm (diagFin2 a b y) x, inner_diagFin2]; ring

/-- Coercivity of `diagFin2 a b` with constant `min a b`. -/
theorem diagFin2_coercive {a b : ℝ} (x : EuclideanSpace ℝ (Fin 2)) :
    min a b * ‖x‖ ^ 2 ≤ ⟪diagFin2 a b x, x⟫_ℝ := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, inner_diagFin2]
  change min a b * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) ≤ a * x 0 * x 0 + b * x 1 * x 1
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [min_le_left a b, min_le_right a b, sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Concrete `2×2` coupled SPD Schur complement witness on `ℝ × ℝ`. -/
private theorem twoByTwo_schur_witness :
    let A_II : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let A_IG : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let A_GG : ℝ →L[ℝ] ℝ := (3 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    (∀ u_I u_G : ℝ, 1 * (‖u_I‖ ^ 2 + ‖u_G‖ ^ 2) ≤ blockEnergyForm A_II A_IG A_GG u_I u_G) ∧
      A_IG ≠ 0 ∧ dirichletToNeumannSchur A_II A_IG A_GG = (5 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ ∧
      harmonicExtension A_II A_IG = (-1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
  intro A_II A_IG A_GG
  have hinv : A_II.inverse = (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.inverse_eq (by ext; simp [A_II]) (by ext; simp [A_II])
  exact ⟨fun u_I u_G ↦ by
      rw [blockEnergyForm_def]; simp only [A_II, A_IG, A_GG, ContinuousLinearMap.adjoint_id,
        smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
        RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (u_I + u_G), sq_nonneg u_G],
    fun h ↦ (one_ne_zero (α := ℝ)) (by simpa [A_IG] using congr($h (1 : ℝ))),
    by ext; simp [dirichletToNeumannSchur_apply, A_IG, A_GG, hinv,
      ContinuousLinearMap.adjoint_id]; ring,
    by ext; simp [harmonicExtension_apply, A_IG, hinv]; ring⟩

/-- Continuous trace diagonal subspace `W_hat = {(c, c) | c ∈ ℝ}` in `EuclideanSpace ℝ (Fin 2)`. -/
def twoSubdomainContSubspace : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ
  {EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ)}

/-- Membership characterization for `twoSubdomainContSubspace`. -/
@[simp, grind =]
theorem mem_twoSubdomainContSubspace_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ twoSubdomainContSubspace ↔ x 0 = x 1 := by
  rw [twoSubdomainContSubspace, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ by rw [← hc]; simp,
    fun heq ↦ ⟨x 0, by ext i; fin_cases i <;> simp [heq]⟩⟩

/-- Scalar multiples of `(1, 1)` lie in `twoSubdomainContSubspace`. -/
theorem mem_twoSubdomainContSubspace_smul (c : ℝ) :
    c • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ∈ twoSubdomainContSubspace :=
  (mem_twoSubdomainContSubspace_iff _).mpr (by simp)

/-- Weighted two-subdomain averaging operator into `twoSubdomainContSubspace`. -/
def twoSubdomainAvg (d₀ d₁ : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] twoSubdomainContSubspace :=
  ((d₀ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      d₁ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
    (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).codRestrict
    twoSubdomainContSubspace fun _w ↦ mem_twoSubdomainContSubspace_smul _

/-- Definitional unfolding of `twoSubdomainAvg`. -/
theorem twoSubdomainAvg_def (d₀ d₁ : ℝ) : twoSubdomainAvg d₀ d₁ =
    ((d₀ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        d₁ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).codRestrict
      twoSubdomainContSubspace fun _w ↦ mem_twoSubdomainContSubspace_smul _ := by rfl

/-- Coercion evaluation formula for `twoSubdomainAvg`. -/
@[simp, grind =]
theorem coe_twoSubdomainAvg (d₀ d₁ : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    (twoSubdomainAvg d₀ d₁ w : EuclideanSpace ℝ (Fin 2)) = (d₀ * w 0 + d₁ * w 1) •
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
  rw [twoSubdomainAvg_def]; change ((d₀ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
    d₁ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single 0 1 +
      EuclideanSpace.single 1 1)) w = _; simp [PiLp.proj_apply]

/-- Weighted two-subdomain FETI-DP scaling extension `Q_D(μ) = μ (d₁ e₀ - d₀ e₁)`. -/
def twoSubdomainScaling (d₀ d₁ : ℝ) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (d₁ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
    d₀ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- Definitional unfolding of `twoSubdomainScaling`. -/
theorem twoSubdomainScaling_def (d₀ d₁ : ℝ) : twoSubdomainScaling d₀ d₁ =
    (ContinuousLinearMap.id ℝ ℝ).smulRight (d₁ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
      d₀ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by rfl

/-- Evaluation formula for `twoSubdomainScaling`. -/
@[simp, grind =]
theorem twoSubdomainScaling_apply (d₀ d₁ μ : ℝ) : twoSubdomainScaling d₀ d₁ μ =
    μ • (d₁ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
      d₀ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by rfl

private lemma twoSubdomainAvg_diag_inner (d₀ d₁ a b : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    ⟪diagFin2 a b (twoSubdomainContSubspace.subtypeL (twoSubdomainAvg d₀ d₁ w)),
      twoSubdomainContSubspace.subtypeL (twoSubdomainAvg d₀ d₁ w)⟫_ℝ =
      (a + b) * (d₀ * w 0 + d₁ * w 1) ^ 2 := by
  simp only [Submodule.subtypeL_apply, inner_diagFin2, coe_twoSubdomainAvg, Fin.isValue,
    PiLp.smul_apply, PiLp.add_apply, PiLp.single_eq_same, smul_eq_mul, mul_one, ne_eq,
    zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne, add_zero, one_ne_zero, zero_add]; ring

/-- Non-degenerate 2-subdomain BDDC/FETI-DP witness on `EuclideanSpace ℝ (Fin 2)`. -/
private theorem twoSubdomain_bddc_feti_scaling_witness :
    let S := diagFin2 1 4; let W_hat := twoSubdomainContSubspace
    let E_opt := twoSubdomainAvg (1 / 5) (4 / 5); let E_unif := twoSubdomainAvg (1 / 2) (1 / 2)
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      EuclideanSpace.proj (𝕜 := ℝ) 0 - EuclideanSpace.proj (𝕜 := ℝ) 1
    let Q_opt := twoSubdomainScaling (1 / 5) (4 / 5)
    let Q_unif := twoSubdomainScaling (1 / 2) (1 / 2)
    ((∀ u : W_hat, E_opt (W_hat.subtypeL u) = u) ∧
      (∀ w, ⟪S (W_hat.subtypeL (E_opt w)), W_hat.subtypeL (E_opt w)⟫_ℝ ≤ 1 * ⟪S w, w⟫_ℝ) ∧
      B ∘L Q_opt = ContinuousLinearMap.id ℝ ℝ ∧
      Q_opt ∘L B = ContinuousLinearMap.id ℝ _ - W_hat.subtypeL ∘L E_opt ∧
      LinearMap.ker (B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) =
        LinearMap.range (W_hat.subtypeL : W_hat →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∧
      genCondNumber (bddcPrecond W_hat S E_opt) (assembledSchur W_hat S) ≤ 1) ∧
    ((∀ u : W_hat, E_unif (W_hat.subtypeL u) = u) ∧
      ¬ (∀ w, ⟪S (W_hat.subtypeL (E_unif w)), W_hat.subtypeL (E_unif w)⟫_ℝ ≤ 1 * ⟪S w, w⟫_ℝ) ∧
      (∀ w, ⟪S (W_hat.subtypeL (E_unif w)), W_hat.subtypeL (E_unif w)⟫_ℝ ≤
        (25 / 16 : ℝ) * ⟪S w, w⟫_ℝ) ∧
      B ∘L Q_unif = ContinuousLinearMap.id ℝ ℝ ∧
      Q_unif ∘L B = ContinuousLinearMap.id ℝ _ - W_hat.subtypeL ∘L E_unif) := by
  intro S W_hat E_opt E_unif B Q_opt Q_unif
  have : CompleteSpace W_hat := FiniteDimensional.completeSpace ℝ W_hat
  have hE_proj : ∀ d₀ d₁, d₀ + d₁ = 1 →
      ∀ u : W_hat, twoSubdomainAvg d₀ d₁ (W_hat.subtypeL u) = u := by
    rintro d₀ d₁ hd u; rcases eq_sub_of_add_eq hd with rfl
    have hu : u.1 0 = u.1 1 := (mem_twoSubdomainContSubspace_iff u.1).mp u.2
    ext i; simp only [Submodule.subtypeL_apply, coe_twoSubdomainAvg]
    fin_cases i <;> simp [hu] <;> ring
  have hQB_eq : ∀ d₀ d₁, d₀ + d₁ = 1 → twoSubdomainScaling d₀ d₁ ∘L B =
      ContinuousLinearMap.id ℝ _ - W_hat.subtypeL ∘L twoSubdomainAvg d₀ d₁ := by
    rintro d₀ d₁ hd; rcases eq_sub_of_add_eq hd with rfl; ext w i
    simp only [ContinuousLinearMap.comp_apply, twoSubdomainScaling_apply, sub_apply,
      ContinuousLinearMap.id_apply, B, PiLp.proj_apply, Submodule.subtypeL_apply, W_hat,
      coe_twoSubdomainAvg]
    fin_cases i <;> simp <;> ring
  have hBQ_eq : ∀ d₀ d₁, d₀ + d₁ = 1 → B ∘L twoSubdomainScaling d₀ d₁ =
      ContinuousLinearMap.id ℝ ℝ := fun _ _ hd ↦ by ext; simp [B, PiLp.proj_apply]; linarith
  have hker_eq : LinearMap.ker (B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) =
      LinearMap.range (W_hat.subtypeL : W_hat →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    ext x; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, B, sub_apply, PiLp.proj_apply,
      sub_eq_zero, LinearMap.mem_range, Submodule.coe_subtypeL, Submodule.coe_subtype,
      Subtype.exists, show W_hat = twoSubdomainContSubspace from rfl,
      mem_twoSubdomainContSubspace_iff]
    exact ⟨fun h ↦ ⟨x, h, rfl⟩, fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy⟩
  have hstab_opt : ∀ w, ⟪S (W_hat.subtypeL (E_opt w)), W_hat.subtypeL (E_opt w)⟫_ℝ ≤
      1 * ⟪S w, w⟫_ℝ := fun w ↦ by
    rw [twoSubdomainAvg_diag_inner, inner_diagFin2]; nlinarith [sq_nonneg (w 0 - w 1)]
  exact ⟨⟨hE_proj (1 / 5) (4 / 5) (by norm_num), hstab_opt, hBQ_eq (1 / 5) (4 / 5) (by norm_num),
      hQB_eq (1 / 5) (4 / 5) (by norm_num), hker_eq,
      (bddcPrecond_spectralBounds W_hat zero_lt_one (fun w ↦ by
        have h := diagFin2_coercive (a := 1) (b := 4) w; rwa [min_eq_left (by norm_num)] at h)
        (isSelfAdjoint_diagFin2 1 4) (hE_proj (1 / 5) (4 / 5) (by norm_num)) le_rfl hstab_opt).2⟩,
    ⟨hE_proj (1 / 2) (1 / 2) (by norm_num), fun h ↦ by
      have h0 := h (EuclideanSpace.single 0 (1 : ℝ))
      rw [twoSubdomainAvg_diag_inner, inner_diagFin2] at h0; simp at h0; norm_num at h0,
      fun w ↦ by
        rw [twoSubdomainAvg_diag_inner, inner_diagFin2]; nlinarith [sq_nonneg (w 0 - 4 * w 1)],
      hBQ_eq (1 / 2) (1 / 2) (by norm_num), hQB_eq (1 / 2) (1 / 2) (by norm_num)⟩⟩

/-- Concrete 2-subdomain Robin–Schwarz contraction witness and failure for `λ ≤ 0` on `S = id`. -/
theorem twoSubdomain_robin_contraction_and_nonpositive_failure :
    let S₁ := diagFin2 1 2; let S₂ := diagFin2 3 4; let E := EuclideanSpace ℝ (Fin 2)
    (lionsContractionFactor S₁ 1 1 < 1 ∧ lionsContractionFactor S₂ 3 1 < 1 ∧
      (∀ (f g₁₀ : E), Tendsto (fun n : ℕ ↦ ((1 : ℝ) • ContinuousLinearMap.id ℝ E + S₁).inverse
          ((lionsRobinSweep S₁ S₂ 1 f)^[n] g₁₀)) atTop (𝓝 ((S₁ + S₂).inverse f)))) ∧
    (∀ lam : ℝ, lam ≤ 0 →
      ¬ (∃ ρ < 1, (lam • ContinuousLinearMap.id ℝ E + ContinuousLinearMap.id ℝ E).IsInvertible ∧
        ∀ g : E, ‖lionsRobinScattering (ContinuousLinearMap.id ℝ E) lam g‖ ≤ ρ * ‖g‖)) := by
  intro S₁ S₂ E
  have hConv := lionsRobinSchwarz_energyIdentity_converge zero_lt_one (fun u ↦ by
      have h := diagFin2_coercive (a := 1) (b := 2) u; rwa [min_eq_left (by norm_num)] at h)
    (by norm_num : (0 : ℝ) < 3) (fun u ↦ by
      have h := diagFin2_coercive (a := 3) (b := 4) u; rwa [min_eq_left (by norm_num)] at h)
    zero_lt_one
  refine ⟨⟨hConv.2.1.1.2, hConv.2.1.2.1.2, fun f g₁₀ ↦ (hConv.2.2.2 f g₁₀).2.1⟩, ?_⟩
  rintro lam hlam ⟨ρ, hρ, hinv, hbound⟩
  let e₀ : E := EuclideanSpace.single 0 (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by
    rw [show e₀ = PiLp.single 2 (0 : Fin 2) (1 : ℝ) from rfl, PiLp.norm_single, norm_one]
  by_cases hneg1 : lam = -1
  · exact (fun h ↦ by simp [h] at he₀ : e₀ ≠ 0) (hinv.injective (by simp [hneg1]))
  · have hsum_ne : lam + 1 ≠ 0 := fun h ↦ hneg1 (by linarith)
    have hinv_e₀ : (lam • ContinuousLinearMap.id ℝ E + ContinuousLinearMap.id ℝ E).inverse e₀ =
        (lam + 1)⁻¹ • e₀ := by
      apply hinv.injective; rw [hinv.self_apply_inverse e₀, map_smul]; simp only [add_apply,
        smul_apply, ContinuousLinearMap.id_apply]; rw [show lam • e₀ + e₀ = (lam + 1) • e₀ by
        rw [add_smul, one_smul], smul_smul, inv_mul_cancel₀ hsum_ne, one_smul]
    have hle := hbound e₀
    rw [show lionsRobinScattering (ContinuousLinearMap.id ℝ E) lam e₀ =
        ((lam - 1) * (lam + 1)⁻¹) • e₀ by rw [lionsRobinScattering_apply, hinv_e₀]; simp only
          [sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_smul, sub_mul, one_mul,
            sub_smul], norm_smul, he₀, mul_one, Real.norm_eq_abs, abs_mul, abs_inv] at hle
    linarith [show 1 ≤ |lam - 1| * |lam + 1|⁻¹ by
      rw [← div_eq_mul_inv, one_le_div (abs_pos.mpr hsum_ne), ← sq_le_sq₀ (abs_nonneg _)
        (abs_nonneg _), sq_abs, sq_abs]; nlinarith]
end ConcreteWitnesses
end PaperLib.NumericalAnalysis.DomainDecomposition
end
