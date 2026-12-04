module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Generalized Monotonicity and $\sigma$-Star Strong Monotonicity for Variational Inequalities

This module develops generalized operator monotonicity classes beyond classical monotonicity and
solution-anchored $\sigma$-star strong monotonicity on subsets of real inner product spaces:

1. **Generalized monotonicity and $\sigma$-star strong monotonicity**: pseudo-monotone operators
   (`GameTheory.IsPseudoMonotoneOperatorOn`), quasi-monotone operators
   (`GameTheory.IsQuasiMonotoneOperatorOn`), and $\sigma$-star strongly monotone operators anchored
   at a point `xStar` (`GameTheory.IsStarStronglyMonotoneAt`), together with their definitional
   equivalences, specialization at `σ = 1`, domain restriction (`.mono`), modulus monotonicity
   (`.mono_modulus`), nonnegative scaling (`.smul`), and addition (`.add`) closure properties.
2. **Monotonicity hierarchy**: every monotone operator on `K` is pseudo-monotone on `K`, every
   pseudo-monotone operator on `K` is quasi-monotone on `K`, every strictly monotone operator and
   every `α`-strongly monotone operator (`0 ≤ α`) is pseudo-monotone and quasi-monotone on `K`,
   and every `μ`-strongly monotone operator on `K` is `1`-star strongly monotone at any
   `xStar ∈ K`.
3. **Variational inequality consequences**: every Stampacchia variational inequality solution of a
   pseudo-monotone operator satisfies the Minty variational inequality; under $\sigma$-star strong
   monotonicity at a solution `xStar` with `0 < μ`, the solution `xStar` is unique across `K`, and
   when `0 < σ` every feasible point `x ∈ K` obeys the computable distance estimates
   `μ * ‖x - xStar‖ ^ σ ≤ ‖F x‖` and `‖x - xStar‖ ≤ (‖F x‖ / μ) ^ (1 / σ)`.
4. **Nontrivial positive and separation witnesses**: the zero operator is monotone, pseudo-monotone,
   and quasi-monotone yet fails $\sigma$-star strong monotonicity for every `0 < μ` whenever `K`
   contains a point distinct from `xStar`; the identity operator is `1`-strongly monotone,
   pseudo-monotone, quasi-monotone, and `1`-star strongly monotone at any anchor; the power map
   `x ↦ x ^ σ` is `σ`-star strongly monotone at `0` on `[0, ∞)` for every `0 < σ`; `x ↦ -x`
   on `[-1, 1]` fails quasi-monotonicity; `x ↦ 2 - x` on `[0, 1]` separates pseudo-monotonicity
   from monotonicity; `x ↦ -x` on `[0, 1]` separates quasi-monotonicity from pseudo-monotonicity;
   and the identity operator on `[0, ∞)` shows that strong monotonicity does not imply
   $\sigma$-star strong monotonicity for any `σ < 1`.

## Main declarations

- `GameTheory.IsPseudoMonotoneOperatorOn`, `GameTheory.isPseudoMonotoneOperatorOn_def`,
  `GameTheory.isPseudoMonotoneOperatorOn_iff`, `GameTheory.IsPseudoMonotoneOperatorOn.mono`,
  `GameTheory.IsPseudoMonotoneOperatorOn.smul`: pseudo-monotone operators on subsets.
- `GameTheory.IsQuasiMonotoneOperatorOn`, `GameTheory.isQuasiMonotoneOperatorOn_def`,
  `GameTheory.isQuasiMonotoneOperatorOn_iff`, `GameTheory.IsQuasiMonotoneOperatorOn.mono`,
  `GameTheory.IsQuasiMonotoneOperatorOn.smul`: quasi-monotone operators on subsets.
- `GameTheory.IsStarStronglyMonotoneAt`, `GameTheory.isStarStronglyMonotoneAt_def`,
  `GameTheory.isStarStronglyMonotoneAt_iff`, `GameTheory.isStarStronglyMonotoneAt_one_iff`,
  `GameTheory.IsStarStronglyMonotoneAt.mono`, `GameTheory.IsStarStronglyMonotoneAt.mono_modulus`,
  `GameTheory.IsStarStronglyMonotoneAt.smul`, `GameTheory.IsStarStronglyMonotoneAt.add`:
  $\sigma$-star strongly monotone operators anchored at a point.
- `GameTheory.IsMonotoneOperatorOn.isPseudoMonotoneOperatorOn`,
  `GameTheory.IsPseudoMonotoneOperatorOn.isQuasiMonotoneOperatorOn`,
  `GameTheory.IsMonotoneOperatorOn.isQuasiMonotoneOperatorOn`,
  `GameTheory.IsStrictlyMonotoneOperatorOn.isPseudoMonotoneOperatorOn`,
  `GameTheory.IsStrictlyMonotoneOperatorOn.isQuasiMonotoneOperatorOn`,
  `GameTheory.IsStronglyMonotoneOperatorOn.isPseudoMonotoneOperatorOn`,
  `GameTheory.IsStronglyMonotoneOperatorOn.isQuasiMonotoneOperatorOn`,
  `GameTheory.IsStronglyMonotoneOperatorOn.isStarStronglyMonotoneAt`:
  inclusion hierarchy connecting classical and generalized monotonicity.
- `GameTheory.IsPseudoMonotoneOperatorOn.minty_of_isVariationalInequalitySol`,
  `GameTheory.eq_of_isVariationalInequalitySol_of_isStarStronglyMonotoneAt`,
  `GameTheory.existsUnique_isVariationalInequalitySol_of_isStarStronglyMonotoneAt`,
  `GameTheory.mul_norm_sub_rpow_le_norm_of_isStarStronglyMonotoneAt`,
  `GameTheory.norm_sub_le_of_isStarStronglyMonotoneAt`:
  Minty implication, uniqueness, and initial-radius bounds for variational inequalities.
- `GameTheory.isMonotoneOperatorOn_zero`, `GameTheory.isPseudoMonotoneOperatorOn_zero`,
  `GameTheory.isQuasiMonotoneOperatorOn_zero`, `GameTheory.not_isStarStronglyMonotoneAt_zero`,
  `GameTheory.not_isStarStronglyMonotoneAt_univ_zero`,
  `GameTheory.isStronglyMonotoneOperatorOn_one_id`, `GameTheory.isPseudoMonotoneOperatorOn_id`,
  `GameTheory.isQuasiMonotoneOperatorOn_id`, `GameTheory.isStarStronglyMonotoneAt_id`,
  `GameTheory.isStarStronglyMonotoneAt_Ici_rpow`,
  `GameTheory.not_isQuasiMonotoneOperatorOn_Icc_neg`,
  `GameTheory.not_isPseudoMonotoneOperatorOn_Icc_neg`,
  `GameTheory.isPseudoMonotoneOperatorOn_Icc_two_sub`,
  `GameTheory.not_isMonotoneOperatorOn_Icc_two_sub`,
  `GameTheory.isQuasiMonotoneOperatorOn_Icc_zero_one_neg`,
  `GameTheory.not_isPseudoMonotoneOperatorOn_Icc_zero_one_neg`,
  `GameTheory.not_isStarStronglyMonotoneAt_Ici_id_of_lt_one`:
  positive and separation witnesses on real inner product spaces and `ℝ`.
-/

@[expose] public section

namespace GameTheory

section GeneralizedMonotonicityDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An operator `F : E → E` is pseudo-monotone on `K : Set E` if for all `x, y ∈ K`,
`0 ≤ inner ℝ (F x) (y - x)` implies `0 ≤ inner ℝ (F y) (y - x)`. -/
def IsPseudoMonotoneOperatorOn (K : Set E) (F : E → E) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, 0 ≤ inner ℝ (F x) (y - x) → 0 ≤ inner ℝ (F y) (y - x)

/-- Definitional equality for `GameTheory.IsPseudoMonotoneOperatorOn`. -/
lemma isPseudoMonotoneOperatorOn_def (K : Set E) (F : E → E) :
    IsPseudoMonotoneOperatorOn K F =
      (∀ x ∈ K, ∀ y ∈ K, 0 ≤ inner ℝ (F x) (y - x) → 0 ≤ inner ℝ (F y) (y - x)) :=
  rfl

/-- Logical equivalence unfolding `GameTheory.IsPseudoMonotoneOperatorOn`. -/
@[simp, grind =]
lemma isPseudoMonotoneOperatorOn_iff {K : Set E} {F : E → E} :
    IsPseudoMonotoneOperatorOn K F ↔
      ∀ x ∈ K, ∀ y ∈ K, 0 ≤ inner ℝ (F x) (y - x) → 0 ≤ inner ℝ (F y) (y - x) :=
  Iff.rfl

/-- Pseudo-monotonicity is hereditary under passing to subsets of the domain. -/
theorem IsPseudoMonotoneOperatorOn.mono {K₁ K₂ : Set E} {F : E → E}
    (h : IsPseudoMonotoneOperatorOn K₂ F) (hsub : K₁ ⊆ K₂) :
    IsPseudoMonotoneOperatorOn K₁ F :=
  fun x hx y hy hxy ↦ h x (hsub hx) y (hsub hy) hxy

/-- Scaling a pseudo-monotone operator on `K` by any nonnegative scalar preserves
pseudo-monotonicity on `K`. -/
theorem IsPseudoMonotoneOperatorOn.smul {K : Set E} {F : E → E}
    (h : IsPseudoMonotoneOperatorOn K F) {c : ℝ} (hc : 0 ≤ c) :
    IsPseudoMonotoneOperatorOn K (fun x ↦ c • F x) := by
  intro x hx y hy hxy
  rcases hc.eq_or_lt with rfl | hpos
  · simp
  · rw [real_inner_smul_left] at hxy ⊢
    exact mul_nonneg hpos.le (h x hx y hy ((mul_nonneg_iff_of_pos_left hpos).mp hxy))

/-- An operator `F : E → E` is quasi-monotone on `K : Set E` if for all `x, y ∈ K`,
`0 < inner ℝ (F x) (y - x)` implies `0 ≤ inner ℝ (F y) (y - x)`. -/
def IsQuasiMonotoneOperatorOn (K : Set E) (F : E → E) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, 0 < inner ℝ (F x) (y - x) → 0 ≤ inner ℝ (F y) (y - x)

/-- Definitional equality for `GameTheory.IsQuasiMonotoneOperatorOn`. -/
lemma isQuasiMonotoneOperatorOn_def (K : Set E) (F : E → E) :
    IsQuasiMonotoneOperatorOn K F =
      (∀ x ∈ K, ∀ y ∈ K, 0 < inner ℝ (F x) (y - x) → 0 ≤ inner ℝ (F y) (y - x)) :=
  rfl

/-- Logical equivalence unfolding `GameTheory.IsQuasiMonotoneOperatorOn`. -/
@[simp, grind =]
lemma isQuasiMonotoneOperatorOn_iff {K : Set E} {F : E → E} :
    IsQuasiMonotoneOperatorOn K F ↔
      ∀ x ∈ K, ∀ y ∈ K, 0 < inner ℝ (F x) (y - x) → 0 ≤ inner ℝ (F y) (y - x) :=
  Iff.rfl

/-- Quasi-monotonicity is hereditary under passing to subsets of the domain. -/
theorem IsQuasiMonotoneOperatorOn.mono {K₁ K₂ : Set E} {F : E → E}
    (h : IsQuasiMonotoneOperatorOn K₂ F) (hsub : K₁ ⊆ K₂) :
    IsQuasiMonotoneOperatorOn K₁ F :=
  fun x hx y hy hxy ↦ h x (hsub hx) y (hsub hy) hxy

/-- Scaling a quasi-monotone operator on `K` by any nonnegative scalar preserves
quasi-monotonicity on `K`. -/
theorem IsQuasiMonotoneOperatorOn.smul {K : Set E} {F : E → E}
    (h : IsQuasiMonotoneOperatorOn K F) {c : ℝ} (hc : 0 ≤ c) :
    IsQuasiMonotoneOperatorOn K (fun x ↦ c • F x) := by
  intro x hx y hy hxy
  rcases hc.eq_or_lt with rfl | hpos
  · simp
  · rw [real_inner_smul_left] at hxy ⊢
    exact mul_nonneg hpos.le (h x hx y hy ((mul_pos_iff_of_pos_left hpos).mp hxy))

/-- An operator `F : E → E` is `σ`-star strongly monotone at `xStar : E` on `K : Set E` with
modulus `μ : ℝ` if `μ * ‖x - xStar‖ ^ (1 + σ) ≤ inner ℝ (F x - F xStar) (x - xStar)`
for all `x ∈ K`. -/
def IsStarStronglyMonotoneAt (K : Set E) (μ σ : ℝ) (xStar : E) (F : E → E) : Prop :=
  ∀ x ∈ K, μ * ‖x - xStar‖ ^ (1 + σ) ≤ inner ℝ (F x - F xStar) (x - xStar)

/-- Definitional equality for `GameTheory.IsStarStronglyMonotoneAt`. -/
lemma isStarStronglyMonotoneAt_def (K : Set E) (μ σ : ℝ) (xStar : E) (F : E → E) :
    IsStarStronglyMonotoneAt K μ σ xStar F =
      (∀ x ∈ K, μ * ‖x - xStar‖ ^ (1 + σ) ≤ inner ℝ (F x - F xStar) (x - xStar)) :=
  rfl

/-- Logical equivalence unfolding `GameTheory.IsStarStronglyMonotoneAt`. -/
@[simp, grind =]
lemma isStarStronglyMonotoneAt_iff {K : Set E} {μ σ : ℝ} {xStar : E} {F : E → E} :
    IsStarStronglyMonotoneAt K μ σ xStar F ↔
      ∀ x ∈ K, μ * ‖x - xStar‖ ^ (1 + σ) ≤ inner ℝ (F x - F xStar) (x - xStar) :=
  Iff.rfl

/-- Specialization of `GameTheory.IsStarStronglyMonotoneAt` at exponent `σ = 1`:
`1`-star strong monotonicity is equivalent to the quadratic lower bound
`μ * ‖x - xStar‖ ^ 2 ≤ inner ℝ (F x - F xStar) (x - xStar)` for all `x ∈ K`. -/
theorem isStarStronglyMonotoneAt_one_iff {K : Set E} {μ : ℝ} {xStar : E} {F : E → E} :
    IsStarStronglyMonotoneAt K μ 1 xStar F ↔
      ∀ x ∈ K, μ * ‖x - xStar‖ ^ 2 ≤ inner ℝ (F x - F xStar) (x - xStar) := by
  have hexp : (1 + 1 : ℝ) = 2 := by norm_num
  simp only [isStarStronglyMonotoneAt_iff, hexp, Real.rpow_two]

/-- `σ`-star strong monotonicity is hereditary under passing to subsets of the domain. -/
theorem IsStarStronglyMonotoneAt.mono {K₁ K₂ : Set E} {μ σ : ℝ} {xStar : E} {F : E → E}
    (h : IsStarStronglyMonotoneAt K₂ μ σ xStar F) (hsub : K₁ ⊆ K₂) :
    IsStarStronglyMonotoneAt K₁ μ σ xStar F :=
  fun x hx ↦ h x (hsub hx)

/-- `σ`-star strong monotonicity is monotone in the modulus `μ`: decreasing `μ` preserves the
condition. -/
theorem IsStarStronglyMonotoneAt.mono_modulus {K : Set E} {μ₁ μ₂ σ : ℝ} {xStar : E}
    {F : E → E} (h : IsStarStronglyMonotoneAt K μ₂ σ xStar F) (hμ : μ₁ ≤ μ₂) :
    IsStarStronglyMonotoneAt K μ₁ σ xStar F :=
  fun x hx ↦ le_trans
    (mul_le_mul_of_nonneg_right hμ (Real.rpow_nonneg (norm_nonneg _) _)) (h x hx)

/-- Scaling a `σ`-star strongly monotone operator by a nonnegative scalar `c` scales the modulus
by `c`. -/
theorem IsStarStronglyMonotoneAt.smul {K : Set E} {μ σ : ℝ} {xStar : E} {F : E → E}
    (h : IsStarStronglyMonotoneAt K μ σ xStar F) {c : ℝ} (hc : 0 ≤ c) :
    IsStarStronglyMonotoneAt K (c * μ) σ xStar (fun x ↦ c • F x) := by
  intro x hx
  rw [← smul_sub, real_inner_smul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x hx) hc

/-- The sum of two `σ`-star strongly monotone operators at the same anchor `xStar` with matching
exponent `σ` is `σ`-star strongly monotone with summed moduli `μ₁ + μ₂`. -/
theorem IsStarStronglyMonotoneAt.add {K : Set E} {μ₁ μ₂ σ : ℝ} {xStar : E} {F G : E → E}
    (hF : IsStarStronglyMonotoneAt K μ₁ σ xStar F)
    (hG : IsStarStronglyMonotoneAt K μ₂ σ xStar G) :
    IsStarStronglyMonotoneAt K (μ₁ + μ₂) σ xStar (fun x ↦ F x + G x) := by
  intro x hx
  have hsub : (F x + G x) - (F xStar + G xStar) = (F x - F xStar) + (G x - G xStar) := by abel
  rw [hsub, inner_add_left, add_mul]
  exact add_le_add (hF x hx) (hG x hx)

end GeneralizedMonotonicityDefs

section MonotonicityHierarchy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every monotone operator on `K` is pseudo-monotone on `K`. -/
theorem IsMonotoneOperatorOn.isPseudoMonotoneOperatorOn {K : Set E} {F : E → E}
    (h : IsMonotoneOperatorOn K F) : IsPseudoMonotoneOperatorOn K F := by
  intro x hx y hy hxy
  have hm := (isMonotoneOperatorOn_iff.mp h) y hy x hx
  rw [inner_sub_left] at hm
  linarith

/-- Every pseudo-monotone operator on `K` is quasi-monotone on `K`. -/
theorem IsPseudoMonotoneOperatorOn.isQuasiMonotoneOperatorOn {K : Set E} {F : E → E}
    (h : IsPseudoMonotoneOperatorOn K F) : IsQuasiMonotoneOperatorOn K F :=
  fun x hx y hy hxy ↦ h x hx y hy hxy.le

/-- Every monotone operator on `K` is quasi-monotone on `K`. -/
theorem IsMonotoneOperatorOn.isQuasiMonotoneOperatorOn {K : Set E} {F : E → E}
    (h : IsMonotoneOperatorOn K F) : IsQuasiMonotoneOperatorOn K F :=
  h.isPseudoMonotoneOperatorOn.isQuasiMonotoneOperatorOn

/-- Every strictly monotone operator on `K` is pseudo-monotone on `K`. -/
theorem IsStrictlyMonotoneOperatorOn.isPseudoMonotoneOperatorOn {K : Set E} {F : E → E}
    (h : IsStrictlyMonotoneOperatorOn K F) : IsPseudoMonotoneOperatorOn K F :=
  h.isMonotoneOperatorOn.isPseudoMonotoneOperatorOn

/-- Every strictly monotone operator on `K` is quasi-monotone on `K`. -/
theorem IsStrictlyMonotoneOperatorOn.isQuasiMonotoneOperatorOn {K : Set E} {F : E → E}
    (h : IsStrictlyMonotoneOperatorOn K F) : IsQuasiMonotoneOperatorOn K F :=
  h.isMonotoneOperatorOn.isQuasiMonotoneOperatorOn

/-- Every `α`-strongly monotone operator on `K` with `0 ≤ α` is pseudo-monotone on `K`. -/
theorem IsStronglyMonotoneOperatorOn.isPseudoMonotoneOperatorOn {K : Set E} {α : ℝ} {F : E → E}
    (h : IsStronglyMonotoneOperatorOn K α F) (hα : 0 ≤ α) :
    IsPseudoMonotoneOperatorOn K F :=
  (h.isMonotoneOperatorOn hα).isPseudoMonotoneOperatorOn

/-- Every `α`-strongly monotone operator on `K` with `0 ≤ α` is quasi-monotone on `K`. -/
theorem IsStronglyMonotoneOperatorOn.isQuasiMonotoneOperatorOn {K : Set E} {α : ℝ} {F : E → E}
    (h : IsStronglyMonotoneOperatorOn K α F) (hα : 0 ≤ α) :
    IsQuasiMonotoneOperatorOn K F :=
  (h.isMonotoneOperatorOn hα).isQuasiMonotoneOperatorOn

/-- Every `μ`-strongly monotone operator on `K` is `1`-star strongly monotone on `K` at any
anchor `xStar ∈ K`. -/
theorem IsStronglyMonotoneOperatorOn.isStarStronglyMonotoneAt {K : Set E} {μ : ℝ} {F : E → E}
    (h : IsStronglyMonotoneOperatorOn K μ F) {xStar : E} (hxStar : xStar ∈ K) :
    IsStarStronglyMonotoneAt K μ 1 xStar F :=
  isStarStronglyMonotoneAt_one_iff.mpr fun x hx ↦
    (isStronglyMonotoneOperatorOn_iff.mp h) x hx xStar hxStar

end MonotonicityHierarchy

section StarStronglyMonotoneVI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a pseudo-monotone operator `F` on `K`, every Stampacchia variational inequality solution
`xStar` of `VI(K, F)` also satisfies the Minty inequality `0 ≤ inner ℝ (F y) (y - xStar)`
for all `y ∈ K`. -/
theorem IsPseudoMonotoneOperatorOn.minty_of_isVariationalInequalitySol {K : Set E} {F : E → E}
    (h : IsPseudoMonotoneOperatorOn K F) {xStar : E}
    (hxStar : IsVariationalInequalitySol K F xStar) {y : E} (hy : y ∈ K) :
    0 ≤ inner ℝ (F y) (y - xStar) :=
  h xStar hxStar.mem y hy (hxStar.inner_nonneg hy)

/-- Uniqueness of variational inequality solutions under `σ`-star strong monotonicity: if `xStar`
solves `VI(K, F)` and `F` is `σ`-star strongly monotone at `xStar` on `K` with modulus `0 < μ`,
then every solution `y` of `VI(K, F)` equals `xStar`. -/
theorem eq_of_isVariationalInequalitySol_of_isStarStronglyMonotoneAt
    {K : Set E} {μ σ : ℝ} {xStar : E} {F : E → E}
    (hxStar : IsVariationalInequalitySol K F xStar)
    (hstar : IsStarStronglyMonotoneAt K μ σ xStar F) (hμ : 0 < μ)
    {y : E} (hy : IsVariationalInequalitySol K F y) : y = xStar := by
  by_contra hne
  have hpos : 0 < μ * ‖y - xStar‖ ^ (1 + σ) :=
    mul_pos hμ (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hne) (1 + σ))
  have hstar_y := hstar y hy.mem
  have h1 := hxStar.inner_nonneg hy.mem
  have h2 := hy.inner_nonneg hxStar.mem
  have hneg : xStar - y = -(y - xStar) := by abel
  rw [hneg, inner_neg_right] at h2
  rw [inner_sub_left] at hstar_y
  linarith

/-- Unique solvability of `VI(K, F)` given a `σ`-star strongly monotone solution `xStar` with
positive modulus `0 < μ`. -/
theorem existsUnique_isVariationalInequalitySol_of_isStarStronglyMonotoneAt
    {K : Set E} {μ σ : ℝ} {xStar : E} {F : E → E}
    (hxStar : IsVariationalInequalitySol K F xStar)
    (hstar : IsStarStronglyMonotoneAt K μ σ xStar F) (hμ : 0 < μ) :
    ∃! x, IsVariationalInequalitySol K F x :=
  ⟨xStar, hxStar, fun _ hy ↦
    eq_of_isVariationalInequalitySol_of_isStarStronglyMonotoneAt hxStar hstar hμ hy⟩

/-- Residual lower bound under `σ`-star strong monotonicity (`0 < σ`): at any feasible point
`x ∈ K`, the norm of `F x` controls `μ * ‖x - xStar‖ ^ σ`. -/
theorem mul_norm_sub_rpow_le_norm_of_isStarStronglyMonotoneAt
    {K : Set E} {μ σ : ℝ} {xStar : E} {F : E → E}
    (hxStar : IsVariationalInequalitySol K F xStar)
    (hstar : IsStarStronglyMonotoneAt K μ σ xStar F) (hσ : 0 < σ)
    {x : E} (hx : x ∈ K) : μ * ‖x - xStar‖ ^ σ ≤ ‖F x‖ := by
  by_cases h0 : x = xStar
  · subst h0
    simp only [sub_self, norm_zero, Real.zero_rpow hσ.ne', mul_zero, norm_nonneg]
  · have hr : 0 < ‖x - xStar‖ := norm_sub_pos_iff.mpr h0
    have hpow : ‖x - xStar‖ ^ (1 + σ) = ‖x - xStar‖ ^ σ * ‖x - xStar‖ := by
      rw [Real.rpow_add hr, Real.rpow_one, mul_comm]
    have hmul : (μ * ‖x - xStar‖ ^ σ) * ‖x - xStar‖ ≤ ‖F x‖ * ‖x - xStar‖ := by
      calc (μ * ‖x - xStar‖ ^ σ) * ‖x - xStar‖
          = μ * ‖x - xStar‖ ^ (1 + σ) := by rw [hpow, mul_assoc]
        _ ≤ inner ℝ (F x - F xStar) (x - xStar) := hstar x hx
        _ = inner ℝ (F x) (x - xStar) - inner ℝ (F xStar) (x - xStar) := inner_sub_left _ _ _
        _ ≤ inner ℝ (F x) (x - xStar) := sub_le_self _ (hxStar.inner_nonneg hx)
        _ ≤ ‖F x‖ * ‖x - xStar‖ := real_inner_le_norm _ _
    exact le_of_mul_le_mul_right hmul hr

/-- Computable initial-radius distance bound under `σ`-star strong monotonicity (`0 < μ`,
`0 < σ`): every feasible point `x ∈ K` satisfies
`‖x - xStar‖ ≤ (‖F x‖ / μ) ^ (1 / σ)`. -/
theorem norm_sub_le_of_isStarStronglyMonotoneAt
    {K : Set E} {μ σ : ℝ} {xStar : E} {F : E → E}
    (hxStar : IsVariationalInequalitySol K F xStar)
    (hstar : IsStarStronglyMonotoneAt K μ σ xStar F) (hμ : 0 < μ) (hσ : 0 < σ)
    {x : E} (hx : x ∈ K) : ‖x - xStar‖ ≤ (‖F x‖ / μ) ^ (1 / σ) := by
  have h1 : ‖x - xStar‖ ^ σ ≤ ‖F x‖ / μ :=
    (le_div_iff₀' hμ).mpr
      (mul_norm_sub_rpow_le_norm_of_isStarStronglyMonotoneAt hxStar hstar hσ hx)
  have h2 : (‖x - xStar‖ ^ σ) ^ (1 / σ) ≤ (‖F x‖ / μ) ^ (1 / σ) :=
    Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1 (div_nonneg zero_le_one hσ.le)
  rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hσ.ne', Real.rpow_one] at h2

end StarStronglyMonotoneVI

section GeneralizedMonotonicityWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The zero operator is monotone on every subset `K` of a real inner product space. -/
theorem isMonotoneOperatorOn_zero (K : Set E) :
    IsMonotoneOperatorOn K (fun _ : E ↦ (0 : E)) :=
  isMonotoneOperatorOn_iff.mpr fun _ _ _ _ ↦ by simp

/-- The zero operator is pseudo-monotone on every subset `K` of a real inner product space. -/
theorem isPseudoMonotoneOperatorOn_zero (K : Set E) :
    IsPseudoMonotoneOperatorOn K (fun _ : E ↦ (0 : E)) :=
  (isMonotoneOperatorOn_zero K).isPseudoMonotoneOperatorOn

/-- The zero operator is quasi-monotone on every subset `K` of a real inner product space. -/
theorem isQuasiMonotoneOperatorOn_zero (K : Set E) :
    IsQuasiMonotoneOperatorOn K (fun _ : E ↦ (0 : E)) :=
  (isMonotoneOperatorOn_zero K).isQuasiMonotoneOperatorOn

/-- Whenever `K` contains a point distinct from `xStar`, the zero operator is not `σ`-star strongly
monotone at `xStar` on `K` for any positive modulus `0 < μ` and any exponent `σ : ℝ`. -/
theorem not_isStarStronglyMonotoneAt_zero {K : Set E} {μ σ : ℝ} {xStar : E}
    (hμ : 0 < μ) (hx : ∃ x ∈ K, x ≠ xStar) :
    ¬ IsStarStronglyMonotoneAt K μ σ xStar (fun _ : E ↦ (0 : E)) := by
  intro hstar
  obtain ⟨x, hxK, hne⟩ := hx
  have h := hstar x hxK
  have hpos : 0 < μ * ‖x - xStar‖ ^ (1 + σ) :=
    mul_pos hμ (Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hne) (1 + σ))
  simp only [sub_self, inner_zero_left] at h
  linarith

/-- On any nontrivial real inner product space `E`, the zero operator is not `σ`-star strongly
monotone on `Set.univ` at any anchor `xStar` for any `0 < μ` and any `σ : ℝ`. -/
theorem not_isStarStronglyMonotoneAt_univ_zero [Nontrivial E] {μ σ : ℝ} (xStar : E)
    (hμ : 0 < μ) :
    ¬ IsStarStronglyMonotoneAt (Set.univ : Set E) μ σ xStar (fun _ : E ↦ (0 : E)) :=
  let ⟨x, hne⟩ := exists_ne xStar
  not_isStarStronglyMonotoneAt_zero hμ ⟨x, Set.mem_univ x, hne⟩

/-- The identity operator on any real inner product space `E` is `1`-strongly monotone on every
subset `K`. -/
theorem isStronglyMonotoneOperatorOn_one_id (K : Set E) :
    IsStronglyMonotoneOperatorOn K 1 (id : E → E) :=
  isStronglyMonotoneOperatorOn_iff.mpr fun _ _ _ _ ↦ by simp

/-- The identity operator on any real inner product space `E` is pseudo-monotone on every
subset `K`. -/
theorem isPseudoMonotoneOperatorOn_id (K : Set E) :
    IsPseudoMonotoneOperatorOn K (id : E → E) :=
  (isStronglyMonotoneOperatorOn_one_id K).isPseudoMonotoneOperatorOn zero_le_one

/-- The identity operator on any real inner product space `E` is quasi-monotone on every
subset `K`. -/
theorem isQuasiMonotoneOperatorOn_id (K : Set E) :
    IsQuasiMonotoneOperatorOn K (id : E → E) :=
  (isStronglyMonotoneOperatorOn_one_id K).isQuasiMonotoneOperatorOn zero_le_one

/-- The identity operator on any real inner product space `E` is `1`-star strongly monotone with
modulus `1` at any anchor `xStar : E` on every subset `K`. -/
theorem isStarStronglyMonotoneAt_id (K : Set E) (xStar : E) :
    IsStarStronglyMonotoneAt K 1 1 xStar (id : E → E) :=
  isStarStronglyMonotoneAt_one_iff.mpr fun _ _ ↦ by simp

/-- For every `0 < σ`, the real power map `x ↦ x ^ σ` is `σ`-star strongly monotone at `0` on
`Set.Ici (0 : ℝ)` with modulus `1`, giving a nontrivial positive witness for any `σ > 0`. -/
theorem isStarStronglyMonotoneAt_Ici_rpow {σ : ℝ} (hσ : 0 < σ) :
    IsStarStronglyMonotoneAt (Set.Ici (0 : ℝ)) 1 σ 0 (fun x : ℝ ↦ x ^ σ) := by
  intro x hx
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
  · simp [Real.zero_rpow hσ.ne', Real.zero_rpow (by linarith : (1 + σ) ≠ 0)]
  · dsimp only
    rw [sub_zero, Real.zero_rpow hσ.ne', sub_zero, one_mul, Real.norm_of_nonneg hx_pos.le,
      RCLike.inner_apply, conj_trivial, Real.rpow_add hx_pos, Real.rpow_one, mul_comm]

/-- On `[-1, 1] ⊆ ℝ`, the negation operator `x ↦ -x` is not quasi-monotone. -/
theorem not_isQuasiMonotoneOperatorOn_Icc_neg :
    ¬ IsQuasiMonotoneOperatorOn (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ -x) := by
  intro hquasi
  have h := hquasi (-1) (by norm_num) 1 (by norm_num)
    (by simp only [RCLike.inner_apply, conj_trivial]; norm_num)
  simp only [RCLike.inner_apply, conj_trivial] at h
  norm_num at h

/-- On `[-1, 1] ⊆ ℝ`, the negation operator `x ↦ -x` is not pseudo-monotone. -/
theorem not_isPseudoMonotoneOperatorOn_Icc_neg :
    ¬ IsPseudoMonotoneOperatorOn (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ -x) :=
  fun hpseudo ↦ not_isQuasiMonotoneOperatorOn_Icc_neg hpseudo.isQuasiMonotoneOperatorOn

/-- On `[0, 1] ⊆ ℝ`, the strictly positive decreasing affine map `x ↦ 2 - x` is
pseudo-monotone. -/
theorem isPseudoMonotoneOperatorOn_Icc_two_sub :
    IsPseudoMonotoneOperatorOn (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ 2 - x) := by
  intro x hx y hy hxy
  simp only [RCLike.inner_apply, conj_trivial] at hxy ⊢
  have hx_pos : 0 < 2 - x := by linarith [hx.2]
  have hy_pos : 0 < 2 - y := by linarith [hy.2]
  have hdiff : 0 ≤ y - x := nonneg_of_mul_nonneg_left hxy hx_pos
  exact mul_nonneg hdiff hy_pos.le

/-- On `[0, 1] ⊆ ℝ`, the affine map `x ↦ 2 - x` is not monotone, separating
pseudo-monotonicity from monotonicity. -/
theorem not_isMonotoneOperatorOn_Icc_two_sub :
    ¬ IsMonotoneOperatorOn (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ 2 - x) := by
  intro hmono
  have hm := (isMonotoneOperatorOn_iff.mp hmono) 1 (by norm_num) 0 (by norm_num)
  simp only [RCLike.inner_apply, conj_trivial] at hm
  norm_num at hm

/-- On `[0, 1] ⊆ ℝ`, the negation operator `x ↦ -x` is quasi-monotone. -/
theorem isQuasiMonotoneOperatorOn_Icc_zero_one_neg :
    IsQuasiMonotoneOperatorOn (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ -x) := by
  intro x hx y hy hxy
  simp only [RCLike.inner_apply, conj_trivial] at hxy ⊢
  have hxy' : 0 < x * (x - y) := by linarith
  have hx_pos : 0 < x := by
    rcases eq_or_lt_of_le hx.1 with rfl | hpos
    · simp at hxy'
    · exact hpos
  have hdiff : 0 < x - y := pos_of_mul_pos_right hxy' hx_pos.le
  have hy_nonneg : 0 ≤ y := hy.1
  nlinarith

/-- On `[0, 1] ⊆ ℝ`, the negation operator `x ↦ -x` is not pseudo-monotone, separating
quasi-monotonicity from pseudo-monotonicity. -/
theorem not_isPseudoMonotoneOperatorOn_Icc_zero_one_neg :
    ¬ IsPseudoMonotoneOperatorOn (Set.Icc (0 : ℝ) 1) (fun x : ℝ ↦ -x) := by
  intro hpseudo
  have h := hpseudo 0 (by norm_num) 1 (by norm_num)
    (by simp only [RCLike.inner_apply, conj_trivial]; norm_num)
  simp only [RCLike.inner_apply, conj_trivial] at h
  norm_num at h

/-- On `[0, ∞) ⊆ ℝ`, the `1`-strongly monotone identity operator fails `σ`-star strong
monotonicity at `0` for every modulus `0 < μ` and every exponent `σ < 1`. -/
theorem not_isStarStronglyMonotoneAt_Ici_id_of_lt_one {μ σ : ℝ} (hμ : 0 < μ) (hσ : σ < 1) :
    ¬ IsStarStronglyMonotoneAt (Set.Ici (0 : ℝ)) μ σ 0 (id : ℝ → ℝ) := by
  intro hstar
  have hα : 0 < 1 - σ := sub_pos.mpr hσ
  let x : ℝ := (μ / 2) ^ (1 / (1 - σ))
  have hx_pos : 0 < x := Real.rpow_pos_of_pos (half_pos hμ) _
  have hx_pow : x ^ (1 - σ) = μ / 2 := by
    dsimp only [x]
    rw [← Real.rpow_mul (half_pos hμ).le, one_div_mul_cancel hα.ne', Real.rpow_one]
  have hprod : x ^ (1 + σ) * x ^ (1 - σ) = x ^ 2 := by
    rw [← Real.rpow_add hx_pos, show (1 + σ) + (1 - σ) = (2 : ℝ) by ring, Real.rpow_two]
  have hlt : x ^ 2 < μ * x ^ (1 + σ) := by
    have hpow_pos : 0 < x ^ (1 + σ) := Real.rpow_pos_of_pos hx_pos _
    have hhalf : x ^ (1 - σ) < μ := by linarith
    calc x ^ 2 = x ^ (1 + σ) * x ^ (1 - σ) := hprod.symm
      _ < x ^ (1 + σ) * μ := mul_lt_mul_of_pos_left hhalf hpow_pos
      _ = μ * x ^ (1 + σ) := mul_comm _ _
  have hle := hstar x (Set.mem_Ici.mpr hx_pos.le)
  simp only [id_eq, sub_zero, Real.norm_of_nonneg hx_pos.le, RCLike.inner_apply, conj_trivial,
    ← sq] at hle
  linarith

end GeneralizedMonotonicityWitnesses

end GameTheory
