module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Finite-State Markov Jump Generators, Semigroups, Uniformization, and $L^2(\mu)$ Adjoint Duality

Continuous-time Markov jump operators on finite state spaces with and without detailed balance:
off-diagonal nonnegativity `ProbabilityTheory.HasNonnegOffDiag`, discrete jump generators
`ProbabilityTheory.jumpGenerator`, bounded operators `ProbabilityTheory.jumpGeneratorCLM`,
conservative rate matrices `ProbabilityTheory.jumpRateMatrix`, exponential semigroups
`ProbabilityTheory.jumpSemigroup`, Poisson uniformization (`ProbabilityTheory.unifClockRate`,
`ProbabilityTheory.unifStepCLM`), jump-invariant measures `ProbabilityTheory.IsJumpInvariant`,
$L^2(\mu)$-adjoint and symmetrized rates (`ProbabilityTheory.adjointJumpRate`,
`ProbabilityTheory.symmJumpRate`), and $\mu$-reversibility `ProbabilityTheory.IsJumpReversible`.

## Main declarations

* `ProbabilityTheory.HasNonnegOffDiag`, `ProbabilityTheory.jumpGenerator`,
  `ProbabilityTheory.jumpGeneratorCLM`, `ProbabilityTheory.jumpRateMatrix`.
* `ProbabilityTheory.jumpSemigroup`, `ProbabilityTheory.unifClockRate`,
  `ProbabilityTheory.unifStepCLM`, `ProbabilityTheory.hasSum_jumpSemigroup_unif`.
* `ProbabilityTheory.IsJumpInvariant`, `ProbabilityTheory.adjointJumpRate`,
  `ProbabilityTheory.symmJumpRate`, `ProbabilityTheory.integral_mul_jumpSemigroup_eq_adjoint`.
* `ProbabilityTheory.IsJumpReversible`, `ProbabilityTheory.IsJumpReversible.isJumpInvariant`,
  `ProbabilityTheory.IsJumpReversible.integral_mul_jumpGenerator_comm`,
  `ProbabilityTheory.IsJumpReversible.integral_mul_jumpSemigroup_comm`,
  `ProbabilityTheory.IsJumpReversible.measureReal_mul_jumpSemigroup_symmJumpRate`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace ProbabilityTheory

/-! ### Off-diagonal nonnegativity, jump generators, and conservative rate matrices -/

section OffDiag

variable {S : Type*}

/-- A rate kernel $q$ has nonnegative off-diagonal entries if $0 \le q(x, y)$ for all $x \ne y$. -/
def HasNonnegOffDiag (q : S → S → ℝ) : Prop := ∀ ⦃x y : S⦄, x ≠ y → 0 ≤ q x y

/-- Definitional expansion of `HasNonnegOffDiag`. -/
theorem hasNonnegOffDiag_def (q : S → S → ℝ) :
    HasNonnegOffDiag q = (∀ ⦃x y : S⦄, x ≠ y → 0 ≤ q x y) := rfl

/-- Characterization of `HasNonnegOffDiag` as pointwise nonnegativity off the diagonal. -/
@[simp, grind =] theorem hasNonnegOffDiag_iff {q : S → S → ℝ} :
    HasNonnegOffDiag q ↔ ∀ ⦃x y : S⦄, x ≠ y → 0 ≤ q x y := Iff.rfl

/-- Off-diagonal evaluation of a kernel satisfying `HasNonnegOffDiag`. -/
theorem HasNonnegOffDiag.apply {q : S → S → ℝ} (hq : HasNonnegOffDiag q) {x y : S} (hxy : x ≠ y) :
    0 ≤ q x y := hq hxy

/-- Pointwise nonnegativity everywhere implies off-diagonal nonnegativity. -/
theorem hasNonnegOffDiag_of_nonneg {q : S → S → ℝ} (hq : ∀ x y, 0 ≤ q x y) : HasNonnegOffDiag q :=
  fun x y _ ↦ hq x y

/-- The zero rate kernel has nonnegative off-diagonal entries. -/
theorem hasNonnegOffDiag_zero : HasNonnegOffDiag (0 : S → S → ℝ) := fun _ _ _ ↦ le_rfl

/-- Off-diagonal nonnegativity is closed under addition of rate kernels. -/
theorem HasNonnegOffDiag.add {q₁ q₂ : S → S → ℝ} (h₁ : HasNonnegOffDiag q₁)
    (h₂ : HasNonnegOffDiag q₂) : HasNonnegOffDiag (q₁ + q₂) := fun _ _ h ↦ add_nonneg (h₁ h) (h₂ h)

/-- Off-diagonal nonnegativity is closed under nonnegative scalar multiplication. -/
theorem HasNonnegOffDiag.smul {q : S → S → ℝ} (hq : HasNonnegOffDiag q) {c : ℝ} (hc : 0 ≤ c) :
    HasNonnegOffDiag (c • q) := fun _ _ hxy ↦ mul_nonneg hc (hq hxy)

/-- Any nonnegative constant kernel has nonnegative off-diagonal entries. -/
theorem hasNonnegOffDiag_const {c : ℝ} (hc : 0 ≤ c) : HasNonnegOffDiag (fun _ _ : S ↦ c) :=
  fun _ _ _ ↦ hc

/-- The constant unit rate kernel $q \equiv 1$ has nonnegative off-diagonal entries. -/
theorem hasNonnegOffDiag_const_one : HasNonnegOffDiag (fun _ _ : S ↦ (1 : ℝ)) :=
  hasNonnegOffDiag_const zero_le_one

/-- On any nontrivial state space $S$, $q \equiv 1$ is a nonzero `HasNonnegOffDiag` kernel. -/
theorem exists_hasNonnegOffDiag [Nontrivial S] : ∃ q : S → S → ℝ, q ≠ 0 ∧ HasNonnegOffDiag q :=
  let ⟨a, _⟩ := exists_pair_ne S
  ⟨fun _ _ ↦ 1, fun h ↦ one_ne_zero (congrFun (congrFun h a) a), hasNonnegOffDiag_const_one⟩

/-- On any nontrivial state space $S$, $q \equiv -1$ fails `HasNonnegOffDiag`. -/
theorem not_hasNonnegOffDiag_const_neg_one [Nontrivial S] :
    ¬ HasNonnegOffDiag (fun _ _ : S ↦ (-1 : ℝ)) :=
  let ⟨_, _, hab⟩ := exists_pair_ne S; fun h ↦ by linarith [h hab]

/-- Every nontrivial state space admits a rate kernel failing `HasNonnegOffDiag`. -/
theorem exists_not_hasNonnegOffDiag [Nontrivial S] : ∃ q : S → S → ℝ, ¬ HasNonnegOffDiag q :=
  ⟨fun _ _ ↦ -1, not_hasNonnegOffDiag_const_neg_one⟩

end OffDiag

section FintypeOperators

variable {S : Type*} [Fintype S]

/-- The discrete Markov jump generator $(L_q g)(x) = \sum_{y \in S} q(x, y)(g(y) - g(x))$. -/
def jumpGenerator (q : S → S → ℝ) (g : S → ℝ) (x : S) : ℝ := ∑ y : S, q x y * (g y - g x)

/-- Definitional expansion of `jumpGenerator`. -/
theorem jumpGenerator_def (q : S → S → ℝ) (g : S → ℝ) :
    jumpGenerator q g = fun x ↦ ∑ y : S, q x y * (g y - g x) := rfl

/-- Pointwise evaluation of `jumpGenerator`. -/
@[simp, grind =] theorem jumpGenerator_apply (q : S → S → ℝ) (g : S → ℝ) (x : S) :
    jumpGenerator q g x = ∑ y : S, q x y * (g y - g x) := rfl

/-- Two rate kernels agreeing off the diagonal define the same `jumpGenerator`. -/
theorem jumpGenerator_congr_offDiag {q₁ q₂ : S → S → ℝ}
    (hq : ∀ ⦃x y : S⦄, x ≠ y → q₁ x y = q₂ x y) (g : S → ℝ) :
    jumpGenerator q₁ g = jumpGenerator q₂ g := by
  ext x; exact Finset.sum_congr rfl fun y _ ↦ by
    by_cases hxy : x = y <;> [simp [hxy]; rw [hq hxy]]

/-- Off-diagonal sum representation of `jumpGenerator` omitting $y = x$. -/
theorem jumpGenerator_eq_sum_erase [DecidableEq S] (q : S → S → ℝ) (g : S → ℝ) (x : S) :
    jumpGenerator q g x = ∑ y ∈ Finset.univ.erase x, q x y * (g y - g x) := by
  rw [jumpGenerator_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ x), sub_self, mul_zero,
    zero_add]

/-- A Markov jump generator vanishes identically on constant observables. -/
theorem jumpGenerator_const (q : S → S → ℝ) (c : ℝ) : jumpGenerator q (fun _ ↦ c) = 0 := by
  ext x; simp

/-- Pointwise vanishing of `jumpGenerator` on constant observables. -/
theorem jumpGenerator_const_apply (q : S → S → ℝ) (c : ℝ) (x : S) :
    jumpGenerator q (fun _ ↦ c) x = 0 := by simp

/-- A Markov jump generator maps the zero observable to zero. -/
theorem jumpGenerator_zero (q : S → S → ℝ) : jumpGenerator q 0 = 0 := by ext x; simp

/-- Additivity of `jumpGenerator` in the observable argument. -/
theorem jumpGenerator_add (q : S → S → ℝ) (f g : S → ℝ) :
    jumpGenerator q (f + g) = jumpGenerator q f + jumpGenerator q g := by
  ext x; simpa [← Finset.sum_add_distrib] using Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Negation equivariance of `jumpGenerator` in the observable argument. -/
theorem jumpGenerator_neg (q : S → S → ℝ) (g : S → ℝ) :
    jumpGenerator q (-g) = -jumpGenerator q g := by
  ext x; simpa [← Finset.sum_neg_distrib] using Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Subtraction linearity of `jumpGenerator` in the observable argument. -/
theorem jumpGenerator_sub (q : S → S → ℝ) (f g : S → ℝ) :
    jumpGenerator q (f - g) = jumpGenerator q f - jumpGenerator q g := by
  rw [sub_eq_add_neg, jumpGenerator_add, jumpGenerator_neg, sub_eq_add_neg]

/-- Scalar homogeneity of `jumpGenerator` in the observable argument. -/
theorem jumpGenerator_smul (q : S → S → ℝ) (c : ℝ) (g : S → ℝ) :
    jumpGenerator q (c • g) = c • jumpGenerator q g := by
  ext x; simpa [Finset.mul_sum] using Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Shifting an observable by an additive constant leaves `jumpGenerator` unchanged. -/
theorem jumpGenerator_add_const (q : S → S → ℝ) (g : S → ℝ) (c : ℝ) :
    jumpGenerator q (fun y ↦ g y + c) = jumpGenerator q g := by
  ext x; simp [add_sub_add_right_eq_sub]

/-- Subtracting a constant from an observable leaves `jumpGenerator` unchanged. -/
theorem jumpGenerator_sub_const (q : S → S → ℝ) (g : S → ℝ) (c : ℝ) :
    jumpGenerator q (fun y ↦ g y - c) = jumpGenerator q g := by
  ext x; simp [sub_sub_sub_cancel_right]

/-- The zero rate kernel induces the zero jump generator. -/
theorem jumpGenerator_zero_left (g : S → ℝ) : jumpGenerator (0 : S → S → ℝ) g = 0 := by ext x; simp

/-- Additivity of `jumpGenerator` in the rate kernel $q$. -/
theorem jumpGenerator_add_left (q₁ q₂ : S → S → ℝ) (g : S → ℝ) :
    jumpGenerator (q₁ + q₂) g = jumpGenerator q₁ g + jumpGenerator q₂ g := by
  ext x; simp only [jumpGenerator_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `jumpGenerator` in the rate kernel $q$. -/
theorem jumpGenerator_smul_left (c : ℝ) (q : S → S → ℝ) (g : S → ℝ) :
    jumpGenerator (c • q) g = c • jumpGenerator q g := by
  ext x; simp only [jumpGenerator_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Positive maximum principle: at any global maximizer $x$ of $g$, $(L_q g)(x) \le 0$. -/
theorem jumpGenerator_nonpos_of_isMax {q : S → S → ℝ} {g : S → ℝ} {x : S}
    (hmax : ∀ y, g y ≤ g x) (hq : HasNonnegOffDiag q) : jumpGenerator q g x ≤ 0 :=
  Finset.sum_nonpos fun y _ ↦ by
    by_cases hxy : x = y <;>
      [simp [hxy]; exact mul_nonpos_of_nonneg_of_nonpos (hq hxy) (sub_nonpos.mpr (hmax y))]

/-- Minimum principle: at any global minimizer $x$ of $g$, $0 \le (L_q g)(x)$. -/
theorem jumpGenerator_nonneg_of_isMin {q : S → S → ℝ} {g : S → ℝ} {x : S}
    (hmin : ∀ y, g x ≤ g y) (hq : HasNonnegOffDiag q) : 0 ≤ jumpGenerator q g x := by
  have h := jumpGenerator_nonpos_of_isMax (g := -g) (fun y ↦ neg_le_neg (hmin y)) hq
  rw [jumpGenerator_neg, Pi.neg_apply] at h; linarith

/-- The jump generator $L_q$ bundled as a continuous linear endomorphism of $S \to \mathbb{R}$. -/
def jumpGeneratorCLM (q : S → S → ℝ) : (S → ℝ) →L[ℝ] (S → ℝ) :=
  ContinuousLinearMap.pi fun x ↦ ∑ y : S, q x y •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) y -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) x)

/-- Definitional expansion of `jumpGeneratorCLM`. -/
theorem jumpGeneratorCLM_def (q : S → S → ℝ) : jumpGeneratorCLM q =
    ContinuousLinearMap.pi fun x ↦ ∑ y : S, q x y •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) y -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) x) := rfl

/-- Action of `jumpGeneratorCLM q` coincides with `jumpGenerator q`. -/
@[simp, grind =] theorem jumpGeneratorCLM_apply (q : S → S → ℝ) (g : S → ℝ) :
    jumpGeneratorCLM q g = jumpGenerator q g := by ext x; simp [jumpGeneratorCLM]

/-- `jumpGeneratorCLM` vanishes on constant observables. -/
theorem jumpGeneratorCLM_const (q : S → S → ℝ) (c : ℝ) : jumpGeneratorCLM q (fun _ ↦ c) = 0 := by
  rw [jumpGeneratorCLM_apply, jumpGenerator_const]

/-- `jumpGeneratorCLM` maps the zero rate kernel to the zero operator. -/
theorem jumpGeneratorCLM_zero : jumpGeneratorCLM (0 : S → S → ℝ) = 0 := by ext g x; simp

/-- `jumpGeneratorCLM` is additive in the rate kernel. -/
theorem jumpGeneratorCLM_add (q₁ q₂ : S → S → ℝ) :
    jumpGeneratorCLM (q₁ + q₂) = jumpGeneratorCLM q₁ + jumpGeneratorCLM q₂ := by
  ext g; simp only [add_apply, jumpGeneratorCLM_apply, jumpGenerator_add_left]

/-- `jumpGeneratorCLM` is homogeneous with respect to scalar multiples of the rate kernel. -/
theorem jumpGeneratorCLM_smul (c : ℝ) (q : S → S → ℝ) :
    jumpGeneratorCLM (c • q) = c • jumpGeneratorCLM q := by
  ext g; simp only [smul_apply, jumpGeneratorCLM_apply, jumpGenerator_smul_left]

/-- Conservative zero-row-sum rate matrix $Q_q \in \mathbb{R}^{S \times S}$ of $q$. -/
def jumpRateMatrix (q : S → S → ℝ) : Matrix S S ℝ := by
  classical exact fun x y ↦ if x = y then -∑ z ∈ Finset.univ.erase x, q x z else q x y

/-- Entrywise definitional expansion of `jumpRateMatrix`. -/
theorem jumpRateMatrix_def [DecidableEq S] (q : S → S → ℝ) (x y : S) :
    jumpRateMatrix q x y = if x = y then -∑ z ∈ Finset.univ.erase x, q x z else q x y := by
  simp only [jumpRateMatrix]; split_ifs <;> [(congr 2; ext z; simp); rfl]

/-- Off-diagonal entries of `jumpRateMatrix q` agree with `q`. -/
theorem jumpRateMatrix_of_ne (q : S → S → ℝ) {x y : S} (hxy : x ≠ y) :
    jumpRateMatrix q x y = q x y := by classical simp [jumpRateMatrix, hxy]

/-- Diagonal entries of `jumpRateMatrix q` equal the negated outgoing off-diagonal rate sum. -/
theorem jumpRateMatrix_diag [DecidableEq S] (q : S → S → ℝ) (x : S) :
    jumpRateMatrix q x x = -∑ z ∈ Finset.univ.erase x, q x z := by rw [jumpRateMatrix_def]; simp

/-- Every row of `jumpRateMatrix q` sums to zero. -/
theorem sum_jumpRateMatrix_row (q : S → S → ℝ) (x : S) : ∑ y : S, jumpRateMatrix q x y = 0 := by
  classical
  have hrest : ∑ y ∈ Finset.univ.erase x, jumpRateMatrix q x y = ∑ y ∈ Finset.univ.erase x, q x y :=
    Finset.sum_congr rfl fun y hy ↦ jumpRateMatrix_of_ne q (Finset.ne_of_mem_erase hy).symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), jumpRateMatrix_diag, hrest, neg_add_cancel]

/-- `jumpRateMatrix q` has nonnegative off-diagonal entries if and only if `q` does. -/
theorem hasNonnegOffDiag_jumpRateMatrix_iff {q : S → S → ℝ} :
    HasNonnegOffDiag (jumpRateMatrix q) ↔ HasNonnegOffDiag q :=
  forall₂_congr fun _ _ ↦ imp_congr_right fun hxy ↦ by rw [jumpRateMatrix_of_ne q hxy]

/-- Replacing $q$ by its conservative rate matrix leaves `jumpGenerator` unchanged. -/
theorem jumpGenerator_jumpRateMatrix (q : S → S → ℝ) (g : S → ℝ) :
    jumpGenerator (jumpRateMatrix q) g = jumpGenerator q g :=
  jumpGenerator_congr_offDiag (fun _ _ hxy ↦ jumpRateMatrix_of_ne q hxy) g

/-- Matrix-vector multiplication by `jumpRateMatrix q` coincides with `jumpGenerator q`. -/
theorem jumpRateMatrix_mulVec (q : S → S → ℝ) (g : S → ℝ) :
    jumpRateMatrix q *ᵥ g = jumpGenerator q g := by
  classical
  ext x
  have hrest : ∑ y ∈ Finset.univ.erase x, jumpRateMatrix q x y * g y =
      ∑ y ∈ Finset.univ.erase x, q x y * g y :=
    Finset.sum_congr rfl fun y hy ↦ by rw [jumpRateMatrix_of_ne q (Finset.ne_of_mem_erase hy).symm]
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    jumpRateMatrix_diag, jumpGenerator_eq_sum_erase, hrest, neg_mul, Finset.sum_mul]
  simp only [mul_sub, Finset.sum_sub_distrib]; ring

/-- Pointwise evaluation of matrix-vector multiplication by `jumpRateMatrix q`. -/
@[simp, grind =] theorem jumpRateMatrix_mulVec_apply (q : S → S → ℝ) (g : S → ℝ) (x : S) :
    (jumpRateMatrix q *ᵥ g) x = jumpGenerator q g x := by rw [jumpRateMatrix_mulVec]

/-! ### Continuous-time jump semigroup and Poisson uniformization -/

/-- The continuous-time jump semigroup $P_t^q = \exp(t L_q)$ on $S \to \mathbb{R}$. -/
def jumpSemigroup (q : S → S → ℝ) (t : ℝ) : (S → ℝ) →L[ℝ] (S → ℝ) :=
  NormedSpace.exp (t • jumpGeneratorCLM q)

/-- Definitional expansion of `jumpSemigroup`. -/
theorem jumpSemigroup_def (q : S → S → ℝ) (t : ℝ) :
    jumpSemigroup q t = NormedSpace.exp (t • jumpGeneratorCLM q) := rfl

/-- At time $t = 0$, the jump semigroup is the identity operator. -/
@[simp] theorem jumpSemigroup_zero (q : S → S → ℝ) :
    jumpSemigroup q 0 = ContinuousLinearMap.id ℝ (S → ℝ) := by
  rw [jumpSemigroup_def, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_def]

/-- Evaluating the jump semigroup at time $t = 0$ leaves every observable unchanged. -/
theorem jumpSemigroup_zero_apply (q : S → S → ℝ) (f : S → ℝ) : jumpSemigroup q 0 f = f := by simp

/-- The zero rate kernel generates the identity semigroup at every time $t \in \mathbb{R}$. -/
theorem jumpSemigroup_zero_left (t : ℝ) :
    jumpSemigroup (0 : S → S → ℝ) t = ContinuousLinearMap.id ℝ (S → ℝ) := by
  rw [jumpSemigroup_def, jumpGeneratorCLM_zero, smul_zero, NormedSpace.exp_zero,
    ContinuousLinearMap.one_def]

/-- One-parameter semigroup composition law $P_{s+t}^q = P_s^q \circ P_t^q$. -/
theorem jumpSemigroup_add (q : S → S → ℝ) (s t : ℝ) :
    jumpSemigroup q (s + t) = (jumpSemigroup q s).comp (jumpSemigroup q t) :=
  ContinuousLinearMap.exp_add_smul (jumpGeneratorCLM q) s t

/-- Action form of the semigroup composition law: $P_{s+t}^q f = P_s^q (P_t^q f)$. -/
theorem jumpSemigroup_apply_add (q : S → S → ℝ) (s t : ℝ) (f : S → ℝ) :
    jumpSemigroup q (s + t) f = jumpSemigroup q s (jumpSemigroup q t f) := by
  rw [jumpSemigroup_add, ContinuousLinearMap.comp_apply]

/-- The jump semigroup preserves constant observables at all times $t \in \mathbb{R}$. -/
@[simp] theorem jumpSemigroup_const (q : S → S → ℝ) (t : ℝ) (c : ℝ) :
    jumpSemigroup q t (fun _ ↦ c) = fun _ ↦ c :=
  ContinuousLinearMap.exp_apply_of_apply_eq_zero <| by
    rw [smul_apply, jumpGeneratorCLM_const, smul_zero]

/-- Continuity of the operator-valued map $t \mapsto P_t^q$. -/
theorem continuous_jumpSemigroup (q : S → S → ℝ) : Continuous (jumpSemigroup q) :=
  (differentiable_exp_smul_const (𝕂 := ℝ) (jumpGeneratorCLM q)).continuous

/-- Continuity of the observable trajectory $t \mapsto P_t^q f$. -/
theorem continuous_jumpSemigroup_apply (q : S → S → ℝ) (f : S → ℝ) :
    Continuous (fun t ↦ jumpSemigroup q t f) :=
  (continuous_jumpSemigroup q).clm_apply continuous_const

/-- Continuity of the coordinate trajectory $t \mapsto (P_t^q f)(x)$. -/
theorem continuous_jumpSemigroup_eval (q : S → S → ℝ) (f : S → ℝ) (x : S) :
    Continuous (fun t ↦ jumpSemigroup q t f x) :=
  (continuous_apply x).comp (continuous_jumpSemigroup_apply q f)

/-- Operator-level commutation $L_q \circ P_t^q = P_t^q \circ L_q$ for all $t \in \mathbb{R}$. -/
theorem jumpGeneratorCLM_comp_jumpSemigroup (q : S → S → ℝ) (t : ℝ) :
    (jumpGeneratorCLM q).comp (jumpSemigroup q t) = (jumpSemigroup q t).comp (jumpGeneratorCLM q) :=
  (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (jumpGeneratorCLM q) t).unique
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) (jumpGeneratorCLM q) t)

/-- Generator–semigroup commutation $L_q (P_t^q f) = P_t^q (L_q f)$. -/
theorem jumpGenerator_jumpSemigroup_comm (q : S → S → ℝ) (t : ℝ) (f : S → ℝ) :
    jumpGenerator q (jumpSemigroup q t f) = jumpSemigroup q t (jumpGenerator q f) := by
  simpa using DFunLike.congr_fun (jumpGeneratorCLM_comp_jumpSemigroup q t) f

/-- Operator-valued time derivative of `jumpSemigroup`. -/
theorem hasDerivAt_jumpSemigroup_clm (q : S → S → ℝ) (t₀ : ℝ) :
    HasDerivAt (jumpSemigroup q) ((jumpGeneratorCLM q).comp (jumpSemigroup q t₀)) t₀ :=
  hasDerivAt_exp_smul_const' (𝕂 := ℝ) (jumpGeneratorCLM q) t₀

/-- Function-valued Kolmogorov time derivative of $t \mapsto P_t^q f$. -/
theorem hasDerivAt_jumpSemigroup_apply (q : S → S → ℝ) (f : S → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ jumpSemigroup q t f) (jumpGenerator q (jumpSemigroup q t₀ f)) t₀ := by
  simpa using (hasDerivAt_jumpSemigroup_clm q t₀).clm_apply (hasDerivAt_const t₀ f)

/-- Pointwise Kolmogorov derivative of $t \mapsto (P_t^q f)(x)$ in forward form. -/
theorem hasDerivAt_jumpSemigroup (q : S → S → ℝ) (f : S → ℝ) (x : S) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ jumpSemigroup q t f x) (jumpGenerator q (jumpSemigroup q t₀ f) x) t₀ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) x).hasFDerivAt.comp_hasDerivAt t₀
    (hasDerivAt_jumpSemigroup_apply q f t₀)

/-- Pointwise Kolmogorov derivative of $t \mapsto (P_t^q f)(x)$ in backward form. -/
theorem hasDerivAt_jumpSemigroup_backward (q : S → S → ℝ) (f : S → ℝ) (x : S) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ jumpSemigroup q t f x) (jumpSemigroup q t₀ (jumpGenerator q f) x) t₀ := by
  rw [← jumpGenerator_jumpSemigroup_comm]; exact hasDerivAt_jumpSemigroup q f x t₀

/-- Strictly positive uniformization clock rate $\Lambda_q = 1 + \sum_{x, y \in S} |q(x, y)|$. -/
def unifClockRate (q : S → S → ℝ) : ℝ := 1 + ∑ x, ∑ y, |q x y|

/-- Definitional expansion of `unifClockRate`. -/
theorem unifClockRate_def (q : S → S → ℝ) : unifClockRate q = 1 + ∑ x, ∑ y, |q x y| := rfl

/-- The uniformization clock rate is at least $1$. -/
theorem one_le_unifClockRate (q : S → S → ℝ) : 1 ≤ unifClockRate q :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Strict positivity $0 < \Lambda_q$ of the uniformization clock rate. -/
theorem unifClockRate_pos (q : S → S → ℝ) : 0 < unifClockRate q :=
  zero_lt_one.trans_le (one_le_unifClockRate q)

/-- The uniformization clock rate is nonzero. -/
theorem unifClockRate_ne_zero (q : S → S → ℝ) : unifClockRate q ≠ 0 := (unifClockRate_pos q).ne'

/-- Uniformized one-step operator $K_q = I + \Lambda_q^{-1} L_q$ on $S \to \mathbb{R}$. -/
def unifStepCLM (q : S → S → ℝ) : (S → ℝ) →L[ℝ] (S → ℝ) :=
  ContinuousLinearMap.id ℝ (S → ℝ) + (unifClockRate q)⁻¹ • jumpGeneratorCLM q

/-- Definitional expansion of `unifStepCLM`. -/
theorem unifStepCLM_def (q : S → S → ℝ) : unifStepCLM q =
    ContinuousLinearMap.id ℝ (S → ℝ) + (unifClockRate q)⁻¹ • jumpGeneratorCLM q := rfl

/-- Pointwise evaluation of the uniformized one-step operator `unifStepCLM`. -/
@[simp, grind =] theorem unifStepCLM_apply (q : S → S → ℝ) (f : S → ℝ) (x : S) :
    unifStepCLM q f x = f x + (unifClockRate q)⁻¹ * jumpGenerator q f x := by simp [unifStepCLM]

/-- Recovery of `jumpGeneratorCLM` from `unifStepCLM`: $L_q = \Lambda_q (K_q - I)$. -/
theorem jumpGeneratorCLM_eq_unifClockRate_smul (q : S → S → ℝ) :
    jumpGeneratorCLM q = unifClockRate q • (unifStepCLM q - ContinuousLinearMap.id ℝ (S → ℝ)) := by
  rw [unifStepCLM_def, add_sub_cancel_left, smul_smul,
    mul_inv_cancel₀ (unifClockRate_ne_zero q), one_smul]

/-- The uniformized step operator fixes every constant observable. -/
theorem unifStepCLM_const (q : S → S → ℝ) (c : ℝ) : unifStepCLM q (fun _ ↦ c) = fun _ ↦ c := by
  ext x; simp

/-- Every power of `unifStepCLM q` fixes constant observables. -/
theorem unifStepCLM_pow_const (q : S → S → ℝ) (n : ℕ) (c : ℝ) :
    (unifStepCLM q ^ n) (fun _ ↦ c) = fun _ ↦ c :=
  Nat.rec rfl (fun _ ih ↦ by rw [pow_succ', mul_apply_eq_comp, ih, unifStepCLM_const]) n

/-- Under `HasNonnegOffDiag q`, `unifStepCLM q` preserves pointwise nonnegativity. -/
theorem unifStepCLM_nonneg {q : S → S → ℝ} (hq : HasNonnegOffDiag q) {f : S → ℝ}
    (hf : ∀ y, 0 ≤ f y) (x : S) : 0 ≤ unifStepCLM q f x := by
  classical
  rw [unifStepCLM_apply, jumpGenerator_eq_sum_erase]
  set s := ∑ y ∈ Finset.univ.erase x, q x y
  have hsplit : f x + (unifClockRate q)⁻¹ * ∑ y ∈ Finset.univ.erase x, q x y * (f y - f x) =
      (1 - (unifClockRate q)⁻¹ * s) * f x +
        (unifClockRate q)⁻¹ * ∑ y ∈ Finset.univ.erase x, q x y * f y := by
    simp only [s, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
  have hle : s ≤ unifClockRate q := by
    have h1 := (Finset.sum_le_sum fun y (_ : y ∈ Finset.univ.erase x) ↦ le_abs_self (q x y)).trans
      (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)
    have h2 := Finset.single_le_sum (f := fun u : S ↦ ∑ y, |q u y|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)
    rw [unifClockRate_def]; linarith
  have hdiag : 0 ≤ 1 - (unifClockRate q)⁻¹ * s := by
    rw [sub_nonneg, inv_mul_eq_div, div_le_one (unifClockRate_pos q)]; exact hle
  rw [hsplit]
  exact add_nonneg (mul_nonneg hdiag (hf x)) (mul_nonneg (inv_nonneg.mpr (unifClockRate_pos q).le)
    (Finset.sum_nonneg fun y hy ↦ mul_nonneg (hq (Finset.ne_of_mem_erase hy).symm) (hf y)))

/-- Under `HasNonnegOffDiag q`, every iterate `unifStepCLM q ^ n` preserves nonnegativity. -/
theorem unifStepCLM_pow_nonneg {q : S → S → ℝ} (hq : HasNonnegOffDiag q) (n : ℕ) {f : S → ℝ}
    (hf : ∀ y, 0 ≤ f y) (x : S) : 0 ≤ (unifStepCLM q ^ n) f x :=
  Nat.rec hf (fun _ ih y ↦ by rw [pow_succ', mul_apply_eq_comp]; exact unifStepCLM_nonneg hq ih y)
    n x

/-- Under `HasNonnegOffDiag q`, `unifStepCLM q` is pointwise order-preserving. -/
theorem unifStepCLM_mono {q : S → S → ℝ} (hq : HasNonnegOffDiag q) {f g : S → ℝ}
    (hfg : ∀ y, f y ≤ g y) (x : S) : unifStepCLM q f x ≤ unifStepCLM q g x := by
  have h := unifStepCLM_nonneg hq (f := g - f) (fun y ↦ sub_nonneg.mpr (hfg y)) x
  rwa [map_sub, Pi.sub_apply, sub_nonneg] at h

/-- Under `HasNonnegOffDiag q`, every iterate `unifStepCLM q ^ n` is pointwise order-preserving. -/
theorem unifStepCLM_pow_mono {q : S → S → ℝ} (hq : HasNonnegOffDiag q) (n : ℕ) {f g : S → ℝ}
    (hfg : ∀ y, f y ≤ g y) (x : S) : (unifStepCLM q ^ n) f x ≤ (unifStepCLM q ^ n) g x := by
  have h := unifStepCLM_pow_nonneg hq n (f := g - f) (fun y ↦ sub_nonneg.mpr (hfg y)) x
  rwa [map_sub, Pi.sub_apply, sub_nonneg] at h

/-- Pointwise $L^\infty$ contraction of `unifStepCLM q` under `HasNonnegOffDiag q`. -/
theorem abs_unifStepCLM_le {q : S → S → ℝ} (hq : HasNonnegOffDiag q) {C : ℝ} {f : S → ℝ}
    (hf : ∀ y, |f y| ≤ C) (x : S) : |unifStepCLM q f x| ≤ C := abs_le.mpr
  ⟨by simpa [unifStepCLM_const] using unifStepCLM_mono hq (fun y ↦ (abs_le.mp (hf y)).1) x,
   by simpa [unifStepCLM_const] using unifStepCLM_mono hq (fun y ↦ (abs_le.mp (hf y)).2) x⟩

/-- Pointwise $L^\infty$ contraction of all iterates `unifStepCLM q ^ n`. -/
theorem abs_unifStepCLM_pow_le {q : S → S → ℝ} (hq : HasNonnegOffDiag q) (n : ℕ) {C : ℝ}
    {f : S → ℝ} (hf : ∀ y, |f y| ≤ C) (x : S) : |(unifStepCLM q ^ n) f x| ≤ C := abs_le.mpr
  ⟨by simpa [unifStepCLM_pow_const] using
      unifStepCLM_pow_mono hq n (fun y ↦ (abs_le.mp (hf y)).1) x,
   by simpa [unifStepCLM_pow_const] using
      unifStepCLM_pow_mono hq n (fun y ↦ (abs_le.mp (hf y)).2) x⟩

/-- Supremum-norm contraction $\|K_q f\| \le \|f\|$ under `HasNonnegOffDiag q`. -/
theorem norm_unifStepCLM_apply_le {q : S → S → ℝ} (hq : HasNonnegOffDiag q) (f : S → ℝ) :
    ‖unifStepCLM q f‖ ≤ ‖f‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun x ↦
  abs_unifStepCLM_le hq (fun y ↦ norm_le_pi_norm f y) x

/-- Exact **Poisson uniformization series** for $(P_t^q f)(x)$. -/
theorem hasSum_jumpSemigroup_unif (q : S → S → ℝ) (t : ℝ) (f : S → ℝ) (x : S) :
    HasSum (fun n : ℕ ↦ Real.exp (-unifClockRate q * t) *
      ((unifClockRate q * t) ^ n / (n.factorial : ℝ)) * ((unifStepCLM q ^ n) f x))
      (jumpSemigroup q t f x) := by
  let A := (S → ℝ) →L[ℝ] (S → ℝ)
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  set Λ := unifClockRate q; set K := unifStepCLM q
  have hsplit : t • jumpGeneratorCLM q = (-Λ * t) • (1 : A) + (Λ * t) • K := by
    ext g y; rw [jumpGeneratorCLM_eq_unifClockRate_smul, ContinuousLinearMap.one_def]
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.id_apply, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hexp : jumpSemigroup q t = Real.exp (-Λ * t) • NormedSpace.exp ((Λ * t) • K) := by
    rw [jumpSemigroup_def, hsplit,
      NormedSpace.exp_add_of_commute (((Commute.one_left K).smul_left _).smul_right _),
      NormedSpace.exp_real_smul_one, smul_mul_assoc, one_mul]
  have hsum := (((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ((Λ * t) • K)).mapL
    (ContinuousLinearMap.apply ℝ (S → ℝ) f)).mapL
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) x)).mul_left (Real.exp (-Λ * t))
  simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.proj_apply] at hsum
  have htarget : Real.exp (-Λ * t) * NormedSpace.exp ((Λ * t) • K) f x =
      jumpSemigroup q t f x := by rw [hexp, smul_apply, Pi.smul_apply, smul_eq_mul]
  rw [htarget] at hsum; refine hsum.congr_fun fun n ↦ ?_
  simp only [smul_pow, smul_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Summability of the Poisson uniformization series for `jumpSemigroup`. -/
theorem summable_jumpSemigroup_unif (q : S → S → ℝ) (t : ℝ) (f : S → ℝ) (x : S) :
    Summable fun n : ℕ ↦ Real.exp (-unifClockRate q * t) *
      ((unifClockRate q * t) ^ n / (n.factorial : ℝ)) * ((unifStepCLM q ^ n) f x) :=
  (hasSum_jumpSemigroup_unif q t f x).summable

/-- `tsum` formula for `jumpSemigroup` via Poisson uniformization. -/
theorem jumpSemigroup_eq_tsum_unif (q : S → S → ℝ) (t : ℝ) (f : S → ℝ) (x : S) :
    jumpSemigroup q t f x = ∑' n : ℕ, Real.exp (-unifClockRate q * t) *
      ((unifClockRate q * t) ^ n / (n.factorial : ℝ)) * ((unifStepCLM q ^ n) f x) :=
  (hasSum_jumpSemigroup_unif q t f x).tsum_eq.symm

/-- Positivity of `jumpSemigroup` at times $t \ge 0$ under `HasNonnegOffDiag q`. -/
theorem jumpSemigroup_nonneg {q : S → S → ℝ} (hq : HasNonnegOffDiag q) {t : ℝ} (ht : 0 ≤ t)
    {f : S → ℝ} (hf : ∀ y, 0 ≤ f y) (x : S) : 0 ≤ jumpSemigroup q t f x :=
  (hasSum_jumpSemigroup_unif q t f x).nonneg fun n ↦ mul_nonneg
    (mul_nonneg (Real.exp_nonneg _)
      (div_nonneg (pow_nonneg (mul_nonneg (unifClockRate_pos q).le ht) n) (Nat.cast_nonneg _)))
    (unifStepCLM_pow_nonneg hq n hf x)

/-- Order monotonicity of `jumpSemigroup` at times $t \ge 0$ under `HasNonnegOffDiag q`. -/
theorem jumpSemigroup_mono {q : S → S → ℝ} (hq : HasNonnegOffDiag q) {t : ℝ} (ht : 0 ≤ t)
    {f g : S → ℝ} (hfg : ∀ y, f y ≤ g y) (x : S) :
    jumpSemigroup q t f x ≤ jumpSemigroup q t g x := by
  have h := jumpSemigroup_nonneg hq ht (f := g - f) (fun y ↦ sub_nonneg.mpr (hfg y)) x
  rwa [map_sub, Pi.sub_apply, sub_nonneg] at h

/-- Pointwise supremum contraction $|(P_t^q f)(x)| \le C$ for $t \ge 0$. -/
theorem abs_jumpSemigroup_le {q : S → S → ℝ} (hq : HasNonnegOffDiag q) {t C : ℝ} (ht : 0 ≤ t)
    {f : S → ℝ} (hf : ∀ y, |f y| ≤ C) (x : S) : |jumpSemigroup q t f x| ≤ C := abs_le.mpr
  ⟨by simpa [jumpSemigroup_const] using jumpSemigroup_mono hq ht (fun y ↦ (abs_le.mp (hf y)).1) x,
   by simpa [jumpSemigroup_const] using jumpSemigroup_mono hq ht (fun y ↦ (abs_le.mp (hf y)).2) x⟩

/-- Uniform norm contraction $\|P_t^q f\| \le C$ for $0 \le t$ and $0 \le C$. -/
theorem norm_jumpSemigroup_le_of_abs_le {q : S → S → ℝ} (hq : HasNonnegOffDiag q) {t C : ℝ}
    (ht : 0 ≤ t) (hC : 0 ≤ C) {f : S → ℝ} (hf : ∀ y, |f y| ≤ C) : ‖jumpSemigroup q t f‖ ≤ C :=
  (pi_norm_le_iff_of_nonneg hC).mpr fun x ↦ abs_jumpSemigroup_le hq ht hf x

/-- Supremum-norm contraction $\|P_t^q f\| \le \|f\|$ for $0 \le t$ under `HasNonnegOffDiag q`. -/
theorem norm_jumpSemigroup_apply_le {q : S → S → ℝ} (hq : HasNonnegOffDiag q) {t : ℝ}
    (ht : 0 ≤ t) (f : S → ℝ) : ‖jumpSemigroup q t f‖ ≤ ‖f‖ :=
  norm_jumpSemigroup_le_of_abs_le hq ht (norm_nonneg f) fun y ↦ norm_le_pi_norm f y

/-- Operator-norm bound $\|P_t^q\| \le 1$ for $0 \le t$ under `HasNonnegOffDiag q`. -/
theorem norm_jumpSemigroup_le {q : S → S → ℝ} (hq : HasNonnegOffDiag q) {t : ℝ} (ht : 0 ≤ t) :
    ‖jumpSemigroup q t‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
  simpa only [one_mul] using norm_jumpSemigroup_apply_le hq ht f

end FintypeOperators

/-! ### $L^2(\mu)$-adjoint jump rates, $\mu$-reversibility, jump invariance, and duality -/

section MeasureRates

variable {S : Type*} [MeasurableSpace S]

/-- $L^2(\mu)$-adjoint jump rate $q^*(x, y) = (\mu(\{y\}) / \mu(\{x\})) q(y, x)$ off-diagonal on
$\mu(\{x\}) \ne 0$, and $0$ otherwise. -/
def adjointJumpRate (μ : Measure S) (q : S → S → ℝ) (x y : S) : ℝ := by
  classical exact if x = y ∨ μ.real {x} = 0 then 0 else (μ.real {y} / μ.real {x}) * q y x

/-- Entrywise definitional expansion of `adjointJumpRate`. -/
theorem adjointJumpRate_def [DecidableEq S] (μ : Measure S) (q : S → S → ℝ) (x y : S) :
    adjointJumpRate μ q x y =
      if x = y ∨ μ.real {x} = 0 then 0 else (μ.real {y} / μ.real {x}) * q y x := by
  classical simp [adjointJumpRate]

/-- The adjoint jump rate vanishes identically on the diagonal. -/
@[simp, grind =] theorem adjointJumpRate_diag (μ : Measure S) (q : S → S → ℝ) (x : S) :
    adjointJumpRate μ q x x = 0 := by classical simp [adjointJumpRate]

/-- `adjointJumpRate` vanishes out of any atom with $\mu(\{x\}) = 0$. -/
theorem adjointJumpRate_of_measureReal_eq_zero {μ : Measure S} (q : S → S → ℝ) {x : S}
    (hx : μ.real {x} = 0) (y : S) : adjointJumpRate μ q x y = 0 := by
  classical simp [adjointJumpRate, hx]

/-- Off-diagonal formula for `adjointJumpRate` at positive-mass states $\mu(\{x\}) \ne 0$. -/
theorem adjointJumpRate_of_ne {μ : Measure S} (q : S → S → ℝ) {x y : S} (hxy : x ≠ y)
    (hx : μ.real {x} ≠ 0) : adjointJumpRate μ q x y = (μ.real {y} / μ.real {x}) * q y x := by
  classical simp [adjointJumpRate, hxy, hx]

/-- Off-diagonal nonnegativity is preserved by `adjointJumpRate` for every measure $\mu$. -/
theorem HasNonnegOffDiag.adjointJumpRate (μ : Measure S) {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) : HasNonnegOffDiag (ProbabilityTheory.adjointJumpRate μ q) := by
  classical
  intro x y hxy; dsimp only [ProbabilityTheory.adjointJumpRate]; split_ifs
  · exact le_rfl
  · exact mul_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg) (hq hxy.symm)

/-- The symmetrized jump rate $q^s(x, y) = \frac{1}{2}(q(x, y) + q^*(x, y))$. -/
def symmJumpRate (μ : Measure S) (q : S → S → ℝ) (x y : S) : ℝ :=
  (1 / 2 : ℝ) * (q x y + adjointJumpRate μ q x y)

/-- Definitional evaluation of `symmJumpRate`. -/
@[simp, grind =] theorem symmJumpRate_apply (μ : Measure S) (q : S → S → ℝ) (x y : S) :
    symmJumpRate μ q x y = (1 / 2 : ℝ) * (q x y + adjointJumpRate μ q x y) := rfl

/-- Diagonal entries of `symmJumpRate` equal half the diagonal entries of $q$. -/
theorem symmJumpRate_diag (μ : Measure S) (q : S → S → ℝ) (x : S) :
    symmJumpRate μ q x x = (1 / 2 : ℝ) * q x x := by simp

/-- Off-diagonal nonnegativity is preserved by `symmJumpRate` for every measure $\mu$. -/
theorem HasNonnegOffDiag.symmJumpRate (μ : Measure S) {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) : HasNonnegOffDiag (ProbabilityTheory.symmJumpRate μ q) :=
  fun _ _ hxy ↦ mul_nonneg (by norm_num) (add_nonneg (hq hxy) (hq.adjointJumpRate μ hxy))

/-- Detailed balance ($\mu$-reversibility) $\mu(\{x\}) q(x, y) = \mu(\{y\}) q(y, x)$ ($x \ne y$). -/
def IsJumpReversible (μ : Measure S) (q : S → S → ℝ) : Prop :=
  ∀ ⦃x y : S⦄, x ≠ y → μ.real {x} * q x y = μ.real {y} * q y x

/-- Definitional expansion of `IsJumpReversible`. -/
theorem isJumpReversible_def (μ : Measure S) (q : S → S → ℝ) :
    IsJumpReversible μ q = (∀ ⦃x y : S⦄, x ≠ y → μ.real {x} * q x y = μ.real {y} * q y x) := rfl

/-- Characterization of `IsJumpReversible` via off-diagonal detailed balance. -/
@[simp, grind =] theorem isJumpReversible_iff {μ : Measure S} {q : S → S → ℝ} :
    IsJumpReversible μ q ↔ ∀ ⦃x y : S⦄, x ≠ y → μ.real {x} * q x y = μ.real {y} * q y x := Iff.rfl

/-- Every rate kernel is reversible with respect to the zero measure. -/
theorem isJumpReversible_zero_measure (q : S → S → ℝ) : IsJumpReversible (0 : Measure S) q :=
  fun _ _ _ ↦ by simp

/-- The zero rate kernel is $\mu$-reversible for every measure $\mu$. -/
theorem isJumpReversible_zero (μ : Measure S) : IsJumpReversible μ (0 : S → S → ℝ) :=
  fun _ _ _ ↦ by simp

/-- $\mu$-reversibility is closed under addition of rate kernels. -/
theorem IsJumpReversible.add {μ : Measure S} {q₁ q₂ : S → S → ℝ} (h₁ : IsJumpReversible μ q₁)
    (h₂ : IsJumpReversible μ q₂) : IsJumpReversible μ (q₁ + q₂) :=
  fun _ _ hxy ↦ by simp only [Pi.add_apply, mul_add, h₁ hxy, h₂ hxy]

/-- $\mu$-reversibility is closed under scalar multiplication of rate kernels. -/
theorem IsJumpReversible.smul {μ : Measure S} {q : S → S → ℝ} (hrev : IsJumpReversible μ q)
    (c : ℝ) : IsJumpReversible μ (c • q) :=
  fun _ _ hxy ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, hrev hxy]

/-- $\mu$-reversibility depends only on the off-diagonal entries of $q$. -/
theorem IsJumpReversible.congr_offDiag {μ : Measure S} {q₁ q₂ : S → S → ℝ}
    (hrev : IsJumpReversible μ q₁) (hq : ∀ ⦃x y : S⦄, x ≠ y → q₁ x y = q₂ x y) :
    IsJumpReversible μ q₂ := fun _ _ hxy ↦ by rw [← hq hxy, ← hq hxy.symm]; exact hrev hxy

/-- Under $\mu$-reversibility, $q^*(x, y) = q(x, y)$ whenever $x \ne y$ and $\mu(\{x\}) \ne 0$. -/
theorem IsJumpReversible.adjointJumpRate_eq {μ : Measure S} {q : S → S → ℝ}
    (hrev : IsJumpReversible μ q) {x y : S} (hxy : x ≠ y) (hx : μ.real {x} ≠ 0) :
    adjointJumpRate μ q x y = q x y := by
  rw [adjointJumpRate_of_ne q hxy hx, div_mul_eq_mul_div, ← hrev hxy, mul_div_cancel_left₀ _ hx]

/-- Under $\mu$-reversibility, $q^s(x, y) = q(x, y)$ whenever $x \ne y$ and $\mu(\{x\}) \ne 0$. -/
theorem IsJumpReversible.symmJumpRate_eq {μ : Measure S} {q : S → S → ℝ}
    (hrev : IsJumpReversible μ q) {x y : S} (hxy : x ≠ y) (hx : μ.real {x} ≠ 0) :
    symmJumpRate μ q x y = q x y := by rw [symmJumpRate_apply, hrev.adjointJumpRate_eq hxy hx]; ring

section ReversibleWitnesses

variable [MeasurableSingletonClass S]

/-- Positive witness for `IsJumpReversible`: a symmetric two-state kernel on a uniform pair law. -/
theorem exists_isJumpReversible [Nontrivial S] : ∃ (μ : Measure S) (q : S → S → ℝ),
    IsProbabilityMeasure μ ∧ q ≠ 0 ∧ HasNonnegOffDiag q ∧ IsJumpReversible μ q := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  let μ : Measure S := (2⁻¹ : ENNReal) • Measure.dirac a + (2⁻¹ : ENNReal) • Measure.dirac b
  let q : S → S → ℝ := fun x y ↦ if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then 1 else 0
  refine ⟨μ, q, ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩,
    fun h ↦ by simpa [q] using congrFun (congrFun h a) b,
    fun _ _ _ ↦ by dsimp only [q]; split_ifs <;> norm_num, fun x y _ ↦ ?_⟩
  by_cases h1 : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [μ, q, measureReal_def, hab, hab.symm]
  · have h2 : ¬ ((y = a ∧ x = b) ∨ (y = b ∧ x = a)) := by tauto
    simp [q, h1, h2]

/-- Negative witness for `IsJumpReversible`: a one-way jump out of a Dirac atom fails balance. -/
theorem exists_not_isJumpReversible [Nontrivial S] : ∃ (μ : Measure S) (q : S → S → ℝ),
    IsProbabilityMeasure μ ∧ HasNonnegOffDiag q ∧ ¬ IsJumpReversible μ q := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  let q : S → S → ℝ := fun x y ↦ if x = a ∧ y = b then 1 else 0
  refine ⟨Measure.dirac a, q, inferInstance,
    fun _ _ _ ↦ by dsimp only [q]; split_ifs <;> norm_num, fun hrev ↦ ?_⟩
  have h := hrev hab; simp [q, measureReal_def, hab.symm] at h

end ReversibleWitnesses

end MeasureRates

section InvarianceAndDuality

variable {S : Type*} [Fintype S] [MeasurableSpace S]

/-- Jump invariance of $\mu$ for $q$: $\int_S (L_q g)\,\mathrm{d}\mu = 0$ for every observable. -/
def IsJumpInvariant (μ : Measure S) (q : S → S → ℝ) : Prop :=
  ∀ g : S → ℝ, ∫ x, jumpGenerator q g x ∂μ = 0

/-- Definitional expansion of `IsJumpInvariant`. -/
theorem isJumpInvariant_def (μ : Measure S) (q : S → S → ℝ) :
    IsJumpInvariant μ q = (∀ g : S → ℝ, ∫ x, jumpGenerator q g x ∂μ = 0) := rfl

/-- Characterization of `IsJumpInvariant` via vanishing generator expectation. -/
@[simp, grind =] theorem isJumpInvariant_iff {μ : Measure S} {q : S → S → ℝ} :
    IsJumpInvariant μ q ↔ ∀ g : S → ℝ, ∫ x, jumpGenerator q g x ∂μ = 0 := Iff.rfl

/-- Evaluating jump invariance of $\mu$ for $q$ on an observable $g$. -/
theorem IsJumpInvariant.integral_jumpGenerator_eq_zero {μ : Measure S} {q : S → S → ℝ}
    (hμ : IsJumpInvariant μ q) (g : S → ℝ) : ∫ x, jumpGenerator q g x ∂μ = 0 := hμ g

/-- The zero measure is jump-invariant for every rate kernel. -/
theorem isJumpInvariant_zero_measure (q : S → S → ℝ) : IsJumpInvariant (0 : Measure S) q :=
  fun _ ↦ integral_zero_measure _

/-- Every measure is jump-invariant for the zero rate kernel. -/
theorem isJumpInvariant_zero (μ : Measure S) : IsJumpInvariant μ (0 : S → S → ℝ) := fun _ ↦ by simp

/-- Jump invariance is closed under scalar multiplication of the rate kernel. -/
theorem IsJumpInvariant.smul {μ : Measure S} {q : S → S → ℝ}
    (hμ : IsJumpInvariant μ q) (c : ℝ) : IsJumpInvariant μ (c • q) := fun g ↦ by
  simp_rw [jumpGenerator_smul_left, Pi.smul_apply, smul_eq_mul, integral_const_mul, hμ g, mul_zero]

/-- Jump invariance depends only on the off-diagonal entries of $q$. -/
theorem IsJumpInvariant.congr_offDiag {μ : Measure S} {q₁ q₂ : S → S → ℝ}
    (hμ : IsJumpInvariant μ q₁) (hq : ∀ ⦃x y : S⦄, x ≠ y → q₁ x y = q₂ x y) :
    IsJumpInvariant μ q₂ := fun g ↦ by rw [← jumpGenerator_congr_offDiag hq g]; exact hμ g

/-- Decomposition $L_{q^s} g(x) = \frac{1}{2}(L_q g(x) + L_{q^*} g(x))$. -/
theorem jumpGenerator_symmJumpRate (μ : Measure S) (q : S → S → ℝ) (g : S → ℝ) (x : S) :
    jumpGenerator (symmJumpRate μ q) g x =
      (1 / 2 : ℝ) * (jumpGenerator q g x + jumpGenerator (adjointJumpRate μ q) g x) := by
  change jumpGenerator ((1 / 2 : ℝ) • (q + adjointJumpRate μ q)) g x = _
  rw [jumpGenerator_smul_left, jumpGenerator_add_left]; rfl

private theorem jumpGenerator_eq_of_eq_on_support {μ : Measure S} {q q' : S → S → ℝ}
    (hrev : IsJumpReversible μ q) (hq' : ∀ ⦃u v : S⦄, u ≠ v → μ.real {u} ≠ 0 → q' u v = q u v)
    {g₁ g₂ : S → ℝ} (hg : ∀ z : S, μ.real {z} ≠ 0 → g₁ z = g₂ z) {x : S} (hx : μ.real {x} ≠ 0) :
    jumpGenerator q' g₁ x = jumpGenerator q g₂ x := by
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [hq' hxy hx]
    by_cases hy : μ.real {y} = 0
    · have hbal := hrev hxy; rw [hy, zero_mul] at hbal
      simp [(mul_eq_zero.mp hbal).resolve_left hx]
    · rw [hg y hy, hg x hx]

/-- Under $\mu$-reversibility, $L_{q^s} f(x) = L_q f(x)$ whenever $\mu(\{x\}) \ne 0$. -/
theorem IsJumpReversible.jumpGenerator_symmJumpRate_eq {μ : Measure S} {q : S → S → ℝ}
    (hrev : IsJumpReversible μ q) (f : S → ℝ) {x : S} (hx : μ.real {x} ≠ 0) :
    jumpGenerator (symmJumpRate μ q) f x = jumpGenerator q f x :=
  jumpGenerator_eq_of_eq_on_support hrev (fun _ _ ↦ hrev.symmJumpRate_eq) (fun _ _ ↦ rfl) hx

/-- Under $\mu$-reversibility, $\mu(\{x\}) L_{q^s} f(x) = \mu(\{x\}) L_q f(x)$ at all $x \in S$. -/
theorem IsJumpReversible.measureReal_mul_jumpGenerator_symmJumpRate {μ : Measure S}
    {q : S → S → ℝ} (hrev : IsJumpReversible μ q) (f : S → ℝ) (x : S) :
    μ.real {x} * jumpGenerator (symmJumpRate μ q) f x = μ.real {x} * jumpGenerator q f x := by
  by_cases hx : μ.real {x} = 0 <;> [simp [hx]; rw [hrev.jumpGenerator_symmJumpRate_eq f hx]]

/-- Under $\mu$-reversibility, $(P_t^{q^s} f)(x) = (P_t^q f)(x)$ whenever $\mu(\{x\}) \ne 0$. -/
theorem IsJumpReversible.jumpSemigroup_symmJumpRate_eq {μ : Measure S} {q : S → S → ℝ}
    (hrev : IsJumpReversible μ q) (t : ℝ) (f : S → ℝ) {x : S} (hx : μ.real {x} ≠ 0) :
    jumpSemigroup (symmJumpRate μ q) t f x = jumpSemigroup q t f x := by
  have hpow (n : ℕ) (u : S) (hu : μ.real {u} ≠ 0) :
      (jumpGeneratorCLM (symmJumpRate μ q) ^ n) f u = (jumpGeneratorCLM q ^ n) f u := by
    induction n generalizing u with
    | zero => rfl
    | succ n ih =>
      simp only [pow_succ', mul_apply_eq_comp, jumpGeneratorCLM_apply]
      exact jumpGenerator_eq_of_eq_on_support hrev (fun _ _ ↦ hrev.symmJumpRate_eq) ih hu
  let app := ContinuousLinearMap.apply ℝ (S → ℝ) f
  let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) x
  have h₁ := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ)
    (t • jumpGeneratorCLM (symmJumpRate μ q))).mapL app).mapL pr
  have h₂ := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ)
    (t • jumpGeneratorCLM q)).mapL app).mapL pr
  simp only [app, pr, ContinuousLinearMap.apply_apply, ContinuousLinearMap.proj_apply] at h₁ h₂
  exact h₁.unique <| h₂.congr_fun fun n ↦ by
    simp only [smul_pow, smul_apply, Pi.smul_apply, hpow n x hx]

/-- Under $\mu$-reversibility, $\mu(\{x\}) (P_t^{q^s} f)(x) = \mu(\{x\}) (P_t^q f)(x)$ on $S$. -/
theorem IsJumpReversible.measureReal_mul_jumpSemigroup_symmJumpRate {μ : Measure S}
    {q : S → S → ℝ} (hrev : IsJumpReversible μ q) (t : ℝ) (f : S → ℝ) (x : S) :
    μ.real {x} * jumpSemigroup (symmJumpRate μ q) t f x = μ.real {x} * jumpSemigroup q t f x := by
  by_cases hx : μ.real {x} = 0 <;> [simp [hx]; rw [hrev.jumpSemigroup_symmJumpRate_eq t f hx]]

section InvariantWitnesses

variable [MeasurableSingletonClass S]

/-- Positive witness for `IsJumpInvariant` on any nontrivial finite measurable space. -/
theorem exists_isJumpInvariant [Nontrivial S] : ∃ (μ : Measure S) (q : S → S → ℝ),
    IsProbabilityMeasure μ ∧ q ≠ 0 ∧ HasNonnegOffDiag q ∧ IsJumpInvariant μ q := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  let q : S → S → ℝ := fun x y ↦ if x = b ∧ y = a then 1 else 0
  refine ⟨Measure.dirac a, q, inferInstance, fun h ↦ by simpa [q] using congrFun (congrFun h b) a,
    fun _ _ _ ↦ by dsimp only [q]; split_ifs <;> norm_num, fun g ↦ ?_⟩
  rw [integral_dirac' _ a (Measurable.of_discrete (f := jumpGenerator q g)).stronglyMeasurable,
    jumpGenerator_apply]
  exact Finset.sum_eq_zero fun _ _ ↦ by simp [q, hab]

/-- Negative witness for `IsJumpInvariant` on any nontrivial finite measurable space. -/
theorem exists_not_isJumpInvariant [Nontrivial S] : ∃ (μ : Measure S) (q : S → S → ℝ),
    IsProbabilityMeasure μ ∧ HasNonnegOffDiag q ∧ ¬ IsJumpInvariant μ q := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne S
  let q : S → S → ℝ := fun x y ↦ if x = a ∧ y = b then 1 else 0
  refine ⟨Measure.dirac a, q, inferInstance,
    fun _ _ _ ↦ by dsimp only [q]; split_ifs <;> norm_num, fun hinv ↦ ?_⟩
  let g : S → ℝ := fun z ↦ if z = b then 1 else 0
  have h0 := hinv g
  rw [integral_dirac' _ a (Measurable.of_discrete (f := jumpGenerator q g)).stronglyMeasurable,
    jumpGenerator_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ b),
    Finset.sum_eq_zero fun y hy ↦ by simp [q, Finset.ne_of_mem_erase hy], add_zero] at h0
  simp [q, g, hab] at h0

end InvariantWitnesses

section FiniteMeasure

variable [MeasurableSingletonClass S] {μ : Measure S} [IsFiniteMeasure μ]

private theorem integral_eq_sum_measureReal (f : S → ℝ) :
    ∫ x, f x ∂μ = ∑ x : S, μ.real {x} * f x := by
  simpa only [smul_eq_mul] using integral_fintype (f := f) Integrable.of_finite

/-- Under a finite measure with measurable singletons, jump invariance is closed under addition. -/
theorem IsJumpInvariant.add {q₁ q₂ : S → S → ℝ} (h₁ : IsJumpInvariant μ q₁)
    (h₂ : IsJumpInvariant μ q₂) : IsJumpInvariant μ (q₁ + q₂) := fun g ↦ by
  simp_rw [jumpGenerator_add_left, Pi.add_apply]
  rw [integral_add Integrable.of_finite Integrable.of_finite, h₁ g, h₂ g, add_zero]

/-- Finite-sum characterization of `IsJumpInvariant`. -/
theorem isJumpInvariant_iff_sum {q : S → S → ℝ} :
    IsJumpInvariant μ q ↔ ∀ g : S → ℝ, ∑ x : S, μ.real {x} * jumpGenerator q g x = 0 := by
  simp_rw [isJumpInvariant_iff, integral_eq_sum_measureReal]

/-- Off-diagonal incoming-vs-outgoing flux balance at $x \in S$ under `IsJumpInvariant μ q`. -/
theorem IsJumpInvariant.sum_erase_measureReal_mul_eq [DecidableEq S] {q : S → S → ℝ}
    (hμ : IsJumpInvariant μ q) (x : S) : ∑ y ∈ Finset.univ.erase x, μ.real {y} * q y x =
      μ.real {x} * ∑ y ∈ Finset.univ.erase x, q x y := by
  let ind : S → ℝ := fun z ↦ if z = x then 1 else 0
  have hind := (isJumpInvariant_iff_sum.mp hμ) ind
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at hind
  have hdiag : jumpGenerator q ind x = -∑ y ∈ Finset.univ.erase x, q x y := by
    rw [jumpGenerator_eq_sum_erase]; simp only [ind, ↓reduceIte, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y hy ↦ by simp [Finset.ne_of_mem_erase hy]
  have hoff : ∑ z ∈ Finset.univ.erase x, μ.real {z} * jumpGenerator q ind z =
      ∑ z ∈ Finset.univ.erase x, μ.real {z} * q z x := Finset.sum_congr rfl fun z hz ↦ by
    have hzx := Finset.ne_of_mem_erase hz
    rw [jumpGenerator_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      Finset.sum_eq_zero fun y hy ↦ by simp [ind, Finset.ne_of_mem_erase hy, hzx]]
    simp [ind, hzx]
  rw [hdiag, hoff] at hind; linarith

/-- Full-sum flux balance $\sum_y \mu(\{y\}) q(y, x) = \mu(\{x\}) \sum_y q(x, y)$ at state $x$. -/
theorem IsJumpInvariant.sum_measureReal_mul_eq {q : S → S → ℝ}
    (hμ : IsJumpInvariant μ q) (x : S) :
    ∑ y : S, μ.real {y} * q y x = μ.real {x} * ∑ y : S, q x y := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hμ.sum_erase_measureReal_mul_eq x,
    ← mul_add, Finset.add_sum_erase _ _ (Finset.mem_univ x)]

/-- Matrix row-annihilation characterization $(\mu(\{y\}))_{y \in S}\, Q_q = 0$. -/
theorem isJumpInvariant_iff_vecMul_jumpRateMatrix {q : S → S → ℝ} :
    IsJumpInvariant μ q ↔ (fun y : S ↦ μ.real {y}) ᵥ* jumpRateMatrix q = 0 := by
  classical
  constructor
  · intro hμ; ext x
    have hrest : ∑ y ∈ Finset.univ.erase x, μ.real {y} * jumpRateMatrix q y x =
        ∑ y ∈ Finset.univ.erase x, μ.real {y} * q y x :=
      Finset.sum_congr rfl fun y hy ↦ by rw [jumpRateMatrix_of_ne q (Finset.ne_of_mem_erase hy)]
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), jumpRateMatrix_diag, hrest,
      hμ.sum_erase_measureReal_mul_eq x]; ring
  · intro hvec; rw [isJumpInvariant_iff_sum]; intro g
    have hmul : ∑ x : S, μ.real {x} * jumpGenerator q g x =
        ((fun y : S ↦ μ.real {y}) ᵥ* jumpRateMatrix q) ⬝ᵥ g := by
      simp_rw [← jumpRateMatrix_mulVec_apply, ← Matrix.dotProduct_mulVec]; rfl
    rw [hmul, hvec, zero_dotProduct]

/-- Characterization of `IsJumpInvariant` via expectation invariance under `unifStepCLM`. -/
theorem isJumpInvariant_iff_integral_unifStepCLM {q : S → S → ℝ} :
    IsJumpInvariant μ q ↔ ∀ f : S → ℝ, ∫ x, unifStepCLM q f x ∂μ = ∫ x, f x ∂μ := by
  constructor
  · intro hμ f; simp_rw [unifStepCLM_apply]
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, hμ f,
      mul_zero, add_zero]
  · intro hunif g; have h := hunif g; simp_rw [unifStepCLM_apply] at h
    rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul] at h
    have hzero : (unifClockRate q)⁻¹ * ∫ x, jumpGenerator q g x ∂μ = 0 := by linarith
    exact (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero (unifClockRate_ne_zero q))

variable (μ) in
private theorem hasDerivAt_integral_jumpSemigroup (q : S → S → ℝ) (f : S → ℝ) (s : ℝ) :
    HasDerivAt (fun u ↦ ∫ x, jumpSemigroup q u f x ∂μ)
      (∫ x, jumpGenerator q (jumpSemigroup q s f) x ∂μ) s := by
  simp_rw [integral_eq_sum_measureReal]
  exact HasDerivAt.fun_sum fun x _ ↦ (hasDerivAt_jumpSemigroup q f x s).const_mul (μ.real {x})

/-- Semigroup expectation invariance $\int_S (P_t^q f)\,\mathrm{d}\mu = \int_S f\,\mathrm{d}\mu$. -/
theorem IsJumpInvariant.integral_jumpSemigroup {q : S → S → ℝ} (hμ : IsJumpInvariant μ q)
    (t : ℝ) (f : S → ℝ) : ∫ x, jumpSemigroup q t f x ∂μ = ∫ x, f x ∂μ := by
  have hderiv (s : ℝ) : HasDerivAt (fun u ↦ ∫ x, jumpSemigroup q u f x ∂μ) 0 s := by
    simpa only [hμ (jumpSemigroup q s f)] using hasDerivAt_integral_jumpSemigroup μ q f s
  simpa using is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- Equivalence between `IsJumpInvariant μ q` and expectation invariance of `jumpSemigroup q`. -/
theorem isJumpInvariant_iff_integral_jumpSemigroup {q : S → S → ℝ} : IsJumpInvariant μ q ↔
    ∀ (t : ℝ) (f : S → ℝ), ∫ x, jumpSemigroup q t f x ∂μ = ∫ x, f x ∂μ := by
  refine ⟨fun hμ ↦ hμ.integral_jumpSemigroup, fun hsem g ↦ ?_⟩
  have hd0 : HasDerivAt (fun s ↦ ∫ x, jumpSemigroup q s g x ∂μ) 0 0 :=
    (funext fun s ↦ hsem s g) ▸ hasDerivAt_const 0 (∫ x, g x ∂μ)
  have hd1 := hasDerivAt_integral_jumpSemigroup μ q g 0
  rw [jumpSemigroup_zero_apply] at hd1; exact hd1.unique hd0

/-- Zero-atom flux vanishes: $\mu(\{x\}) = 0 \implies \mu(\{y\}) q(y, x) = 0$ ($x \ne y$). -/
theorem measureReal_mul_eq_zero_of_isJumpInvariant {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) (hμ : IsJumpInvariant μ q) {x y : S}
    (hx : μ.real {x} = 0) (hxy : x ≠ y) : μ.real {y} * q y x = 0 := by
  classical
  have hbal := hμ.sum_erase_measureReal_mul_eq x; rw [hx, zero_mul] at hbal
  exact (Finset.sum_eq_zero_iff_of_nonneg fun z hz ↦
    mul_nonneg measureReal_nonneg (hq (Finset.ne_of_mem_erase hz))).mp hbal y
    (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)

/-- Off-diagonal flux balance $\mu(\{x\}) q^*(x, y) = \mu(\{y\}) q(y, x)$ for $x \ne y$. -/
theorem measureReal_mul_adjointJumpRate {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    (hμ : IsJumpInvariant μ q) {x y : S} (hxy : x ≠ y) :
    μ.real {x} * adjointJumpRate μ q x y = μ.real {y} * q y x := by
  by_cases hx : μ.real {x} = 0
  · rw [hx, zero_mul, measureReal_mul_eq_zero_of_isJumpInvariant hq hμ hx hxy]
  · rw [adjointJumpRate_of_ne q hxy hx, ← mul_assoc, mul_div_cancel₀ _ hx]

/-- Exit-rate balance $\mu(\{x\}) \sum_{y \ne x} q^*(x, y) = \mu(\{x\}) \sum_{y \ne x} q(x, y)$. -/
theorem measureReal_mul_sum_erase_adjointJumpRate [DecidableEq S] {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) (hμ : IsJumpInvariant μ q) (x : S) :
    μ.real {x} * ∑ y ∈ Finset.univ.erase x, adjointJumpRate μ q x y =
      μ.real {x} * ∑ y ∈ Finset.univ.erase x, q x y := by
  rw [Finset.mul_sum, ← hμ.sum_erase_measureReal_mul_eq x]
  exact Finset.sum_congr rfl fun y hy ↦
    measureReal_mul_adjointJumpRate hq hμ (Finset.ne_of_mem_erase hy).symm

/-- `DecidableEq`-free exit-rate balance $\mu(\{x\}) \sum_y q^*(x, y) = -\mu(\{x\}) Q_q(x, x)$. -/
theorem measureReal_mul_sum_adjointJumpRate {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) (hμ : IsJumpInvariant μ q) (x : S) :
    μ.real {x} * ∑ y : S, adjointJumpRate μ q x y = -(μ.real {x} * jumpRateMatrix q x x) := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), adjointJumpRate_diag, zero_add,
    measureReal_mul_sum_erase_adjointJumpRate hq hμ x, jumpRateMatrix_diag, mul_neg, neg_neg]

private theorem integral_mul_jumpGenerator_of_balance [DecidableEq S] {q₁ q₂ : S → S → ℝ}
    (hbal : ∀ ⦃x y : S⦄, x ≠ y → μ.real {x} * q₁ x y = μ.real {y} * q₂ y x)
    (hexit : ∀ x : S, μ.real {x} * ∑ y ∈ Finset.univ.erase x, q₁ x y =
      μ.real {x} * ∑ y ∈ Finset.univ.erase x, q₂ x y) (f g : S → ℝ) :
    ∫ x, f x * jumpGenerator q₁ g x ∂μ = ∫ x, jumpGenerator q₂ f x * g x ∂μ := by
  rw [integral_eq_sum_measureReal, integral_eq_sum_measureReal]
  let r (q : S → S → ℝ) (x y : S) : ℝ := if x = y then 0 else μ.real {x} * q x y
  have hr (x y : S) : r q₁ x y = r q₂ y x := by
    by_cases hxy : x = y
    · subst hxy; simp [r]
    · simp [r, hxy, Ne.symm hxy, hbal hxy]
  have hsum_r (q : S → S → ℝ) (x : S) :
      ∑ y : S, r q x y = μ.real {x} * ∑ y ∈ Finset.univ.erase x, q x y := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), Finset.mul_sum]
    simp only [r, ↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun y hy ↦ by simp [(Finset.ne_of_mem_erase hy).symm]
  have hexp (q : S → S → ℝ) (u v : S → ℝ) : ∑ x : S, μ.real {x} * (u x * jumpGenerator q v x) =
      (∑ x : S, ∑ y : S, r q x y * (u x * v y)) -
        ∑ x : S, (μ.real {x} * ∑ y ∈ Finset.univ.erase x, q x y) * (u x * v x) := by
    simp_rw [← hsum_r q]; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [jumpGenerator_apply, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : x = y
    · simp [r, hxy]
    · simp only [r, hxy, ↓reduceIte]; ring
  have hrhs : ∑ y : S, μ.real {y} * (jumpGenerator q₂ f y * g y) =
      ∑ y : S, μ.real {y} * (g y * jumpGenerator q₂ f y) :=
    Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hexp q₁ f g, hrhs, hexp q₂ g f]; congr 1
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by
      rw [hr x y, mul_comm (f x) (g y)]
  · exact Finset.sum_congr rfl fun x _ ↦ by rw [hexit x, mul_comm (f x) (g x)]

/-- Generator duality $\int_S f (L_q g)\,\mathrm{d}\mu = \int_S (L_{q^*} f) g\,\mathrm{d}\mu$. -/
theorem integral_mul_jumpGenerator_eq_adjoint {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) (hμ : IsJumpInvariant μ q) (f g : S → ℝ) :
    ∫ x, f x * jumpGenerator q g x ∂μ = ∫ x, jumpGenerator (adjointJumpRate μ q) f x * g x ∂μ := by
  classical
  exact integral_mul_jumpGenerator_of_balance
    (fun _ _ hxy ↦ (measureReal_mul_adjointJumpRate hq hμ hxy.symm).symm)
    (fun x ↦ (measureReal_mul_sum_erase_adjointJumpRate hq hμ x).symm) f g

/-- Jump invariance transfers from $q$ to `adjointJumpRate μ q`. -/
theorem IsJumpInvariant.adjointJumpRate {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) (hμ : IsJumpInvariant μ q) :
    IsJumpInvariant μ (ProbabilityTheory.adjointJumpRate μ q) := fun f ↦ by
  simpa [jumpGenerator_const_apply] using
    (integral_mul_jumpGenerator_eq_adjoint hq hμ f (fun _ ↦ 1)).symm

/-- Jump invariance transfers from $q$ to `symmJumpRate μ q`. -/
theorem IsJumpInvariant.symmJumpRate {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) (hμ : IsJumpInvariant μ q) :
    IsJumpInvariant μ (ProbabilityTheory.symmJumpRate μ q) := by
  change IsJumpInvariant μ ((1 / 2 : ℝ) • (q + ProbabilityTheory.adjointJumpRate μ q))
  exact (hμ.add (IsJumpInvariant.adjointJumpRate hq hμ)).smul (1 / 2 : ℝ)

/-- $L^2(\mu)$-adjoint duality for all operator powers $L_q^n$ ($n \in \mathbb{N}$). -/
theorem integral_mul_jumpGeneratorCLM_pow_eq_adjoint {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) (hμ : IsJumpInvariant μ q) (n : ℕ) (f g : S → ℝ) :
    ∫ x, f x * (jumpGeneratorCLM q ^ n) g x ∂μ =
      ∫ x, (jumpGeneratorCLM (adjointJumpRate μ q) ^ n) f x * g x ∂μ := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp_rw [pow_succ', mul_apply_eq_comp, jumpGeneratorCLM_apply]
    rw [integral_mul_jumpGenerator_eq_adjoint hq hμ f ((jumpGeneratorCLM q ^ n) g),
      ih (jumpGenerator (adjointJumpRate μ q) f) g]
    have hcomm : jumpGeneratorCLM (adjointJumpRate μ q)
        ((jumpGeneratorCLM (adjointJumpRate μ q) ^ n) f) =
        (jumpGeneratorCLM (adjointJumpRate μ q) ^ n)
          (jumpGeneratorCLM (adjointJumpRate μ q) f) := by
      simpa only [mul_apply_eq_comp] using
        DFunLike.congr_fun ((Commute.refl (jumpGeneratorCLM (adjointJumpRate μ q))).pow_right n) f
    simp_rw [← jumpGeneratorCLM_apply, hcomm]

private theorem integral_mul_jumpSemigroup_of_jumpGenerator {q₁ q₂ : S → S → ℝ}
    (hadj : ∀ u v : S → ℝ,
      ∫ x, u x * jumpGenerator q₁ v x ∂μ = ∫ x, jumpGenerator q₂ u x * v x ∂μ)
    (t : ℝ) (f g : S → ℝ) :
    ∫ x, f x * jumpSemigroup q₁ t g x ∂μ = ∫ x, jumpSemigroup q₂ t f x * g x ∂μ := by
  let u (s : ℝ) := jumpSemigroup q₂ (t - s) f
  let v (s : ℝ) := jumpSemigroup q₁ s g
  let ψ (s : ℝ) := ∫ x, u s x * v s x ∂μ
  have hderiv (s : ℝ) : HasDerivAt ψ 0 s := by
    have hfun : ψ = fun r ↦ ∑ x : S, μ.real {x} * (u r x * v r x) :=
      funext fun _ ↦ integral_eq_sum_measureReal _
    have hterm (x : S) : HasDerivAt (fun r ↦ μ.real {x} * (u r x * v r x))
        (μ.real {x} * (-jumpGenerator q₂ (u s) x * v s x +
          u s x * jumpGenerator q₁ (v s) x)) s := by
      have hd1 : HasDerivAt (fun r ↦ u r x) (-jumpGenerator q₂ (u s) x) s := by
        simpa only [u, Function.comp_def, zero_sub, neg_one_smul] using
          (hasDerivAt_jumpSemigroup q₂ f x (t - s)).scomp s
            ((hasDerivAt_const s t).sub (hasDerivAt_id s))
      exact (hd1.mul (hasDerivAt_jumpSemigroup q₁ g x s)).const_mul (μ.real {x})
    rw [hfun]; refine (HasDerivAt.fun_sum fun x _ ↦ hterm x).congr_deriv ?_
    have h := hadj (u s) (v s)
    rw [integral_eq_sum_measureReal, integral_eq_sum_measureReal] at h
    have hsplit : ∑ x : S, μ.real {x} *
        (-jumpGenerator q₂ (u s) x * v s x + u s x * jumpGenerator q₁ (v s) x) =
        -(∑ x : S, μ.real {x} * (jumpGenerator q₂ (u s) x * v s x)) +
          ∑ x : S, μ.real {x} * (u s x * jumpGenerator q₁ (v s) x) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, h, neg_add_cancel]
  simpa [ψ, u, v] using is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- Semigroup duality $\int f (P_t^q g)\,\mathrm{d}\mu = \int (P_t^{q^*} f) g\,\mathrm{d}\mu$. -/
theorem integral_mul_jumpSemigroup_eq_adjoint {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    (hμ : IsJumpInvariant μ q) (t : ℝ) (f g : S → ℝ) :
    ∫ x, f x * jumpSemigroup q t g x ∂μ =
      ∫ x, jumpSemigroup (adjointJumpRate μ q) t f x * g x ∂μ :=
  integral_mul_jumpSemigroup_of_jumpGenerator (integral_mul_jumpGenerator_eq_adjoint hq hμ) t f g

/-- Under $\mu$-reversibility, `jumpGenerator q` is symmetric in $L^2(\mu)$. -/
theorem IsJumpReversible.integral_mul_jumpGenerator_comm {q : S → S → ℝ}
    (hrev : IsJumpReversible μ q) (f g : S → ℝ) :
    ∫ x, f x * jumpGenerator q g x ∂μ = ∫ x, jumpGenerator q f x * g x ∂μ := by
  classical exact integral_mul_jumpGenerator_of_balance hrev (fun _ ↦ rfl) f g

/-- Every $\mu$-reversible rate kernel leaves $\mu$ jump-invariant. -/
theorem IsJumpReversible.isJumpInvariant {q : S → S → ℝ} (hrev : IsJumpReversible μ q) :
    IsJumpInvariant μ q := fun g ↦ by
  simpa [jumpGenerator_const_apply] using hrev.integral_mul_jumpGenerator_comm (fun _ ↦ 1) g

/-- Detailed balance $\mu(\{x\}) q(x, y) = \mu(\{y\}) q(y, x)$ implies `IsJumpInvariant μ q`. -/
theorem isJumpInvariant_of_detailed_balance {q : S → S → ℝ}
    (hdb : ∀ ⦃x y : S⦄, x ≠ y → μ.real {x} * q x y = μ.real {y} * q y x) :
    IsJumpInvariant μ q := IsJumpReversible.isJumpInvariant hdb

/-- Under `HasNonnegOffDiag q` and `IsJumpInvariant μ q`, `symmJumpRate μ q` is $\mu$-reversible. -/
theorem isJumpReversible_symmJumpRate {q : S → S → ℝ}
    (hq : HasNonnegOffDiag q) (hμ : IsJumpInvariant μ q) :
    IsJumpReversible μ (symmJumpRate μ q) := fun x y hxy ↦ by
  simp only [symmJumpRate_apply]
  linarith [measureReal_mul_adjointJumpRate hq hμ hxy,
    measureReal_mul_adjointJumpRate hq hμ hxy.symm]

/-- Symmetry of the symmetrized generator $L_{q^s}$ in $L^2(\mu)$. -/
theorem integral_mul_jumpGenerator_symmJumpRate {q : S → S → ℝ} (hq : HasNonnegOffDiag q)
    (hμ : IsJumpInvariant μ q) (f g : S → ℝ) : ∫ x, f x * jumpGenerator (symmJumpRate μ q) g x ∂μ =
      ∫ x, jumpGenerator (symmJumpRate μ q) f x * g x ∂μ :=
  (isJumpReversible_symmJumpRate hq hμ).integral_mul_jumpGenerator_comm f g

/-- Under $\mu$-reversibility, `jumpSemigroup q t` is symmetric in $L^2(\mu)$ for all $t$. -/
theorem IsJumpReversible.integral_mul_jumpSemigroup_comm {q : S → S → ℝ}
    (hrev : IsJumpReversible μ q) (t : ℝ) (f g : S → ℝ) :
    ∫ x, f x * jumpSemigroup q t g x ∂μ = ∫ x, jumpSemigroup q t f x * g x ∂μ :=
  integral_mul_jumpSemigroup_of_jumpGenerator hrev.integral_mul_jumpGenerator_comm t f g

/-- Under $\mu$-reversibility, $P_t^{q^s}$ and $P_t^q$ have identical $L^2(\mu)$ pairings. -/
theorem IsJumpReversible.integral_mul_jumpSemigroup_symmJumpRate {q : S → S → ℝ}
    (hrev : IsJumpReversible μ q) (t : ℝ) (f g : S → ℝ) :
    ∫ x, f x * jumpSemigroup (symmJumpRate μ q) t g x ∂μ =
      ∫ x, f x * jumpSemigroup q t g x ∂μ := by
  rw [integral_eq_sum_measureReal, integral_eq_sum_measureReal]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← mul_left_comm, hrev.measureReal_mul_jumpSemigroup_symmJumpRate, mul_left_comm]

end FiniteMeasure

end InvarianceAndDuality

end ProbabilityTheory

end
