module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local Unramified Rankin–Selberg Euler Factors and Jacquet–Shalika Bounds

Algebraic and analytic theory of local unramified $\mathrm{GL}_n \times \mathrm{GL}_m$
Rankin–Selberg polynomial denominators `localRankinDenom`, reciprocal Euler factors
`localRankinFactor`, and prime-power evaluations `localRankinL`: factor-swap symmetry, Weyl
invariance, scalar twists, and isobaric direct-sum multiplicativity along `Fin.append`;
tempered (`IsTemperedTuple`) and Jacquet–Shalika bounded (`HasJacquetShalikaBound`) Satake
tuples with contragredient unitarity `contragredientTuple α = inverseTuple α`; closed half-plane
non-vanishing across $\mathrm{Re}(s) \ge 1$ (including $s = 1$) with explicit two-sided norm
sandwiches; Satake power sums `tuplePowerSum`, self-contragredient positivity, convergent
logarithmic derivative series `localRankinLogDerivSeries` and its `HasDerivAt` identities; and
concrete ground producers together with Stein boundary sharpness at $\theta = \frac{1}{2}$.

## Main declarations

- `Automorphic.LocalRankinFactor.localRankinDenom`,
  `Automorphic.LocalRankinFactor.localRankinFactor`, `Automorphic.LocalRankinFactor.localRankinL`,
  `Automorphic.LocalRankinFactor.localRankinDenom_comm`,
  `Automorphic.LocalRankinFactor.localRankinDenom_append_left`,
  `Automorphic.LocalRankinFactor.localRankinFactor_append_left`
- `Automorphic.LocalRankinFactor.IsTemperedTuple`,
  `Automorphic.LocalRankinFactor.HasJacquetShalikaBound`,
  `Automorphic.LocalRankinFactor.contragredientTuple`,
  `Automorphic.LocalRankinFactor.inverseTuple`,
  `Automorphic.LocalRankinFactor.IsTemperedTuple.contragredientTuple_eq_inverseTuple`
- `Automorphic.LocalRankinFactor.localRankinDenom_ne_zero_of_hasJacquetShalikaBound`,
  `Automorphic.LocalRankinFactor.localRankinFactor_ne_zero_of_hasJacquetShalikaBound`,
  `Automorphic.LocalRankinFactor.localRankinL_ne_zero_of_one_le_re`,
  `Automorphic.LocalRankinFactor.norm_localRankinFactor_sandwich`
- `Automorphic.LocalRankinFactor.tuplePowerSum`,
  `Automorphic.LocalRankinFactor.tuplePowerSum_mul_contragredient`,
  `Automorphic.LocalRankinFactor.localRankinLogDerivSeries`,
  `Automorphic.LocalRankinFactor.summable_localRankinLogDerivSeries`,
  `Automorphic.LocalRankinFactor.localRankinLogDerivSeries_eq_sum`,
  `Automorphic.LocalRankinFactor.deriv_localRankinFactor_div_eq_localRankinLogDerivSeries`
- `Automorphic.LocalRankinFactor.temperedSignTuple`,
  `Automorphic.LocalRankinFactor.temperedImagTuple`,
  `Automorphic.LocalRankinFactor.untemperedDyadicTuple`,
  `Automorphic.LocalRankinFactor.untemperedQuarterPowTuple`,
  `Automorphic.LocalRankinFactor.steinBoundaryTuple`,
  `Automorphic.LocalRankinFactor.localRankinDenom_steinBoundaryTuple_at_one`
-/

@[expose] public section

namespace Automorphic.LocalRankinFactor

/-! ### Local $\mathrm{GL}_n \times \mathrm{GL}_m$ Rankin–Selberg polynomials and Euler factors -/

section PolynomialAndFactor
variable {n m n₁ n₂ m₁ m₂ : ℕ}

/-- Local unramified $\mathrm{GL}_n \times \mathrm{GL}_m$ Rankin–Selberg polynomial denominator
$D(\alpha, \beta; X) = \prod_i \prod_j (1 - \alpha_i \beta_j X)$. -/
def localRankinDenom (α : Fin n → ℂ) (β : Fin m → ℂ) (X : ℂ) : ℂ :=
  ∏ i : Fin n, ∏ j : Fin m, (1 - α i * β j * X)

/-- Definitional unfolding of `Automorphic.LocalRankinFactor.localRankinDenom`. -/
theorem localRankinDenom_def (α : Fin n → ℂ) (β : Fin m → ℂ) (X : ℂ) :
    localRankinDenom α β X = ∏ i : Fin n, ∏ j : Fin m, (1 - α i * β j * X) := rfl

/-- Local unramified $\mathrm{GL}_n \times \mathrm{GL}_m$ Rankin–Selberg Euler factor
$L(\alpha, \beta; X) = D(\alpha, \beta; X)^{-1}$. -/
noncomputable def localRankinFactor (α : Fin n → ℂ) (β : Fin m → ℂ) (X : ℂ) : ℂ :=
  (localRankinDenom α β X)⁻¹

/-- Definitional unfolding of `Automorphic.LocalRankinFactor.localRankinFactor`. -/
theorem localRankinFactor_def (α : Fin n → ℂ) (β : Fin m → ℂ) (X : ℂ) :
    localRankinFactor α β X = (localRankinDenom α β X)⁻¹ := rfl

/-- Prime-power complex-variable evaluation $L_q(s, \alpha \times \beta) =
L(\alpha, \beta; q^{-s})$ at $X = (q : \mathbb{C})^{-s}$. -/
noncomputable def localRankinL (q : ℝ) (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) : ℂ :=
  localRankinFactor α β ((q : ℂ) ^ (-s))

/-- Definitional unfolding of `Automorphic.LocalRankinFactor.localRankinL`. -/
theorem localRankinL_def (q : ℝ) (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) :
    localRankinL q α β s = localRankinFactor α β ((q : ℂ) ^ (-s)) := rfl

/-- Evaluation of `localRankinDenom` at $X = 0$ equals $1$. -/
@[scoped simp] theorem localRankinDenom_zero (α : Fin n → ℂ) (β : Fin m → ℂ) :
    localRankinDenom α β 0 = 1 := by simp [localRankinDenom]

/-- Evaluation of `localRankinFactor` at $X = 0$ equals $1$. -/
@[scoped simp] theorem localRankinFactor_zero (α : Fin n → ℂ) (β : Fin m → ℂ) :
    localRankinFactor α β 0 = 1 := by rw [localRankinFactor, localRankinDenom_zero, inv_one]

/-- Empty left rank $n = 0$ gives `localRankinDenom = 1`. -/
@[scoped simp] theorem localRankinDenom_fin_zero_left (α : Fin 0 → ℂ) (β : Fin m → ℂ) (X : ℂ) :
    localRankinDenom α β X = 1 := by simp [localRankinDenom]

/-- Empty right rank $m = 0$ gives `localRankinDenom = 1`. -/
@[scoped simp] theorem localRankinDenom_fin_zero_right (α : Fin n → ℂ) (β : Fin 0 → ℂ) (X : ℂ) :
    localRankinDenom α β X = 1 := by simp [localRankinDenom]

/-- Rank-$1$ right specialization reducing $\mathrm{GL}_n \times \mathrm{GL}_1$ to the twisted
standard Godement–Jacquet denominator $\prod_i (1 - \alpha_i \beta_0 X)$. -/
theorem localRankinDenom_fin_one_right (α : Fin n → ℂ) (β : Fin 1 → ℂ) (X : ℂ) :
    localRankinDenom α β X = ∏ i : Fin n, (1 - α i * β 0 * X) := by simp [localRankinDenom]

/-- Classical four-factor $\mathrm{GL}_2 \times \mathrm{GL}_2$ Rankin–Selberg denominator. -/
theorem localRankinDenom_fin_two_fin_two (α : Fin 2 → ℂ) (β : Fin 2 → ℂ) (X : ℂ) :
    localRankinDenom α β X =
      ((1 - α 0 * β 0 * X) * (1 - α 0 * β 1 * X)) *
        ((1 - α 1 * β 0 * X) * (1 - α 1 * β 1 * X)) := by
  unfold localRankinDenom
  rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two]

/-- Vanishing locus of `localRankinDenom`: the product vanishes iff $\alpha_i \beta_j X = 1$
for some pair $(i, j)$. -/
theorem localRankinDenom_eq_zero_iff (α : Fin n → ℂ) (β : Fin m → ℂ) (X : ℂ) :
    localRankinDenom α β X = 0 ↔ ∃ i : Fin n, ∃ j : Fin m, α i * β j * X = 1 := by
  unfold localRankinDenom
  simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero]
  constructor
  · rintro ⟨i, j, hij⟩
    exact ⟨i, j, hij.symm⟩
  · rintro ⟨i, j, hij⟩
    exact ⟨i, j, hij.symm⟩

/-- Non-vanishing criterion for `localRankinDenom`: every pairwise product avoids $1$. -/
theorem localRankinDenom_ne_zero_iff (α : Fin n → ℂ) (β : Fin m → ℂ) (X : ℂ) :
    localRankinDenom α β X ≠ 0 ↔ ∀ (i : Fin n) (j : Fin m), α i * β j * X ≠ 1 := by
  simp only [ne_eq, localRankinDenom_eq_zero_iff, not_exists]

/-- `localRankinFactor` is nonzero iff `localRankinDenom` is nonzero. -/
theorem localRankinFactor_ne_zero_iff (α : Fin n → ℂ) (β : Fin m → ℂ) (X : ℂ) :
    localRankinFactor α β X ≠ 0 ↔ localRankinDenom α β X ≠ 0 := by
  simp [localRankinFactor]

/-- Left multiplicative inverse identity `L * D = 1` away from polar values. -/
theorem localRankinFactor_mul_localRankinDenom {α : Fin n → ℂ} {β : Fin m → ℂ} {X : ℂ}
    (h : localRankinDenom α β X ≠ 0) :
    localRankinFactor α β X * localRankinDenom α β X = 1 := inv_mul_cancel₀ h

/-- Symmetry of the local Rankin–Selberg denominator under exchanging $\alpha$ and $\beta$. -/
theorem localRankinDenom_comm (α : Fin n → ℂ) (β : Fin m → ℂ) (X : ℂ) :
    localRankinDenom α β X = localRankinDenom β α X := by
  unfold localRankinDenom
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
  ring

/-- Symmetry of the local Rankin–Selberg Euler factor under exchanging $\alpha$ and $\beta$. -/
theorem localRankinFactor_comm (α : Fin n → ℂ) (β : Fin m → ℂ) (X : ℂ) :
    localRankinFactor α β X = localRankinFactor β α X := by
  rw [localRankinFactor, localRankinFactor, localRankinDenom_comm]

/-- Symmetry of the prime-power local $L$-factor $L_q(s, \alpha \times \beta) =
L_q(s, \beta \times \alpha)$. -/
theorem localRankinL_comm (q : ℝ) (α : Fin n → ℂ) (β : Fin m → ℂ) (s : ℂ) :
    localRankinL q α β s = localRankinL q β α s := by
  rw [localRankinL, localRankinL, localRankinFactor_comm]

/-- Invariance of `localRankinDenom` under Weyl permutations of $\alpha$. -/
theorem localRankinDenom_perm_left (σ : Equiv.Perm (Fin n)) (α : Fin n → ℂ)
    (β : Fin m → ℂ) (X : ℂ) : localRankinDenom (α ∘ σ) β X = localRankinDenom α β X :=
  Equiv.prod_comp σ fun i => ∏ j : Fin m, (1 - α i * β j * X)

/-- Invariance of `localRankinDenom` under Weyl permutations of $\beta$. -/
theorem localRankinDenom_perm_right (τ : Equiv.Perm (Fin m)) (α : Fin n → ℂ)
    (β : Fin m → ℂ) (X : ℂ) : localRankinDenom α (β ∘ τ) X = localRankinDenom α β X := by
  rw [localRankinDenom_comm, localRankinDenom_perm_left, localRankinDenom_comm]

/-- Simultaneous Weyl-group invariance of `localRankinFactor` in both tuples. -/
theorem localRankinFactor_perm (σ : Equiv.Perm (Fin n)) (τ : Equiv.Perm (Fin m))
    (α : Fin n → ℂ) (β : Fin m → ℂ) (X : ℂ) :
    localRankinFactor (α ∘ σ) (β ∘ τ) X = localRankinFactor α β X := by
  rw [localRankinFactor, localRankinFactor, localRankinDenom_perm_left, localRankinDenom_perm_right]

/-- Unramified scalar twist in the left Satake tuple absorbs into $X \mapsto c X$. -/
theorem localRankinDenom_scale_left (c : ℂ) (α : Fin n → ℂ) (β : Fin m → ℂ) (X : ℂ) :
    localRankinDenom (fun i => c * α i) β X = localRankinDenom α β (c * X) := by
  unfold localRankinDenom
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  ring

/-- Unramified scalar twist in the right Satake tuple absorbs into $X \mapsto c X$. -/
theorem localRankinDenom_scale_right (c : ℂ) (α : Fin n → ℂ) (β : Fin m → ℂ) (X : ℂ) :
    localRankinDenom α (fun j => c * β j) X = localRankinDenom α β (c * X) := by
  rw [localRankinDenom_comm, localRankinDenom_scale_left, localRankinDenom_comm]

/-- Unramified scalar twist in the left Satake tuple for `localRankinFactor`. -/
theorem localRankinFactor_scale_left (c : ℂ) (α : Fin n → ℂ) (β : Fin m → ℂ) (X : ℂ) :
    localRankinFactor (fun i => c * α i) β X = localRankinFactor α β (c * X) := by
  rw [localRankinFactor, localRankinFactor, localRankinDenom_scale_left]

/-- Left isobaric direct-sum multiplicativity of `localRankinDenom` along `Fin.append`. -/
theorem localRankinDenom_append_left (α₁ : Fin n₁ → ℂ) (α₂ : Fin n₂ → ℂ) (β : Fin m → ℂ) (X : ℂ) :
    localRankinDenom (Fin.append α₁ α₂) β X =
      localRankinDenom α₁ β X * localRankinDenom α₂ β X := by
  unfold localRankinDenom
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    rw [Fin.append_left]
  · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    rw [Fin.append_right]

/-- Right isobaric direct-sum multiplicativity of `localRankinDenom` along `Fin.append`. -/
theorem localRankinDenom_append_right (α : Fin n → ℂ) (β₁ : Fin m₁ → ℂ)
    (β₂ : Fin m₂ → ℂ) (X : ℂ) : localRankinDenom α (Fin.append β₁ β₂) X =
      localRankinDenom α β₁ X * localRankinDenom α β₂ X := by
  rw [localRankinDenom_comm, localRankinDenom_append_left]
  rw [localRankinDenom_comm β₁ α, localRankinDenom_comm β₂ α]

/-- Left isobaric direct-sum multiplicativity of `localRankinFactor` along `Fin.append`. -/
theorem localRankinFactor_append_left (α₁ : Fin n₁ → ℂ) (α₂ : Fin n₂ → ℂ)
    (β : Fin m → ℂ) (X : ℂ) : localRankinFactor (Fin.append α₁ α₂) β X =
      localRankinFactor α₁ β X * localRankinFactor α₂ β X := by
  rw [localRankinFactor, localRankinDenom_append_left, mul_inv]
  rfl

/-- Right isobaric direct-sum multiplicativity of `localRankinFactor` along `Fin.append`. -/
theorem localRankinFactor_append_right (α : Fin n → ℂ) (β₁ : Fin m₁ → ℂ)
    (β₂ : Fin m₂ → ℂ) (X : ℂ) : localRankinFactor α (Fin.append β₁ β₂) X =
      localRankinFactor α β₁ X * localRankinFactor α β₂ X := by
  rw [localRankinFactor, localRankinDenom_append_right, mul_inv]
  rfl
end PolynomialAndFactor

/-! ### Tempered and Jacquet–Shalika bounded Satake tuples and contragredients -/

section SatakeBoundsAndContragredient
variable {n m n₁ n₂ : ℕ}

/-- A Satake tuple $\alpha : \mathrm{Fin}\,n \to \mathbb{C}$ is *tempered* if $\|\alpha_i\| = 1$
for every $i$. -/
def IsTemperedTuple (α : Fin n → ℂ) : Prop := ∀ i : Fin n, ‖α i‖ = 1

/-- Definitional unfolding of `Automorphic.LocalRankinFactor.IsTemperedTuple`. -/
theorem isTemperedTuple_def (α : Fin n → ℂ) : IsTemperedTuple α = (∀ i : Fin n, ‖α i‖ = 1) := rfl

/-- Pointwise unit-modulus characterization of `IsTemperedTuple`. -/
@[scoped simp]
theorem isTemperedTuple_iff {α : Fin n → ℂ} : IsTemperedTuple α ↔ ∀ i : Fin n, ‖α i‖ = 1 :=
  Iff.rfl

/-- Jacquet–Shalika Satake eigenvalue bound with $q > 1$ and $0 \le \theta < \frac{1}{2}$:
$q^{-\theta} \le \|\alpha_i\| \le q^{\theta}$ for every $i$. -/
def HasJacquetShalikaBound (q : ℝ) (θ : ℝ) (α : Fin n → ℂ) : Prop :=
  1 < q ∧ 0 ≤ θ ∧ θ < (1 : ℝ) / 2 ∧ ∀ i : Fin n, q ^ (-θ) ≤ ‖α i‖ ∧ ‖α i‖ ≤ q ^ θ

/-- Definitional unfolding of `Automorphic.LocalRankinFactor.HasJacquetShalikaBound`. -/
theorem hasJacquetShalikaBound_def (q : ℝ) (θ : ℝ) (α : Fin n → ℂ) :
    HasJacquetShalikaBound q θ α =
      (1 < q ∧ 0 ≤ θ ∧ θ < (1 : ℝ) / 2 ∧
        ∀ i : Fin n, q ^ (-θ) ≤ ‖α i‖ ∧ ‖α i‖ ≤ q ^ θ) := rfl

/-- Logical characterization of `HasJacquetShalikaBound`. -/
theorem hasJacquetShalikaBound_iff {q θ : ℝ} {α : Fin n → ℂ} : HasJacquetShalikaBound q θ α ↔
      1 < q ∧ 0 ≤ θ ∧ θ < (1 : ℝ) / 2 ∧
        ∀ i : Fin n, q ^ (-θ) ≤ ‖α i‖ ∧ ‖α i‖ ≤ q ^ θ := Iff.rfl

/-- Contragredient (complex-conjugate) Satake tuple $\widetilde{\alpha}_i = \overline{\alpha_i}$. -/
def contragredientTuple (α : Fin n → ℂ) : Fin n → ℂ := fun i => starRingEnd ℂ (α i)

/-- Definitional unfolding of `Automorphic.LocalRankinFactor.contragredientTuple`. -/
theorem contragredientTuple_def (α : Fin n → ℂ) :
    contragredientTuple α = fun i => starRingEnd ℂ (α i) := rfl

/-- Coordinatewise evaluation of `contragredientTuple`. -/
@[scoped simp] theorem contragredientTuple_apply (α : Fin n → ℂ) (i : Fin n) :
    contragredientTuple α i = starRingEnd ℂ (α i) := rfl

/-- Coordinatewise multiplicative inverse Satake tuple $(\alpha^{-1})_i = \alpha_i^{-1}$. -/
noncomputable def inverseTuple (α : Fin n → ℂ) : Fin n → ℂ := fun i => (α i)⁻¹

/-- Definitional unfolding of `Automorphic.LocalRankinFactor.inverseTuple`. -/
theorem inverseTuple_def (α : Fin n → ℂ) : inverseTuple α = fun i => (α i)⁻¹ := rfl

/-- Coordinatewise evaluation of `inverseTuple`. -/
@[scoped simp]
theorem inverseTuple_apply (α : Fin n → ℂ) (i : Fin n) : inverseTuple α i = (α i)⁻¹ := rfl

/-- Every entry of a tempered tuple is nonzero. -/
theorem IsTemperedTuple.entry_ne_zero {α : Fin n → ℂ} (hα : IsTemperedTuple α) (i : Fin n) :
    α i ≠ 0 := by
  intro h0
  have hn := hα i
  rw [h0, norm_zero] at hn
  norm_num at hn

/-- Residue-cardinality inequality $1 < q$ extracted from `HasJacquetShalikaBound`. -/
theorem HasJacquetShalikaBound.one_lt_q {q θ : ℝ} {α : Fin n → ℂ}
    (h : HasJacquetShalikaBound q θ α) : 1 < q := h.1

/-- Strict positivity $0 < q$ extracted from `HasJacquetShalikaBound`. -/
theorem HasJacquetShalikaBound.q_pos {q θ : ℝ} {α : Fin n → ℂ}
    (h : HasJacquetShalikaBound q θ α) : 0 < q := lt_trans zero_lt_one h.1

/-- Nonnegativity $0 \le \theta$ extracted from `HasJacquetShalikaBound`. -/
theorem HasJacquetShalikaBound.theta_nonneg {q θ : ℝ} {α : Fin n → ℂ}
    (h : HasJacquetShalikaBound q θ α) : 0 ≤ θ := h.2.1

/-- Strict Jacquet–Shalika exponent bound $\theta < \frac{1}{2}$. -/
theorem HasJacquetShalikaBound.theta_lt_half {q θ : ℝ} {α : Fin n → ℂ}
    (h : HasJacquetShalikaBound q θ α) : θ < (1 : ℝ) / 2 := h.2.2.1

/-- Lower archimedean norm bound $q^{-\theta} \le \|\alpha_i\|$. -/
theorem HasJacquetShalikaBound.lower_le_norm {q θ : ℝ} {α : Fin n → ℂ}
    (h : HasJacquetShalikaBound q θ α) (i : Fin n) : q ^ (-θ) ≤ ‖α i‖ := (h.2.2.2 i).1

/-- Upper archimedean norm bound $\|\alpha_i\| \le q^{\theta}$. -/
theorem HasJacquetShalikaBound.norm_le_upper {q θ : ℝ} {α : Fin n → ℂ}
    (h : HasJacquetShalikaBound q θ α) (i : Fin n) : ‖α i‖ ≤ q ^ θ := (h.2.2.2 i).2

/-- Every entry of a Jacquet–Shalika bounded tuple is strictly nonzero. -/
theorem HasJacquetShalikaBound.entry_ne_zero {q θ : ℝ} {α : Fin n → ℂ}
    (h : HasJacquetShalikaBound q θ α) (i : Fin n) : α i ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (Real.rpow_pos_of_pos h.q_pos (-θ)) (h.lower_le_norm i))

/-- Contragredient conjugation is an involution on Satake tuples. -/
@[scoped simp] theorem contragredientTuple_contragredientTuple (α : Fin n → ℂ) :
    contragredientTuple (contragredientTuple α) = α := by
  funext i
  simp [contragredientTuple]

/-- Coordinatewise inversion is an involution on Satake tuples. -/
@[scoped simp] theorem inverseTuple_inverseTuple (α : Fin n → ℂ) :
    inverseTuple (inverseTuple α) = α := by
  funext i
  simp [inverseTuple]

/-- Complex conjugation preserves entry norms. -/
@[scoped simp] theorem norm_contragredientTuple_apply (α : Fin n → ℂ) (i : Fin n) :
    ‖contragredientTuple α i‖ = ‖α i‖ := RCLike.norm_conj (α i)

/-- Coordinatewise inversion inverts entry norms. -/
@[scoped simp] theorem norm_inverseTuple_apply (α : Fin n → ℂ) (i : Fin n) :
    ‖inverseTuple α i‖ = ‖α i‖⁻¹ := norm_inv (α i)

private lemma star_eq_inv_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : starRingEnd ℂ z = z⁻¹ := by
  have hmul : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj', hz, Complex.ofReal_one, one_pow]
  exact (inv_eq_of_mul_eq_one_right hmul).symm

private lemma norm_eq_one_of_star_eq_inv {z : ℂ} (hz0 : z ≠ 0) (hstar : starRingEnd ℂ z = z⁻¹) :
    ‖z‖ = 1 := by
  have hmul : ((‖z‖ ^ 2 : ℝ) : ℂ) = 1 := by
    have h1 : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by simpa using Complex.mul_conj' z
    rw [← h1, hstar, mul_inv_cancel₀ hz0]
  have hsq : ‖z‖ ^ 2 = 1 := Complex.ofReal_inj.mp (by simpa using hmul)
  have hnn : 0 ≤ ‖z‖ := norm_nonneg z
  nlinarith

/-- On any tempered Satake tuple, the contragredient tuple agrees with the coordinatewise
inverse tuple ($\overline{\alpha_i} = \alpha_i^{-1}$). -/
theorem IsTemperedTuple.contragredientTuple_eq_inverseTuple {α : Fin n → ℂ}
    (hα : IsTemperedTuple α) : contragredientTuple α = inverseTuple α :=
  funext fun i => star_eq_inv_of_norm_eq_one (hα i)

/-- Equivalence between temperedness and `contragredientTuple α = inverseTuple α` for tuples
with nonzero entries. -/
theorem isTemperedTuple_iff_contragredientTuple_eq_inverseTuple {α : Fin n → ℂ}
    (hnz : ∀ i : Fin n, α i ≠ 0) : IsTemperedTuple α ↔ contragredientTuple α = inverseTuple α :=
  ⟨IsTemperedTuple.contragredientTuple_eq_inverseTuple,
    fun heq i => norm_eq_one_of_star_eq_inv (hnz i) (congrFun heq i)⟩

/-- Temperedness is preserved under taking the contragredient tuple. -/
theorem IsTemperedTuple.contragredient {α : Fin n → ℂ} (hα : IsTemperedTuple α) :
    IsTemperedTuple (contragredientTuple α) := fun i => by
  rw [norm_contragredientTuple_apply, hα i]

/-- Contragredient invariance of `IsTemperedTuple` as an equivalence. -/
@[scoped simp] theorem isTemperedTuple_contragredientTuple_iff {α : Fin n → ℂ} :
    IsTemperedTuple (contragredientTuple α) ↔ IsTemperedTuple α :=
  ⟨fun h => by simpa [contragredientTuple_contragredientTuple] using h.contragredient,
    IsTemperedTuple.contragredient⟩

/-- Temperedness is preserved under coordinatewise inversion. -/
theorem IsTemperedTuple.inverse {α : Fin n → ℂ} (hα : IsTemperedTuple α) :
    IsTemperedTuple (inverseTuple α) := fun i => by
  rw [norm_inverseTuple_apply, hα i, inv_one]

/-- Temperedness is invariant under Weyl permutations. -/
theorem IsTemperedTuple.perm {α : Fin n → ℂ} (hα : IsTemperedTuple α)
    (σ : Equiv.Perm (Fin n)) : IsTemperedTuple (α ∘ σ) := fun i => hα (σ i)

/-- Direct-sum characterization of `IsTemperedTuple` on `Fin.append α₁ α₂`. -/
theorem isTemperedTuple_append_iff {α₁ : Fin n₁ → ℂ} {α₂ : Fin n₂ → ℂ} :
    IsTemperedTuple (Fin.append α₁ α₂) ↔ IsTemperedTuple α₁ ∧ IsTemperedTuple α₂ := by
  constructor
  · intro h
    refine ⟨fun i₁ => ?_, fun i₂ => ?_⟩
    · simpa [Fin.append_left] using h (Fin.castAdd n₂ i₁)
    · simpa [Fin.append_right] using h (Fin.natAdd n₁ i₂)
  · rintro ⟨h₁, h₂⟩ i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · simpa [Fin.append_left] using h₁ i₁
    · simpa [Fin.append_right] using h₂ i₂

/-- Concatenation of two tempered tuples is tempered. -/
theorem IsTemperedTuple.append {α₁ : Fin n₁ → ℂ} {α₂ : Fin n₂ → ℂ}
    (h₁ : IsTemperedTuple α₁) (h₂ : IsTemperedTuple α₂) :
    IsTemperedTuple (Fin.append α₁ α₂) := isTemperedTuple_append_iff.mpr ⟨h₁, h₂⟩

/-- `HasJacquetShalikaBound` is preserved under taking the contragredient tuple. -/
theorem HasJacquetShalikaBound.contragredient {q θ : ℝ} {α : Fin n → ℂ}
    (hα : HasJacquetShalikaBound q θ α) : HasJacquetShalikaBound q θ (contragredientTuple α) := by
  refine ⟨hα.one_lt_q, hα.theta_nonneg, hα.theta_lt_half, fun i => ?_⟩
  rw [norm_contragredientTuple_apply]
  exact ⟨hα.lower_le_norm i, hα.norm_le_upper i⟩

/-- Contragredient invariance of `HasJacquetShalikaBound` as an equivalence. -/
@[scoped simp]
theorem hasJacquetShalikaBound_contragredientTuple_iff {q θ : ℝ} {α : Fin n → ℂ} :
    HasJacquetShalikaBound q θ (contragredientTuple α) ↔ HasJacquetShalikaBound q θ α :=
  ⟨fun h => by simpa [contragredientTuple_contragredientTuple] using h.contragredient,
    HasJacquetShalikaBound.contragredient⟩

/-- `HasJacquetShalikaBound` is preserved under coordinatewise inversion. -/
theorem HasJacquetShalikaBound.inverse {q θ : ℝ} {α : Fin n → ℂ}
    (hα : HasJacquetShalikaBound q θ α) : HasJacquetShalikaBound q θ (inverseTuple α) := by
  refine ⟨hα.one_lt_q, hα.theta_nonneg, hα.theta_lt_half, fun i => ?_⟩
  rw [norm_inverseTuple_apply]
  have hq0 : 0 ≤ q := hα.q_pos.le
  have hlow_pos : 0 < q ^ (-θ) := Real.rpow_pos_of_pos hα.q_pos (-θ)
  have hnorm_pos : 0 < ‖α i‖ := lt_of_lt_of_le hlow_pos (hα.lower_le_norm i)
  refine ⟨?_, ?_⟩
  · rw [Real.rpow_neg hq0]
    exact inv_anti₀ hnorm_pos (hα.norm_le_upper i)
  · have hinv : ‖α i‖⁻¹ ≤ (q ^ (-θ))⁻¹ := inv_anti₀ hlow_pos (hα.lower_le_norm i)
    rwa [Real.rpow_neg hq0, inv_inv] at hinv

/-- `HasJacquetShalikaBound` is invariant under Weyl permutations. -/
theorem HasJacquetShalikaBound.perm {q θ : ℝ} {α : Fin n → ℂ}
    (hα : HasJacquetShalikaBound q θ α) (σ : Equiv.Perm (Fin n)) :
    HasJacquetShalikaBound q θ (α ∘ σ) :=
  ⟨hα.one_lt_q, hα.theta_nonneg, hα.theta_lt_half, fun i => hα.2.2.2 (σ i)⟩

/-- Isobaric direct sums preserve `HasJacquetShalikaBound` at common $(q, \theta)$. -/
theorem HasJacquetShalikaBound.append {q θ : ℝ} {α₁ : Fin n₁ → ℂ} {α₂ : Fin n₂ → ℂ}
    (h₁ : HasJacquetShalikaBound q θ α₁) (h₂ : HasJacquetShalikaBound q θ α₂) :
    HasJacquetShalikaBound q θ (Fin.append α₁ α₂) := by
  refine ⟨h₁.one_lt_q, h₁.theta_nonneg, h₁.theta_lt_half, fun i => ?_⟩
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
  · simpa [Fin.append_left] using h₁.2.2.2 i₁
  · simpa [Fin.append_right] using h₂.2.2.2 i₂

/-- Monotonicity of `HasJacquetShalikaBound` in the exponent $\theta \in [0, \frac{1}{2})$. -/
theorem HasJacquetShalikaBound.mono_theta {q θ₁ θ₂ : ℝ} {α : Fin n → ℂ}
    (hα : HasJacquetShalikaBound q θ₁ α) (h12 : θ₁ ≤ θ₂) (h2 : θ₂ < (1 : ℝ) / 2) :
    HasJacquetShalikaBound q θ₂ α :=
  ⟨hα.one_lt_q, le_trans hα.theta_nonneg h12, h2, fun i =>
    ⟨le_trans (Real.rpow_le_rpow_of_exponent_le hα.one_lt_q.le (neg_le_neg h12))
        (hα.lower_le_norm i),
      le_trans (hα.norm_le_upper i) (Real.rpow_le_rpow_of_exponent_le hα.one_lt_q.le h12)⟩⟩

/-- Every tempered tuple satisfies `HasJacquetShalikaBound q θ α` for any $1 < q$ and
$0 \le \theta < \frac{1}{2}$. -/
theorem IsTemperedTuple.hasJacquetShalikaBound {q θ : ℝ} {α : Fin n → ℂ}
    (hq : 1 < q) (hθ₀ : 0 ≤ θ) (hθ₁ : θ < (1 : ℝ) / 2) (hα : IsTemperedTuple α) :
    HasJacquetShalikaBound q θ α := by
  have h0 : HasJacquetShalikaBound q 0 α := ⟨hq, le_rfl, by norm_num, fun i => by simp [hα i]⟩
  exact h0.mono_theta hθ₀ hθ₁

/-- At $\theta = 0$ and $q > 1$, `HasJacquetShalikaBound q 0 α` is equivalent to
`IsTemperedTuple α`. -/
theorem isTemperedTuple_iff_hasJacquetShalikaBound_zero {q : ℝ} (hq : 1 < q) {α : Fin n → ℂ} :
    IsTemperedTuple α ↔ HasJacquetShalikaBound q 0 α := by
  refine ⟨IsTemperedTuple.hasJacquetShalikaBound hq le_rfl (by norm_num), fun h i => ?_⟩
  have hlow := h.lower_le_norm i
  have hupp := h.norm_le_upper i
  simp only [neg_zero, Real.rpow_zero] at hlow hupp
  exact le_antisymm hupp hlow

/-- Complex conjugation symmetry of `localRankinDenom` under contragredient tuples. -/
theorem localRankinDenom_contragredient (α : Fin n → ℂ) (β : Fin m → ℂ) (X : ℂ) :
    localRankinDenom (contragredientTuple α) (contragredientTuple β) (starRingEnd ℂ X) =
      starRingEnd ℂ (localRankinDenom α β X) := by
  unfold localRankinDenom contragredientTuple
  simp [map_prod]

/-- Complex conjugation symmetry of `localRankinFactor` under contragredient tuples. -/
theorem localRankinFactor_contragredient (α : Fin n → ℂ) (β : Fin m → ℂ) (X : ℂ) :
    localRankinFactor (contragredientTuple α) (contragredientTuple β) (starRingEnd ℂ X) =
      starRingEnd ℂ (localRankinFactor α β X) := by
  rw [localRankinFactor, localRankinFactor, localRankinDenom_contragredient, map_inv₀]

/-- Conjugation functional symmetry $L_q(s, \widetilde{\alpha} \times \widetilde{\beta}) =
\overline{L_q(\overline{s}, \alpha \times \beta)}$ for $q > 0$. -/
theorem localRankinL_contragredient {q : ℝ} (hq : 0 < q) (α : Fin n → ℂ) (β : Fin m → ℂ)
    (s : ℂ) : localRankinL q (contragredientTuple α) (contragredientTuple β) s =
      starRingEnd ℂ (localRankinL q α β (starRingEnd ℂ s)) := by
  unfold localRankinL
  rw [← localRankinFactor_contragredient]
  congr 1
  have harg : Complex.arg (q : ℂ) ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hq.le]
    exact Real.pi_ne_zero.symm
  simpa [Complex.conj_ofReal] using Complex.cpow_conj (q : ℂ) (-starRingEnd ℂ s) harg

end SatakeBoundsAndContragredient

/-! ### Closed half-plane non-vanishing and two-sided norm estimates on $\mathrm{Re}(s) \ge 1$ -/

section HalfPlaneNonVanishing
variable {n m : ℕ}

/-- Strict positivity of $\prod_i \prod_j (1 - \|\alpha_i\|\,\|\beta_j\|\,\|X\|)$ on the open
convergence disk $\|\alpha_i \beta_j X\| < 1$. -/
theorem prod_one_sub_norm_pos {α : Fin n → ℂ} {β : Fin m → ℂ} {X : ℂ}
    (hX : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * X‖ < 1) :
    0 < ∏ i : Fin n, ∏ j : Fin m, (1 - ‖α i‖ * ‖β j‖ * ‖X‖) := by
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
  have hij := hX i j
  rw [norm_mul, norm_mul] at hij
  linarith

/-- Lower norm bound on `localRankinDenom` via the reverse triangle inequality on each factor. -/
theorem prod_one_sub_norm_le_norm_localRankinDenom {α : Fin n → ℂ} {β : Fin m → ℂ} {X : ℂ}
    (hX : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * X‖ < 1) :
    (∏ i : Fin n, ∏ j : Fin m, (1 - ‖α i‖ * ‖β j‖ * ‖X‖)) ≤ ‖localRankinDenom α β X‖ := by
  unfold localRankinDenom
  simp only [norm_prod]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
  · refine Finset.prod_nonneg fun j _ => ?_
    have hij := hX i j
    rw [norm_mul, norm_mul] at hij
    linarith
  · refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
    · have hij := hX i j
      rw [norm_mul, norm_mul] at hij
      linarith
    · simpa [norm_mul] using norm_sub_norm_le (1 : ℂ) (α i * β j * X)

/-- Upper norm bound on `localRankinDenom` via the triangle inequality on each factor. -/
theorem norm_localRankinDenom_le_prod_one_add_norm (α : Fin n → ℂ) (β : Fin m → ℂ) (X : ℂ) :
    ‖localRankinDenom α β X‖ ≤ ∏ i : Fin n, ∏ j : Fin m, (1 + ‖α i‖ * ‖β j‖ * ‖X‖) := by
  unfold localRankinDenom
  simp only [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _) fun i _ =>
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  simpa [norm_mul] using norm_sub_le (1 : ℂ) (α i * β j * X)

/-- Non-vanishing of `localRankinDenom` on the convergence disk $\|\alpha_i \beta_j X\| < 1$. -/
theorem localRankinDenom_ne_zero_of_norm_lt_one {α : Fin n → ℂ} {β : Fin m → ℂ} {X : ℂ}
    (hX : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * X‖ < 1) : localRankinDenom α β X ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (prod_one_sub_norm_pos hX)
    (prod_one_sub_norm_le_norm_localRankinDenom hX))

/-- Non-vanishing of `localRankinFactor` on the convergence disk $\|\alpha_i \beta_j X\| < 1$. -/
theorem localRankinFactor_ne_zero_of_norm_lt_one {α : Fin n → ℂ} {β : Fin m → ℂ} {X : ℂ}
    (hX : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * X‖ < 1) : localRankinFactor α β X ≠ 0 :=
  inv_ne_zero (localRankinDenom_ne_zero_of_norm_lt_one hX)

/-- Explicit lower norm bound on `localRankinFactor` on the convergence disk. -/
theorem inv_prod_one_add_norm_le_norm_localRankinFactor {α : Fin n → ℂ} {β : Fin m → ℂ}
    {X : ℂ} (hX : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * X‖ < 1) :
    (∏ i : Fin n, ∏ j : Fin m, (1 + ‖α i‖ * ‖β j‖ * ‖X‖))⁻¹ ≤ ‖localRankinFactor α β X‖ := by
  rw [localRankinFactor, norm_inv]
  exact inv_anti₀ (norm_pos_iff.mpr (localRankinDenom_ne_zero_of_norm_lt_one hX))
    (norm_localRankinDenom_le_prod_one_add_norm α β X)

/-- Explicit upper norm bound on `localRankinFactor` on the convergence disk. -/
theorem norm_localRankinFactor_le_inv_prod_one_sub_norm {α : Fin n → ℂ} {β : Fin m → ℂ}
    {X : ℂ} (hX : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * X‖ < 1) :
    ‖localRankinFactor α β X‖ ≤ (∏ i : Fin n, ∏ j : Fin m, (1 - ‖α i‖ * ‖β j‖ * ‖X‖))⁻¹ := by
  rw [localRankinFactor, norm_inv]
  exact inv_anti₀ (prod_one_sub_norm_pos hX) (prod_one_sub_norm_le_norm_localRankinDenom hX)

/-- Two-sided Euler-factor norm sandwich on the convergence disk $\|\alpha_i \beta_j X\| < 1$. -/
theorem norm_localRankinFactor_sandwich {α : Fin n → ℂ} {β : Fin m → ℂ} {X : ℂ}
    (hX : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * X‖ < 1) :
    (∏ i : Fin n, ∏ j : Fin m, (1 + ‖α i‖ * ‖β j‖ * ‖X‖))⁻¹ ≤ ‖localRankinFactor α β X‖ ∧
      ‖localRankinFactor α β X‖ ≤ (∏ i : Fin n, ∏ j : Fin m, (1 - ‖α i‖ * ‖β j‖ * ‖X‖))⁻¹ :=
  ⟨inv_prod_one_add_norm_le_norm_localRankinFactor hX,
    norm_localRankinFactor_le_inv_prod_one_sub_norm hX⟩

/-- Sum of two Jacquet–Shalika exponents satisfies $\theta_1 + \theta_2 < 1$. -/
theorem theta_add_lt_one_of_hasJacquetShalikaBound {q θ₁ θ₂ : ℝ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} (hα : HasJacquetShalikaBound q θ₁ α)
    (hβ : HasJacquetShalikaBound q θ₂ β) : θ₁ + θ₂ < 1 := by
  linarith [hα.theta_lt_half, hβ.theta_lt_half]

/-- For $q > 1$, $\theta_1 + \theta_2 < 1$, and $\sigma \ge 1$, we have
$q^{\theta_1 + \theta_2 - \sigma} \le q^{\theta_1 + \theta_2 - 1} < 1$. -/
theorem rpow_theta_add_sub_le_and_lt_one {q θ₁ θ₂ σ : ℝ} (hq : 1 < q) (hθ : θ₁ + θ₂ < 1)
    (hσ : 1 ≤ σ) : q ^ (θ₁ + θ₂ - σ) ≤ q ^ (θ₁ + θ₂ - 1) ∧ q ^ (θ₁ + θ₂ - 1) < 1 :=
  ⟨Real.rpow_le_rpow_of_exponent_le hq.le (by linarith),
    Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)⟩

/-- Pairwise spectral bound $\|\alpha_i \beta_j X\| \le q^{\theta_1 + \theta_2 - \sigma}$
whenever $\|X\| \le q^{-\sigma}$. -/
theorem norm_entry_mul_le_rpow_of_hasJacquetShalikaBound {q θ₁ θ₂ σ : ℝ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} {X : ℂ} (hα : HasJacquetShalikaBound q θ₁ α)
    (hβ : HasJacquetShalikaBound q θ₂ β) (hX : ‖X‖ ≤ q ^ (-σ)) (i : Fin n) (j : Fin m) :
    ‖α i * β j * X‖ ≤ q ^ (θ₁ + θ₂ - σ) := by
  rw [norm_mul, norm_mul]
  have hq_pos : 0 < q := hα.q_pos
  have h1 : ‖α i‖ * ‖β j‖ ≤ q ^ θ₁ * q ^ θ₂ :=
    mul_le_mul (hα.norm_le_upper i) (hβ.norm_le_upper j) (norm_nonneg _)
      (Real.rpow_pos_of_pos hq_pos θ₁).le
  have h2 : ‖α i‖ * ‖β j‖ * ‖X‖ ≤ q ^ θ₁ * q ^ θ₂ * q ^ (-σ) :=
    mul_le_mul h1 hX (norm_nonneg _) (by positivity)
  have hrpow : q ^ θ₁ * q ^ θ₂ * q ^ (-σ) = q ^ (θ₁ + θ₂ - σ) := by
    rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, sub_eq_add_neg]
  rwa [hrpow] at h2

/-- Strict contraction $\|\alpha_i \beta_j X\| < 1$ across all $\sigma \ge 1$ and
$\|X\| \le q^{-\sigma}$ under `HasJacquetShalikaBound`. -/
theorem norm_entry_mul_lt_one_of_hasJacquetShalikaBound {q θ₁ θ₂ σ : ℝ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} {X : ℂ} (hα : HasJacquetShalikaBound q θ₁ α)
    (hβ : HasJacquetShalikaBound q θ₂ β) (hσ : 1 ≤ σ) (hX : ‖X‖ ≤ q ^ (-σ))
    (i : Fin n) (j : Fin m) : ‖α i * β j * X‖ < 1 := by
  have hle := norm_entry_mul_le_rpow_of_hasJacquetShalikaBound hα hβ hX i j
  have hlt := rpow_theta_add_sub_le_and_lt_one hα.one_lt_q
    (theta_add_lt_one_of_hasJacquetShalikaBound hα hβ) hσ
  exact lt_of_le_of_lt (le_trans hle hlt.1) hlt.2

/-- Explicit $\sigma = 1$ contraction bound $\|\alpha_i \beta_j X\| \le q^{\theta_1 + \theta_2 - 1}
< 1$ whenever $\|X\| \le q^{-1}$. -/
theorem norm_entry_mul_le_rpow_sub_one_of_norm_le_inv {q θ₁ θ₂ : ℝ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} {X : ℂ} (hα : HasJacquetShalikaBound q θ₁ α)
    (hβ : HasJacquetShalikaBound q θ₂ β) (hX : ‖X‖ ≤ q ^ (-(1 : ℝ))) (i : Fin n) (j : Fin m) :
    ‖α i * β j * X‖ ≤ q ^ (θ₁ + θ₂ - 1) ∧ q ^ (θ₁ + θ₂ - 1) < 1 :=
  ⟨norm_entry_mul_le_rpow_of_hasJacquetShalikaBound hα hβ hX i j,
    (rpow_theta_add_sub_le_and_lt_one hα.one_lt_q
      (theta_add_lt_one_of_hasJacquetShalikaBound hα hβ) le_rfl).2⟩

/-- Jacquet–Shalika local non-vanishing theorem for `localRankinDenom` across $\sigma \ge 1$
and $\|X\| \le q^{-\sigma}$. -/
theorem localRankinDenom_ne_zero_of_hasJacquetShalikaBound {q θ₁ θ₂ σ : ℝ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} {X : ℂ} (hα : HasJacquetShalikaBound q θ₁ α)
    (hβ : HasJacquetShalikaBound q θ₂ β) (hσ : 1 ≤ σ) (hX : ‖X‖ ≤ q ^ (-σ)) :
    localRankinDenom α β X ≠ 0 :=
  localRankinDenom_ne_zero_of_norm_lt_one
    (norm_entry_mul_lt_one_of_hasJacquetShalikaBound hα hβ hσ hX)

/-- Jacquet–Shalika local non-vanishing theorem for `localRankinFactor` across $\sigma \ge 1$
and $\|X\| \le q^{-\sigma}$. -/
theorem localRankinFactor_ne_zero_of_hasJacquetShalikaBound {q θ₁ θ₂ σ : ℝ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} {X : ℂ} (hα : HasJacquetShalikaBound q θ₁ α)
    (hβ : HasJacquetShalikaBound q θ₂ β) (hσ : 1 ≤ σ) (hX : ‖X‖ ≤ q ^ (-σ)) :
    localRankinFactor α β X ≠ 0 :=
  inv_ne_zero (localRankinDenom_ne_zero_of_hasJacquetShalikaBound hα hβ hσ hX)

/-- Specialization of `localRankinDenom` non-vanishing to the closed disk $\|X\| \le q^{-1}$. -/
theorem localRankinDenom_ne_zero_of_norm_le_rpow_neg_one {q θ₁ θ₂ : ℝ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} {X : ℂ} (hα : HasJacquetShalikaBound q θ₁ α)
    (hβ : HasJacquetShalikaBound q θ₂ β) (hX : ‖X‖ ≤ q ^ (-(1 : ℝ))) :
    localRankinDenom α β X ≠ 0 :=
  localRankinDenom_ne_zero_of_hasJacquetShalikaBound hα hβ le_rfl hX

/-- Specialization of `localRankinFactor` non-vanishing to the closed disk $\|X\| \le q^{-1}$. -/
theorem localRankinFactor_ne_zero_of_norm_le_rpow_neg_one {q θ₁ θ₂ : ℝ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} {X : ℂ} (hα : HasJacquetShalikaBound q θ₁ α)
    (hβ : HasJacquetShalikaBound q θ₂ β) (hX : ‖X‖ ≤ q ^ (-(1 : ℝ))) :
    localRankinFactor α β X ≠ 0 :=
  localRankinFactor_ne_zero_of_hasJacquetShalikaBound hα hβ le_rfl hX

/-- Norm of $(q : \mathbb{C})^{-s}$ equals $q^{-\mathrm{Re}(s)}$ for $q > 0$. -/
theorem norm_cpow_neg_eq_rpow_neg_re {q : ℝ} (hq : 0 < q) (s : ℂ) :
    ‖(q : ℂ) ^ (-s)‖ = q ^ (-s.re) := by
  simpa using Complex.norm_cpow_eq_rpow_re_of_pos hq (-s)

/-- On $1 \le \mathrm{Re}(s)$, $\|(q : \mathbb{C})^{-s}\| \le q^{-1}$ whenever $q > 1$. -/
theorem norm_cpow_neg_le_rpow_neg_one_of_one_le_re {q : ℝ} (hq : 1 < q) {s : ℂ}
    (hs : 1 ≤ s.re) : ‖(q : ℂ) ^ (-s)‖ ≤ q ^ (-(1 : ℝ)) := by
  rw [norm_cpow_neg_eq_rpow_neg_re (lt_trans zero_lt_one hq)]
  exact Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg hs)

/-- Jacquet–Shalika theorem on $\mathrm{Re}(s) \ge 1$: `localRankinDenom` never vanishes at
$X = q^{-s}$ for $\mathrm{Re}(s) \ge 1$. -/
theorem localRankinDenom_cpow_ne_zero_of_one_le_re {q θ₁ θ₂ : ℝ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} {s : ℂ} (hα : HasJacquetShalikaBound q θ₁ α)
    (hβ : HasJacquetShalikaBound q θ₂ β) (hs : 1 ≤ s.re) :
    localRankinDenom α β ((q : ℂ) ^ (-s)) ≠ 0 :=
  localRankinDenom_ne_zero_of_hasJacquetShalikaBound hα hβ hs
    (norm_cpow_neg_eq_rpow_neg_re hα.q_pos s).le

/-- Jacquet–Shalika theorem on $\mathrm{Re}(s) \ge 1$: `localRankinFactor` at $X = q^{-s}$ is
nonzero across $\mathrm{Re}(s) \ge 1$. -/
theorem localRankinFactor_cpow_ne_zero_of_one_le_re {q θ₁ θ₂ : ℝ} {α : Fin n → ℂ}
    {β : Fin m → ℂ} {s : ℂ} (hα : HasJacquetShalikaBound q θ₁ α)
    (hβ : HasJacquetShalikaBound q θ₂ β) (hs : 1 ≤ s.re) :
    localRankinFactor α β ((q : ℂ) ^ (-s)) ≠ 0 :=
  inv_ne_zero (localRankinDenom_cpow_ne_zero_of_one_le_re hα hβ hs)

/-- Every individual local Euler factor $L_q(s, \alpha \times \beta)$ is finite and nonzero on
the entire closed half-plane $\mathrm{Re}(s) \ge 1$. -/
theorem localRankinL_ne_zero_of_one_le_re {q θ₁ θ₂ : ℝ} {α : Fin n → ℂ} {β : Fin m → ℂ}
    {s : ℂ} (hα : HasJacquetShalikaBound q θ₁ α) (hβ : HasJacquetShalikaBound q θ₂ β)
    (hs : 1 ≤ s.re) : localRankinL q α β s ≠ 0 :=
  localRankinFactor_cpow_ne_zero_of_one_le_re hα hβ hs

/-- Explicit non-vanishing of $L_q(1, \alpha \times \beta)$ right at $s = 1$. -/
theorem localRankinL_one_ne_zero {q θ₁ θ₂ : ℝ} {α : Fin n → ℂ} {β : Fin m → ℂ}
    (hα : HasJacquetShalikaBound q θ₁ α) (hβ : HasJacquetShalikaBound q θ₂ β) :
    localRankinL q α β 1 ≠ 0 := localRankinL_ne_zero_of_one_le_re hα hβ (by simp)

/-- Uniform $(n m)$-degree norm sandwich for $L_q(s, \alpha \times \beta)$ across
$\mathrm{Re}(s) \ge 1$. -/
theorem norm_localRankinL_sandwich_of_one_le_re {q θ₁ θ₂ : ℝ} {α : Fin n → ℂ} {β : Fin m → ℂ}
    {s : ℂ} (hα : HasJacquetShalikaBound q θ₁ α) (hβ : HasJacquetShalikaBound q θ₂ β)
    (hs : 1 ≤ s.re) : ((1 + q ^ (θ₁ + θ₂ - s.re)) ^ (n * m))⁻¹ ≤ ‖localRankinL q α β s‖ ∧
      ‖localRankinL q α β s‖ ≤ ((1 - q ^ (θ₁ + θ₂ - s.re)) ^ (n * m))⁻¹ := by
  have hXle : ‖(q : ℂ) ^ (-s)‖ ≤ q ^ (-s.re) := (norm_cpow_neg_eq_rpow_neg_re hα.q_pos s).le
  have hlt1 : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * (q : ℂ) ^ (-s)‖ < 1 :=
    norm_entry_mul_lt_one_of_hasJacquetShalikaBound hα hβ hs hXle
  have hsand := norm_localRankinFactor_sandwich hlt1
  have hpair := rpow_theta_add_sub_le_and_lt_one hα.one_lt_q
    (theta_add_lt_one_of_hasJacquetShalikaBound hα hβ) hs
  have hsub_pos : 0 < 1 - q ^ (θ₁ + θ₂ - s.re) := by linarith [hpair.1, hpair.2]
  have hupp_prod :
      (∏ i : Fin n, ∏ j : Fin m, (1 + ‖α i‖ * ‖β j‖ * ‖(q : ℂ) ^ (-s)‖)) ≤
        (1 + q ^ (θ₁ + θ₂ - s.re)) ^ (n * m) := by
    have hle :
        (∏ i : Fin n, ∏ j : Fin m, (1 + ‖α i‖ * ‖β j‖ * ‖(q : ℂ) ^ (-s)‖)) ≤
          ∏ _i : Fin n, ∏ _j : Fin m, (1 + q ^ (θ₁ + θ₂ - s.re)) := by
      refine Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
        fun i _ => Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
      have hij := norm_entry_mul_le_rpow_of_hasJacquetShalikaBound hα hβ hXle i j
      rw [norm_mul, norm_mul] at hij
      linarith
    have hconst :
        (∏ _i : Fin n, ∏ _j : Fin m, (1 + q ^ (θ₁ + θ₂ - s.re))) =
          (1 + q ^ (θ₁ + θ₂ - s.re)) ^ (n * m) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    rwa [hconst] at hle
  have hlow_prod :
      (1 - q ^ (θ₁ + θ₂ - s.re)) ^ (n * m) ≤
        ∏ i : Fin n, ∏ j : Fin m, (1 - ‖α i‖ * ‖β j‖ * ‖(q : ℂ) ^ (-s)‖) := by
    have hle :
        (∏ _i : Fin n, ∏ _j : Fin m, (1 - q ^ (θ₁ + θ₂ - s.re))) ≤
          ∏ i : Fin n, ∏ j : Fin m, (1 - ‖α i‖ * ‖β j‖ * ‖(q : ℂ) ^ (-s)‖) := by
      refine Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => hsub_pos.le)
        fun i _ => Finset.prod_le_prod₀ (fun _ _ => hsub_pos.le) fun j _ => ?_
      have hij := norm_entry_mul_le_rpow_of_hasJacquetShalikaBound hα hβ hXle i j
      rw [norm_mul, norm_mul] at hij
      linarith
    have hconst :
        (∏ _i : Fin n, ∏ _j : Fin m, (1 - q ^ (θ₁ + θ₂ - s.re))) =
          (1 - q ^ (θ₁ + θ₂ - s.re)) ^ (n * m) := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    rwa [hconst] at hle
  have hpos_add : 0 < ∏ i : Fin n, ∏ j : Fin m, (1 + ‖α i‖ * ‖β j‖ * ‖(q : ℂ) ^ (-s)‖) :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => by positivity
  exact ⟨le_trans (inv_anti₀ hpos_add hupp_prod) hsand.1,
    le_trans hsand.2 (inv_anti₀ (pow_pos hsub_pos (n * m)) hlow_prod)⟩

end HalfPlaneNonVanishing

/-! ### Satake power sums, self-contragredient positivity, and logarithmic derivative series -/

section PowerSumsAndLogDeriv
variable {n m n₁ n₂ m₁ m₂ : ℕ}

/-- $k$-th Newton power sum $p_k(\alpha) = \sum_i \alpha_i^k$ of a Satake tuple $\alpha$. -/
def tuplePowerSum (α : Fin n → ℂ) (k : ℕ) : ℂ := ∑ i : Fin n, (α i) ^ k

/-- Definitional unfolding of `Automorphic.LocalRankinFactor.tuplePowerSum`. -/
theorem tuplePowerSum_def (α : Fin n → ℂ) (k : ℕ) : tuplePowerSum α k = ∑ i : Fin n, (α i) ^ k :=
  rfl

/-- Local Rankin–Selberg logarithmic derivative power series
$\mathcal{L}(\alpha, \beta; X) = \sum_{k=0}^{\infty} p_{k+1}(\alpha)\, p_{k+1}(\beta)\, X^k$. -/
noncomputable def localRankinLogDerivSeries (α : Fin n → ℂ) (β : Fin m → ℂ) (X : ℂ) : ℂ :=
  ∑' k : ℕ, tuplePowerSum α (k + 1) * tuplePowerSum β (k + 1) * X ^ k

/-- Definitional unfolding of `Automorphic.LocalRankinFactor.localRankinLogDerivSeries`. -/
theorem localRankinLogDerivSeries_def (α : Fin n → ℂ) (β : Fin m → ℂ) (X : ℂ) :
    localRankinLogDerivSeries α β X =
      ∑' k : ℕ, tuplePowerSum α (k + 1) * tuplePowerSum β (k + 1) * X ^ k := rfl

/-- Zeroth power sum $p_0(\alpha)$ equals the rank $n$. -/
@[scoped simp] theorem tuplePowerSum_zero (α : Fin n → ℂ) : tuplePowerSum α 0 = (n : ℂ) := by
  simp [tuplePowerSum]

/-- First power sum $p_1(\alpha) = \sum_i \alpha_i$ (trace of the Satake matrix). -/
@[scoped simp]
theorem tuplePowerSum_one (α : Fin n → ℂ) : tuplePowerSum α 1 = ∑ i : Fin n, α i := by
  simp [tuplePowerSum]

/-- Weyl-group permutation invariance of `tuplePowerSum`. -/
theorem tuplePowerSum_perm (σ : Equiv.Perm (Fin n)) (α : Fin n → ℂ) (k : ℕ) :
    tuplePowerSum (α ∘ σ) k = tuplePowerSum α k := Equiv.sum_comp σ fun i => (α i) ^ k

/-- Scalar twist homogeneity $p_k(c \alpha) = c^k p_k(\alpha)$. -/
theorem tuplePowerSum_scale (c : ℂ) (α : Fin n → ℂ) (k : ℕ) :
    tuplePowerSum (fun i => c * α i) k = c ^ k * tuplePowerSum α k := by
  unfold tuplePowerSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_pow c (α i) k

/-- Isobaric direct-sum additivity $p_k(\alpha_1 \oplus \alpha_2) = p_k(\alpha_1) + p_k(\alpha_2)$
along `Fin.append`. -/
theorem tuplePowerSum_append (α₁ : Fin n₁ → ℂ) (α₂ : Fin n₂ → ℂ) (k : ℕ) :
    tuplePowerSum (Fin.append α₁ α₂) k = tuplePowerSum α₁ k + tuplePowerSum α₂ k := by
  unfold tuplePowerSum
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.append_left]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.append_right]

/-- Contragredient conjugation of Satake power sums:
$p_k(\widetilde{\alpha}) = \overline{p_k(\alpha)}$. -/
theorem tuplePowerSum_contragredient (α : Fin n → ℂ) (k : ℕ) :
    tuplePowerSum (contragredientTuple α) k = starRingEnd ℂ (tuplePowerSum α k) := by
  unfold tuplePowerSum contragredientTuple
  simp [map_sum]

/-- Rankin–Selberg tensor-power factorization:
$\sum_i \sum_j (\alpha_i \beta_j)^k = p_k(\alpha)\, p_k(\beta)$. -/
theorem sum_sum_mul_pow_eq_tuplePowerSum_mul (α : Fin n → ℂ) (β : Fin m → ℂ) (k : ℕ) :
    (∑ i : Fin n, ∑ j : Fin m, (α i * β j) ^ k) = tuplePowerSum α k * tuplePowerSum β k := by
  unfold tuplePowerSum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_pow (α i) (β j) k

/-- Self-contragredient nonnegativity identity:
$p_k(\alpha)\, p_k(\widetilde{\alpha}) = \|p_k(\alpha)\|^2$ in $\mathbb{C}$. -/
theorem tuplePowerSum_mul_contragredient (α : Fin n → ℂ) (k : ℕ) :
    tuplePowerSum α k * tuplePowerSum (contragredientTuple α) k =
      ((‖tuplePowerSum α k‖ ^ 2 : ℝ) : ℂ) := by
  rw [tuplePowerSum_contragredient]
  simpa using Complex.mul_conj' (tuplePowerSum α k)

/-- Real part of $p_k(\alpha)\, p_k(\widetilde{\alpha})$ equals $\|p_k(\alpha)\|^2$. -/
theorem re_tuplePowerSum_mul_contragredient (α : Fin n → ℂ) (k : ℕ) :
    (tuplePowerSum α k * tuplePowerSum (contragredientTuple α) k).re = ‖tuplePowerSum α k‖ ^ 2 := by
  rw [tuplePowerSum_mul_contragredient, Complex.ofReal_re]

/-- Nonnegativity of the real part of $p_k(\alpha)\, p_k(\widetilde{\alpha})$. -/
theorem re_tuplePowerSum_mul_contragredient_nonneg (α : Fin n → ℂ) (k : ℕ) :
    0 ≤ (tuplePowerSum α k * tuplePowerSum (contragredientTuple α) k).re := by
  rw [re_tuplePowerSum_mul_contragredient]
  positivity

/-- For any tempered Satake tuple, $p_k(\alpha)\, p_k(\alpha^{-1}) = \|p_k(\alpha)\|^2$. -/
theorem IsTemperedTuple.tuplePowerSum_mul_inverseTuple {α : Fin n → ℂ}
    (hα : IsTemperedTuple α) (k : ℕ) : tuplePowerSum α k * tuplePowerSum (inverseTuple α) k =
      ((‖tuplePowerSum α k‖ ^ 2 : ℝ) : ℂ) := by
  rw [← hα.contragredientTuple_eq_inverseTuple]
  exact tuplePowerSum_mul_contragredient α k

/-- Ramanujan–Petersson bound $\|p_k(\alpha)\| \le n$ for a tempered Satake tuple. -/
theorem IsTemperedTuple.norm_tuplePowerSum_le {α : Fin n → ℂ} (hα : IsTemperedTuple α)
    (k : ℕ) : ‖tuplePowerSum α k‖ ≤ (n : ℝ) := by
  unfold tuplePowerSum
  calc
    ‖∑ i : Fin n, (α i) ^ k‖ ≤ ∑ i : Fin n, ‖(α i) ^ k‖ := norm_sum_le _ _
    _ = ∑ _i : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun i _ => by rw [norm_pow, hα i, one_pow]
    _ = (n : ℝ) := by simp

/-- Jacquet–Shalika archimedean power-sum bound $\|p_k(\alpha)\| \le n (q^{\theta})^k$. -/
theorem HasJacquetShalikaBound.norm_tuplePowerSum_le {q θ : ℝ} {α : Fin n → ℂ}
    (hα : HasJacquetShalikaBound q θ α) (k : ℕ) :
    ‖tuplePowerSum α k‖ ≤ (n : ℝ) * (q ^ θ) ^ k := by
  unfold tuplePowerSum
  calc
    ‖∑ i : Fin n, (α i) ^ k‖ ≤ ∑ i : Fin n, ‖(α i) ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, (q ^ θ) ^ k := Finset.sum_le_sum fun i _ => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hα.norm_le_upper i) k
    _ = (n : ℝ) * (q ^ θ) ^ k := by simp

/-- Exact `HasSum` evaluation of `localRankinLogDerivSeries` on $\|\alpha_i \beta_j X\| < 1$. -/
theorem hasSum_localRankinLogDerivSeries {α : Fin n → ℂ} {β : Fin m → ℂ} {X : ℂ}
    (hX : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * X‖ < 1) :
    HasSum (fun k : ℕ => tuplePowerSum α (k + 1) * tuplePowerSum β (k + 1) * X ^ k)
      (∑ i : Fin n, ∑ j : Fin m, (α i * β j) * (1 - α i * β j * X)⁻¹) := by
  have hterm :
      ∀ (i : Fin n) (j : Fin m),
        HasSum (fun k : ℕ => (α i * β j) ^ (k + 1) * X ^ k)
          ((α i * β j) * (1 - α i * β j * X)⁻¹) := by
    intro i j
    refine ((hasSum_geometric_of_norm_lt_one (hX i j)).mul_left (α i * β j)).congr_fun fun k => ?_
    rw [mul_pow, pow_succ]
    ring
  refine (hasSum_sum fun i _ => hasSum_sum fun j _ => hterm i j).congr_fun fun k => ?_
  calc
    tuplePowerSum α (k + 1) * tuplePowerSum β (k + 1) * X ^ k
      = (∑ i : Fin n, ∑ j : Fin m, (α i * β j) ^ (k + 1)) * X ^ k := by
        rw [sum_sum_mul_pow_eq_tuplePowerSum_mul]
    _ = ∑ i : Fin n, ∑ j : Fin m, (α i * β j) ^ (k + 1) * X ^ k := by
        simp [Finset.sum_mul]

/-- Summability of `localRankinLogDerivSeries` whenever $\|\alpha_i \beta_j X\| < 1$. -/
theorem summable_localRankinLogDerivSeries {α : Fin n → ℂ} {β : Fin m → ℂ} {X : ℂ}
    (hX : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * X‖ < 1) :
    Summable (fun k : ℕ => tuplePowerSum α (k + 1) * tuplePowerSum β (k + 1) * X ^ k) :=
  (hasSum_localRankinLogDerivSeries hX).summable

/-- Exact rational partial-fraction identity for `localRankinLogDerivSeries`. -/
theorem localRankinLogDerivSeries_eq_sum {α : Fin n → ℂ} {β : Fin m → ℂ} {X : ℂ}
    (hX : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * X‖ < 1) : localRankinLogDerivSeries α β X =
      ∑ i : Fin n, ∑ j : Fin m, (α i * β j) * (1 - α i * β j * X)⁻¹ :=
  (hasSum_localRankinLogDerivSeries hX).tsum_eq

/-- Summability of `localRankinLogDerivSeries` across $\sigma \ge 1$ and $\|X\| \le q^{-\sigma}$
under `HasJacquetShalikaBound`. -/
theorem summable_localRankinLogDerivSeries_of_hasJacquetShalikaBound {q θ₁ θ₂ σ : ℝ}
    {α : Fin n → ℂ} {β : Fin m → ℂ} {X : ℂ} (hα : HasJacquetShalikaBound q θ₁ α)
    (hβ : HasJacquetShalikaBound q θ₂ β) (hσ : 1 ≤ σ) (hX : ‖X‖ ≤ q ^ (-σ)) :
    Summable (fun k : ℕ => tuplePowerSum α (k + 1) * tuplePowerSum β (k + 1) * X ^ k) :=
  summable_localRankinLogDerivSeries
    (norm_entry_mul_lt_one_of_hasJacquetShalikaBound hα hβ hσ hX)

/-- Symmetry $\mathcal{L}(\alpha, \beta; X) = \mathcal{L}(\beta, \alpha; X)$ of the logarithmic
derivative series. -/
theorem localRankinLogDerivSeries_comm (α : Fin n → ℂ) (β : Fin m → ℂ) (X : ℂ) :
    localRankinLogDerivSeries α β X = localRankinLogDerivSeries β α X := by
  unfold localRankinLogDerivSeries
  congr 1
  funext k
  ring

/-- Left isobaric additivity of `localRankinLogDerivSeries` on the convergence disk. -/
theorem localRankinLogDerivSeries_append_left {α₁ : Fin n₁ → ℂ} {α₂ : Fin n₂ → ℂ}
    {β : Fin m → ℂ} {X : ℂ}
    (hX : ∀ (i : Fin (n₁ + n₂)) (j : Fin m), ‖Fin.append α₁ α₂ i * β j * X‖ < 1) :
    localRankinLogDerivSeries (Fin.append α₁ α₂) β X =
      localRankinLogDerivSeries α₁ β X + localRankinLogDerivSeries α₂ β X := by
  have hX₁ : ∀ (i : Fin n₁) (j : Fin m), ‖α₁ i * β j * X‖ < 1 :=
    fun i j => by simpa [Fin.append_left] using hX (Fin.castAdd n₂ i) j
  have hX₂ : ∀ (i : Fin n₂) (j : Fin m), ‖α₂ i * β j * X‖ < 1 :=
    fun i j => by simpa [Fin.append_right] using hX (Fin.natAdd n₁ i) j
  rw [localRankinLogDerivSeries_eq_sum hX, localRankinLogDerivSeries_eq_sum hX₁]
  rw [localRankinLogDerivSeries_eq_sum hX₂, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.append_left]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.append_right]

private lemma hasDerivAt_finset_prod_of_ne_zero {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (f' : ι → ℂ) (X : ℂ) (hd : ∀ i ∈ s, HasDerivAt (f i) (f' i) X) (hnz : ∀ i ∈ s, f i X ≠ 0) :
    HasDerivAt (fun z => ∏ i ∈ s, f i z)
      ((∏ i ∈ s, f i X) * ∑ i ∈ s, f' i * (f i X)⁻¹) X := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const X (1 : ℂ))
  | @insert a t ha ih =>
    have hd_a := hd a (Finset.mem_insert_self a t)
    have hnz_a := hnz a (Finset.mem_insert_self a t)
    have hmul := hd_a.mul (ih (fun i hi => hd i (Finset.mem_insert_of_mem hi))
      (fun i hi => hnz i (Finset.mem_insert_of_mem hi)))
    have hfun : (fun z => ∏ i ∈ insert a t, f i z) = fun z => f a z * ∏ i ∈ t, f i z :=
      funext fun _ => Finset.prod_insert ha
    rw [hfun, Finset.prod_insert ha, Finset.sum_insert ha]
    refine hmul.congr_deriv ?_
    have ha_inv : f a X * (f a X)⁻¹ = 1 := mul_inv_cancel₀ hnz_a
    calc
      f' a * (∏ i ∈ t, f i X) + f a X * ((∏ i ∈ t, f i X) * ∑ i ∈ t, f' i * (f i X)⁻¹)
        = (f a X * (f a X)⁻¹) * (f' a * ∏ i ∈ t, f i X) +
            f a X * ((∏ i ∈ t, f i X) * ∑ i ∈ t, f' i * (f i X)⁻¹) := by rw [ha_inv, one_mul]
      _ = (f a X * ∏ i ∈ t, f i X) * (f' a * (f a X)⁻¹ + ∑ i ∈ t, f' i * (f i X)⁻¹) := by ring

/-- Complex derivative of `localRankinDenom` away from its zeros via the Leibniz product rule. -/
theorem hasDerivAt_localRankinDenom_of_ne_zero {α : Fin n → ℂ} {β : Fin m → ℂ} {X : ℂ}
    (hD : localRankinDenom α β X ≠ 0) : HasDerivAt (localRankinDenom α β)
      (-localRankinDenom α β X *
        ∑ i : Fin n, ∑ j : Fin m, (α i * β j) * (1 - α i * β j * X)⁻¹) X := by
  have hnz_ij := (localRankinDenom_ne_zero_iff α β X).mp hD
  have hlin : ∀ (i : Fin n) (j : Fin m),
      HasDerivAt (fun z : ℂ => 1 - α i * β j * z) (-(α i * β j)) X := by
    intro i j
    have hid : HasDerivAt (fun z : ℂ => α i * β j * z) ((α i * β j) * 1) X :=
      (hasDerivAt_id' X).const_mul (α i * β j)
    have hsub : HasDerivAt (fun z : ℂ => 1 - α i * β j * z) (0 - (α i * β j) * 1) X :=
      (hasDerivAt_const X (1 : ℂ)).sub hid
    exact hsub.congr_deriv (by ring)
  have hinner : ∀ i : Fin n,
      HasDerivAt (fun z : ℂ => ∏ j : Fin m, (1 - α i * β j * z))
        ((∏ j : Fin m, (1 - α i * β j * X)) *
          ∑ j : Fin m, -(α i * β j) * (1 - α i * β j * X)⁻¹) X := fun i =>
    hasDerivAt_finset_prod_of_ne_zero Finset.univ (fun j z => 1 - α i * β j * z)
      (fun j => -(α i * β j)) X (fun j _ => hlin i j)
      (fun j _ => sub_ne_zero.mpr (hnz_ij i j).symm)
  have houter := hasDerivAt_finset_prod_of_ne_zero Finset.univ
    (fun i z => ∏ j : Fin m, (1 - α i * β j * z)) (fun i => (∏ j : Fin m, (1 - α i * β j * X)) *
      ∑ j : Fin m, -(α i * β j) * (1 - α i * β j * X)⁻¹) X (fun i _ => hinner i)
    (fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hnz_ij i j).symm)
  unfold localRankinDenom
  refine houter.congr_deriv ?_
  have hsum_simp :
      (∑ i : Fin n,
        ((∏ j : Fin m, (1 - α i * β j * X)) *
          ∑ j : Fin m, -(α i * β j) * (1 - α i * β j * X)⁻¹) *
        (∏ j : Fin m, (1 - α i * β j * X))⁻¹) =
      -(∑ i : Fin n, ∑ j : Fin m, (α i * β j) * (1 - α i * β j * X)⁻¹) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpi_nz : (∏ j : Fin m, (1 - α i * β j * X)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hnz_ij i j).symm
    calc
      ((∏ j : Fin m, (1 - α i * β j * X)) *
          ∑ j : Fin m, -(α i * β j) * (1 - α i * β j * X)⁻¹) *
          (∏ j : Fin m, (1 - α i * β j * X))⁻¹
        = ((∏ j : Fin m, (1 - α i * β j * X)) *
            (∏ j : Fin m, (1 - α i * β j * X))⁻¹) *
            ∑ j : Fin m, -(α i * β j) * (1 - α i * β j * X)⁻¹ := by ring
      _ = -(∑ j : Fin m, (α i * β j) * (1 - α i * β j * X)⁻¹) := by
        rw [mul_inv_cancel₀ hpi_nz, one_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum_simp]
  ring

/-- Complex derivative of `localRankinFactor` on the convergence disk equals
$L(\alpha, \beta; X)\,\mathcal{L}(\alpha, \beta; X)$. -/
theorem hasDerivAt_localRankinFactor_of_norm_lt_one {α : Fin n → ℂ} {β : Fin m → ℂ} {X : ℂ}
    (hX : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * X‖ < 1) : HasDerivAt (localRankinFactor α β)
      (localRankinFactor α β X * localRankinLogDerivSeries α β X) X := by
  have hD : localRankinDenom α β X ≠ 0 := localRankinDenom_ne_zero_of_norm_lt_one hX
  have hdInv := (hasDerivAt_localRankinDenom_of_ne_zero hD).fun_inv hD
  rw [localRankinLogDerivSeries_eq_sum hX]
  set S := ∑ i : Fin n, ∑ j : Fin m, (α i * β j) * (1 - α i * β j * X)⁻¹
  unfold localRankinFactor
  refine hdInv.congr_deriv ?_
  rw [neg_mul, neg_neg, pow_two, mul_div_mul_left S (localRankinDenom α β X) hD, div_eq_inv_mul]

/-- Logarithmic derivative $L'(\alpha, \beta; X) / L(\alpha, \beta; X)$ equals
`localRankinLogDerivSeries α β X` on the convergence disk. -/
theorem deriv_localRankinFactor_div_eq_localRankinLogDerivSeries {α : Fin n → ℂ}
    {β : Fin m → ℂ} {X : ℂ} (hX : ∀ (i : Fin n) (j : Fin m), ‖α i * β j * X‖ < 1) :
    deriv (localRankinFactor α β) X / localRankinFactor α β X =
      localRankinLogDerivSeries α β X := by
  have hL : localRankinFactor α β X ≠ 0 := localRankinFactor_ne_zero_of_norm_lt_one hX
  rw [(hasDerivAt_localRankinFactor_of_norm_lt_one hX).deriv]
  exact mul_div_cancel_left₀ (localRankinLogDerivSeries α β X) hL

private lemma norm_mul_contragredient_lt_one_of_sq {α : Fin n → ℂ} {x : ℝ} (hx0 : 0 ≤ x)
    (hx : ∀ i : Fin n, ‖α i‖ ^ 2 * x < 1) (i j : Fin n) :
    ‖α i * contragredientTuple α j * (x : ℂ)‖ < 1 := by
  rw [norm_mul, norm_mul, norm_contragredientTuple_apply, Complex.norm_of_nonneg hx0]
  rcases le_total ‖α i‖ ‖α j‖ with hij | hji
  · have h1 : ‖α i‖ * ‖α j‖ ≤ ‖α j‖ ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hij (norm_nonneg _)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 hx0) (hx j)
  · have h1 : ‖α i‖ * ‖α j‖ ≤ ‖α i‖ ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hji (norm_nonneg _)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 hx0) (hx i)

/-- Real-part `HasSum` expansion of the self-contragredient logarithmic derivative series
$\mathcal{L}(\alpha, \widetilde{\alpha}; x)$ for $x \ge 0$ with $\|\alpha_i\|^2 x < 1$. -/
theorem hasSum_re_localRankinLogDerivSeries_selfContragredient {α : Fin n → ℂ} {x : ℝ}
    (hx0 : 0 ≤ x) (hx : ∀ i : Fin n, ‖α i‖ ^ 2 * x < 1) :
    HasSum (fun k : ℕ => ‖tuplePowerSum α (k + 1)‖ ^ 2 * x ^ k)
      (localRankinLogDerivSeries α (contragredientTuple α) (x : ℂ)).re := by
  have hlt := norm_mul_contragredient_lt_one_of_sq hx0 hx
  have hsumC := (summable_localRankinLogDerivSeries hlt).hasSum
  refine (Complex.reCLM.hasSum hsumC).congr_fun fun k => ?_
  rw [tuplePowerSum_mul_contragredient, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  rfl

/-- Real-axis self-contragredient logarithmic derivative series has zero imaginary part. -/
theorem im_localRankinLogDerivSeries_selfContragredient_ofReal {α : Fin n → ℂ} {x : ℝ}
    (hx0 : 0 ≤ x) (hx : ∀ i : Fin n, ‖α i‖ ^ 2 * x < 1) :
    (localRankinLogDerivSeries α (contragredientTuple α) (x : ℂ)).im = 0 := by
  have hlt := norm_mul_contragredient_lt_one_of_sq hx0 hx
  have hsumC := (summable_localRankinLogDerivSeries hlt).hasSum
  have hzero : HasSum (fun _k : ℕ => (0 : ℝ))
      (localRankinLogDerivSeries α (contragredientTuple α) (x : ℂ)).im := by
    refine (Complex.imCLM.hasSum hsumC).congr_fun fun k => ?_
    rw [tuplePowerSum_mul_contragredient, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rfl
  exact (hasSum_zero.unique hzero).symm

/-- First-term trace lower bound $\|p_1(\alpha)\|^2 \le
\mathrm{Re}\,\mathcal{L}(\alpha, \widetilde{\alpha}; x)$ for $x \ge 0$ in the convergence
interval. -/
theorem norm_sq_tuplePowerSum_one_le_re_localRankinLogDerivSeries {α : Fin n → ℂ} {x : ℝ}
    (hx0 : 0 ≤ x) (hx : ∀ i : Fin n, ‖α i‖ ^ 2 * x < 1) : ‖tuplePowerSum α 1‖ ^ 2 ≤
      (localRankinLogDerivSeries α (contragredientTuple α) (x : ℂ)).re := by
  have hre := hasSum_re_localRankinLogDerivSeries_selfContragredient hx0 hx
  rw [← hre.tsum_eq]
  simpa using Summable.le_tsum hre.summable 0 fun k _ => by positivity

/-- Nonnegativity $0 \le \mathrm{Re}\,\mathcal{L}(\alpha, \widetilde{\alpha}; x)$ for $x \ge 0$
in the convergence interval. -/
theorem re_localRankinLogDerivSeries_selfContragredient_nonneg {α : Fin n → ℂ} {x : ℝ}
    (hx0 : 0 ≤ x) (hx : ∀ i : Fin n, ‖α i‖ ^ 2 * x < 1) :
    0 ≤ (localRankinLogDerivSeries α (contragredientTuple α) (x : ℂ)).re :=
  le_trans (by positivity) (norm_sq_tuplePowerSum_one_le_re_localRankinLogDerivSeries hx0 hx)

end PowerSumsAndLogDeriv

/-! ### Concrete ground producers and sharpness at the Stein boundary $\theta = \frac{1}{2}$ -/

section ConcreteTuplesAndSharpness

/-- Concrete rank-$2$ tempered Satake tuple $(1, -1)$. -/
def temperedSignTuple : Fin 2 → ℂ := ![1, -1]

/-- Ground producer witnessing `IsTemperedTuple temperedSignTuple`. -/
theorem isTemperedTuple_temperedSignTuple : IsTemperedTuple temperedSignTuple := by
  rw [isTemperedTuple_iff, Fin.forall_fin_two]
  simp [temperedSignTuple]

/-- First power sum (trace) of `temperedSignTuple` vanishes. -/
theorem tuplePowerSum_temperedSignTuple_one : tuplePowerSum temperedSignTuple 1 = 0 := by
  unfold tuplePowerSum temperedSignTuple
  rw [Fin.sum_univ_two]
  norm_num

/-- Self-Rankin–Selberg denominator of `temperedSignTuple` equals $(1 - X^2)^2$. -/
theorem localRankinDenom_temperedSignTuple_self (X : ℂ) :
    localRankinDenom temperedSignTuple temperedSignTuple X = (1 - X ^ 2) ^ 2 := by
  rw [localRankinDenom_fin_two_fin_two]
  simp only [temperedSignTuple, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Concrete rank-$2$ tempered Satake tuple $(i, -i)$. -/
noncomputable def temperedImagTuple : Fin 2 → ℂ := ![Complex.I, -Complex.I]

/-- Ground producer witnessing `IsTemperedTuple temperedImagTuple`. -/
theorem isTemperedTuple_temperedImagTuple : IsTemperedTuple temperedImagTuple := by
  rw [isTemperedTuple_iff, Fin.forall_fin_two]
  simp [temperedImagTuple]

/-- Contragredient of $(i, -i)$ equals $(-i, i)$. -/
theorem contragredientTuple_temperedImagTuple :
    contragredientTuple temperedImagTuple = ![-Complex.I, Complex.I] := by
  funext i
  fin_cases i
  · simp [contragredientTuple, temperedImagTuple]
  · simp [contragredientTuple, temperedImagTuple]

/-- Concrete rank-$n$ trivial tempered Satake tuple $(1, \dots, 1)$. -/
def temperedTrivialTuple (n : ℕ) : Fin n → ℂ := fun _ => 1

/-- Ground producer witnessing `IsTemperedTuple (temperedTrivialTuple n)` for all $n$. -/
theorem isTemperedTuple_temperedTrivialTuple (n : ℕ) :
    IsTemperedTuple (temperedTrivialTuple n) := fun _ => by simp [temperedTrivialTuple]

/-- Rankin–Selberg denominator of two trivial tempered tuples equals $(1 - X)^{n m}$. -/
theorem localRankinDenom_temperedTrivialTuple (n m : ℕ) (X : ℂ) :
    localRankinDenom (temperedTrivialTuple n) (temperedTrivialTuple m) X =
      (1 - X) ^ (n * m) := by
  unfold localRankinDenom temperedTrivialTuple
  simp [Finset.prod_const, ← pow_mul, mul_comm]

/-- Concrete rank-$4$ tempered Satake tuple $(1, i, -1, -i)$ of fourth roots of unity. -/
noncomputable def temperedFourthRootTuple : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

/-- Ground producer witnessing `IsTemperedTuple temperedFourthRootTuple`. -/
theorem isTemperedTuple_temperedFourthRootTuple : IsTemperedTuple temperedFourthRootTuple := by
  intro i
  fin_cases i
  · simp [temperedFourthRootTuple]
  · simp [temperedFourthRootTuple]
  · simp [temperedFourthRootTuple]
  · simp [temperedFourthRootTuple]

/-- Concrete untempered rational Satake tuple $(\frac{6}{5}, \frac{5}{6})$ in rank $2$. -/
noncomputable def untemperedDyadicTuple : Fin 2 → ℂ := ![(6 / 5 : ℂ), (5 / 6 : ℂ)]

/-- Ground producer witnessing `HasJacquetShalikaBound 2 (1 / 3) untemperedDyadicTuple`. -/
theorem hasJacquetShalikaBound_untemperedDyadicTuple :
    HasJacquetShalikaBound 2 (1 / 3) untemperedDyadicTuple := by
  refine ⟨by norm_num, by positivity, by norm_num, ?_⟩
  rw [Fin.forall_fin_two]
  have hupper : (6 / 5 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    have hcube : ((6 / 5 : ℝ) ^ (3 : ℝ)) ≤ (2 : ℝ) := by norm_num
    have hr := Real.rpow_le_rpow (by positivity) hcube (by positivity : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_mul (by positivity)] at hr
    norm_num at hr
    exact hr
  have hlower : (2 : ℝ) ^ (-((1 : ℝ) / 3)) ≤ (5 / 6 : ℝ) := by
    rw [Real.rpow_neg (by positivity)]
    have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 6 / 5) hupper
    norm_num at hinv
    exact hinv
  have hn0 : ‖untemperedDyadicTuple 0‖ = (6 / 5 : ℝ) := by
    simp [untemperedDyadicTuple]
  have hn1 : ‖untemperedDyadicTuple 1‖ = (5 / 6 : ℝ) := by
    simp [untemperedDyadicTuple]
  rw [hn0, hn1]
  exact ⟨⟨by linarith, hupper⟩, ⟨hlower, by linarith⟩⟩

/-- `untemperedDyadicTuple` is strictly untempered ($\neg\,\mathrm{IsTemperedTuple}$). -/
theorem not_isTemperedTuple_untemperedDyadicTuple : ¬ IsTemperedTuple untemperedDyadicTuple := by
  intro h
  have h0 := h 0
  simp [untemperedDyadicTuple] at h0
  norm_num at h0

/-- Concrete untempered irrational Satake tuple $(2^{1/4}, 2^{-1/4})$ in rank $2$. -/
noncomputable def untemperedQuarterPowTuple : Fin 2 → ℂ :=
  ![(2 : ℂ) ^ ((1 : ℂ) / 4), (2 : ℂ) ^ (-((1 : ℂ) / 4))]

/-- Ground producer witnessing `HasJacquetShalikaBound 2 (1 / 4) untemperedQuarterPowTuple`. -/
theorem hasJacquetShalikaBound_untemperedQuarterPowTuple :
    HasJacquetShalikaBound 2 (1 / 4) untemperedQuarterPowTuple := by
  refine ⟨by norm_num, by positivity, by norm_num, ?_⟩
  rw [Fin.forall_fin_two]
  have hn0 : ‖untemperedQuarterPowTuple 0‖ = (2 : ℝ) ^ ((1 : ℝ) / 4) := by
    have hv0 : untemperedQuarterPowTuple 0 = (2 : ℂ) ^ ((1 : ℂ) / 4) := rfl
    have hre : (((1 : ℂ) / 4)).re = (1 : ℝ) / 4 := by norm_num
    rw [hv0, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity) ((1 : ℂ) / 4), hre]
  have hn1 : ‖untemperedQuarterPowTuple 1‖ = (2 : ℝ) ^ (-((1 : ℝ) / 4)) := by
    have hv1 : untemperedQuarterPowTuple 1 = (2 : ℂ) ^ (-((1 : ℂ) / 4)) := rfl
    have hre : (-((1 : ℂ) / 4)).re = -((1 : ℝ) / 4) := by norm_num
    rw [hv1, show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity) (-((1 : ℂ) / 4)), hre]
  have hmono : (2 : ℝ) ^ (-((1 : ℝ) / 4)) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [hn0, hn1]
  exact ⟨⟨hmono, le_rfl⟩, ⟨le_rfl, hmono⟩⟩

/-- `untemperedQuarterPowTuple` is strictly untempered. -/
theorem not_isTemperedTuple_untemperedQuarterPowTuple :
    ¬ IsTemperedTuple untemperedQuarterPowTuple := by
  intro h
  have h0 := h 0
  have hn0 : ‖untemperedQuarterPowTuple 0‖ = (2 : ℝ) ^ ((1 : ℝ) / 4) := by
    simp only [untemperedQuarterPowTuple, Matrix.cons_val_zero]
    have hre : (((1 : ℂ) / 4)).re = (1 : ℝ) / 4 := by norm_num
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity) ((1 : ℂ) / 4), hre]
  have hgt : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 4) := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 1 / 4)
  linarith

/-- Concrete rank-$3$ untempered Satake triple $(\frac{5}{4}, 1, \frac{4}{5})$ at $q = 3$. -/
noncomputable def untemperedTernaryTuple : Fin 3 → ℂ := ![(5 / 4 : ℂ), 1, (4 / 5 : ℂ)]

/-- Ground producer witnessing `HasJacquetShalikaBound 3 (1 / 3) untemperedTernaryTuple`. -/
theorem hasJacquetShalikaBound_untemperedTernaryTuple :
    HasJacquetShalikaBound 3 (1 / 3) untemperedTernaryTuple := by
  refine ⟨by norm_num, by positivity, by norm_num, ?_⟩
  have hupper : (5 / 4 : ℝ) ≤ (3 : ℝ) ^ ((1 : ℝ) / 3) := by
    have hcube : ((5 / 4 : ℝ) ^ (3 : ℝ)) ≤ (3 : ℝ) := by norm_num
    have hr := Real.rpow_le_rpow (by positivity) hcube (by positivity : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_mul (by positivity)] at hr
    norm_num at hr
    exact hr
  have hlower : (3 : ℝ) ^ (-((1 : ℝ) / 3)) ≤ (4 / 5 : ℝ) := by
    rw [Real.rpow_neg (by positivity)]
    have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 5 / 4) hupper
    norm_num at hinv
    exact hinv
  rw [Fin.forall_fin_succ, Fin.forall_fin_two]
  have hn0 : ‖untemperedTernaryTuple 0‖ = (5 / 4 : ℝ) := by simp [untemperedTernaryTuple]
  have hn1 : ‖untemperedTernaryTuple (Fin.succ 0)‖ = (1 : ℝ) := by simp [untemperedTernaryTuple]
  have hn2 : ‖untemperedTernaryTuple (Fin.succ 1)‖ = (4 / 5 : ℝ) := by simp [untemperedTernaryTuple]
  rw [hn0, hn1, hn2]
  exact ⟨⟨by linarith, hupper⟩, ⟨⟨by linarith, by linarith⟩, ⟨hlower, by linarith⟩⟩⟩

/-- `untemperedTernaryTuple` is strictly untempered. -/
theorem not_isTemperedTuple_untemperedTernaryTuple : ¬ IsTemperedTuple untemperedTernaryTuple := by
  intro h
  have h0 := h 0
  simp [untemperedTernaryTuple] at h0
  norm_num at h0

/-- Ground producer witnessing `HasJacquetShalikaBound 2 0 temperedSignTuple`. -/
theorem hasJacquetShalikaBound_temperedSignTuple : HasJacquetShalikaBound 2 0 temperedSignTuple :=
  isTemperedTuple_temperedSignTuple.hasJacquetShalikaBound (by norm_num) le_rfl (by norm_num)

/-- Ground producer witnessing `HasJacquetShalikaBound 3 (1 / 4) temperedImagTuple`. -/
theorem hasJacquetShalikaBound_temperedImagTuple :
    HasJacquetShalikaBound 3 (1 / 4) temperedImagTuple :=
  isTemperedTuple_temperedImagTuple.hasJacquetShalikaBound (by norm_num) (by positivity)
    (by norm_num)

/-- Sharpness counterexample at the forbidden Stein boundary $\theta = \frac{1}{2}$ for $q = 4$:
the trivial-representation Satake tuple $(2, \frac{1}{2}) = (4^{1/2}, 4^{-1/2})$. -/
noncomputable def steinBoundaryTuple : Fin 2 → ℂ := ![2, (1 / 2 : ℂ)]

/-- Explicit vector formula for `steinBoundaryTuple`. -/
theorem steinBoundaryTuple_def :
    steinBoundaryTuple = ![2, (1 / 2 : ℂ)] := rfl

/-- `steinBoundaryTuple` satisfies the closed $\theta = \frac{1}{2}$ norm sandwich at $q = 4$. -/
theorem steinBoundaryTuple_norm_sandwich (i : Fin 2) :
    (4 : ℝ) ^ (-((1 : ℝ) / 2)) ≤ ‖steinBoundaryTuple i‖ ∧
      ‖steinBoundaryTuple i‖ ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) := by
  have hpos4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    have hsq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [hsq, ← Real.rpow_mul (by positivity)]
    norm_num
  have hneg4 : (4 : ℝ) ^ (-((1 : ℝ) / 2)) = 1 / 2 := by
    rw [Real.rpow_neg (by positivity), hpos4]
    norm_num
  rw [hpos4, hneg4]
  fin_cases i
  · simp [steinBoundaryTuple]
    norm_num
  · simp [steinBoundaryTuple]
    norm_num

/-- `steinBoundaryTuple` violates `HasJacquetShalikaBound 4 θ` for every $\theta \in \mathbb{R}$. -/
theorem not_hasJacquetShalikaBound_steinBoundaryTuple (θ : ℝ) :
    ¬ HasJacquetShalikaBound 4 θ steinBoundaryTuple := by
  intro h
  have h0 := h.norm_le_upper 0
  have hn0 : ‖steinBoundaryTuple 0‖ = (2 : ℝ) := by simp [steinBoundaryTuple]
  rw [hn0] at h0
  have h4half : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
    have hsq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [hsq, ← Real.rpow_mul (by positivity)]
    norm_num
  have hlt : (4 : ℝ) ^ θ < (4 : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h.theta_lt_half
  linarith

/-- At $X = \frac{1}{4}$ ($s = 1$ for $q = 4$), `localRankinDenom steinBoundaryTuple
steinBoundaryTuple (1 / 4) = 0`, showing sharpness of $\theta < \frac{1}{2}$. -/
theorem localRankinDenom_steinBoundaryTuple_quarter :
    localRankinDenom steinBoundaryTuple steinBoundaryTuple (1 / 4 : ℂ) = 0 := by
  rw [localRankinDenom_fin_two_fin_two]
  simp only [steinBoundaryTuple, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- At $s = 1$ ($X = (4 : \mathbb{C})^{-1}$), `localRankinDenom` of `steinBoundaryTuple` with
itself vanishes right on the boundary line $\mathrm{Re}(s) = 1$. -/
theorem localRankinDenom_steinBoundaryTuple_at_one :
    localRankinDenom steinBoundaryTuple steinBoundaryTuple ((4 : ℂ) ^ (-(1 : ℂ))) = 0 := by
  have hc : ((4 : ℂ) ^ (-(1 : ℂ))) = (1 / 4 : ℂ) := by
    rw [Complex.cpow_neg_one]
    norm_num
  rw [hc]
  exact localRankinDenom_steinBoundaryTuple_quarter
end ConcreteTuplesAndSharpness

end Automorphic.LocalRankinFactor
end
