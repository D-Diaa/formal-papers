module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Rough Paths, Parabolic Controlled Norms, and Polynomially Weighted Smooth Spaces

This module develops four foundational ingredients for one-dimensional parabolic rough partial
differential equations on the whole real line:

1. **One-dimensional geometric rough path lift**: the canonical increment
   $W^1_{x, y} = W(y) - W(x)$ and second-order iterated integral
   $W^2_{x, y} = \frac{1}{2}(W(y) - W(x))^2$, together with Chasles' relation and Chen's identity.
2. **Whole-line polynomial-growth rough path norms and distances**: local $\alpha$-Hölder
   seminorms on $[-a, a]$ and weighted norms and distances on $\mathbb{R}$ with growth exponent
   $\chi$.
3. **Parabolic space-time controlled rough path norms and weights**: parabolic supremum, Hölder,
   and bracket norms on $[0, t] \times [-a, a]$, spatial controlled Taylor remainders, exponential
   space-time weights, initial-singularity weights, and weighted controlled norms and distances,
   including monotonicity in the exponential damping parameter $\lambda$.
4. **Polynomially weighted $C^r_L$ and bounded $C^r_b$ function spaces**: one-dimensional and
   two-dimensional polynomially weighted $C^r$ norms and membership predicates, bounded $C^r$
   predicates, continuous embeddings $C^r_b \hookrightarrow C^r_L$ for $L \ge 0$, and nontrivial
   smooth witnesses.

All declarations rely solely on standard Lean axioms. Note that the real-valued seminorms and norms
below are defined via `sSup` on `ℝ` (which defaults to `0` on sets that are not `BddAbove`), so
monotonicity and comparison results pair them with explicit boundedness hypotheses.

## Main declarations

- `RoughPath.oneDimLift1`, `RoughPath.oneDimLift2`, `RoughPath.oneDimLift2_chen`:
  canonical one-dimensional geometric lift and Chen's relation.
- `RoughPath.intervalHolderSeminorm`, `RoughPath.weightedRoughPathNorm`,
  `RoughPath.weightedRoughPathDist`: polynomial-growth rough path norm and symmetric distance.
- `RoughPath.parabolicSupNorm`, `RoughPath.parabolicHolderSeminorm`,
  `RoughPath.parabolicBracketNorm`, `RoughPath.controlledSpaceRemainder`,
  `RoughPath.expSpaceTimeWeight`, `RoughPath.invSingularityWeight`,
  `RoughPath.weightedControlledNorm`, `RoughPath.weightedControlledDist`,
  `RoughPath.weightedControlledNorm_anti_lam`: parabolic controlled space-time norms and
  monotonicity in $\lambda$.
- `RoughPath.polyWeightedCrNorm1D`, `RoughPath.MemPolyWeightedCr1D`,
  `RoughPath.IsBoundedContDiff1D`, `RoughPath.polyWeightedCrNorm2D`,
  `RoughPath.MemPolyWeightedCr2D`, `RoughPath.IsBoundedContDiff2D`,
  `RoughPath.memPolyWeightedCr1D_of_isBoundedContDiff1D`,
  `RoughPath.memPolyWeightedCr2D_of_isBoundedContDiff2D`,
  `RoughPath.isBoundedContDiff1D_sin`, `RoughPath.isBoundedContDiff2D_sin_snd`:
  polynomially weighted and bounded $C^r$ function spaces and smooth witnesses.
-/

public section

namespace RoughPath

/-! ### Private supremum and derivative helpers -/

private theorem sSup_insert_zero_nonneg (S : Set ℝ) : 0 ≤ sSup ({0} ∪ S) := by
  by_cases h : BddAbove ({0} ∪ S)
  · exact le_csSup h (Set.mem_union_left S (Set.mem_singleton 0))
  · rw [Real.sSup_of_not_bddAbove h]

private theorem sSup_insert_zero_eq_zero {S : Set ℝ} (hS : ∀ r ∈ S, r = 0) :
    sSup ({0} ∪ S) = 0 := by
  have hsub : ({0} ∪ S : Set ℝ) = {0} := by
    ext r
    simp only [Set.mem_union, Set.mem_singleton_iff, or_iff_left_iff_imp]
    exact hS r
  rw [hsub, csSup_singleton]

private theorem sSup_insert_zero_le {S : Set ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hS : ∀ r ∈ S, r ≤ C) : sSup ({0} ∪ S) ≤ C := by
  apply csSup_le ⟨0, Set.mem_union_left S (Set.mem_singleton 0)⟩
  rintro r (rfl | hr)
  · exact hC
  · exact hS r hr

private theorem iteratedDeriv_const_succ (n : ℕ) (c x : ℝ) :
    iteratedDeriv (n + 1) (fun _ : ℝ ↦ c) x = 0 := by
  induction n generalizing c x with
  | zero => simp [iteratedDeriv_succ]
  | succ m ih =>
    rw [iteratedDeriv_succ',
      show deriv (fun _ : ℝ ↦ c) = fun _ ↦ (0 : ℝ) from by ext _; exact deriv_const _ _]
    exact ih 0 x

/-! ### Section 1: One-dimensional geometric rough path lift -/

/-- First-level increment $W^1_{x, y} = W(y) - W(x)$ of a one-dimensional path $W$. -/
def oneDimLift1 (W : ℝ → ℝ) (x y : ℝ) : ℝ := W y - W x

/-- Definitional expansion of `RoughPath.oneDimLift1`. -/
theorem oneDimLift1_def (W : ℝ → ℝ) : oneDimLift1 W = fun x y ↦ W y - W x := by rfl

/-- Pointwise evaluation of `RoughPath.oneDimLift1`. -/
@[simp, grind =] theorem oneDimLift1_apply (W : ℝ → ℝ) (x y : ℝ) :
    oneDimLift1 W x y = W y - W x := by rfl

/-- The first-level increment vanishes on the diagonal. -/
theorem oneDimLift1_diag (W : ℝ → ℝ) (x : ℝ) : oneDimLift1 W x x = 0 := by simp

/-- Chasles' additivity identity $W^1_{x, z} = W^1_{x, y} + W^1_{y, z}$. -/
theorem oneDimLift1_add (W : ℝ → ℝ) (x y z : ℝ) :
    oneDimLift1 W x z = oneDimLift1 W x y + oneDimLift1 W y z := by
  simp only [oneDimLift1_apply]; ring

/-- Antisymmetry of the first-level increment under endpoint reversal. -/
theorem oneDimLift1_swap (W : ℝ → ℝ) (x y : ℝ) :
    oneDimLift1 W y x = -oneDimLift1 W x y := by
  simp only [oneDimLift1_apply]; ring

/-- The first-level increment of the zero path vanishes identically. -/
@[simp, grind =] theorem oneDimLift1_zero : oneDimLift1 0 = 0 := by ext x y; simp

/-- Second-level geometric rough path lift $W^2_{x, y} = \frac{1}{2}(W(y) - W(x))^2$. -/
noncomputable def oneDimLift2 (W : ℝ → ℝ) (x y : ℝ) : ℝ := (1 / 2) * (W y - W x) ^ 2

/-- Definitional expansion of `RoughPath.oneDimLift2`. -/
theorem oneDimLift2_def (W : ℝ → ℝ) :
    oneDimLift2 W = fun x y ↦ (1 / 2) * (W y - W x) ^ 2 := by rfl

/-- Pointwise evaluation of `RoughPath.oneDimLift2`. -/
@[simp, grind =] theorem oneDimLift2_apply (W : ℝ → ℝ) (x y : ℝ) :
    oneDimLift2 W x y = (1 / 2) * (W y - W x) ^ 2 := by rfl

/-- The second-level lift vanishes on the diagonal. -/
theorem oneDimLift2_diag (W : ℝ → ℝ) (x : ℝ) : oneDimLift2 W x x = 0 := by simp

/-- Nonnegativity of the second-level one-dimensional geometric lift. -/
theorem oneDimLift2_nonneg (W : ℝ → ℝ) (x y : ℝ) : 0 ≤ oneDimLift2 W x y := by
  simp only [oneDimLift2_apply]; positivity

/-- Symmetry of the second-level one-dimensional geometric lift under endpoint reversal. -/
theorem oneDimLift2_swap (W : ℝ → ℝ) (x y : ℝ) : oneDimLift2 W y x = oneDimLift2 W x y := by
  simp only [oneDimLift2_apply]; ring

/-- The second-level lift of the zero path vanishes identically. -/
@[simp, grind =] theorem oneDimLift2_zero : oneDimLift2 0 = 0 := by ext x y; simp

/-- Chen's identity for the canonical one-dimensional geometric rough path lift. -/
theorem oneDimLift2_chen (W : ℝ → ℝ) (x y z : ℝ) :
    oneDimLift2 W x z - oneDimLift2 W x y - oneDimLift2 W y z =
      oneDimLift1 W x y * oneDimLift1 W y z := by
  simp only [oneDimLift1_apply, oneDimLift2_apply]; ring

/-! ### Section 2: Whole-line polynomial-growth rough path norm and distance -/

/-- Local $\alpha$-Hölder seminorm of a two-parameter function $F$ on $[-a, a]^2$. -/
noncomputable def intervalHolderSeminorm (α a : ℝ) (F : ℝ → ℝ → ℝ) : ℝ :=
  sSup ({0} ∪ { r : ℝ | ∃ x y, x ∈ Set.Icc (-a) a ∧ y ∈ Set.Icc (-a) a ∧ x ≠ y ∧
    r = |F x y| / |y - x| ^ α })

/-- Definitional expansion of `RoughPath.intervalHolderSeminorm`. -/
theorem intervalHolderSeminorm_def (α a : ℝ) (F : ℝ → ℝ → ℝ) :
    intervalHolderSeminorm α a F =
      sSup ({0} ∪ { r : ℝ | ∃ x y, x ∈ Set.Icc (-a) a ∧ y ∈ Set.Icc (-a) a ∧ x ≠ y ∧
        r = |F x y| / |y - x| ^ α }) := by rfl

/-- Nonnegativity of the local $\alpha$-Hölder seminorm. -/
theorem intervalHolderSeminorm_nonneg (α a : ℝ) (F : ℝ → ℝ → ℝ) :
    0 ≤ intervalHolderSeminorm α a F := sSup_insert_zero_nonneg _

/-- The local $\alpha$-Hölder seminorm of the zero function is zero. -/
@[simp, grind =] theorem intervalHolderSeminorm_zero (α a : ℝ) :
    intervalHolderSeminorm α a 0 = 0 := by
  rw [intervalHolderSeminorm_def]
  exact sSup_insert_zero_eq_zero fun r ⟨_, _, _, _, _, hr⟩ ↦ by simp [hr]

/-- Symmetry of the local $\alpha$-Hölder seminorm under negation. -/
theorem intervalHolderSeminorm_neg (α a : ℝ) (F : ℝ → ℝ → ℝ) :
    intervalHolderSeminorm α a (-F) = intervalHolderSeminorm α a F := by
  simp only [intervalHolderSeminorm_def, Pi.neg_apply, abs_neg]

/-- Symmetry of the local $\alpha$-Hölder seminorm of a pointwise difference. -/
theorem intervalHolderSeminorm_sub_comm (α a : ℝ) (F G : ℝ → ℝ → ℝ) :
    intervalHolderSeminorm α a (fun x y ↦ F x y - G x y) =
      intervalHolderSeminorm α a (fun x y ↦ G x y - F x y) := by
  simp only [intervalHolderSeminorm_def]
  congr 2; ext r
  constructor <;> rintro ⟨x, y, hx, hy, hxy, rfl⟩ <;>
    exact ⟨x, y, hx, hy, hxy, by rw [abs_sub_comm]⟩

/-- Upper-bound criterion for `RoughPath.intervalHolderSeminorm`. -/
theorem intervalHolderSeminorm_le {α a C : ℝ} {F : ℝ → ℝ → ℝ} (hC : 0 ≤ C)
    (hF : ∀ x ∈ Set.Icc (-a) a, ∀ y ∈ Set.Icc (-a) a, x ≠ y →
      |F x y| / |y - x| ^ α ≤ C) : intervalHolderSeminorm α a F ≤ C := by
  rw [intervalHolderSeminorm_def]
  exact sSup_insert_zero_le hC fun r ⟨x, y, hx, hy, hxy, hr⟩ ↦ hr ▸ hF x hx y hy hxy

/-- Whole-line polynomial-growth rough path norm with regularity $\alpha$ and weight $\chi$. -/
noncomputable def weightedRoughPathNorm (α χ : ℝ) (W1 W2 : ℝ → ℝ → ℝ) : ℝ :=
  sSup ({0} ∪ { r : ℝ | ∃ a : ℝ, 1 ≤ a ∧
    r = intervalHolderSeminorm α a W1 / a ^ χ +
      intervalHolderSeminorm (2 * α) a W2 / a ^ (2 * χ) })

/-- Definitional expansion of `RoughPath.weightedRoughPathNorm`. -/
theorem weightedRoughPathNorm_def (α χ : ℝ) (W1 W2 : ℝ → ℝ → ℝ) :
    weightedRoughPathNorm α χ W1 W2 =
      sSup ({0} ∪ { r : ℝ | ∃ a : ℝ, 1 ≤ a ∧
        r = intervalHolderSeminorm α a W1 / a ^ χ +
          intervalHolderSeminorm (2 * α) a W2 / a ^ (2 * χ) }) := by rfl

/-- Nonnegativity of `RoughPath.weightedRoughPathNorm`. -/
theorem weightedRoughPathNorm_nonneg (α χ : ℝ) (W1 W2 : ℝ → ℝ → ℝ) :
    0 ≤ weightedRoughPathNorm α χ W1 W2 := sSup_insert_zero_nonneg _

/-- The polynomial-growth rough path norm of $(0, 0)$ vanishes. -/
@[simp, grind =] theorem weightedRoughPathNorm_zero (α χ : ℝ) :
    weightedRoughPathNorm α χ 0 0 = 0 := by
  rw [weightedRoughPathNorm_def]
  exact sSup_insert_zero_eq_zero fun r ⟨_, _, hr⟩ ↦ by simp [hr]

/-- Whole-line polynomial-growth rough path distance between $(U_1, U_2)$ and $(W_1, W_2)$. -/
noncomputable def weightedRoughPathDist (α χ : ℝ) (U1 U2 W1 W2 : ℝ → ℝ → ℝ) : ℝ :=
  weightedRoughPathNorm α χ (fun x y ↦ U1 x y - W1 x y) (fun x y ↦ U2 x y - W2 x y)

/-- Definitional expansion of `RoughPath.weightedRoughPathDist`. -/
theorem weightedRoughPathDist_def (α χ : ℝ) (U1 U2 W1 W2 : ℝ → ℝ → ℝ) :
    weightedRoughPathDist α χ U1 U2 W1 W2 =
      weightedRoughPathNorm α χ (fun x y ↦ U1 x y - W1 x y)
        (fun x y ↦ U2 x y - W2 x y) := by rfl

/-- Nonnegativity of `RoughPath.weightedRoughPathDist`. -/
theorem weightedRoughPathDist_nonneg (α χ : ℝ) (U1 U2 W1 W2 : ℝ → ℝ → ℝ) :
    0 ≤ weightedRoughPathDist α χ U1 U2 W1 W2 := weightedRoughPathNorm_nonneg _ _ _ _

/-- Zero self-distance for `RoughPath.weightedRoughPathDist`. -/
@[simp, grind =] theorem weightedRoughPathDist_self (α χ : ℝ) (W1 W2 : ℝ → ℝ → ℝ) :
    weightedRoughPathDist α χ W1 W2 W1 W2 = 0 := by
  rw [weightedRoughPathDist_def]
  have h1 : (fun x y ↦ W1 x y - W1 x y) = 0 := by ext x y; simp
  have h2 : (fun x y ↦ W2 x y - W2 x y) = 0 := by ext x y; simp
  rw [h1, h2, weightedRoughPathNorm_zero]

/-- Symmetry of `RoughPath.weightedRoughPathDist`. -/
theorem weightedRoughPathDist_symm (α χ : ℝ) (U1 U2 W1 W2 : ℝ → ℝ → ℝ) :
    weightedRoughPathDist α χ U1 U2 W1 W2 = weightedRoughPathDist α χ W1 W2 U1 U2 := by
  simp only [weightedRoughPathDist_def, weightedRoughPathNorm_def]
  congr 2; ext r
  constructor <;> rintro ⟨a, ha, rfl⟩
  · exact ⟨a, ha, by
      rw [intervalHolderSeminorm_sub_comm α a U1 W1,
        intervalHolderSeminorm_sub_comm (2 * α) a U2 W2]⟩
  · exact ⟨a, ha, by
      rw [intervalHolderSeminorm_sub_comm α a W1 U1,
        intervalHolderSeminorm_sub_comm (2 * α) a W2 U2]⟩

/-! ### Section 3: Parabolic space-time controlled rough path norms and weights -/

/-- Supremum norm of a space-time function $f$ on $[0, t] \times [-a, a]$. -/
noncomputable def parabolicSupNorm (t a : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  sSup ({0} ∪ { r : ℝ | ∃ s x, s ∈ Set.Icc 0 t ∧ x ∈ Set.Icc (-a) a ∧ r = |f s x| })

/-- Definitional expansion of `RoughPath.parabolicSupNorm`. -/
theorem parabolicSupNorm_def (t a : ℝ) (f : ℝ → ℝ → ℝ) :
    parabolicSupNorm t a f =
      sSup ({0} ∪ { r : ℝ | ∃ s x, s ∈ Set.Icc 0 t ∧ x ∈ Set.Icc (-a) a ∧ r = |f s x| }) := by
  rfl

/-- Nonnegativity of `RoughPath.parabolicSupNorm`. -/
theorem parabolicSupNorm_nonneg (t a : ℝ) (f : ℝ → ℝ → ℝ) :
    0 ≤ parabolicSupNorm t a f := sSup_insert_zero_nonneg _

/-- The parabolic supremum norm of the zero function vanishes. -/
@[simp, grind =] theorem parabolicSupNorm_zero (t a : ℝ) : parabolicSupNorm t a 0 = 0 := by
  rw [parabolicSupNorm_def]
  exact sSup_insert_zero_eq_zero fun r ⟨_, _, _, _, hr⟩ ↦ by simp [hr]

/-- Symmetry of `RoughPath.parabolicSupNorm` on a pointwise difference. -/
theorem parabolicSupNorm_sub_comm (t a : ℝ) (f g : ℝ → ℝ → ℝ) :
    parabolicSupNorm t a (fun s x ↦ f s x - g s x) =
      parabolicSupNorm t a (fun s x ↦ g s x - f s x) := by
  simp only [parabolicSupNorm_def]
  congr 2; ext r
  constructor <;> rintro ⟨s, x, hs, hx, rfl⟩ <;>
    exact ⟨s, x, hs, hx, by rw [abs_sub_comm]⟩

/-- Upper-bound criterion for `RoughPath.parabolicSupNorm`. -/
theorem parabolicSupNorm_le {t a C : ℝ} {f : ℝ → ℝ → ℝ} (hC : 0 ≤ C)
    (hf : ∀ s ∈ Set.Icc 0 t, ∀ x ∈ Set.Icc (-a) a, |f s x| ≤ C) :
    parabolicSupNorm t a f ≤ C := by
  rw [parabolicSupNorm_def]
  exact sSup_insert_zero_le hC fun r ⟨s, x, hs, hx, hr⟩ ↦ hr ▸ hf s hs x hx

/-- Parabolic $\beta$-Hölder seminorm of a space-time function $f$ on $[0, t] \times [-a, a]$. -/
noncomputable def parabolicHolderSeminorm (β t a : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  sSup ({0} ∪ { r : ℝ | ∃ s s' x x',
    s ∈ Set.Icc 0 t ∧ s' ∈ Set.Icc 0 t ∧ x ∈ Set.Icc (-a) a ∧ x' ∈ Set.Icc (-a) a ∧
    (s ≠ s' ∨ x ≠ x') ∧
    r = |f s' x' - f s x| / (|s' - s| ^ (β / 2) + |x' - x| ^ β) })

/-- Definitional expansion of `RoughPath.parabolicHolderSeminorm`. -/
theorem parabolicHolderSeminorm_def (β t a : ℝ) (f : ℝ → ℝ → ℝ) :
    parabolicHolderSeminorm β t a f =
      sSup ({0} ∪ { r : ℝ | ∃ s s' x x',
        s ∈ Set.Icc 0 t ∧ s' ∈ Set.Icc 0 t ∧ x ∈ Set.Icc (-a) a ∧ x' ∈ Set.Icc (-a) a ∧
        (s ≠ s' ∨ x ≠ x') ∧
        r = |f s' x' - f s x| / (|s' - s| ^ (β / 2) + |x' - x| ^ β) }) := by rfl

/-- Nonnegativity of `RoughPath.parabolicHolderSeminorm`. -/
theorem parabolicHolderSeminorm_nonneg (β t a : ℝ) (f : ℝ → ℝ → ℝ) :
    0 ≤ parabolicHolderSeminorm β t a f := sSup_insert_zero_nonneg _

/-- The parabolic $\beta$-Hölder seminorm of the zero function vanishes. -/
@[simp, grind =] theorem parabolicHolderSeminorm_zero (β t a : ℝ) :
    parabolicHolderSeminorm β t a 0 = 0 := by
  rw [parabolicHolderSeminorm_def]
  exact sSup_insert_zero_eq_zero fun r ⟨_, _, _, _, _, _, _, _, _, hr⟩ ↦ by simp [hr]

/-- Symmetry of `RoughPath.parabolicHolderSeminorm` on a pointwise difference. -/
theorem parabolicHolderSeminorm_sub_comm (β t a : ℝ) (f g : ℝ → ℝ → ℝ) :
    parabolicHolderSeminorm β t a (fun s x ↦ f s x - g s x) =
      parabolicHolderSeminorm β t a (fun s x ↦ g s x - f s x) := by
  simp only [parabolicHolderSeminorm_def]
  congr 2; ext r
  constructor <;> rintro ⟨s, s', x, x', hs, hs', hx, hx', hne, rfl⟩
  · refine ⟨s, s', x, x', hs, hs', hx, hx', hne, ?_⟩
    congr 1
    rw [show (g s' x' - f s' x') - (g s x - f s x) =
      -((f s' x' - g s' x') - (f s x - g s x)) by ring, abs_neg]
  · refine ⟨s, s', x, x', hs, hs', hx, hx', hne, ?_⟩
    congr 1
    rw [show (f s' x' - g s' x') - (f s x - g s x) =
      -((g s' x' - f s' x') - (g s x - f s x)) by ring, abs_neg]

/-- Weighted parabolic bracket norm on $[0, t] \times [-a, a]$. -/
noncomputable def parabolicBracketNorm (β t a : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  parabolicSupNorm t a f + a ^ (-(β / 2)) * parabolicHolderSeminorm β t a f

/-- Definitional expansion of `RoughPath.parabolicBracketNorm`. -/
theorem parabolicBracketNorm_def (β t a : ℝ) (f : ℝ → ℝ → ℝ) :
    parabolicBracketNorm β t a f =
      parabolicSupNorm t a f + a ^ (-(β / 2)) * parabolicHolderSeminorm β t a f := by rfl

/-- Nonnegativity of `RoughPath.parabolicBracketNorm` for nonnegative radius $a \ge 0$. -/
theorem parabolicBracketNorm_nonneg (β t : ℝ) {a : ℝ} (ha : 0 ≤ a) (f : ℝ → ℝ → ℝ) :
    0 ≤ parabolicBracketNorm β t a f := by
  rw [parabolicBracketNorm_def]
  exact add_nonneg (parabolicSupNorm_nonneg t a f)
    (mul_nonneg (Real.rpow_nonneg ha _) (parabolicHolderSeminorm_nonneg β t a f))

/-- The parabolic bracket norm of the zero function vanishes. -/
@[simp, grind =] theorem parabolicBracketNorm_zero (β t a : ℝ) :
    parabolicBracketNorm β t a 0 = 0 := by
  rw [parabolicBracketNorm_def, parabolicSupNorm_zero, parabolicHolderSeminorm_zero, mul_zero,
    add_zero]

/-- Symmetry of `RoughPath.parabolicBracketNorm` on a pointwise difference. -/
theorem parabolicBracketNorm_sub_comm (β t a : ℝ) (f g : ℝ → ℝ → ℝ) :
    parabolicBracketNorm β t a (fun s x ↦ f s x - g s x) =
      parabolicBracketNorm β t a (fun s x ↦ g s x - f s x) := by
  rw [parabolicBracketNorm_def, parabolicBracketNorm_def,
    parabolicSupNorm_sub_comm, parabolicHolderSeminorm_sub_comm]

/-- Spatial controlled Taylor remainder $v(t, y) - v(t, x) - v'(t, x)(W(y) - W(x))$. -/
def controlledSpaceRemainder (W : ℝ → ℝ) (v dv : ℝ → ℝ → ℝ) (t x y : ℝ) : ℝ :=
  v t y - v t x - dv t x * (W y - W x)

/-- Definitional expansion of `RoughPath.controlledSpaceRemainder`. -/
theorem controlledSpaceRemainder_def (W : ℝ → ℝ) (v dv : ℝ → ℝ → ℝ) :
    controlledSpaceRemainder W v dv =
      fun t x y ↦ v t y - v t x - dv t x * (W y - W x) := by rfl

/-- Pointwise evaluation of `RoughPath.controlledSpaceRemainder`. -/
@[simp, grind =] theorem controlledSpaceRemainder_apply (W : ℝ → ℝ) (v dv : ℝ → ℝ → ℝ)
    (t x y : ℝ) :
    controlledSpaceRemainder W v dv t x y = v t y - v t x - dv t x * (W y - W x) := by rfl

/-- The spatial controlled remainder of the zero pair $(0, 0)$ vanishes. -/
@[simp, grind =] theorem controlledSpaceRemainder_zero (W : ℝ → ℝ) :
    controlledSpaceRemainder W 0 0 = 0 := by ext t x y; simp

/-- Additivity of `RoughPath.controlledSpaceRemainder` in $(v, v')$. -/
@[simp, grind =] theorem controlledSpaceRemainder_add (W : ℝ → ℝ) (v₁ v₂ dv₁ dv₂ : ℝ → ℝ → ℝ) :
    controlledSpaceRemainder W (v₁ + v₂) (dv₁ + dv₂) =
      controlledSpaceRemainder W v₁ dv₁ + controlledSpaceRemainder W v₂ dv₂ := by
  ext t x y; simp only [controlledSpaceRemainder_apply, Pi.add_apply]; ring

/-- Subtraction linearity of `RoughPath.controlledSpaceRemainder` in $(v, v')$. -/
@[simp, grind =] theorem controlledSpaceRemainder_sub (W : ℝ → ℝ) (v₁ v₂ dv₁ dv₂ : ℝ → ℝ → ℝ) :
    controlledSpaceRemainder W (v₁ - v₂) (dv₁ - dv₂) =
      controlledSpaceRemainder W v₁ dv₁ - controlledSpaceRemainder W v₂ dv₂ := by
  ext t x y; simp only [controlledSpaceRemainder_apply, Pi.sub_apply]; ring

/-- Real scalar homogeneity of `RoughPath.controlledSpaceRemainder` in $(v, v')$. -/
@[simp, grind =] theorem controlledSpaceRemainder_smul (W : ℝ → ℝ) (c : ℝ)
    (v dv : ℝ → ℝ → ℝ) :
    controlledSpaceRemainder W (c • v) (c • dv) = c • controlledSpaceRemainder W v dv := by
  ext t x y; simp only [controlledSpaceRemainder_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The spatial controlled remainder vanishes on the spatial diagonal $x = y$. -/
theorem controlledSpaceRemainder_diag (W : ℝ → ℝ) (v dv : ℝ → ℝ → ℝ) (t x : ℝ) :
    controlledSpaceRemainder W v dv t x x = 0 := by simp

/-- Exponential space-time growth weight $\exp(\lambda t + \theta a + \theta a t)$. -/
noncomputable def expSpaceTimeWeight (θ lam a t : ℝ) : ℝ :=
  Real.exp (lam * t + θ * a + θ * a * t)

/-- Definitional expansion of `RoughPath.expSpaceTimeWeight`. -/
theorem expSpaceTimeWeight_def (θ lam : ℝ) :
    expSpaceTimeWeight θ lam = fun a t ↦ Real.exp (lam * t + θ * a + θ * a * t) := by rfl

/-- Pointwise evaluation of `RoughPath.expSpaceTimeWeight`. -/
@[simp, grind =] theorem expSpaceTimeWeight_apply (θ lam a t : ℝ) :
    expSpaceTimeWeight θ lam a t = Real.exp (lam * t + θ * a + θ * a * t) := by rfl

/-- Strict positivity of `RoughPath.expSpaceTimeWeight`. -/
theorem expSpaceTimeWeight_pos (θ lam a t : ℝ) : 0 < expSpaceTimeWeight θ lam a t := by
  rw [expSpaceTimeWeight_apply]; exact Real.exp_pos _

/-- Monotonicity of `RoughPath.expSpaceTimeWeight` in the exponential parameter $\lambda$. -/
theorem expSpaceTimeWeight_mono_lam {θ lam₁ lam₂ a t : ℝ} (ht : 0 ≤ t) (hlam : lam₁ ≤ lam₂) :
    expSpaceTimeWeight θ lam₁ a t ≤ expSpaceTimeWeight θ lam₂ a t := by
  rw [expSpaceTimeWeight_apply, expSpaceTimeWeight_apply]
  exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right hlam ht])

/-- Inverse initial-singularity weight $(a^\chi (a^{\beta/2} + t^{-\beta/2}))^{-1}$ for $t \ne 0$,
and $0$ at $t = 0$. -/
noncomputable def invSingularityWeight (β χ a t : ℝ) : ℝ :=
  if t = 0 then 0 else (a ^ χ * (a ^ (β / 2) + t ^ (-(β / 2))))⁻¹

/-- Definitional expansion of `RoughPath.invSingularityWeight`. -/
theorem invSingularityWeight_def (β χ a : ℝ) :
    invSingularityWeight β χ a =
      fun t ↦ if t = 0 then 0 else (a ^ χ * (a ^ (β / 2) + t ^ (-(β / 2))))⁻¹ := by rfl

/-- Pointwise evaluation of `RoughPath.invSingularityWeight`. -/
theorem invSingularityWeight_apply (β χ a t : ℝ) :
    invSingularityWeight β χ a t =
      if t = 0 then 0 else (a ^ χ * (a ^ (β / 2) + t ^ (-(β / 2))))⁻¹ := by rfl

/-- Evaluation of `RoughPath.invSingularityWeight` at $t = 0$. -/
@[simp, grind =] theorem invSingularityWeight_zero (β χ a : ℝ) :
    invSingularityWeight β χ a 0 = 0 := by simp [invSingularityWeight_apply]

/-- Evaluation of `RoughPath.invSingularityWeight` away from $t = 0$. -/
theorem invSingularityWeight_of_ne_zero (β χ a : ℝ) {t : ℝ} (ht : t ≠ 0) :
    invSingularityWeight β χ a t = (a ^ χ * (a ^ (β / 2) + t ^ (-(β / 2))))⁻¹ := by
  simp [invSingularityWeight_apply, ht]

/-- Nonnegativity of `RoughPath.invSingularityWeight` for $a \ge 0$ and $t \ge 0$. -/
theorem invSingularityWeight_nonneg (β χ : ℝ) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    0 ≤ invSingularityWeight β χ a t := by
  rw [invSingularityWeight_apply]
  split_ifs
  · exact le_rfl
  · exact inv_nonneg.mpr (mul_nonneg (Real.rpow_nonneg ha _)
      (add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg ht _)))

/-- Weighted parabolic controlled rough path norm on $[0, T] \times \mathbb{R}$. -/
noncomputable def weightedControlledNorm (T α β χ θ lam : ℝ) (W : ℝ → ℝ)
    (v dv : ℝ → ℝ → ℝ) : ℝ :=
  sSup ({0} ∪ { r : ℝ | ∃ t a : ℝ, t ∈ Set.Icc 0 T ∧ 1 ≤ a ∧
    r = (expSpaceTimeWeight θ lam a t)⁻¹ *
      (parabolicBracketNorm β t a v +
        lam ^ (-((α - β) / 4)) * parabolicBracketNorm β t a dv +
        lam ^ (-((α - β) / 4)) * invSingularityWeight β χ a t *
          intervalHolderSeminorm (2 * β) a (controlledSpaceRemainder W v dv t)) })

/-- Definitional expansion of `RoughPath.weightedControlledNorm`. -/
theorem weightedControlledNorm_def (T α β χ θ lam : ℝ) (W : ℝ → ℝ)
    (v dv : ℝ → ℝ → ℝ) :
    weightedControlledNorm T α β χ θ lam W v dv =
      sSup ({0} ∪ { r : ℝ | ∃ t a : ℝ, t ∈ Set.Icc 0 T ∧ 1 ≤ a ∧
        r = (expSpaceTimeWeight θ lam a t)⁻¹ *
          (parabolicBracketNorm β t a v +
            lam ^ (-((α - β) / 4)) * parabolicBracketNorm β t a dv +
            lam ^ (-((α - β) / 4)) * invSingularityWeight β χ a t *
              intervalHolderSeminorm (2 * β) a (controlledSpaceRemainder W v dv t)) }) := by rfl

/-- Nonnegativity of `RoughPath.weightedControlledNorm`. -/
theorem weightedControlledNorm_nonneg (T α β χ θ lam : ℝ) (W : ℝ → ℝ)
    (v dv : ℝ → ℝ → ℝ) :
    0 ≤ weightedControlledNorm T α β χ θ lam W v dv := sSup_insert_zero_nonneg _

/-- The weighted controlled norm of the zero pair $(0, 0)$ vanishes. -/
@[simp, grind =] theorem weightedControlledNorm_zero (T α β χ θ lam : ℝ) (W : ℝ → ℝ) :
    weightedControlledNorm T α β χ θ lam W 0 0 = 0 := by
  rw [weightedControlledNorm_def]
  exact sSup_insert_zero_eq_zero fun r ⟨_, _, _, _, hr⟩ ↦ by simp [hr]

/-- Antitonicity of `RoughPath.weightedControlledNorm` in the exponential weight parameter
$\lambda$. -/
theorem weightedControlledNorm_anti_lam {T α β χ θ lam₁ lam₂ : ℝ} {W : ℝ → ℝ}
    {v dv : ℝ → ℝ → ℝ} (hβα : β ≤ α) (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂)
    (hbdd : BddAbove { r : ℝ | ∃ t a : ℝ, t ∈ Set.Icc 0 T ∧ 1 ≤ a ∧
      r = (expSpaceTimeWeight θ lam₁ a t)⁻¹ *
        (parabolicBracketNorm β t a v +
          lam₁ ^ (-((α - β) / 4)) * parabolicBracketNorm β t a dv +
          lam₁ ^ (-((α - β) / 4)) * invSingularityWeight β χ a t *
            intervalHolderSeminorm (2 * β) a (controlledSpaceRemainder W v dv t)) }) :
    weightedControlledNorm T α β χ θ lam₂ W v dv ≤
      weightedControlledNorm T α β χ θ lam₁ W v dv := by
  rw [weightedControlledNorm_def, weightedControlledNorm_def]
  have hbdd' := (bddAbove_singleton (a := (0 : ℝ))).union hbdd
  apply sSup_insert_zero_le (sSup_insert_zero_nonneg _)
  rintro r ⟨t, a, ht, ha, rfl⟩
  have ha0 : 0 ≤ a := by linarith
  have hlam₂ : 0 < lam₂ := lt_of_lt_of_le hlam₁ hlam
  have hexp_le : (expSpaceTimeWeight θ lam₂ a t)⁻¹ ≤ (expSpaceTimeWeight θ lam₁ a t)⁻¹ :=
    inv_anti₀ (expSpaceTimeWeight_pos θ lam₁ a t) (expSpaceTimeWeight_mono_lam ht.1 hlam)
  have hrpow_le : lam₂ ^ (-((α - β) / 4)) ≤ lam₁ ^ (-((α - β) / 4)) :=
    Real.rpow_le_rpow_of_nonpos hlam₁ hlam (by linarith)
  have hrpow_nn : 0 ≤ lam₂ ^ (-((α - β) / 4)) := Real.rpow_nonneg hlam₂.le _
  have hA := parabolicBracketNorm_nonneg β t ha0 v
  have hB := parabolicBracketNorm_nonneg β t ha0 dv
  have hC := mul_nonneg (invSingularityWeight_nonneg β χ ha0 ht.1)
    (intervalHolderSeminorm_nonneg (2 * β) a (controlledSpaceRemainder W v dv t))
  have hsum_le :
      parabolicBracketNorm β t a v + lam₂ ^ (-((α - β) / 4)) * parabolicBracketNorm β t a dv +
          lam₂ ^ (-((α - β) / 4)) * invSingularityWeight β χ a t *
            intervalHolderSeminorm (2 * β) a (controlledSpaceRemainder W v dv t) ≤
        parabolicBracketNorm β t a v + lam₁ ^ (-((α - β) / 4)) * parabolicBracketNorm β t a dv +
          lam₁ ^ (-((α - β) / 4)) * invSingularityWeight β χ a t *
            intervalHolderSeminorm (2 * β) a (controlledSpaceRemainder W v dv t) := by
    have h1 := mul_le_mul_of_nonneg_right hrpow_le hB
    have h2 := mul_le_mul_of_nonneg_right hrpow_le hC
    linarith [mul_assoc (lam₂ ^ (-((α - β) / 4))) (invSingularityWeight β χ a t)
        (intervalHolderSeminorm (2 * β) a (controlledSpaceRemainder W v dv t)),
      mul_assoc (lam₁ ^ (-((α - β) / 4))) (invSingularityWeight β χ a t)
        (intervalHolderSeminorm (2 * β) a (controlledSpaceRemainder W v dv t))]
  have hsum_nn :
      0 ≤ parabolicBracketNorm β t a v + lam₂ ^ (-((α - β) / 4)) * parabolicBracketNorm β t a dv +
        lam₂ ^ (-((α - β) / 4)) * invSingularityWeight β χ a t *
          intervalHolderSeminorm (2 * β) a (controlledSpaceRemainder W v dv t) := by
    have h3 : 0 ≤ lam₂ ^ (-((α - β) / 4)) * invSingularityWeight β χ a t *
        intervalHolderSeminorm (2 * β) a (controlledSpaceRemainder W v dv t) := by
      rw [mul_assoc]; exact mul_nonneg hrpow_nn hC
    linarith [mul_nonneg hrpow_nn hB]
  exact le_trans
    (mul_le_mul hexp_le hsum_le hsum_nn (inv_nonneg.mpr (expSpaceTimeWeight_pos _ _ _ _).le))
    (le_csSup hbdd' (Set.mem_union_right _ ⟨t, a, ht, ha, rfl⟩))

/-- Weighted parabolic controlled rough path distance between $(u, u')$ controlled by $U$ and
$(v, v')$ controlled by $W$. -/
noncomputable def weightedControlledDist (T α β χ θ lam : ℝ) (U W : ℝ → ℝ)
    (u du v dv : ℝ → ℝ → ℝ) : ℝ :=
  sSup ({0} ∪ { r : ℝ | ∃ t a : ℝ, t ∈ Set.Icc 0 T ∧ 1 ≤ a ∧
    r = (expSpaceTimeWeight θ lam a t)⁻¹ *
      (parabolicBracketNorm β t a (fun s x ↦ u s x - v s x) +
        lam ^ (-((α - β) / 4)) * parabolicBracketNorm β t a (fun s x ↦ du s x - dv s x) +
        lam ^ (-((α - β) / 4)) * invSingularityWeight β χ a t *
          intervalHolderSeminorm (2 * β) a
            (fun x y ↦ controlledSpaceRemainder U u du t x y -
              controlledSpaceRemainder W v dv t x y)) })

/-- Definitional expansion of `RoughPath.weightedControlledDist`. -/
theorem weightedControlledDist_def (T α β χ θ lam : ℝ) (U W : ℝ → ℝ)
    (u du v dv : ℝ → ℝ → ℝ) :
    weightedControlledDist T α β χ θ lam U W u du v dv =
      sSup ({0} ∪ { r : ℝ | ∃ t a : ℝ, t ∈ Set.Icc 0 T ∧ 1 ≤ a ∧
        r = (expSpaceTimeWeight θ lam a t)⁻¹ *
          (parabolicBracketNorm β t a (fun s x ↦ u s x - v s x) +
            lam ^ (-((α - β) / 4)) * parabolicBracketNorm β t a (fun s x ↦ du s x - dv s x) +
            lam ^ (-((α - β) / 4)) * invSingularityWeight β χ a t *
              intervalHolderSeminorm (2 * β) a
                (fun x y ↦ controlledSpaceRemainder U u du t x y -
                  controlledSpaceRemainder W v dv t x y)) }) := by rfl

/-- Nonnegativity of `RoughPath.weightedControlledDist`. -/
theorem weightedControlledDist_nonneg (T α β χ θ lam : ℝ) (U W : ℝ → ℝ)
    (u du v dv : ℝ → ℝ → ℝ) :
    0 ≤ weightedControlledDist T α β χ θ lam U W u du v dv := sSup_insert_zero_nonneg _

/-- Zero self-distance for `RoughPath.weightedControlledDist`. -/
@[simp, grind =] theorem weightedControlledDist_self (T α β χ θ lam : ℝ) (W : ℝ → ℝ)
    (v dv : ℝ → ℝ → ℝ) :
    weightedControlledDist T α β χ θ lam W W v dv v dv = 0 := by
  rw [weightedControlledDist_def]
  apply sSup_insert_zero_eq_zero
  rintro r ⟨t, a, -, -, rfl⟩
  have h1 : (fun s x ↦ v s x - v s x) = 0 := by ext s x; simp
  have h2 : (fun s x ↦ dv s x - dv s x) = 0 := by ext s x; simp
  have h3 : (fun x y ↦ controlledSpaceRemainder W v dv t x y -
      controlledSpaceRemainder W v dv t x y) = 0 := by ext x y; simp
  rw [h1, h2, h3]; simp

/-- Symmetry of `RoughPath.weightedControlledDist`. -/
theorem weightedControlledDist_symm (T α β χ θ lam : ℝ) (U W : ℝ → ℝ)
    (u du v dv : ℝ → ℝ → ℝ) :
    weightedControlledDist T α β χ θ lam U W u du v dv =
      weightedControlledDist T α β χ θ lam W U v dv u du := by
  simp only [weightedControlledDist_def]
  congr 2; ext r
  constructor <;> rintro ⟨t, a, ht, ha, rfl⟩
  · exact ⟨t, a, ht, ha, by
      rw [parabolicBracketNorm_sub_comm β t a u v, parabolicBracketNorm_sub_comm β t a du dv,
        intervalHolderSeminorm_sub_comm (2 * β) a (controlledSpaceRemainder U u du t)
          (controlledSpaceRemainder W v dv t)]⟩
  · exact ⟨t, a, ht, ha, by
      rw [parabolicBracketNorm_sub_comm β t a v u, parabolicBracketNorm_sub_comm β t a dv du,
        intervalHolderSeminorm_sub_comm (2 * β) a (controlledSpaceRemainder W v dv t)
          (controlledSpaceRemainder U u du t)]⟩

/-! ### Section 4: Polynomially weighted $C^r_L$ and bounded $C^r_b$ function spaces -/

/-- Polynomially weighted $C^r_L(\mathbb{R})$ norm with growth exponent $L$. -/
noncomputable def polyWeightedCrNorm1D (L : ℝ) (r : ℕ) (f : ℝ → ℝ) : ℝ :=
  sSup ({0} ∪ { c : ℝ | ∃ (a : ℝ) (k : ℕ) (x : ℝ),
    1 ≤ a ∧ k ≤ r ∧ x ∈ Set.Icc (-a) a ∧ c = a ^ (-L) * |iteratedDeriv k f x| })

/-- Definitional expansion of `RoughPath.polyWeightedCrNorm1D`. -/
theorem polyWeightedCrNorm1D_def (L : ℝ) (r : ℕ) (f : ℝ → ℝ) :
    polyWeightedCrNorm1D L r f =
      sSup ({0} ∪ { c : ℝ | ∃ (a : ℝ) (k : ℕ) (x : ℝ),
        1 ≤ a ∧ k ≤ r ∧ x ∈ Set.Icc (-a) a ∧
          c = a ^ (-L) * |iteratedDeriv k f x| }) := by rfl

/-- Nonnegativity of `RoughPath.polyWeightedCrNorm1D`. -/
theorem polyWeightedCrNorm1D_nonneg (L : ℝ) (r : ℕ) (f : ℝ → ℝ) :
    0 ≤ polyWeightedCrNorm1D L r f := sSup_insert_zero_nonneg _

/-- The polynomially weighted $C^r_L(\mathbb{R})$ norm of the zero function vanishes. -/
@[simp, grind =] theorem polyWeightedCrNorm1D_zero (L : ℝ) (r : ℕ) :
    polyWeightedCrNorm1D L r 0 = 0 := by
  rw [polyWeightedCrNorm1D_def]
  apply sSup_insert_zero_eq_zero
  rintro c ⟨a, k, x, -, -, -, rfl⟩
  have h0 : iteratedDeriv k (0 : ℝ → ℝ) x = 0 := by
    change iteratedDeriv k (fun _ : ℝ ↦ (0 : ℝ)) x = 0
    cases k with
    | zero => simp
    | succ m => exact iteratedDeriv_const_succ m 0 x
  rw [h0, abs_zero, mul_zero]

/-- Membership predicate for the polynomially weighted smooth space $C^r_L(\mathbb{R})$. -/
def MemPolyWeightedCr1D (L : ℝ) (r : ℕ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ r f ∧
    BddAbove { c : ℝ | ∃ (a : ℝ) (k : ℕ) (x : ℝ),
      1 ≤ a ∧ k ≤ r ∧ x ∈ Set.Icc (-a) a ∧ c = a ^ (-L) * |iteratedDeriv k f x| }

/-- Definitional expansion of `RoughPath.MemPolyWeightedCr1D`. -/
theorem memPolyWeightedCr1D_def (L : ℝ) (r : ℕ) (f : ℝ → ℝ) :
    MemPolyWeightedCr1D L r f =
      (ContDiff ℝ r f ∧
        BddAbove { c : ℝ | ∃ (a : ℝ) (k : ℕ) (x : ℝ),
          1 ≤ a ∧ k ≤ r ∧ x ∈ Set.Icc (-a) a ∧
            c = a ^ (-L) * |iteratedDeriv k f x| }) := by rfl

/-- Equivalence characterization of `RoughPath.MemPolyWeightedCr1D`. -/
theorem memPolyWeightedCr1D_iff (L : ℝ) (r : ℕ) (f : ℝ → ℝ) :
    MemPolyWeightedCr1D L r f ↔
      ContDiff ℝ r f ∧
        BddAbove { c : ℝ | ∃ (a : ℝ) (k : ℕ) (x : ℝ),
          1 ≤ a ∧ k ≤ r ∧ x ∈ Set.Icc (-a) a ∧
            c = a ^ (-L) * |iteratedDeriv k f x| } := by rfl

/-- Membership predicate for the bounded smooth space $C^r_b(\mathbb{R})$. -/
def IsBoundedContDiff1D (r : ℕ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ r f ∧ ∃ M : ℝ, ∀ k ≤ r, ∀ x : ℝ, |iteratedDeriv k f x| ≤ M

/-- Definitional expansion of `RoughPath.IsBoundedContDiff1D`. -/
theorem isBoundedContDiff1D_def (r : ℕ) (f : ℝ → ℝ) :
    IsBoundedContDiff1D r f =
      (ContDiff ℝ r f ∧ ∃ M : ℝ, ∀ k ≤ r, ∀ x : ℝ, |iteratedDeriv k f x| ≤ M) := by rfl

/-- Equivalence characterization of `RoughPath.IsBoundedContDiff1D`. -/
theorem isBoundedContDiff1D_iff (r : ℕ) (f : ℝ → ℝ) :
    IsBoundedContDiff1D r f ↔
      ContDiff ℝ r f ∧ ∃ M : ℝ, ∀ k ≤ r, ∀ x : ℝ, |iteratedDeriv k f x| ≤ M := by rfl

/-- Embedding $C^r_b(\mathbb{R}) \subseteq C^r_L(\mathbb{R})$ for any $L \ge 0$. -/
theorem memPolyWeightedCr1D_of_isBoundedContDiff1D {L : ℝ} (hL : 0 ≤ L) {r : ℕ}
    {f : ℝ → ℝ} (hf : IsBoundedContDiff1D r f) : MemPolyWeightedCr1D L r f := by
  rw [isBoundedContDiff1D_iff] at hf; rw [memPolyWeightedCr1D_iff]
  refine ⟨hf.1, ?_⟩
  rcases hf.2 with ⟨M, hM⟩
  refine ⟨max M 0, ?_⟩
  rintro c ⟨a, k, x, ha, hk, -, rfl⟩
  calc a ^ (-L) * |iteratedDeriv k f x|
      ≤ 1 * max M 0 := mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos ha (neg_nonpos.mpr hL))
        (le_trans (hM k hk x) (le_max_left M 0)) (abs_nonneg _) zero_le_one
    _ = max M 0 := one_mul _

/-- Every constant function lies in $C^r_b(\mathbb{R})$. -/
theorem isBoundedContDiff1D_const (r : ℕ) (c : ℝ) : IsBoundedContDiff1D r (fun _ ↦ c) := by
  rw [isBoundedContDiff1D_iff]
  refine ⟨contDiff_const, |c|, fun k _ x ↦ ?_⟩
  cases k with
  | zero => simp
  | succ m => rw [iteratedDeriv_const_succ, abs_zero]; exact abs_nonneg c

private theorem abs_iteratedDeriv_sin_cos_le_one :
    ∀ k : ℕ, (∀ x : ℝ, |iteratedDeriv k Real.sin x| ≤ 1) ∧
      (∀ x : ℝ, |iteratedDeriv k Real.cos x| ≤ 1)
  | 0 => ⟨fun x ↦ by simpa using Real.abs_sin_le_one x,
      fun x ↦ by simpa using Real.abs_cos_le_one x⟩
  | k + 1 => by
    obtain ⟨hsin, hcos⟩ := abs_iteratedDeriv_sin_cos_le_one k
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [iteratedDeriv_succ', Real.deriv_sin]; exact hcos x
    · rw [iteratedDeriv_succ',
        show deriv Real.cos = -Real.sin from by ext _; exact Real.deriv_cos,
        iteratedDeriv_neg, abs_neg]
      exact hsin x

/-- The sine function lies in $C^r_b(\mathbb{R})$ for every order $r \in \mathbb{N}$. -/
theorem isBoundedContDiff1D_sin (r : ℕ) : IsBoundedContDiff1D r Real.sin := by
  rw [isBoundedContDiff1D_iff]
  exact ⟨Real.contDiff_sin.of_le le_top, 1,
    fun k _ x ↦ (abs_iteratedDeriv_sin_cos_le_one k).1 x⟩

/-- Polynomially weighted $C^r_L([0, T] \times \mathbb{R})$ norm with growth exponent $L$. -/
noncomputable def polyWeightedCrNorm2D (T L : ℝ) (r : ℕ) (g : ℝ → ℝ → ℝ) : ℝ :=
  sSup ({0} ∪ { c : ℝ | ∃ (a : ℝ) (i j : ℕ) (t x : ℝ),
    1 ≤ a ∧ i + j ≤ r ∧ t ∈ Set.Icc 0 T ∧ x ∈ Set.Icc (-a) a ∧
    c = a ^ (-L) * |iteratedDeriv i (fun s ↦ iteratedDeriv j (g s) x) t| })

/-- Definitional expansion of `RoughPath.polyWeightedCrNorm2D`. -/
theorem polyWeightedCrNorm2D_def (T L : ℝ) (r : ℕ) (g : ℝ → ℝ → ℝ) :
    polyWeightedCrNorm2D T L r g =
      sSup ({0} ∪ { c : ℝ | ∃ (a : ℝ) (i j : ℕ) (t x : ℝ),
        1 ≤ a ∧ i + j ≤ r ∧ t ∈ Set.Icc 0 T ∧ x ∈ Set.Icc (-a) a ∧
        c = a ^ (-L) * |iteratedDeriv i (fun s ↦ iteratedDeriv j (g s) x) t| }) := by rfl

/-- Nonnegativity of `RoughPath.polyWeightedCrNorm2D`. -/
theorem polyWeightedCrNorm2D_nonneg (T L : ℝ) (r : ℕ) (g : ℝ → ℝ → ℝ) :
    0 ≤ polyWeightedCrNorm2D T L r g := sSup_insert_zero_nonneg _

/-- The polynomially weighted $C^r_L([0, T] \times \mathbb{R})$ norm of the zero function
vanishes. -/
@[simp, grind =] theorem polyWeightedCrNorm2D_zero (T L : ℝ) (r : ℕ) :
    polyWeightedCrNorm2D T L r 0 = 0 := by
  rw [polyWeightedCrNorm2D_def]
  apply sSup_insert_zero_eq_zero
  rintro c ⟨a, i, j, t, x, -, -, -, -, rfl⟩
  have hj : (fun s : ℝ ↦ iteratedDeriv j ((0 : ℝ → ℝ → ℝ) s) x) = fun _ ↦ (0 : ℝ) := by
    ext s; change iteratedDeriv j (fun _ : ℝ ↦ (0 : ℝ)) x = 0
    cases j with
    | zero => simp
    | succ m => exact iteratedDeriv_const_succ m 0 x
  rw [hj]
  cases i with
  | zero => simp
  | succ m => rw [iteratedDeriv_const_succ, abs_zero, mul_zero]

/-- Membership predicate for the two-dimensional polynomially weighted space
$C^r_L([0, T] \times \mathbb{R})$. -/
def MemPolyWeightedCr2D (T L : ℝ) (r : ℕ) (g : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ r (Function.uncurry g) ∧
    BddAbove { c : ℝ | ∃ (a : ℝ) (i j : ℕ) (t x : ℝ),
      1 ≤ a ∧ i + j ≤ r ∧ t ∈ Set.Icc 0 T ∧ x ∈ Set.Icc (-a) a ∧
      c = a ^ (-L) * |iteratedDeriv i (fun s ↦ iteratedDeriv j (g s) x) t| }

/-- Definitional expansion of `RoughPath.MemPolyWeightedCr2D`. -/
theorem memPolyWeightedCr2D_def (T L : ℝ) (r : ℕ) (g : ℝ → ℝ → ℝ) :
    MemPolyWeightedCr2D T L r g =
      (ContDiff ℝ r (Function.uncurry g) ∧
        BddAbove { c : ℝ | ∃ (a : ℝ) (i j : ℕ) (t x : ℝ),
          1 ≤ a ∧ i + j ≤ r ∧ t ∈ Set.Icc 0 T ∧ x ∈ Set.Icc (-a) a ∧
          c = a ^ (-L) * |iteratedDeriv i (fun s ↦ iteratedDeriv j (g s) x) t| }) := by rfl

/-- Equivalence characterization of `RoughPath.MemPolyWeightedCr2D`. -/
theorem memPolyWeightedCr2D_iff (T L : ℝ) (r : ℕ) (g : ℝ → ℝ → ℝ) :
    MemPolyWeightedCr2D T L r g ↔
      ContDiff ℝ r (Function.uncurry g) ∧
        BddAbove { c : ℝ | ∃ (a : ℝ) (i j : ℕ) (t x : ℝ),
          1 ≤ a ∧ i + j ≤ r ∧ t ∈ Set.Icc 0 T ∧ x ∈ Set.Icc (-a) a ∧
          c = a ^ (-L) * |iteratedDeriv i (fun s ↦ iteratedDeriv j (g s) x) t| } := by rfl

/-- Membership predicate for the two-dimensional bounded smooth space
$C^r_b([0, T] \times \mathbb{R})$. -/
def IsBoundedContDiff2D (T : ℝ) (r : ℕ) (g : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ r (Function.uncurry g) ∧
    ∃ M : ℝ, ∀ i j, i + j ≤ r → ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      |iteratedDeriv i (fun s ↦ iteratedDeriv j (g s) x) t| ≤ M

/-- Definitional expansion of `RoughPath.IsBoundedContDiff2D`. -/
theorem isBoundedContDiff2D_def (T : ℝ) (r : ℕ) (g : ℝ → ℝ → ℝ) :
    IsBoundedContDiff2D T r g =
      (ContDiff ℝ r (Function.uncurry g) ∧
        ∃ M : ℝ, ∀ i j, i + j ≤ r → ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
          |iteratedDeriv i (fun s ↦ iteratedDeriv j (g s) x) t| ≤ M) := by rfl

/-- Equivalence characterization of `RoughPath.IsBoundedContDiff2D`. -/
theorem isBoundedContDiff2D_iff (T : ℝ) (r : ℕ) (g : ℝ → ℝ → ℝ) :
    IsBoundedContDiff2D T r g ↔
      ContDiff ℝ r (Function.uncurry g) ∧
        ∃ M : ℝ, ∀ i j, i + j ≤ r → ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
          |iteratedDeriv i (fun s ↦ iteratedDeriv j (g s) x) t| ≤ M := by rfl

/-- Embedding $C^r_b([0, T] \times \mathbb{R}) \subseteq C^r_L([0, T] \times \mathbb{R})$ for any
$L \ge 0$. -/
theorem memPolyWeightedCr2D_of_isBoundedContDiff2D {T L : ℝ} (hL : 0 ≤ L) {r : ℕ}
    {g : ℝ → ℝ → ℝ} (hg : IsBoundedContDiff2D T r g) : MemPolyWeightedCr2D T L r g := by
  rw [isBoundedContDiff2D_iff] at hg; rw [memPolyWeightedCr2D_iff]
  refine ⟨hg.1, ?_⟩
  rcases hg.2 with ⟨M, hM⟩
  refine ⟨max M 0, ?_⟩
  rintro c ⟨a, i, j, t, x, ha, hij, ht, -, rfl⟩
  calc a ^ (-L) * |iteratedDeriv i (fun s ↦ iteratedDeriv j (g s) x) t|
      ≤ 1 * max M 0 := mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos ha (neg_nonpos.mpr hL))
        (le_trans (hM i j hij t ht x) (le_max_left M 0)) (abs_nonneg _) zero_le_one
    _ = max M 0 := one_mul _

/-- Every constant two-variable function lies in $C^r_b([0, T] \times \mathbb{R})$. -/
theorem isBoundedContDiff2D_const (T : ℝ) (r : ℕ) (c : ℝ) :
    IsBoundedContDiff2D T r (fun _ _ ↦ c) := by
  rw [isBoundedContDiff2D_iff]
  refine ⟨contDiff_const, |c|, fun i j _ t _ x ↦ ?_⟩
  cases i with
  | zero =>
    simp only [iteratedDeriv_zero]
    cases j with
    | zero => simp
    | succ n => rw [iteratedDeriv_const_succ, abs_zero]; exact abs_nonneg c
  | succ m =>
    rw [iteratedDeriv_const_succ, abs_zero]; exact abs_nonneg c

/-- The spatially sinusoidal function $(t, x) \mapsto \sin x$ lies in
$C^r_b([0, T] \times \mathbb{R})$ for every order $r \in \mathbb{N}$. -/
theorem isBoundedContDiff2D_sin_snd (T : ℝ) (r : ℕ) :
    IsBoundedContDiff2D T r (fun _ x ↦ Real.sin x) := by
  rw [isBoundedContDiff2D_iff]
  refine ⟨(Real.contDiff_sin.comp contDiff_snd).of_le le_top, 1, fun i j _ t _ x ↦ ?_⟩
  cases i with
  | zero => simpa only [iteratedDeriv_zero] using (abs_iteratedDeriv_sin_cos_le_one j).1 x
  | succ m => rw [iteratedDeriv_const_succ, abs_zero]; exact zero_le_one

end RoughPath
