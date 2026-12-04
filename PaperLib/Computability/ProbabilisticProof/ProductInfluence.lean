module

public import PaperLib.Analysis.BooleanFunction.Influence
public import PaperLib.Analysis.BooleanFunction.NoiseOperator
public import PaperLib.Dynamics.NilfactorGowers.GowersBoxNorm

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Logic.Equiv.Finset

/-!
# Product-Space Coordinate Influences, Cross-Influences, and Subadditivity

This module develops coordinate variance, coordinate influence, $t$-way cross-influence, and
degree-truncated Boolean influence for complex-valued functions on finite product spaces
$\prod_{i \in \iota} \alpha_i \to \mathbb{C}$ and real-valued functions on Boolean hypercubes
$(\iota \to \mathrm{Bool}) \to \mathbb{R}$:

1. **Finite-space complex variance and product subadditivity**:
   - `AddCommGroup.finVar`: uniform complex variance
     $\mathrm{Var}[f] = \mathbb{E}_x \|f(x) - \mathbb{E} f\|^2$, pairwise-difference identity
     $2\,\mathrm{Var}[f] = \mathbb{E}_{x,y}\|f(x) - f(y)\|^2$, and the bounded-product inequality
     $\mathrm{Var}[f g] \le 3(\mathrm{Var}[f] + \mathrm{Var}[g])$ for $\|f\|_\infty, \|g\|_\infty
     \le 1$.
2. **Product-space coordinate influences and Fourier expansion**:
   - `AddCommGroup.prodCoordVar`, `AddCommGroup.prodCoordInf`, `AddCommGroup.maxProdCoordInf`:
     coordinate variance and coordinate influence on $\prod_{i \in \iota} \alpha_i \to \mathbb{C}$,
     bounded binary and $k$-ary product inequalities, translation and conjugation invariance on
     product abelian groups $\prod_{i \in \iota} G_i$, character Fourier expansion via
     `AddChar.DependsOnCoord`, and the $(\iota \to \mathrm{Bool}) \to \mathbb{R}$ bridge
     `BooleanFunction.boolToZModComplex` together with the $\pm 1$ union bound and $[-1, 1]$ hybrid
     bound.
3. **$t$-way cross-influence and degree-truncated Boolean influence**:
   - `AddCommGroup.prodCrossInf`: $t$-way cross-influence across an indexed family of functions,
     threshold characterizations, and $2$-to-$1$ fiber compression.
   - `BooleanFunction.lowDegCoordInf`, `BooleanFunction.lowDegCrossInf`: degree-$\le d$ Walsh
     influence and cross-influence, total low-degree influence bound
     $\sum_i \mathrm{Inf}_i^{\le d}(f) \le d$, high-influence coordinate count bound, and Beckner
     noise-operator tail comparison.

## Main declarations

* `AddCommGroup.finVar`, `AddCommGroup.finVar_mul_le`: uniform complex variance and $3$-factor
  bounded-product inequality.
* `AddCommGroup.prodCoordVar`, `AddCommGroup.prodCoordInf`, `AddCommGroup.maxProdCoordInf`,
  `AddCommGroup.prodCoordInf_mul_le`, `AddCommGroup.prodCoordInf_cube_prod_le`,
  `AddCommGroup.prodCoordInf_fin_prod_le`: product-space coordinate influence and product bounds.
* `AddChar.DependsOnCoord`, `AddCommGroup.prodCoordInf_eq_sum_charFourierCoeff`,
  `AddCommGroup.norm_charFourierCoeff_sq_le_maxProdCoordInf`: character Fourier decomposition of
  coordinate influence on finite abelian product groups.
* `BooleanFunction.boolToZModComplex`, `BooleanFunction.prodCoordInf_boolToZModComplex`,
  `BooleanFunction.coordInf_prod_le_sum`, `BooleanFunction.coordInf_prod_le_card_mul_sum`,
  `BooleanFunction.lowDegCoordInf`, `BooleanFunction.lowDegCrossInf`,
  `BooleanFunction.sum_lowDegCoordInf_le`: Boolean bridge, product bounds, and low-degree
  influences.
* `AddCommGroup.prodCrossInf`, `AddCommGroup.prodCrossInf_le_iff`: $t$-way cross-influence and
  threshold equivalence.
-/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators

namespace AddCommGroup

/-! ### 1. Complex Variance on Finite Uniform Spaces and Bounded-Product Inequality -/

section FinVarBasic

variable {Ω : Type*} [Fintype Ω]

/-- Uniform complex variance
$\mathrm{Var}[f] = \mathbb{E}_{x \in \Omega}\|f(x) - \mathbb{E}_{y \in \Omega} f(y)\|^2$
on a finite type $\Omega$. -/
def finVar (f : Ω → ℂ) : ℝ :=
  𝔼 x : Ω, ‖f x - 𝔼 y : Ω, f y‖ ^ 2

/-- Definitional unfolding of `AddCommGroup.finVar`. -/
lemma finVar_def (f : Ω → ℂ) :
    finVar f = 𝔼 x : Ω, ‖f x - 𝔼 y : Ω, f y‖ ^ 2 := rfl

/-- Uniform complex variance is nonnegative. -/
lemma finVar_nonneg (f : Ω → ℂ) : 0 ≤ finVar f :=
  expect_nonneg fun _ _ ↦ sq_nonneg _

/-- Complex conjugation preserves `AddCommGroup.finVar`. -/
@[simp]
lemma finVar_conj (f : Ω → ℂ) : finVar (fun x ↦ starRingEnd ℂ (f x)) = finVar f := by
  rw [finVar_def, finVar_def]
  refine expect_congr rfl fun x _ ↦ ?_
  rw [← map_expect (starRingEnd ℂ), ← map_sub, RingHomIsometric.norm_map]

/-- Parity conjugation preserves `AddCommGroup.finVar`. -/
@[simp]
lemma finVar_parityConj (k : ℕ) (f : Ω → ℂ) :
    finVar (fun x ↦ parityConj k (f x)) = finVar f := by
  by_cases hk : Even k
  · simp [parityConj_def, hk]
  · simp [parityConj_def, hk, finVar_conj]

/-- Transport of `AddCommGroup.finVar` along an equivalence. -/
lemma finVar_comp_equiv {Ω' : Type*} [Fintype Ω'] (e : Ω' ≃ Ω) (f : Ω → ℂ) :
    finVar (f ∘ e) = finVar f := by
  rw [finVar_def, finVar_def]
  dsimp only [Function.comp_def]
  have hexp : (𝔼 y : Ω', f (e y)) = 𝔼 y : Ω, f y :=
    Fintype.expect_equiv e (fun y ↦ f (e y)) f fun _ ↦ rfl
  simp_rw [hexp]
  exact Fintype.expect_equiv e (fun x ↦ ‖f (e x) - 𝔼 y : Ω, f y‖ ^ 2)
    (fun x ↦ ‖f x - 𝔼 y : Ω, f y‖ ^ 2) fun _ ↦ rfl

end FinVarBasic

section FinVarNonempty

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

private lemma norm_expect_le_complex {κ : Type*} (s : Finset κ) (g : κ → ℂ) :
    ‖𝔼 i ∈ s, g i‖ ≤ 𝔼 i ∈ s, ‖g i‖ := by
  simp only [expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le s g) (Nat.cast_nonneg _)

/-- The variance of any constant function on a nonempty finite space is $0$. -/
@[simp]
lemma finVar_const (c : ℂ) : finVar (fun _ : Ω ↦ c) = 0 := by
  simp_rw [finVar_def, expect_const univ_nonempty, sub_self, norm_zero,
    zero_pow (by decide : 2 ≠ 0)]

/-- The variance of the zero function is $0$. -/
@[simp, grind =]
lemma finVar_zero : finVar (0 : Ω → ℂ) = 0 := finVar_const 0

/-- Second-moment identity $\mathrm{Var}[f] = \mathbb{E}_x\|f(x)\|^2 - \|\mathbb{E}_x f(x)\|^2$. -/
theorem finVar_eq_expect_norm_sq_sub (f : Ω → ℂ) :
    finVar f = (𝔼 x : Ω, ‖f x‖ ^ 2) - ‖𝔼 x : Ω, f x‖ ^ 2 := by
  let μ : ℂ := 𝔼 y : Ω, f y
  have hpt : ∀ x : Ω, ((‖f x - μ‖ ^ 2 : ℝ) : ℂ) =
      ((‖f x‖ ^ 2 : ℝ) : ℂ) - f x * starRingEnd ℂ μ -
        μ * starRingEnd ℂ (f x) + ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    simp only [Complex.ofReal_pow, ← Complex.mul_conj', map_sub]
    ring
  refine Complex.ofReal_inj.mp ?_
  rw [finVar_def, Complex.ofReal_sub, Complex.ofReal_expect, Complex.ofReal_expect]
  change (𝔼 x : Ω, ((‖f x - μ‖ ^ 2 : ℝ) : ℂ)) = _
  simp_rw [hpt, expect_add_distrib, expect_sub_distrib, ← expect_mul, ← mul_expect, ← map_expect]
  rw [expect_const univ_nonempty]
  dsimp [μ]
  simp only [Complex.mul_conj', Complex.ofReal_pow]
  ring

/-- Pairwise-difference identity $\mathbb{E}_{x, y}\|f(x) - f(y)\|^2 = 2\,\mathrm{Var}[f]$. -/
theorem expect_norm_sub_sq_eq_two_mul_finVar (f : Ω → ℂ) :
    (𝔼 x : Ω, 𝔼 y : Ω, ‖f x - f y‖ ^ 2) = 2 * finVar f := by
  have hpt : ∀ x y : Ω, ((‖f x - f y‖ ^ 2 : ℝ) : ℂ) =
      ((‖f x‖ ^ 2 : ℝ) : ℂ) + ((‖f y‖ ^ 2 : ℝ) : ℂ) -
        f x * starRingEnd ℂ (f y) - f y * starRingEnd ℂ (f x) := by
    intro x y
    simp only [Complex.ofReal_pow, ← Complex.mul_conj', map_sub]
    ring
  refine Complex.ofReal_inj.mp ?_
  rw [finVar_eq_expect_norm_sq_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub,
    Complex.ofReal_expect, Complex.ofReal_expect]
  simp_rw [Complex.ofReal_expect, hpt, expect_sub_distrib, expect_add_distrib,
    expect_const univ_nonempty, ← mul_expect, ← expect_mul, ← map_expect]
  rw [← mul_expect, ← map_expect, Complex.mul_conj', Complex.ofReal_pow]
  ring

private lemma finVar_mul_le_two_add_four {f g : Ω → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    finVar (fun x ↦ f x * g x) ≤ 2 * finVar f + 4 * finVar g := by
  let μf : ℂ := 𝔼 y : Ω, f y
  let μfg : ℂ := 𝔼 y : Ω, f y * g y
  have hstep1 : ∀ x : Ω, ‖f x * g x - μfg‖ ≤
      ‖f x - μf‖ + 𝔼 y : Ω, ‖f y‖ * ‖g x - g y‖ := by
    intro x
    have hsplit : f x * g x - μfg =
        g x * (f x - μf) + 𝔼 y : Ω, f y * (g x - g y) := by
      have hexp1 : (𝔼 y : Ω, f y * (g x - g y)) = (𝔼 y : Ω, f y) * g x - μfg := by
        simp_rw [mul_sub]
        rw [expect_sub_distrib, ← expect_mul]
      rw [hexp1]
      dsimp [μf, μfg]
      ring
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hg x)
    · refine (norm_expect_le_complex univ (fun y ↦ f y * (g x - g y))).trans ?_
      exact expect_le_expect fun y _ ↦ by rw [norm_mul]
  have hstep2 : ∀ x : Ω, ‖f x * g x - μfg‖ ^ 2 ≤
      2 * ‖f x - μf‖ ^ 2 + 2 * (𝔼 y : Ω, ‖g x - g y‖ ^ 2) := by
    intro x
    have ha := hstep1 x
    have hsq1 : ‖f x * g x - μfg‖ ^ 2 ≤
        (‖f x - μf‖ + 𝔼 y : Ω, ‖f y‖ * ‖g x - g y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ha 2
    have h2ab : (‖f x - μf‖ + 𝔼 y : Ω, ‖f y‖ * ‖g x - g y‖) ^ 2 ≤
        2 * ‖f x - μf‖ ^ 2 + 2 * (𝔼 y : Ω, ‖f y‖ * ‖g x - g y‖) ^ 2 := by
      nlinarith [sq_nonneg (‖f x - μf‖ - 𝔼 y : Ω, ‖f y‖ * ‖g x - g y‖)]
    have hcs : (𝔼 y : Ω, ‖f y‖ * ‖g x - g y‖) ^ 2 ≤ 𝔼 y : Ω, ‖g x - g y‖ ^ 2 := by
      have hle1 : (𝔼 y : Ω, ‖f y‖ * ‖g x - g y‖) ≤ 𝔼 y : Ω, ‖g x - g y‖ :=
        expect_le_expect fun y _ ↦ mul_le_of_le_one_left (norm_nonneg _) (hf y)
      have hnn : 0 ≤ 𝔼 y : Ω, ‖f y‖ * ‖g x - g y‖ :=
        expect_nonneg fun y _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
      refine (pow_le_pow_left₀ hnn hle1 2).trans ?_
      have hvar_diff : 0 ≤ finVar (fun y : Ω ↦ (‖g x - g y‖ : ℂ)) := finVar_nonneg _
      rw [finVar_eq_expect_norm_sq_sub] at hvar_diff
      simp only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), ← Complex.ofReal_expect,
        Real.norm_of_nonneg (expect_nonneg fun _ _ ↦ norm_nonneg _)] at hvar_diff
      linarith
    linarith
  have hexp : finVar (fun x ↦ f x * g x) ≤
      2 * finVar f + 2 * (𝔼 x : Ω, 𝔼 y : Ω, ‖g x - g y‖ ^ 2) := by
    rw [finVar_def, finVar_def, mul_expect, mul_expect, ← expect_add_distrib]
    exact expect_le_expect fun x _ ↦ hstep2 x
  rw [expect_norm_sub_sq_eq_two_mul_finVar] at hexp
  linarith

/-- **Bounded complex product variance inequality**: for $f, g : \Omega \to \mathbb{C}$ satisfying
$\|f(x)\| \le 1$ and $\|g(x)\| \le 1$ for all $x \in \Omega$,
$$\mathrm{Var}[f g] \le 3\,(\mathrm{Var}[f] + \mathrm{Var}[g]).$$ -/
theorem finVar_mul_le {f g : Ω → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    finVar (fun x ↦ f x * g x) ≤ 3 * (finVar f + finVar g) := by
  have h1 := finVar_mul_le_two_add_four hf hg
  have h2 := finVar_mul_le_two_add_four hg hf
  have hcomm : (fun x ↦ g x * f x) = (fun x ↦ f x * g x) := funext fun x ↦ mul_comm (g x) (f x)
  rw [hcomm] at h2
  linarith

end FinVarNonempty

/-! ### 2. Product-Space Coordinate Variance, Influence, and Product Inequalities -/

section ProdCoordVar

variable {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- Coordinate conditional variance $\mathrm{Var}_{x_i}[f(x)]$ in the $i$-th coordinate with all
other coordinates frozen to $x$. -/
def prodCoordVar (i : ι) (f : (∀ j, α j) → ℂ) (x : ∀ j, α j) : ℝ :=
  finVar (fun y : α i ↦ f (Function.update x i y))

/-- Definitional unfolding of `AddCommGroup.prodCoordVar`. -/
lemma prodCoordVar_def (i : ι) (f : (∀ j, α j) → ℂ) (x : ∀ j, α j) :
    prodCoordVar i f x = finVar (fun y : α i ↦ f (Function.update x i y)) := rfl

/-- Coordinate variance is nonnegative. -/
lemma prodCoordVar_nonneg (i : ι) (f : (∀ j, α j) → ℂ) (x : ∀ j, α j) :
    0 ≤ prodCoordVar i f x :=
  finVar_nonneg _

end ProdCoordVar

section ProdCoordInfBasic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- Coordinate influence $\mathrm{Inf}_i(f) = \mathbb{E}_x[\mathrm{Var}_{x_i}[f(x)]]$ on a finite
product space $\prod_{j \in \iota} \alpha_j$. -/
def prodCoordInf (i : ι) (f : (∀ j, α j) → ℂ) : ℝ :=
  𝔼 x : (∀ j, α j), prodCoordVar i f x

/-- Definitional unfolding of `AddCommGroup.prodCoordInf`. -/
lemma prodCoordInf_def (i : ι) (f : (∀ j, α j) → ℂ) :
    prodCoordInf i f = 𝔼 x : (∀ j, α j), prodCoordVar i f x := rfl

/-- Maximum coordinate influence $\max_{i \in \iota} \mathrm{Inf}_i(f)$ ($0$ when $\iota$ is
empty). -/
def maxProdCoordInf (f : (∀ j, α j) → ℂ) : ℝ :=
  if h : (univ : Finset ι).Nonempty then
    univ.sup' h (fun i ↦ prodCoordInf i f)
  else 0

/-- Definitional unfolding of `AddCommGroup.maxProdCoordInf`. -/
lemma maxProdCoordInf_def (f : (∀ j, α j) → ℂ) :
    maxProdCoordInf f =
      if h : (univ : Finset ι).Nonempty then
        univ.sup' h (fun i ↦ prodCoordInf i f)
      else 0 := rfl

/-- Coordinate influence is nonnegative. -/
lemma prodCoordInf_nonneg (i : ι) (f : (∀ j, α j) → ℂ) : 0 ≤ prodCoordInf i f :=
  expect_nonneg fun x _ ↦ prodCoordVar_nonneg i f x

/-- Every coordinate influence is bounded above by `AddCommGroup.maxProdCoordInf`. -/
lemma prodCoordInf_le_maxProdCoordInf (i : ι) (f : (∀ j, α j) → ℂ) :
    prodCoordInf i f ≤ maxProdCoordInf f := by
  have hne : (univ : Finset ι).Nonempty := ⟨i, mem_univ i⟩
  rw [maxProdCoordInf_def]
  simp only [hne, ↓reduceDIte]
  exact le_sup' (fun j ↦ prodCoordInf j f) (mem_univ i)

/-- Maximum coordinate influence is nonnegative. -/
lemma maxProdCoordInf_nonneg (f : (∀ j, α j) → ℂ) : 0 ≤ maxProdCoordInf f := by
  rw [maxProdCoordInf_def]
  split_ifs with hne
  · obtain ⟨i, _⟩ := hne
    exact (prodCoordInf_nonneg i f).trans (le_sup' (fun j ↦ prodCoordInf j f) (mem_univ i))
  · exact le_rfl

/-- Upper-bound characterization of `AddCommGroup.maxProdCoordInf` for $\varepsilon \ge 0$. -/
lemma maxProdCoordInf_le_iff (f : (∀ j, α j) → ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    maxProdCoordInf f ≤ ε ↔ ∀ i : ι, prodCoordInf i f ≤ ε := by
  rw [maxProdCoordInf_def]
  split_ifs with hne
  · rw [sup'_le_iff]
    exact ⟨fun h i ↦ h i (mem_univ i), fun h i _ ↦ h i⟩
  · simp only [not_nonempty_iff_eq_empty, univ_eq_empty_iff] at hne
    exact ⟨fun _ i ↦ hne.elim i, fun _ ↦ hε⟩

/-- Complex conjugation preserves `AddCommGroup.prodCoordInf`. -/
@[simp]
lemma prodCoordInf_conj (i : ι) (f : (∀ j, α j) → ℂ) :
    prodCoordInf i (fun x ↦ starRingEnd ℂ (f x)) = prodCoordInf i f := by
  rw [prodCoordInf_def, prodCoordInf_def]
  exact expect_congr rfl fun x _ ↦ finVar_conj _

/-- Parity conjugation preserves `AddCommGroup.prodCoordInf`. -/
@[simp]
lemma prodCoordInf_parityConj (k : ℕ) (i : ι) (f : (∀ j, α j) → ℂ) :
    prodCoordInf i (fun x ↦ parityConj k (f x)) = prodCoordInf i f := by
  by_cases hk : Even k
  · simp [parityConj_def, hk]
  · simp [parityConj_def, hk, prodCoordInf_conj]

end ProdCoordInfBasic

section ProdCoordInfNonempty

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
  [∀ i, Nonempty (α i)]

/-- Constant functions have coordinate influence $0$. -/
@[simp]
lemma prodCoordInf_const (i : ι) (c : ℂ) :
    prodCoordInf i (fun _ : (∀ j, α j) ↦ c) = 0 := by
  simp_rw [prodCoordInf_def, prodCoordVar_def, finVar_const, expect_const_zero]

private lemma expect_expect_update (i : ι) {M : Type*} [AddCommMonoid M]
    [Module ℚ≥0 M] (φ : (∀ j, α j) → M) :
    (𝔼 x : (∀ j, α j), 𝔼 y : α i, φ (Function.update x i y)) = 𝔼 x : (∀ j, α j), φ x := by
  let split := Equiv.piSplitAt i α
  have hupd : ∀ (p : α i × (∀ j : {j // j ≠ i}, α j)) (y : α i),
      Function.update (split.symm p) i y = split.symm (y, p.2) := by
    intro p y
    apply split.injective
    ext
    · simp [split]
    · rename_i j
      simp [split, j.2]
  rw [← Fintype.expect_equiv split.symm
    (fun p ↦ 𝔼 y : α i, φ (Function.update (split.symm p) i y))
    (fun x ↦ 𝔼 y : α i, φ (Function.update x i y)) (fun _ ↦ rfl)]
  simp_rw [hupd]
  rw [← univ_product_univ, expect_product]
  dsimp only
  rw [expect_const univ_nonempty, expect_comm, ← expect_product', univ_product_univ]
  exact Fintype.expect_equiv split.symm (fun p ↦ φ (split.symm p)) φ fun _ ↦ rfl

/-- Explicit $L^2$ projection formula
$\mathrm{Inf}_i(f) = \mathbb{E}_x\|f(x) - \mathbb{E}_{y \in \alpha_i}
f(\mathrm{update}\,x\,i\,y)\|^2$. -/
theorem prodCoordInf_eq_expect_norm_sub_sq (i : ι) (f : (∀ j, α j) → ℂ) :
    prodCoordInf i f =
      𝔼 x : (∀ j, α j), ‖f x - 𝔼 y : α i, f (Function.update x i y)‖ ^ 2 := by
  let φ : (∀ j, α j) → ℝ := fun w ↦ ‖f w - 𝔼 z : α i, f (Function.update w i z)‖ ^ 2
  have hvar : ∀ x : (∀ j, α j), prodCoordVar i f x = 𝔼 y : α i, φ (Function.update x i y) := by
    intro x
    rw [prodCoordVar_def, finVar_def]
    refine expect_congr rfl fun y _ ↦ ?_
    dsimp [φ]
    simp only [Function.update_idem]
  rw [prodCoordInf_def]
  simp_rw [hvar]
  exact expect_expect_update i φ

/-- **Influence of a product of two bounded complex functions**: if $\|f(x)\| \le 1$ and
$\|g(x)\| \le 1$ for all $x$, then
$$\mathrm{Inf}_i(f g) \le 3\,(\mathrm{Inf}_i(f) + \mathrm{Inf}_i(g)).$$ -/
theorem prodCoordInf_mul_le (i : ι) {f g : (∀ j, α j) → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    prodCoordInf i (fun x ↦ f x * g x) ≤ 3 * (prodCoordInf i f + prodCoordInf i g) := by
  rw [prodCoordInf_def, prodCoordInf_def, prodCoordInf_def, ← expect_add_distrib, mul_expect]
  refine expect_le_expect fun x _ ↦ ?_
  exact finVar_mul_le (fun y ↦ hf (Function.update x i y)) (fun y ↦ hg (Function.update x i y))

/-- **Influence of a $2^d$-fold hypercube product of bounded complex functions**: if
$\|F_\omega(x)\| \le 1$ for all $\omega \in \{0, 1\}^d$ and $x$, then
$$\mathrm{Inf}_i\!\left(\prod_{\omega \in \{0, 1\}^d} F_\omega\right)
  \le 3^d \sum_{\omega \in \{0, 1\}^d} \mathrm{Inf}_i(F_\omega).$$ -/
theorem prodCoordInf_cube_prod_le {d : ℕ} (i : ι) {F : (Fin d → Bool) → (∀ j, α j) → ℂ}
    (hF : ∀ ω x, ‖F ω x‖ ≤ 1) :
    prodCoordInf i (fun x ↦ ∏ ω : Fin d → Bool, F ω x) ≤
      (3 : ℝ) ^ d * ∑ ω : Fin d → Bool, prodCoordInf i (F ω) := by
  induction d with
  | zero =>
    let ω₀ : Fin 0 → Bool := Fin.elim0
    have hfun : (fun x ↦ ∏ ω : Fin 0 → Bool, F ω x) = F ω₀ := by
      ext x
      exact Fintype.prod_eq_single ω₀ fun ω h ↦ absurd (Subsingleton.elim ω ω₀) h
    have hsum : (∑ ω : Fin 0 → Bool, prodCoordInf i (F ω)) = prodCoordInf i (F ω₀) :=
      Fintype.sum_eq_single ω₀ fun ω h ↦ absurd (Subsingleton.elim ω ω₀) h
    rw [hfun, hsum, pow_zero, one_mul]
  | succ d ih =>
    let snocEquiv : ((Fin d → Bool) × Bool) ≃ (Fin (d + 1) → Bool) :=
      ⟨fun p ↦ Fin.snoc p.1 p.2, fun ω ↦ (Fin.init ω, ω (Fin.last d)),
        fun p ↦ by ext <;> simp [Fin.init], Fin.snoc_init_self⟩
    have hprod : ∀ x, (∏ ω : Fin (d + 1) → Bool, F ω x) =
        (∏ ω' : Fin d → Bool, F (Fin.snoc ω' false) x) *
          (∏ ω' : Fin d → Bool, F (Fin.snoc ω' true) x) := by
      intro x
      rw [← Fintype.prod_equiv snocEquiv
        (fun p ↦ F (Fin.snoc p.1 p.2) x) (fun ω ↦ F ω x) (fun _ ↦ rfl),
        Fintype.prod_prod_type, ← prod_mul_distrib]
      exact prod_congr rfl fun _ _ ↦ by rw [Fintype.prod_bool, mul_comm]
    have hsum : (∑ ω : Fin (d + 1) → Bool, prodCoordInf i (F ω)) =
        (∑ ω' : Fin d → Bool, prodCoordInf i (F (Fin.snoc ω' false))) +
          (∑ ω' : Fin d → Bool, prodCoordInf i (F (Fin.snoc ω' true))) := by
      rw [← Fintype.sum_equiv snocEquiv
        (fun p ↦ prodCoordInf i (F (Fin.snoc p.1 p.2)))
        (fun ω ↦ prodCoordInf i (F ω)) (fun _ ↦ rfl),
        Fintype.sum_prod_type, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by rw [Fintype.sum_bool, add_comm]
    have hnorm0 : ∀ x, ‖∏ ω' : Fin d → Bool, F (Fin.snoc ω' false) x‖ ≤ 1 := fun x ↦ by
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun ω' _ ↦ hF _ x
    have hnorm1 : ∀ x, ‖∏ ω' : Fin d → Bool, F (Fin.snoc ω' true) x‖ ≤ 1 := fun x ↦ by
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun ω' _ ↦ hF _ x
    simp_rw [hprod]
    refine (prodCoordInf_mul_le i hnorm0 hnorm1).trans ?_
    have ih0 := ih (F := fun ω' ↦ F (Fin.snoc ω' false)) (fun ω' x ↦ hF _ x)
    have ih1 := ih (F := fun ω' ↦ F (Fin.snoc ω' true)) (fun ω' x ↦ hF _ x)
    rw [hsum, pow_succ]
    linarith

/-- **$k$-fold complex product influence inequality**: for $k \ge 1$ and $F_0, \dots, F_{k-1} :
(\prod_j \alpha_j) \to \mathbb{C}$ satisfying $\|F_r(x)\| \le 1$,
$$\mathrm{Inf}_i\!\left(\prod_{r < k} F_r\right)
  \le 3 \cdot k^{\log_2 3} \sum_{r < k} \mathrm{Inf}_i(F_r).$$ -/
theorem prodCoordInf_fin_prod_le {k : ℕ} (hk : 1 ≤ k) (i : ι)
    {F : Fin k → (∀ j, α j) → ℂ} (hF : ∀ r x, ‖F r x‖ ≤ 1) :
    prodCoordInf i (fun x ↦ ∏ r : Fin k, F r x) ≤
      3 * (k : ℝ) ^ (Real.log 3 / Real.log 2) * ∑ r : Fin k, prodCoordInf i (F r) := by
  classical
  let m := Nat.clog 2 k
  have hm_ge : k ≤ 2 ^ m := Nat.le_pow_clog (by decide) k
  have hcard : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
  let emb : Fin k ↪ (Fin m → Bool) :=
    (Fin.castLEEmb hm_ge).trans
      ((Fintype.equivFinOfCardEq hcard).symm.toEmbedding)
  let G : (Fin m → Bool) → (∀ j, α j) → ℂ := fun ω ↦
    if h : ∃ r : Fin k, emb r = ω then F h.choose else fun _ ↦ 1
  have hG_norm : ∀ ω x, ‖G ω x‖ ≤ 1 := by
    intro ω x
    dsimp [G]
    split_ifs with h
    · exact hF h.choose x
    · simp
  have hprod_eq : ∀ x, (∏ r : Fin k, F r x) = ∏ ω : Fin m → Bool, G ω x := by
    intro x
    rw [← prod_subset (subset_univ (univ.map emb))]
    · rw [prod_map]
      refine prod_congr rfl fun r _ ↦ ?_
      have hex : ∃ r' : Fin k, emb r' = emb r := ⟨r, rfl⟩
      dsimp [G]
      simp only [hex, ↓reduceDIte, emb.injective hex.choose_spec]
    · intro ω _ hnot
      have hne : ¬ ∃ r : Fin k, emb r = ω := by
        rintro ⟨r, rfl⟩
        exact hnot (mem_map.mpr ⟨r, mem_univ r, rfl⟩)
      dsimp [G]
      simp only [hne, ↓reduceDIte]
  have hsum_eq : (∑ ω : Fin m → Bool, prodCoordInf i (G ω)) =
      ∑ r : Fin k, prodCoordInf i (F r) := by
    rw [← sum_subset (subset_univ (univ.map emb))]
    · rw [sum_map]
      refine sum_congr rfl fun r _ ↦ ?_
      have hex : ∃ r' : Fin k, emb r' = emb r := ⟨r, rfl⟩
      have hG_r : G (emb r) = F r := by
        ext x
        dsimp [G]
        simp only [hex, ↓reduceDIte, emb.injective hex.choose_spec]
      rw [hG_r]
    · intro ω _ hnot
      have hne : ¬ ∃ r : Fin k, emb r = ω := by
        rintro ⟨r, rfl⟩
        exact hnot (mem_map.mpr ⟨r, mem_univ r, rfl⟩)
      have hG_one : G ω = fun _ ↦ 1 := by
        ext x
        dsimp [G]
        simp only [hne, ↓reduceDIte]
      rw [hG_one, prodCoordInf_const]
  simp_rw [hprod_eq]
  refine (prodCoordInf_cube_prod_le i hG_norm).trans ?_
  rw [hsum_eq]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun r _ ↦ prodCoordInf_nonneg i (F r))
  rcases eq_or_lt_of_le hk with rfl | hgt
  · have hm0 : m = 0 := by simp [m]
    rw [hm0, pow_zero, Nat.cast_one, Real.one_rpow]
    norm_num
  · have hm_pos : 0 < m := Nat.clog_pos (by decide) hgt
    have hlt_pow : 2 ^ (m - 1) < k := by
      by_contra! hle
      have hc : m ≤ m - 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr hle
      omega
    have h2m_lt : (2 : ℝ) ^ (m : ℝ) ≤ 2 * (k : ℝ) := by
      rw [Real.rpow_natCast]
      have hnat : 2 ^ m ≤ 2 * k := by
        have hm1 : m = (m - 1) + 1 := by omega
        rw [hm1, pow_succ']
        omega
      exact_mod_cast hnat
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog3_pos : 0 ≤ Real.log 3 / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by norm_num)) hlog2_pos.le
    have h3m_eq : (3 : ℝ) ^ m = ((2 : ℝ) ^ (m : ℝ)) ^ (Real.log 3 / Real.log 2) := by
      rw [← Real.rpow_mul (by norm_num),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3)]
      congr 1
      field_simp [hlog2_pos.ne']
    rw [h3m_eq]
    calc ((2 : ℝ) ^ (m : ℝ)) ^ (Real.log 3 / Real.log 2)
      _ ≤ (2 * (k : ℝ)) ^ (Real.log 3 / Real.log 2) :=
          Real.rpow_le_rpow (by positivity) h2m_lt hlog3_pos
      _ = (2 : ℝ) ^ (Real.log 3 / Real.log 2) * (k : ℝ) ^ (Real.log 3 / Real.log 2) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = 3 * (k : ℝ) ^ (Real.log 3 / Real.log 2) := by
          congr 1
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
            mul_div_cancel₀ _ hlog2_pos.ne', Real.exp_log (by norm_num)]

end ProdCoordInfNonempty

end AddCommGroup

/-! ### 3. Translation Invariance and Character Fourier Expansion on Product Abelian Groups -/

namespace AddChar

/-- A character $\chi \in \widehat{\prod_j G_j}$ depends on coordinate $i$ if its restriction to
the $i$-th coordinate subgroup `Pi.single i` is nontrivial. -/
def DependsOnCoord {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ j, AddCommGroup (G j)]
    (i : ι) (χ : AddChar (∀ j, G j) ℂ) : Prop :=
  ∃ y : G i, χ (Pi.single i y) ≠ 1

/-- Definitional unfolding of `AddChar.DependsOnCoord`. -/
lemma dependsOnCoord_def {ι : Type*} [DecidableEq ι] {G : ι → Type*} [∀ j, AddCommGroup (G j)]
    (i : ι) (χ : AddChar (∀ j, G j) ℂ) :
    DependsOnCoord i χ = ∃ y : G i, χ (Pi.single i y) ≠ 1 := rfl

/-- The trivial character $0$ does not depend on any coordinate. -/
@[simp]
lemma not_dependsOnCoord_zero {ι : Type*} [DecidableEq ι] {G : ι → Type*}
    [∀ j, AddCommGroup (G j)] (i : ι) :
    ¬ DependsOnCoord i (0 : AddChar (∀ j, G j) ℂ) := by
  rw [dependsOnCoord_def]
  simp

private lemma map_sum_eq_prod_aux {A : Type*} [AddCommMonoid A] (ψ : AddChar A ℂ)
    {κ : Type*} (s : Finset κ) (g : κ → A) :
    ψ (∑ j ∈ s, g j) = ∏ j ∈ s, ψ (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    rw [sum_insert hks, prod_insert hks, map_add_eq_mul, ih]

/-- Every nontrivial character $\chi \ne 0$ on a finite product $\prod_{j \in \iota} G_j$ depends
on at least one coordinate $i \in \iota$. -/
theorem exists_dependsOnCoord_of_ne_zero {ι : Type*} [Finite ι] [DecidableEq ι] {G : ι → Type*}
    [∀ j, AddCommGroup (G j)] {χ : AddChar (∀ j, G j) ℂ} (hχ : χ ≠ 0) :
    ∃ i : ι, DependsOnCoord i χ := by
  cases nonempty_fintype ι
  by_contra! hall
  apply hχ
  ext x
  have hx : x = ∑ j : ι, Pi.single j (x j) := by
    ext k
    simp [Finset.sum_apply]
  rw [hx, map_sum_eq_prod_aux]
  simp only [AddChar.zero_apply]
  refine prod_eq_one fun j _ ↦ ?_
  have hj := hall j
  rw [dependsOnCoord_def] at hj
  push Not at hj
  exact hj (x j)

end AddChar

namespace AddCommGroup

section ProdAbelianCharAux

private lemma expect_coord_char {ι : Type*} [DecidableEq ι] {G : ι → Type*}
    [∀ j, AddCommGroup (G j)] [∀ j, Fintype (G j)] {i : ι} (χ : AddChar (∀ j, G j) ℂ)
    (x : ∀ j, G j) [Decidable (AddChar.DependsOnCoord i χ)] :
    (𝔼 y : G i, χ (Function.update x i y)) =
      if AddChar.DependsOnCoord i χ then 0 else χ x := by
  classical
  let χ_i : AddChar (G i) ℂ :=
    { toFun := fun y ↦ χ (Pi.single i y)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun y₁ y₂ ↦ by rw [Pi.single_add, AddChar.map_add_eq_mul] }
  have hsplit : ∀ y : G i, Function.update x i y = Function.update x i 0 + Pi.single i y := by
    intro y
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hexp : (𝔼 y : G i, χ (Function.update x i y)) =
      χ (Function.update x i 0) * 𝔼 y : G i, χ_i y := by
    refine (expect_congr rfl fun y _ ↦ ?_).trans (mul_expect _ _ _).symm
    rw [hsplit y, AddChar.map_add_eq_mul]
    rfl
  rw [hexp, AddChar.expect_eq_ite]
  by_cases hdep : AddChar.DependsOnCoord i χ
  · have hne : χ_i ≠ 0 := by
      intro h0
      rw [AddChar.dependsOnCoord_def] at hdep
      rcases hdep with ⟨y, hy⟩
      apply hy
      change χ_i y = 1
      rw [h0]
      simp
    simp only [hdep, hne, ↓reduceIte, mul_zero]
  · have heq0 : χ_i = 0 := by
      ext y
      rw [AddChar.dependsOnCoord_def] at hdep
      push Not at hdep
      simpa [χ_i] using hdep y
    simp only [hdep, heq0, ↓reduceIte, mul_one]
    have hx_eq : χ x = χ (Function.update x i 0) * χ_i (x i) := by
      have hx0 := hsplit (x i)
      rw [Function.update_eq_self] at hx0
      conv_lhs => rw [hx0, AddChar.map_add_eq_mul]
      rfl
    rw [hx_eq, heq0]
    simp

end ProdAbelianCharAux

section ProdAbelianGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → Type*}
  [∀ j, AddCommGroup (G j)] [∀ j, Fintype (G j)]

/-- Translation invariance of `AddCommGroup.prodCoordInf` on $\prod_j G_j$. -/
@[simp]
theorem prodCoordInf_translate (i : ι) (f : (∀ j, G j) → ℂ) (a : ∀ j, G j) :
    prodCoordInf i (fun x ↦ f (x + a)) = prodCoordInf i f := by
  rw [prodCoordInf_def, prodCoordInf_def]
  have hvar : ∀ x : (∀ j, G j),
      prodCoordVar i (fun z ↦ f (z + a)) x = prodCoordVar i f (x + a) := by
    intro x
    rw [prodCoordVar_def, prodCoordVar_def]
    have hupd : ∀ y : G i, Function.update x i y + a = Function.update (x + a) i (y + a i) := by
      intro y
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    simp_rw [hupd]
    exact finVar_comp_equiv (Equiv.addRight (a i))
      (fun y : G i ↦ f (Function.update (x + a) i y))
  simp_rw [hvar]
  exact Fintype.expect_equiv (Equiv.addRight a)
    (fun x ↦ prodCoordVar i f (x + a)) (fun x ↦ prodCoordVar i f x) fun _ ↦ rfl

/-- **Character Fourier formula for coordinate influence**: on a finite abelian product group
$G = \prod_{j \in \iota} G_j$,
$$\mathrm{Inf}_i(f) = \sum_{\chi : \chi_i \ne 0} |\widehat{f}(\chi)|^2.$$ -/
theorem prodCoordInf_eq_sum_charFourierCoeff (i : ι) (f : (∀ j, G j) → ℂ)
    [DecidablePred (AddChar.DependsOnCoord (G := G) i)] :
    prodCoordInf i f =
      ∑ χ ∈ univ.filter (AddChar.DependsOnCoord i), ‖AddChar.charFourierCoeff f χ‖ ^ 2 := by
  classical
  let g : (∀ j, G j) → ℂ := fun x ↦ f x - 𝔼 y : G i, f (Function.update x i y)
  have hg_expand : ∀ x : (∀ j, G j),
      g x = ∑ χ : AddChar (∀ j, G j) ℂ,
        (if AddChar.DependsOnCoord i χ then AddChar.charFourierCoeff f χ else 0) * χ x := by
    intro x
    have hfx := (AddChar.sum_charFourierCoeff_mul_char f x).symm
    have hfy : ∀ y : G i, f (Function.update x i y) =
        ∑ χ : AddChar (∀ j, G j) ℂ, AddChar.charFourierCoeff f χ * χ (Function.update x i y) :=
      fun y ↦ (AddChar.sum_charFourierCoeff_mul_char f (Function.update x i y)).symm
    dsimp [g]
    conv_lhs => rw [hfx]
    simp_rw [hfy, expect_sum_comm, ← mul_expect, expect_coord_char]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun χ _ ↦ ?_
    by_cases h : AddChar.DependsOnCoord i χ <;> simp [h]
  have hg_coeff : ∀ ψ : AddChar (∀ j, G j) ℂ,
      AddChar.charFourierCoeff g ψ =
        if AddChar.DependsOnCoord i ψ then AddChar.charFourierCoeff f ψ else 0 := by
    intro ψ
    rw [AddChar.charFourierCoeff_apply]
    simp_rw [hg_expand, sum_mul, expect_sum_comm, mul_assoc, ← mul_expect]
    have horth : ∀ χ : AddChar (∀ j, G j) ℂ,
        (𝔼 x : (∀ j, G j), χ x * starRingEnd ℂ (ψ x)) = if χ = ψ then 1 else 0 := by
      intro χ
      simpa using AddChar.charFourierCoeff_char χ ψ
    simp_rw [horth, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [prodCoordInf_eq_expect_norm_sub_sq i f]
  change (𝔼 x : (∀ j, G j), ‖g x‖ ^ 2) = _
  rw [AddChar.expect_norm_sq_eq_sum_charFourierCoeff g]
  simp_rw [hg_coeff]
  rw [sum_filter]
  refine sum_congr rfl fun χ _ ↦ ?_
  by_cases h : AddChar.DependsOnCoord i χ <;> simp [h]

/-- If $\chi$ depends on coordinate $i$, then
$|\widehat{f}(\chi)|^2 \le \mathrm{Inf}_i(f)$. -/
theorem norm_charFourierCoeff_sq_le_prodCoordInf {i : ι} (f : (∀ j, G j) → ℂ)
    {χ : AddChar (∀ j, G j) ℂ} (hχ : AddChar.DependsOnCoord i χ) :
    ‖AddChar.charFourierCoeff f χ‖ ^ 2 ≤ prodCoordInf i f := by
  classical
  rw [prodCoordInf_eq_sum_charFourierCoeff i f]
  exact single_le_sum (f := fun ψ ↦ ‖AddChar.charFourierCoeff f ψ‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (mem_filter.mpr ⟨mem_univ χ, hχ⟩)

/-- For every nontrivial character $\chi \ne 0$ on $\prod_{j \in \iota} G_j$,
$|\widehat{f}(\chi)|^2 \le \max_{i \in \iota} \mathrm{Inf}_i(f)$. -/
theorem norm_charFourierCoeff_sq_le_maxProdCoordInf (f : (∀ j, G j) → ℂ)
    {χ : AddChar (∀ j, G j) ℂ} (hχ : χ ≠ 0) :
    ‖AddChar.charFourierCoeff f χ‖ ^ 2 ≤ maxProdCoordInf f := by
  obtain ⟨i, hi⟩ := AddChar.exists_dependsOnCoord_of_ne_zero hχ
  exact (norm_charFourierCoeff_sq_le_prodCoordInf f hi).trans (prodCoordInf_le_maxProdCoordInf i f)

end ProdAbelianGroup

/-! ### 4. $t$-Way Cross-Influence and Structural Reduction Lemmas -/

section CrossInfluence

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- $t$-way cross-influence $t\mathrm{XInf}_i(\mathcal{F})$ of coordinate $i$ across a finite
family $F : J \to (\prod_j \alpha_j) \to \mathbb{C}$: the maximum over all $t$-element subsets
$S \subseteq J$ of $\min_{r \in S} \mathrm{Inf}_i(F_r)$ ($0$ if $t = 0$ or $|J| < t$). -/
def prodCrossInf {J : Type*} [Fintype J] (t : ℕ) (i : ι) (F : J → (∀ j, α j) → ℂ) : ℝ :=
  if ht : 1 ≤ t then
    let subs := (univ : Finset J).powersetCard t
    if hne : subs.Nonempty then
      subs.attach.sup' hne.attach fun S ↦
        S.1.inf' (card_pos.mp (by rw [(mem_powersetCard.mp S.2).2]; exact ht))
          fun r ↦ prodCoordInf i (F r)
    else 0
  else 0

/-- Definitional unfolding of `AddCommGroup.prodCrossInf`. -/
lemma prodCrossInf_def {J : Type*} [Fintype J] (t : ℕ) (i : ι) (F : J → (∀ j, α j) → ℂ) :
    prodCrossInf t i F =
      if ht : 1 ≤ t then
        let subs := (univ : Finset J).powersetCard t
        if hne : subs.Nonempty then
          subs.attach.sup' hne.attach fun S ↦
            S.1.inf' (card_pos.mp (by rw [(mem_powersetCard.mp S.2).2]; exact ht))
              fun r ↦ prodCoordInf i (F r)
        else 0
      else 0 := rfl

/-- $t$-way cross-influence is always nonnegative. -/
lemma prodCrossInf_nonneg {J : Type*} [Fintype J] (t : ℕ) (i : ι) (F : J → (∀ j, α j) → ℂ) :
    0 ≤ prodCrossInf t i F := by
  rw [prodCrossInf_def]
  split_ifs with ht
  · dsimp only
    split_ifs with hne
    · obtain ⟨S, hS⟩ := hne
      refine le_trans ?_ (le_sup' _ (mem_attach _ ⟨S, hS⟩))
      rw [le_inf'_iff]
      intro r _
      exact prodCoordInf_nonneg i (F r)
    · exact le_rfl
  · exact le_rfl

/-- Upper-bound characterization of $t$-way cross-influence: for $t \ge 1$ and $\varepsilon \ge 0$,
$t\mathrm{XInf}_i(F) \le \varepsilon$ iff every $t$-element subset $S \subseteq J$ contains an
index $r \in S$ with $\mathrm{Inf}_i(F_r) \le \varepsilon$. -/
theorem prodCrossInf_le_iff {J : Type*} [Fintype J] {t : ℕ} (ht : 1 ≤ t)
    (i : ι) (F : J → (∀ j, α j) → ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    prodCrossInf t i F ≤ ε ↔
      ∀ S : Finset J, S.card = t → ∃ r ∈ S, prodCoordInf i (F r) ≤ ε := by
  rw [prodCrossInf_def]
  simp only [ht, ↓reduceDIte]
  split_ifs with hne
  · rw [sup'_le_iff]
    constructor
    · intro hall S hScard
      have hSmem : S ∈ (univ : Finset J).powersetCard t :=
        mem_powersetCard.mpr ⟨subset_univ S, hScard⟩
      have hinf := hall ⟨S, hSmem⟩ (mem_attach _ _)
      by_contra! hgt
      have hlt : ε < S.inf' (card_pos.mp (by rw [hScard]; exact ht))
          (fun r ↦ prodCoordInf i (F r)) :=
        (lt_inf'_iff _).mpr fun r hr ↦ hgt r hr
      linarith
    · intro hall S _
      have hScard : S.1.card = t := (mem_powersetCard.mp S.2).2
      obtain ⟨r, hrS, hrle⟩ := hall S.1 hScard
      exact (inf'_le _ hrS).trans hrle
  · constructor
    · intro _ S hScard
      exfalso
      exact hne ⟨S, mem_powersetCard.mpr ⟨subset_univ S, hScard⟩⟩
    · intro _
      exact hε

/-- Lower-bound witness lemma for $t$-way cross-influence: if $S \subseteq J$ has cardinality
$t \ge 1$ and $\delta \le \mathrm{Inf}_i(F_r)$ for all $r \in S$, then
$\delta \le t\mathrm{XInf}_i(F)$. -/
theorem le_prodCrossInf_of_forall_mem {J : Type*} [Fintype J] {t : ℕ} (ht : 1 ≤ t)
    {S : Finset J} (hScard : S.card = t) (i : ι) (F : J → (∀ j, α j) → ℂ) {δ : ℝ}
    (hδ : ∀ r ∈ S, δ ≤ prodCoordInf i (F r)) :
    δ ≤ prodCrossInf t i F := by
  by_contra! hlt
  have hle := (prodCrossInf_le_iff ht i F (prodCrossInf_nonneg t i F)).mp le_rfl S hScard
  rcases hle with ⟨r, hrS, hrle⟩
  linarith [hδ r hrS]

/-- Monotonicity of `AddCommGroup.prodCrossInf` under pointwise coordinate influence bounds. -/
theorem prodCrossInf_mono_of_le {J : Type*} [Fintype J] (t : ℕ) (i : ι)
    {F G : J → (∀ j, α j) → ℂ} (hFG : ∀ r, prodCoordInf i (F r) ≤ prodCoordInf i (G r)) :
    prodCrossInf t i F ≤ prodCrossInf t i G := by
  by_cases ht : 1 ≤ t
  · rw [prodCrossInf_le_iff ht i F (prodCrossInf_nonneg t i G)]
    intro S hScard
    obtain ⟨r, hrS, hrle⟩ :=
      (prodCrossInf_le_iff ht i G (prodCrossInf_nonneg t i G)).mp le_rfl S hScard
    exact ⟨r, hrS, (hFG r).trans hrle⟩
  · rw [prodCrossInf_def, prodCrossInf_def]
    simp [ht]

/-- If every fiber of $\varphi : J_1 \to J_2$ has cardinality at most $2$, then
$4\mathrm{XInf}_i(F \circ \varphi) \le 2\mathrm{XInf}_i(F)$. -/
theorem prodCrossInf_four_comp_le_two {J₁ J₂ : Type*} [Fintype J₁] [Fintype J₂]
    [DecidableEq J₂] (i : ι) (F : J₂ → (∀ j, α j) → ℂ) (φ : J₁ → J₂)
    (hfib : ∀ y : J₂, #{x : J₁ | φ x = y} ≤ 2) :
    prodCrossInf 4 i (fun x ↦ F (φ x)) ≤ prodCrossInf 2 i F := by
  classical
  rw [prodCrossInf_le_iff (by decide) i _ (prodCrossInf_nonneg 2 i F)]
  intro S hScard
  have himg_ge : 2 ≤ (S.image φ).card := by
    by_contra! hlt
    have h4 : 4 ≤ 2 * (S.image φ).card := by
      calc 4 = S.card := hScard.symm
        _ = ∑ y ∈ S.image φ, #{x ∈ S | φ x = y} := card_eq_sum_card_image φ S
        _ ≤ ∑ y ∈ S.image φ, 2 := sum_le_sum fun y _ ↦
            (card_le_card fun x hx ↦
              mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩).trans (hfib y)
        _ = 2 * (S.image φ).card := by simp [mul_comm]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq himg_ge
  obtain ⟨y, hyT, hyle⟩ :=
    (prodCrossInf_le_iff (by decide) i F (prodCrossInf_nonneg 2 i F)).mp le_rfl T hTcard
  obtain ⟨x, hxS, rfl⟩ := mem_image.mp (hTsub hyT)
  exact ⟨x, hxS, hyle⟩

end CrossInfluence

end AddCommGroup

/-! ### 5. Boolean Hypercube Bridge, Sharp Product Bounds, and Low-Degree Influence -/

namespace BooleanFunction

open AddCommGroup

/-- Canonical lift of a real-valued Boolean function $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$
to a complex-valued function on the additive group $\iota \to \mathrm{ZMod}\,2$. -/
def boolToZModComplex {ι : Type*} (f : (ι → Bool) → ℝ) (z : ι → ZMod 2) : ℂ :=
  (f (fun i ↦ decide (z i = 1)) : ℂ)

/-- Definitional unfolding of `BooleanFunction.boolToZModComplex`. -/
lemma boolToZModComplex_def {ι : Type*} (f : (ι → Bool) → ℝ) (z : ι → ZMod 2) :
    boolToZModComplex f z = (f (fun i ↦ decide (z i = 1)) : ℂ) := rfl

/-- Equivalence `(ι → ZMod 2) ≃ (ι → Bool)` given coordinatewise by `z ↦ decide (z = 1)`. -/
def zmodTwoCubeEquivBool {ι : Type*} : (ι → ZMod 2) ≃ (ι → Bool) :=
  Equiv.piCongrRight fun _ ↦
    { toFun := fun z ↦ decide (z = 1)
      invFun := fun b ↦ if b then 1 else 0
      left_inv := fun z ↦ by fin_cases z <;> rfl
      right_inv := fun b ↦ by cases b <;> rfl }

/-- Pointwise norm of `BooleanFunction.boolToZModComplex` equals $|f|$. -/
@[simp, grind =]
lemma norm_boolToZModComplex {ι : Type*} (f : (ι → Bool) → ℝ) (z : ι → ZMod 2) :
    ‖boolToZModComplex f z‖ = |f (zmodTwoCubeEquivBool z)| := by
  rw [boolToZModComplex_def, Complex.norm_real, Real.norm_eq_abs]
  rfl

/-- Uniform expectation of `BooleanFunction.boolToZModComplex` equals `(cubeExpect f : ℂ)`. -/
private lemma univ_boolCube_eq {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (@univ (ι → Bool) instFintypeBoolCube) = (@univ (ι → Bool) Pi.instFintype) := by
  ext x
  exact ⟨fun _ ↦ @mem_univ _ Pi.instFintype x, fun _ ↦ @mem_univ _ instFintypeBoolCube x⟩

/-- Uniform expectation of `BooleanFunction.boolToZModComplex` equals `(cubeExpect f : ℂ)`. -/
theorem expect_boolToZModComplex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) :
    (𝔼 z : (ι → ZMod 2), boolToZModComplex f z) = (cubeExpect f : ℂ) := by
  rw [cubeExpect_eq_expect, univ_boolCube_eq, Complex.ofReal_expect]
  exact Fintype.expect_equiv zmodTwoCubeEquivBool
    (fun z ↦ boolToZModComplex f z) (fun x ↦ (f x : ℂ)) fun _ ↦ rfl

/-- Coordinate influence of `boolToZModComplex f` equals `BooleanFunction.coordInf i f`. -/
@[simp, grind =]
theorem prodCoordInf_boolToZModComplex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (f : (ι → Bool) → ℝ) :
    prodCoordInf i (boolToZModComplex f) = coordInf i f := by
  rw [prodCoordInf_def, coordInf_eq_quarter_cubeExpect_sub_flipCoord_sq, cubeExpect_eq_expect]
  have hpt : ∀ z : (ι → ZMod 2),
      prodCoordVar i (boolToZModComplex f) z =
        (1 / 4 : ℝ) * (f (zmodTwoCubeEquivBool z) -
          f (flipCoord i (zmodTwoCubeEquivBool z))) ^ 2 := by
    intro z
    rw [prodCoordVar_def, finVar_def]
    let a0 : ℝ := f (zmodTwoCubeEquivBool (Function.update z i 0))
    let a1 : ℝ := f (zmodTwoCubeEquivBool (Function.update z i 1))
    have huniv : (univ : Finset (ZMod 2)) = {0, 1} := by decide
    have hc_nat : Fintype.card (ZMod 2) = 2 := by decide
    have hmean : (𝔼 y : ZMod 2, boolToZModComplex f (Function.update z i y)) =
        (((a0 + a1) / 2 : ℝ) : ℂ) := by
      rw [Fintype.expect_eq_sum_div_card, huniv, sum_pair (by decide : (0 : ZMod 2) ≠ 1), hc_nat]
      change ((a0 : ℂ) + (a1 : ℂ)) / (2 : ℕ) = (((a0 + a1) / 2 : ℝ) : ℂ)
      push_cast
      ring
    rw [hmean, Fintype.expect_eq_sum_div_card, huniv,
      sum_pair (by decide : (0 : ZMod 2) ≠ 1), hc_nat, Nat.cast_ofNat]
    have hn0 : ‖boolToZModComplex f (Function.update z i 0) - (((a0 + a1) / 2 : ℝ) : ℂ)‖ =
        |(a0 - a1) / 2| := by
      rw [show boolToZModComplex f (Function.update z i 0) = (a0 : ℂ) from rfl,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      congr 1; ring
    have hn1 : ‖boolToZModComplex f (Function.update z i 1) - (((a0 + a1) / 2 : ℝ) : ℂ)‖ =
        |(a1 - a0) / 2| := by
      rw [show boolToZModComplex f (Function.update z i 1) = (a1 : ℂ) from rfl,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      congr 1; ring
    rw [hn0, hn1, sq_abs, sq_abs]
    have hflip : (f (zmodTwoCubeEquivBool z) -
        f (flipCoord i (zmodTwoCubeEquivBool z))) ^ 2 = (a0 - a1) ^ 2 := by
      have hzi_all : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide
      have hzi : z i = 0 ∨ z i = 1 := hzi_all (z i)
      rcases hzi with h0 | h1
      · have hz0 : Function.update z i 0 = z := by rw [← h0, Function.update_eq_self]
        have hz1 : zmodTwoCubeEquivBool (Function.update z i 1) =
            flipCoord i (zmodTwoCubeEquivBool z) := by
          ext j
          by_cases hj : j = i
          · subst hj; simp [zmodTwoCubeEquivBool, h0]
          · simp [zmodTwoCubeEquivBool, flipCoord_def, hj]
        dsimp [a0, a1]
        rw [hz0, hz1]
      · have hz1 : Function.update z i 1 = z := by rw [← h1, Function.update_eq_self]
        have hz0 : zmodTwoCubeEquivBool (Function.update z i 0) =
            flipCoord i (zmodTwoCubeEquivBool z) := by
          ext j
          by_cases hj : j = i
          · subst hj; simp [zmodTwoCubeEquivBool, h1]
          · simp [zmodTwoCubeEquivBool, flipCoord_def, hj]
        dsimp [a0, a1]
        rw [hz1, hz0]; ring
    rw [hflip]
    ring
  rw [univ_boolCube_eq]
  simp_rw [hpt]
  rw [mul_expect]
  exact Fintype.expect_equiv zmodTwoCubeEquivBool
    (fun z ↦ (1 / 4 : ℝ) * (f (zmodTwoCubeEquivBool z) -
      f (flipCoord i (zmodTwoCubeEquivBool z))) ^ 2)
    (fun x ↦ (1 / 4 : ℝ) * (f x - f (flipCoord i x)) ^ 2) fun _ ↦ rfl

/-- Maximum coordinate influence of `boolToZModComplex f` equals `BooleanFunction.maxCoordInf f`. -/
@[simp, grind =]
theorem maxProdCoordInf_boolToZModComplex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) :
    maxProdCoordInf (boolToZModComplex f) = maxCoordInf f := by
  by_cases h : IsEmpty ι
  · rw [maxCoordInf_of_isEmpty, maxProdCoordInf_def]
    simp
  · have hne_type : Nonempty ι := not_isEmpty_iff.mp h
    have hne : (univ : Finset ι).Nonempty := univ_nonempty
    rw [maxCoordInf_eq_sup', maxProdCoordInf_def]
    simp only [hne, ↓reduceDIte]
    exact sup'_congr hne rfl fun i _ ↦ prodCoordInf_boolToZModComplex i f

/-- **Telescoping hybrid inequality** on $[-1, 1]$: for $a, b : \alpha \to \mathbb{R}$ with
$|a_j| \le 1$ and $|b_j| \le 1$ on $s$,
$$\left|\prod_{j \in s} a_j - \prod_{j \in s} b_j\right| \le \sum_{j \in s} |a_j - b_j|.$$ -/
theorem abs_prod_sub_prod_le_sum_abs {α : Type*} (s : Finset α) {a b : α → ℝ}
    (ha : ∀ j ∈ s, |a j| ≤ 1) (hb : ∀ j ∈ s, |b j| ≤ 1) :
    |(∏ j ∈ s, a j) - (∏ j ∈ s, b j)| ≤ ∑ j ∈ s, |a j - b j| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    rw [prod_insert hks, prod_insert hks, sum_insert hks]
    have hsplit : a k * (∏ j ∈ s, a j) - b k * (∏ j ∈ s, b j) =
        (a k - b k) * (∏ j ∈ s, a j) + b k * ((∏ j ∈ s, a j) - (∏ j ∈ s, b j)) := by ring
    rw [hsplit]
    have hpa : |∏ j ∈ s, a j| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j hj ↦ ha j (mem_insert_of_mem hj)
    have hbk : |b k| ≤ 1 := hb k (mem_insert_self k s)
    calc |(a k - b k) * (∏ j ∈ s, a j) + b k * ((∏ j ∈ s, a j) - (∏ j ∈ s, b j))|
      _ ≤ |(a k - b k) * (∏ j ∈ s, a j)| + |b k * ((∏ j ∈ s, a j) - (∏ j ∈ s, b j))| :=
          abs_add_le _ _
      _ = |a k - b k| * |∏ j ∈ s, a j| + |b k| * |(∏ j ∈ s, a j) - (∏ j ∈ s, b j)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |a k - b k| * 1 + 1 * |(∏ j ∈ s, a j) - (∏ j ∈ s, b j)| :=
          add_le_add (mul_le_mul_of_nonneg_left hpa (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hbk (abs_nonneg _))
      _ ≤ |a k - b k| + ∑ j ∈ s, |a j - b j| := by
          have ih' := ih (fun j hj ↦ ha j (mem_insert_of_mem hj))
            (fun j hj ↦ hb j (mem_insert_of_mem hj))
          linarith

/-- **Squared hybrid inequality** on $[-1, 1]$: for $|a_j| \le 1$ and $|b_j| \le 1$ on $s$,
$$\left(\prod_{j \in s} a_j - \prod_{j \in s} b_j\right)^2
  \le |s| \sum_{j \in s} (a_j - b_j)^2.$$ -/
theorem sq_prod_sub_prod_le_card_mul_sum_sq {α : Type*} (s : Finset α) {a b : α → ℝ}
    (ha : ∀ j ∈ s, |a j| ≤ 1) (hb : ∀ j ∈ s, |b j| ≤ 1) :
    ((∏ j ∈ s, a j) - (∏ j ∈ s, b j)) ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, (a j - b j) ^ 2 := by
  have h1 := abs_prod_sub_prod_le_sum_abs s ha hb
  have hsq : ((∏ j ∈ s, a j) - (∏ j ∈ s, b j)) ^ 2 ≤ (∑ j ∈ s, |a j - b j|) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  refine hsq.trans ?_
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, ((a i - b i) ^ 2 + (a j - b j) ^ 2 -
      2 * |a i - b i| * |a j - b j|) := by
    refine sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ ?_
    have hsq_diff : 0 ≤ (|a i - b i| - |a j - b j|) ^ 2 := sq_nonneg _
    nlinarith [sq_abs (a i - b i), sq_abs (a j - b j)]
  have hexpand : (∑ i ∈ s, ∑ j ∈ s, ((a i - b i) ^ 2 + (a j - b j) ^ 2 -
      2 * |a i - b i| * |a j - b j|)) =
      2 * (s.card : ℝ) * (∑ j ∈ s, (a j - b j) ^ 2) - 2 * (∑ j ∈ s, |a j - b j|) ^ 2 := by
    simp_rw [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_assoc, ← mul_sum]
    simp only [← sum_mul]
    ring
  linarith

/-- **Boolean $\pm 1$ product influence union bound**: if $F_j : (\iota \to \mathrm{Bool}) \to
\{-1, 1\}$ for all $j \in s$, then
$$\mathrm{Inf}_i\!\left(\prod_{j \in s} F_j\right) \le \sum_{j \in s} \mathrm{Inf}_i(F_j).$$ -/
theorem coordInf_prod_le_sum {ι α : Type*} [Fintype ι] (s : Finset α) (i : ι)
    {F : α → (ι → Bool) → ℝ} (hF : ∀ j ∈ s, IsBoolValued (F j)) :
    coordInf i (fun x ↦ ∏ j ∈ s, F j x) ≤ ∑ j ∈ s, coordInf i (F j) := by
  classical
  rw [coordInf_eq_quarter_cubeExpect_sub_flipCoord_sq]
  simp_rw [coordInf_eq_quarter_cubeExpect_sub_flipCoord_sq]
  rw [← mul_sum, ← cubeExpect_sum]
  refine mul_le_mul_of_nonneg_left (cubeExpect_mono fun x ↦ ?_) (by norm_num)
  have ha : ∀ j ∈ s, |F j x| ≤ 1 := fun j hj ↦ by
    rcases hF j hj x with h1 | h1 <;> simp [h1]
  have hb : ∀ j ∈ s, |F j (flipCoord i x)| ≤ 1 := fun j hj ↦ by
    rcases hF j hj (flipCoord i x) with h1 | h1 <;> simp [h1]
  have hprod_bool : IsBoolValued (fun y ↦ ∏ j ∈ s, F j y) := by
    refine isBoolValued_iff_sq_eq_one.mpr fun z ↦ ?_
    rw [← prod_pow]
    exact prod_eq_one fun j hj ↦ (hF j hj).sq_eq_one z
  have hdiff_mem : ∀ g : (ι → Bool) → ℝ, IsBoolValued g →
      (g x - g (flipCoord i x)) ^ 2 = 2 * |g x - g (flipCoord i x)| := by
    intro g hg
    rcases hg x with hx1 | hx1 <;> rcases hg (flipCoord i x) with hy1 | hy1 <;>
      simp [hx1, hy1] <;> norm_num
  rw [hdiff_mem _ hprod_bool]
  calc 2 * |(∏ j ∈ s, F j x) - (∏ j ∈ s, F j (flipCoord i x))|
    _ ≤ 2 * ∑ j ∈ s, |F j x - F j (flipCoord i x)| :=
        mul_le_mul_of_nonneg_left (abs_prod_sub_prod_le_sum_abs s ha hb) (by norm_num)
    _ = ∑ j ∈ s, 2 * |F j x - F j (flipCoord i x)| := mul_sum _ _ _
    _ = ∑ j ∈ s, (F j x - F j (flipCoord i x)) ^ 2 :=
        sum_congr rfl fun j hj ↦ (hdiff_mem (F j) (hF j hj)).symm

/-- **Bounded $[-1, 1]$ product influence inequality**: if $|F_j(x)| \le 1$ for all $j \in s$ and
$x \in \{0, 1\}^\iota$, then
$$\mathrm{Inf}_i\!\left(\prod_{j \in s} F_j\right)
  \le |s| \sum_{j \in s} \mathrm{Inf}_i(F_j).$$ -/
theorem coordInf_prod_le_card_mul_sum {ι α : Type*} [Fintype ι] (s : Finset α) (i : ι)
    {F : α → (ι → Bool) → ℝ} (hF : ∀ j ∈ s, ∀ x, |F j x| ≤ 1) :
    coordInf i (fun x ↦ ∏ j ∈ s, F j x) ≤ (s.card : ℝ) * ∑ j ∈ s, coordInf i (F j) := by
  classical
  calc coordInf i (fun x ↦ ∏ j ∈ s, F j x)
    _ = (1 / 4 : ℝ) *
          cubeExpect (fun x ↦ ((∏ j ∈ s, F j x) - (∏ j ∈ s, F j (flipCoord i x))) ^ 2) :=
        coordInf_eq_quarter_cubeExpect_sub_flipCoord_sq _ _
    _ ≤ (1 / 4 : ℝ) *
          cubeExpect (fun x ↦ (s.card : ℝ) * ∑ j ∈ s, (F j x - F j (flipCoord i x)) ^ 2) :=
        mul_le_mul_of_nonneg_left (cubeExpect_mono fun x ↦
          sq_prod_sub_prod_le_card_mul_sum_sq s (fun j hj ↦ hF j hj x)
            (fun j hj ↦ hF j hj (flipCoord i x))) (by norm_num)
    _ = (s.card : ℝ) * ∑ j ∈ s, coordInf i (F j) := by
        simp_rw [coordInf_eq_quarter_cubeExpect_sub_flipCoord_sq]
        rw [cubeExpect_smul, cubeExpect_sum, ← mul_sum]
        ring

/-! ### 6. Degree-Truncated Boolean Influence and Noise-Operator Tail Bound -/

section LowDegInfluence

variable {ι : Type*} [Fintype ι]

/-- Degree-$\le d$ coordinate influence
$\mathrm{Inf}_i^{\le d}(f) = \sum_{S \subseteq \iota : i \in S,\, |S| \le d} \widehat{f}(S)^2$. -/
def lowDegCoordInf (d : ℕ) (i : ι) (f : (ι → Bool) → ℝ) : ℝ := by
  classical
  exact ∑ S ∈ univ.filter (fun S : Finset ι ↦ i ∈ S ∧ S.card ≤ d), fourierCoeff f S ^ 2

/-- Definitional unfolding of `BooleanFunction.lowDegCoordInf`. -/
lemma lowDegCoordInf_def (d : ℕ) (i : ι) (f : (ι → Bool) → ℝ) :
    lowDegCoordInf d i f = by
      classical
      exact ∑ S ∈ univ.filter (fun S : Finset ι ↦ i ∈ S ∧ S.card ≤ d),
        fourierCoeff f S ^ 2 := rfl

/-- Degree-$\le d$ coordinate influence is nonnegative. -/
lemma lowDegCoordInf_nonneg (d : ℕ) (i : ι) (f : (ι → Bool) → ℝ) :
    0 ≤ lowDegCoordInf d i f := by
  classical
  exact sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Degree-$\le d$ coordinate influence is at most the full coordinate influence. -/
theorem lowDegCoordInf_le_coordInf (d : ℕ) (i : ι) (f : (ι → Bool) → ℝ) :
    lowDegCoordInf d i f ≤ coordInf i f := by
  classical
  rw [lowDegCoordInf_def, coordInf_eq_sum_fourierCoeff_sq]
  exact sum_le_sum_of_subset_of_nonneg
    (fun S hS ↦ mem_filter.mpr ⟨mem_univ S, (mem_filter.mp hS).2.1⟩)
    (fun _ _ _ ↦ sq_nonneg _)

/-- Monotonicity of `BooleanFunction.lowDegCoordInf` in the degree cutoff $d$. -/
theorem lowDegCoordInf_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (i : ι) (f : (ι → Bool) → ℝ) :
    lowDegCoordInf d₁ i f ≤ lowDegCoordInf d₂ i f := by
  classical
  rw [lowDegCoordInf_def, lowDegCoordInf_def]
  exact sum_le_sum_of_subset_of_nonneg
    (fun S hS ↦ by
      rcases (mem_filter.mp hS).2 with ⟨hi, hcard⟩
      exact mem_filter.mpr ⟨mem_univ S, hi, hcard.trans hd⟩)
    (fun _ _ _ ↦ sq_nonneg _)

/-- **Total degree-$\le d$ influence bound**:
$\sum_{i \in \iota} \mathrm{Inf}_i^{\le d}(f) \le d \sum_{S \subseteq \iota} \widehat{f}(S)^2$. -/
theorem sum_lowDegCoordInf_le_mul_sum_fourierCoeff_sq (d : ℕ) (f : (ι → Bool) → ℝ) :
    (∑ i : ι, lowDegCoordInf d i f) ≤ (d : ℝ) * ∑ S : Finset ι, fourierCoeff f S ^ 2 := by
  classical
  simp_rw [lowDegCoordInf_def, sum_filter]
  rw [sum_comm]
  have hinner : ∀ S : Finset ι,
      (∑ i : ι, if i ∈ S ∧ S.card ≤ d then fourierCoeff f S ^ 2 else 0) =
        if S.card ≤ d then (S.card : ℝ) * fourierCoeff f S ^ 2 else 0 := by
    intro S
    by_cases hd : S.card ≤ d
    · simp only [hd, and_true, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
        nsmul_eq_mul, ↓reduceIte]
    · simp [hd]
  simp_rw [hinner]
  rw [mul_sum]
  refine sum_le_sum fun S _ ↦ ?_
  split_ifs with hd
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (sq_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg d) (sq_nonneg _)

/-- For any bounded function $f : (\iota \to \mathrm{Bool}) \to [-1, 1]$,
$\sum_{i \in \iota} \mathrm{Inf}_i^{\le d}(f) \le d$. -/
theorem sum_lowDegCoordInf_le (d : ℕ) {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    (∑ i : ι, lowDegCoordInf d i f) ≤ d := by
  have hparseval : (∑ S : Finset ι, fourierCoeff f S ^ 2) ≤ 1 := by
    rw [← parseval f]
    have hsq : ∀ x, f x ^ 2 ≤ 1 := fun x ↦ by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hf x)
    exact (cubeExpect_mono hsq).trans (by simp)
  calc (∑ i : ι, lowDegCoordInf d i f)
    _ ≤ (d : ℝ) * ∑ S : Finset ι, fourierCoeff f S ^ 2 :=
        sum_lowDegCoordInf_le_mul_sum_fourierCoeff_sq d f
    _ ≤ (d : ℝ) * 1 := mul_le_mul_of_nonneg_left hparseval (Nat.cast_nonneg d)
    _ = d := mul_one _

/-- **Markov bound on high low-degree-influence coordinates**: if $|f(x)| \le 1$ and $\tau > 0$,
at most $d / \tau$ coordinates satisfy $\mathrm{Inf}_i^{\le d}(f) \ge \tau$. -/
theorem card_filter_lowDegCoordInf_ge_le (d : ℕ) {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) [DecidablePred (fun i : ι ↦ τ ≤ lowDegCoordInf d i f)] :
    ((univ.filter (fun i : ι ↦ τ ≤ lowDegCoordInf d i f)).card : ℝ) ≤ (d : ℝ) / τ := by
  rw [le_div_iff₀ hτ]
  calc ((univ.filter (fun i : ι ↦ τ ≤ lowDegCoordInf d i f)).card : ℝ) * τ
    _ = ∑ _i ∈ univ.filter (fun i : ι ↦ τ ≤ lowDegCoordInf d i f), τ := by
        simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ univ.filter (fun i : ι ↦ τ ≤ lowDegCoordInf d i f), lowDegCoordInf d i f :=
        sum_le_sum fun i hi ↦ (mem_filter.mp hi).2
    _ ≤ ∑ i : ι, lowDegCoordInf d i f :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ lowDegCoordInf_nonneg d _ f)
    _ ≤ d := sum_lowDegCoordInf_le d hf

/-- **Beckner noise-operator influence tail bound**: for any $|f(x)| \le 1$, correlation
$\rho \in [-1, 1]$, and degree cutoff $d$,
$$\mathrm{Inf}_i(T_\rho f) \le \rho^{2(d + 1)} + \mathrm{Inf}_i^{\le d}(f).$$ -/
theorem coordInf_noiseOp_le_pow_add_lowDegCoordInf (d : ℕ) (i : ι) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    {f : (ι → Bool) → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    coordInf i (noiseOp ρ f) ≤ ρ ^ (2 * (d + 1)) + lowDegCoordInf d i f := by
  classical
  have hsq_le : ρ ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hρ
  have hparseval : (∑ S : Finset ι, fourierCoeff f S ^ 2) ≤ 1 := by
    rw [← parseval f]
    have hsq : ∀ x, f x ^ 2 ≤ 1 := fun x ↦ by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hf x)
    exact (cubeExpect_mono hsq).trans (by simp)
  rw [coordInf_eq_sum_fourierCoeff_sq, lowDegCoordInf_def]
  simp_rw [fourierCoeff_noiseOp]
  rw [← sum_filter_add_sum_filter_not (univ.filter (fun S : Finset ι ↦ i ∈ S))
    (fun S : Finset ι ↦ S.card ≤ d)]
  rw [add_comm]
  refine add_le_add ?_ ?_
  · have hset : (univ.filter (fun S : Finset ι ↦ i ∈ S)).filter (fun S ↦ ¬ S.card ≤ d) =
        univ.filter (fun S : Finset ι ↦ i ∈ S ∧ d + 1 ≤ S.card) := by
      ext S
      simp only [mem_filter, mem_univ, true_and, and_congr_right_iff]
      intro _
      omega
    rw [hset]
    calc (∑ S ∈ univ.filter (fun S : Finset ι ↦ i ∈ S ∧ d + 1 ≤ S.card),
            (ρ ^ S.card * fourierCoeff f S) ^ 2)
      _ ≤ ∑ S ∈ univ.filter (fun S : Finset ι ↦ i ∈ S ∧ d + 1 ≤ S.card),
            ρ ^ (2 * (d + 1)) * fourierCoeff f S ^ 2 := by
          refine sum_le_sum fun S hS ↦ ?_
          have hcard : d + 1 ≤ S.card := (mem_filter.mp hS).2.2
          rw [mul_pow, ← pow_mul', pow_mul, pow_mul ρ 2 (d + 1)]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact pow_le_pow_of_le_one (sq_nonneg ρ) hsq_le hcard
      _ = ρ ^ (2 * (d + 1)) *
            ∑ S ∈ univ.filter (fun S : Finset ι ↦ i ∈ S ∧ d + 1 ≤ S.card),
              fourierCoeff f S ^ 2 := (mul_sum _ _ _).symm
      _ ≤ ρ ^ (2 * (d + 1)) * ∑ S : Finset ι, fourierCoeff f S ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by rw [pow_mul]; exact pow_nonneg (sq_nonneg ρ) _)
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
      _ ≤ ρ ^ (2 * (d + 1)) * 1 :=
          mul_le_mul_of_nonneg_left hparseval (by rw [pow_mul]; exact pow_nonneg (sq_nonneg ρ) _)
      _ = ρ ^ (2 * (d + 1)) := mul_one _
  · have hset : (univ.filter (fun S : Finset ι ↦ i ∈ S)).filter (fun S ↦ S.card ≤ d) =
        univ.filter (fun S : Finset ι ↦ i ∈ S ∧ S.card ≤ d) := by
      ext S
      simp
    rw [hset]
    refine sum_le_sum fun S _ ↦ ?_
    rw [mul_pow]
    have hpow : (ρ ^ S.card) ^ 2 ≤ 1 := by
      rw [← pow_mul', pow_mul]
      exact pow_le_one₀ (sq_nonneg ρ) hsq_le
    calc (ρ ^ S.card) ^ 2 * fourierCoeff f S ^ 2
      _ ≤ 1 * fourierCoeff f S ^ 2 := mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      _ = fourierCoeff f S ^ 2 := one_mul _

/-- Pairwise degree-$\le d$ cross-influence $\mathrm{XInf}_i^{\le d}(F) =
\max_{a \ne b} \min\{\mathrm{Inf}_i^{\le d}(F_a), \mathrm{Inf}_i^{\le d}(F_b)\}$ across a
finite family $F : J \to (\iota \to \mathrm{Bool}) \to \mathbb{R}$. -/
def lowDegCrossInf {J : Type*} [Fintype J] (d : ℕ) (i : ι)
    (F : J → (ι → Bool) → ℝ) : ℝ :=
  let subs := (univ : Finset J).powersetCard 2
  if hne : subs.Nonempty then
    subs.attach.sup' hne.attach fun S ↦
      S.1.inf' (card_pos.mp (by rw [(mem_powersetCard.mp S.2).2]; decide))
        fun r ↦ lowDegCoordInf d i (F r)
  else 0

/-- Definitional unfolding of `BooleanFunction.lowDegCrossInf`. -/
lemma lowDegCrossInf_def {J : Type*} [Fintype J] (d : ℕ) (i : ι)
    (F : J → (ι → Bool) → ℝ) :
    lowDegCrossInf d i F =
      let subs := (univ : Finset J).powersetCard 2
      if hne : subs.Nonempty then
        subs.attach.sup' hne.attach fun S ↦
          S.1.inf' (card_pos.mp (by rw [(mem_powersetCard.mp S.2).2]; decide))
            fun r ↦ lowDegCoordInf d i (F r)
      else 0 := rfl

/-- Degree-$\le d$ cross-influence is nonnegative. -/
lemma lowDegCrossInf_nonneg {J : Type*} [Fintype J] (d : ℕ) (i : ι)
    (F : J → (ι → Bool) → ℝ) : 0 ≤ lowDegCrossInf d i F := by
  rw [lowDegCrossInf_def]
  dsimp only
  split_ifs with hne
  · obtain ⟨S, hS⟩ := hne
    refine le_trans ?_ (le_sup' _ (mem_attach _ ⟨S, hS⟩))
    rw [le_inf'_iff]
    intro r _
    exact lowDegCoordInf_nonneg d i (F r)
  · exact le_rfl

/-- Witness bound for `BooleanFunction.lowDegCrossInf`: for $\tau > 0$,
$\tau \le \mathrm{XInf}_i^{\le d}(F)$ iff there exist $a \ne b$ in $J$ with
$\tau \le \mathrm{Inf}_i^{\le d}(F_a)$ and $\tau \le \mathrm{Inf}_i^{\le d}(F_b)$. -/
theorem le_lowDegCrossInf_iff {J : Type*} [Fintype J] (d : ℕ) (i : ι)
    (F : J → (ι → Bool) → ℝ) {τ : ℝ} (hτ : 0 < τ) :
    τ ≤ lowDegCrossInf d i F ↔
      ∃ a b : J, a ≠ b ∧ τ ≤ lowDegCoordInf d i (F a) ∧ τ ≤ lowDegCoordInf d i (F b) := by
  classical
  rw [lowDegCrossInf_def]
  dsimp only
  split_ifs with hne
  · constructor
    · intro hle
      by_contra! hall
      have hlt : ((univ : Finset J).powersetCard 2).attach.sup' hne.attach
          (fun S ↦ S.1.inf' (card_pos.mp (by rw [(mem_powersetCard.mp S.2).2]; decide))
            fun r ↦ lowDegCoordInf d i (F r)) < τ := by
        rw [sup'_lt_iff]
        intro S _
        have hcard : S.1.card = 2 := (mem_powersetCard.mp S.2).2
        rw [card_eq_two] at hcard
        rcases hcard with ⟨a, b, hab, hSab⟩
        rw [inf'_lt_iff]
        by_cases ha : τ ≤ lowDegCoordInf d i (F a)
        · refine ⟨b, ?_, hall a b hab ha⟩
          rw [hSab]; exact mem_insert_of_mem (mem_singleton_self b)
        · refine ⟨a, ?_, lt_of_not_ge ha⟩
          rw [hSab]; exact mem_insert_self a {b}
      linarith
    · rintro ⟨a, b, hab, ha, hb⟩
      have hS : ({a, b} : Finset J) ∈ (univ : Finset J).powersetCard 2 :=
        mem_powersetCard.mpr ⟨subset_univ _, card_pair hab⟩
      refine le_trans ?_ (le_sup' _ (mem_attach _ ⟨{a, b}, hS⟩))
      rw [le_inf'_iff]
      intro r hr
      rcases mem_insert.mp hr with rfl | hrb
      · exact ha
      · rw [mem_singleton.mp hrb]; exact hb
  · constructor
    · intro hle; linarith
    · rintro ⟨a, b, hab, -, -⟩
      exfalso
      exact hne ⟨{a, b}, mem_powersetCard.mpr ⟨subset_univ _, card_pair hab⟩⟩

/-- **Noise-operator pairwise cross-influence tail bound**: for any family $F : J \to
(\iota \to \mathrm{Bool}) \to [-1, 1]$ and correlation $\rho \in [-1, 1]$,
$$2\mathrm{XInf}_i(\{\mathrm{boolToZModComplex}(T_\rho F_r)\}_{r \in J})
  \le \rho^{2(d + 1)} + \mathrm{XInf}_i^{\le d}(F).$$ -/
theorem prodCrossInf_two_noiseOp_le_pow_add_lowDegCrossInf [DecidableEq ι] {J : Type*} [Fintype J]
    (d : ℕ) (i : ι) {ρ : ℝ} (hρ : |ρ| ≤ 1) {F : J → (ι → Bool) → ℝ}
    (hF : ∀ r x, |F r x| ≤ 1) :
    prodCrossInf 2 i (fun r ↦ boolToZModComplex (noiseOp ρ (F r))) ≤
      ρ ^ (2 * (d + 1)) + lowDegCrossInf d i F := by
  classical
  have hrhs_nn : 0 ≤ ρ ^ (2 * (d + 1)) + lowDegCrossInf d i F :=
    add_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg ρ) _) (lowDegCrossInf_nonneg d i F)
  rw [prodCrossInf_le_iff (by decide) i _ hrhs_nn]
  intro S hScard
  have hS2 := hScard
  rw [card_eq_two] at hS2
  rcases hS2 with ⟨a, b, hab, rfl⟩
  have hmem : ({a, b} : Finset J) ∈ (univ : Finset J).powersetCard 2 :=
    mem_powersetCard.mpr ⟨subset_univ _, hScard⟩
  have hne : ((univ : Finset J).powersetCard 2).Nonempty := ⟨{a, b}, hmem⟩
  have hmin_le : min (lowDegCoordInf d i (F a)) (lowDegCoordInf d i (F b)) ≤
      lowDegCrossInf d i F := by
    rw [lowDegCrossInf_def]
    dsimp only
    simp only [hne, ↓reduceDIte]
    refine le_trans ?_ (le_sup' _ (mem_attach _ ⟨{a, b}, hmem⟩))
    rw [le_inf'_iff]
    intro r hr
    rcases mem_insert.mp hr with rfl | hrb
    · exact min_le_left _ _
    · rw [mem_singleton.mp hrb]; exact min_le_right _ _
  rcases min_cases (lowDegCoordInf d i (F a)) (lowDegCoordInf d i (F b)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · refine ⟨a, mem_insert_self a {b}, ?_⟩
    rw [prodCoordInf_boolToZModComplex]
    exact (coordInf_noiseOp_le_pow_add_lowDegCoordInf d i hρ (hF a)).trans (by linarith)
  · refine ⟨b, mem_insert_of_mem (mem_singleton_self b), ?_⟩
    rw [prodCoordInf_boolToZModComplex]
    exact (coordInf_noiseOp_le_pow_add_lowDegCoordInf d i hρ (hF b)).trans (by linarith)

end LowDegInfluence

end BooleanFunction
