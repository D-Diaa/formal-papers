module

public import PaperLib.Probability.Copula.Checkerboard

import Mathlib.Topology.Order.ProjIcc

/-!
# Bivariate Quasi-Copulas, Fréchet–Hoeffding Bounds, Symmetries, and Checkerboard Constructions

This module develops bivariate quasi-copulas on `unitInterval × unitInterval` (`[0, 1]²`), the
concordance partial order and Fréchet–Hoeffding bounds, coordinate transposition and survival
symmetries, clamped `ℝ × ℝ` extensions, convex mixtures, embeddings of bivariate copulas, the
prefix-sum checkerboard quasi-copula criterion, and explicit non-copula and axiom-independence
witnesses (`diamond3`).

## Main declarations

* `PaperLib.ProbabilityTheory.IsQuasiCopula`, `PaperLib.ProbabilityTheory.isQuasiCopula_iff`,
  `PaperLib.ProbabilityTheory.QuasiCopula`: bivariate quasi-copula predicate and bundled
  structure.
* `PaperLib.ProbabilityTheory.QuasiCopula.frechetLower_le`,
  `PaperLib.ProbabilityTheory.QuasiCopula.le_frechetUpper`,
  `PaperLib.ProbabilityTheory.QuasiCopula.instBoundedOrder`: Fréchet–Hoeffding bounds and
  bounded poset.
* `PaperLib.ProbabilityTheory.QuasiCopula.abs_sub_le`,
  `PaperLib.ProbabilityTheory.QuasiCopula.continuous_uncurry`,
  `PaperLib.ProbabilityTheory.QuasiCopula.cdf`: `ℓ¹` `1`-Lipschitz regularity, continuity, and
  `ℝ × ℝ` extension.
* `PaperLib.ProbabilityTheory.QuasiCopula.swap`,
  `PaperLib.ProbabilityTheory.QuasiCopula.survival`,
  `PaperLib.ProbabilityTheory.QuasiCopula.mix`: coordinate transposition, survival duality, and
  convex mixtures.
* `PaperLib.ProbabilityTheory.Copula.toQuasiCopula`,
  `PaperLib.ProbabilityTheory.Copula.toQuasiCopula_le_toQuasiCopula_iff`,
  `PaperLib.ProbabilityTheory.IsCopula.isQuasiCopula`: canonical order-embedding of bivariate
  copulas as bivariate quasi-copulas.
* `PaperLib.ProbabilityTheory.IsQuasiCheckerboardMatrix`,
  `PaperLib.ProbabilityTheory.QuasiCopula.checkerboardOfMatrix`,
  `PaperLib.ProbabilityTheory.QuasiCopula.rectVol_checkerboardOfMatrix_grid`: prefix-sum
  criterion for checkerboard quasi-copulas with signed weights.
* `PaperLib.ProbabilityTheory.QuasiCopula.diamond3`,
  `PaperLib.ProbabilityTheory.QuasiCopula.not_isCopula_diamond3`: `3 × 3` diamond checkerboard
  quasi-copula that is not a copula, together with axiom-independence counterexamples.

## References

* R. B. Nelsen, *An Introduction to Copulas*, Springer (1999), DOI: `10.1007/978-1-4757-3076-0`.
* C. Alsina, R. B. Nelsen, and B. Schweizer, *On the characterization of a class of binary
  operations on distribution functions*, Statistics & Probability Letters **17** (1993), no. 2,
  85–89, DOI: `10.1016/0167-7152(93)90001-y`.
* C. Genest, J. J. Quesada-Molina, J. A. Rodríguez-Lallena, and C. Sempi, *A Characterization of
  Quasi-copulas*, Journal of Multivariate Analysis **69** (1999), no. 2, 193–205,
  DOI: `10.1006/jmva.1998.1809`.
* J. J. Quesada-Molina and C. Sempi, *Discrete quasi-copulas*, Insurance: Mathematics and
  Economics **37** (2005), no. 1, 27–41, DOI: `10.1016/j.insmatheco.2005.01.007`.
* I. Aguiló, J. Suñer, and J. Torrens, *Matrix representation of discrete quasi-copulas*, Fuzzy
  Sets and Systems **159** (2007), no. 13, 1658–1672, DOI: `10.1016/j.fss.2007.10.004`.
-/

public section

noncomputable section

open Function Matrix ProbabilityTheory Set

namespace PaperLib.ProbabilityTheory

/-! ### 1. Bivariate Quasi-Copulas, Symmetries, and Fréchet–Hoeffding Bounds -/

/-- Predicate asserting that `Q : unitInterval → unitInterval → ℝ` is a bivariate quasi-copula:
grounded at `0` in each coordinate, having uniform margins at `1` in each coordinate, nondecreasing
in each coordinate, and `1`-Lipschitz in the `ℓ¹` metric on `unitInterval × unitInterval`. -/
def IsQuasiCopula (Q : unitInterval → unitInterval → ℝ) : Prop :=
  (∀ u, Q u 0 = 0) ∧ (∀ v, Q 0 v = 0) ∧ (∀ u, Q u 1 = u) ∧ (∀ v, Q 1 v = v) ∧
    (∀ v, Monotone fun u ↦ Q u v) ∧ (∀ u, Monotone fun v ↦ Q u v) ∧
    (∀ u₁ u₂ v₁ v₂, |Q u₂ v₂ - Q u₁ v₁| ≤ |(u₂ : ℝ) - u₁| + |(v₂ : ℝ) - v₁|)

/-- Characterization of `PaperLib.ProbabilityTheory.IsQuasiCopula`. -/
@[grind =] theorem isQuasiCopula_iff {Q : unitInterval → unitInterval → ℝ} :
    IsQuasiCopula Q ↔
      (∀ u, Q u 0 = 0) ∧ (∀ v, Q 0 v = 0) ∧ (∀ u, Q u 1 = u) ∧ (∀ v, Q 1 v = v) ∧
      (∀ v, Monotone fun u ↦ Q u v) ∧ (∀ u, Monotone fun v ↦ Q u v) ∧
      (∀ u₁ u₂ v₁ v₂, |Q u₂ v₂ - Q u₁ v₁| ≤ |(u₂ : ℝ) - u₁| + |(v₂ : ℝ) - v₁|) :=
  Iff.rfl

/-- A bundled **bivariate quasi-copula** on `unitInterval × unitInterval`, i.e., a grounded,
coordinatewise nondecreasing, `ℓ¹` `1`-Lipschitz function with uniform one-dimensional margins. -/
structure QuasiCopula where
  /-- The underlying two-variable function `unitInterval → unitInterval → ℝ`. -/
  toFun : unitInterval → unitInterval → ℝ
  /-- Groundedness along `v = 0`. -/
  zero_right' : ∀ u, toFun u 0 = 0
  /-- Groundedness along `u = 0`. -/
  zero_left' : ∀ v, toFun 0 v = 0
  /-- Uniform first marginal along `v = 1`. -/
  one_right' : ∀ u, toFun u 1 = u
  /-- Uniform second marginal along `u = 1`. -/
  one_left' : ∀ v, toFun 1 v = v
  /-- Coordinatewise nondecreasing in the first argument. -/
  mono_left' : ∀ v, Monotone fun u ↦ toFun u v
  /-- Coordinatewise nondecreasing in the second argument. -/
  mono_right' : ∀ u, Monotone fun v ↦ toFun u v
  /-- Joint `1`-Lipschitz bound in the `ℓ¹` metric on `[0, 1]²`. -/
  abs_sub_le' : ∀ u₁ u₂ v₁ v₂, |toFun u₂ v₂ - toFun u₁ v₁| ≤ |(u₂ : ℝ) - u₁| + |(v₂ : ℝ) - v₁|

namespace QuasiCopula

/-- Underlying function projection of a bundled quasi-copula for coercion. -/
@[coe] def coeFn (Q : QuasiCopula) : unitInterval → unitInterval → ℝ := Q.toFun

/-- Definitional unfolding of `QuasiCopula.coeFn`. -/
theorem coeFn_def (Q : QuasiCopula) : Q.coeFn = Q.toFun := (rfl)

/-- Coercion of a bundled quasi-copula to `unitInterval → unitInterval → ℝ`. -/
instance instCoeFun : CoeFun QuasiCopula (fun _ ↦ unitInterval → unitInterval → ℝ) :=
  ⟨QuasiCopula.coeFn⟩

/-- The underlying function field `Q.toFun` agrees with the function coercion of `Q`. -/
@[simp, grind =] theorem toFun_eq_coe (Q : QuasiCopula) : Q.toFun = Q := (rfl)

/-- Two bivariate quasi-copulas are equal iff they agree pointwise on `unitInterval`. -/
@[ext] theorem ext {Q₁ Q₂ : QuasiCopula} (h : ∀ u v, Q₁ u v = Q₂ u v) : Q₁ = Q₂ := by
  cases Q₁; cases Q₂; congr; ext u v; exact h u v

/-- Every bundled `QuasiCopula` satisfies `IsQuasiCopula`. -/
theorem isQuasiCopula (Q : QuasiCopula) : IsQuasiCopula Q :=
  ⟨Q.zero_right', Q.zero_left', Q.one_right', Q.one_left',
   Q.mono_left', Q.mono_right', Q.abs_sub_le'⟩

/-- Construct a bundled `QuasiCopula` from a function satisfying `IsQuasiCopula`. -/
def ofIsQuasiCopula (Q : unitInterval → unitInterval → ℝ) (hQ : IsQuasiCopula Q) : QuasiCopula :=
  ⟨Q, hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2.1, hQ.2.2.2.2.2.1, hQ.2.2.2.2.2.2⟩

/-- Pointwise evaluation of `QuasiCopula.ofIsQuasiCopula`. -/
@[simp, grind =] theorem ofIsQuasiCopula_apply (Q : unitInterval → unitInterval → ℝ)
    (hQ : IsQuasiCopula Q) (u v : unitInterval) : ofIsQuasiCopula Q hQ u v = Q u v := (rfl)

/-- Groundedness along the lower boundary `v = 0`. -/
@[simp, grind =] theorem zero_right (Q : QuasiCopula) (u : unitInterval) : Q u 0 = 0 :=
  Q.zero_right' u

/-- Groundedness along the left boundary `u = 0`. -/
@[simp, grind =] theorem zero_left (Q : QuasiCopula) (v : unitInterval) : Q 0 v = 0 :=
  Q.zero_left' v

/-- Uniform first marginal along the upper boundary `v = 1`. -/
@[simp, grind =] theorem one_right (Q : QuasiCopula) (u : unitInterval) : Q u 1 = u :=
  Q.one_right' u

/-- Uniform second marginal along the right boundary `u = 1`. -/
@[simp, grind =] theorem one_left (Q : QuasiCopula) (v : unitInterval) : Q 1 v = v :=
  Q.one_left' v

/-- Value of any bivariate quasi-copula at `(1, 1)`. -/
@[grind =] theorem one_one (Q : QuasiCopula) : Q 1 1 = 1 := by simp

/-- Monotonicity of a bivariate quasi-copula in its first coordinate. -/
theorem mono_left (Q : QuasiCopula) {u₁ u₂ : unitInterval} (hu : u₁ ≤ u₂) (v : unitInterval) :
    Q u₁ v ≤ Q u₂ v := Q.mono_left' v hu

/-- Monotonicity of a bivariate quasi-copula in its second coordinate. -/
theorem mono_right (Q : QuasiCopula) (u : unitInterval) {v₁ v₂ : unitInterval} (hv : v₁ ≤ v₂) :
    Q u v₁ ≤ Q u v₂ := Q.mono_right' u hv

/-- Joint coordinatewise monotonicity of a bivariate quasi-copula. -/
theorem mono (Q : QuasiCopula) {u₁ u₂ v₁ v₂ : unitInterval} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    Q u₁ v₁ ≤ Q u₂ v₂ := (Q.mono_left hu v₁).trans (Q.mono_right u₂ hv)

/-- Joint `1`-Lipschitz bound `|Q(u₂, v₂) - Q(u₁, v₁)| ≤ |u₂ - u₁| + |v₂ - v₁|`. -/
theorem abs_sub_le (Q : QuasiCopula) (u₁ u₂ v₁ v₂ : unitInterval) :
    |Q u₂ v₂ - Q u₁ v₁| ≤ |(u₂ : ℝ) - u₁| + |(v₂ : ℝ) - v₁| := Q.abs_sub_le' u₁ u₂ v₁ v₂

/-- First-coordinate `1`-Lipschitz bound `|Q(u₂, v) - Q(u₁, v)| ≤ |u₂ - u₁|`. -/
theorem abs_sub_left (Q : QuasiCopula) (u₁ u₂ v : unitInterval) :
    |Q u₂ v - Q u₁ v| ≤ |(u₂ : ℝ) - u₁| := by
  simpa using Q.abs_sub_le u₁ u₂ v v

/-- Second-coordinate `1`-Lipschitz bound `|Q(u, v₂) - Q(u, v₁)| ≤ |v₂ - v₁|`. -/
theorem abs_sub_right (Q : QuasiCopula) (u v₁ v₂ : unitInterval) :
    |Q u v₂ - Q u v₁| ≤ |(v₂ : ℝ) - v₁| := by
  simpa using Q.abs_sub_le u u v₁ v₂

/-- Every bivariate quasi-copula is jointly continuous on `unitInterval × unitInterval`. -/
theorem continuous_uncurry (Q : QuasiCopula) : Continuous (Function.uncurry Q) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  refine ⟨ε / 2, half_pos hε, fun q hq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hq
  have h1 : dist (q.1 : ℝ) (p.1 : ℝ) < ε / 2 := hq.1
  have h2 : dist (q.2 : ℝ) (p.2 : ℝ) < ε / 2 := hq.2
  rw [Real.dist_eq] at h1 h2 ⊢
  exact (Q.abs_sub_le p.1 q.1 p.2 q.2).trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))

/-- Nonnegativity of every bivariate quasi-copula. -/
theorem nonneg (Q : QuasiCopula) (u v : unitInterval) : 0 ≤ Q u v := by
  simpa using Q.mono_left (unitInterval.nonneg' (t := u)) v

/-- Upper bound `Q(u, v) ≤ u`. -/
theorem le_left (Q : QuasiCopula) (u v : unitInterval) : Q u v ≤ u := by
  simpa using Q.mono_right u (unitInterval.le_one' (t := v))

/-- Upper bound `Q(u, v) ≤ v`. -/
theorem le_right (Q : QuasiCopula) (u v : unitInterval) : Q u v ≤ v := by
  simpa using Q.mono_left (unitInterval.le_one' (t := u)) v

/-- Upper bound `Q(u, v) ≤ 1`. -/
theorem le_one (Q : QuasiCopula) (u v : unitInterval) : Q u v ≤ 1 :=
  (Q.le_left u v).trans (unitInterval.le_one u)

/-- Every value of a bivariate quasi-copula lies in `[0, 1]`. -/
theorem mem_Icc (Q : QuasiCopula) (u v : unitInterval) : Q u v ∈ Set.Icc 0 1 :=
  ⟨Q.nonneg u v, Q.le_one u v⟩

/-- **Fréchet–Hoeffding lower bound for quasi-copulas**: `max(u + v - 1, 0) ≤ Q(u, v)`. -/
theorem frechetLower_le (Q : QuasiCopula) (u v : unitInterval) :
    max ((u : ℝ) + v - 1) 0 ≤ Q u v := by
  refine max_le ?_ (Q.nonneg u v)
  have h := Q.abs_sub_le u 1 v 1
  rw [one_one, Icc.coe_one, abs_of_nonneg (unitInterval.one_sub_nonneg u),
    abs_of_nonneg (unitInterval.one_sub_nonneg v)] at h
  have hle := (le_abs_self (1 - Q u v)).trans h
  linarith

/-- **Fréchet–Hoeffding upper bound for quasi-copulas**: `Q(u, v) ≤ min(u, v)`. -/
theorem le_frechetUpper (Q : QuasiCopula) (u v : unitInterval) : Q u v ≤ min (u : ℝ) v :=
  le_min (Q.le_left u v) (Q.le_right u v)

/-- Planar `Q`-volume `Q(u₂, v₂) - Q(u₂, v₁) - Q(u₁, v₂) + Q(u₁, v₁)` of `[u₁, u₂] × [v₁, v₂]`. -/
def rectVol (Q : QuasiCopula) (u₁ u₂ v₁ v₂ : unitInterval) : ℝ :=
  Q u₂ v₂ - Q u₂ v₁ - Q u₁ v₂ + Q u₁ v₁

/-- Definitional unfolding of `QuasiCopula.rectVol`. -/
theorem rectVol_def (Q : QuasiCopula) (u₁ u₂ v₁ v₂ : unitInterval) :
    Q.rectVol u₁ u₂ v₁ v₂ = Q u₂ v₂ - Q u₂ v₁ - Q u₁ v₂ + Q u₁ v₁ := (rfl)

/-- The **concordance partial order** on bivariate quasi-copulas. -/
instance instPartialOrder : PartialOrder QuasiCopula where
  le Q₁ Q₂ := ∀ u v, Q₁ u v ≤ Q₂ u v
  le_refl Q u v := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ u v := (h₁₂ u v).trans (h₂₃ u v)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun u v ↦ le_antisymm (h₁₂ u v) (h₂₁ u v)

/-- Pointwise characterization of the concordance order on `QuasiCopula`. -/
@[grind =] theorem le_def {Q₁ Q₂ : QuasiCopula} : Q₁ ≤ Q₂ ↔ ∀ u v, Q₁ u v ≤ Q₂ u v :=
  Iff.rfl

/-- Convex mixture `(1 - t) Q₁ + t Q₂` of two bivariate quasi-copulas for `t ∈ unitInterval`. -/
def mix (t : unitInterval) (Q₁ Q₂ : QuasiCopula) : QuasiCopula where
  toFun u v := (1 - (t : ℝ)) * Q₁ u v + (t : ℝ) * Q₂ u v
  zero_right' u := by simp
  zero_left' v := by simp
  one_right' u := by simp; ring
  one_left' v := by simp; ring
  mono_left' v u₁ u₂ hu := add_le_add
    (mul_le_mul_of_nonneg_left (Q₁.mono_left hu v) (unitInterval.one_sub_nonneg t))
    (mul_le_mul_of_nonneg_left (Q₂.mono_left hu v) (unitInterval.nonneg t))
  mono_right' u v₁ v₂ hv := add_le_add
    (mul_le_mul_of_nonneg_left (Q₁.mono_right u hv) (unitInterval.one_sub_nonneg t))
    (mul_le_mul_of_nonneg_left (Q₂.mono_right u hv) (unitInterval.nonneg t))
  abs_sub_le' u₁ u₂ v₁ v₂ := by
    have h1 : (1 - (t : ℝ)) * Q₁ u₂ v₂ + (t : ℝ) * Q₂ u₂ v₂ -
          ((1 - (t : ℝ)) * Q₁ u₁ v₁ + (t : ℝ) * Q₂ u₁ v₁) =
        (1 - (t : ℝ)) * (Q₁ u₂ v₂ - Q₁ u₁ v₁) + (t : ℝ) * (Q₂ u₂ v₂ - Q₂ u₁ v₁) := by ring
    rw [h1]
    calc |(1 - (t : ℝ)) * (Q₁ u₂ v₂ - Q₁ u₁ v₁) + (t : ℝ) * (Q₂ u₂ v₂ - Q₂ u₁ v₁)|
        ≤ |(1 - (t : ℝ)) * (Q₁ u₂ v₂ - Q₁ u₁ v₁)| + |(t : ℝ) * (Q₂ u₂ v₂ - Q₂ u₁ v₁)| :=
          abs_add_le _ _
      _ = (1 - (t : ℝ)) * |Q₁ u₂ v₂ - Q₁ u₁ v₁| + (t : ℝ) * |Q₂ u₂ v₂ - Q₂ u₁ v₁| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (unitInterval.one_sub_nonneg t),
            abs_of_nonneg (unitInterval.nonneg t)]
      _ ≤ (1 - (t : ℝ)) * (|(u₂ : ℝ) - u₁| + |(v₂ : ℝ) - v₁|) +
            (t : ℝ) * (|(u₂ : ℝ) - u₁| + |(v₂ : ℝ) - v₁|) := add_le_add
          (mul_le_mul_of_nonneg_left (Q₁.abs_sub_le u₁ u₂ v₁ v₂) (unitInterval.one_sub_nonneg t))
          (mul_le_mul_of_nonneg_left (Q₂.abs_sub_le u₁ u₂ v₁ v₂) (unitInterval.nonneg t))
      _ = |(u₂ : ℝ) - u₁| + |(v₂ : ℝ) - v₁| := by ring

/-- Pointwise evaluation of `QuasiCopula.mix`. -/
@[simp, grind =] theorem mix_apply (t : unitInterval) (Q₁ Q₂ : QuasiCopula) (u v : unitInterval) :
    mix t Q₁ Q₂ u v = (1 - (t : ℝ)) * Q₁ u v + (t : ℝ) * Q₂ u v := (rfl)

/-- The **coordinate transpose** `Q^⊤(u, v) = Q(v, u)` of a bivariate quasi-copula. -/
def swap (Q : QuasiCopula) : QuasiCopula where
  toFun u v := Q v u
  zero_right' u := Q.zero_left u
  zero_left' v := Q.zero_right v
  one_right' u := Q.one_left u
  one_left' v := Q.one_right v
  mono_left' v _ _ hu := Q.mono_right v hu
  mono_right' u _ _ hv := Q.mono_left hv u
  abs_sub_le' u₁ u₂ v₁ v₂ := by
    rw [add_comm |(u₂ : ℝ) - u₁|]; exact Q.abs_sub_le v₁ v₂ u₁ u₂

/-- Pointwise evaluation of `QuasiCopula.swap`. -/
@[simp, grind =] theorem swap_apply (Q : QuasiCopula) (u v : unitInterval) : Q.swap u v = Q v u :=
  (rfl)

/-- Coordinate transposition of bivariate quasi-copulas is an involution. -/
@[simp] theorem swap_swap (Q : QuasiCopula) : Q.swap.swap = Q := ext fun _ _ ↦ rfl

/-- Coordinate transposition `Q ↦ Q.swap` as an involutive order automorphism
(`QuasiCopula ≃o QuasiCopula`). -/
def swapOrderIso : QuasiCopula ≃o QuasiCopula where
  toFun := swap
  invFun := swap
  left_inv := swap_swap
  right_inv := swap_swap
  map_rel_iff' := by
    simp only [Equiv.coe_fn_mk, le_def, swap_apply]
    exact ⟨fun h u v ↦ h v u, fun h u v ↦ h v u⟩

/-- Evaluation of `QuasiCopula.swapOrderIso` agrees with `QuasiCopula.swap`. -/
@[simp] theorem swapOrderIso_apply (Q : QuasiCopula) : swapOrderIso Q = Q.swap := (rfl)

/-- `QuasiCopula.swapOrderIso` is self-inverse. -/
@[simp] theorem swapOrderIso_symm : swapOrderIso.symm = swapOrderIso := by ext : 1; rfl

/-- The **survival quasi-copula** `Q̂(u, v) = u + v - 1 + Q(1 - u, 1 - v)`. -/
def survival (Q : QuasiCopula) : QuasiCopula where
  toFun u v := (u : ℝ) + v - 1 + Q (unitInterval.symm u) (unitInterval.symm v)
  zero_right' u := by simp [unitInterval.coe_symm_eq]
  zero_left' v := by simp [unitInterval.coe_symm_eq]
  one_right' u := by simp
  one_left' v := by simp
  mono_left' v u₁ u₂ hu := by
    have h := Q.abs_sub_left (unitInterval.symm u₂) (unitInterval.symm u₁) (unitInterval.symm v)
    have hle : Q (unitInterval.symm u₁) (unitInterval.symm v) -
        Q (unitInterval.symm u₂) (unitInterval.symm v) ≤ (u₂ : ℝ) - u₁ := by
      have h' : (0 : ℝ) ≤ (u₂ : ℝ) - u₁ := sub_nonneg.mpr hu
      rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq] at h
      have habs : |1 - (u₁ : ℝ) - (1 - (u₂ : ℝ))| = (u₂ : ℝ) - u₁ := by
        rw [show (1 - (u₁ : ℝ)) - (1 - (u₂ : ℝ)) = (u₂ : ℝ) - u₁ by ring, abs_of_nonneg h']
      exact (le_abs_self _).trans (h.trans_eq habs)
    linarith
  mono_right' u v₁ v₂ hv := by
    have h := Q.abs_sub_right (unitInterval.symm u) (unitInterval.symm v₂) (unitInterval.symm v₁)
    have hle : Q (unitInterval.symm u) (unitInterval.symm v₁) -
        Q (unitInterval.symm u) (unitInterval.symm v₂) ≤ (v₂ : ℝ) - v₁ := by
      have h' : (0 : ℝ) ≤ (v₂ : ℝ) - v₁ := sub_nonneg.mpr hv
      rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq] at h
      have habs : |1 - (v₁ : ℝ) - (1 - (v₂ : ℝ))| = (v₂ : ℝ) - v₁ := by
        rw [show (1 - (v₁ : ℝ)) - (1 - (v₂ : ℝ)) = (v₂ : ℝ) - v₁ by ring, abs_of_nonneg h']
      exact (le_abs_self _).trans (h.trans_eq habs)
    linarith
  abs_sub_le' u₁ u₂ v₁ v₂ := by
    have hs1 : |Q (unitInterval.symm u₂) (unitInterval.symm v₂) -
        Q (unitInterval.symm u₁) (unitInterval.symm v₁)| ≤
        |(u₂ : ℝ) - u₁| + |(v₂ : ℝ) - v₁| := by
      have h := Q.abs_sub_le (unitInterval.symm u₁) (unitInterval.symm u₂)
        (unitInterval.symm v₁) (unitInterval.symm v₂)
      simpa only [unitInterval.coe_symm_eq, show (1 - (u₂ : ℝ)) - (1 - u₁) = -((u₂ : ℝ) - u₁)
        by ring, show (1 - (v₂ : ℝ)) - (1 - v₁) = -((v₂ : ℝ) - v₁) by ring, abs_neg] using h
    have hdiff : ((u₂ : ℝ) + v₂ - 1 + Q (unitInterval.symm u₂) (unitInterval.symm v₂)) -
        ((u₁ : ℝ) + v₁ - 1 + Q (unitInterval.symm u₁) (unitInterval.symm v₁)) =
        ((u₂ : ℝ) - u₁) + ((v₂ : ℝ) - v₁) +
          (Q (unitInterval.symm u₂) (unitInterval.symm v₂) -
            Q (unitInterval.symm u₁) (unitInterval.symm v₁)) := by ring
    rcases le_total u₁ u₂ with hu | hu <;> rcases le_total v₁ v₂ with hv | hv
    · have hu' : 0 ≤ (u₂ : ℝ) - u₁ := sub_nonneg.mpr hu
      have hv' : 0 ≤ (v₂ : ℝ) - v₁ := sub_nonneg.mpr hv
      have hq : Q (unitInterval.symm u₂) (unitInterval.symm v₂) ≤
          Q (unitInterval.symm u₁) (unitInterval.symm v₁) :=
        Q.mono (unitInterval.symm_le_symm.mpr hu) (unitInterval.symm_le_symm.mpr hv)
      have hq_sub : -((u₂ : ℝ) - u₁ + ((v₂ : ℝ) - v₁)) ≤
          Q (unitInterval.symm u₂) (unitInterval.symm v₂) -
            Q (unitInterval.symm u₁) (unitInterval.symm v₁) := by
        rw [abs_of_nonneg hu', abs_of_nonneg hv'] at hs1; linarith [(abs_le.mp hs1).1]
      rw [hdiff, abs_of_nonneg (by linarith), abs_of_nonneg hu', abs_of_nonneg hv']
      linarith
    · have hu' : 0 ≤ (u₂ : ℝ) - u₁ := sub_nonneg.mpr hu
      have hv' : 0 ≤ (v₁ : ℝ) - v₂ := sub_nonneg.mpr hv
      have hs : Q (unitInterval.symm u₁) (unitInterval.symm v₁) -
          Q (unitInterval.symm u₂) (unitInterval.symm v₁) ≤ (u₂ : ℝ) - u₁ := by
        have h := Q.abs_sub_left (unitInterval.symm u₂) (unitInterval.symm u₁)
          (unitInterval.symm v₁)
        rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq,
          show (1 - (u₁ : ℝ)) - (1 - u₂) = (u₂ : ℝ) - u₁ by ring, abs_of_nonneg hu'] at h
        exact (le_abs_self _).trans h
      have hmono_v : Q (unitInterval.symm u₂) (unitInterval.symm v₁) ≤
          Q (unitInterval.symm u₂) (unitInterval.symm v₂) :=
        Q.mono_right _ (unitInterval.symm_le_symm.mpr hv)
      have hlow : -((u₂ : ℝ) - u₁) ≤ Q (unitInterval.symm u₂) (unitInterval.symm v₂) -
          Q (unitInterval.symm u₁) (unitInterval.symm v₁) := by linarith
      have hupp : Q (unitInterval.symm u₂) (unitInterval.symm v₂) -
          Q (unitInterval.symm u₁) (unitInterval.symm v₁) ≤ (v₁ : ℝ) - v₂ := by
        have h1 := Q.mono_left (unitInterval.symm_le_symm.mpr hu) (unitInterval.symm v₂)
        have h2 := Q.abs_sub_right (unitInterval.symm u₁) (unitInterval.symm v₁)
          (unitInterval.symm v₂)
        rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq,
          show (1 - (v₂ : ℝ)) - (1 - v₁) = (v₁ : ℝ) - v₂ by ring, abs_of_nonneg hv'] at h2
        linarith [(le_abs_self _).trans h2]
      rw [hdiff, abs_of_nonneg hu', abs_sub_comm (v₂ : ℝ), abs_of_nonneg hv']
      exact abs_le.mpr ⟨by linarith [hlow], by linarith [hupp]⟩
    · have hu' : 0 ≤ (u₁ : ℝ) - u₂ := sub_nonneg.mpr hu
      have hv' : 0 ≤ (v₂ : ℝ) - v₁ := sub_nonneg.mpr hv
      have hs : Q (unitInterval.symm u₁) (unitInterval.symm v₁) -
          Q (unitInterval.symm u₁) (unitInterval.symm v₂) ≤ (v₂ : ℝ) - v₁ := by
        have h := Q.abs_sub_right (unitInterval.symm u₁) (unitInterval.symm v₂)
          (unitInterval.symm v₁)
        rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq,
          show (1 - (v₁ : ℝ)) - (1 - v₂) = (v₂ : ℝ) - v₁ by ring, abs_of_nonneg hv'] at h
        exact (le_abs_self _).trans h
      have hmono_u : Q (unitInterval.symm u₁) (unitInterval.symm v₂) ≤
          Q (unitInterval.symm u₂) (unitInterval.symm v₂) :=
        Q.mono_left (unitInterval.symm_le_symm.mpr hu) _
      have hlow : -((v₂ : ℝ) - v₁) ≤ Q (unitInterval.symm u₂) (unitInterval.symm v₂) -
          Q (unitInterval.symm u₁) (unitInterval.symm v₁) := by linarith
      have hupp : Q (unitInterval.symm u₂) (unitInterval.symm v₂) -
          Q (unitInterval.symm u₁) (unitInterval.symm v₁) ≤ (u₁ : ℝ) - u₂ := by
        have h1 := Q.mono_right (unitInterval.symm u₂) (unitInterval.symm_le_symm.mpr hv)
        have h2 := Q.abs_sub_left (unitInterval.symm u₁) (unitInterval.symm u₂)
          (unitInterval.symm v₁)
        rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq,
          show (1 - (u₂ : ℝ)) - (1 - u₁) = (u₁ : ℝ) - u₂ by ring, abs_of_nonneg hu'] at h2
        linarith [(le_abs_self _).trans h2]
      rw [hdiff, abs_sub_comm (u₂ : ℝ), abs_of_nonneg hu', abs_of_nonneg hv']
      exact abs_le.mpr ⟨by linarith [hlow], by linarith [hupp]⟩
    · have hu' : 0 ≤ (u₁ : ℝ) - u₂ := sub_nonneg.mpr hu
      have hv' : 0 ≤ (v₁ : ℝ) - v₂ := sub_nonneg.mpr hv
      have hq : Q (unitInterval.symm u₁) (unitInterval.symm v₁) ≤
          Q (unitInterval.symm u₂) (unitInterval.symm v₂) :=
        Q.mono (unitInterval.symm_le_symm.mpr hu) (unitInterval.symm_le_symm.mpr hv)
      have hq_sub : Q (unitInterval.symm u₂) (unitInterval.symm v₂) -
          Q (unitInterval.symm u₁) (unitInterval.symm v₁) ≤ (u₁ : ℝ) - u₂ + ((v₁ : ℝ) - v₂) := by
        rw [abs_sub_comm (u₂ : ℝ), abs_of_nonneg hu', abs_sub_comm (v₂ : ℝ),
          abs_of_nonneg hv'] at hs1
        exact (le_abs_self _).trans hs1
      rw [hdiff, abs_sub_comm (u₂ : ℝ), abs_of_nonneg hu', abs_sub_comm (v₂ : ℝ),
        abs_of_nonneg hv', abs_of_nonpos (by linarith)]
      linarith

/-- Pointwise evaluation of `QuasiCopula.survival`. -/
@[simp, grind =] theorem survival_apply (Q : QuasiCopula) (u v : unitInterval) :
    Q.survival u v = (u : ℝ) + v - 1 + Q (unitInterval.symm u) (unitInterval.symm v) := (rfl)

/-- Survival duality on bivariate quasi-copulas is an involution. -/
@[simp] theorem survival_survival (Q : QuasiCopula) : Q.survival.survival = Q := by
  ext u v; simp only [survival_apply, unitInterval.coe_symm_eq, unitInterval.symm_symm]; ring

/-- Transpose and survival duality commute on bivariate quasi-copulas. -/
theorem swap_survival (Q : QuasiCopula) : Q.survival.swap = Q.swap.survival := by
  ext u v; simp [survival_apply]; ring

/-- Clamped extension of a bivariate quasi-copula `Q` to `ℝ × ℝ` via
`Set.projIcc 0 1 zero_le_one`. -/
def cdf (Q : QuasiCopula) (x y : ℝ) : ℝ :=
  Q (Set.projIcc 0 1 zero_le_one x) (Set.projIcc 0 1 zero_le_one y)

/-- Definitional unfolding of `QuasiCopula.cdf`. -/
theorem cdf_def (Q : QuasiCopula) (x y : ℝ) :
    Q.cdf x y = Q (Set.projIcc 0 1 zero_le_one x) (Set.projIcc 0 1 zero_le_one y) := (rfl)

/-- On coerced points of `unitInterval`, `Q.cdf` agrees with `Q`. -/
@[simp, grind =] theorem cdf_coe (Q : QuasiCopula) (u v : unitInterval) : Q.cdf u v = Q u v := by
  rw [cdf_def, Set.projIcc_val, Set.projIcc_val]

/-- On `Set.Icc 0 1 ×ˢ Set.Icc 0 1`, `Q.cdf` agrees with `Q`. -/
theorem cdf_of_mem_Icc (Q : QuasiCopula) {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    Q.cdf x y = Q ⟨x, hx⟩ ⟨y, hy⟩ := by
  rw [cdf_def, Set.projIcc_of_mem zero_le_one hx, Set.projIcc_of_mem zero_le_one hy]

/-- The clamped extension `Q.cdf` is `1`-Lipschitz in the `ℓ¹` metric on `ℝ × ℝ`. -/
theorem abs_sub_cdf_le (Q : QuasiCopula) (x₁ x₂ y₁ y₂ : ℝ) :
    |Q.cdf x₂ y₂ - Q.cdf x₁ y₁| ≤ |x₂ - x₁| + |y₂ - y₁| := by
  rw [cdf_def, cdf_def]
  exact (Q.abs_sub_le _ _ _ _).trans (add_le_add (Set.abs_projIcc_sub_projIcc zero_le_one)
    (Set.abs_projIcc_sub_projIcc zero_le_one))

/-- The clamped extension `Q.cdf` is jointly continuous on `ℝ × ℝ`. -/
theorem continuous_uncurry_cdf (Q : QuasiCopula) : Continuous (Function.uncurry Q.cdf) := by
  have hcomp : Function.uncurry Q.cdf = Function.uncurry Q ∘
      Prod.map (Set.projIcc 0 1 zero_le_one) (Set.projIcc 0 1 zero_le_one) := by
    ext ⟨x, y⟩; exact Q.cdf_def x y
  rw [hcomp]
  exact Q.continuous_uncurry.comp (continuous_projIcc.prodMap continuous_projIcc)

end QuasiCopula

/-! ### 2. Canonical Embedding of Bivariate Copulas as Quasi-Copulas -/

/-- Every bivariate copula function satisfies `IsQuasiCopula`. -/
theorem IsCopula.isQuasiCopula {C : unitInterval → unitInterval → ℝ} (hC : IsCopula C) :
    IsQuasiCopula C := by
  let C' := Copula.ofIsCopula C hC
  have hcoe (u v : unitInterval) : C' u v = C u v := Copula.ofIsCopula_apply C hC u v
  refine ⟨fun u ↦ hcoe u 0 ▸ C'.zero_right u, fun v ↦ hcoe 0 v ▸ C'.zero_left v,
    fun u ↦ hcoe u 1 ▸ C'.one_right u, fun v ↦ hcoe 1 v ▸ C'.one_left v,
    fun v _ _ hu ↦ ?_, fun u _ _ hv ↦ ?_, fun u₁ u₂ v₁ v₂ ↦ ?_⟩
  · simpa only [hcoe] using C'.mono_left hu v
  · simpa only [hcoe] using C'.mono_right u hv
  · simpa only [hcoe] using C'.abs_sub_le u₁ u₂ v₁ v₂

/-- Canonical embedding of a bundled `Copula` as a `QuasiCopula`. -/
def Copula.toQuasiCopula (C : Copula) : QuasiCopula where
  toFun := C
  zero_right' := C.zero_right
  zero_left' := C.zero_left
  one_right' := C.one_right
  one_left' := C.one_left
  mono_left' v _ _ hu := C.mono_left hu v
  mono_right' u _ _ hv := C.mono_right u hv
  abs_sub_le' := C.abs_sub_le

/-- Definitional unfolding of `Copula.toQuasiCopula`. -/
theorem Copula.toQuasiCopula_def (C : Copula) :
    Copula.toQuasiCopula C = ⟨C, C.zero_right, C.zero_left, C.one_right, C.one_left,
      fun v _ _ hu ↦ C.mono_left hu v, fun u _ _ hv ↦ C.mono_right u hv, C.abs_sub_le⟩ :=
  (rfl)

/-- Pointwise evaluation of `Copula.toQuasiCopula`. -/
@[simp, grind =] theorem Copula.toQuasiCopula_apply (C : Copula) (u v : unitInterval) :
    Copula.toQuasiCopula C u v = C u v := (rfl)

/-- The canonical embedding `Copula.toQuasiCopula` is injective. -/
theorem Copula.toQuasiCopula_injective : Function.Injective Copula.toQuasiCopula :=
  fun _ _ h ↦ Copula.ext fun u v ↦ congrArg (fun Q : QuasiCopula ↦ Q u v) h

/-- The canonical embedding `Copula.toQuasiCopula` preserves and reflects the concordance
partial order. -/
@[simp] theorem Copula.toQuasiCopula_le_toQuasiCopula_iff {C₁ C₂ : Copula} :
    Copula.toQuasiCopula C₁ ≤ Copula.toQuasiCopula C₂ ↔ C₁ ≤ C₂ :=
  Iff.rfl

/-- Coercion from `Copula` to `QuasiCopula`. -/
instance instCoeCopulaQuasiCopula : Coe Copula QuasiCopula := ⟨Copula.toQuasiCopula⟩

namespace QuasiCopula

/-- Bivariate quasi-copulas form a `BoundedOrder` under concordance with
`⊥ = Copula.toQuasiCopula Copula.frechetLower` and
`⊤ = Copula.toQuasiCopula Copula.frechetUpper`. -/
instance instBoundedOrder : BoundedOrder QuasiCopula where
  top := Copula.toQuasiCopula Copula.frechetUpper
  le_top Q u v := by simpa only [Copula.toQuasiCopula_apply, Copula.frechetUpper_apply]
    using Q.le_frechetUpper u v
  bot := Copula.toQuasiCopula Copula.frechetLower
  bot_le Q u v := by simpa only [Copula.toQuasiCopula_apply, Copula.frechetLower_apply]
    using Q.frechetLower_le u v

/-- The bottom element of the concordance order on `QuasiCopula` is
`Copula.toQuasiCopula Copula.frechetLower`. -/
@[simp] theorem bot_eq_frechetLower :
    (⊥ : QuasiCopula) = Copula.toQuasiCopula Copula.frechetLower := (rfl)

/-- The top element of the concordance order on `QuasiCopula` is
`Copula.toQuasiCopula Copula.frechetUpper`. -/
@[simp] theorem top_eq_frechetUpper :
    (⊤ : QuasiCopula) = Copula.toQuasiCopula Copula.frechetUpper := (rfl)

/-- Nontriviality of `QuasiCopula` (`⊥ ≠ Copula.toQuasiCopula Copula.indep`). -/
instance instNontrivial : Nontrivial QuasiCopula :=
  ⟨⟨⊥, Copula.toQuasiCopula Copula.indep, fun h ↦ Copula.frechetLower_lt_indep.ne
    (Copula.toQuasiCopula_injective h)⟩⟩

/-- Transposition commutes with `Copula.toQuasiCopula`. -/
@[simp] theorem swap_toQuasiCopula (C : Copula) :
    (Copula.toQuasiCopula C).swap = Copula.toQuasiCopula C.swap := by
  ext u v; simp [Copula.swap_apply]

/-- Survival duality commutes with `Copula.toQuasiCopula`. -/
@[simp] theorem survival_toQuasiCopula (C : Copula) :
    (Copula.toQuasiCopula C).survival = Copula.toQuasiCopula C.survival := by
  ext u v; simp [Copula.survival_apply]

/-- Convex mixtures commute with `Copula.toQuasiCopula`. -/
@[simp] theorem mix_toQuasiCopula (t : unitInterval) (C₁ C₂ : Copula) :
    mix t (Copula.toQuasiCopula C₁) (Copula.toQuasiCopula C₂) =
      Copula.toQuasiCopula (Copula.mix t C₁ C₂) := by
  ext u v; simp [Copula.mix_apply]

/-- Clamped `ℝ × ℝ` extensions commute with `Copula.toQuasiCopula`. -/
@[simp] theorem cdf_toQuasiCopula (C : Copula) (x y : ℝ) :
    (Copula.toQuasiCopula C).cdf x y = C.cdf x y := by
  simp [cdf_def, Copula.cdf_def]

end QuasiCopula

/-! ### 3. Checkerboard Quasi-Copulas with Signed Weights -/

section CheckerboardQuasiCopula

/-- Predicate characterizing an `m × m` real matrix `A` (`m ≥ 1`) whose piecewise bilinear
checkerboard extension `checkerboardFun A` is a bivariate quasi-copula: row and column sums equal
`(m : ℝ)⁻¹`, and every row and column prefix sum lies in `[0, (m : ℝ)⁻¹]`. -/
def IsQuasiCheckerboardMatrix {m : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  let _ : Fin m := 0
  (∀ i, ∑ j, A i j = (m : ℝ)⁻¹) ∧
  (∀ j, ∑ i, A i j = (m : ℝ)⁻¹) ∧
  (∀ i (q : Fin (m + 1)),
    (∑ j : Fin m, if (j : ℕ) < (q : ℕ) then A i j else 0) ∈ Set.Icc 0 (m : ℝ)⁻¹) ∧
  (∀ j (p : Fin (m + 1)),
    (∑ i : Fin m, if (i : ℕ) < (p : ℕ) then A i j else 0) ∈ Set.Icc 0 (m : ℝ)⁻¹)

/-- Characterization of `PaperLib.ProbabilityTheory.IsQuasiCheckerboardMatrix`. -/
@[grind =]
theorem isQuasiCheckerboardMatrix_iff {m : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin m) ℝ} :
    IsQuasiCheckerboardMatrix A ↔
      (∀ i, ∑ j, A i j = (m : ℝ)⁻¹) ∧
      (∀ j, ∑ i, A i j = (m : ℝ)⁻¹) ∧
      (∀ i (q : Fin (m + 1)),
        (∑ j : Fin m, if (j : ℕ) < (q : ℕ) then A i j else 0) ∈ Set.Icc 0 (m : ℝ)⁻¹) ∧
      (∀ j (p : Fin (m + 1)),
        (∑ i : Fin m, if (i : ℕ) < (p : ℕ) then A i j else 0) ∈ Set.Icc 0 (m : ℝ)⁻¹) :=
  Iff.rfl

/-- Every row sum of a quasi-checkerboard matrix equals `(m : ℝ)⁻¹`. -/
theorem IsQuasiCheckerboardMatrix.sum_row {m : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsQuasiCheckerboardMatrix A) (i : Fin m) : ∑ j, A i j = (m : ℝ)⁻¹ := hA.1 i

/-- Every column sum of a quasi-checkerboard matrix equals `(m : ℝ)⁻¹`. -/
theorem IsQuasiCheckerboardMatrix.sum_col {m : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsQuasiCheckerboardMatrix A) (j : Fin m) : ∑ i, A i j = (m : ℝ)⁻¹ := hA.2.1 j

/-- Every row prefix sum of a quasi-checkerboard matrix lies in `[0, (m : ℝ)⁻¹]`. -/
theorem IsQuasiCheckerboardMatrix.rowPrefix_mem_Icc {m : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsQuasiCheckerboardMatrix A) (i : Fin m)
    (q : Fin (m + 1)) :
    (∑ j : Fin m, if (j : ℕ) < (q : ℕ) then A i j else 0) ∈ Set.Icc 0 (m : ℝ)⁻¹ :=
  hA.2.2.1 i q

/-- Every column prefix sum of a quasi-checkerboard matrix lies in `[0, (m : ℝ)⁻¹]`. -/
theorem IsQuasiCheckerboardMatrix.colPrefix_mem_Icc {m : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsQuasiCheckerboardMatrix A) (j : Fin m)
    (p : Fin (m + 1)) :
    (∑ i : Fin m, if (i : ℕ) < (p : ℕ) then A i j else 0) ∈ Set.Icc 0 (m : ℝ)⁻¹ :=
  hA.2.2.2 j p

/-- Every checkerboard weight matrix satisfies `IsQuasiCheckerboardMatrix`. -/
theorem IsCheckerboardWeightMatrix.isQuasiCheckerboardMatrix {m : ℕ} [NeZero m]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsCheckerboardWeightMatrix A) :
    IsQuasiCheckerboardMatrix A := by
  refine ⟨hA.sum_row, hA.sum_col, fun i q ↦ ⟨?_, ?_⟩, fun j p ↦ ⟨?_, ?_⟩⟩
  · exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact hA.nonneg i j; exact le_rfl]
  · rw [← hA.sum_row i]
    exact Finset.sum_le_sum fun j _ ↦ by split_ifs <;> [exact le_rfl; exact hA.nonneg i j]
  · exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact hA.nonneg i j; exact le_rfl]
  · rw [← hA.sum_col j]
    exact Finset.sum_le_sum fun i _ ↦ by split_ifs <;> [exact le_rfl; exact hA.nonneg i j]

private lemma sum_weighted_cellCoverage_mem_Icc {m : ℕ} [NeZero m] (w : Fin m → ℝ)
    (hsum : ∑ j, w j = (m : ℝ)⁻¹)
    (hpref : ∀ q : Fin (m + 1),
      (∑ j : Fin m, if (j : ℕ) < (q : ℕ) then w j else 0) ∈ Set.Icc 0 (m : ℝ)⁻¹)
    (v : unitInterval) :
    (∑ j : Fin m, w j * (cellCoverage m j v : ℝ)) ∈ Set.Icc 0 (m : ℝ)⁻¹ := by
  rcases eq_or_lt_of_le (unitInterval.le_one v) with hv1 | hv1
  · have hv' : v = 1 := Subtype.ext hv1
    subst hv'
    simp only [cellCoverage_one, Icc.coe_one, mul_one, hsum]
    exact ⟨inv_nonneg.mpr (Nat.cast_nonneg m), le_rfl⟩
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
    have hmv_nn : 0 ≤ (m : ℝ) * v := mul_nonneg hm_pos.le (unitInterval.nonneg v)
    have hmv_lt : (m : ℝ) * v < m := by simpa using mul_lt_mul_of_pos_left hv1 hm_pos
    let k : ℕ := ⌊(m : ℝ) * v⌋₊
    have hk_le : (k : ℝ) ≤ (m : ℝ) * v := Nat.floor_le hmv_nn
    have hlt_k1 : (m : ℝ) * v < (k : ℝ) + 1 := Nat.lt_floor_add_one ((m : ℝ) * v)
    have hk_lt : k < m := by exact_mod_cast hk_le.trans_lt hmv_lt
    let t : ℝ := (m : ℝ) * v - k
    have ht0 : 0 ≤ t := sub_nonneg.mpr hk_le
    have ht1 : t ≤ 1 := by dsimp [t]; linarith
    let q₀ : Fin (m + 1) := ⟨k, Nat.lt_succ_of_lt hk_lt⟩
    let q₁ : Fin (m + 1) := ⟨k + 1, Nat.succ_lt_succ hk_lt⟩
    have hcov (j : Fin m) :
        (cellCoverage m j v : ℝ) =
          (1 - t) * (if (j : ℕ) < (q₀ : ℕ) then (1 : ℝ) else 0) +
            t * (if (j : ℕ) < (q₁ : ℕ) then (1 : ℝ) else 0) := by
      rw [coe_cellCoverage]
      rcases lt_trichotomy (j : ℕ) k with hjk | hjk | hjk
      · have hjk1 : (j : ℕ) < k + 1 := Nat.lt_succ_of_lt hjk
        have hjk' : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjk
        simp only [q₀, q₁, hjk, hjk1, ↓reduceIte, mul_one]
        rw [Set.projIcc_of_right_le zero_le_one (by linarith)]; ring
      · have hnot0 : ¬ (j : ℕ) < (q₀ : ℕ) := by dsimp [q₀]; omega
        have hjk1 : (j : ℕ) < (q₁ : ℕ) := by dsimp [q₁]; omega
        simp only [hnot0, hjk1, ↓reduceIte, mul_zero, mul_one, zero_add]
        have harg : (m : ℝ) * v - (j : ℝ) = t := by
          have : (j : ℝ) = k := by exact_mod_cast hjk
          dsimp [t]; linarith
        rw [harg, Set.projIcc_of_mem zero_le_one ⟨ht0, ht1⟩]
      · have hnot0 : ¬ (j : ℕ) < k := Nat.not_lt.mpr hjk.le
        have hnot1 : ¬ (j : ℕ) < k + 1 := by omega
        have hjk' : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hjk
        simp only [q₀, q₁, hnot0, hnot1, ↓reduceIte, mul_zero, add_zero]
        rw [Set.projIcc_of_le_left zero_le_one (by linarith)]
    have hrew : (∑ j : Fin m, w j * (cellCoverage m j v : ℝ)) =
        (1 - t) * (∑ j : Fin m, if (j : ℕ) < (q₀ : ℕ) then w j else 0) +
          t * (∑ j : Fin m, if (j : ℕ) < (q₁ : ℕ) then w j else 0) := by
      simp_rw [hcov, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [hrew]
    have hp₀ := hpref q₀
    have hp₁ := hpref q₁
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hp₀.1) (mul_nonneg ht0 hp₁.1),
      by nlinarith [hp₀.2, hp₁.2, sub_nonneg.mpr ht1, ht0]⟩

/-- **Checkerboard quasi-copula validity**: whenever `A` satisfies `IsQuasiCheckerboardMatrix A`,
`checkerboardFun A` is a bivariate quasi-copula. -/
theorem isQuasiCopula_checkerboardFun {m : ℕ} [NeZero m] {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsQuasiCheckerboardMatrix A) : IsQuasiCopula (checkerboardFun A) := by
  have hincr_u : ∀ v u₁ u₂ : unitInterval, u₁ ≤ u₂ →
      0 ≤ checkerboardFun A u₂ v - checkerboardFun A u₁ v ∧
        checkerboardFun A u₂ v - checkerboardFun A u₁ v ≤ (u₂ : ℝ) - u₁ := by
    intro v u₁ u₂ hu
    have hdiff : checkerboardFun A u₂ v - checkerboardFun A u₁ v =
        ∑ i : Fin m, (∑ j : Fin m, A i j * (cellCoverage m j v : ℝ)) *
          ((cellCoverage m i u₂ : ℝ) - cellCoverage m i u₁) := by
      simp only [checkerboardFun_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hw (i : Fin m) : (∑ j : Fin m, A i j * (cellCoverage m j v : ℝ)) ∈ Set.Icc 0 (m : ℝ)⁻¹ :=
      sum_weighted_cellCoverage_mem_Icc (fun j ↦ A i j) (hA.sum_row i)
        (fun q ↦ hA.rowPrefix_mem_Icc i q) v
    have hc (i : Fin m) : 0 ≤ (cellCoverage m i u₂ : ℝ) - cellCoverage m i u₁ :=
      sub_nonneg.mpr (monotone_cellCoverage m i hu)
    rw [hdiff]
    refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).1 (hc i), ?_⟩
    calc ∑ i : Fin m, (∑ j : Fin m, A i j * (cellCoverage m j v : ℝ)) *
          ((cellCoverage m i u₂ : ℝ) - cellCoverage m i u₁)
        ≤ ∑ i : Fin m, (m : ℝ)⁻¹ * ((cellCoverage m i u₂ : ℝ) - cellCoverage m i u₁) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw i).2 (hc i)
      _ = (m : ℝ)⁻¹ * ∑ i : Fin m, (cellCoverage m i u₂ : ℝ) -
            (m : ℝ)⁻¹ * ∑ i : Fin m, (cellCoverage m i u₁ : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
      _ = (u₂ : ℝ) - u₁ := by
          rw [inv_mul_sum_cellCoverage m u₂, inv_mul_sum_cellCoverage m u₁]
  have hincr_v : ∀ u v₁ v₂ : unitInterval, v₁ ≤ v₂ →
      0 ≤ checkerboardFun A u v₂ - checkerboardFun A u v₁ ∧
        checkerboardFun A u v₂ - checkerboardFun A u v₁ ≤ (v₂ : ℝ) - v₁ := by
    intro u v₁ v₂ hv
    have hdiff : checkerboardFun A u v₂ - checkerboardFun A u v₁ =
        ∑ j : Fin m, (∑ i : Fin m, A i j * (cellCoverage m i u : ℝ)) *
          ((cellCoverage m j v₂ : ℝ) - cellCoverage m j v₁) := by
      simp only [checkerboardFun_def]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun i j ↦ A i j * (cellCoverage m i u : ℝ) * (cellCoverage m j v₂ : ℝ)),
        Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun i j ↦ A i j * (cellCoverage m i u : ℝ) * (cellCoverage m j v₁ : ℝ)),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hw (j : Fin m) : (∑ i : Fin m, A i j * (cellCoverage m i u : ℝ)) ∈ Set.Icc 0 (m : ℝ)⁻¹ :=
      sum_weighted_cellCoverage_mem_Icc (fun i ↦ A i j) (hA.sum_col j)
        (fun p ↦ hA.colPrefix_mem_Icc j p) u
    have hc (j : Fin m) : 0 ≤ (cellCoverage m j v₂ : ℝ) - cellCoverage m j v₁ :=
      sub_nonneg.mpr (monotone_cellCoverage m j hv)
    rw [hdiff]
    refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw j).1 (hc j), ?_⟩
    calc ∑ j : Fin m, (∑ i : Fin m, A i j * (cellCoverage m i u : ℝ)) *
          ((cellCoverage m j v₂ : ℝ) - cellCoverage m j v₁)
        ≤ ∑ j : Fin m, (m : ℝ)⁻¹ * ((cellCoverage m j v₂ : ℝ) - cellCoverage m j v₁) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hw j).2 (hc j)
      _ = (m : ℝ)⁻¹ * ∑ j : Fin m, (cellCoverage m j v₂ : ℝ) -
            (m : ℝ)⁻¹ * ∑ j : Fin m, (cellCoverage m j v₁ : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
      _ = (v₂ : ℝ) - v₁ := by
          rw [inv_mul_sum_cellCoverage m v₂, inv_mul_sum_cellCoverage m v₁]
  rw [isQuasiCopula_iff]
  refine ⟨checkerboardFun_zero_right A, checkerboardFun_zero_left A, fun u ↦ ?_, fun v ↦ ?_,
    fun v u₁ u₂ hu ↦ sub_nonneg.mp (hincr_u v u₁ u₂ hu).1,
    fun u v₁ v₂ hv ↦ sub_nonneg.mp (hincr_v u v₁ v₂ hv).1,
    fun u₁ u₂ v₁ v₂ ↦ ?_⟩
  · simp only [checkerboardFun_def, cellCoverage_one, Icc.coe_one, mul_one]
    have hrow (i : Fin m) : (∑ j : Fin m, A i j * (cellCoverage m i u : ℝ)) =
        (m : ℝ)⁻¹ * (cellCoverage m i u : ℝ) := by rw [← Finset.sum_mul, hA.sum_row i]
    simp_rw [hrow, ← Finset.mul_sum]; exact inv_mul_sum_cellCoverage m u
  · simp only [checkerboardFun_def, cellCoverage_one, Icc.coe_one, mul_one]
    rw [Finset.sum_comm]
    have hcol (j : Fin m) : (∑ i : Fin m, A i j * (cellCoverage m j v : ℝ)) =
        (m : ℝ)⁻¹ * (cellCoverage m j v : ℝ) := by rw [← Finset.sum_mul, hA.sum_col j]
    simp_rw [hcol, ← Finset.mul_sum]; exact inv_mul_sum_cellCoverage m v
  · have hleft : |checkerboardFun A u₂ v₂ - checkerboardFun A u₁ v₂| ≤ |(u₂ : ℝ) - u₁| := by
      rcases le_total u₁ u₂ with hu | hu
      · have h := hincr_u v₂ u₁ u₂ hu
        rw [abs_of_nonneg h.1, abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hu))]
        exact h.2
      · have h := hincr_u v₂ u₂ u₁ hu
        rw [abs_sub_comm, abs_sub_comm (u₂ : ℝ) (u₁ : ℝ), abs_of_nonneg h.1,
          abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hu))]
        exact h.2
    have hright : |checkerboardFun A u₁ v₂ - checkerboardFun A u₁ v₁| ≤ |(v₂ : ℝ) - v₁| := by
      rcases le_total v₁ v₂ with hv | hv
      · have h := hincr_v u₁ v₁ v₂ hv
        rw [abs_of_nonneg h.1, abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hv))]
        exact h.2
      · have h := hincr_v u₁ v₂ v₁ hv
        rw [abs_sub_comm, abs_sub_comm (v₂ : ℝ) (v₁ : ℝ), abs_of_nonneg h.1,
          abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hv))]
        exact h.2
    calc |checkerboardFun A u₂ v₂ - checkerboardFun A u₁ v₁|
        = |(checkerboardFun A u₂ v₂ - checkerboardFun A u₁ v₂) +
            (checkerboardFun A u₁ v₂ - checkerboardFun A u₁ v₁)| := by ring_nf
      _ ≤ |checkerboardFun A u₂ v₂ - checkerboardFun A u₁ v₂| +
            |checkerboardFun A u₁ v₂ - checkerboardFun A u₁ v₁| := abs_add_le _ _
      _ ≤ |(u₂ : ℝ) - u₁| + |(v₂ : ℝ) - v₁| := add_le_add hleft hright

private lemma cellCoverage_copulaGridPoint_succ_sub {m : ℕ} [NeZero m] (k i : Fin m) :
    (cellCoverage m k (copulaGridPoint m i.succ) : ℝ) -
      (cellCoverage m k (copulaGridPoint m i.castSucc) : ℝ) = if k = i then 1 else 0 := by
  simp only [cellCoverage_copulaGridPoint, Fin.val_succ, Fin.val_castSucc]
  rcases lt_trichotomy (k : ℕ) (i : ℕ) with hki | hki | hki
  · have h1 : (k : ℕ) < (i : ℕ) + 1 := by omega
    have hne : k ≠ i := fun h ↦ by subst h; exact Nat.lt_irrefl _ hki
    simp [hki, h1, hne]
  · have hk_eq : k = i := Fin.ext hki
    subst hk_eq
    simp
  · have h1 : ¬ (k : ℕ) < (i : ℕ) + 1 := by omega
    have h2 : ¬ (k : ℕ) < (i : ℕ) := by omega
    have hne : k ≠ i := fun h ↦ by subst h; exact Nat.lt_irrefl _ hki
    simp [h1, h2, hne]

namespace QuasiCopula

/-- The bundled **checkerboard quasi-copula** associated with a quasi-checkerboard matrix `A`. -/
def checkerboardOfMatrix {m : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : IsQuasiCheckerboardMatrix A) : QuasiCopula :=
  ofIsQuasiCopula (checkerboardFun A) (isQuasiCopula_checkerboardFun hA)

/-- Definitional unfolding of `QuasiCopula.checkerboardOfMatrix`. -/
theorem checkerboardOfMatrix_def {m : ℕ} [NeZero m] (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : IsQuasiCheckerboardMatrix A) :
    checkerboardOfMatrix A hA = ofIsQuasiCopula (checkerboardFun A)
      (isQuasiCopula_checkerboardFun hA) := (rfl)

/-- Pointwise evaluation of `QuasiCopula.checkerboardOfMatrix`. -/
@[simp, grind =] theorem checkerboardOfMatrix_apply {m : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : IsQuasiCheckerboardMatrix A) (u v : unitInterval) :
    checkerboardOfMatrix A hA u v = checkerboardFun A u v := (rfl)

/-- Value of a checkerboard quasi-copula at a uniform grid vertex `(p / m, q / m)`. -/
theorem checkerboardOfMatrix_copulaGridPoint {m : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : IsQuasiCheckerboardMatrix A) (p q : Fin (m + 1)) :
    checkerboardOfMatrix A hA (copulaGridPoint m p) (copulaGridPoint m q) =
      ∑ i : Fin m, ∑ j : Fin m,
        if (i : ℕ) < (p : ℕ) ∧ (j : ℕ) < (q : ℕ) then A i j else 0 := by
  rw [checkerboardOfMatrix_apply, checkerboardFun_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [cellCoverage_copulaGridPoint]
  by_cases hi : (i : ℕ) < (p : ℕ) <;> by_cases hj : (j : ℕ) < (q : ℕ) <;> simp [hi, hj]

/-- Planar `checkerboardOfMatrix A`-volume of the elementary grid square
`[i / m, (i + 1) / m] × [j / m, (j + 1) / m]` equals `A i j`. -/
@[simp] theorem rectVol_checkerboardOfMatrix_grid {m : ℕ} [NeZero m]
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : IsQuasiCheckerboardMatrix A) (i j : Fin m) :
    (checkerboardOfMatrix A hA).rectVol (copulaGridPoint m i.castSucc)
      (copulaGridPoint m i.succ) (copulaGridPoint m j.castSucc)
      (copulaGridPoint m j.succ) = A i j := by
  rw [rectVol_def, checkerboardOfMatrix_apply, checkerboardOfMatrix_apply,
    checkerboardOfMatrix_apply, checkerboardOfMatrix_apply, checkerboardFun_rectVol_eq]
  simp_rw [cellCoverage_copulaGridPoint_succ_sub]
  simp

end QuasiCopula

end CheckerboardQuasiCopula

/-! ### 4. Non-Vacuity and Axiom-Independence Witnesses -/

namespace QuasiCopula

/-- The `3 × 3` diamond mass matrix with `+1/3` at the four axial neighbors of `(1, 1)` and
`-1/3` at the center `(1, 1)`. -/
def diamond3Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 1 ∧ j = 1 then -(1 / 3 : ℝ)
    else if (i = 1 ∨ j = 1) then (1 / 3 : ℝ)
    else 0

/-- Entrywise evaluation of `diamond3Matrix`. -/
@[simp, grind =] theorem diamond3Matrix_apply (i j : Fin 3) :
    diamond3Matrix i j =
      if i = 1 ∧ j = 1 then -(1 / 3 : ℝ) else if (i = 1 ∨ j = 1) then (1 / 3 : ℝ) else 0 :=
  (rfl)

/-- `diamond3Matrix` satisfies `IsQuasiCheckerboardMatrix`. -/
theorem isQuasiCheckerboardMatrix_diamond3Matrix :
    IsQuasiCheckerboardMatrix diamond3Matrix := by
  rw [isQuasiCheckerboardMatrix_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i q ↦ ?_, fun j p ↦ ?_⟩
  · fin_cases i <;> simp [Fin.sum_univ_three]
  · fin_cases j <;> simp [Fin.sum_univ_three]
  · fin_cases i <;> fin_cases q <;> simp [Fin.sum_univ_three]
  · fin_cases j <;> fin_cases p <;> simp [Fin.sum_univ_three]

/-- Canonical `3 × 3` diamond **non-copula bivariate quasi-copula**. -/
def diamond3 : QuasiCopula :=
  checkerboardOfMatrix diamond3Matrix isQuasiCheckerboardMatrix_diamond3Matrix

/-- Definitional unfolding of `QuasiCopula.diamond3`. -/
theorem diamond3_def :
    diamond3 = checkerboardOfMatrix diamond3Matrix isQuasiCheckerboardMatrix_diamond3Matrix :=
  (rfl)

/-- `QuasiCopula.diamond3` has strictly negative mass `-1/3` on the central square
`[1/3, 2/3]²`, so it is not a bivariate copula. -/
theorem not_isCopula_diamond3 : ¬ IsCopula diamond3 := by
  intro hC
  have hrect := (Copula.ofIsCopula diamond3 hC).rectVol_nonneg
    (monotone_copulaGridPoint 3 (Fin.castSucc_le_succ 1))
    (monotone_copulaGridPoint 3 (Fin.castSucc_le_succ 1))
  have hval : (Copula.ofIsCopula diamond3 hC).rectVol (copulaGridPoint 3 (1 : Fin 3).castSucc)
      (copulaGridPoint 3 (1 : Fin 3).succ) (copulaGridPoint 3 (1 : Fin 3).castSucc)
      (copulaGridPoint 3 (1 : Fin 3).succ) =
      diamond3.rectVol (copulaGridPoint 3 (1 : Fin 3).castSucc)
        (copulaGridPoint 3 (1 : Fin 3).succ) (copulaGridPoint 3 (1 : Fin 3).castSucc)
        (copulaGridPoint 3 (1 : Fin 3).succ) := by
    rw [Copula.rectVol_def, rectVol_def]; simp
  rw [hval, diamond3_def, rectVol_checkerboardOfMatrix_grid, diamond3Matrix_apply] at hrect
  norm_num at hrect

/-- Separation witness: there exists a bivariate quasi-copula that is not a copula. -/
theorem exists_isQuasiCopula_not_isCopula :
    ∃ Q : unitInterval → unitInterval → ℝ, IsQuasiCopula Q ∧ ¬ IsCopula Q :=
  ⟨diamond3, diamond3.isQuasiCopula, not_isCopula_diamond3⟩

private def qtrUnit : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

private def halfUnit' : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private def threeQtrUnit : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩

/-- Axiom-independence witness: there exists a `[0, 1]`-valued, grounded, coordinatewise
nondecreasing function with uniform marginals that fails `1`-Lipschitz continuity and hence is
not a quasi-copula. -/
theorem exists_grounded_mono_not_isQuasiCopula :
    ∃ f : unitInterval → unitInterval → ℝ,
      (∀ u v, f u v ∈ Set.Icc 0 1) ∧
      (∀ u, f u 0 = 0) ∧ (∀ v, f 0 v = 0) ∧
      (∀ u, f u 1 = u) ∧ (∀ v, f 1 v = v) ∧
      (∀ v, Monotone fun u ↦ f u v) ∧ (∀ u, Monotone fun v ↦ f u v) ∧
      ¬ IsQuasiCopula f := by
  classical
  let f : unitInterval → unitInterval → ℝ := fun u v ↦
    if (u : ℝ) = 1 then (v : ℝ) else if (v : ℝ) = 1 then (u : ℝ)
    else if 1 < (u : ℝ) + v then min (u : ℝ) v else 0
  have hf_symm (u v : unitInterval) : f u v = f v u := by
    dsimp only [f]
    by_cases hu : (u : ℝ) = 1 <;> by_cases hv : (v : ℝ) = 1
    · simp [hu, hv]
    · simp [hu, hv]
    · simp [hu, hv]
    · simp only [hu, hv, ite_false, add_comm (u : ℝ), min_comm]
  have hf_le_right (u v : unitInterval) : f u v ≤ v := by
    dsimp only [f]
    by_cases hu : (u : ℝ) = 1
    · simp only [hu, ite_true, le_rfl]
    · simp only [hu, ite_false]; by_cases hv : (v : ℝ) = 1
      · simp only [hv, ite_true]; exact unitInterval.le_one u
      · simp only [hv, ite_false]; split_ifs
        · exact min_le_right _ _
        · exact unitInterval.nonneg v
  have hf_mono_left : ∀ v, Monotone fun u ↦ f u v := by
    intro v u₁ u₂ hu
    have hu' : (u₁ : ℝ) ≤ u₂ := hu
    by_cases hu2 : (u₂ : ℝ) = 1
    · have hf2 : f u₂ v = v := by dsimp only [f]; simp only [hu2, ite_true]
      exact (hf_le_right u₁ v).trans_eq hf2.symm
    · have hu1 : (u₁ : ℝ) ≠ 1 := fun h ↦ hu2 (le_antisymm (unitInterval.le_one u₂) (h ▸ hu'))
      dsimp only [f]
      simp only [hu1, hu2, ite_false]
      by_cases hv : (v : ℝ) = 1
      · simp [hv, hu']
      · simp only [hv, ite_false]
        split_ifs with h1 h2
        · exact min_le_min_right _ hu'
        · exfalso; linarith
        · exact le_min (unitInterval.nonneg u₂) (unitInterval.nonneg v)
        · exact le_rfl
  refine ⟨f, fun u v ↦ ?_, fun u ↦ ?_, fun v ↦ ?_, fun u ↦ ?_, fun v ↦ ?_,
    hf_mono_left, fun u v₁ v₂ hv ↦ ?_, fun hf ↦ ?_⟩
  · dsimp only [f]; split_ifs
    · exact ⟨unitInterval.nonneg v, unitInterval.le_one v⟩
    · exact ⟨unitInterval.nonneg u, unitInterval.le_one u⟩
    · exact ⟨le_min (unitInterval.nonneg u) (unitInterval.nonneg v),
        (min_le_left _ _).trans (unitInterval.le_one u)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · dsimp only [f]
    by_cases hu : (u : ℝ) = 1
    · simp [hu]
    · simp [hu, zero_ne_one, not_lt.mpr (unitInterval.le_one u)]
  · rw [hf_symm]
    dsimp only [f]
    by_cases hv : (v : ℝ) = 1
    · simp [hv]
    · simp [hv, zero_ne_one, not_lt.mpr (unitInterval.le_one v)]
  · rw [hf_symm]; dsimp only [f]; simp
  · dsimp only [f]; simp
  · dsimp only; rw [hf_symm u v₁, hf_symm u v₂]; exact hf_mono_left u hv
  · have hlip := hf.2.2.2.2.2.2 halfUnit' threeQtrUnit halfUnit' halfUnit'
    simp only [f, halfUnit', threeQtrUnit] at hlip
    norm_num at hlip

/-- Axiom-independence witness: there exists a `[0, 1]`-valued, grounded, `1`-Lipschitz function
with uniform marginals that fails coordinatewise monotonicity and hence is not a quasi-copula. -/
theorem exists_grounded_lipschitz_not_isQuasiCopula :
    ∃ f : unitInterval → unitInterval → ℝ,
      (∀ u v, f u v ∈ Set.Icc 0 1) ∧
      (∀ u, f u 0 = 0) ∧ (∀ v, f 0 v = 0) ∧
      (∀ u, f u 1 = u) ∧ (∀ v, f 1 v = v) ∧
      (∀ u₁ u₂ v₁ v₂, |f u₂ v₂ - f u₁ v₁| ≤ |(u₂ : ℝ) - u₁| + |(v₂ : ℝ) - v₁|) ∧
      ¬ IsQuasiCopula f := by
  let ψ : unitInterval → unitInterval → ℝ := fun u v ↦
    max 0 (1 / 4 - (|(u : ℝ) - 1 / 4| + |(v : ℝ) - 1 / 4|))
  let f : unitInterval → unitInterval → ℝ := fun u v ↦
    Copula.frechetLower u v + ψ u v
  have hψ_lip : ∀ u₁ u₂ v₁ v₂, |ψ u₂ v₂ - ψ u₁ v₁| ≤ |(u₂ : ℝ) - u₁| + |(v₂ : ℝ) - v₁| := by
    intro u₁ u₂ v₁ v₂
    have ha : |1 / 4 - (|(u₂ : ℝ) - 1 / 4| + |(v₂ : ℝ) - 1 / 4|) -
        (1 / 4 - (|(u₁ : ℝ) - 1 / 4| + |(v₁ : ℝ) - 1 / 4|))| ≤
        |(u₂ : ℝ) - u₁| + |(v₂ : ℝ) - v₁| := by
      have hrew : (1 / 4 - (|(u₂ : ℝ) - 1 / 4| + |(v₂ : ℝ) - 1 / 4|)) -
          (1 / 4 - (|(u₁ : ℝ) - 1 / 4| + |(v₁ : ℝ) - 1 / 4|)) =
          (|(u₁ : ℝ) - 1 / 4| - |(u₂ : ℝ) - 1 / 4|) +
            (|(v₁ : ℝ) - 1 / 4| - |(v₂ : ℝ) - 1 / 4|) := by ring
      have h1 : |(|(u₁ : ℝ) - 1 / 4| - |(u₂ : ℝ) - 1 / 4|)| ≤ |(u₂ : ℝ) - u₁| := by
        rw [abs_sub_comm (u₂ : ℝ) (u₁ : ℝ)]
        simpa [sub_sub_sub_cancel_right] using
          abs_abs_sub_abs_le ((u₁ : ℝ) - 1 / 4) ((u₂ : ℝ) - 1 / 4)
      have h2 : |(|(v₁ : ℝ) - 1 / 4| - |(v₂ : ℝ) - 1 / 4|)| ≤ |(v₂ : ℝ) - v₁| := by
        rw [abs_sub_comm (v₂ : ℝ) (v₁ : ℝ)]
        simpa [sub_sub_sub_cancel_right] using
          abs_abs_sub_abs_le ((v₁ : ℝ) - 1 / 4) ((v₂ : ℝ) - 1 / 4)
      rw [hrew]
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    dsimp only [ψ]
    rcases le_total 0 (1 / 4 - (|(u₂ : ℝ) - 1 / 4| + |(v₂ : ℝ) - 1 / 4|)) with h2 | h2 <;>
      rcases le_total 0 (1 / 4 - (|(u₁ : ℝ) - 1 / 4| + |(v₁ : ℝ) - 1 / 4|)) with h1 | h1
    · rw [max_eq_right h2, max_eq_right h1]; exact ha
    · rw [max_eq_right h2, max_eq_left h1, sub_zero, abs_of_nonneg h2]
      have hle : 1 / 4 - (|(u₂ : ℝ) - 1 / 4| + |(v₂ : ℝ) - 1 / 4|) ≤
          (1 / 4 - (|(u₂ : ℝ) - 1 / 4| + |(v₂ : ℝ) - 1 / 4|)) -
            (1 / 4 - (|(u₁ : ℝ) - 1 / 4| + |(v₁ : ℝ) - 1 / 4|)) := by linarith
      exact hle.trans ((le_abs_self _).trans ha)
    · rw [max_eq_left h2, max_eq_right h1, zero_sub, abs_neg, abs_of_nonneg h1]
      have hle : 1 / 4 - (|(u₁ : ℝ) - 1 / 4| + |(v₁ : ℝ) - 1 / 4|) ≤
          (1 / 4 - (|(u₁ : ℝ) - 1 / 4| + |(v₁ : ℝ) - 1 / 4|)) -
            (1 / 4 - (|(u₂ : ℝ) - 1 / 4| + |(v₂ : ℝ) - 1 / 4|)) := by linarith
      rw [abs_sub_comm] at ha
      exact hle.trans ((le_abs_self _).trans ha)
    · rw [max_eq_left h2, max_eq_left h1, sub_zero, abs_zero]; positivity
  have hψ_supp {u v : unitInterval} (h : 0 < ψ u v) : (u : ℝ) + v < 3 / 4 := by
    dsimp only [ψ] at h
    rcases lt_max_iff.mp h with h0 | hpos
    · exact absurd h0 (lt_irrefl 0)
    · have h1 := le_abs_self ((u : ℝ) - 1 / 4)
      have h2 := le_abs_self ((v : ℝ) - 1 / 4)
      linarith
  have hψ_bound {u v : unitInterval} : ψ u v ≤ 1 / 4 := by
    dsimp only [ψ]
    have h1 := abs_nonneg ((u : ℝ) - 1 / 4)
    have h2 := abs_nonneg ((v : ℝ) - 1 / 4)
    exact max_le (by norm_num) (by linarith)
  have hψ_bnd_zero_r (u : unitInterval) : ψ u 0 = 0 := by
    dsimp only [ψ]; refine max_eq_left ?_
    norm_num
  have hψ_bnd_zero_l (v : unitInterval) : ψ 0 v = 0 := by
    dsimp only [ψ]; refine max_eq_left ?_
    norm_num
  have hψ_bnd_one_r (u : unitInterval) : ψ u 1 = 0 := by
    dsimp only [ψ]; refine max_eq_left ?_
    have h1 := abs_nonneg ((u : ℝ) - 1 / 4)
    norm_num; linarith
  have hψ_bnd_one_l (v : unitInterval) : ψ 1 v = 0 := by
    dsimp only [ψ]; refine max_eq_left ?_
    have h1 := abs_nonneg ((v : ℝ) - 1 / 4)
    norm_num; linarith
  refine ⟨f, fun u v ↦ ?_,
    fun u ↦ by dsimp only [f]; rw [Copula.frechetLower.zero_right, hψ_bnd_zero_r, add_zero],
    fun v ↦ by dsimp only [f]; rw [Copula.frechetLower.zero_left, hψ_bnd_zero_l, add_zero],
    fun u ↦ by dsimp only [f]; rw [Copula.frechetLower.one_right, hψ_bnd_one_r, add_zero],
    fun v ↦ by dsimp only [f]; rw [Copula.frechetLower.one_left, hψ_bnd_one_l, add_zero],
    fun u₁ u₂ v₁ v₂ ↦ ?_, fun hf ↦ ?_⟩
  · dsimp only [f]
    refine ⟨add_nonneg (Copula.frechetLower.nonneg u v) (le_max_left _ _), ?_⟩
    by_cases hpos : 0 < ψ u v
    · have hsum := hψ_supp hpos
      have hw : Copula.frechetLower u v = 0 := by simp; linarith
      linarith [hψ_bound (u := u) (v := v)]
    · have h0 : ψ u v = 0 := le_antisymm (not_lt.mp hpos) (le_max_left _ _)
      rw [h0, add_zero]; exact Copula.frechetLower.le_one u v
  · wlog hw_pos : ψ u₁ v₁ ≤ ψ u₂ v₂ generalizing u₁ u₂ v₁ v₂
    · rw [abs_sub_comm (f u₂ v₂), abs_sub_comm (u₂ : ℝ) (u₁ : ℝ), abs_sub_comm (v₂ : ℝ) (v₁ : ℝ)]
      exact this u₂ u₁ v₂ v₁ (le_of_not_ge hw_pos)
    · by_cases h1 : ψ u₁ v₁ = 0 ∧ ψ u₂ v₂ = 0
      · dsimp only [f]; rw [h1.1, h1.2, add_zero, add_zero]
        exact Copula.frechetLower.abs_sub_le u₁ u₂ v₁ v₂
      · by_cases h2 : Copula.frechetLower u₁ v₁ = 0 ∧ Copula.frechetLower u₂ v₂ = 0
        · dsimp only [f]; rw [h2.1, h2.2, zero_add, zero_add]
          exact hψ_lip u₁ u₂ v₁ v₂
        · rcases not_and_or.mp h2 with hw1 | hw2
          · have hw1_pos : 0 < Copula.frechetLower u₁ v₁ :=
              lt_of_le_of_ne (Copula.frechetLower.nonneg u₁ v₁) (Ne.symm hw1)
            have huv1 : 1 < (u₁ : ℝ) + v₁ := by
              rw [Copula.frechetLower_apply] at hw1_pos
              linarith [lt_max_iff.mp hw1_pos |>.resolve_right (by norm_num)]
            have hψ1 : ψ u₁ v₁ = 0 := by
              by_contra hne
              have hlt := hψ_supp (lt_of_le_of_ne (le_max_left _ _) (Ne.symm hne))
              linarith
            have hψ2_pos : 0 < ψ u₂ v₂ := by
              rcases not_and_or.mp h1 with hh | hh
              · exact absurd hψ1 hh
              · exact lt_of_le_of_ne (le_max_left _ _) (Ne.symm hh)
            have hlt2 := hψ_supp hψ2_pos
            have hw2_0 : Copula.frechetLower u₂ v₂ = 0 := by simp; linarith
            have hsum_d : 1 / 4 < |(u₂ : ℝ) - u₁| + |(v₂ : ℝ) - v₁| := by
              have h1' : -((u₂ : ℝ) - u₁) ≤ |(u₂ : ℝ) - u₁| := neg_le_abs _
              have h2' : -((v₂ : ℝ) - v₁) ≤ |(v₂ : ℝ) - v₁| := neg_le_abs _
              linarith
            have hdiff_eq : f u₂ v₂ - f u₁ v₁ = ψ u₂ v₂ - Copula.frechetLower u₁ v₁ := by
              dsimp only [f]; rw [hw2_0, hψ1, zero_add, add_zero]
            have hbound1 : ψ u₂ v₂ ≤ |(u₂ : ℝ) - u₁| + |(v₂ : ℝ) - v₁| :=
              (hψ_bound (u := u₂) (v := v₂)).trans hsum_d.le
            have hbound2 : Copula.frechetLower u₁ v₁ ≤ |(u₂ : ℝ) - u₁| + |(v₂ : ℝ) - v₁| := by
              rw [Copula.frechetLower_apply, max_eq_left (by linarith)]
              have h1' : -((u₂ : ℝ) - u₁) ≤ |(u₂ : ℝ) - u₁| := neg_le_abs _
              have h2' : -((v₂ : ℝ) - v₁) ≤ |(v₂ : ℝ) - v₁| := neg_le_abs _
              linarith
            have hψ2_nn : 0 ≤ ψ u₂ v₂ := le_max_left _ _
            have hw1_nn : 0 ≤ Copula.frechetLower u₁ v₁ := Copula.frechetLower.nonneg u₁ v₁
            rw [hdiff_eq]
            exact abs_le.mpr ⟨by linarith [hψ2_nn, hw1_nn], by linarith [hψ2_nn, hw1_nn]⟩
          · have hw2_pos : 0 < Copula.frechetLower u₂ v₂ :=
              lt_of_le_of_ne (Copula.frechetLower.nonneg u₂ v₂) (Ne.symm hw2)
            have huv2 : 1 < (u₂ : ℝ) + v₂ := by
              rw [Copula.frechetLower_apply] at hw2_pos
              linarith [lt_max_iff.mp hw2_pos |>.resolve_right (by norm_num)]
            have hψ2 : ψ u₂ v₂ = 0 := by
              by_contra hne
              have hlt := hψ_supp (lt_of_le_of_ne (le_max_left _ _) (Ne.symm hne))
              linarith
            have hψ1_0 : ψ u₁ v₁ = 0 := le_antisymm (hw_pos.trans_eq hψ2) (le_max_left _ _)
            dsimp only [f]; rw [hψ1_0, hψ2, add_zero, add_zero]
            exact Copula.frechetLower.abs_sub_le u₁ u₂ v₁ v₂
  · have hqle : qtrUnit ≤ halfUnit' :=
      Subtype.coe_le_coe.mp (by simp only [qtrUnit, halfUnit']; norm_num)
    have hmono := hf.2.2.2.2.1 qtrUnit hqle
    simp only [f, ψ, qtrUnit, halfUnit', Copula.frechetLower_apply] at hmono
    norm_num at hmono

end QuasiCopula

end PaperLib.ProbabilityTheory
