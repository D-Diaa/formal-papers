module

public import PaperLib.Analysis.Holder.Pointwise
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Pointwise Hölder Regularity, Exponents, and Polynomial Reduction

This module develops local pointwise Hölder regularity for functions `f : ℝ → ℝ` at a basepoint
`t₀ : ℝ`, bridging the general polynomial-approximation theory (`MeasureTheory.IsPointwiseHolderAt`
and `MeasureTheory.pointwiseHolderExponent` from `PaperLib.Analysis.Holder.Pointwise`) with the
centered strict-degree characterization (`MeasureTheory.isPointwiseHolderAt_iff_centered`), the
constant-approximation ("simple") sense (`Real.IsSimplePointwiseHolderAt` and
`Real.simplePointwiseHolderExponent`), and their `EReal` level sets
(`Real.pointwiseHolderLevelSet` and `Real.simplePointwiseHolderLevelSet`).

In multifractal analysis and singularity-spectrum theory (Jaffard), a function `f : ℝ → ℝ` lies in
$C^{\alpha}(t_0)$ (`MeasureTheory.IsPointwiseHolderAt f α t₀`) if there exists a polynomial $P$ of
degree strictly less than $\alpha$ (with $\deg(0) = 0$) satisfying
$|f(t) - P(t - t_0)| \le C |t - t_0|^{\alpha}$ near $t_0$. When $P$ is restricted to the constant
$f(t_0)$ (`Real.IsSimplePointwiseHolderAt`), one obtains the simple pointwise Hölder exponent, which
can be strictly smaller than the polynomial exponent on smooth functions (e.g. $t \mapsto t^2$ has
polynomial exponent $\top$ everywhere, whereas its simple exponent is $2$ at $0$ and $1$ at every
$t_0 \neq 0$). However, the two notions agree whenever $\alpha \le 1$, whenever the simple exponent
is strictly less than $1$, and—by the polynomial-reduction theorem—whenever no punctured difference
quotient $(f(t) - f(t_0)) / (t - t_0)^k$ ($k \ge 1$) converges to a nonzero finite limit as
$t \to t_0$.

## Main declarations

* `MeasureTheory.isPointwiseHolderAt_iff_centered`, `MeasureTheory.pointwiseHolderExponent_le_iff`,
  `MeasureTheory.pointwiseHolderExponent_eq_top_iff`.
* `Real.IsSimplePointwiseHolderAt`, `Real.isSimplePointwiseHolderAt_def`,
  `Real.isSimplePointwiseHolderAt_iff`, `Real.IsSimplePointwiseHolderAt.pos`,
  `Real.simplePointwiseHolderExponent`, `Real.simplePointwiseHolderExponent_def`.
* `Real.pointwiseHolderLevelSet`, `Real.pointwiseHolderLevelSet_def`,
  `Real.mem_pointwiseHolderLevelSet`, `Real.simplePointwiseHolderLevelSet`,
  `Real.simplePointwiseHolderLevelSet_def`, `Real.mem_simplePointwiseHolderLevelSet`.
* `Real.IsSimplePointwiseHolderAt.isPointwiseHolderAt`,
  `Real.simplePointwiseHolderExponent_le_pointwiseHolderExponent`,
  `MeasureTheory.IsPointwiseHolderAt.isSimplePointwiseHolderAt_of_le_one`,
  `Real.IsSimplePointwiseHolderAt.mono`, `MeasureTheory.IsPointwiseHolderAt.coeff_zero_eq`,
  `Real.IsSimplePointwiseHolderAt.continuousAt`.
* `MeasureTheory.pointwiseHolderExponent_eq_top_of_eventually_const`,
  `Real.simplePointwiseHolderExponent_eq_top_of_eventually_const`,
  `Real.isSimplePointwiseHolderAt_one_of_hasDerivAt`,
  `Real.simplePointwiseHolderExponent_eq_one_of_hasDerivAt`,
  `MeasureTheory.IsPointwiseHolderAt.hasDerivAt_of_one_lt`,
  `MeasureTheory.differentiableAt_of_one_lt_pointwiseHolderExponent`,
  `Real.pointwiseHolderExponent_eq_simplePointwiseHolderExponent_of_lt_one`,
  `Real.pointwiseHolderExponent_eq_simplePointwiseHolderExponent_of_le_one`.
* `MeasureTheory.IsPointwiseHolderAt.tendsto_div_pow_sub_of_coeff_eq_zero`,
  `MeasureTheory.IsPointwiseHolderAt.isSimplePointwiseHolderAt_of_no_nonzero_limit`,
  `Real.pointwiseHolderExponent_eq_simplePointwiseHolderExponent_of_no_nonzero_limit`,
  `Real.pointwiseHolderLevelSet_eq_simplePointwiseHolderLevelSet_of_lt_one`.
* `MeasureTheory.pointwiseHolderExponent_polynomial`, `MeasureTheory.pointwiseHolderExponent_sq`,
  `Real.simplePointwiseHolderExponent_sq_zero`, `Real.simplePointwiseHolderExponent_sq_one`,
  `Real.simplePointwiseHolderExponent_sq_of_ne_zero`,
  `Real.simplePointwiseHolderExponent_abs_rpow_zero`,
  `MeasureTheory.pointwiseHolderExponent_abs_rpow_three_halves_zero`,
  `MeasureTheory.pointwiseHolderExponent_indicator_Ici_zero`.
-/

@[expose] public section

open Filter Set
open scoped ENNReal Topology

/-! ### 1. Centered Characterization, Simple Pointwise Hölder Classes, and Level Sets -/

namespace MeasureTheory

/-- Equivalence between `MeasureTheory.IsPointwiseHolderAt` (defined with uncentered polynomial
`P` of degree `P.natDegree ≤ ⌊α⌋₊` on `|x - t₀| < δ`) and the centered strict-degree formulation
`(P.natDegree : ℝ) < α` on `Set.Ioo (t₀ - h) (t₀ + h)`. -/
theorem isPointwiseHolderAt_iff_centered {f : ℝ → ℝ} {α t₀ : ℝ} :
    IsPointwiseHolderAt f α t₀ ↔
      0 < α ∧ ∃ C > 0, ∃ h > 0, ∃ P : Polynomial ℝ, (P.natDegree : ℝ) < α ∧
        ∀ t ∈ Set.Ioo (t₀ - h) (t₀ + h), |f t - P.eval (t - t₀)| ≤ C * |t - t₀| ^ α := by
  rw [isPointwiseHolderAt_iff]
  constructor
  · rintro ⟨hα, C, hC, δ, hδ, P, hPdeg, hb⟩
    let Q₀ : Polynomial ℝ := P.comp (Polynomial.X + Polynomial.C t₀)
    have hQ₀_eval : ∀ t : ℝ, Q₀.eval (t - t₀) = P.eval t := fun t ↦ by
      simp [Q₀, Polynomial.eval_comp]
    have hQ₀_deg : Q₀.natDegree ≤ P.natDegree := by
      refine Polynomial.natDegree_comp_le.trans ?_
      have hlin : (Polynomial.X + Polynomial.C t₀).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (by simp)
      exact (Nat.mul_le_mul_left P.natDegree hlin).trans_eq (mul_one _)
    by_cases hlt : (Q₀.natDegree : ℝ) < α
    · refine ⟨hα, C, hC, δ, hδ, Q₀, hlt, fun t ht ↦ ?_⟩
      have hxt : |t - t₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [hQ₀_eval t]
      exact hb t hxt
    · have hle_deg : α ≤ (Q₀.natDegree : ℝ) := le_of_not_gt hlt
      set m : ℕ := Nat.floor α
      have hm_le_α : (m : ℝ) ≤ α := Nat.floor_le hα.le
      have hQ₀_le_m : Q₀.natDegree ≤ m := hQ₀_deg.trans hPdeg
      have hm_eq_α : (m : ℝ) = α := by
        have h1 : (Q₀.natDegree : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hQ₀_le_m
        linarith
      have hm_pos : 0 < m := by
        have hm_rpos : (0 : ℝ) < (m : ℝ) := hm_eq_α ▸ hα
        exact_mod_cast hm_rpos
      let Q : Polynomial ℝ := ∑ j ∈ Finset.range m, Polynomial.monomial j (Q₀.coeff j)
      have hQ_deg : (Q.natDegree : ℝ) < α := by
        have hQ_le : Q.natDegree ≤ m - 1 := by
          refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
          exact (Polynomial.natDegree_monomial_le _).trans
            (Nat.le_pred_of_lt (Finset.mem_range.mp hj))
        have hQ_lt : Q.natDegree < m := Nat.lt_of_le_pred hm_pos hQ_le
        rw [← hm_eq_α]
        exact Nat.cast_lt.mpr hQ_lt
      refine ⟨hα, C + |Q₀.coeff m|, by positivity, δ, hδ, Q, hQ_deg, fun t ht ↦ ?_⟩
      have hxt : |t - t₀| < δ := abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hQ₀_sum : Q₀.eval (t - t₀) =
          ∑ j ∈ Finset.range (m + 1), Q₀.coeff j * (t - t₀) ^ j :=
        Q₀.eval_eq_sum_range' (Nat.lt_succ_of_le hQ₀_le_m) (t - t₀)
      have hQ_sum : Q.eval (t - t₀) =
          ∑ j ∈ Finset.range m, Q₀.coeff j * (t - t₀) ^ j := by
        change (Polynomial.evalRingHom (t - t₀)) Q = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by simp [Polynomial.eval_monomial]
      have hdiff : Q₀.eval (t - t₀) - Q.eval (t - t₀) = Q₀.coeff m * (t - t₀) ^ m := by
        rw [hQ₀_sum, hQ_sum, Finset.sum_range_succ]
        ring
      have hpow_eq : |Q₀.coeff m * (t - t₀) ^ m| = |Q₀.coeff m| * |t - t₀| ^ α := by
        rw [abs_mul, abs_pow, ← Real.rpow_natCast |t - t₀| m, hm_eq_α]
      calc
        |f t - Q.eval (t - t₀)|
            = |(f t - Q₀.eval (t - t₀)) + (Q₀.eval (t - t₀) - Q.eval (t - t₀))| := by ring_nf
        _ ≤ |f t - Q₀.eval (t - t₀)| + |Q₀.eval (t - t₀) - Q.eval (t - t₀)| := abs_add_le _ _
        _ = |f t - P.eval t| + |Q₀.coeff m * (t - t₀) ^ m| := by rw [hdiff, hQ₀_eval t]
        _ ≤ C * |t - t₀| ^ α + |Q₀.coeff m| * |t - t₀| ^ α :=
            add_le_add (hb t hxt) hpow_eq.le
        _ = (C + |Q₀.coeff m|) * |t - t₀| ^ α := by ring
  · rintro ⟨hα, C, hC, h, hh, P, hPdeg, hb⟩
    let R : Polynomial ℝ := P.comp (Polynomial.X - Polynomial.C t₀)
    have hR_eval : ∀ x : ℝ, R.eval x = P.eval (x - t₀) := fun x ↦ by
      simp [R, Polynomial.eval_comp]
    have hR_deg : R.natDegree ≤ Nat.floor α := by
      have hlin : (Polynomial.X - Polynomial.C t₀).natDegree ≤ 1 :=
        Polynomial.natDegree_X_sub_C_le t₀
      have h1 : R.natDegree ≤ P.natDegree := by
        simpa using
          (Polynomial.natDegree_comp_le (p := P) (q := Polynomial.X - Polynomial.C t₀)).trans
            (Nat.mul_le_mul_left P.natDegree hlin)
      exact h1.trans (Nat.le_floor hPdeg.le)
    refine ⟨hα, C, hC, h, hh, R, hR_deg, fun x hx ↦ ?_⟩
    have hx_Ioo : x ∈ Set.Ioo (t₀ - h) (t₀ + h) := by
      rw [abs_sub_lt_iff] at hx
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [hR_eval x]
    exact hb x hx_Ioo

/-- Upper-bound characterization of `MeasureTheory.pointwiseHolderExponent`. -/
theorem pointwiseHolderExponent_le_iff {f : ℝ → ℝ} {t₀ : ℝ} {a : ℝ≥0∞} :
    pointwiseHolderExponent f t₀ ≤ a ↔
      ∀ α > 0, IsPointwiseHolderAt f α t₀ → ENNReal.ofReal α ≤ a := by
  refine ⟨fun h _ _ hf ↦ (le_pointwiseHolderExponent hf).trans h, fun h ↦ ?_⟩
  rw [pointwiseHolderExponent_def]
  exact iSup₂_le fun α hf ↦ h α hf.pos hf

/-- `MeasureTheory.pointwiseHolderExponent f t₀ = ⊤` if and only if `f` is pointwise `α`-Hölder
at `t₀` for all `α > 0`. -/
theorem pointwiseHolderExponent_eq_top_iff {f : ℝ → ℝ} {t₀ : ℝ} :
    pointwiseHolderExponent f t₀ = ⊤ ↔ ∀ α > 0, IsPointwiseHolderAt f α t₀ :=
  ⟨fun h _ hα ↦ isPointwiseHolderAt_of_lt_pointwiseHolderExponent hα (h ▸ ENNReal.ofReal_lt_top),
    pointwiseHolderExponent_eq_top_of_forall⟩

/-- Every polynomial `P` approximating `f` near `t₀` to positive order `α > 0` must match
`f t₀` at its constant coefficient `P.coeff 0`. -/
theorem IsPointwiseHolderAt.coeff_zero_eq {f : ℝ → ℝ} {α t₀ C h : ℝ} {P : Polynomial ℝ}
    (hα : 0 < α) (hh : 0 < h)
    (hbound : ∀ t ∈ Set.Ioo (t₀ - h) (t₀ + h), |f t - P.eval (t - t₀)| ≤ C * |t - t₀| ^ α) :
    P.coeff 0 = f t₀ := by
  have ht₀ : t₀ ∈ Set.Ioo (t₀ - h) (t₀ + h) := ⟨by linarith, by linarith⟩
  have h0 := hbound t₀ ht₀
  rw [sub_self, abs_zero, Real.zero_rpow hα.ne', mul_zero,
    ← Polynomial.coeff_zero_eq_eval_zero P] at h0
  have heq : f t₀ - P.coeff 0 = 0 := abs_nonpos_iff.mp h0
  linarith

end MeasureTheory

namespace Real

/-- A function `f : ℝ → ℝ` is simple pointwise `α`-Hölder at `t₀` if `0 < α` and there exist
`C > 0` and `h > 0` such that `|f t - f t₀| ≤ C * |t - t₀| ^ α` for all
`t ∈ Set.Ioo (t₀ - h) (t₀ + h)`. -/
def IsSimplePointwiseHolderAt (f : ℝ → ℝ) (α t₀ : ℝ) : Prop :=
  0 < α ∧ ∃ C > 0, ∃ h > 0, ∀ t ∈ Set.Ioo (t₀ - h) (t₀ + h), |f t - f t₀| ≤ C * |t - t₀| ^ α

/-- Definitional expansion of `Real.IsSimplePointwiseHolderAt`. -/
theorem isSimplePointwiseHolderAt_def (f : ℝ → ℝ) (α t₀ : ℝ) :
    IsSimplePointwiseHolderAt f α t₀ =
      (0 < α ∧ ∃ C > 0, ∃ h > 0,
        ∀ t ∈ Set.Ioo (t₀ - h) (t₀ + h), |f t - f t₀| ≤ C * |t - t₀| ^ α) :=
  rfl

/-- Characterization of `Real.IsSimplePointwiseHolderAt`. -/
@[simp, grind =]
theorem isSimplePointwiseHolderAt_iff {f : ℝ → ℝ} {α t₀ : ℝ} :
    IsSimplePointwiseHolderAt f α t₀ ↔
      0 < α ∧ ∃ C > 0, ∃ h > 0,
        ∀ t ∈ Set.Ioo (t₀ - h) (t₀ + h), |f t - f t₀| ≤ C * |t - t₀| ^ α :=
  Iff.rfl

/-- Every exponent witnessing `Real.IsSimplePointwiseHolderAt` is strictly positive. -/
theorem IsSimplePointwiseHolderAt.pos {f : ℝ → ℝ} {α t₀ : ℝ}
    (hf : IsSimplePointwiseHolderAt f α t₀) : 0 < α :=
  hf.1

/-- The simple pointwise Hölder exponent of `f : ℝ → ℝ` at `t₀ : ℝ` in `ℝ≥0∞`, defined as the
supremum of `ENNReal.ofReal α` over all `α > 0` such that `IsSimplePointwiseHolderAt f α t₀`. -/
noncomputable def simplePointwiseHolderExponent (f : ℝ → ℝ) (t₀ : ℝ) : ℝ≥0∞ :=
  sSup {a : ℝ≥0∞ | ∃ α > 0, IsSimplePointwiseHolderAt f α t₀ ∧ a = ENNReal.ofReal α}

/-- Definitional expansion of `Real.simplePointwiseHolderExponent`. -/
theorem simplePointwiseHolderExponent_def (f : ℝ → ℝ) (t₀ : ℝ) :
    simplePointwiseHolderExponent f t₀ =
      sSup {a : ℝ≥0∞ | ∃ α > 0, IsSimplePointwiseHolderAt f α t₀ ∧ a = ENNReal.ofReal α} :=
  rfl

/-- The `α`-level set of the pointwise Hölder exponent of `f : ℝ → ℝ`. -/
def pointwiseHolderLevelSet (f : ℝ → ℝ) (α : ℝ) : Set ℝ :=
  {t : ℝ | (MeasureTheory.pointwiseHolderExponent f t : EReal) = (α : EReal)}

/-- Definitional expansion of `Real.pointwiseHolderLevelSet`. -/
theorem pointwiseHolderLevelSet_def (f : ℝ → ℝ) (α : ℝ) :
    pointwiseHolderLevelSet f α =
      {t : ℝ | (MeasureTheory.pointwiseHolderExponent f t : EReal) = (α : EReal)} :=
  rfl

/-- Membership characterization for `Real.pointwiseHolderLevelSet`. -/
@[simp, grind =]
theorem mem_pointwiseHolderLevelSet {f : ℝ → ℝ} {α t : ℝ} :
    t ∈ pointwiseHolderLevelSet f α ↔
      (MeasureTheory.pointwiseHolderExponent f t : EReal) = (α : EReal) :=
  Iff.rfl

/-- The `α`-level set of the simple pointwise Hölder exponent of `f : ℝ → ℝ`. -/
def simplePointwiseHolderLevelSet (f : ℝ → ℝ) (α : ℝ) : Set ℝ :=
  {t : ℝ | (simplePointwiseHolderExponent f t : EReal) = (α : EReal)}

/-- Definitional expansion of `Real.simplePointwiseHolderLevelSet`. -/
theorem simplePointwiseHolderLevelSet_def (f : ℝ → ℝ) (α : ℝ) :
    simplePointwiseHolderLevelSet f α =
      {t : ℝ | (simplePointwiseHolderExponent f t : EReal) = (α : EReal)} :=
  rfl

/-- Membership characterization for `Real.simplePointwiseHolderLevelSet`. -/
@[simp, grind =]
theorem mem_simplePointwiseHolderLevelSet {f : ℝ → ℝ} {α t : ℝ} :
    t ∈ simplePointwiseHolderLevelSet f α ↔
      (simplePointwiseHolderExponent f t : EReal) = (α : EReal) :=
  Iff.rfl

/-! ### 2. Comparison, Monotonicity in the Exponent, and Basic Regularity -/

/-- Simple pointwise `α`-Hölder regularity implies polynomial pointwise `α`-Hölder regularity
using the constant polynomial `Polynomial.C (f t₀)`. -/
theorem IsSimplePointwiseHolderAt.isPointwiseHolderAt {f : ℝ → ℝ} {α t₀ : ℝ}
    (hf : IsSimplePointwiseHolderAt f α t₀) : MeasureTheory.IsPointwiseHolderAt f α t₀ := by
  obtain ⟨hα, C, hC, h, hh, hbound⟩ := hf
  refine MeasureTheory.isPointwiseHolderAt_iff_centered.mpr
    ⟨hα, C, hC, h, hh, Polynomial.C (f t₀), ?_, ?_⟩
  · simpa [Polynomial.natDegree_C] using hα
  · intro t ht
    simpa [Polynomial.eval_C] using hbound t ht

/-- The simple pointwise Hölder exponent never exceeds the polynomial pointwise Hölder exponent. -/
theorem simplePointwiseHolderExponent_le_pointwiseHolderExponent (f : ℝ → ℝ) (t₀ : ℝ) :
    simplePointwiseHolderExponent f t₀ ≤ MeasureTheory.pointwiseHolderExponent f t₀ := by
  refine sSup_le ?_
  rintro a ⟨α, _, hf, rfl⟩
  exact MeasureTheory.le_pointwiseHolderExponent hf.isPointwiseHolderAt

end Real

/-- For `α ≤ 1`, polynomial pointwise `α`-Hölder regularity coincides with simple pointwise
`α`-Hölder regularity. -/
theorem MeasureTheory.IsPointwiseHolderAt.isSimplePointwiseHolderAt_of_le_one {f : ℝ → ℝ}
    {α t₀ : ℝ} (hf : MeasureTheory.IsPointwiseHolderAt f α t₀) (hα1 : α ≤ 1) :
    Real.IsSimplePointwiseHolderAt f α t₀ := by
  obtain ⟨hα, C, hC, h, hh, P, hPdeg, hbound⟩ :=
    MeasureTheory.isPointwiseHolderAt_iff_centered.mp hf
  have hdeg_lt : P.natDegree < 1 := by
    exact_mod_cast hPdeg.trans_le hα1
  have hdeg_zero : P.natDegree = 0 := Nat.lt_one_iff.mp hdeg_lt
  have hP_const : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg_zero
  have hcoeff : P.coeff 0 = f t₀ := MeasureTheory.IsPointwiseHolderAt.coeff_zero_eq hα hh hbound
  refine ⟨hα, C, hC, h, hh, fun t ht ↦ ?_⟩
  have heval : P.eval (t - t₀) = f t₀ := by
    rw [hP_const, Polynomial.eval_C, hcoeff]
  simpa [heval] using hbound t ht

namespace Real

private lemma abs_rpow_le_of_le_one {x α β : ℝ} (hβ : 0 < β) (hβα : β ≤ α) (hx : |x| ≤ 1) :
    |x| ^ α ≤ |x| ^ β := by
  by_cases hx0 : x = 0
  · subst hx0
    have hα : 0 < α := hβ.trans_le hβα
    simp [Real.zero_rpow hα.ne', Real.zero_rpow hβ.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hx0) hx hβα

/-- `IsSimplePointwiseHolderAt` is downward closed in positive exponents: if `0 < β ≤ α`, then
simple `α`-Hölder regularity implies simple `β`-Hölder regularity. -/
theorem IsSimplePointwiseHolderAt.mono {f : ℝ → ℝ} {α β t₀ : ℝ}
    (hf : IsSimplePointwiseHolderAt f α t₀) (hβ : 0 < β) (hβα : β ≤ α) :
    IsSimplePointwiseHolderAt f β t₀ := by
  obtain ⟨_, C, hC, h, hh, hbound⟩ := hf
  refine ⟨hβ, C, hC, min h 1, lt_min hh one_pos, fun t ht ↦ ?_⟩
  have hth : t ∈ Set.Ioo (t₀ - h) (t₀ + h) :=
    ⟨by linarith [ht.1, min_le_left h 1], by linarith [ht.2, min_le_left h 1]⟩
  have ht1 : |t - t₀| ≤ 1 := by
    rw [abs_sub_le_iff]
    constructor <;> linarith [ht.1, ht.2, min_le_right h 1]
  exact (hbound t hth).trans (mul_le_mul_of_nonneg_left (abs_rpow_le_of_le_one hβ hβα ht1) hC.le)

/-- Witnessing `IsSimplePointwiseHolderAt f α t₀` bounds `simplePointwiseHolderExponent f t₀`
from below by `ENNReal.ofReal α`. -/
theorem IsSimplePointwiseHolderAt.le_simplePointwiseHolderExponent {f : ℝ → ℝ} {α t₀ : ℝ}
    (hf : IsSimplePointwiseHolderAt f α t₀) :
    ENNReal.ofReal α ≤ simplePointwiseHolderExponent f t₀ :=
  le_sSup ⟨α, hf.pos, hf, rfl⟩

/-- Any positive real `β` strictly below `simplePointwiseHolderExponent f t₀` witnesses
`IsSimplePointwiseHolderAt f β t₀`. -/
theorem isSimplePointwiseHolderAt_of_lt_exponent {f : ℝ → ℝ} {β t₀ : ℝ} (hβ : 0 < β)
    (hlt : ENNReal.ofReal β < simplePointwiseHolderExponent f t₀) :
    IsSimplePointwiseHolderAt f β t₀ := by
  obtain ⟨a, ⟨α, hα, hf, rfl⟩, hba⟩ := lt_sSup_iff.mp hlt
  have hβα : β < α := (ENNReal.ofReal_lt_ofReal_iff hα).mp hba
  exact hf.mono hβ hβα.le

/-- Upper-bound characterization of `Real.simplePointwiseHolderExponent`. -/
theorem simplePointwiseHolderExponent_le_iff {f : ℝ → ℝ} {t₀ : ℝ} {a : ℝ≥0∞} :
    simplePointwiseHolderExponent f t₀ ≤ a ↔
      ∀ α > 0, IsSimplePointwiseHolderAt f α t₀ → ENNReal.ofReal α ≤ a := by
  refine ⟨fun h α hα hf ↦ hf.le_simplePointwiseHolderExponent.trans h, fun h ↦ sSup_le ?_⟩
  rintro b ⟨α, hα, hf, rfl⟩
  exact h α hα hf

private lemma eq_top_of_forall_gt_ofReal {x : ℝ≥0∞} {c : ℝ}
    (h : ∀ α : ℝ, c < α → ENNReal.ofReal α ≤ x) : x = ⊤ := by
  by_contra htop
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt htop
  let α : ℝ := max (n : ℝ) (c + 1)
  have hle : ENNReal.ofReal α ≤ x := h α (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  have hnat : (n : ℝ≥0∞) ≤ ENNReal.ofReal α := calc
    (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := (ENNReal.ofReal_natCast n).symm
    _ ≤ ENNReal.ofReal α := ENNReal.ofReal_le_ofReal (le_max_left (n : ℝ) (c + 1))
  exact not_lt_of_ge (hnat.trans hle) hn

/-- `simplePointwiseHolderExponent f t₀ = ⊤` if and only if `f` is simple pointwise `α`-Hölder
at `t₀` for all `α > 0`. -/
theorem simplePointwiseHolderExponent_eq_top_iff {f : ℝ → ℝ} {t₀ : ℝ} :
    simplePointwiseHolderExponent f t₀ = ⊤ ↔ ∀ α > 0, IsSimplePointwiseHolderAt f α t₀ := by
  constructor
  · intro h α hα
    exact isSimplePointwiseHolderAt_of_lt_exponent hα (h ▸ ENNReal.ofReal_lt_top)
  · intro h
    exact eq_top_of_forall_gt_ofReal (c := 0) fun α hα ↦
      (h α hα).le_simplePointwiseHolderExponent

/-- Simple pointwise `α`-Hölder regularity at `t₀` implies continuity at `t₀`. -/
theorem IsSimplePointwiseHolderAt.continuousAt {f : ℝ → ℝ} {α t₀ : ℝ}
    (hf : IsSimplePointwiseHolderAt f α t₀) : ContinuousAt f t₀ := by
  obtain ⟨hα, C, _, h, hh, hbound⟩ := hf
  have hIoo : Set.Ioo (t₀ - h) (t₀ + h) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hlim : Tendsto (fun t ↦ C * |t - t₀| ^ α) (𝓝 t₀) (𝓝 (C * |t₀ - t₀| ^ α)) :=
    ((continuous_id.sub continuous_const).abs.rpow_const fun _ ↦ Or.inr hα.le).const_mul C
      |>.continuousAt.tendsto
  rw [sub_self, abs_zero, Real.zero_rpow hα.ne', mul_zero] at hlim
  have hsub : Tendsto (fun t ↦ f t - f t₀) (𝓝 t₀) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun t ↦ abs_nonneg _)
      (mem_of_superset hIoo fun t ht ↦ hbound t ht) hlim
  rw [ContinuousAt]
  simpa using hsub.add_const (f t₀)

/-- If `f` is not continuous at `t₀`, then `simplePointwiseHolderExponent f t₀ = 0`. -/
theorem simplePointwiseHolderExponent_eq_zero_of_not_continuousAt {f : ℝ → ℝ} {t₀ : ℝ}
    (hnc : ¬ ContinuousAt f t₀) : simplePointwiseHolderExponent f t₀ = 0 := by
  rw [← nonpos_iff_eq_zero, simplePointwiseHolderExponent_le_iff]
  intro α _ hf
  exact (hnc hf.continuousAt).elim

/-! ### 3. Local Congruence, Eventually Constant Functions, and Algebraic Closure -/

/-- Local equality in a neighborhood of `t₀` preserves `IsSimplePointwiseHolderAt`. -/
theorem isSimplePointwiseHolderAt_congr {f g : ℝ → ℝ} {α t₀ : ℝ} (hfg : f =ᶠ[𝓝 t₀] g) :
    IsSimplePointwiseHolderAt f α t₀ ↔ IsSimplePointwiseHolderAt g α t₀ := by
  suffices ∀ {u v : ℝ → ℝ}, u =ᶠ[𝓝 t₀] v →
      IsSimplePointwiseHolderAt u α t₀ → IsSimplePointwiseHolderAt v α t₀ from
    ⟨this hfg, this hfg.symm⟩
  intro u v huv hu
  obtain ⟨hα, C, hC, h, hh, hbound⟩ := hu
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp huv
  have ht₀ : v t₀ = u t₀ := huv.eq_of_nhds.symm
  refine ⟨hα, C, hC, min h r, lt_min hh hr, fun t ht ↦ ?_⟩
  have hth : t ∈ Set.Ioo (t₀ - h) (t₀ + h) :=
    ⟨by linarith [ht.1, min_le_left h r], by linarith [ht.2, min_le_left h r]⟩
  have htr : dist t t₀ < r := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [ht.1, ht.2, min_le_right h r]
  have hvt : v t = u t := (hrsub htr).symm
  rw [hvt, ht₀]
  exact hbound t hth

/-- Local equality in a neighborhood of `t₀` preserves `simplePointwiseHolderExponent`. -/
theorem simplePointwiseHolderExponent_congr {f g : ℝ → ℝ} {t₀ : ℝ} (hfg : f =ᶠ[𝓝 t₀] g) :
    simplePointwiseHolderExponent f t₀ = simplePointwiseHolderExponent g t₀ := by
  simp only [simplePointwiseHolderExponent_def, isSimplePointwiseHolderAt_congr hfg]

/-- A function that is locally constant near `t₀` is simple pointwise `α`-Hölder at `t₀` for
every `α > 0`. -/
theorem isSimplePointwiseHolderAt_of_eventually_const {f : ℝ → ℝ} {t₀ c α : ℝ}
    (hf : f =ᶠ[𝓝 t₀] fun _ ↦ c) (hα : 0 < α) :
    IsSimplePointwiseHolderAt f α t₀ := by
  obtain ⟨h, hh, hsub⟩ := Metric.mem_nhds_iff.mp hf
  have ht₀ : f t₀ = c := hf.eq_of_nhds
  refine ⟨hα, 1, one_pos, h, hh, fun t ht ↦ ?_⟩
  have hth : dist t t₀ < h := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [ht.1, ht.2]
  have hft : f t = c := hsub hth
  rw [hft, ht₀, sub_self, abs_zero, one_mul]
  exact Real.rpow_nonneg (abs_nonneg _) α

end Real

/-- A function that is locally constant near `t₀` is pointwise `α`-Hölder at `t₀` for every
`α > 0`. -/
theorem MeasureTheory.isPointwiseHolderAt_of_eventually_const {f : ℝ → ℝ} {t₀ c α : ℝ}
    (hf : f =ᶠ[𝓝 t₀] fun _ ↦ c) (hα : 0 < α) :
    MeasureTheory.IsPointwiseHolderAt f α t₀ :=
  (MeasureTheory.isPointwiseHolderAt_const (c := c) (x₀ := t₀) hα).congr_of_eventuallyEq hf

/-- If `f` is eventually constant in a neighborhood of `t₀`, then its simple pointwise Hölder
exponent at `t₀` is `⊤`. -/
theorem Real.simplePointwiseHolderExponent_eq_top_of_eventually_const {f : ℝ → ℝ} {t₀ c : ℝ}
    (hf : f =ᶠ[𝓝 t₀] fun _ ↦ c) :
    Real.simplePointwiseHolderExponent f t₀ = ⊤ :=
  Real.simplePointwiseHolderExponent_eq_top_iff.mpr fun _ hα ↦
    Real.isSimplePointwiseHolderAt_of_eventually_const hf hα

/-- If `f` is eventually constant in a neighborhood of `t₀`, then its polynomial pointwise Hölder
exponent at `t₀` is `⊤`. -/
theorem MeasureTheory.pointwiseHolderExponent_eq_top_of_eventually_const {f : ℝ → ℝ} {t₀ c : ℝ}
    (hf : f =ᶠ[𝓝 t₀] fun _ ↦ c) :
    MeasureTheory.pointwiseHolderExponent f t₀ = ⊤ :=
  (MeasureTheory.pointwiseHolderExponent_congr hf).trans
    (MeasureTheory.pointwiseHolderExponent_const c t₀)

namespace Real

/-- Any constant function is simple pointwise `α`-Hölder at `t₀` whenever `0 < α`. -/
theorem isSimplePointwiseHolderAt_const {c α t₀ : ℝ} :
    IsSimplePointwiseHolderAt (fun _ ↦ c) α t₀ ↔ 0 < α :=
  ⟨IsSimplePointwiseHolderAt.pos, isSimplePointwiseHolderAt_of_eventually_const EventuallyEq.rfl⟩

/-- Every constant function has simple pointwise Hölder exponent `⊤`. -/
@[simp]
theorem simplePointwiseHolderExponent_const (c t₀ : ℝ) :
    simplePointwiseHolderExponent (fun _ ↦ c) t₀ = ⊤ :=
  simplePointwiseHolderExponent_eq_top_of_eventually_const EventuallyEq.rfl

/-- Sum closure for `IsSimplePointwiseHolderAt`. -/
theorem IsSimplePointwiseHolderAt.add {f g : ℝ → ℝ} {α t₀ : ℝ}
    (hf : IsSimplePointwiseHolderAt f α t₀) (hg : IsSimplePointwiseHolderAt g α t₀) :
    IsSimplePointwiseHolderAt (f + g) α t₀ := by
  obtain ⟨hα, C₁, hC₁, h₁, hh₁, hb₁⟩ := hf
  obtain ⟨_, C₂, hC₂, h₂, hh₂, hb₂⟩ := hg
  refine ⟨hα, C₁ + C₂, add_pos hC₁ hC₂, min h₁ h₂, lt_min hh₁ hh₂, fun t ht ↦ ?_⟩
  have ht₁ : t ∈ Set.Ioo (t₀ - h₁) (t₀ + h₁) :=
    ⟨by linarith [ht.1, min_le_left h₁ h₂], by linarith [ht.2, min_le_left h₁ h₂]⟩
  have ht₂ : t ∈ Set.Ioo (t₀ - h₂) (t₀ + h₂) :=
    ⟨by linarith [ht.1, min_le_right h₁ h₂], by linarith [ht.2, min_le_right h₁ h₂]⟩
  calc
    |(f + g) t - (f + g) t₀| = |(f t - f t₀) + (g t - g t₀)| := by simp [Pi.add_apply]; ring_nf
    _ ≤ |f t - f t₀| + |g t - g t₀| := abs_add_le _ _
    _ ≤ C₁ * |t - t₀| ^ α + C₂ * |t - t₀| ^ α := add_le_add (hb₁ t ht₁) (hb₂ t ht₂)
    _ = (C₁ + C₂) * |t - t₀| ^ α := by ring

/-- Negation closure for `IsSimplePointwiseHolderAt`. -/
theorem IsSimplePointwiseHolderAt.neg {f : ℝ → ℝ} {α t₀ : ℝ}
    (hf : IsSimplePointwiseHolderAt f α t₀) :
    IsSimplePointwiseHolderAt (-f) α t₀ := by
  obtain ⟨hα, C, hC, h, hh, hb⟩ := hf
  refine ⟨hα, C, hC, h, hh, fun t ht ↦ ?_⟩
  have heq : (-f) t - (-f) t₀ = -(f t - f t₀) := by simp only [Pi.neg_apply]; ring
  rw [heq, abs_neg]
  exact hb t ht

/-- Negation invariance for `IsSimplePointwiseHolderAt`. -/
@[grind =]
theorem isSimplePointwiseHolderAt_neg_iff {f : ℝ → ℝ} {α t₀ : ℝ} :
    IsSimplePointwiseHolderAt (-f) α t₀ ↔ IsSimplePointwiseHolderAt f α t₀ :=
  ⟨fun h ↦ by simpa using h.neg, IsSimplePointwiseHolderAt.neg⟩

/-- Subtraction closure for `IsSimplePointwiseHolderAt`. -/
theorem IsSimplePointwiseHolderAt.sub {f g : ℝ → ℝ} {α t₀ : ℝ}
    (hf : IsSimplePointwiseHolderAt f α t₀) (hg : IsSimplePointwiseHolderAt g α t₀) :
    IsSimplePointwiseHolderAt (f - g) α t₀ := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Scalar-multiple closure for `IsSimplePointwiseHolderAt`. -/
theorem IsSimplePointwiseHolderAt.const_mul {f : ℝ → ℝ} {α t₀ : ℝ} (c : ℝ)
    (hf : IsSimplePointwiseHolderAt f α t₀) :
    IsSimplePointwiseHolderAt (fun t ↦ c * f t) α t₀ := by
  obtain ⟨hα, C, hC, h, hh, hb⟩ := hf
  refine ⟨hα, (|c| + 1) * C, by positivity, h, hh, fun t ht ↦ ?_⟩
  calc
    |c * f t - c * f t₀| = |c| * |f t - f t₀| := by rw [← mul_sub, abs_mul]
    _ ≤ (|c| + 1) * (C * |t - t₀| ^ α) :=
      mul_le_mul (by linarith) (hb t ht) (abs_nonneg _) (by positivity)
    _ = ((|c| + 1) * C) * |t - t₀| ^ α := by ring

/-- Lower bound on the simple pointwise Hölder exponent of a sum. -/
theorem le_simplePointwiseHolderExponent_add (f g : ℝ → ℝ) (t₀ : ℝ) :
    min (simplePointwiseHolderExponent f t₀) (simplePointwiseHolderExponent g t₀) ≤
      simplePointwiseHolderExponent (f + g) t₀ := by
  refine ENNReal.le_of_forall_pos_nnreal_lt fun r hr hlt ↦ ?_
  have hpos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
  have hr_eq : ENNReal.ofReal (r : ℝ) = (r : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
  rw [← hr_eq] at hlt ⊢
  have hf := isSimplePointwiseHolderAt_of_lt_exponent hpos (hlt.trans_le (min_le_left _ _))
  have hg := isSimplePointwiseHolderAt_of_lt_exponent hpos (hlt.trans_le (min_le_right _ _))
  exact (hf.add hg).le_simplePointwiseHolderExponent

/-- Negation preserves the simple pointwise Hölder exponent. -/
@[simp, grind =]
theorem simplePointwiseHolderExponent_neg (f : ℝ → ℝ) (t₀ : ℝ) :
    simplePointwiseHolderExponent (-f) t₀ = simplePointwiseHolderExponent f t₀ := by
  simp only [simplePointwiseHolderExponent_def, isSimplePointwiseHolderAt_neg_iff]

/-! ### 4. Differentiability Bridges and Low-Order Collapse -/

/-- A function differentiable at `t₀` is simple pointwise `1`-Hölder at `t₀`. -/
theorem isSimplePointwiseHolderAt_one_of_hasDerivAt {f : ℝ → ℝ} {d t₀ : ℝ}
    (hf : HasDerivAt f d t₀) : IsSimplePointwiseHolderAt f 1 t₀ := by
  have hiso := hf.isLittleO.bound one_pos
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp hiso
  refine ⟨one_pos, |d| + 1, by positivity, r, hr, fun t ht ↦ ?_⟩
  have htr : dist t t₀ < r := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [ht.1, ht.2]
  have hrem : |f t - f t₀ - d * (t - t₀)| ≤ 1 * |t - t₀| := by
    simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using hrsub htr
  rw [Real.rpow_one]
  calc
    |f t - f t₀| = |(f t - f t₀ - d * (t - t₀)) + d * (t - t₀)| := by ring_nf
    _ ≤ |f t - f t₀ - d * (t - t₀)| + |d * (t - t₀)| := abs_add_le _ _
    _ ≤ 1 * |t - t₀| + |d| * |t - t₀| := add_le_add hrem (by rw [abs_mul])
    _ = (|d| + 1) * |t - t₀| := by ring

/-- Differentiability at `t₀` implies `1 ≤ simplePointwiseHolderExponent f t₀`. -/
theorem one_le_simplePointwiseHolderExponent_of_hasDerivAt {f : ℝ → ℝ} {d t₀ : ℝ}
    (hf : HasDerivAt f d t₀) : (1 : ℝ≥0∞) ≤ simplePointwiseHolderExponent f t₀ := by
  simpa using (isSimplePointwiseHolderAt_one_of_hasDerivAt hf).le_simplePointwiseHolderExponent

end Real

/-- Differentiability at `t₀` implies `1 ≤ MeasureTheory.pointwiseHolderExponent f t₀`. -/
theorem MeasureTheory.one_le_pointwiseHolderExponent_of_hasDerivAt {f : ℝ → ℝ} {d t₀ : ℝ}
    (hf : HasDerivAt f d t₀) : (1 : ℝ≥0∞) ≤ MeasureTheory.pointwiseHolderExponent f t₀ :=
  (Real.one_le_simplePointwiseHolderExponent_of_hasDerivAt hf).trans
    (Real.simplePointwiseHolderExponent_le_pointwiseHolderExponent f t₀)

/-- If `MeasureTheory.IsPointwiseHolderAt f α t₀` with `1 < α`, then `f` is differentiable at
`t₀` with derivative equal to the linear coefficient of any centered witnessing polynomial. -/
theorem MeasureTheory.IsPointwiseHolderAt.hasDerivAt_of_one_lt {f : ℝ → ℝ} {α t₀ : ℝ}
    (hα : 1 < α) (hf : MeasureTheory.IsPointwiseHolderAt f α t₀) :
    ∃ d : ℝ, HasDerivAt f d t₀ := by
  obtain ⟨_, C, _, h, hh, P, _, hbound⟩ :=
    MeasureTheory.isPointwiseHolderAt_iff_centered.mp hf
  refine ⟨P.coeff 1, ?_⟩
  have h0 : P.coeff 0 = f t₀ :=
    MeasureTheory.IsPointwiseHolderAt.coeff_zero_eq (by linarith) hh hbound
  have hIoo : Set.Ioo (t₀ - h) (t₀ + h) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hP_hasDeriv : HasDerivAt (fun t ↦ P.eval (t - t₀)) (P.coeff 1) t₀ := by
    have hsub : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ := (hasDerivAt_id' t₀).sub_const t₀
    have hpoly : HasDerivAt (fun x : ℝ ↦ P.eval x) (P.derivative.eval (t₀ - t₀)) (t₀ - t₀) :=
      P.hasDerivAt (t₀ - t₀)
    have hcomp : HasDerivAt (fun t : ℝ ↦ P.eval (t - t₀))
        ((1 : ℝ) • P.derivative.eval (t₀ - t₀)) t₀ :=
      hpoly.scomp_of_eq t₀ hsub rfl
    simpa [smul_eq_mul, sub_self, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_derivative] using hcomp
  have hP_rem : (fun t ↦ P.eval (t - t₀) - P.eval 0 - (t - t₀) * P.coeff 1) =o[𝓝 t₀]
      fun t ↦ t - t₀ := by
    simpa [sub_self, smul_eq_mul] using hP_hasDeriv.isLittleO
  have hrem_err : (fun t ↦ f t - P.eval (t - t₀)) =o[𝓝 t₀] fun t ↦ t - t₀ := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hlim : Tendsto (fun t : ℝ ↦ C * |t - t₀| ^ (α - 1)) (𝓝 t₀)
        (𝓝 (C * |t₀ - t₀| ^ (α - 1))) :=
      ((continuous_id.sub continuous_const).abs.rpow_const fun _ ↦ Or.inr (by linarith)).const_mul
        C |>.continuousAt.tendsto
    rw [sub_self, abs_zero, Real.zero_rpow (by linarith), mul_zero] at hlim
    filter_upwards [hIoo, hlim (Iio_mem_nhds hε)] with t ht hCsmall
    have ht1 : |t - t₀| ^ α = |t - t₀| ^ (α - 1) * |t - t₀| := by
      by_cases htt₀ : t = t₀
      · subst htt₀; simp [Real.zero_rpow (by linarith : α ≠ 0)]
      · have hpos : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr htt₀)
        conv_lhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
    calc
      ‖f t - P.eval (t - t₀)‖ = |f t - P.eval (t - t₀)| := Real.norm_eq_abs _
      _ ≤ C * |t - t₀| ^ α := hbound t ht
      _ = (C * |t - t₀| ^ (α - 1)) * |t - t₀| := by rw [ht1]; ring
      _ ≤ ε * ‖t - t₀‖ := by
        rw [Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hCsmall.le (abs_nonneg _)
  have hsum : (fun t ↦ f t - f t₀ - (t - t₀) * P.coeff 1) =o[𝓝 t₀] fun t ↦ t - t₀ := by
    have heq : (fun t ↦ f t - f t₀ - (t - t₀) * P.coeff 1) =
        (fun t ↦ (f t - P.eval (t - t₀)) +
          (P.eval (t - t₀) - P.eval 0 - (t - t₀) * P.coeff 1)) := by
      ext t
      rw [← Polynomial.coeff_zero_eq_eval_zero P, h0]
      ring
    rw [heq]
    exact hrem_err.add hP_rem
  simpa [hasDerivAt_iff_isLittleO, smul_eq_mul] using hsum

namespace Real

/-- If `IsSimplePointwiseHolderAt f α t₀` with `1 < α`, then `f` has derivative `0` at `t₀`. -/
theorem IsSimplePointwiseHolderAt.hasDerivAt_zero_of_one_lt {f : ℝ → ℝ} {α t₀ : ℝ}
    (hα : 1 < α) (hf : IsSimplePointwiseHolderAt f α t₀) : HasDerivAt f 0 t₀ := by
  obtain ⟨_, C, _, h, hh, hbound⟩ := hf
  have hIoo : Set.Ioo (t₀ - h) (t₀ + h) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hlim : Tendsto (fun t : ℝ ↦ C * |t - t₀| ^ (α - 1)) (𝓝 t₀)
      (𝓝 (C * |t₀ - t₀| ^ (α - 1))) :=
    ((continuous_id.sub continuous_const).abs.rpow_const fun _ ↦ Or.inr (by linarith)).const_mul C
      |>.continuousAt.tendsto
  rw [sub_self, abs_zero, Real.zero_rpow (by linarith), mul_zero] at hlim
  filter_upwards [hIoo, hlim (Iio_mem_nhds hε)] with t ht hCsmall
  have ht1 : |t - t₀| ^ α = |t - t₀| ^ (α - 1) * |t - t₀| := by
    by_cases htt₀ : t = t₀
    · subst htt₀; simp [Real.zero_rpow (by linarith : α ≠ 0)]
    · have hpos : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr htt₀)
      conv_lhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
  calc
    ‖f t - f t₀ - (t - t₀) • (0 : ℝ)‖ = |f t - f t₀| := by simp [Real.norm_eq_abs]
    _ ≤ C * |t - t₀| ^ α := hbound t ht
    _ = (C * |t - t₀| ^ (α - 1)) * |t - t₀| := by rw [ht1]; ring
    _ ≤ ε * ‖t - t₀‖ := by
      rw [Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hCsmall.le (abs_nonneg _)

/-- If `f` is differentiable at `t₀` with nonzero derivative `d ≠ 0`, then its simple pointwise
Hölder exponent at `t₀` equals `1`. -/
theorem simplePointwiseHolderExponent_eq_one_of_hasDerivAt {f : ℝ → ℝ} {d t₀ : ℝ}
    (hf : HasDerivAt f d t₀) (hd : d ≠ 0) :
    simplePointwiseHolderExponent f t₀ = 1 := by
  refine le_antisymm ?_ (one_le_simplePointwiseHolderExponent_of_hasDerivAt hf)
  rw [simplePointwiseHolderExponent_le_iff]
  intro α _ hsimple
  by_contra hgt
  have h1α : 1 < α := by
    by_contra hle
    exact hgt (by simpa using ENNReal.ofReal_le_ofReal (le_of_not_gt hle))
  have hzero : HasDerivAt f 0 t₀ := hsimple.hasDerivAt_zero_of_one_lt h1α
  exact hd (hf.unique hzero)

end Real

/-- If `1 < MeasureTheory.pointwiseHolderExponent f t₀`, then `f` is differentiable at `t₀`. -/
theorem MeasureTheory.differentiableAt_of_one_lt_pointwiseHolderExponent {f : ℝ → ℝ} {t₀ : ℝ}
    (hlt : (1 : ℝ≥0∞) < MeasureTheory.pointwiseHolderExponent f t₀) :
    DifferentiableAt ℝ f t₀ := by
  obtain ⟨h, hh, hf⟩ := MeasureTheory.exists_isPointwiseHolderAt_of_lt_pointwiseHolderExponent hlt
  have h1h : 1 < h := by
    by_contra! hle
    exact hh.not_ge (by simpa using ENNReal.ofReal_le_ofReal hle)
  exact hf.differentiableAt h1h

namespace Real

/-- Whenever `simplePointwiseHolderExponent f t₀ < 1`, both pointwise Hölder exponents coincide. -/
theorem pointwiseHolderExponent_eq_simplePointwiseHolderExponent_of_lt_one {f : ℝ → ℝ} {t₀ : ℝ}
    (hlt : simplePointwiseHolderExponent f t₀ < 1) :
    MeasureTheory.pointwiseHolderExponent f t₀ = simplePointwiseHolderExponent f t₀ := by
  refine le_antisymm ?_ (simplePointwiseHolderExponent_le_pointwiseHolderExponent f t₀)
  rw [MeasureTheory.pointwiseHolderExponent_le_iff]
  intro α _ hf
  by_cases hα1 : α ≤ 1
  · exact (hf.isSimplePointwiseHolderAt_of_le_one hα1).le_simplePointwiseHolderExponent
  · have h1 : IsSimplePointwiseHolderAt f 1 t₀ :=
      (hf.antitone one_pos (le_of_not_ge hα1)).isSimplePointwiseHolderAt_of_le_one le_rfl
    exact False.elim (not_le_of_gt hlt (by simpa using h1.le_simplePointwiseHolderExponent))

/-- Whenever `MeasureTheory.pointwiseHolderExponent f t₀ ≤ 1`, both pointwise Hölder exponents
coincide. -/
theorem pointwiseHolderExponent_eq_simplePointwiseHolderExponent_of_le_one {f : ℝ → ℝ} {t₀ : ℝ}
    (hle : MeasureTheory.pointwiseHolderExponent f t₀ ≤ 1) :
    MeasureTheory.pointwiseHolderExponent f t₀ = simplePointwiseHolderExponent f t₀ := by
  rcases eq_or_lt_of_le hle with h1 | hlt
  · rw [h1]
    refine le_antisymm ?_ (by simpa [h1] using
      simplePointwiseHolderExponent_le_pointwiseHolderExponent f t₀)
    refine ENNReal.le_of_forall_pos_nnreal_lt fun r hr hrl ↦ ?_
    have hr_lt : (r : ℝ) < 1 := NNReal.coe_lt_one.mpr (ENNReal.coe_lt_one_iff.mp hrl)
    have hpos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
    have hf : MeasureTheory.IsPointwiseHolderAt f (r : ℝ) t₀ :=
      MeasureTheory.isPointwiseHolderAt_of_lt_pointwiseHolderExponent hpos
        (by simpa [h1] using hrl)
    simpa using (hf.isSimplePointwiseHolderAt_of_le_one hr_lt.le).le_simplePointwiseHolderExponent
  · have hsimple_lt : simplePointwiseHolderExponent f t₀ < 1 :=
      (simplePointwiseHolderExponent_le_pointwiseHolderExponent f t₀).trans_lt hlt
    exact pointwiseHolderExponent_eq_simplePointwiseHolderExponent_of_lt_one hsimple_lt

end Real

/-! ### 5. The Polynomial-Reduction Theorem and Level-Set Identities -/

namespace MeasureTheory

/-- If `P` approximates `f` near `t₀` to order `α > P.natDegree` and its coefficients of indices
`1 ≤ i < j` vanish while `P.coeff 0 = f t₀`, then the punctured `j`-th difference quotient
`(f t - f t₀) / (t - t₀) ^ j` tends to `P.coeff j` as `t → t₀`, `t ≠ t₀`. -/
theorem IsPointwiseHolderAt.tendsto_div_pow_sub_of_coeff_eq_zero {f : ℝ → ℝ}
    {α t₀ C h : ℝ} {P : Polynomial ℝ} {j : ℕ}
    (hh : 0 < h) (hPdeg : (P.natDegree : ℝ) < α)
    (hbound : ∀ t ∈ Set.Ioo (t₀ - h) (t₀ + h), |f t - P.eval (t - t₀)| ≤ C * |t - t₀| ^ α)
    (hj1 : 1 ≤ j) (hjdeg : j ≤ P.natDegree) (h0 : P.coeff 0 = f t₀)
    (hprev : ∀ i : ℕ, 1 ≤ i → i < j → P.coeff i = 0) :
    Tendsto (fun t ↦ (f t - f t₀) / (t - t₀) ^ j) (𝓝[≠] t₀) (𝓝 (P.coeff j)) := by
  have hjα : (j : ℝ) < α := lt_of_le_of_lt (Nat.cast_le.mpr hjdeg) hPdeg
  have hαj_pos : 0 < α - (j : ℝ) := sub_pos.mpr hjα
  have hP_decomp : ∀ t : ℝ, P.eval (t - t₀) =
      f t₀ + P.coeff j * (t - t₀) ^ j +
        ∑ i ∈ Finset.Ico (j + 1) (P.natDegree + 1), P.coeff i * (t - t₀) ^ i := by
    intro t
    rw [Polynomial.eval_eq_sum_range (t - t₀)]
    have hsplit1 := Finset.sum_range_add_sum_Ico (fun i ↦ P.coeff i * (t - t₀) ^ i)
      (by omega : j + 1 ≤ P.natDegree + 1)
    rw [← hsplit1, Finset.sum_range_succ]
    have hrange_j : ∑ i ∈ Finset.range j, P.coeff i * (t - t₀) ^ i = f t₀ := by
      rw [Finset.sum_eq_single 0]
      · simp [h0]
      · intro i hi hi0
        have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
        have hij : i < j := Finset.mem_range.mp hi
        simp [hprev i hi1 hij]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
    rw [hrange_j]
  let tail : ℝ → ℝ := fun t ↦
    ∑ i ∈ Finset.Ico (j + 1) (P.natDegree + 1), P.coeff i * (t - t₀) ^ (i - j)
  have h_eq_on : ∀ t : ℝ, t ≠ t₀ →
      (f t - f t₀) / (t - t₀) ^ j - P.coeff j =
        (f t - P.eval (t - t₀)) / (t - t₀) ^ j + tail t := by
    intro t htt₀
    have hpow_ne : (t - t₀) ^ j ≠ 0 := pow_ne_zero j (sub_ne_zero.mpr htt₀)
    have htail_mul : (t - t₀) ^ j * tail t =
        ∑ i ∈ Finset.Ico (j + 1) (P.natDegree + 1), P.coeff i * (t - t₀) ^ i := by
      simp only [tail, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : j + 1 ≤ i := (Finset.mem_Ico.mp hi).1
      calc
        (t - t₀) ^ j * (P.coeff i * (t - t₀) ^ (i - j))
            = P.coeff i * ((t - t₀) ^ j * (t - t₀) ^ (i - j)) := by ring
        _ = P.coeff i * (t - t₀) ^ (j + (i - j)) := by rw [← pow_add]
        _ = P.coeff i * (t - t₀) ^ i := by rw [Nat.add_sub_cancel' (by omega)]
    have hP_eval := hP_decomp t
    field_simp [hpow_ne]
    linear_combination -htail_mul + hP_eval
  have hrem_tendsto :
      Tendsto (fun t ↦ (f t - P.eval (t - t₀)) / (t - t₀) ^ j) (𝓝[≠] t₀) (𝓝 0) := by
    have hIoo : Set.Ioo (t₀ - h) (t₀ + h) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
    have hC_lim : Tendsto (fun t : ℝ ↦ C * |t - t₀| ^ (α - (j : ℝ))) (𝓝[≠] t₀) (𝓝 0) := by
      have hcont : Tendsto (fun t : ℝ ↦ C * |t - t₀| ^ (α - (j : ℝ))) (𝓝 t₀)
          (𝓝 (C * |t₀ - t₀| ^ (α - (j : ℝ)))) :=
        ((continuous_id.sub continuous_const).abs.rpow_const
          fun _ ↦ Or.inr hαj_pos.le).const_mul C |>.continuousAt.tendsto
      rw [sub_self, abs_zero, Real.zero_rpow hαj_pos.ne', mul_zero] at hcont
      exact tendsto_nhdsWithin_of_tendsto_nhds hcont
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hC_lim
    filter_upwards [mem_nhdsWithin_of_mem_nhds hIoo, self_mem_nhdsWithin] with t ht htt₀
    have hne : t ≠ t₀ := htt₀
    have habs_pos : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr hne)
    rw [Real.norm_eq_abs, abs_div, abs_pow]
    have hdiv_rpow : |t - t₀| ^ α / |t - t₀| ^ j = |t - t₀| ^ (α - (j : ℝ)) := by
      rw [← Real.rpow_natCast |t - t₀| j, ← Real.rpow_sub habs_pos]
    calc
      |f t - P.eval (t - t₀)| / |t - t₀| ^ j
          ≤ (C * |t - t₀| ^ α) / |t - t₀| ^ j :=
        div_le_div_of_nonneg_right (hbound t ht) (pow_nonneg (abs_nonneg _) j)
      _ = C * (|t - t₀| ^ α / |t - t₀| ^ j) := by ring
      _ = C * |t - t₀| ^ (α - (j : ℝ)) := by rw [hdiv_rpow]
  have htail_tendsto : Tendsto tail (𝓝[≠] t₀) (𝓝 0) := by
    have hterm : ∀ i ∈ Finset.Ico (j + 1) (P.natDegree + 1),
        Tendsto (fun t ↦ P.coeff i * (t - t₀) ^ (i - j)) (𝓝[≠] t₀) (𝓝 0) := by
      intro i hi
      have hij : j + 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hcont : Tendsto (fun t : ℝ ↦ P.coeff i * (t - t₀) ^ (i - j)) (𝓝 t₀)
          (𝓝 (P.coeff i * (t₀ - t₀) ^ (i - j))) :=
        ((continuous_id.sub continuous_const).pow (i - j)).const_mul _ |>.continuousAt.tendsto
      rw [sub_self, zero_pow (by omega), mul_zero] at hcont
      exact tendsto_nhdsWithin_of_tendsto_nhds hcont
    have hsum_tendsto : ∀ s : Finset ℕ,
        (∀ i ∈ s, Tendsto (fun t ↦ P.coeff i * (t - t₀) ^ (i - j)) (𝓝[≠] t₀) (𝓝 0)) →
        Tendsto (fun t ↦ ∑ i ∈ s, P.coeff i * (t - t₀) ^ (i - j)) (𝓝[≠] t₀) (𝓝 0) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        simp
      | insert a s ha ih =>
        intro hs
        simp only [Finset.sum_insert ha]
        rw [← add_zero (0 : ℝ)]
        exact (hs a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
    exact hsum_tendsto (Finset.Ico (j + 1) (P.natDegree + 1)) hterm
  have hsub_tendsto : Tendsto (fun t ↦ (f t - f t₀) / (t - t₀) ^ j - P.coeff j)
      (𝓝[≠] t₀) (𝓝 0) := by
    have hsum := hrem_tendsto.add htail_tendsto
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (h_eq_on t ht).symm
  simpa using hsub_tendsto.add_const (P.coeff j)

/-- Under the no-nonzero-quotient-limit hypothesis at `t₀`, polynomial pointwise `α`-Hölder
regularity collapses to simple pointwise `α`-Hölder regularity. -/
theorem IsPointwiseHolderAt.isSimplePointwiseHolderAt_of_no_nonzero_limit {f : ℝ → ℝ} {α t₀ : ℝ}
    (hlim : ∀ k : ℕ, 1 ≤ k → ∀ L : ℝ, L ≠ 0 →
      ¬ Tendsto (fun t ↦ (f t - f t₀) / (t - t₀) ^ k) (nhdsWithin t₀ {t₀}ᶜ) (nhds L))
    (hf : IsPointwiseHolderAt f α t₀) :
    Real.IsSimplePointwiseHolderAt f α t₀ := by
  obtain ⟨hα, C, hC, h, hh, P, hPdeg, hbound⟩ := isPointwiseHolderAt_iff_centered.mp hf
  have h0 : P.coeff 0 = f t₀ := IsPointwiseHolderAt.coeff_zero_eq hα hh hbound
  have hcoeff_zero : ∀ j : ℕ, 1 ≤ j → P.coeff j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj1
      by_cases hjdeg : j ≤ P.natDegree
      · by_contra hne
        have htend := IsPointwiseHolderAt.tendsto_div_pow_sub_of_coeff_eq_zero
          hh hPdeg hbound hj1 hjdeg h0 (fun i hi1 hij ↦ ih i hij hi1)
        exact hlim j hj1 (P.coeff j) hne htend
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hjdeg)
  have hP_const : P = Polynomial.C (f t₀) := by
    ext k
    cases k with
    | zero => simp [h0]
    | succ m => simp [hcoeff_zero (m + 1) (by omega)]
  refine ⟨hα, C, hC, h, hh, fun t ht ↦ ?_⟩
  simpa [hP_const, Polynomial.eval_C] using hbound t ht

end MeasureTheory

namespace Real

/-- **Polynomial-reduction theorem for pointwise Hölder exponents**: if for every integer `k ≥ 1`
the punctured difference quotient `(f t - f t₀) / (t - t₀) ^ k` has no nonzero finite limit as
`t → t₀`, then the polynomial pointwise Hölder exponent equals the simple pointwise Hölder
exponent at `t₀`. -/
theorem pointwiseHolderExponent_eq_simplePointwiseHolderExponent_of_no_nonzero_limit
    {f : ℝ → ℝ} {t₀ : ℝ}
    (hlim : ∀ k : ℕ, 1 ≤ k → ∀ L : ℝ, L ≠ 0 →
      ¬ Tendsto (fun t ↦ (f t - f t₀) / (t - t₀) ^ k) (nhdsWithin t₀ {t₀}ᶜ) (nhds L)) :
    MeasureTheory.pointwiseHolderExponent f t₀ = simplePointwiseHolderExponent f t₀ := by
  refine le_antisymm ?_ (simplePointwiseHolderExponent_le_pointwiseHolderExponent f t₀)
  rw [MeasureTheory.pointwiseHolderExponent_le_iff]
  intro α _ hf
  exact (hf.isSimplePointwiseHolderAt_of_no_nonzero_limit hlim).le_simplePointwiseHolderExponent

/-- For negative `α`, `pointwiseHolderLevelSet f α` is empty. -/
theorem pointwiseHolderLevelSet_eq_empty_of_neg {f : ℝ → ℝ} {α : ℝ} (hα : α < 0) :
    pointwiseHolderLevelSet f α = ∅ := by
  ext t
  simp only [mem_pointwiseHolderLevelSet, mem_empty_iff_false, iff_false]
  intro heq
  have hnonneg : (0 : EReal) ≤ (MeasureTheory.pointwiseHolderExponent f t : EReal) :=
    EReal.coe_ennreal_nonneg _
  rw [heq] at hnonneg
  exact not_lt_of_ge hnonneg (EReal.coe_lt_coe_iff.mpr hα)

/-- For negative `α`, `simplePointwiseHolderLevelSet f α` is empty. -/
theorem simplePointwiseHolderLevelSet_eq_empty_of_neg {f : ℝ → ℝ} {α : ℝ} (hα : α < 0) :
    simplePointwiseHolderLevelSet f α = ∅ := by
  ext t
  simp only [mem_simplePointwiseHolderLevelSet, mem_empty_iff_false, iff_false]
  intro heq
  have hnonneg : (0 : EReal) ≤ (simplePointwiseHolderExponent f t : EReal) :=
    EReal.coe_ennreal_nonneg _
  rw [heq] at hnonneg
  exact not_lt_of_ge hnonneg (EReal.coe_lt_coe_iff.mpr hα)

/-- For `0 ≤ α`, membership in `pointwiseHolderLevelSet f α` is equivalent to
`MeasureTheory.pointwiseHolderExponent f t = ENNReal.ofReal α`. -/
theorem mem_pointwiseHolderLevelSet_iff_of_nonneg {f : ℝ → ℝ} {α t : ℝ} (hα : 0 ≤ α) :
    t ∈ pointwiseHolderLevelSet f α ↔
      MeasureTheory.pointwiseHolderExponent f t = ENNReal.ofReal α := by
  rw [mem_pointwiseHolderLevelSet, ← EReal.coe_ennreal_eq_coe_ennreal_iff,
    EReal.coe_ennreal_ofReal, max_eq_left hα]

/-- For `0 ≤ α`, membership in `simplePointwiseHolderLevelSet f α` is equivalent to
`simplePointwiseHolderExponent f t = ENNReal.ofReal α`. -/
theorem mem_simplePointwiseHolderLevelSet_iff_of_nonneg {f : ℝ → ℝ} {α t : ℝ} (hα : 0 ≤ α) :
    t ∈ simplePointwiseHolderLevelSet f α ↔
      simplePointwiseHolderExponent f t = ENNReal.ofReal α := by
  rw [mem_simplePointwiseHolderLevelSet, ← EReal.coe_ennreal_eq_coe_ennreal_iff,
    EReal.coe_ennreal_ofReal, max_eq_left hα]

/-- Below exponent `1`, the polynomial and simple pointwise Hölder level sets coincide
unconditionally. -/
theorem pointwiseHolderLevelSet_eq_simplePointwiseHolderLevelSet_of_lt_one {f : ℝ → ℝ} {α : ℝ}
    (hα : α < 1) :
    pointwiseHolderLevelSet f α = simplePointwiseHolderLevelSet f α := by
  by_cases hneg : α < 0
  · rw [pointwiseHolderLevelSet_eq_empty_of_neg hneg,
      simplePointwiseHolderLevelSet_eq_empty_of_neg hneg]
  · have hnonneg : 0 ≤ α := le_of_not_gt hneg
    ext t
    rw [mem_pointwiseHolderLevelSet_iff_of_nonneg hnonneg,
      mem_simplePointwiseHolderLevelSet_iff_of_nonneg hnonneg]
    have hlt1 : ENNReal.ofReal α < 1 := by
      simpa using ENNReal.ofReal_lt_ofReal_iff one_pos |>.mpr hα
    constructor
    · intro h
      have hle : MeasureTheory.pointwiseHolderExponent f t ≤ 1 := h ▸ hlt1.le
      rwa [← pointwiseHolderExponent_eq_simplePointwiseHolderExponent_of_le_one hle]
    · intro h
      have hlt : simplePointwiseHolderExponent f t < 1 := h ▸ hlt1
      rwa [pointwiseHolderExponent_eq_simplePointwiseHolderExponent_of_lt_one hlt]

end Real

/-! ### 6. Polynomials and Concrete Nontrivial Witnesses -/

namespace MeasureTheory

/-- Every polynomial function `t ↦ Q.eval t` has polynomial pointwise Hölder exponent `⊤` at
every basepoint `t₀ : ℝ`. -/
theorem pointwiseHolderExponent_polynomial (Q : Polynomial ℝ) (t₀ : ℝ) :
    pointwiseHolderExponent (fun t ↦ Q.eval t) t₀ = ⊤ := by
  have hcd : ContDiff ℝ ⊤ (fun t : ℝ ↦ Q.eval t) := by
    have heq : (fun t : ℝ ↦ Q.eval t) =
        fun t : ℝ ↦ ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * t ^ i :=
      funext fun t ↦ Polynomial.eval_eq_sum_range t
    rw [heq]
    exact ContDiff.sum fun i _ ↦ contDiff_const.mul ((contDiff_id (𝕜 := ℝ) (n := ⊤)).pow i)
  exact ContDiffOn.pointwiseHolderExponent_eq_top
    (hcd.contDiffOn (s := Metric.ball t₀ 1)) one_pos

/-- For every `t₀ : ℝ`, the quadratic function `t ↦ t ^ 2` has polynomial pointwise Hölder
exponent `⊤` at `t₀`. -/
theorem pointwiseHolderExponent_sq (t₀ : ℝ) :
    pointwiseHolderExponent (fun t : ℝ ↦ t ^ 2) t₀ = ⊤ :=
  ContDiffOn.pointwiseHolderExponent_eq_top
    (((contDiff_id (𝕜 := ℝ) (n := ⊤)).pow 2).contDiffOn (s := Metric.ball t₀ 1)) one_pos

end MeasureTheory

namespace Real

/-- At `t₀ = 0`, the quadratic function `t ↦ t ^ 2` has simple pointwise Hölder exponent `2`. -/
theorem simplePointwiseHolderExponent_sq_zero :
    simplePointwiseHolderExponent (fun t : ℝ ↦ t ^ 2) 0 = 2 := by
  refine le_antisymm ?_ ?_
  · rw [simplePointwiseHolderExponent_le_iff]
    intro α _ ⟨_, C, hC, h, hh, hbound⟩
    by_contra hgt
    have h2α : 2 < α := by
      by_contra hle
      exact hgt (by simpa [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal (le_of_not_gt hle))
    have hα2 : 0 < α - 2 := sub_pos.mpr h2α
    have hlim : Tendsto (fun t : ℝ ↦ C * t ^ (α - 2)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Tendsto (fun t : ℝ ↦ C * t ^ (α - 2)) (𝓝 0) (𝓝 (C * (0 : ℝ) ^ (α - 2))) :=
        ((continuous_id.rpow_const fun _ ↦ Or.inr hα2.le).const_mul C).continuousAt.tendsto
      rw [Real.zero_rpow hα2.ne', mul_zero] at hcont
      exact tendsto_nhdsWithin_of_tendsto_nhds hcont
    have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), C * t ^ (α - 2) < 1 ∧ t ∈ Set.Ioo (0 : ℝ) h :=
      (hlim.eventually (eventually_lt_nhds one_pos)).and (Ioo_mem_nhdsGT hh)
    obtain ⟨t, hsmall, ht0, _hth⟩ := hmem.exists
    have htIoo : t ∈ Set.Ioo ((0 : ℝ) - h) ((0 : ℝ) + h) := ⟨by linarith, by linarith⟩
    have hle := hbound t htIoo
    dsimp only at hle
    rw [zero_pow two_ne_zero, sub_zero, sub_zero, abs_of_nonneg (sq_nonneg t),
      abs_of_pos ht0] at hle
    have hdecomp : t ^ α = t ^ 2 * t ^ (α - 2) := by
      conv_lhs => rw [show α = 2 + (α - 2) by ring, Real.rpow_add ht0]
      simp
    rw [hdecomp] at hle
    have hsq_pos : 0 < t ^ 2 := sq_pos_of_pos ht0
    have h1 : 1 ≤ C * t ^ (α - 2) := by nlinarith
    exact not_lt_of_ge h1 hsmall
  · have hs : IsSimplePointwiseHolderAt (fun t : ℝ ↦ t ^ 2) 2 0 := by
      refine ⟨by norm_num, 1, one_pos, 1, one_pos, fun t _ ↦ ?_⟩
      simp
    simpa [ENNReal.ofReal_ofNat] using hs.le_simplePointwiseHolderExponent

/-- At every nonzero point `t₀ ≠ 0`, `t ↦ t ^ 2` has simple pointwise Hölder exponent `1`. -/
theorem simplePointwiseHolderExponent_sq_of_ne_zero {t₀ : ℝ} (ht₀ : t₀ ≠ 0) :
    simplePointwiseHolderExponent (fun t : ℝ ↦ t ^ 2) t₀ = 1 :=
  simplePointwiseHolderExponent_eq_one_of_hasDerivAt (hasDerivAt_pow 2 t₀)
    (by simpa using mul_ne_zero two_ne_zero ht₀)

/-- At `t₀ = 1`, the quadratic function `t ↦ t ^ 2` has simple pointwise Hölder exponent `1`. -/
theorem simplePointwiseHolderExponent_sq_one :
    simplePointwiseHolderExponent (fun t : ℝ ↦ t ^ 2) 1 = 1 :=
  simplePointwiseHolderExponent_sq_of_ne_zero one_ne_zero

/-- Every real level set of the polynomial pointwise Hölder exponent of `t ↦ t ^ 2` is empty. -/
theorem pointwiseHolderLevelSet_sq (α : ℝ) :
    pointwiseHolderLevelSet (fun t : ℝ ↦ t ^ 2) α = ∅ := by
  ext t
  simp [MeasureTheory.pointwiseHolderExponent_sq t]

/-- The `1`-level set of the simple pointwise Hölder exponent of `t ↦ t ^ 2` is `{0}ᶜ`. -/
theorem simplePointwiseHolderLevelSet_sq_one :
    simplePointwiseHolderLevelSet (fun t : ℝ ↦ t ^ 2) 1 = {(0 : ℝ)}ᶜ := by
  ext t
  rw [mem_simplePointwiseHolderLevelSet, Set.mem_compl_iff, Set.mem_singleton_iff]
  by_cases ht : t = 0
  · subst ht
    simp [simplePointwiseHolderExponent_sq_zero]
  · simp [simplePointwiseHolderExponent_sq_of_ne_zero ht, ht]

/-- The `2`-level set of the simple pointwise Hölder exponent of `t ↦ t ^ 2` is `{0}`. -/
theorem simplePointwiseHolderLevelSet_sq_two :
    simplePointwiseHolderLevelSet (fun t : ℝ ↦ t ^ 2) 2 = {(0 : ℝ)} := by
  ext t
  rw [mem_simplePointwiseHolderLevelSet, Set.mem_singleton_iff]
  by_cases ht : t = 0
  · subst ht
    simp only [simplePointwiseHolderExponent_sq_zero, iff_true]
    rfl
  · simp only [simplePointwiseHolderExponent_sq_of_ne_zero ht, ht, iff_false]
    intro heq
    rw [ENNReal.toEReal_one, ← EReal.coe_one, EReal.coe_eq_coe_iff] at heq
    norm_num at heq

/-- At `t₀ = 0`, `t ↦ |t| ^ r` (`r > 0`) has simple pointwise Hölder exponent `ENNReal.ofReal r`. -/
theorem simplePointwiseHolderExponent_abs_rpow_zero {r : ℝ} (hr : 0 < r) :
    simplePointwiseHolderExponent (fun t : ℝ ↦ |t| ^ r) 0 = ENNReal.ofReal r := by
  refine le_antisymm ?_ ?_
  · rw [simplePointwiseHolderExponent_le_iff]
    intro α _ ⟨_, C, hC, h, hh, hbound⟩
    by_contra hgt
    have hrα : r < α := by
      by_contra hle
      exact hgt (ENNReal.ofReal_le_ofReal (le_of_not_gt hle))
    have hαr : 0 < α - r := sub_pos.mpr hrα
    have hlim : Tendsto (fun t : ℝ ↦ C * t ^ (α - r)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Tendsto (fun t : ℝ ↦ C * t ^ (α - r)) (𝓝 0) (𝓝 (C * (0 : ℝ) ^ (α - r))) :=
        ((continuous_id.rpow_const fun _ ↦ Or.inr hαr.le).const_mul C).continuousAt.tendsto
      rw [Real.zero_rpow hαr.ne', mul_zero] at hcont
      exact tendsto_nhdsWithin_of_tendsto_nhds hcont
    have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), C * t ^ (α - r) < 1 ∧ t ∈ Set.Ioo (0 : ℝ) h :=
      (hlim.eventually (eventually_lt_nhds one_pos)).and (Ioo_mem_nhdsGT hh)
    obtain ⟨t, hsmall, ht0, _hth⟩ := hmem.exists
    have htIoo : t ∈ Set.Ioo ((0 : ℝ) - h) ((0 : ℝ) + h) := ⟨by linarith, by linarith⟩
    have hle := hbound t htIoo
    dsimp only at hle
    rw [abs_zero, Real.zero_rpow hr.ne', sub_zero, sub_zero, abs_of_pos ht0,
      abs_of_nonneg (Real.rpow_nonneg ht0.le r)] at hle
    have hdecomp : t ^ α = t ^ r * t ^ (α - r) := by
      conv_lhs => rw [show α = r + (α - r) by ring, Real.rpow_add ht0]
    rw [hdecomp] at hle
    have htr_pos : 0 < t ^ r := Real.rpow_pos_of_pos ht0 r
    have h1 : 1 ≤ C * t ^ (α - r) := by nlinarith
    exact not_lt_of_ge h1 hsmall
  · have hs : IsSimplePointwiseHolderAt (fun t : ℝ ↦ |t| ^ r) r 0 := by
      refine ⟨hr, 1, one_pos, 1, one_pos, fun t _ ↦ ?_⟩
      simp [Real.zero_rpow hr.ne', abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) r)]
    exact hs.le_simplePointwiseHolderExponent

end Real

namespace MeasureTheory

/-- At `t₀ = 0`, `t ↦ |t| ^ (3 / 2)` satisfies the no-nonzero-quotient-limit hypothesis and hence
has polynomial pointwise Hölder exponent `ENNReal.ofReal (3 / 2)`. -/
theorem pointwiseHolderExponent_abs_rpow_three_halves_zero :
    pointwiseHolderExponent (fun t : ℝ ↦ |t| ^ (3 / 2 : ℝ)) 0 = ENNReal.ofReal (3 / 2) := by
  have h_eq := Real.pointwiseHolderExponent_eq_simplePointwiseHolderExponent_of_no_nonzero_limit
    (f := fun t : ℝ ↦ |t| ^ (3 / 2 : ℝ)) (t₀ := 0) ?_
  · rw [h_eq]
    exact Real.simplePointwiseHolderExponent_abs_rpow_zero (by norm_num)
  · intro k hk L hL htend
    have h0 : (|0| : ℝ) ^ (3 / 2 : ℝ) = 0 := by norm_num
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hzero : Tendsto (fun t : ℝ ↦ (|t| ^ (3 / 2 : ℝ) - 0) / (t - 0) ^ 1) (𝓝[≠] 0)
          (𝓝 0) := by
        have hnorm : Tendsto (fun t : ℝ ↦ |t| ^ (1 / 2 : ℝ)) (𝓝[≠] 0) (𝓝 0) := by
          have hcont : Tendsto (fun t : ℝ ↦ |t| ^ (1 / 2 : ℝ)) (𝓝 0)
              (𝓝 (|(0 : ℝ)| ^ (1 / 2 : ℝ))) :=
            (continuous_abs.rpow_const fun _ ↦ Or.inr (by norm_num)).continuousAt.tendsto
          rw [abs_zero, Real.zero_rpow (by norm_num)] at hcont
          exact tendsto_nhdsWithin_of_tendsto_nhds hcont
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        refine hnorm.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht_ne : t ≠ 0 := ht
        have habs : 0 < |t| := abs_pos.mpr ht_ne
        rw [Real.norm_eq_abs, sub_zero, sub_zero, pow_one, abs_div,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
        have h32 : |t| ^ (3 / 2 : ℝ) = |t| ^ (1 / 2 : ℝ) * |t| := by
          conv_lhs => rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add habs,
            Real.rpow_one]
        rw [h32, mul_div_cancel_right₀ _ habs.ne']
      simp only [h0] at htend
      exact hL (tendsto_nhds_unique htend hzero)
    · have hk_ge : 2 ≤ k := hk2
      have hpow_pos : 0 < (k : ℝ) - 3 / 2 := by
        have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
        linarith
      have htend_abs :
          Tendsto (fun t : ℝ ↦ |(|t| ^ (3 / 2 : ℝ) - |0| ^ (3 / 2 : ℝ)) / (t - 0) ^ k|)
            (𝓝[≠] 0) (𝓝 |L|) := htend.abs
      have hsmall_pow : Tendsto (fun t : ℝ ↦ |t| ^ ((k : ℝ) - 3 / 2)) (𝓝[≠] 0) (𝓝 0) := by
        have hcont : Tendsto (fun t : ℝ ↦ |t| ^ ((k : ℝ) - 3 / 2)) (𝓝 0)
            (𝓝 (|(0 : ℝ)| ^ ((k : ℝ) - 3 / 2))) :=
          (continuous_abs.rpow_const fun _ ↦ Or.inr hpow_pos.le).continuousAt.tendsto
        rw [abs_zero, Real.zero_rpow hpow_pos.ne'] at hcont
        exact tendsto_nhdsWithin_of_tendsto_nhds hcont
      have hL1 : 0 < |L| + 1 := by positivity
      have hmem : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
          t ∈ ({0}ᶜ : Set ℝ) ∧
            |(|t| ^ (3 / 2 : ℝ) - |0| ^ (3 / 2 : ℝ)) / (t - 0) ^ k| < |L| + 1 ∧
            |t| ^ ((k : ℝ) - 3 / 2) < (|L| + 1)⁻¹ :=
        (eventually_mem_set.mpr self_mem_nhdsWithin).and
          ((htend_abs.eventually (eventually_lt_nhds (by linarith))).and
            (hsmall_pow.eventually (eventually_lt_nhds (inv_pos.mpr hL1))))
      obtain ⟨t, ht_ne, hlt1, hlt2⟩ := hmem.exists
      have habs : 0 < |t| := abs_pos.mpr ht_ne
      have hpow_add : |t| ^ (k : ℝ) = |t| ^ (3 / 2 : ℝ) * |t| ^ ((k : ℝ) - 3 / 2) := by
        conv_lhs => rw [show (k : ℝ) = 3 / 2 + ((k : ℝ) - 3 / 2) by ring, Real.rpow_add habs]
      have hval : |(|t| ^ (3 / 2 : ℝ) - |0| ^ (3 / 2 : ℝ)) / (t - 0) ^ k| =
          (|t| ^ ((k : ℝ) - 3 / 2))⁻¹ := by
        rw [h0, sub_zero, sub_zero, abs_div, abs_pow, abs_of_nonneg (Real.rpow_nonneg habs.le _),
          ← Real.rpow_natCast |t| k, hpow_add, div_mul_eq_div_div,
          div_self (Real.rpow_pos_of_pos habs _).ne', one_div]
      rw [hval] at hlt1
      have hgt : |L| + 1 < (|t| ^ ((k : ℝ) - 3 / 2))⁻¹ :=
        (lt_inv_comm₀ (Real.rpow_pos_of_pos habs _) hL1).mp hlt2
      exact absurd (hgt.trans hlt1) (lt_irrefl _)

/-- At `t₀ = 0`, the unit step indicator `Set.indicator (Set.Ici 0) (fun _ ↦ 1)` is
discontinuous and hence has polynomial pointwise Hölder exponent `0`. -/
theorem pointwiseHolderExponent_indicator_Ici_zero :
    pointwiseHolderExponent (Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ))) 0 = 0 := by
  refine pointwiseHolderExponent_eq_zero_of_not_continuousAt ?_
  intro hcont
  have htend : Tendsto (Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ))) (𝓝[<] 0) (𝓝 1) := by
    have h0 : Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ)) 0 = 1 := by simp
    conv_rhs => rw [← h0]
    exact tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
  have hzero : Tendsto (Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ))) (𝓝[<] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.mem_Iio] at ht
    rw [Set.indicator_of_notMem (mt Set.mem_Ici.mp (not_le_of_gt ht))]
  exact one_ne_zero (tendsto_nhds_unique htend hzero)

end MeasureTheory
