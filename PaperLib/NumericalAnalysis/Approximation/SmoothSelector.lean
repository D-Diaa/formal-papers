module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Smooth Sigmoid Approximations of Nonsmooth Selectors

Reusable smooth surrogate operators built from the logistic sigmoid `Real.sigmoid`
($\sigma(x) = (1 + e^{-x})^{-1}$) for three nonsmooth scalar selectors on `ℝ`:
the binary maximum `max b c`, the Euclidean absolute value `|b|`, and the modulus-maximum selector
`absMaxSelector b c` returning whichever of `b, c` has larger modulus (with tie-breaking to `b`
when `|c| ≤ |b|`).

1. **Definitions & Core Algebraic Identities**:
   `PaperLib.NumericalAnalysis.smoothMax`, `PaperLib.NumericalAnalysis.smoothAbs`,
   `PaperLib.NumericalAnalysis.absMaxSelector`, and
   `PaperLib.NumericalAnalysis.smoothAbsMaxSelector`, with complete `_def` and `@[simp, grind =]`
   algebraic, symmetry, translation, hyperbolic-tangent (`smoothAbs α b = b * Real.tanh (α * b)`),
   and `Set.Icc (min b c) (max b c)` convex-hull APIs.
2. **Smoothness (`ContDiff ℝ k`)**:
   joint `(α, b, c)` / `(α, b)` and fixed-`α` smoothness for every regularity order
   `k : WithTop ℕ∞` (`contDiff_smoothMax`, `contDiff_smoothMax_uncurry`, `contDiff_smoothAbs`,
   `contDiff_smoothAbs_uncurry`, `contDiff_smoothAbsMaxSelector`,
   `contDiff_smoothAbsMaxSelector_uncurry`).
3. **Sharp Uniform Error Bounds & Asymptotic Convergence**:
   the sharp logistic tail envelope `div_one_add_exp_le_exp_one_inv`
   (`t / (1 + Real.exp t) ≤ (Real.exp 1)⁻¹` for `0 ≤ t`), uniform `(α * Real.exp 1)⁻¹` error bounds
   and `Filter.atTop` convergence for `smoothMax` and `smoothAbs`, and off-tie-locus convergence
   `tendsto_smoothAbsMaxSelector_atTop` when `|b| ≠ |c|`.
4. **Perturbation Bounds & Sharpness Witnesses**:
   `abs_max_sub_le` (`|max b c - b| ≤ |c - b|`), `abs_absMaxSelector_sub_le`
   (`|absMaxSelector b c - x| ≤ max |b - x| |c - x|`), strict finite-`α` suboptimality
   `smoothMax_one_zero_one_lt_max`, positive convergence witness at `(2, -1)`, and opposite-sign
   tie-locus sharpness witness at `(1, -1)`.

## Main declarations

- `PaperLib.NumericalAnalysis.smoothMax`, `PaperLib.NumericalAnalysis.smoothMax_def`,
  `PaperLib.NumericalAnalysis.smoothMax_self`, `PaperLib.NumericalAnalysis.smoothMax_comm`,
  `PaperLib.NumericalAnalysis.smoothMax_zero_param`,
  `PaperLib.NumericalAnalysis.smoothMax_add_const`,
  `PaperLib.NumericalAnalysis.smoothMax_mem_Icc`, `PaperLib.NumericalAnalysis.min_le_smoothMax`,
  `PaperLib.NumericalAnalysis.smoothMax_le_max`.
- `PaperLib.NumericalAnalysis.smoothAbs`, `PaperLib.NumericalAnalysis.smoothAbs_def`,
  `PaperLib.NumericalAnalysis.smoothAbs_zero`, `PaperLib.NumericalAnalysis.smoothAbs_zero_param`,
  `PaperLib.NumericalAnalysis.smoothAbs_neg`, `PaperLib.NumericalAnalysis.smoothAbs_eq_smoothMax`,
  `PaperLib.NumericalAnalysis.smoothAbs_eq_mul_tanh`,
  `PaperLib.NumericalAnalysis.smoothAbs_nonneg`, `PaperLib.NumericalAnalysis.smoothAbs_le_abs`.
- `PaperLib.NumericalAnalysis.absMaxSelector`, `PaperLib.NumericalAnalysis.absMaxSelector_def`,
  `PaperLib.NumericalAnalysis.absMaxSelector_self`,
  `PaperLib.NumericalAnalysis.absMaxSelector_eq_left_or_right`,
  `PaperLib.NumericalAnalysis.abs_absMaxSelector_eq_max`,
  `PaperLib.NumericalAnalysis.absMaxSelector_mem_Icc`,
  `PaperLib.NumericalAnalysis.smoothAbsMaxSelector`,
  `PaperLib.NumericalAnalysis.smoothAbsMaxSelector_def`,
  `PaperLib.NumericalAnalysis.smoothAbsMaxSelector_self`,
  `PaperLib.NumericalAnalysis.smoothAbsMaxSelector_zero_param`,
  `PaperLib.NumericalAnalysis.smoothAbsMaxSelector_neg_self`,
  `PaperLib.NumericalAnalysis.smoothAbsMaxSelector_mem_Icc`.
- `PaperLib.NumericalAnalysis.contDiff_smoothMax`,
  `PaperLib.NumericalAnalysis.contDiff_smoothMax_uncurry`,
  `PaperLib.NumericalAnalysis.contDiff_smoothAbs`,
  `PaperLib.NumericalAnalysis.contDiff_smoothAbs_uncurry`,
  `PaperLib.NumericalAnalysis.contDiff_smoothAbsMaxSelector`,
  `PaperLib.NumericalAnalysis.contDiff_smoothAbsMaxSelector_uncurry`.
- `PaperLib.NumericalAnalysis.div_one_add_exp_le_exp_one_inv`,
  `PaperLib.NumericalAnalysis.max_sub_smoothMax_le`,
  `PaperLib.NumericalAnalysis.abs_max_sub_smoothMax_le`,
  `PaperLib.NumericalAnalysis.tendsto_smoothMax_atTop`,
  `PaperLib.NumericalAnalysis.abs_sub_smoothAbs_le`,
  `PaperLib.NumericalAnalysis.abs_abs_sub_smoothAbs_le`,
  `PaperLib.NumericalAnalysis.tendsto_smoothAbs_atTop`,
  `PaperLib.NumericalAnalysis.tendsto_smoothAbsMaxSelector_atTop`.
- `PaperLib.NumericalAnalysis.abs_max_sub_le`,
  `PaperLib.NumericalAnalysis.abs_absMaxSelector_sub_le`,
  `PaperLib.NumericalAnalysis.smoothMax_one_zero_one_lt_max`,
  `PaperLib.NumericalAnalysis.tendsto_smoothAbsMaxSelector_two_neg_one`,
  `PaperLib.NumericalAnalysis.smoothAbsMaxSelector_one_neg_one_ne_absMaxSelector`,
  `PaperLib.NumericalAnalysis.not_tendsto_smoothAbsMaxSelector_one_neg_one`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace PaperLib.NumericalAnalysis

/-! ### 1. Definitions and Core Algebraic Identities -/

section DefsAndIdentities

/-- Smooth logistic-sigmoid approximation to `max b c` with sharpness parameter `α : ℝ`:
`smoothMax α b c = σ(α (b - c)) b + σ(-α (b - c)) c`. -/
@[expose] noncomputable def smoothMax (α b c : ℝ) : ℝ :=
  Real.sigmoid (α * (b - c)) * b + Real.sigmoid (-α * (b - c)) * c

/-- Definitional expansion of `PaperLib.NumericalAnalysis.smoothMax`. -/
theorem smoothMax_def (α b c : ℝ) :
    smoothMax α b c = Real.sigmoid (α * (b - c)) * b + Real.sigmoid (-α * (b - c)) * c := rfl

/-- Smooth logistic-sigmoid approximation to `|b|` with sharpness parameter `α : ℝ`:
`smoothAbs α b = σ(2 α b) b - σ(-2 α b) b`. -/
@[expose] noncomputable def smoothAbs (α b : ℝ) : ℝ :=
  Real.sigmoid (2 * α * b) * b - Real.sigmoid (-2 * α * b) * b

/-- Definitional expansion of `PaperLib.NumericalAnalysis.smoothAbs`. -/
theorem smoothAbs_def (α b : ℝ) :
    smoothAbs α b = Real.sigmoid (2 * α * b) * b - Real.sigmoid (-2 * α * b) * b := rfl

/-- Nonsmooth modulus-maximum selector returning `b` if `|c| ≤ |b|` and `c` otherwise. -/
@[expose] noncomputable def absMaxSelector (b c : ℝ) : ℝ :=
  if |c| ≤ |b| then b else c

/-- Definitional expansion of `PaperLib.NumericalAnalysis.absMaxSelector`. -/
theorem absMaxSelector_def (b c : ℝ) :
    absMaxSelector b c = if |c| ≤ |b| then b else c := rfl

/-- Smooth logistic-sigmoid approximation to `absMaxSelector b c` driven by the smooth modulus
difference `smoothAbs α b - smoothAbs α c`. -/
@[expose] noncomputable def smoothAbsMaxSelector (α b c : ℝ) : ℝ :=
  Real.sigmoid (α * (smoothAbs α b - smoothAbs α c)) * b +
    Real.sigmoid (-α * (smoothAbs α b - smoothAbs α c)) * c

/-- Definitional expansion of `PaperLib.NumericalAnalysis.smoothAbsMaxSelector`. -/
theorem smoothAbsMaxSelector_def (α b c : ℝ) :
    smoothAbsMaxSelector α b c =
      Real.sigmoid (α * (smoothAbs α b - smoothAbs α c)) * b +
        Real.sigmoid (-α * (smoothAbs α b - smoothAbs α c)) * c := rfl

private lemma sigmoid_weighted_mem_Icc (x b c : ℝ) :
    Real.sigmoid x * b + Real.sigmoid (-x) * c ∈ Icc (min b c) (max b c) := by
  have hw0 : 0 ≤ Real.sigmoid x := Real.sigmoid_nonneg x
  have hw1 : 0 ≤ 1 - Real.sigmoid x := sub_nonneg.mpr (Real.sigmoid_le_one x)
  have hneg : Real.sigmoid (-x) = 1 - Real.sigmoid x := Real.sigmoid_neg x
  rw [hneg]
  refine ⟨?_, ?_⟩
  · calc
      min b c = Real.sigmoid x * min b c + (1 - Real.sigmoid x) * min b c := by ring
      _ ≤ Real.sigmoid x * b + (1 - Real.sigmoid x) * c :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left b c) hw0)
          (mul_le_mul_of_nonneg_left (min_le_right b c) hw1)
  · calc
      Real.sigmoid x * b + (1 - Real.sigmoid x) * c ≤
          Real.sigmoid x * max b c + (1 - Real.sigmoid x) * max b c :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left b c) hw0)
          (mul_le_mul_of_nonneg_left (le_max_right b c) hw1)
      _ = max b c := by ring

@[simp, grind =]
theorem smoothMax_self (α b : ℝ) : smoothMax α b b = b := by
  rw [smoothMax_def, sub_self, mul_zero, mul_zero, Real.sigmoid_zero]
  ring

/-- Symmetry of `smoothMax` in its two state arguments `b` and `c`. -/
theorem smoothMax_comm (α b c : ℝ) : smoothMax α b c = smoothMax α c b := by
  rw [smoothMax_def, smoothMax_def]
  have h1 : α * (c - b) = -α * (b - c) := by ring
  have h2 : -α * (c - b) = α * (b - c) := by ring
  rw [h1, h2, add_comm]

@[simp, grind =]
theorem smoothMax_zero_param (b c : ℝ) : smoothMax 0 b c = (b + c) / 2 := by
  rw [smoothMax_def]
  simp only [zero_mul, neg_zero, Real.sigmoid_zero]
  ring

/-- Translation equivariance of `smoothMax` along the diagonal `(b + d, c + d)`. -/
@[simp, grind =]
theorem smoothMax_add_const (α b c d : ℝ) :
    smoothMax α (b + d) (c + d) = smoothMax α b c + d := by
  rw [smoothMax_def, smoothMax_def]
  have hsub : b + d - (c + d) = b - c := by ring
  have hneg : -α * (b - c) = -(α * (b - c)) := by ring
  rw [hsub, hneg, Real.sigmoid_neg]
  ring

/-- For every parameter `α : ℝ`, `smoothMax α b c` lies in the closed interval
`[min b c, max b c]`. -/
theorem smoothMax_mem_Icc (α b c : ℝ) : smoothMax α b c ∈ Icc (min b c) (max b c) := by
  rw [smoothMax_def]
  have hneg : -α * (b - c) = -(α * (b - c)) := by ring
  rw [hneg]
  exact sigmoid_weighted_mem_Icc (α * (b - c)) b c

/-- Lower convex-hull bound `min b c ≤ smoothMax α b c` for all `α, b, c : ℝ`. -/
theorem min_le_smoothMax (α b c : ℝ) : min b c ≤ smoothMax α b c :=
  (smoothMax_mem_Icc α b c).1

/-- Upper convex-hull bound `smoothMax α b c ≤ max b c` for all `α, b, c : ℝ`. -/
theorem smoothMax_le_max (α b c : ℝ) : smoothMax α b c ≤ max b c :=
  (smoothMax_mem_Icc α b c).2

@[simp, grind =]
theorem smoothAbs_zero (α : ℝ) : smoothAbs α 0 = 0 := by
  simp [smoothAbs_def]

@[simp, grind =]
theorem smoothAbs_zero_param (b : ℝ) : smoothAbs 0 b = 0 := by
  rw [smoothAbs_def]
  simp

/-- Evenness of the smooth modulus `smoothAbs α (-b) = smoothAbs α b`. -/
@[simp, grind =]
theorem smoothAbs_neg (α b : ℝ) : smoothAbs α (-b) = smoothAbs α b := by
  rw [smoothAbs_def, smoothAbs_def]
  have h1 : 2 * α * -b = -2 * α * b := by ring
  have h2 : -2 * α * -b = 2 * α * b := by ring
  rw [h1, h2]
  ring

/-- Exact representation of `smoothAbs α b` as the symmetric smooth maximum `smoothMax α b (-b)`. -/
theorem smoothAbs_eq_smoothMax (α b : ℝ) : smoothAbs α b = smoothMax α b (-b) := by
  rw [smoothAbs_def, smoothMax_def]
  have h1 : α * (b - -b) = 2 * α * b := by ring
  have h2 : -α * (b - -b) = -2 * α * b := by ring
  rw [h1, h2]
  ring

/-- Hyperbolic-tangent factorization `smoothAbs α b = b * Real.tanh (α * b)`. -/
theorem smoothAbs_eq_mul_tanh (α b : ℝ) : smoothAbs α b = b * Real.tanh (α * b) := by
  rw [smoothAbs_def]
  have hneg : -2 * α * b = -(2 * α * b) := by ring
  rw [hneg, Real.sigmoid_neg, Real.sigmoid_def, Real.tanh_eq]
  have hexp1 : Real.exp (-(2 * α * b)) = Real.exp (- (α * b)) / Real.exp (α * b) := by
    rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  have hpos1 : 0 < Real.exp (α * b) := Real.exp_pos (α * b)
  have hpos2 : 0 < Real.exp (α * b) + Real.exp (-(α * b)) :=
    add_pos hpos1 (Real.exp_pos (-(α * b)))
  have hpos3 : 0 < 1 + Real.exp (-(2 * α * b)) := by positivity
  rw [hexp1]
  field_simp [hpos1.ne', hpos2.ne']
  ring

/-- Nonnegativity of `smoothAbs α b` whenever the sharpness parameter satisfies `0 ≤ α`. -/
theorem smoothAbs_nonneg {α : ℝ} (hα : 0 ≤ α) (b : ℝ) : 0 ≤ smoothAbs α b := by
  rcases le_total 0 b with hb | hb
  · rw [smoothAbs_eq_mul_tanh]
    exact mul_nonneg hb (Real.tanh_nonneg (mul_nonneg hα hb))
  · have hnb : 0 ≤ -b := neg_nonneg.mpr hb
    rw [← smoothAbs_neg, smoothAbs_eq_mul_tanh]
    exact mul_nonneg hnb (Real.tanh_nonneg (mul_nonneg hα hnb))

/-- The smooth modulus never exceeds the exact modulus when `0 ≤ α`. -/
theorem smoothAbs_le_abs {α : ℝ} (hα : 0 ≤ α) (b : ℝ) : smoothAbs α b ≤ |b| := by
  have habs_le : |smoothAbs α b| ≤ |b| := by
    rw [smoothAbs_eq_mul_tanh, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg b) (Real.abs_tanh_lt_one (α * b)).le
  rwa [abs_of_nonneg (smoothAbs_nonneg hα b)] at habs_le

@[simp, grind =]
theorem absMaxSelector_self (b : ℝ) : absMaxSelector b b = b := by
  simp [absMaxSelector_def]

/-- `absMaxSelector b c` always selects either its left argument `b` or its right argument `c`. -/
theorem absMaxSelector_eq_left_or_right (b c : ℝ) :
    absMaxSelector b c = b ∨ absMaxSelector b c = c := by
  rw [absMaxSelector_def]
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The modulus of `absMaxSelector b c` equals `max |b| |c|`. -/
@[simp, grind =]
theorem abs_absMaxSelector_eq_max (b c : ℝ) : |absMaxSelector b c| = max |b| |c| := by
  rw [absMaxSelector_def]
  split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (le_of_not_ge h)).symm

/-- `absMaxSelector b c` lies in the closed interval `[min b c, max b c]`. -/
theorem absMaxSelector_mem_Icc (b c : ℝ) : absMaxSelector b c ∈ Icc (min b c) (max b c) := by
  rcases absMaxSelector_eq_left_or_right b c with h | h <;> rw [h]
  · exact ⟨min_le_left b c, le_max_left b c⟩
  · exact ⟨min_le_right b c, le_max_right b c⟩

@[simp, grind =]
theorem smoothAbsMaxSelector_self (α b : ℝ) : smoothAbsMaxSelector α b b = b := by
  rw [smoothAbsMaxSelector_def, sub_self, mul_zero, mul_zero, Real.sigmoid_zero]
  ring

@[simp, grind =]
theorem smoothAbsMaxSelector_zero_param (b c : ℝ) :
    smoothAbsMaxSelector 0 b c = (b + c) / 2 := by
  rw [smoothAbsMaxSelector_def]
  simp only [zero_mul, neg_zero, Real.sigmoid_zero]
  ring

/-- On opposite-sign ties `(b, -b)`, evenness of `smoothAbs` forces
`smoothAbsMaxSelector α b (-b) = 0` for every `α : ℝ`. -/
@[simp, grind =]
theorem smoothAbsMaxSelector_neg_self (α b : ℝ) : smoothAbsMaxSelector α b (-b) = 0 := by
  rw [smoothAbsMaxSelector_def, smoothAbs_neg, sub_self, mul_zero, mul_zero, Real.sigmoid_zero]
  ring

/-- For every parameter `α : ℝ`, `smoothAbsMaxSelector α b c` lies in `[min b c, max b c]`. -/
theorem smoothAbsMaxSelector_mem_Icc (α b c : ℝ) :
    smoothAbsMaxSelector α b c ∈ Icc (min b c) (max b c) := by
  rw [smoothAbsMaxSelector_def]
  have hneg : -α * (smoothAbs α b - smoothAbs α c) = -(α * (smoothAbs α b - smoothAbs α c)) := by
    ring
  rw [hneg]
  exact sigmoid_weighted_mem_Icc (α * (smoothAbs α b - smoothAbs α c)) b c

end DefsAndIdentities

/-! ### 2. Joint and Fixed-Parameter Smoothness (`ContDiff ℝ k`) -/

section Smoothness

private lemma contDiff_sigmoid_of_order (k : WithTop ℕ∞) : ContDiff ℝ k Real.sigmoid :=
  contDiff_sigmoid.of_le le_top

/-- Joint `C^k` smoothness of `(α, b, c) ↦ smoothMax α b c` on `ℝ × ℝ × ℝ` for every `k`. -/
theorem contDiff_smoothMax_uncurry {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : ℝ × ℝ × ℝ ↦ smoothMax p.1 p.2.1 p.2.2) := by
  have hs := contDiff_sigmoid_of_order k
  have harg1 : ContDiff ℝ k (fun p : ℝ × ℝ × ℝ ↦ p.1 * (p.2.1 - p.2.2)) :=
    contDiff_fst.mul (contDiff_fst.comp contDiff_snd |>.sub (contDiff_snd.comp contDiff_snd))
  have harg2 : ContDiff ℝ k (fun p : ℝ × ℝ × ℝ ↦ -p.1 * (p.2.1 - p.2.2)) :=
    contDiff_fst.neg.mul (contDiff_fst.comp contDiff_snd |>.sub (contDiff_snd.comp contDiff_snd))
  exact ((hs.comp harg1).mul (contDiff_fst.comp contDiff_snd)).add
    ((hs.comp harg2).mul (contDiff_snd.comp contDiff_snd))

/-- Fixed-parameter `C^k` smoothness of `(b, c) ↦ smoothMax α b c` on `ℝ × ℝ` for every `k`. -/
theorem contDiff_smoothMax (α : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : ℝ × ℝ ↦ smoothMax α p.1 p.2) :=
  contDiff_smoothMax_uncurry.comp (contDiff_const.prodMk contDiff_id)

/-- Joint `C^k` smoothness of `(α, b) ↦ smoothAbs α b` on `ℝ × ℝ` for every `k`. -/
theorem contDiff_smoothAbs_uncurry {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : ℝ × ℝ ↦ smoothAbs p.1 p.2) := by
  have hs := contDiff_sigmoid_of_order k
  have harg1 : ContDiff ℝ k (fun p : ℝ × ℝ ↦ 2 * p.1 * p.2) :=
    (contDiff_const.mul contDiff_fst).mul contDiff_snd
  have harg2 : ContDiff ℝ k (fun p : ℝ × ℝ ↦ -2 * p.1 * p.2) :=
    (contDiff_const.mul contDiff_fst).mul contDiff_snd
  exact ((hs.comp harg1).mul contDiff_snd).sub ((hs.comp harg2).mul contDiff_snd)

/-- Fixed-parameter `C^k` smoothness of `b ↦ smoothAbs α b` on `ℝ` for every `k`. -/
theorem contDiff_smoothAbs (α : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (smoothAbs α) :=
  contDiff_smoothAbs_uncurry.comp (contDiff_const.prodMk contDiff_id)

/-- Joint `C^k` smoothness of `(α, b, c) ↦ smoothAbsMaxSelector α b c` on `ℝ × ℝ × ℝ`. -/
theorem contDiff_smoothAbsMaxSelector_uncurry {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : ℝ × ℝ × ℝ ↦ smoothAbsMaxSelector p.1 p.2.1 p.2.2) := by
  have hs := contDiff_sigmoid_of_order k
  have hab : ContDiff ℝ k (fun p : ℝ × ℝ × ℝ ↦ smoothAbs p.1 p.2.1) :=
    contDiff_smoothAbs_uncurry.comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have hac : ContDiff ℝ k (fun p : ℝ × ℝ × ℝ ↦ smoothAbs p.1 p.2.2) :=
    contDiff_smoothAbs_uncurry.comp
      (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  have hdiff : ContDiff ℝ k (fun p : ℝ × ℝ × ℝ ↦ smoothAbs p.1 p.2.1 - smoothAbs p.1 p.2.2) :=
    hab.sub hac
  have harg1 : ContDiff ℝ k
      (fun p : ℝ × ℝ × ℝ ↦ p.1 * (smoothAbs p.1 p.2.1 - smoothAbs p.1 p.2.2)) :=
    contDiff_fst.mul hdiff
  have harg2 : ContDiff ℝ k
      (fun p : ℝ × ℝ × ℝ ↦ -p.1 * (smoothAbs p.1 p.2.1 - smoothAbs p.1 p.2.2)) :=
    contDiff_fst.neg.mul hdiff
  exact ((hs.comp harg1).mul (contDiff_fst.comp contDiff_snd)).add
    ((hs.comp harg2).mul (contDiff_snd.comp contDiff_snd))

/-- Fixed-parameter `C^k` smoothness of `(b, c) ↦ smoothAbsMaxSelector α b c` on `ℝ × ℝ`. -/
theorem contDiff_smoothAbsMaxSelector (α : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : ℝ × ℝ ↦ smoothAbsMaxSelector α p.1 p.2) :=
  contDiff_smoothAbsMaxSelector_uncurry.comp (contDiff_const.prodMk contDiff_id)

end Smoothness

/-! ### 3. Sharp Uniform Error Bounds and Asymptotic Convergence -/

section ErrorBoundsAndConvergence

/-- Sharp logistic tail envelope: `t / (1 + Real.exp t) ≤ (Real.exp 1)⁻¹` for every `t ≥ 0`. -/
theorem div_one_add_exp_le_exp_one_inv {t : ℝ} (ht : 0 ≤ t) :
    t / (1 + Real.exp t) ≤ (Real.exp 1)⁻¹ := by
  have hexp_ge_one : 1 ≤ Real.exp t := Real.one_le_exp ht
  have hexp_sub : t ≤ Real.exp (t - 1) := by
    linarith [Real.add_one_le_exp (t - 1)]
  have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hdenom_pos : 0 < 1 + Real.exp t := by linarith
  have hmul : t * Real.exp 1 ≤ 1 + Real.exp t := by
    calc
      t * Real.exp 1 ≤ Real.exp (t - 1) * Real.exp 1 :=
        mul_le_mul_of_nonneg_right hexp_sub hexp1_pos.le
      _ = Real.exp t := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ 1 + Real.exp t := by linarith
  rw [div_le_iff₀ hdenom_pos]
  calc
    t = t * Real.exp 1 * (Real.exp 1)⁻¹ := by field_simp [hexp1_pos.ne']
    _ ≤ (1 + Real.exp t) * (Real.exp 1)⁻¹ :=
      mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hexp1_pos.le)
    _ = (Real.exp 1)⁻¹ * (1 + Real.exp t) := mul_comm _ _

/-- Uniform upper error bound `max b c - smoothMax α b c ≤ (α * Real.exp 1)⁻¹` for `0 < α`. -/
theorem max_sub_smoothMax_le {α : ℝ} (hα : 0 < α) (b c : ℝ) :
    max b c - smoothMax α b c ≤ (α * Real.exp 1)⁻¹ := by
  have hcase : ∀ u v : ℝ, v ≤ u → max u v - smoothMax α u v ≤ (α * Real.exp 1)⁻¹ := by
    intro u v huv
    have hd : 0 ≤ u - v := sub_nonneg.mpr huv
    have hmax : max u v = u := max_eq_left huv
    have hdiff : u - smoothMax α u v = (u - v) / (1 + Real.exp (α * (u - v))) := by
      rw [smoothMax_def]
      have hneg : -α * (u - v) = -(α * (u - v)) := by ring
      rw [hneg, Real.sigmoid_neg]
      have hsig : 1 - Real.sigmoid (α * (u - v)) = (1 + Real.exp (α * (u - v)))⁻¹ := by
        rw [← Real.sigmoid_neg, Real.sigmoid_def, neg_neg]
      calc
        u - (Real.sigmoid (α * (u - v)) * u + (1 - Real.sigmoid (α * (u - v))) * v) =
            (1 - Real.sigmoid (α * (u - v))) * (u - v) := by ring
        _ = (1 + Real.exp (α * (u - v)))⁻¹ * (u - v) := by rw [hsig]
        _ = (u - v) / (1 + Real.exp (α * (u - v))) := by ring
    rw [hmax, hdiff]
    have ht : 0 ≤ α * (u - v) := mul_nonneg hα.le hd
    have htail := div_one_add_exp_le_exp_one_inv ht
    calc
      (u - v) / (1 + Real.exp (α * (u - v))) =
          α⁻¹ * ((α * (u - v)) / (1 + Real.exp (α * (u - v)))) := by
        field_simp [hα.ne']
      _ ≤ α⁻¹ * (Real.exp 1)⁻¹ := mul_le_mul_of_nonneg_left htail (inv_nonneg.mpr hα.le)
      _ = (α * Real.exp 1)⁻¹ := (mul_inv α (Real.exp 1)).symm
  rcases le_total c b with hcb | hbc
  · exact hcase b c hcb
  · rw [max_comm, smoothMax_comm]
    exact hcase c b hbc

/-- Uniform two-sided error bound `|max b c - smoothMax α b c| ≤ (α * Real.exp 1)⁻¹` for `0 < α`. -/
theorem abs_max_sub_smoothMax_le {α : ℝ} (hα : 0 < α) (b c : ℝ) :
    |max b c - smoothMax α b c| ≤ (α * Real.exp 1)⁻¹ := by
  rw [abs_of_nonneg (sub_nonneg.mpr (smoothMax_le_max α b c))]
  exact max_sub_smoothMax_le hα b c

private lemma tendsto_inv_mul_exp_one_atTop :
    Tendsto (fun α : ℝ ↦ (α * Real.exp 1)⁻¹) atTop (𝓝 0) :=
  (tendsto_id.atTop_mul_const (Real.exp_pos 1)).inv_tendsto_atTop

/-- As `α → +∞`, `smoothMax α b c` converges to `max b c`. -/
theorem tendsto_smoothMax_atTop (b c : ℝ) :
    Tendsto (fun α : ℝ ↦ smoothMax α b c) atTop (𝓝 (max b c)) := by
  have hsub : Tendsto (fun α : ℝ ↦ max b c - smoothMax α b c) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_inv_mul_exp_one_atTop ?_ ?_
    · exact Eventually.of_forall fun α ↦ sub_nonneg.mpr (smoothMax_le_max α b c)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
      exact max_sub_smoothMax_le hα b c
  simpa using (tendsto_const_nhds (x := max b c)).sub hsub

/-- Uniform upper error bound `|b| - smoothAbs α b ≤ (α * Real.exp 1)⁻¹` for `0 < α`. -/
theorem abs_sub_smoothAbs_le {α : ℝ} (hα : 0 < α) (b : ℝ) :
    |b| - smoothAbs α b ≤ (α * Real.exp 1)⁻¹ := by
  rw [abs_eq_max_neg, smoothAbs_eq_smoothMax]
  exact max_sub_smoothMax_le hα b (-b)

/-- Uniform two-sided error bound `|(|b| - smoothAbs α b)| ≤ (α * Real.exp 1)⁻¹` for `0 < α`. -/
theorem abs_abs_sub_smoothAbs_le {α : ℝ} (hα : 0 < α) (b : ℝ) :
    |(|b| - smoothAbs α b)| ≤ (α * Real.exp 1)⁻¹ := by
  rw [abs_of_nonneg (sub_nonneg.mpr (smoothAbs_le_abs hα.le b))]
  exact abs_sub_smoothAbs_le hα b

/-- As `α → +∞`, `smoothAbs α b` converges to `|b|`. -/
theorem tendsto_smoothAbs_atTop (b : ℝ) :
    Tendsto (fun α : ℝ ↦ smoothAbs α b) atTop (𝓝 |b|) := by
  simpa only [smoothAbs_eq_smoothMax, abs_eq_max_neg] using tendsto_smoothMax_atTop b (-b)

/-- Off the modulus tie locus `|b| = |c|`, `smoothAbsMaxSelector α b c` converges to
`absMaxSelector b c` as `α → +∞`. -/
theorem tendsto_smoothAbsMaxSelector_atTop {b c : ℝ} (hbc : |b| ≠ |c|) :
    Tendsto (fun α : ℝ ↦ smoothAbsMaxSelector α b c) atTop (𝓝 (absMaxSelector b c)) := by
  have hdiff : Tendsto (fun α : ℝ ↦ smoothAbs α b - smoothAbs α c) atTop (𝓝 (|b| - |c|)) :=
    (tendsto_smoothAbs_atTop b).sub (tendsto_smoothAbs_atTop c)
  rcases lt_or_gt_of_ne hbc with hlt | hgt
  · have hsel : absMaxSelector b c = c := by
      simp [absMaxSelector_def, not_le.mpr hlt]
    have hneg_lim : |b| - |c| < 0 := sub_neg.mpr hlt
    have harg1 : Tendsto (fun α : ℝ ↦ α * (smoothAbs α b - smoothAbs α c)) atTop atBot :=
      Filter.Tendsto.atTop_mul_neg hneg_lim tendsto_id hdiff
    have harg2 : Tendsto (fun α : ℝ ↦ -α * (smoothAbs α b - smoothAbs α c)) atTop atTop := by
      have hneg_arg :
          (fun α : ℝ ↦ -α * (smoothAbs α b - smoothAbs α c)) =
            fun α : ℝ ↦ -(α * (smoothAbs α b - smoothAbs α c)) := by
        ext α
        ring
      rw [hneg_arg]
      exact tendsto_neg_atBot_atTop.comp harg1
    have hs1 : Tendsto
        (fun α : ℝ ↦ Real.sigmoid (α * (smoothAbs α b - smoothAbs α c)) * b) atTop (𝓝 (0 * b)) :=
      (Real.tendsto_sigmoid_atBot.comp harg1).mul_const b
    have hs2 : Tendsto
        (fun α : ℝ ↦ Real.sigmoid (-α * (smoothAbs α b - smoothAbs α c)) * c) atTop (𝓝 (1 * c)) :=
      (Real.tendsto_sigmoid_atTop.comp harg2).mul_const c
    rw [hsel]
    simpa [smoothAbsMaxSelector_def] using hs1.add hs2
  · have hsel : absMaxSelector b c = b := by
      simp [absMaxSelector_def, hgt.le]
    have hpos_lim : 0 < |b| - |c| := sub_pos.mpr hgt
    have harg1 : Tendsto (fun α : ℝ ↦ α * (smoothAbs α b - smoothAbs α c)) atTop atTop :=
      Filter.Tendsto.atTop_mul_pos hpos_lim tendsto_id hdiff
    have harg2 : Tendsto (fun α : ℝ ↦ -α * (smoothAbs α b - smoothAbs α c)) atTop atBot := by
      have hneg_arg :
          (fun α : ℝ ↦ -α * (smoothAbs α b - smoothAbs α c)) =
            fun α : ℝ ↦ -(α * (smoothAbs α b - smoothAbs α c)) := by
        ext α
        ring
      rw [hneg_arg]
      exact tendsto_neg_atTop_atBot.comp harg1
    have hs1 : Tendsto
        (fun α : ℝ ↦ Real.sigmoid (α * (smoothAbs α b - smoothAbs α c)) * b) atTop (𝓝 (1 * b)) :=
      (Real.tendsto_sigmoid_atTop.comp harg1).mul_const b
    have hs2 : Tendsto
        (fun α : ℝ ↦ Real.sigmoid (-α * (smoothAbs α b - smoothAbs α c)) * c) atTop (𝓝 (0 * c)) :=
      (Real.tendsto_sigmoid_atBot.comp harg2).mul_const c
    rw [hsel]
    simpa [smoothAbsMaxSelector_def] using hs1.add hs2

end ErrorBoundsAndConvergence

/-! ### 4. Perturbation Bounds for Nonsmooth Selectors -/

section PerturbationBounds

/-- Perturbation bound `|max b c - b| ≤ |c - b|` for the binary maximum. -/
theorem abs_max_sub_le (b c : ℝ) : |max b c - b| ≤ |c - b| := by
  rcases le_total c b with hcb | hbc
  · rw [max_eq_left hcb, sub_self, abs_zero]
    exact abs_nonneg (c - b)
  · rw [max_eq_right hbc]

/-- Perturbation bound `|absMaxSelector b c - x| ≤ max |b - x| |c - x|` relative to any anchor `x`.
-/
theorem abs_absMaxSelector_sub_le (b c x : ℝ) :
    |absMaxSelector b c - x| ≤ max |b - x| |c - x| := by
  rcases absMaxSelector_eq_left_or_right b c with h | h <;> rw [h]
  · exact le_max_left |b - x| |c - x|
  · exact le_max_right |b - x| |c - x|

end PerturbationBounds

/-! ### 5. Sharpness and Non-Vacuity Witnesses -/

section Witnesses

/-- Strict suboptimality witness for finite `α`: `smoothMax 1 0 1 < max 0 1`. -/
theorem smoothMax_one_zero_one_lt_max : smoothMax 1 0 1 < max (0 : ℝ) 1 := by
  rw [smoothMax_def]
  have hmax : max (0 : ℝ) 1 = 1 := by norm_num
  have harg : -1 * ((0 : ℝ) - 1) = 1 := by ring
  rw [hmax, mul_zero, zero_add, harg, mul_one]
  exact Real.sigmoid_lt_one 1

/-- Positive off-tie-locus convergence witness at `(2, -1)`:
`smoothAbsMaxSelector α 2 (-1) → 2 = absMaxSelector 2 (-1)` as `α → +∞`. -/
theorem tendsto_smoothAbsMaxSelector_two_neg_one :
    absMaxSelector 2 (-1) = 2 ∧
      Tendsto (fun α : ℝ ↦ smoothAbsMaxSelector α 2 (-1)) atTop (𝓝 2) := by
  have hsel : absMaxSelector 2 (-1) = 2 := by
    rw [absMaxSelector_def]
    norm_num
  have hne : |(2 : ℝ)| ≠ |(-1 : ℝ)| := by norm_num
  refine ⟨hsel, ?_⟩
  simpa only [hsel] using tendsto_smoothAbsMaxSelector_atTop hne

/-- Sharpness witness on the opposite-sign tie locus `(1, -1)`: for every `α : ℝ`,
`smoothAbsMaxSelector α 1 (-1) = 0`, whereas `absMaxSelector 1 (-1) = 1`. -/
theorem smoothAbsMaxSelector_one_neg_one_ne_absMaxSelector (α : ℝ) :
    smoothAbsMaxSelector α 1 (-1) = 0 ∧
      absMaxSelector 1 (-1) = 1 ∧
      smoothAbsMaxSelector α 1 (-1) ≠ absMaxSelector 1 (-1) := by
  have hs : smoothAbsMaxSelector α 1 (-1) = 0 := smoothAbsMaxSelector_neg_self α 1
  have ha : absMaxSelector 1 (-1) = 1 := by
    rw [absMaxSelector_def]
    norm_num
  exact ⟨hs, ha, by rw [hs, ha]; norm_num⟩

/-- Non-convergence to `absMaxSelector 1 (-1)` at `(1, -1)`, proving that the hypothesis
`|b| ≠ |c|` in `tendsto_smoothAbsMaxSelector_atTop` is sharp and cannot be omitted. -/
theorem not_tendsto_smoothAbsMaxSelector_one_neg_one :
    Tendsto (fun α : ℝ ↦ smoothAbsMaxSelector α 1 (-1)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun α : ℝ ↦ smoothAbsMaxSelector α 1 (-1)) atTop
        (𝓝 (absMaxSelector 1 (-1))) := by
  have hconst : (fun α : ℝ ↦ smoothAbsMaxSelector α 1 (-1)) = fun _ : ℝ ↦ (0 : ℝ) := by
    ext α
    exact smoothAbsMaxSelector_neg_self α 1
  have ht0 : Tendsto (fun α : ℝ ↦ smoothAbsMaxSelector α 1 (-1)) atTop (𝓝 0) := by
    rw [hconst]
    exact tendsto_const_nhds
  refine ⟨ht0, fun hbad ↦ ?_⟩
  have hlim_eq : (0 : ℝ) = absMaxSelector 1 (-1) := tendsto_nhds_unique ht0 hbad
  have ha : absMaxSelector 1 (-1) = 1 :=
    (smoothAbsMaxSelector_one_neg_one_ne_absMaxSelector 0).2.1
  linarith

end Witnesses

end PaperLib.NumericalAnalysis
