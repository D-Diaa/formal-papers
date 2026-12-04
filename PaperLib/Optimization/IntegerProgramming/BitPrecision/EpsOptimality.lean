module

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Componentwise Relative Perturbations and Perturbed $\varepsilon$-Optimality

Reusable optimization infrastructure for componentwise relative objective perturbations,
Orlin–Schulz–Sengupta perturbed $\varepsilon$-optimality, invariance under affine variable
translations and binary variable complementations, comparison with conventional
$(1 - \delta)$-optimality, and sharp approximation and relative objective-loss bounds over
coordinate spaces `ι → ℝ`.

## Main definitions

- `PaperLib.Optimization.IsRelPerturbation`: componentwise relative `ε`-perturbation
  `|c' j - c j| ≤ ε * |c j|`.
- `PaperLib.Optimization.IsSignSplitPerturbation`: Orlin–Schulz–Sengupta sign-split interval
  characterization of componentwise relative perturbations.
- `PaperLib.Optimization.IsLinearMaxOptimal`: exact linear maximization optimality over `F`.
- `PaperLib.Optimization.IsPerturbedEpsOptimal`: Orlin–Schulz–Sengupta perturbed
  `ε`-optimality over `F`.
- `PaperLib.Optimization.IsConventionalEpsOptimal`: conventional multiplicative
  `(1 - δ)`-optimality over `F`.
- `PaperLib.Optimization.relativeObjLoss`: relative objective loss
  `|c ⬝ᵥ xApprox - c ⬝ᵥ xOpt| / |c ⬝ᵥ xOpt|`.
- `PaperLib.Optimization.flipVec`, `PaperLib.Optimization.flipCoeff`: coordinatewise binary
  complementation and objective sign-flip maps on `s : Set ι`.

## Main results

- **Componentwise relative and sign-split perturbations**:
  `PaperLib.Optimization.isRelPerturbation_refl`, `PaperLib.Optimization.IsRelPerturbation.mono`,
  `PaperLib.Optimization.isRelPerturbation_zero_iff`,
  `PaperLib.Optimization.isRelPerturbation_zero_left_iff`,
  `PaperLib.Optimization.IsRelPerturbation.neg`,
  `PaperLib.Optimization.isRelPerturbation_neg_iff`,
  `PaperLib.Optimization.IsRelPerturbation.smul`,
  `PaperLib.Optimization.IsRelPerturbation.nonneg_of_exists_ne_zero`,
  `PaperLib.Optimization.IsRelPerturbation.nonneg_of_ne_zero`,
  `PaperLib.Optimization.IsRelPerturbation.eq_zero_of_eq_zero`,
  `PaperLib.Optimization.IsRelPerturbation.nonneg_of_nonneg`,
  `PaperLib.Optimization.IsRelPerturbation.nonpos_of_nonpos`,
  `PaperLib.Optimization.IsRelPerturbation.pos_of_pos`,
  `PaperLib.Optimization.IsRelPerturbation.neg_of_neg`,
  `PaperLib.Optimization.IsRelPerturbation.eq_zero_iff`,
  `PaperLib.Optimization.IsRelPerturbation.pos_iff`,
  `PaperLib.Optimization.IsRelPerturbation.neg_iff`,
  `PaperLib.Optimization.IsRelPerturbation.nonneg_iff`,
  `PaperLib.Optimization.IsRelPerturbation.nonpos_iff`,
  `PaperLib.Optimization.isSignSplitPerturbation_iff_isRelPerturbation`,
  `PaperLib.Optimization.isSignSplitPerturbation_iff_of_nonneg`.
- **Optimality notions and relative objective loss**:
  `PaperLib.Optimization.isLinearMaxOptimal_iff_isMaxOn`,
  `PaperLib.Optimization.IsLinearMaxOptimal.obj_eq`,
  `PaperLib.Optimization.isPerturbedEpsOptimal_iff_exists_relPerturbation`,
  `PaperLib.Optimization.isPerturbedEpsOptimal_iff_exists_isLinearMaxOptimal`,
  `PaperLib.Optimization.IsLinearMaxOptimal.isPerturbedEpsOptimal`,
  `PaperLib.Optimization.isPerturbedEpsOptimal_zero_iff`,
  `PaperLib.Optimization.IsPerturbedEpsOptimal.mono`,
  `PaperLib.Optimization.isConventionalEpsOptimal_zero_iff`,
  `PaperLib.Optimization.IsConventionalEpsOptimal.mono_of_nonneg_obj`,
  `PaperLib.Optimization.relativeObjLoss_nonneg`,
  `PaperLib.Optimization.relativeObjLoss_self`,
  `PaperLib.Optimization.relativeObjLoss_eq_relativeOptimalityGap`,
  `PaperLib.Optimization.relativeObjLoss_le_of_isConventionalEpsOptimal`.
- **Invariance and conventional counterexamples**:
  `PaperLib.Optimization.flipVec_involutive`,
  `PaperLib.Optimization.IsBinaryVec.flipVec`,
  `PaperLib.Optimization.isBinaryVec_flipVec_iff`,
  `PaperLib.Optimization.flipCoeff_involutive`,
  `PaperLib.Optimization.isRelPerturbation_flipCoeff_iff`,
  `PaperLib.Optimization.isSignSplitPerturbation_flipCoeff_iff`,
  `PaperLib.Optimization.isLinearMaxOptimal_image_add_iff`,
  `PaperLib.Optimization.isPerturbedEpsOptimal_image_add_iff`,
  `PaperLib.Optimization.flipCoeff_dotProduct_flipVec_sub`,
  `PaperLib.Optimization.isLinearMaxOptimal_image_flipVec_iff`,
  `PaperLib.Optimization.isPerturbedEpsOptimal_image_flipVec_iff`,
  `PaperLib.Optimization.not_isConventionalEpsOptimal_self_of_neg_opt`,
  `PaperLib.Optimization.exists_fin_one_not_translation_invariant_isConventionalEpsOptimal`,
  `PaperLib.Optimization.exists_fin_one_not_flipVec_invariant_isConventionalEpsOptimal`.
- **Orlin–Schulz–Sengupta approximation, downward refinement, and sharpness**:
  `PaperLib.Optimization.orlin_schulz_sengupta_chain`,
  `PaperLib.Optimization.isConventionalEpsOptimal_of_isPerturbedEpsOptimal`,
  `PaperLib.Optimization.isConventionalEpsOptimal_of_isPerturbedEpsOptimal_binary`,
  `PaperLib.Optimization.relativeObjLoss_le_of_isPerturbedEpsOptimal`,
  `PaperLib.Optimization.relativeObjLoss_le_of_isPerturbedEpsOptimal_binary`,
  `PaperLib.Optimization.isSignSplitPerturbation_of_downward`,
  `PaperLib.Optimization.isConventionalEpsOptimal_of_downward`,
  `PaperLib.Optimization.relativeObjLoss_le_of_downward`,
  `PaperLib.Optimization.exists_fin_one_isRelPerturbation_one_zero_of_pos`,
  `PaperLib.Optimization.orlin_schulz_sengupta_sharp_fin_two`,
  `PaperLib.Optimization.downward_perturbation_sharp_fin_two`.

## References

- J. B. Orlin, A. S. Schulz, and S. Sengupta, "$\varepsilon$-optimization schemes and $L$-bit
  precision (extended abstract)", *Proceedings of the Thirty-Second Annual ACM Symposium on Theory
  of Computing* (STOC 2000), 2000, DOI: 10.1145/335305.335377; journal version:
  *Discrete Applied Mathematics* (2008).
- M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, Springer, 1993, DOI: 10.1007/978-3-642-78240-4.
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer, 2003.
-/

public section

open Optimization (IsBinaryVec isBinaryVec_iff isBinaryVec_zero isBinaryVec_one
  isBinary_ite relativeOptimalityGap relativeOptimalityGap_apply relativeOptimalityGap_le_iff)

namespace PaperLib.Optimization

/-! ### Componentwise relative and sign-split objective perturbations -/

section Perturbations

variable {ι : Type*}

/-- Componentwise relative `ε`-perturbation of an objective vector `c : ι → ℝ`:
`|c' j - c j| ≤ ε * |c j|` for every coordinate `j : ι`. -/
@[expose] def IsRelPerturbation (ε : ℝ) (c c' : ι → ℝ) : Prop :=
  ∀ j : ι, |c' j - c j| ≤ ε * |c j|

lemma isRelPerturbation_def (ε : ℝ) (c c' : ι → ℝ) :
    IsRelPerturbation ε c c' = (∀ j : ι, |c' j - c j| ≤ ε * |c j|) := by rfl

@[grind =]
lemma isRelPerturbation_iff {ε : ℝ} {c c' : ι → ℝ} :
    IsRelPerturbation ε c c' ↔ ∀ j : ι, |c' j - c j| ≤ ε * |c j| := by rfl

/-- Every vector `c` is an `ε`-relative perturbation of itself whenever `0 ≤ ε`. -/
theorem isRelPerturbation_refl {ε : ℝ} (hε : 0 ≤ ε) (c : ι → ℝ) :
    IsRelPerturbation ε c c :=
  fun j ↦ by simp [mul_nonneg hε (abs_nonneg (c j))]

/-- Monotonicity of `IsRelPerturbation` in the relative tolerance `ε`. -/
theorem IsRelPerturbation.mono {ε₁ ε₂ : ℝ} {c c' : ι → ℝ}
    (hε : ε₁ ≤ ε₂) (h : IsRelPerturbation ε₁ c c') :
    IsRelPerturbation ε₂ c c' :=
  fun j ↦ (h j).trans (mul_le_mul_of_nonneg_right hε (abs_nonneg (c j)))

/-- At `ε = 0`, `IsRelPerturbation 0 c c'` holds if and only if `c' = c`. -/
theorem isRelPerturbation_zero_iff {c c' : ι → ℝ} :
    IsRelPerturbation 0 c c' ↔ c' = c := by
  rw [isRelPerturbation_iff, funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [zero_mul, abs_nonpos_iff, sub_eq_zero]

/-- Relative perturbation of the zero vector forces `c' = 0` for any `ε : ℝ`. -/
theorem isRelPerturbation_zero_left_iff {ε : ℝ} {c' : ι → ℝ} :
    IsRelPerturbation ε (0 : ι → ℝ) c' ↔ c' = 0 := by
  rw [isRelPerturbation_iff, funext_iff]
  refine forall_congr' fun j ↦ ?_
  simp [abs_nonpos_iff]

/-- Simultaneous negation of `c` and `c'` preserves `IsRelPerturbation`. -/
theorem IsRelPerturbation.neg {ε : ℝ} {c c' : ι → ℝ} (h : IsRelPerturbation ε c c') :
    IsRelPerturbation ε (-c) (-c') := by
  intro j
  have hj := h j
  simp only [Pi.neg_apply, abs_neg]
  rw [show -c' j - -c j = -(c' j - c j) by ring, abs_neg]
  exact hj

/-- `IsRelPerturbation` is invariant under simultaneous negation of `c` and `c'`. -/
theorem isRelPerturbation_neg_iff {ε : ℝ} {c c' : ι → ℝ} :
    IsRelPerturbation ε (-c) (-c') ↔ IsRelPerturbation ε c c' :=
  ⟨fun h ↦ by simpa using h.neg, IsRelPerturbation.neg⟩

/-- Simultaneous scalar multiplication of `c` and `c'` preserves `IsRelPerturbation`. -/
theorem IsRelPerturbation.smul {ε : ℝ} {c c' : ι → ℝ}
    (h : IsRelPerturbation ε c c') (a : ℝ) :
    IsRelPerturbation ε (a • c) (a • c') := by
  intro j
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
  calc
    |a| * |c' j - c j| ≤ |a| * (ε * |c j|) :=
      mul_le_mul_of_nonneg_left (h j) (abs_nonneg a)
    _ = ε * (|a| * |c j|) := by ring

/-- If `IsRelPerturbation ε c c'` holds and `c` has at least one nonzero coordinate, then
`0 ≤ ε`. -/
theorem IsRelPerturbation.nonneg_of_exists_ne_zero {ε : ℝ} {c c' : ι → ℝ}
    (h : IsRelPerturbation ε c c') (hne : ∃ j : ι, c j ≠ 0) :
    0 ≤ ε := by
  rcases hne with ⟨j, hj⟩
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h j)) (abs_pos.mpr hj)

/-- If `IsRelPerturbation ε c c'` holds and `c ≠ 0`, then `0 ≤ ε`. -/
theorem IsRelPerturbation.nonneg_of_ne_zero {ε : ℝ} {c c' : ι → ℝ}
    (h : IsRelPerturbation ε c c') (hc : c ≠ 0) :
    0 ≤ ε :=
  h.nonneg_of_exists_ne_zero (Function.ne_iff.mp hc)

/-- Any relative perturbation vanishes at every coordinate where `c` vanishes. -/
theorem IsRelPerturbation.eq_zero_of_eq_zero {ε : ℝ} {c c' : ι → ℝ}
    (h : IsRelPerturbation ε c c') {j : ι} (hj : c j = 0) :
    c' j = 0 := by
  have hle := h j
  rw [hj, sub_zero, abs_zero, mul_zero, abs_nonpos_iff] at hle
  exact hle

/-- For `ε ≤ 1`, relative perturbation preserves coordinatewise nonnegativity. -/
theorem IsRelPerturbation.nonneg_of_nonneg {ε : ℝ} {c c' : ι → ℝ}
    (h : IsRelPerturbation ε c c') (hε : ε ≤ 1) {j : ι} (hj : 0 ≤ c j) :
    0 ≤ c' j := by
  have hle := h j
  rw [abs_of_nonneg hj, abs_le] at hle
  have h1 : 0 ≤ (1 - ε) * c j := mul_nonneg (sub_nonneg.mpr hε) hj
  linarith

/-- For `ε ≤ 1`, relative perturbation preserves coordinatewise nonpositivity. -/
theorem IsRelPerturbation.nonpos_of_nonpos {ε : ℝ} {c c' : ι → ℝ}
    (h : IsRelPerturbation ε c c') (hε : ε ≤ 1) {j : ι} (hj : c j ≤ 0) :
    c' j ≤ 0 := by
  have hneg := h.neg.nonneg_of_nonneg hε (j := j) (by simp [hj])
  simpa using hneg

/-- Strict positivity preservation: when `ε < 1`, `0 < c j` implies `0 < c' j`. -/
theorem IsRelPerturbation.pos_of_pos {ε : ℝ} {c c' : ι → ℝ}
    (h : IsRelPerturbation ε c c') (hε : ε < 1) {j : ι} (hj : 0 < c j) :
    0 < c' j := by
  have hle := h j
  rw [abs_of_pos hj, abs_le] at hle
  have h1 : 0 < (1 - ε) * c j := mul_pos (sub_pos.mpr hε) hj
  linarith

/-- Strict negativity preservation: when `ε < 1`, `c j < 0` implies `c' j < 0`. -/
theorem IsRelPerturbation.neg_of_neg {ε : ℝ} {c c' : ι → ℝ}
    (h : IsRelPerturbation ε c c') (hε : ε < 1) {j : ι} (hj : c j < 0) :
    c' j < 0 := by
  have hpos := h.neg.pos_of_pos hε (j := j) (by simp [hj])
  simpa using hpos

/-- Zero-coordinate equivalence under `IsRelPerturbation` when `ε < 1`. -/
theorem IsRelPerturbation.eq_zero_iff {ε : ℝ} {c c' : ι → ℝ}
    (h : IsRelPerturbation ε c c') (hε : ε < 1) (j : ι) :
    c' j = 0 ↔ c j = 0 := by
  refine ⟨fun hj' ↦ ?_, h.eq_zero_of_eq_zero⟩
  rcases lt_trichotomy (c j) 0 with hlt | heq | hgt
  · exact absurd hj' (h.neg_of_neg hε hlt).ne
  · exact heq
  · exact absurd hj' (h.pos_of_pos hε hgt).ne'

/-- Exact strict-positivity preservation under `IsRelPerturbation` when `ε < 1`. -/
theorem IsRelPerturbation.pos_iff {ε : ℝ} {c c' : ι → ℝ}
    (h : IsRelPerturbation ε c c') (hε : ε < 1) (j : ι) :
    0 < c' j ↔ 0 < c j := by
  refine ⟨fun hj' ↦ ?_, h.pos_of_pos hε⟩
  by_contra hle
  have hnp : c' j ≤ 0 := h.nonpos_of_nonpos hε.le (not_lt.mp hle)
  linarith

/-- Exact strict-negativity preservation under `IsRelPerturbation` when `ε < 1`. -/
theorem IsRelPerturbation.neg_iff {ε : ℝ} {c c' : ι → ℝ}
    (h : IsRelPerturbation ε c c') (hε : ε < 1) (j : ι) :
    c' j < 0 ↔ c j < 0 := by
  refine ⟨fun hj' ↦ ?_, h.neg_of_neg hε⟩
  by_contra hge
  have hnn : 0 ≤ c' j := h.nonneg_of_nonneg hε.le (not_lt.mp hge)
  linarith

/-- Exact nonnegativity preservation under `IsRelPerturbation` when `ε < 1`. -/
theorem IsRelPerturbation.nonneg_iff {ε : ℝ} {c c' : ι → ℝ}
    (h : IsRelPerturbation ε c c') (hε : ε < 1) (j : ι) :
    0 ≤ c' j ↔ 0 ≤ c j := by
  rw [← not_lt, h.neg_iff hε, not_lt]

/-- Exact nonpositivity preservation under `IsRelPerturbation` when `ε < 1`. -/
theorem IsRelPerturbation.nonpos_iff {ε : ℝ} {c c' : ι → ℝ}
    (h : IsRelPerturbation ε c c') (hε : ε < 1) (j : ι) :
    c' j ≤ 0 ↔ c j ≤ 0 := by
  rw [← not_lt, h.pos_iff hε, not_lt]

/-- Orlin–Schulz–Sengupta sign-split interval form of a componentwise relative `ε`-perturbation:
for every `j : ι`, `(1 - ε) * c j ≤ c' j ≤ (1 + ε) * c j` when `0 ≤ c j`, and
`(1 + ε) * c j ≤ c' j ≤ (1 - ε) * c j` when `c j < 0`. -/
@[expose] def IsSignSplitPerturbation (ε : ℝ) (c c' : ι → ℝ) : Prop :=
  ∀ j : ι,
    (0 ≤ c j → (1 - ε) * c j ≤ c' j ∧ c' j ≤ (1 + ε) * c j) ∧
      (c j < 0 → (1 + ε) * c j ≤ c' j ∧ c' j ≤ (1 - ε) * c j)

lemma isSignSplitPerturbation_def (ε : ℝ) (c c' : ι → ℝ) :
    IsSignSplitPerturbation ε c c' =
      (∀ j : ι,
        (0 ≤ c j → (1 - ε) * c j ≤ c' j ∧ c' j ≤ (1 + ε) * c j) ∧
          (c j < 0 → (1 + ε) * c j ≤ c' j ∧ c' j ≤ (1 - ε) * c j)) := rfl

@[grind =]
lemma isSignSplitPerturbation_iff {ε : ℝ} {c c' : ι → ℝ} :
    IsSignSplitPerturbation ε c c' ↔
      ∀ j : ι,
        (0 ≤ c j → (1 - ε) * c j ≤ c' j ∧ c' j ≤ (1 + ε) * c j) ∧
          (c j < 0 → (1 + ε) * c j ≤ c' j ∧ c' j ≤ (1 - ε) * c j) := Iff.rfl

/-- Exact equivalence between the Orlin–Schulz–Sengupta sign-split interval condition
`IsSignSplitPerturbation` and the absolute-value condition `IsRelPerturbation`. -/
theorem isSignSplitPerturbation_iff_isRelPerturbation {ε : ℝ} {c c' : ι → ℝ} :
    IsSignSplitPerturbation ε c c' ↔ IsRelPerturbation ε c c' := by
  rw [isSignSplitPerturbation_iff, isRelPerturbation_iff]
  refine forall_congr' fun j ↦ ?_
  rcases le_or_gt 0 (c j) with hnn | hneg
  · rw [abs_of_nonneg hnn, abs_le]
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨fun _ ↦ ⟨by linarith [h1], by linarith [h2]⟩,
      fun hlt ↦ absurd hlt (not_lt.mpr hnn)⟩⟩
    obtain ⟨h1, h2⟩ := h.1 hnn
    exact ⟨by linarith [h1], by linarith [h2]⟩
  · rw [abs_of_neg hneg, abs_le]
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨fun hge ↦ absurd hge (not_le.mpr hneg),
      fun _ ↦ ⟨by linarith [h1], by linarith [h2]⟩⟩⟩
    obtain ⟨h1, h2⟩ := h.2 hneg
    exact ⟨by linarith [h1], by linarith [h2]⟩

/-- Convert `IsSignSplitPerturbation` to `IsRelPerturbation`. -/
theorem IsSignSplitPerturbation.isRelPerturbation {ε : ℝ} {c c' : ι → ℝ}
    (h : IsSignSplitPerturbation ε c c') :
    IsRelPerturbation ε c c' :=
  isSignSplitPerturbation_iff_isRelPerturbation.mp h

/-- Convert `IsRelPerturbation` to `IsSignSplitPerturbation`. -/
theorem IsRelPerturbation.isSignSplitPerturbation {ε : ℝ} {c c' : ι → ℝ}
    (h : IsRelPerturbation ε c c') :
    IsSignSplitPerturbation ε c c' :=
  isSignSplitPerturbation_iff_isRelPerturbation.mpr h

/-- For a nonnegative objective `0 ≤ c`, `IsSignSplitPerturbation ε c c'` reduces to the single
interval condition `∀ j, (1 - ε) * c j ≤ c' j ∧ c' j ≤ (1 + ε) * c j`. -/
theorem isSignSplitPerturbation_iff_of_nonneg {ε : ℝ} {c c' : ι → ℝ} (hc : 0 ≤ c) :
    IsSignSplitPerturbation ε c c' ↔
      ∀ j : ι, (1 - ε) * c j ≤ c' j ∧ c' j ≤ (1 + ε) * c j := by
  rw [isSignSplitPerturbation_iff]
  exact forall_congr' fun j ↦
    ⟨fun h ↦ h.1 (hc j), fun h ↦ ⟨fun _ ↦ h, fun hlt ↦ absurd hlt (not_lt.mpr (hc j))⟩⟩

/-- Reflexivity of `IsSignSplitPerturbation` for `0 ≤ ε`. -/
theorem isSignSplitPerturbation_refl {ε : ℝ} (hε : 0 ≤ ε) (c : ι → ℝ) :
    IsSignSplitPerturbation ε c c :=
  (isRelPerturbation_refl hε c).isSignSplitPerturbation

/-- Monotonicity of `IsSignSplitPerturbation` in `ε`. -/
theorem IsSignSplitPerturbation.mono {ε₁ ε₂ : ℝ} {c c' : ι → ℝ}
    (hε : ε₁ ≤ ε₂) (h : IsSignSplitPerturbation ε₁ c c') :
    IsSignSplitPerturbation ε₂ c c' :=
  (h.isRelPerturbation.mono hε).isSignSplitPerturbation

/-- At `ε = 0`, `IsSignSplitPerturbation 0 c c'` holds if and only if `c' = c`. -/
theorem isSignSplitPerturbation_zero_iff {c c' : ι → ℝ} :
    IsSignSplitPerturbation 0 c c' ↔ c' = c :=
  isSignSplitPerturbation_iff_isRelPerturbation.trans isRelPerturbation_zero_iff

/-- Simultaneous negation of `c` and `c'` preserves `IsSignSplitPerturbation`. -/
theorem IsSignSplitPerturbation.neg {ε : ℝ} {c c' : ι → ℝ}
    (h : IsSignSplitPerturbation ε c c') :
    IsSignSplitPerturbation ε (-c) (-c') :=
  h.isRelPerturbation.neg.isSignSplitPerturbation

end Perturbations

/-! ### Perturbed $\varepsilon$-optimality, conventional $(1 - \delta)$-optimality, and loss -/

section EpsOptimalityDefs

variable {ι : Type*} [Fintype ι]

/-- Exact linear maximization optimality of `xStar` for objective `c` over feasible set `F`:
`xStar ∈ F` and `c ⬝ᵥ x ≤ c ⬝ᵥ xStar` for all `x ∈ F`. -/
@[expose] def IsLinearMaxOptimal (F : Set (ι → ℝ)) (c xStar : ι → ℝ) : Prop :=
  xStar ∈ F ∧ ∀ x ∈ F, c ⬝ᵥ x ≤ c ⬝ᵥ xStar

lemma isLinearMaxOptimal_def (F : Set (ι → ℝ)) (c xStar : ι → ℝ) :
    IsLinearMaxOptimal F c xStar = (xStar ∈ F ∧ ∀ x ∈ F, c ⬝ᵥ x ≤ c ⬝ᵥ xStar) := rfl

@[grind =]
lemma isLinearMaxOptimal_iff {F : Set (ι → ℝ)} {c xStar : ι → ℝ} :
    IsLinearMaxOptimal F c xStar ↔ xStar ∈ F ∧ ∀ x ∈ F, c ⬝ᵥ x ≤ c ⬝ᵥ xStar := Iff.rfl

/-- Any linear-maximization optimal point belongs to `F`. -/
theorem IsLinearMaxOptimal.mem {F : Set (ι → ℝ)} {c xStar : ι → ℝ}
    (h : IsLinearMaxOptimal F c xStar) : xStar ∈ F := h.1

/-- Any linear-maximization optimal point dominates every feasible point in `c ⬝ᵥ ·`. -/
theorem IsLinearMaxOptimal.le {F : Set (ι → ℝ)} {c xStar x : ι → ℝ}
    (h : IsLinearMaxOptimal F c xStar) (hx : x ∈ F) : c ⬝ᵥ x ≤ c ⬝ᵥ xStar := h.2 x hx

/-- Any two linear-maximization optimal points over `F` attain equal objective value. -/
theorem IsLinearMaxOptimal.obj_eq {F : Set (ι → ℝ)} {c x₁ x₂ : ι → ℝ}
    (h₁ : IsLinearMaxOptimal F c x₁) (h₂ : IsLinearMaxOptimal F c x₂) :
    c ⬝ᵥ x₁ = c ⬝ᵥ x₂ :=
  le_antisymm (h₂.le h₁.mem) (h₁.le h₂.mem)

/-- Bridge between `IsLinearMaxOptimal` and Mathlib's `IsMaxOn`. -/
theorem isLinearMaxOptimal_iff_isMaxOn {F : Set (ι → ℝ)} {c xStar : ι → ℝ} :
    IsLinearMaxOptimal F c xStar ↔ xStar ∈ F ∧ IsMaxOn (fun x ↦ c ⬝ᵥ x) F xStar := by
  rw [isLinearMaxOptimal_iff, isMaxOn_iff]

/-- Orlin–Schulz–Sengupta perturbed `ε`-optimality of `xStar` for objective `c` over `F`:
`xStar ∈ F` and `xStar` maximizes `c' ⬝ᵥ ·` over `F` for some `c'` satisfying
`IsSignSplitPerturbation ε c c'`. -/
@[expose] def IsPerturbedEpsOptimal (ε : ℝ) (F : Set (ι → ℝ)) (c xStar : ι → ℝ) : Prop :=
  xStar ∈ F ∧ ∃ c' : ι → ℝ, IsSignSplitPerturbation ε c c' ∧ ∀ x ∈ F, c' ⬝ᵥ x ≤ c' ⬝ᵥ xStar

lemma isPerturbedEpsOptimal_def (ε : ℝ) (F : Set (ι → ℝ)) (c xStar : ι → ℝ) :
    IsPerturbedEpsOptimal ε F c xStar =
      (xStar ∈ F ∧ ∃ c' : ι → ℝ, IsSignSplitPerturbation ε c c' ∧
        ∀ x ∈ F, c' ⬝ᵥ x ≤ c' ⬝ᵥ xStar) := rfl

@[grind =]
lemma isPerturbedEpsOptimal_iff {ε : ℝ} {F : Set (ι → ℝ)} {c xStar : ι → ℝ} :
    IsPerturbedEpsOptimal ε F c xStar ↔
      xStar ∈ F ∧ ∃ c' : ι → ℝ, IsSignSplitPerturbation ε c c' ∧
        ∀ x ∈ F, c' ⬝ᵥ x ≤ c' ⬝ᵥ xStar := Iff.rfl

/-- Any perturbed `ε`-optimal point belongs to `F`. -/
theorem IsPerturbedEpsOptimal.mem {ε : ℝ} {F : Set (ι → ℝ)} {c xStar : ι → ℝ}
    (h : IsPerturbedEpsOptimal ε F c xStar) : xStar ∈ F := h.1

/-- Characterization of `IsPerturbedEpsOptimal` via `IsRelPerturbation`. -/
theorem isPerturbedEpsOptimal_iff_exists_relPerturbation {ε : ℝ} {F : Set (ι → ℝ)}
    {c xStar : ι → ℝ} :
    IsPerturbedEpsOptimal ε F c xStar ↔
      xStar ∈ F ∧ ∃ c' : ι → ℝ, IsRelPerturbation ε c c' ∧ ∀ x ∈ F, c' ⬝ᵥ x ≤ c' ⬝ᵥ xStar := by
  rw [isPerturbedEpsOptimal_iff]
  exact and_congr_right' <| exists_congr fun _ ↦
    and_congr_left' isSignSplitPerturbation_iff_isRelPerturbation

/-- Characterization of `IsPerturbedEpsOptimal` via existence of a relative perturbation `c'` for
which `IsLinearMaxOptimal F c' xStar` holds. -/
theorem isPerturbedEpsOptimal_iff_exists_isLinearMaxOptimal {ε : ℝ} {F : Set (ι → ℝ)}
    {c xStar : ι → ℝ} :
    IsPerturbedEpsOptimal ε F c xStar ↔
      ∃ c' : ι → ℝ, IsRelPerturbation ε c c' ∧ IsLinearMaxOptimal F c' xStar := by
  rw [isPerturbedEpsOptimal_iff_exists_relPerturbation]
  exact ⟨fun ⟨hx, c', hc', hopt⟩ ↦ ⟨c', hc', hx, hopt⟩,
    fun ⟨c', hc', hx, hopt⟩ ↦ ⟨hx, c', hc', hopt⟩⟩

/-- Every exact optimal point for `c` is perturbed `ε`-optimal whenever `0 ≤ ε`. -/
theorem IsLinearMaxOptimal.isPerturbedEpsOptimal {ε : ℝ} {F : Set (ι → ℝ)} {c xStar : ι → ℝ}
    (h : IsLinearMaxOptimal F c xStar) (hε : 0 ≤ ε) :
    IsPerturbedEpsOptimal ε F c xStar :=
  ⟨h.1, c, isSignSplitPerturbation_refl hε c, h.2⟩

/-- At `ε = 0`, `IsPerturbedEpsOptimal 0 F c xStar` coincides with
`IsLinearMaxOptimal F c xStar`. -/
theorem isPerturbedEpsOptimal_zero_iff {F : Set (ι → ℝ)} {c xStar : ι → ℝ} :
    IsPerturbedEpsOptimal 0 F c xStar ↔ IsLinearMaxOptimal F c xStar := by
  rw [isPerturbedEpsOptimal_iff_exists_relPerturbation, isLinearMaxOptimal_iff]
  refine and_congr_right' ⟨?_, fun h ↦ ⟨c, isRelPerturbation_zero_iff.mpr rfl, h⟩⟩
  rintro ⟨c', hc', hopt⟩
  rwa [isRelPerturbation_zero_iff.mp hc'] at hopt

/-- Monotonicity of `IsPerturbedEpsOptimal` in the perturbation tolerance `ε`. -/
theorem IsPerturbedEpsOptimal.mono {ε₁ ε₂ : ℝ} {F : Set (ι → ℝ)} {c xStar : ι → ℝ}
    (hε : ε₁ ≤ ε₂) (h : IsPerturbedEpsOptimal ε₁ F c xStar) :
    IsPerturbedEpsOptimal ε₂ F c xStar := by
  rcases h with ⟨hx, c', hc', hopt⟩
  exact ⟨hx, c', hc'.mono hε, hopt⟩

/-- Conventional multiplicative `(1 - δ)`-optimality of `xStar` for objective `c` over `F`:
`xStar ∈ F` and `(1 - δ) * (c ⬝ᵥ x) ≤ c ⬝ᵥ xStar` for all `x ∈ F`. -/
@[expose] def IsConventionalEpsOptimal (δ : ℝ) (F : Set (ι → ℝ)) (c xStar : ι → ℝ) : Prop :=
  xStar ∈ F ∧ ∀ x ∈ F, (1 - δ) * (c ⬝ᵥ x) ≤ c ⬝ᵥ xStar

lemma isConventionalEpsOptimal_def (δ : ℝ) (F : Set (ι → ℝ)) (c xStar : ι → ℝ) :
    IsConventionalEpsOptimal δ F c xStar =
      (xStar ∈ F ∧ ∀ x ∈ F, (1 - δ) * (c ⬝ᵥ x) ≤ c ⬝ᵥ xStar) := rfl

@[grind =]
lemma isConventionalEpsOptimal_iff {δ : ℝ} {F : Set (ι → ℝ)} {c xStar : ι → ℝ} :
    IsConventionalEpsOptimal δ F c xStar ↔
      xStar ∈ F ∧ ∀ x ∈ F, (1 - δ) * (c ⬝ᵥ x) ≤ c ⬝ᵥ xStar := Iff.rfl

/-- Any conventional `δ`-optimal point belongs to `F`. -/
theorem IsConventionalEpsOptimal.mem {δ : ℝ} {F : Set (ι → ℝ)} {c xStar : ι → ℝ}
    (h : IsConventionalEpsOptimal δ F c xStar) : xStar ∈ F := h.1

/-- Conventional `(1 - δ)`-optimality inequality at a feasible `x ∈ F`. -/
theorem IsConventionalEpsOptimal.le {δ : ℝ} {F : Set (ι → ℝ)} {c xStar x : ι → ℝ}
    (h : IsConventionalEpsOptimal δ F c xStar) (hx : x ∈ F) :
    (1 - δ) * (c ⬝ᵥ x) ≤ c ⬝ᵥ xStar := h.2 x hx

/-- At `δ = 0`, `IsConventionalEpsOptimal 0 F c xStar` coincides with
`IsLinearMaxOptimal F c xStar`. -/
theorem isConventionalEpsOptimal_zero_iff {F : Set (ι → ℝ)} {c xStar : ι → ℝ} :
    IsConventionalEpsOptimal 0 F c xStar ↔ IsLinearMaxOptimal F c xStar := by
  simp only [isConventionalEpsOptimal_iff, isLinearMaxOptimal_iff, sub_zero, one_mul]

/-- When all feasible points have nonnegative objective value, `IsConventionalEpsOptimal` is
monotone in `δ`. -/
theorem IsConventionalEpsOptimal.mono_of_nonneg_obj {δ₁ δ₂ : ℝ} {F : Set (ι → ℝ)}
    {c xStar : ι → ℝ} (hδ : δ₁ ≤ δ₂) (hobj : ∀ x ∈ F, 0 ≤ c ⬝ᵥ x)
    (h : IsConventionalEpsOptimal δ₁ F c xStar) :
    IsConventionalEpsOptimal δ₂ F c xStar :=
  ⟨h.1, fun x hx ↦ (mul_le_mul_of_nonneg_right (by linarith) (hobj x hx)).trans (h.2 x hx)⟩

/-- Relative objective loss `|c ⬝ᵥ xApprox - c ⬝ᵥ xOpt| / |c ⬝ᵥ xOpt|` of an approximate solution
`xApprox` with respect to an exact solution `xOpt`. -/
@[expose] noncomputable def relativeObjLoss (c xOpt xApprox : ι → ℝ) : ℝ :=
  |c ⬝ᵥ xApprox - c ⬝ᵥ xOpt| / |c ⬝ᵥ xOpt|

lemma relativeObjLoss_def (c xOpt xApprox : ι → ℝ) :
    relativeObjLoss c xOpt xApprox = |c ⬝ᵥ xApprox - c ⬝ᵥ xOpt| / |c ⬝ᵥ xOpt| := rfl

@[simp, grind =]
lemma relativeObjLoss_apply (c xOpt xApprox : ι → ℝ) :
    relativeObjLoss c xOpt xApprox = |c ⬝ᵥ xApprox - c ⬝ᵥ xOpt| / |c ⬝ᵥ xOpt| := rfl

/-- The relative objective loss is always nonnegative. -/
theorem relativeObjLoss_nonneg (c xOpt xApprox : ι → ℝ) :
    0 ≤ relativeObjLoss c xOpt xApprox :=
  div_nonneg (abs_nonneg _) (abs_nonneg _)

/-- The relative objective loss of a vector with respect to itself is zero. -/
@[grind =]
theorem relativeObjLoss_self (c xOpt : ι → ℝ) :
    relativeObjLoss c xOpt xOpt = 0 := by simp

/-- When `0 < c ⬝ᵥ xOpt` and `c ⬝ᵥ xApprox ≤ c ⬝ᵥ xOpt`, `relativeObjLoss` agrees with
`relativeOptimalityGap (c ⬝ᵥ xOpt) (c ⬝ᵥ xApprox)`. -/
theorem relativeObjLoss_eq_relativeOptimalityGap {c xOpt xApprox : ι → ℝ}
    (hPos : 0 < c ⬝ᵥ xOpt) (hLe : c ⬝ᵥ xApprox ≤ c ⬝ᵥ xOpt) :
    relativeObjLoss c xOpt xApprox = relativeOptimalityGap (c ⬝ᵥ xOpt) (c ⬝ᵥ xApprox) := by
  rw [relativeObjLoss_apply, relativeOptimalityGap_apply, abs_of_pos hPos, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hLe)]

/-- If `xOpt` maximizes `c ⬝ᵥ ·` over `F` with `0 < c ⬝ᵥ xOpt` and `xStar` satisfies
`IsConventionalEpsOptimal δ F c xStar`, then `relativeObjLoss c xOpt xStar ≤ δ`. -/
theorem relativeObjLoss_le_of_isConventionalEpsOptimal {δ : ℝ} {F : Set (ι → ℝ)}
    {c xOpt xStar : ι → ℝ} (hOpt : IsLinearMaxOptimal F c xOpt)
    (hConv : IsConventionalEpsOptimal δ F c xStar) (hPos : 0 < c ⬝ᵥ xOpt) :
    relativeObjLoss c xOpt xStar ≤ δ := by
  rw [relativeObjLoss_eq_relativeOptimalityGap hPos (hOpt.le hConv.mem),
    relativeOptimalityGap_le_iff hPos]
  exact hConv.le hOpt.mem

end EpsOptimalityDefs

/-! ### Invariance properties and limitations of conventional $\varepsilon$-optimality -/

section ComplementationOps

variable {ι : Type*}

/-- Coordinate complementation of `x : ι → ℝ` on `s : Set ι`, mapping `x i` to `1 - x i` for
`i ∈ s` and leaving `x i` unchanged for `i ∉ s`. -/
@[expose] noncomputable def flipVec (s : Set ι) (x : ι → ℝ) : ι → ℝ :=
  fun i ↦ @ite ℝ (i ∈ s) (Classical.propDecidable _) (1 - x i) (x i)

lemma flipVec_def (s : Set ι) (x : ι → ℝ) :
    flipVec s x = fun i ↦ @ite ℝ (i ∈ s) (Classical.propDecidable _) (1 - x i) (x i) := by rfl

@[simp, grind =] lemma flipVec_of_mem {s : Set ι} {x : ι → ℝ} {i : ι} (hi : i ∈ s) :
    flipVec s x i = 1 - x i := by simp [flipVec, hi]

@[simp, grind =] lemma flipVec_of_notMem {s : Set ι} {x : ι → ℝ} {i : ι} (hi : i ∉ s) :
    flipVec s x i = x i := by simp [flipVec, hi]

/-- Explicit `ite` evaluation of `flipVec` under a `[DecidablePred (· ∈ s)]` instance. -/
theorem flipVec_apply_ite (s : Set ι) [DecidablePred (· ∈ s)] (x : ι → ℝ) (i : ι) :
    flipVec s x i = if i ∈ s then 1 - x i else x i := by
  by_cases hi : i ∈ s <;> simp [hi]

/-- Applying `flipVec s` twice returns `x`. -/
@[simp, grind =] theorem flipVec_flipVec (s : Set ι) (x : ι → ℝ) :
    flipVec s (flipVec s x) = x := by
  ext i; by_cases hi : i ∈ s <;> simp [hi]

/-- `flipVec s` is an involution on `ι → ℝ`. -/
theorem flipVec_involutive (s : Set ι) : Function.Involutive (flipVec s) := flipVec_flipVec s

/-- `flipVec s` is injective on `ι → ℝ`. -/
theorem flipVec_injective (s : Set ι) : Function.Injective (flipVec s) :=
  (flipVec_involutive s).injective

/-- `flipVec s` is bijective on `ι → ℝ`. -/
theorem flipVec_bijective (s : Set ι) : Function.Bijective (flipVec s) :=
  (flipVec_involutive s).bijective

@[simp, grind =] lemma flipVec_empty (x : ι → ℝ) : flipVec (∅ : Set ι) x = x := by ext i; simp

/-- Complementation on `s` preserves `IsBinaryVec`. -/
theorem IsBinaryVec.flipVec {s : Set ι} {x : ι → ℝ} (hx : IsBinaryVec x) :
    IsBinaryVec (flipVec s x) := by
  rw [isBinaryVec_iff] at hx ⊢
  intro i
  by_cases hi : i ∈ s
  · rw [flipVec_of_mem hi]; exact (hx i).one_sub
  · rw [flipVec_of_notMem hi]; exact hx i

/-- `flipVec s x` is binary if and only if `x` is binary. -/
theorem isBinaryVec_flipVec_iff {s : Set ι} {x : ι → ℝ} :
    IsBinaryVec (flipVec s x) ↔ IsBinaryVec x :=
  ⟨fun h ↦ by simpa using IsBinaryVec.flipVec h (s := s), IsBinaryVec.flipVec⟩

/-- Sign-flip of an objective vector `c : ι → ℝ` on `s : Set ι`, mapping `c i` to `-c i` for
`i ∈ s` and leaving `c i` unchanged for `i ∉ s`. -/
@[expose] noncomputable def flipCoeff (s : Set ι) (c : ι → ℝ) : ι → ℝ :=
  fun i ↦ @ite ℝ (i ∈ s) (Classical.propDecidable _) (-c i) (c i)

lemma flipCoeff_def (s : Set ι) (c : ι → ℝ) :
    flipCoeff s c = fun i ↦ @ite ℝ (i ∈ s) (Classical.propDecidable _) (-c i) (c i) := by rfl

@[simp, grind =] lemma flipCoeff_of_mem {s : Set ι} {c : ι → ℝ} {i : ι} (hi : i ∈ s) :
    flipCoeff s c i = -c i := by simp [flipCoeff, hi]

@[simp, grind =] lemma flipCoeff_of_notMem {s : Set ι} {c : ι → ℝ} {i : ι} (hi : i ∉ s) :
    flipCoeff s c i = c i := by simp [flipCoeff, hi]

/-- Explicit `ite` evaluation of `flipCoeff` under a `[DecidablePred (· ∈ s)]` instance. -/
theorem flipCoeff_apply_ite (s : Set ι) [DecidablePred (· ∈ s)] (c : ι → ℝ) (i : ι) :
    flipCoeff s c i = if i ∈ s then -c i else c i := by
  by_cases hi : i ∈ s <;> simp [hi]

/-- Applying `flipCoeff s` twice returns `c`. -/
@[simp, grind =] theorem flipCoeff_flipCoeff (s : Set ι) (c : ι → ℝ) :
    flipCoeff s (flipCoeff s c) = c := by
  ext i; by_cases hi : i ∈ s <;> simp [hi]

/-- `flipCoeff s` is an involution on `ι → ℝ`. -/
theorem flipCoeff_involutive (s : Set ι) : Function.Involutive (flipCoeff s) :=
  flipCoeff_flipCoeff s

/-- `flipCoeff s` is injective on `ι → ℝ`. -/
theorem flipCoeff_injective (s : Set ι) : Function.Injective (flipCoeff s) :=
  (flipCoeff_involutive s).injective

/-- `flipCoeff s` is bijective on `ι → ℝ`. -/
theorem flipCoeff_bijective (s : Set ι) : Function.Bijective (flipCoeff s) :=
  (flipCoeff_involutive s).bijective

@[simp, grind =] lemma flipCoeff_empty (c : ι → ℝ) : flipCoeff (∅ : Set ι) c = c := by ext i; simp

@[simp, grind =] lemma abs_flipCoeff (s : Set ι) (c : ι → ℝ) (i : ι) :
    |flipCoeff s c i| = |c i| := by
  by_cases hi : i ∈ s <;> simp [hi]

/-- Simultaneous sign-flip on `s` preserves and reflects `IsRelPerturbation`. -/
theorem isRelPerturbation_flipCoeff_iff {ε : ℝ} {s : Set ι} {c c' : ι → ℝ} :
    IsRelPerturbation ε (flipCoeff s c) (flipCoeff s c') ↔ IsRelPerturbation ε c c' := by
  rw [isRelPerturbation_iff, isRelPerturbation_iff]
  refine forall_congr' fun i ↦ ?_
  by_cases hi : i ∈ s
  · simp only [flipCoeff_of_mem hi, abs_neg]
    rw [show -c' i - -c i = -(c' i - c i) by ring, abs_neg]
  · simp [hi]

/-- Simultaneous sign-flip on `s` preserves and reflects `IsSignSplitPerturbation`. -/
theorem isSignSplitPerturbation_flipCoeff_iff {ε : ℝ} {s : Set ι} {c c' : ι → ℝ} :
    IsSignSplitPerturbation ε (flipCoeff s c) (flipCoeff s c') ↔
      IsSignSplitPerturbation ε c c' := by
  rw [isSignSplitPerturbation_iff_isRelPerturbation,
    isSignSplitPerturbation_iff_isRelPerturbation, isRelPerturbation_flipCoeff_iff]

end ComplementationOps

section InvarianceAndCounterexamples

variable {ι : Type*} [Fintype ι]

/-- Affine translation invariance of `IsLinearMaxOptimal`. -/
theorem isLinearMaxOptimal_image_add_iff {F : Set (ι → ℝ)} {c xStar : ι → ℝ} (d : ι → ℝ) :
    IsLinearMaxOptimal ((fun x ↦ x + d) '' F) c (xStar + d) ↔
      IsLinearMaxOptimal F c xStar := by
  rw [isLinearMaxOptimal_iff, isLinearMaxOptimal_iff, (add_left_injective d).mem_set_image,
    Set.forall_mem_image]
  simp only [dotProduct_add, add_le_add_iff_right]

/-- Affine translation invariance of Orlin–Schulz–Sengupta perturbed `ε`-optimality:
translating `F` and `xStar` by `d : ι → ℝ` preserves and reflects `IsPerturbedEpsOptimal`. -/
theorem isPerturbedEpsOptimal_image_add_iff {ε : ℝ} {F : Set (ι → ℝ)} {c xStar : ι → ℝ}
    (d : ι → ℝ) :
    IsPerturbedEpsOptimal ε ((fun x ↦ x + d) '' F) c (xStar + d) ↔
      IsPerturbedEpsOptimal ε F c xStar := by
  simp only [isPerturbedEpsOptimal_iff_exists_isLinearMaxOptimal,
    isLinearMaxOptimal_image_add_iff]

/-- Objective differences are invariant under simultaneous variable complementation `flipVec s`
and objective sign-flip `flipCoeff s`. -/
theorem flipCoeff_dotProduct_flipVec_sub (s : Set ι) (c x y : ι → ℝ) :
    flipCoeff s c ⬝ᵥ flipVec s x - flipCoeff s c ⬝ᵥ flipVec s y = c ⬝ᵥ x - c ⬝ᵥ y := by
  simp only [dotProduct, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ s
  · simp only [flipCoeff_of_mem hi, flipVec_of_mem hi]
    ring
  · simp only [flipCoeff_of_notMem hi, flipVec_of_notMem hi]

/-- Objective ordering `c ⬝ᵥ x ≤ c ⬝ᵥ y` is preserved and reflected under `flipVec s` and
`flipCoeff s`. -/
theorem flipCoeff_dotProduct_flipVec_le_iff {s : Set ι} {c x y : ι → ℝ} :
    flipCoeff s c ⬝ᵥ flipVec s x ≤ flipCoeff s c ⬝ᵥ flipVec s y ↔ c ⬝ᵥ x ≤ c ⬝ᵥ y := by
  rw [← sub_nonpos, flipCoeff_dotProduct_flipVec_sub, sub_nonpos]

/-- Binary variable complementation invariance of `IsLinearMaxOptimal`. -/
theorem isLinearMaxOptimal_image_flipVec_iff {F : Set (ι → ℝ)} {c xStar : ι → ℝ} (s : Set ι) :
    IsLinearMaxOptimal (flipVec s '' F) (flipCoeff s c) (flipVec s xStar) ↔
      IsLinearMaxOptimal F c xStar := by
  rw [isLinearMaxOptimal_iff, isLinearMaxOptimal_iff, (flipVec_injective s).mem_set_image,
    Set.forall_mem_image]
  simp only [flipCoeff_dotProduct_flipVec_le_iff]

/-- Binary variable complementation invariance of `IsPerturbedEpsOptimal`: complementing variables
on `s : Set ι` via `flipVec s` while negating objective coefficients on `s` via `flipCoeff s`
preserves and reflects `IsPerturbedEpsOptimal`. -/
theorem isPerturbedEpsOptimal_image_flipVec_iff {ε : ℝ} {F : Set (ι → ℝ)} {c xStar : ι → ℝ}
    (s : Set ι) :
    IsPerturbedEpsOptimal ε (flipVec s '' F) (flipCoeff s c) (flipVec s xStar) ↔
      IsPerturbedEpsOptimal ε F c xStar := by
  simp only [isPerturbedEpsOptimal_iff_exists_isLinearMaxOptimal]
  refine ⟨?_, fun ⟨c', hc', hopt⟩ ↦
    ⟨flipCoeff s c', isRelPerturbation_flipCoeff_iff.mpr hc',
      (isLinearMaxOptimal_image_flipVec_iff s).mpr hopt⟩⟩
  rintro ⟨c', hc', hopt⟩
  refine ⟨flipCoeff s c', ?_, ?_⟩
  · have hc'' : IsRelPerturbation ε (flipCoeff s (flipCoeff s c)) (flipCoeff s c') :=
      isRelPerturbation_flipCoeff_iff.mpr hc'
    simpa using hc''
  · have hopt' : IsLinearMaxOptimal (flipVec s '' (flipVec s '' F))
        (flipCoeff s c') (flipVec s (flipVec s xStar)) :=
      (isLinearMaxOptimal_image_flipVec_iff s).mpr hopt
    rwa [Set.image_image, (by ext x; simp : (fun x ↦ flipVec s (flipVec s x)) = id),
      Set.image_id, flipVec_flipVec] at hopt'

/-- Failure of `IsConventionalEpsOptimal` under a negative optimal value: whenever `0 < δ` and a
feasible point `xOpt ∈ F` has `c ⬝ᵥ xOpt < 0`, `xOpt` itself fails `IsConventionalEpsOptimal`! -/
theorem not_isConventionalEpsOptimal_self_of_neg_opt {F : Set (ι → ℝ)} {c : ι → ℝ}
    {δ : ℝ} (hδ : 0 < δ) {xOpt : ι → ℝ} (hx : xOpt ∈ F) (hneg : c ⬝ᵥ xOpt < 0) :
    ¬ IsConventionalEpsOptimal δ F c xOpt := by
  intro h
  have hle := h.le hx
  have hmul : δ * (c ⬝ᵥ xOpt) < 0 := mul_neg_of_pos_of_neg hδ hneg
  linarith

/-- Explicit witness on `Fin 1 → ℝ` demonstrating that `IsConventionalEpsOptimal` is not invariant
under affine variable translations `x ↦ x + d`, even on a binary feasible set with `0 < δ < 1`
and strictly positive objective `c > 0`. -/
theorem exists_fin_one_not_translation_invariant_isConventionalEpsOptimal :
    ∃ (δ : ℝ) (F : Set (Fin 1 → ℝ)) (c xStar d : Fin 1 → ℝ),
      0 < δ ∧ δ < 1 ∧ (∀ i, 0 < c i) ∧ (∀ x ∈ F, IsBinaryVec x) ∧
        ¬ IsConventionalEpsOptimal δ F c xStar ∧
        IsConventionalEpsOptimal δ ((fun x ↦ x + d) '' F) c (xStar + d) := by
  refine ⟨1 / 2, {0, 1}, 1, 0, 1, by norm_num, by norm_num, fun _ ↦ by norm_num, ?_, ?_, ?_⟩
  · rintro x (rfl | rfl)
    · exact isBinaryVec_zero
    · exact isBinaryVec_one
  · rw [isConventionalEpsOptimal_iff]
    rintro ⟨_, h⟩
    have h1 := h 1 (Or.inr rfl)
    simp [dotProduct] at h1
    linarith
  · rw [isConventionalEpsOptimal_iff]
    refine ⟨⟨0, Or.inl rfl, rfl⟩, ?_⟩
    rintro _ ⟨x, rfl | rfl, rfl⟩
    · rw [dotProduct, Fin.sum_univ_one]; norm_num
    · rw [dotProduct, Fin.sum_univ_one]; norm_num

/-- Explicit witness on `Fin 1 → ℝ` demonstrating that `IsConventionalEpsOptimal` is not invariant
under binary variable complementation `flipVec` / `flipCoeff`. -/
theorem exists_fin_one_not_flipVec_invariant_isConventionalEpsOptimal :
    ∃ (δ : ℝ) (F : Set (Fin 1 → ℝ)) (c xStar : Fin 1 → ℝ) (s : Set (Fin 1)),
      0 < δ ∧ δ < 1 ∧ (∀ x ∈ F, IsBinaryVec x) ∧
        IsConventionalEpsOptimal δ F c xStar ∧
        ¬ IsConventionalEpsOptimal δ (flipVec s '' F) (flipCoeff s c) (flipVec s xStar) := by
  refine ⟨1 / 2, {0}, 1, 0, Set.univ, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rintro x rfl
    exact isBinaryVec_zero
  · rw [isConventionalEpsOptimal_iff]
    refine ⟨rfl, ?_⟩
    rintro x rfl
    simp [dotProduct]
  · have hmem : flipVec Set.univ (0 : Fin 1 → ℝ) ∈ flipVec Set.univ '' ({0} : Set (Fin 1 → ℝ)) :=
      ⟨0, rfl, rfl⟩
    have hneg : flipCoeff Set.univ (1 : Fin 1 → ℝ) ⬝ᵥ flipVec Set.univ (0 : Fin 1 → ℝ) < 0 := by
      simp [dotProduct]
    exact not_isConventionalEpsOptimal_self_of_neg_opt (by norm_num) hmem hneg

end InvarianceAndCounterexamples

/-! ### Orlin–Schulz–Sengupta approximation theorem and downward-rounding refinement -/

section OrlinSchulzSengupta

variable {ι : Type*} [Fintype ι]

private lemma scale_dotProduct_le_of_nonneg {a : ℝ} {c c' x : ι → ℝ}
    (h : ∀ j : ι, a * c j ≤ c' j) (hx : 0 ≤ x) :
    a * (c ⬝ᵥ x) ≤ c' ⬝ᵥ x := by
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h j) (hx j)

private lemma dotProduct_le_scale_of_nonneg {b : ℝ} {c c' x : ι → ℝ}
    (h : ∀ j : ι, c' j ≤ b * c j) (hx : 0 ≤ x) :
    c' ⬝ᵥ x ≤ b * (c ⬝ᵥ x) := by
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h j) (hx j)

/-- Orlin–Schulz–Sengupta three-step approximation chain: when `0 ≤ c`, `-1 < ε`,
`IsSignSplitPerturbation ε c c'`, `xStar` dominates `F` under `c' ⬝ᵥ ·`, `0 ≤ xStar`, `x ∈ F`,
and `0 ≤ x`, we have
`((1 - ε) / (1 + ε)) * (c ⬝ᵥ x) ≤ (1 / (1 + ε)) * (c' ⬝ᵥ x) ≤ (1 / (1 + ε)) * (c' ⬝ᵥ xStar) ≤
c ⬝ᵥ xStar`. -/
theorem orlin_schulz_sengupta_chain {ε : ℝ} {F : Set (ι → ℝ)} {c c' xStar : ι → ℝ}
    (hc : 0 ≤ c) (hε : -1 < ε) (hpert : IsSignSplitPerturbation ε c c')
    (hopt : ∀ y ∈ F, c' ⬝ᵥ y ≤ c' ⬝ᵥ xStar) (hxStar : 0 ≤ xStar)
    {x : ι → ℝ} (hx : x ∈ F) (hx₀ : 0 ≤ x) :
    ((1 - ε) / (1 + ε)) * (c ⬝ᵥ x) ≤ (1 / (1 + ε)) * (c' ⬝ᵥ x) ∧
      (1 / (1 + ε)) * (c' ⬝ᵥ x) ≤ (1 / (1 + ε)) * (c' ⬝ᵥ xStar) ∧
      (1 / (1 + ε)) * (c' ⬝ᵥ xStar) ≤ c ⬝ᵥ xStar := by
  have h1pos : 0 < 1 + ε := by linarith
  have hinv_nn : 0 ≤ 1 / (1 + ε) := div_nonneg zero_le_one h1pos.le
  have hpert' := (isSignSplitPerturbation_iff_of_nonneg hc).mp hpert
  have hlow : (1 - ε) * (c ⬝ᵥ x) ≤ c' ⬝ᵥ x :=
    scale_dotProduct_le_of_nonneg (fun j ↦ (hpert' j).1) hx₀
  have hupp : c' ⬝ᵥ xStar ≤ (1 + ε) * (c ⬝ᵥ xStar) :=
    dotProduct_le_scale_of_nonneg (fun j ↦ (hpert' j).2) hxStar
  refine ⟨?_, mul_le_mul_of_nonneg_left (hopt x hx) hinv_nn, ?_⟩
  · calc
      ((1 - ε) / (1 + ε)) * (c ⬝ᵥ x) = (1 / (1 + ε)) * ((1 - ε) * (c ⬝ᵥ x)) := by ring
      _ ≤ (1 / (1 + ε)) * (c' ⬝ᵥ x) := mul_le_mul_of_nonneg_left hlow hinv_nn
  · calc
      (1 / (1 + ε)) * (c' ⬝ᵥ xStar) ≤ (1 / (1 + ε)) * ((1 + ε) * (c ⬝ᵥ xStar)) :=
        mul_le_mul_of_nonneg_left hupp hinv_nn
      _ = c ⬝ᵥ xStar := by field_simp [h1pos.ne']

/-- Orlin–Schulz–Sengupta Approximation Theorem: on a feasible set `F` of nonnegative vectors with
`0 ≤ c` and `-1 < ε`, any perturbed `ε`-optimal solution `xStar` satisfies conventional
`(2 * ε / (1 + ε))`-optimality (`((1 - ε) / (1 + ε)) * (c ⬝ᵥ x) ≤ c ⬝ᵥ xStar` for all `x ∈ F`). -/
theorem isConventionalEpsOptimal_of_isPerturbedEpsOptimal {ε : ℝ} {F : Set (ι → ℝ)}
    {c xStar : ι → ℝ} (hc : 0 ≤ c) (hε : -1 < ε) (hF : ∀ x ∈ F, 0 ≤ x)
    (h : IsPerturbedEpsOptimal ε F c xStar) :
    IsConventionalEpsOptimal (2 * ε / (1 + ε)) F c xStar := by
  rcases h with ⟨hxStarF, c', hpert, hopt⟩
  have h1ne : 1 + ε ≠ 0 := by linarith
  have hratio : 1 - 2 * ε / (1 + ε) = (1 - ε) / (1 + ε) := by
    field_simp [h1ne]
    ring
  refine ⟨hxStarF, fun x hx ↦ ?_⟩
  rw [hratio]
  obtain ⟨h1, h2, h3⟩ :=
    orlin_schulz_sengupta_chain hc hε hpert hopt (hF xStar hxStarF) hx (hF x hx)
  exact h1.trans (h2.trans h3)

/-- Binary-program specialization of `isConventionalEpsOptimal_of_isPerturbedEpsOptimal`: when
`F ⊆ {0, 1}^ι`, `0 ≤ c`, and `-1 < ε`, any perturbed `ε`-optimal point is conventional
`(2 * ε / (1 + ε))`-optimal. -/
theorem isConventionalEpsOptimal_of_isPerturbedEpsOptimal_binary {ε : ℝ} {F : Set (ι → ℝ)}
    {c xStar : ι → ℝ} (hc : 0 ≤ c) (hε : -1 < ε) (hF : ∀ x ∈ F, IsBinaryVec x)
    (h : IsPerturbedEpsOptimal ε F c xStar) :
    IsConventionalEpsOptimal (2 * ε / (1 + ε)) F c xStar :=
  isConventionalEpsOptimal_of_isPerturbedEpsOptimal hc hε
    (fun x hx i ↦ (isBinaryVec_iff.mp (hF x hx) i).nonneg) h

/-- Relative objective-loss bound under `IsPerturbedEpsOptimal`: when `0 ≤ c`, `0 ≤ ε`, all
feasible points in `F` are nonnegative, `xOpt` maximizes `c ⬝ᵥ ·` on `F` with `0 < c ⬝ᵥ xOpt`,
and `xStar` is perturbed `ε`-optimal, `relativeObjLoss c xOpt xStar ≤ 2 * ε / (1 + ε)`. -/
theorem relativeObjLoss_le_of_isPerturbedEpsOptimal {ε : ℝ} {F : Set (ι → ℝ)}
    {c xOpt xStar : ι → ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε) (hF : ∀ x ∈ F, 0 ≤ x)
    (hOpt : IsLinearMaxOptimal F c xOpt) (hStar : IsPerturbedEpsOptimal ε F c xStar)
    (hPos : 0 < c ⬝ᵥ xOpt) :
    relativeObjLoss c xOpt xStar ≤ 2 * ε / (1 + ε) :=
  relativeObjLoss_le_of_isConventionalEpsOptimal hOpt
    (isConventionalEpsOptimal_of_isPerturbedEpsOptimal hc (by linarith) hF hStar) hPos

/-- Binary-program specialization of `relativeObjLoss_le_of_isPerturbedEpsOptimal`. -/
theorem relativeObjLoss_le_of_isPerturbedEpsOptimal_binary {ε : ℝ} {F : Set (ι → ℝ)}
    {c xOpt xStar : ι → ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε) (hF : ∀ x ∈ F, IsBinaryVec x)
    (hOpt : IsLinearMaxOptimal F c xOpt) (hStar : IsPerturbedEpsOptimal ε F c xStar)
    (hPos : 0 < c ⬝ᵥ xOpt) :
    relativeObjLoss c xOpt xStar ≤ 2 * ε / (1 + ε) :=
  relativeObjLoss_le_of_isPerturbedEpsOptimal hc hε
    (fun x hx i ↦ (isBinaryVec_iff.mp (hF x hx) i).nonneg) hOpt hStar hPos

/-- Any downward relative perturbation `(1 - ε) * c j ≤ c' j ≤ c j` of a nonnegative objective
`0 ≤ c` with `0 ≤ ε` satisfies `IsSignSplitPerturbation ε c c'`. -/
theorem isSignSplitPerturbation_of_downward {κ : Type*} {ε : ℝ} {c c' : κ → ℝ}
    (hc : 0 ≤ c) (hε : 0 ≤ ε) (hdown : ∀ j : κ, (1 - ε) * c j ≤ c' j ∧ c' j ≤ c j) :
    IsSignSplitPerturbation ε c c' := by
  rw [isSignSplitPerturbation_iff_of_nonneg hc]
  intro j
  refine ⟨(hdown j).1, (hdown j).2.trans ?_⟩
  have hmul : 0 ≤ ε * c j := mul_nonneg hε (hc j)
  linarith

/-- Downward-rounding approximation refinement: if `(1 - ε) * c j ≤ c' j ≤ c j` for all `j`,
every feasible `x ∈ F` is nonnegative, and `xStar ∈ F` maximizes `c' ⬝ᵥ ·` over `F`, then `xStar`
satisfies `IsConventionalEpsOptimal ε F c xStar` (eliminating the `1 + ε` denominator). -/
theorem isConventionalEpsOptimal_of_downward {ε : ℝ} {F : Set (ι → ℝ)} {c c' xStar : ι → ℝ}
    (hdown : ∀ j : ι, (1 - ε) * c j ≤ c' j ∧ c' j ≤ c j) (hF : ∀ x ∈ F, 0 ≤ x)
    (hxStar : xStar ∈ F) (hopt : ∀ x ∈ F, c' ⬝ᵥ x ≤ c' ⬝ᵥ xStar) :
    IsConventionalEpsOptimal ε F c xStar := by
  refine ⟨hxStar, fun x hx ↦ ?_⟩
  have hlow : (1 - ε) * (c ⬝ᵥ x) ≤ c' ⬝ᵥ x :=
    scale_dotProduct_le_of_nonneg (fun j ↦ (hdown j).1) (hF x hx)
  have hupp : c' ⬝ᵥ xStar ≤ c ⬝ᵥ xStar := by
    have h1 := dotProduct_le_scale_of_nonneg (b := 1)
      (fun j ↦ by simpa using (hdown j).2) (hF xStar hxStar)
    simpa using h1
  exact hlow.trans ((hopt x hx).trans hupp)

/-- Downward-rounding relative objective-loss refinement: if `(1 - ε) * c j ≤ c' j ≤ c j` for all
`j`, every feasible `x ∈ F` is nonnegative, `xOpt` maximizes `c ⬝ᵥ ·` over `F` with
`0 < c ⬝ᵥ xOpt`, and `xStar ∈ F` maximizes `c' ⬝ᵥ ·` over `F`, then
`relativeObjLoss c xOpt xStar ≤ ε`. -/
theorem relativeObjLoss_le_of_downward {ε : ℝ} {F : Set (ι → ℝ)} {c c' xOpt xStar : ι → ℝ}
    (hdown : ∀ j : ι, (1 - ε) * c j ≤ c' j ∧ c' j ≤ c j) (hF : ∀ x ∈ F, 0 ≤ x)
    (hOpt : IsLinearMaxOptimal F c xOpt) (hxStar : xStar ∈ F)
    (hopt : ∀ x ∈ F, c' ⬝ᵥ x ≤ c' ⬝ᵥ xStar) (hPos : 0 < c ⬝ᵥ xOpt) :
    relativeObjLoss c xOpt xStar ≤ ε :=
  relativeObjLoss_le_of_isConventionalEpsOptimal hOpt
    (isConventionalEpsOptimal_of_downward hdown hF hxStar hopt) hPos

end OrlinSchulzSengupta

/-! ### Non-vacuity and sharpness witnesses -/

section SharpnessWitnesses

/-- Sharpness of `ε < 1` in sign preservation of `IsRelPerturbation`: at `ε = 1`, `c = 1 > 0` on
`Fin 1` admits the relative perturbation `c' = 0`, losing strict positivity. -/
theorem exists_fin_one_isRelPerturbation_one_zero_of_pos :
    ∃ c c' : Fin 1 → ℝ, (∀ j, 0 < c j) ∧ IsRelPerturbation 1 c c' ∧ ∀ j, c' j = 0 :=
  ⟨1, 0, fun _ ↦ zero_lt_one, fun _ ↦ by norm_num, fun _ ↦ rfl⟩

/-- Exactness and sharpness of the Orlin–Schulz–Sengupta bound `(1 - ε) / (1 + ε)`
(`δ = 2 * ε / (1 + ε)`) on `Fin 2 → ℝ`: for every `ε ∈ [0, 1)`, there exist a binary feasible set
`F ⊆ {0, 1}^(Fin 2)`, a strictly positive objective `c > 0`, a perturbed objective `c'`, an exact
maximizer `xOpt` of `c`, and a perturbed maximizer `xStar` of `c'` such that
`IsPerturbedEpsOptimal ε F c xStar` holds, `c ⬝ᵥ xStar = ((1 - ε) / (1 + ε)) * (c ⬝ᵥ xOpt)`,
`relativeObjLoss c xOpt xStar = 2 * ε / (1 + ε)`, and no smaller `δ < 2 * ε / (1 + ε)` satisfies
`IsConventionalEpsOptimal δ F c xStar`. -/
theorem orlin_schulz_sengupta_sharp_fin_two {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    ∃ (F : Set (Fin 2 → ℝ)) (c c' xOpt xStar : Fin 2 → ℝ),
      (∀ x ∈ F, IsBinaryVec x) ∧
      (∀ i, 0 < c i) ∧
      IsSignSplitPerturbation ε c c' ∧
      IsLinearMaxOptimal F c xOpt ∧
      0 < c ⬝ᵥ xOpt ∧
      IsPerturbedEpsOptimal ε F c xStar ∧
      c ⬝ᵥ xStar = ((1 - ε) / (1 + ε)) * (c ⬝ᵥ xOpt) ∧
      relativeObjLoss c xOpt xStar = 2 * ε / (1 + ε) ∧
      ∀ δ < 2 * ε / (1 + ε), ¬ IsConventionalEpsOptimal δ F c xStar := by
  let xOpt : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let xStar : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
  let F : Set (Fin 2 → ℝ) := {xOpt, xStar}
  let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 + ε else 1 - ε
  let c' : Fin 2 → ℝ := fun _ ↦ 1 - ε ^ 2
  have h1pos : 0 < 1 + ε := by linarith
  have hc_pos : ∀ i : Fin 2, 0 < c i :=
    Fin.forall_fin_two.mpr ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hc_nn : 0 ≤ c := fun i ↦ (hc_pos i).le
  have hpert : IsSignSplitPerturbation ε c c' := by
    rw [isSignSplitPerturbation_iff_of_nonneg hc_nn, Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · dsimp [c, c']; linarith [sq_nonneg ε]
    · dsimp [c, c']; nlinarith
    · dsimp [c, c']; nlinarith
    · dsimp [c, c']; linarith [sq_nonneg ε]
  have hdot_c_opt : c ⬝ᵥ xOpt = 1 + ε := by simp [dotProduct, c, xOpt]
  have hdot_c_star : c ⬝ᵥ xStar = 1 - ε := by simp [dotProduct, c, xStar]
  have hdot_c'_opt : c' ⬝ᵥ xOpt = 1 - ε ^ 2 := by simp [dotProduct, c', xOpt]
  have hdot_c'_star : c' ⬝ᵥ xStar = 1 - ε ^ 2 := by simp [dotProduct, c', xStar]
  have hOpt : IsLinearMaxOptimal F c xOpt := by
    refine ⟨Or.inl rfl, ?_⟩
    rintro x (rfl | rfl)
    · exact le_rfl
    · rw [hdot_c_opt, hdot_c_star]; linarith
  have hStar : IsPerturbedEpsOptimal ε F c xStar := by
    refine ⟨Or.inr rfl, c', hpert, ?_⟩
    rintro x (rfl | rfl)
    · rw [hdot_c'_opt, hdot_c'_star]
    · exact le_rfl
  refine ⟨F, c, c', xOpt, xStar, ?_, hc_pos, hpert, hOpt, by linarith [hdot_c_opt], hStar,
    ?_, ?_, ?_⟩
  · rintro x (rfl | rfl)
    · exact fun i ↦ isBinary_ite (i = 0)
    · exact fun i ↦ isBinary_ite (i = 1)
  · rw [hdot_c_star, hdot_c_opt]; field_simp [h1pos.ne']
  · rw [relativeObjLoss_apply, hdot_c_star, hdot_c_opt, abs_of_pos h1pos,
      show (1 - ε) - (1 + ε) = -(2 * ε) by ring, abs_neg,
      abs_of_nonneg (by linarith : 0 ≤ 2 * ε)]
  · intro δ hδ hconv
    have hle := hconv.le (x := xOpt) (Or.inl rfl)
    rw [hdot_c_opt, hdot_c_star] at hle
    have hmul : δ * (1 + ε) < 2 * ε := (lt_div_iff₀ h1pos).mp hδ
    linarith

/-- Exactness and sharpness of the downward-perturbation bound `relativeObjLoss c xOpt xStar = ε`
on `Fin 2 → ℝ` for every `ε ∈ [0, 1)`. -/
theorem downward_perturbation_sharp_fin_two {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    ∃ (F : Set (Fin 2 → ℝ)) (c c' xOpt xStar : Fin 2 → ℝ),
      (∀ x ∈ F, IsBinaryVec x) ∧
      (∀ i, 0 < c i) ∧
      (∀ j, (1 - ε) * c j ≤ c' j ∧ c' j ≤ c j) ∧
      IsLinearMaxOptimal F c xOpt ∧
      0 < c ⬝ᵥ xOpt ∧
      IsLinearMaxOptimal F c' xStar ∧
      relativeObjLoss c xOpt xStar = ε ∧
      ∀ δ < ε, ¬ IsConventionalEpsOptimal δ F c xStar := by
  let xOpt : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let xStar : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
  let F : Set (Fin 2 → ℝ) := {xOpt, xStar}
  let c : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 1 - ε
  let c' : Fin 2 → ℝ := fun _ ↦ 1 - ε
  have hdot_c_opt : c ⬝ᵥ xOpt = 1 := by simp [dotProduct, c, xOpt]
  have hdot_c_star : c ⬝ᵥ xStar = 1 - ε := by simp [dotProduct, c, xStar]
  have hdot_c'_opt : c' ⬝ᵥ xOpt = 1 - ε := by simp [dotProduct, c', xOpt]
  have hdot_c'_star : c' ⬝ᵥ xStar = 1 - ε := by simp [dotProduct, c', xStar]
  refine ⟨F, c, c', xOpt, xStar, ?_, ?_, ?_, ?_, by linarith [hdot_c_opt], ?_, ?_, ?_⟩
  · rintro x (rfl | rfl)
    · exact fun i ↦ isBinary_ite (i = 0)
    · exact fun i ↦ isBinary_ite (i = 1)
  · exact Fin.forall_fin_two.mpr ⟨by dsimp [c]; norm_num, by dsimp [c]; linarith⟩
  · exact Fin.forall_fin_two.mpr
      ⟨⟨by dsimp [c, c']; linarith, by dsimp [c, c']; linarith⟩,
        ⟨by dsimp [c, c']; nlinarith, by dsimp [c, c']; exact le_rfl⟩⟩
  · refine ⟨Or.inl rfl, ?_⟩
    rintro x (rfl | rfl)
    · exact le_rfl
    · rw [hdot_c_opt, hdot_c_star]; linarith
  · refine ⟨Or.inr rfl, ?_⟩
    rintro x (rfl | rfl)
    · rw [hdot_c'_opt, hdot_c'_star]
    · exact le_rfl
  · rw [relativeObjLoss_apply, hdot_c_star, hdot_c_opt,
      show (1 - ε) - 1 = -ε by ring, abs_neg, abs_of_nonneg hε₀, abs_one, div_one]
  · intro δ hδ hconv
    have hle := hconv.le (x := xOpt) (Or.inl rfl)
    rw [hdot_c_opt, hdot_c_star] at hle
    linarith

end SharpnessWitnesses

end PaperLib.Optimization
