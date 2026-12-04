/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.AtomicHardy
public import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.ContAtomicHardy
public import PaperLib.Analysis.HarmonicAnalysis.DiscreteHardy.AtomNorm
public import PaperLib.Analysis.HarmonicAnalysis.AtomicHardy
public import PaperLib.NumericalAnalysis.Approximation.CardinalBSpline.Basis

import PaperLib.Analysis.HarmonicAnalysis.BozaCarroDiscreteHardy.AtomEquivalence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Boza–Carro Discrete-to-Continuous Extension and Restriction Operators

Discrete-to-continuous extension and continuous-to-discrete restriction operators linking discrete
atomic Hardy spaces on `ℤ^n` with continuous atomic Hardy spaces on `ℝ^n`, proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **General kernel operators (`PaperLib.BozaCarroDiscreteHardy`)**: shift-synthesis extension
   `discreteToContExtension`, restriction `contToDiscreteRestriction`, forward boundedness
   `E_Φ : H^{p, q, s}_{at}(ℤ^n) → H^{p, ∞, s}_{at}(ℝ^n)` for compactly supported bounded measurable
   kernels `Φ`, and cardinal B-spline (`tensorCardinalSpline`) and tent (`tentKernel`) instances.
2. **Piecewise-constant `H^1` equivalence (`PaperLib.DiscreteHardy`)**: piecewise-constant
   extension `bozaCarroExtend`, cell-average restriction `bozaCarroRestrict`, two-sided atomic
   `H^1(ℤ^N) ↔ H^1(ℝ^N)` extended-norm equivalence (`1 < q ≤ ∞`), and unit-cube indicator bridges
   identifying them with `discreteToContExtension` and `contToDiscreteRestriction` at `𝟏_{[0,1)^N}`.

## Main definitions

* `PaperLib.BozaCarroDiscreteHardy.discreteToContExtension`,
  `PaperLib.BozaCarroDiscreteHardy.contToDiscreteRestriction`,
  `PaperLib.BozaCarroDiscreteHardy.tensorCardinalSpline`,
  `PaperLib.BozaCarroDiscreteHardy.tentKernel`.
* `PaperLib.DiscreteHardy.bozaCarroExtend`, `PaperLib.DiscreteHardy.bozaCarroRestrict`.

## Main results

* `PaperLib.BozaCarroDiscreteHardy.exists_contAtomicHardyEPow_extension_top_le`,
  `PaperLib.BozaCarroDiscreteHardy.exists_contAtomicHardyEPow_extension_le`,
  `PaperLib.BozaCarroDiscreteHardy.MemDiscreteAtomicHardy.extension`,
  `PaperLib.BozaCarroDiscreteHardy.exists_contAtomicHardyEPow_extension_cardinalSpline_le`,
  `PaperLib.BozaCarroDiscreteHardy.exists_contAtomicHardyEPow_extension_tent_le`.
* `PaperLib.DiscreteHardy.bozaCarroRestrict_bozaCarroExtend`,
  `PaperLib.DiscreteHardy.eAtomicHardyNorm_bozaCarroExtend_le`,
  `PaperLib.DiscreteHardy.eDiscreteHardyPNorm_le_eAtomicHardyNorm_bozaCarroExtend`,
  `PaperLib.DiscreteHardy.memDiscreteAtomicHardy_iff_memAtomicHardy_extension`.
* `PaperLib.DiscreteHardy.bozaCarroExtend_eq_discreteToContExtension`,
  `PaperLib.DiscreteHardy.bozaCarroRestrict_eq_contToDiscreteRestriction`.

## References

* S. Boza and M. J. Carro, *Discrete Hardy spaces*, Studia Math. **129** (1998), 31–50.
* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A **132**
  (2002), 25–43.
-/

public section

namespace PaperLib.BozaCarroDiscreteHardy

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

variable {n : ℕ}

/-! ### 1. General-Kernel Extension and Restriction Operators -/

section Operators

/-- Discrete-to-continuous shift-synthesis extension operator
`E_Φ b x = ∑' j : ℤ^n, b j * Φ (x - j)`. -/
@[expose] noncomputable def discreteToContExtension (Φ : (Fin n → ℝ) → ℂ)
    (b : (Fin n → ℤ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  ∑' j : Fin n → ℤ, b j * Φ (x - fun l ↦ (j l : ℝ))

/-- Pointwise unfolding identity for `discreteToContExtension`. -/
theorem discreteToContExtension_def (Φ : (Fin n → ℝ) → ℂ) (b : (Fin n → ℤ) → ℂ) (x : Fin n → ℝ) :
    discreteToContExtension Φ b x = ∑' j : Fin n → ℤ, b j * Φ (x - fun l ↦ (j l : ℝ)) := rfl

/-- Extending the zero sequence vanishes identically. -/
@[simp] theorem discreteToContExtension_zero (Φ : (Fin n → ℝ) → ℂ) (x : Fin n → ℝ) :
    discreteToContExtension Φ 0 x = 0 := by simp [discreteToContExtension_def]

/-- Extending any sequence against the zero kernel vanishes identically. -/
@[simp] theorem discreteToContExtension_zero_kernel (b : (Fin n → ℤ) → ℂ) (x : Fin n → ℝ) :
    discreteToContExtension 0 b x = 0 := by simp [discreteToContExtension_def]

/-- Complex scalar homogeneity of `discreteToContExtension`. -/
theorem discreteToContExtension_smul (Φ : (Fin n → ℝ) → ℂ) (c : ℂ) (b : (Fin n → ℤ) → ℂ)
    (x : Fin n → ℝ) :
    discreteToContExtension Φ (c • b) x = c * discreteToContExtension Φ b x := by
  simp only [discreteToContExtension_def, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

/-- Pointwise additivity of `discreteToContExtension` under summability at `x`. -/
theorem discreteToContExtension_add (Φ : (Fin n → ℝ) → ℂ) {b₁ b₂ : (Fin n → ℤ) → ℂ}
    {x : Fin n → ℝ}
    (h₁ : Summable fun j : Fin n → ℤ ↦ b₁ j * Φ (x - fun l ↦ (j l : ℝ)))
    (h₂ : Summable fun j : Fin n → ℤ ↦ b₂ j * Φ (x - fun l ↦ (j l : ℝ))) :
    discreteToContExtension Φ (b₁ + b₂) x =
      discreteToContExtension Φ b₁ x + discreteToContExtension Φ b₂ x := by
  simp only [discreteToContExtension_def, Pi.add_apply, add_mul]; exact h₁.tsum_add h₂

/-- When `b` vanishes outside a finite set `Q`, `discreteToContExtension Φ b x` reduces to a
finite sum over `Q`. -/
theorem discreteToContExtension_eq_sum_of_support_subset (Φ : (Fin n → ℝ) → ℂ)
    {b : (Fin n → ℤ) → ℂ} {Q : Finset (Fin n → ℤ)} (hb : ∀ j, j ∉ Q → b j = 0) (x : Fin n → ℝ) :
    discreteToContExtension Φ b x = ∑ j ∈ Q, b j * Φ (x - fun l ↦ (j l : ℝ)) :=
  tsum_eq_sum fun j hj ↦ by simp [hb j hj]

private lemma exists_nat_ball_subset_of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    {f : E → ℂ} (hf : HasCompactSupport f) :
    ∃ R : ℕ, 1 ≤ R ∧ Function.support f ⊆ Metric.ball (0 : E) (R : ℝ) := by
  obtain ⟨r, hr⟩ := hf.isCompact.isBounded.subset_ball (0 : E)
  refine ⟨Nat.ceil r + 1, Nat.le_add_left 1 _, fun x hx ↦ ?_⟩
  have hmem := hr (subset_tsupport f hx)
  rw [Metric.mem_ball, dist_zero_right] at hmem ⊢
  exact hmem.trans_le ((Nat.le_ceil r).trans (by exact_mod_cast Nat.le_succ _))

private noncomputable def activeShiftFinset (x : Fin n → ℝ) (R : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun l ↦ Finset.Icc (⌊x l⌋ - (R : ℤ)) (⌊x l⌋ + (R : ℤ))

private lemma mem_activeShiftFinset_of_norm_sub_lt {x : Fin n → ℝ} {R : ℕ} {j : Fin n → ℤ}
    (hj : x - (fun l ↦ (j l : ℝ)) ∈ Metric.ball (0 : Fin n → ℝ) (R : ℝ)) :
    j ∈ activeShiftFinset x R := by
  rw [Metric.mem_ball, dist_zero_right] at hj
  rw [activeShiftFinset, Fintype.mem_piFinset]; intro l
  have hnl : -(R : ℝ) < x l - (j l : ℝ) ∧ x l - (j l : ℝ) < (R : ℝ) := by
    simpa [Pi.sub_apply, Real.norm_eq_abs, abs_lt] using
      (norm_le_pi_norm (x - fun l ↦ (j l : ℝ)) l).trans_lt hj
  have hfl := Int.floor_le (x l); have hfl1 := Int.lt_floor_add_one (x l)
  exact Finset.mem_Icc.mpr ⟨Int.cast_le (R := ℝ).mp (by push_cast; linarith),
    Int.lt_add_one_iff.mp (Int.cast_lt (R := ℝ).mp (by push_cast; linarith))⟩

private lemma card_activeShiftFinset (x : Fin n → ℝ) (R : ℕ) :
    (activeShiftFinset x R).card = (2 * R + 1) ^ n := by
  rw [activeShiftFinset, Fintype.card_piFinset]
  simp [show ∀ l : Fin n, (Finset.Icc (⌊x l⌋ - (R : ℤ)) (⌊x l⌋ + (R : ℤ))).card = 2 * R + 1 by
    intro l; rw [Int.card_Icc]; omega]

private lemma discreteToContExtension_eq_sum_of_ball {Φ : (Fin n → ℝ) → ℂ} {R : ℕ}
    (hΦ : Function.support Φ ⊆ Metric.ball (0 : Fin n → ℝ) (R : ℝ))
    (b : (Fin n → ℤ) → ℂ) (x : Fin n → ℝ) :
    discreteToContExtension Φ b x =
      ∑ j ∈ activeShiftFinset x R, b j * Φ (x - fun l ↦ (j l : ℝ)) := by
  refine tsum_eq_sum fun j hj ↦ ?_
  by_contra hne
  exact hj (mem_activeShiftFinset_of_norm_sub_lt (hΦ (right_ne_zero_of_mul hne)))

/-- When `Φ` has compact support, `discreteToContExtension Φ b x` reduces at each `x` to a
finite sum over a shift set `S` independent of `b`. -/
theorem discreteToContExtension_eq_sum_of_hasCompactSupport {Φ : (Fin n → ℝ) → ℂ}
    (hΦ : HasCompactSupport Φ) (x : Fin n → ℝ) :
    ∃ S : Finset (Fin n → ℤ), ∀ b : (Fin n → ℤ) → ℂ,
      discreteToContExtension Φ b x = ∑ j ∈ S, b j * Φ (x - fun l ↦ (j l : ℝ)) := by
  obtain ⟨R, _, hR⟩ := exists_nat_ball_subset_of_hasCompactSupport hΦ
  exact ⟨activeShiftFinset x R, fun b ↦ discreteToContExtension_eq_sum_of_ball hR b x⟩

/-- Unconditional pointwise additivity of `discreteToContExtension Φ` for compactly supported
`Φ`. -/
theorem discreteToContExtension_add_of_hasCompactSupport {Φ : (Fin n → ℝ) → ℂ}
    (hΦ : HasCompactSupport Φ) (b₁ b₂ : (Fin n → ℤ) → ℂ) (x : Fin n → ℝ) :
    discreteToContExtension Φ (b₁ + b₂) x =
      discreteToContExtension Φ b₁ x + discreteToContExtension Φ b₂ x := by
  obtain ⟨R, _, hR⟩ := exists_nat_ball_subset_of_hasCompactSupport hΦ
  have hsum : ∀ b : (Fin n → ℤ) → ℂ,
      Summable fun j : Fin n → ℤ ↦ b j * Φ (x - fun l ↦ (j l : ℝ)) := fun b ↦
    summable_of_ne_finset_zero (s := activeShiftFinset x R) fun j hj ↦ by
      by_contra hne
      exact hj (mem_activeShiftFinset_of_norm_sub_lt (hR (right_ne_zero_of_mul hne)))
  exact discreteToContExtension_add Φ (hsum b₁) (hsum b₂)

/-- Continuous-to-discrete sampling/restriction operator
`R_χ f j = ∫ x : ℝ^n, f x * χ (x - j)`. -/
@[expose] noncomputable def contToDiscreteRestriction (χ f : (Fin n → ℝ) → ℂ)
    (j : Fin n → ℤ) : ℂ :=
  ∫ x : Fin n → ℝ, f x * χ (x - fun l ↦ (j l : ℝ))

/-- Pointwise unfolding identity for `contToDiscreteRestriction`. -/
theorem contToDiscreteRestriction_def (χ f : (Fin n → ℝ) → ℂ) (j : Fin n → ℤ) :
    contToDiscreteRestriction χ f j = ∫ x : Fin n → ℝ, f x * χ (x - fun l ↦ (j l : ℝ)) := rfl

/-- Restricting the zero function vanishes identically. -/
@[simp] theorem contToDiscreteRestriction_zero (χ : (Fin n → ℝ) → ℂ) (j : Fin n → ℤ) :
    contToDiscreteRestriction χ 0 j = 0 := by simp [contToDiscreteRestriction_def]

/-- Restricting any function against the zero kernel vanishes identically. -/
@[simp] theorem contToDiscreteRestriction_zero_kernel (f : (Fin n → ℝ) → ℂ) (j : Fin n → ℤ) :
    contToDiscreteRestriction 0 f j = 0 := by simp [contToDiscreteRestriction_def]

/-- Complex scalar homogeneity of `contToDiscreteRestriction`. -/
theorem contToDiscreteRestriction_smul (χ : (Fin n → ℝ) → ℂ) (c : ℂ) (f : (Fin n → ℝ) → ℂ)
    (j : Fin n → ℤ) :
    contToDiscreteRestriction χ (c • f) j = c * contToDiscreteRestriction χ f j := by
  simp only [contToDiscreteRestriction_def, Pi.smul_apply, smul_eq_mul, mul_assoc,
    integral_const_mul]

/-- Pointwise additivity of `contToDiscreteRestriction` under integrability at `j`. -/
theorem contToDiscreteRestriction_add {χ f₁ f₂ : (Fin n → ℝ) → ℂ} {j : Fin n → ℤ}
    (h₁ : Integrable (fun x ↦ f₁ x * χ (x - fun l ↦ (j l : ℝ))) volume)
    (h₂ : Integrable (fun x ↦ f₂ x * χ (x - fun l ↦ (j l : ℝ))) volume) :
    contToDiscreteRestriction χ (f₁ + f₂) j =
      contToDiscreteRestriction χ f₁ j + contToDiscreteRestriction χ f₂ j := by
  simp only [contToDiscreteRestriction_def, Pi.add_apply, add_mul]; exact integral_add h₁ h₂

end Operators

/-! ### 2. Forward Extension Boundedness and Cardinal B-Spline Instantiations -/

section ForwardExtension

private lemma eq_zero_of_isDiscretePQAtom_dim_zero {p : ℝ} {q : ℝ≥0∞} {s : ℕ}
    {Q : Finset (Fin 0 → ℤ)} {a : (Fin 0 → ℤ) → ℂ} (ha : IsDiscretePQAtom p q s Q a) :
    a = 0 := by
  obtain ⟨q0, hq0⟩ := ha.isDiscreteCube.nonempty
  have hQeq : Q = {0} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Subsingleton.elim q0 0 ▸ hq0, fun k _ ↦ Subsingleton.elim k 0⟩
  have hm := ha.moment_eq_zero 0 (Nat.zero_le s)
  rw [hQeq, Finset.sum_singleton, multiPow_zero_exp, one_mul] at hm
  ext j; rw [Subsingleton.elim j 0, hm]; rfl

private lemma eq_zero_of_memDiscreteAtomicHardy_dim_zero {p : ℝ} (hp₀ : 0 ≤ p) {q : ℝ≥0∞} {s : ℕ}
    {b : (Fin 0 → ℤ) → ℂ} (hb : MemDiscreteAtomicHardy 0 p q s b) : b = 0 := by
  obtain ⟨_, _, _, hdec⟩ := (memDiscreteAtomicHardy_iff hp₀).mp hb
  ext j
  have hs := hdec.hasSum j
  simp_rw [eq_zero_of_isDiscretePQAtom_dim_zero (hdec.atom _), Pi.zero_apply, mul_zero] at hs
  exact hs.unique hasSum_zero

private lemma integrable_contMultiPow_mul_of_bound {Φ : (Fin n → ℝ) → ℂ}
    (hΦ_meas : AEStronglyMeasurable Φ volume) (hΦ_supp : HasCompactSupport Φ)
    {M : ℝ} (hΦ_bd : ∀ x, ‖Φ x‖ ≤ M) (γ : Fin n → ℕ) :
    Integrable (fun y : Fin n → ℝ ↦ contMultiPow y γ * Φ y) volume := by
  obtain ⟨R, _, hR⟩ := exists_nat_ball_subset_of_hasCompactSupport hΦ_supp
  let K : Set (Fin n → ℝ) := Metric.closedBall 0 (R : ℝ)
  have hK_supp : Function.support (fun y ↦ contMultiPow y γ * Φ y) ⊆ K := fun y hy ↦
    Metric.ball_subset_closedBall (hR (right_ne_zero_of_mul hy))
  have hbound : ∀ y ∈ K, ‖contMultiPow y γ * Φ y‖ ≤ (R : ℝ) ^ (∑ l : Fin n, γ l) * max M 0 := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    rw [norm_mul, contMultiPow_def, norm_prod, ← Finset.prod_pow_eq_pow_sum]
    refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun l _ ↦ ?_)
      ((hΦ_bd y).trans (le_max_left _ _)) (norm_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Nat.cast_nonneg R) _)
    rw [norm_pow, Complex.norm_real]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm y l).trans hy) _
  have hint_on : IntegrableOn (fun y : Fin n → ℝ ↦ contMultiPow y γ * Φ y) K volume :=
    IntegrableOn.of_bound (isCompact_closedBall (0 : Fin n → ℝ) (R : ℝ)).measure_lt_top
      ((continuous_contMultiPow γ).aestronglyMeasurable.mul hΦ_meas).restrict _
      (ae_restrict_of_forall_mem Metric.isClosed_closedBall.measurableSet hbound)
  rw [← Set.indicator_eq_self.mpr hK_supp]
  exact (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).mpr hint_on

private lemma contMultiPow_add_int_eq_sum (y : Fin n → ℝ) (j : Fin n → ℤ) (β : Fin n → ℕ) :
    contMultiPow (y + fun l ↦ (j l : ℝ)) β =
      ∑ α ∈ Fintype.piFinset (fun l : Fin n ↦ Finset.range (β l + 1)),
        (∏ l : Fin n, ((β l).choose (α l) : ℂ)) *
          contMultiPow y (β - α) * multiPow j α := by
  have hprod : contMultiPow (y + fun l ↦ (j l : ℝ)) β =
      ∏ l : Fin n, ∑ k : Fin (β l + 1),
        ((β l).choose (k : ℕ) : ℂ) * (y l : ℂ) ^ (β l - (k : ℕ)) *
          ((j l : ℂ) ^ (k : ℕ)) := by
    rw [contMultiPow_def]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [Pi.add_apply, Complex.ofReal_add, add_comm, add_pow,
      ← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
        ((j l : ℝ) : ℂ) ^ k * (y l : ℂ) ^ (β l - k) * ((β l).choose k : ℂ)) (β l + 1)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [Complex.ofReal_intCast]; ring
  rw [hprod, Fintype.prod_sum]
  refine Finset.sum_bij (fun α _ l ↦ (α l : ℕ))
    (fun α _ ↦ Fintype.mem_piFinset.mpr fun l ↦ Finset.mem_range.mpr (α l).isLt)
    (fun _ _ _ _ h ↦ funext fun l ↦ Fin.ext (congrFun h l))
    (fun α hα ↦ ⟨fun l ↦ ⟨α l, Finset.mem_range.mp (Fintype.mem_piFinset.mp hα l)⟩,
      Finset.mem_univ _, rfl⟩)
    (fun α _ ↦ by
      simp only [contMultiPow_def, multiPow_def, Finset.prod_mul_distrib, Pi.sub_apply])

private lemma contMultiPow_add_int_mul_eq_sum (Φ : (Fin n → ℝ) → ℂ) (j : Fin n → ℤ)
    (β : Fin n → ℕ) :
    (fun y : Fin n → ℝ ↦ contMultiPow (y + fun l ↦ (j l : ℝ)) β * Φ y) =
      fun y ↦ ∑ α ∈ Fintype.piFinset (fun l : Fin n ↦ Finset.range (β l + 1)),
        ((∏ l : Fin n, ((β l).choose (α l) : ℂ)) * multiPow j α) *
          (contMultiPow y (β - α) * Φ y) := by
  ext y; rw [contMultiPow_add_int_eq_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integral_contMultiPow_add_mul_mem_polySubmodule {s : ℕ} {Φ : (Fin n → ℝ) → ℂ}
    (hΦ_meas : AEStronglyMeasurable Φ volume) (hΦ_supp : HasCompactSupport Φ)
    {M : ℝ} (hΦ_bd : ∀ x, ‖Φ x‖ ≤ M) {β : Fin n → ℕ} (hβ : ∑ l : Fin n, β l ≤ s) :
    (fun j : Fin n → ℤ ↦ ∫ y : Fin n → ℝ, contMultiPow (y + fun l ↦ (j l : ℝ)) β * Φ y) ∈
      polySubmodule n s := by
  let S := Fintype.piFinset fun l : Fin n ↦ Finset.range (β l + 1)
  have heq : (fun j : Fin n → ℤ ↦
      ∫ y : Fin n → ℝ, contMultiPow (y + fun l ↦ (j l : ℝ)) β * Φ y) =
      ∑ α ∈ S, ((∏ l : Fin n, ((β l).choose (α l) : ℂ)) *
          ∫ y : Fin n → ℝ, contMultiPow y (β - α) * Φ y) •
        (fun j : Fin n → ℤ ↦ multiPow j α) := by
    ext j
    rw [contMultiPow_add_int_mul_eq_sum, integral_finsetSum _ fun α _ ↦
      (integrable_contMultiPow_mul_of_bound hΦ_meas hΦ_supp hΦ_bd (β - α)).const_mul _]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, integral_const_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]
  refine Submodule.sum_mem _ fun α hα ↦ Submodule.smul_mem _ _ (multiPow_mem_polySubmodule ?_)
  exact (Finset.sum_le_sum fun l _ ↦
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hα l))).trans hβ

private lemma isContCubePQAtom_discreteToContExtension {p : ℝ} (hp₀ : 0 < p) {s : ℕ}
    {Φ : (Fin n → ℝ) → ℂ} (hΦ_meas : AEStronglyMeasurable Φ volume)
    (hΦ_supp : HasCompactSupport Φ) {M : ℝ} (hΦ_bd : ∀ x, ‖Φ x‖ ≤ M)
    {R : ℕ} (hR : Function.support Φ ⊆ Metric.ball (0 : Fin n → ℝ) (R : ℝ))
    {a₀ : Fin n → ℤ} {L : ℕ} (hL : 1 ≤ L) {a : (Fin n → ℤ) → ℂ}
    (ha : IsDiscretePQAtom p ∞ s (discreteCube a₀ L) a) :
    let CΦ : ℝ := (2 * (R : ℝ) + 1) ^ n * (max M 0 + 1) * (1 + 2 * (R : ℝ)) ^ ((n : ℝ) / p)
    0 < CΦ ∧
      IsContCubePQAtom p ∞ s (contCube (fun l ↦ (a₀ l : ℝ) - (R : ℝ)) ((L : ℝ) + 2 * (R : ℝ)))
        ((CΦ⁻¹ : ℂ) • discreteToContExtension Φ a) := by
  intro CΦ
  have hCΦ_pos : 0 < CΦ := by positivity
  refine ⟨hCΦ_pos, ?_⟩
  let Qc : Set (Fin n → ℝ) := contCube (fun l ↦ (a₀ l : ℝ) - (R : ℝ)) ((L : ℝ) + 2 * (R : ℝ))
  have hLr_pos : 0 < (L : ℝ) + 2 * (R : ℝ) := by positivity
  have hQc_cube : IsContCube Qc := isContCube_contCube _ hLr_pos
  have hext_eq : discreteToContExtension Φ a =
      fun x ↦ ∑ j ∈ discreteCube a₀ L, a j * Φ (x - fun l ↦ (j l : ℝ)) :=
    funext (discreteToContExtension_eq_sum_of_support_subset Φ ha.eq_zero_of_notMem)
  have hmeas : AEStronglyMeasurable ((CΦ⁻¹ : ℂ) • discreteToContExtension Φ a) volume := by
    rw [hext_eq]
    exact (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      (hΦ_meas.comp_quasiMeasurePreserving (measurePreserving_sub_right volume
        (fun l ↦ (j l : ℝ))).quasiMeasurePreserving).const_mul _).const_smul (CΦ⁻¹ : ℂ)
  have hsupp : ∀ x, x ∉ Qc → ((CΦ⁻¹ : ℂ) • discreteToContExtension Φ a) x = 0 := by
    intro x hx
    rw [Pi.smul_apply, smul_eq_mul, hext_eq]
    dsimp only
    rw [Finset.sum_eq_zero, mul_zero]
    intro j hj
    by_cases hΦ0 : Φ (x - fun l ↦ (j l : ℝ)) = 0
    · simp [hΦ0]
    · exfalso; apply hx; rw [mem_contCube]; intro l
      have hball : ‖x - fun l ↦ (j l : ℝ)‖ < (R : ℝ) := by
        simpa [Metric.mem_ball, dist_zero_right] using hR hΦ0
      have hnl : -(R : ℝ) < x l - (j l : ℝ) ∧ x l - (j l : ℝ) < (R : ℝ) := by
        simpa [Pi.sub_apply, Real.norm_eq_abs, abs_lt] using
          (norm_le_pi_norm (x - fun l ↦ (j l : ℝ)) l).trans_lt hball
      have hjl := (mem_discreteCube.mp hj) l
      have hjl1 : (a₀ l : ℝ) ≤ (j l : ℝ) := Int.cast_le.mpr hjl.1
      have hjl2 : (j l : ℝ) ≤ (a₀ l : ℝ) + (L : ℝ) := by exact_mod_cast (by omega : j l ≤ a₀ l + L)
      exact ⟨by linarith [hnl.1, hjl1], by linarith [hnl.2, hjl2]⟩
  have hnorm_bd : ∀ x : Fin n → ℝ,
      ‖((CΦ⁻¹ : ℂ) • discreteToContExtension Φ a) x‖ ≤ (volume.real Qc) ^ (-p⁻¹) := by
    intro x
    have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hext_bd : ‖discreteToContExtension Φ a x‖ ≤
        (2 * (R : ℝ) + 1) ^ n * (max M 0 + 1) * (L : ℝ) ^ (-((n : ℝ) / p)) := by
      rw [discreteToContExtension_eq_sum_of_ball hR]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
        (g := fun _ ↦ (max M 0 + 1) * (L : ℝ) ^ (-((n : ℝ) / p))) fun j _ ↦ ?_).trans_eq ?_)
      · have ha_bd := ha.norm_le_card_top j
        rw [card_discreteCube, show (((L ^ n : ℕ) : ℝ)) ^ (-p⁻¹) = (L : ℝ) ^ (-((n : ℝ) / p)) by
          push_cast; rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; congr 1; ring] at ha_bd
        rw [norm_mul, mul_comm (max M 0 + 1)]
        exact mul_le_mul ha_bd ((hΦ_bd _).trans ((le_max_left _ _).trans (by linarith)))
          (norm_nonneg _) (Real.rpow_nonneg hLpos.le _)
      · rw [Finset.sum_const, card_activeShiftFinset, nsmul_eq_mul]; push_cast; ring
    have hratio : (L : ℝ) ^ (-((n : ℝ) / p)) ≤
        (1 + 2 * (R : ℝ)) ^ ((n : ℝ) / p) * (volume.real Qc) ^ (-p⁻¹) := by
      rw [volume_real_contCube _ hLr_pos.le, ← Real.rpow_natCast ((L : ℝ) + 2 * (R : ℝ)) n,
        ← Real.rpow_mul hLr_pos.le, show (n : ℝ) * (-p⁻¹) = -((n : ℝ) / p) by ring]
      have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have hpow_le : ((L : ℝ) + 2 * (R : ℝ)) ^ ((n : ℝ) / p) ≤
          (1 + 2 * (R : ℝ)) ^ ((n : ℝ) / p) * (L : ℝ) ^ ((n : ℝ) / p) := by
        rw [← Real.mul_rpow (by positivity) hLpos.le]
        exact Real.rpow_le_rpow hLr_pos.le (by nlinarith [Nat.cast_nonneg (α := ℝ) R])
          (div_nonneg (Nat.cast_nonneg n) hp₀.le)
      rw [Real.rpow_neg hLpos.le, Real.rpow_neg hLr_pos.le, inv_eq_one_div, inv_eq_one_div,
        mul_one_div, le_div_iff₀ (Real.rpow_pos_of_pos hLr_pos _), div_mul_eq_mul_div,
        div_le_iff₀ (Real.rpow_pos_of_pos hLpos _)]
      linarith [hpow_le]
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hCΦ_pos, inv_mul_le_iff₀ hCΦ_pos]
    exact hext_bd.trans ((mul_le_mul_of_nonneg_left hratio (by positivity)).trans_eq
      (by dsimp only [CΦ]; ring))
  have hmom : ∀ β : Fin n → ℕ, (∑ l : Fin n, β l) ≤ s →
      ∫ x in Qc, contMultiPow x β * ((CΦ⁻¹ : ℂ) • discreteToContExtension Φ a) x = 0 := by
    intro β hβ
    have hsupp_mul : Function.support (fun x ↦
        contMultiPow x β * ((CΦ⁻¹ : ℂ) • discreteToContExtension Φ a) x) ⊆ Qc :=
      (Function.support_mul_subset_right _ _).trans fun x hx ↦ by
        by_contra hnx; exact hx (hsupp x hnx)
    rw [← integral_indicator hQc_cube.measurableSet, indicator_eq_self.mpr hsupp_mul]
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ (CΦ⁻¹ : ℂ), integral_const_mul]
    have hext_int : ∫ x : Fin n → ℝ, contMultiPow x β * discreteToContExtension Φ a x =
        ∑ j ∈ discreteCube a₀ L, a j *
          ∫ y : Fin n → ℝ, contMultiPow (y + fun l ↦ (j l : ℝ)) β * Φ y := by
      simp_rw [hext_eq, Finset.mul_sum]
      have hint_term : ∀ j ∈ discreteCube a₀ L,
          Integrable (fun x : Fin n → ℝ ↦
            contMultiPow x β * (a j * Φ (x - fun l ↦ (j l : ℝ)))) volume := fun j _ ↦ by
        have hmp := measurePreserving_sub_right (volume : Measure (Fin n → ℝ)) (fun l ↦ (j l : ℝ))
        rw [show (fun x : Fin n → ℝ ↦ contMultiPow x β * (a j * Φ (x - fun l ↦ (j l : ℝ)))) =
            (fun y : Fin n → ℝ ↦ a j * (contMultiPow (y + fun l ↦ (j l : ℝ)) β * Φ y)) ∘
              (fun x ↦ x - fun l ↦ (j l : ℝ)) by ext x; simp; ring]
        refine (hmp.integrable_comp_emb (Homeomorph.subRight _).measurableEmbedding).mpr
          (Integrable.const_mul ?_ (a j))
        rw [contMultiPow_add_int_mul_eq_sum]
        exact integrable_finsetSum _ fun α _ ↦
          (integrable_contMultiPow_mul_of_bound hΦ_meas hΦ_supp hΦ_bd (β - α)).const_mul _
      rw [integral_finsetSum _ hint_term]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [mul_left_comm _ (a j), integral_const_mul]
      congr 1
      have hmp := measurePreserving_add_right (volume : Measure (Fin n → ℝ)) (fun l ↦ (j l : ℝ))
      simpa [sub_add_cancel] using (hmp.integral_comp
        (Homeomorph.addRight (fun l ↦ (j l : ℝ))).measurableEmbedding
        (fun x : Fin n → ℝ ↦ contMultiPow x β * Φ (x - fun l ↦ (j l : ℝ)))).symm
    rw [hext_int]
    have hP_mom := ha.sum_of_isPolyOfDeg_eq_zero le_rfl ((isPolyOfDeg_def s _).mpr
      (integral_contMultiPow_add_mul_mem_polySubmodule hΦ_meas hΦ_supp hΦ_bd hβ))
    rw [show ∑ j ∈ discreteCube a₀ L,
          a j * ∫ y : Fin n → ℝ, contMultiPow (y + fun l ↦ (j l : ℝ)) β * Φ y =
        ∑ j ∈ discreteCube a₀ L,
          (∫ y : Fin n → ℝ, contMultiPow (y + fun l ↦ (j l : ℝ)) β * Φ y) * a j from
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _, hP_mom, mul_zero]
  refine isContCubePQAtom_top_iff.mpr ⟨hQc_cube, hmeas, hsupp, ?_, hmom⟩
  rw [eLpNorm_exponent_top hmeas]
  exact eLpNormEssSup_le_of_ae_bound (ae_of_all volume hnorm_bd)

private noncomputable def boxShiftFinset (n K : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(K : ℤ)) (K : ℤ)

private lemma activeShiftFinset_subset_box (x : Fin n → ℝ) (R N : ℕ) {B : ℝ}
    (hx : x ∈ Metric.ball (0 : Fin n → ℝ) B) (hBN : B ≤ (N : ℝ)) :
    activeShiftFinset x R ⊆ boxShiftFinset n (N + R + 1) := by
  intro j hj
  rw [activeShiftFinset, Fintype.mem_piFinset] at hj
  rw [boxShiftFinset, Fintype.mem_piFinset]; intro l
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hxl_b := abs_lt.mp (Real.norm_eq_abs _ ▸ (norm_le_pi_norm x l).trans_lt hx)
  have hjl := Finset.mem_Icc.mp (hj l)
  have hjl1 : (⌊x l⌋ : ℝ) - (R : ℝ) ≤ (j l : ℝ) := by exact_mod_cast hjl.1
  have hjl2 : (j l : ℝ) ≤ (⌊x l⌋ : ℝ) + (R : ℝ) := by exact_mod_cast hjl.2
  have hfl := Int.floor_le (x l); have hfl1 := Int.lt_floor_add_one (x l)
  exact Finset.mem_Icc.mpr ⟨Int.cast_le (R := ℝ).mp (by push_cast; linarith),
    Int.cast_le (R := ℝ).mp (by push_cast; linarith)⟩

private lemma integrable_kernel_shift {Φ : (Fin n → ℝ) → ℂ}
    (hΦ_meas : AEStronglyMeasurable Φ volume) (hΦ_supp : HasCompactSupport Φ)
    {M : ℝ} (hΦ_bd : ∀ x, ‖Φ x‖ ≤ M) (j : Fin n → ℤ) :
    Integrable (fun x : Fin n → ℝ ↦ Φ (x - fun l ↦ (j l : ℝ))) volume :=
  ((measurePreserving_sub_right (volume : Measure (Fin n → ℝ))
      (fun l ↦ (j l : ℝ))).integrable_comp_emb (Homeomorph.subRight _).measurableEmbedding).mpr
    (by simpa [contMultiPow_zero_exp] using
      integrable_contMultiPow_mul_of_bound hΦ_meas hΦ_supp hΦ_bd (0 : Fin n → ℕ))

private lemma locallyIntegrable_discreteToContExtension {Φ : (Fin n → ℝ) → ℂ}
    (hΦ_meas : AEStronglyMeasurable Φ volume) (hΦ_supp : HasCompactSupport Φ)
    {M : ℝ} (hΦ_bd : ∀ x, ‖Φ x‖ ≤ M) (b : (Fin n → ℤ) → ℂ) :
    LocallyIntegrable (discreteToContExtension Φ b) volume := by
  obtain ⟨R, _, hR_supp⟩ := exists_nat_ball_subset_of_hasCompactSupport hΦ_supp
  rw [locallyIntegrable_iff]; intro K hK
  obtain ⟨RK, hRK⟩ := hK.isBounded.subset_ball (0 : Fin n → ℝ)
  let JK : Finset (Fin n → ℤ) := boxShiftFinset n (Nat.ceil RK + R + 1)
  have hK_eq : Set.EqOn (discreteToContExtension Φ b)
      (fun x ↦ ∑ j ∈ JK, b j * Φ (x - fun l ↦ (j l : ℝ))) K := fun x hx ↦ by
    rw [discreteToContExtension_eq_sum_of_ball hR_supp]
    refine Finset.sum_subset (activeShiftFinset_subset_box x R _ (hRK hx) (Nat.le_ceil RK))
      fun j _ hnot ↦ ?_
    by_contra hmul
    exact hnot (mem_activeShiftFinset_of_norm_sub_lt (hR_supp (right_ne_zero_of_mul hmul)))
  exact ((integrable_finsetSum JK fun j _ ↦
    (integrable_kernel_shift hΦ_meas hΦ_supp hΦ_bd j).const_mul (b j)).integrableOn).congr_fun
    (fun x hx ↦ (hK_eq hx).symm) hK.measurableSet

private lemma hasSum_discreteToContExtension_pairing {s : ℕ} {Φ : (Fin n → ℝ) → ℂ}
    (hΦ_meas : AEStronglyMeasurable Φ volume) (hΦ_supp : HasCompactSupport Φ)
    {M : ℝ} (hΦ_bd : ∀ x, ‖Φ x‖ ≤ M) {R : ℕ}
    (hR_supp : Function.support Φ ⊆ Metric.ball (0 : Fin n → ℝ) (R : ℝ))
    {b : (Fin n → ℤ) → ℂ} {lam : ℕ → ℂ} {a : ℕ → (Fin n → ℤ) → ℂ}
    (hdec_sum : ∀ j : Fin n → ℤ, HasSum (fun k : ℕ ↦ lam k * a k j) (b j))
    {CΦ : ℝ} {ac : ℕ → (Fin n → ℝ) → ℂ}
    (hac_eq : ∀ k : ℕ, discreteToContExtension Φ (a k) = (CΦ : ℂ) • ac k)
    {ψ : (Fin n → ℝ) → ℂ} (hψ : IsContTestFun n s ψ) :
    HasSum (fun k : ℕ ↦ ((CΦ : ℂ) * lam k) * ∫ x, ac k x * ψ x)
      (∫ x, discreteToContExtension Φ b x * ψ x) := by
  obtain ⟨Rψ, _, hRψ⟩ := exists_nat_ball_subset_of_hasCompactSupport hψ.2
  obtain ⟨Mψ, hMψ⟩ := hψ.2.exists_bound_of_continuous hψ.1.continuous
  let J : Finset (Fin n → ℤ) := boxShiftFinset n (Rψ + R + 1)
  have hmul_eq : ∀ (seq : (Fin n → ℤ) → ℂ) (x : Fin n → ℝ),
      discreteToContExtension Φ seq x * ψ x =
        ∑ j ∈ J, seq j * (Φ (x - fun l ↦ (j l : ℝ)) * ψ x) := fun seq x ↦ by
    by_cases hψx : ψ x = 0
    · simp [hψx]
    · rw [discreteToContExtension_eq_sum_of_ball hR_supp, Finset.sum_mul]; simp_rw [mul_assoc]
      refine Finset.sum_subset (activeShiftFinset_subset_box x R Rψ (hRψ hψx) le_rfl)
        fun j _ hnot ↦ ?_
      have hΦ0 : Φ (x - fun l ↦ (j l : ℝ)) = 0 := by
        by_contra hne; exact hnot (mem_activeShiftFinset_of_norm_sub_lt (hR_supp hne))
      simp [hΦ0]
  have hint_ker : ∀ j : Fin n → ℤ,
      Integrable (fun x : Fin n → ℝ ↦ Φ (x - fun l ↦ (j l : ℝ)) * ψ x) volume := fun j ↦ by
    simpa only [mul_comm] using (integrable_kernel_shift hΦ_meas hΦ_supp hΦ_bd j).bdd_mul
      hψ.1.continuous.aestronglyMeasurable (ae_of_all _ hMψ)
  have hpair : ∀ seq : (Fin n → ℤ) → ℂ, ∫ x : Fin n → ℝ, discreteToContExtension Φ seq x * ψ x =
      ∑ j ∈ J, seq j * ∫ x : Fin n → ℝ, Φ (x - fun l ↦ (j l : ℝ)) * ψ x := fun seq ↦ by
    simp_rw [hmul_eq seq]
    rw [integral_finsetSum _ fun j _ ↦ (hint_ker j).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hpair_k : ∀ k : ℕ, ((CΦ : ℂ) * lam k) * ∫ x : Fin n → ℝ, ac k x * ψ x =
      ∑ j ∈ J, (lam k * a k j) * ∫ x : Fin n → ℝ, Φ (x - fun l ↦ (j l : ℝ)) * ψ x := fun k ↦ by
    have hC_eq : ((CΦ : ℂ) * lam k) * ∫ x : Fin n → ℝ, ac k x * ψ x =
        lam k * ∫ x : Fin n → ℝ, discreteToContExtension Φ (a k) x * ψ x := by
      rw [hac_eq k]; simp_rw [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]; ring
    rw [hC_eq, hpair (a k), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hpair_k, hpair b]
  exact hasSum_sum fun j _ ↦ (hdec_sum j).mul_right _

/-- Uniform `H^{p, ∞, s}_{at}(ℝ^n)` energy bound on `discreteToContExtension Φ` in terms of
`H^{p, ∞, s}_{at}(ℤ^n)`. -/
theorem exists_contAtomicHardyEPow_extension_top_le {p : ℝ} (hp₀ : 0 < p) (s : ℕ)
    {Φ : (Fin n → ℝ) → ℂ} (hΦ_meas : AEStronglyMeasurable Φ volume)
    (hΦ_supp : HasCompactSupport Φ) (hΦ_bd : BddAbove (Set.range fun x ↦ ‖Φ x‖)) :
    ∃ C > (0 : ℝ), ∀ b : (Fin n → ℤ) → ℂ,
      contAtomicHardyEPow n p ∞ s (discreteToContExtension Φ b) ≤
        ENNReal.ofReal C * discreteAtomicHardyEPow n p ∞ s b := by
  obtain ⟨M, hM⟩ := hΦ_bd
  have hΦM : ∀ x, ‖Φ x‖ ≤ M := fun x ↦ hM ⟨x, rfl⟩
  obtain ⟨R, _, hR_supp⟩ := exists_nat_ball_subset_of_hasCompactSupport hΦ_supp
  let CΦ : ℝ := (2 * (R : ℝ) + 1) ^ n * (max M 0 + 1) * (1 + 2 * (R : ℝ)) ^ ((n : ℝ) / p)
  have hCΦ_pos : 0 < CΦ := by positivity
  have hC0 : ENNReal.ofReal (CΦ ^ p) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hCΦ_pos p)).ne'
  refine ⟨CΦ ^ p, Real.rpow_pos_of_pos hCΦ_pos p, fun b ↦ ?_⟩
  have hinv : (ENNReal.ofReal (CΦ ^ p))⁻¹ *
      contAtomicHardyEPow n p ∞ s (discreteToContExtension Φ b) ≤
      discreteAtomicHardyEPow n p ∞ s b := by
    refine le_iInf fun lam ↦ le_iInf fun Q ↦ le_iInf fun a ↦ le_iInf fun hdec ↦ ?_
    have hatom_ext : ∀ k : ℕ, ∃ (Qc : Set (Fin n → ℝ)) (ac : (Fin n → ℝ) → ℂ),
        IsContCubePQAtom p ∞ s Qc ac ∧ discreteToContExtension Φ (a k) = (CΦ : ℂ) • ac := fun k ↦ by
      obtain ⟨a₀, L, hL, hQk⟩ := (hdec.atom k).isDiscreteCube
      obtain ⟨_, hca⟩ := isContCubePQAtom_discreteToContExtension hp₀ hΦ_meas hΦ_supp hΦM hR_supp
        hL (hQk ▸ hdec.atom k)
      exact ⟨_, (CΦ⁻¹ : ℂ) • discreteToContExtension Φ (a k), hca,
        funext fun x ↦ by simp [Pi.smul_apply, smul_eq_mul, hCΦ_pos.ne']⟩
    choose Qc ac hac_atom hac_eq using hatom_ext
    let lamc : ℕ → ℂ := fun k ↦ (CΦ : ℂ) * lam k
    have htsum_c : ∑' k : ℕ, ‖lamc k‖ₑ ^ p = ENNReal.ofReal (CΦ ^ p) * ∑' k : ℕ, ‖lam k‖ₑ ^ p := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun k ↦ by
        rw [show lamc k = (CΦ : ℂ) * lam k from rfl, eNorm_mul,
          ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hCΦ_pos, ENNReal.ofReal_rpow_of_nonneg hCΦ_pos.le hp₀.le]
    have hlam_lt : ∑' k : ℕ, ‖lam k‖ₑ ^ p < ∞ := by
      have heq_tsum : ∑' k : ℕ, ‖lam k‖ₑ ^ p = ENNReal.ofReal (∑' k : ℕ, ‖lam k‖ ^ p) :=
        (tsum_congr fun k ↦ by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le]).trans
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hdec.summable_rpow).symm
      exact heq_tsum ▸ ENNReal.ofReal_lt_top
    have hdec_c : IsContAtomicDecomp p ∞ s (discreteToContExtension Φ b) lamc Qc ac :=
      ⟨locallyIntegrable_discreteToContExtension hΦ_meas hΦ_supp hΦM b,
        htsum_c ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlam_lt, hac_atom,
        fun ψ hψ ↦ hasSum_discreteToContExtension_pairing hΦ_meas hΦ_supp hΦM hR_supp
          hdec.hasSum hac_eq hψ⟩
    have hmul := mul_le_mul_of_nonneg_left
      ((contAtomicHardyEPow_le_of_decomp hdec_c).trans_eq htsum_c) bot_le
      (a := (ENNReal.ofReal (CΦ ^ p))⁻¹)
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hC0 ENNReal.ofReal_ne_top, one_mul] at hmul
  have h2 := mul_le_mul_of_nonneg_left hinv bot_le (a := ENNReal.ofReal (CΦ ^ p))
  rwa [← mul_assoc, ENNReal.mul_inv_cancel hC0 ENNReal.ofReal_ne_top, one_mul] at h2

/-- Forward extension boundedness `E_Φ : H^{p, q, s}_{at}(ℤ^n) → H^{p, ∞, s}_{at}(ℝ^n)`
for any bounded, compactly supported, `AEStronglyMeasurable` kernel `Φ`, for `0 < p ≤ 1`,
`1 ≤ q` with `p < q`, and `discreteHardyOrder n p ≤ s`. -/
theorem exists_contAtomicHardyEPow_extension_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q) {s : ℕ}
    (hs : discreteHardyOrder n p ≤ s) {Φ : (Fin n → ℝ) → ℂ}
    (hΦ_meas : AEStronglyMeasurable Φ volume) (hΦ_supp : HasCompactSupport Φ)
    (hΦ_bd : BddAbove (Set.range fun x ↦ ‖Φ x‖)) :
    ∃ C > (0 : ℝ), ∀ b : (Fin n → ℤ) → ℂ,
      contAtomicHardyEPow n p ∞ s (discreteToContExtension Φ b) ≤
        ENNReal.ofReal C * discreteAtomicHardyEPow n p q s b := by
  obtain ⟨C₁, hC₁, htop⟩ := exists_contAtomicHardyEPow_extension_top_le (n := n) hp₀ s
    hΦ_meas hΦ_supp hΦ_bd
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨C₁, hC₁, fun b ↦ ?_⟩
    by_cases hb : MemDiscreteAtomicHardy 0 p q s b
    · obtain rfl := eq_zero_of_memDiscreteAtomicHardy_dim_zero hp₀.le hb
      rw [show discreteToContExtension Φ (0 : (Fin 0 → ℤ) → ℂ) = 0 from
          funext (discreteToContExtension_zero Φ),
        contAtomicHardyEPow_zero hp₀, discreteAtomicHardyEPow_zero hp₀, mul_zero]
    · rw [eq_top_iff.mpr (not_lt.mp hb), ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC₁).ne']
      exact le_top
  · obtain ⟨C₂, hC₂, _, _, heqv⟩ :=
      discreteAtomicHardyEPow_equiv_of_admissible hn hp₀ hp₁ le_top
        (hpq.trans_le (le_top : q ≤ ∞)) hq hpq hs hs
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun b ↦ ?_⟩
    exact (htop b).trans ((mul_le_mul_of_nonneg_left (heqv b).1 bot_le).trans_eq
      (by rw [← mul_assoc, ENNReal.ofReal_mul hC₁.le]))

/-- Forward Hardy-space membership preservation `E_Φ : H^{p, q, s}_{at}(ℤ^n) →
H^{p, ∞, s}_{at}(ℝ^n)` for bounded, compactly supported, `AEStronglyMeasurable` kernels `Φ`. -/
theorem MemDiscreteAtomicHardy.extension {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q) {s : ℕ}
    (hs : discreteHardyOrder n p ≤ s) {Φ : (Fin n → ℝ) → ℂ}
    (hΦ_meas : AEStronglyMeasurable Φ volume) (hΦ_supp : HasCompactSupport Φ)
    (hΦ_bd : BddAbove (Set.range fun x ↦ ‖Φ x‖)) {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteAtomicHardy n p q s b) :
    MemContAtomicHardy n p ∞ s (discreteToContExtension Φ b) := by
  obtain ⟨_, _, hle⟩ := exists_contAtomicHardyEPow_extension_le (n := n) hp₀ hp₁ hq hpq hs
    hΦ_meas hΦ_supp hΦ_bd
  exact (hle b).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb)

/-- Tensor-product centered cardinal B-spline kernel of degree `m` on `ℝ^n`. -/
@[expose] noncomputable def tensorCardinalSpline (n m : ℕ) (x : Fin n → ℝ) : ℂ :=
  ∏ l : Fin n, (BSpline.cardinalBasis m (x l) : ℂ)

/-- Pointwise unfolding identity for `tensorCardinalSpline`. -/
theorem tensorCardinalSpline_def (n m : ℕ) (x : Fin n → ℝ) :
    tensorCardinalSpline n m x = ∏ l : Fin n, (BSpline.cardinalBasis m (x l) : ℂ) := rfl

/-- Piecewise-linear tent kernel `∏ l, max 0 (1 - |x l|)` on `ℝ^n`. -/
@[expose] noncomputable def tentKernel (n : ℕ) (x : Fin n → ℝ) : ℂ :=
  tensorCardinalSpline n 1 x

/-- Unfolding identity expressing `tentKernel n` as `tensorCardinalSpline n 1`. -/
theorem tentKernel_def (n : ℕ) (x : Fin n → ℝ) :
    tentKernel n x = tensorCardinalSpline n 1 x := rfl

/-- Closed-form product representation `∏ l, max 0 (1 - |x l|)` of the tent kernel. -/
theorem tentKernel_apply (n : ℕ) (x : Fin n → ℝ) :
    tentKernel n x = ∏ l : Fin n, ((max 0 (1 - |x l|) : ℝ) : ℂ) := by
  simp [tentKernel_def, tensorCardinalSpline_def, BSpline.cardinalBasis_one_apply]

/-- Global continuity of the tensor-product cardinal B-spline kernel `tensorCardinalSpline n m`
for degree `1 ≤ m`. -/
@[fun_prop] theorem continuous_tensorCardinalSpline (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Continuous (tensorCardinalSpline n m) := by
  unfold tensorCardinalSpline
  have _ : ∀ l : Fin n, Continuous fun x : Fin n → ℝ ↦ (BSpline.cardinalBasis m (x l) : ℂ) :=
    fun l ↦ Complex.continuous_ofReal.comp
      ((BSpline.continuous_cardinalBasis_of_one_le hm).comp (continuous_apply l))
  fun_prop

/-- Global continuity of the multivariate tent kernel `tentKernel n`. -/
@[fun_prop] theorem continuous_tentKernel (n : ℕ) : Continuous (tentKernel n) :=
  continuous_tensorCardinalSpline n le_rfl

/-- Almost-everywhere strong measurability of `tensorCardinalSpline n m` with respect to Lebesgue
measure. -/
@[fun_prop] theorem aestronglyMeasurable_tensorCardinalSpline (n m : ℕ) :
    AEStronglyMeasurable (tensorCardinalSpline n m) volume :=
  (Finset.measurable_prod Finset.univ fun l _ ↦
    Complex.continuous_ofReal.measurable.comp
      ((BSpline.measurable_cardinalBasis m).comp (continuous_apply l).measurable))
    |>.aestronglyMeasurable

/-- Compact support of the tensor-product cardinal B-spline kernel `tensorCardinalSpline n m`. -/
theorem hasCompactSupport_tensorCardinalSpline (n m : ℕ) :
    HasCompactSupport (tensorCardinalSpline n m) := by
  let R : ℝ := ((m : ℝ) + 1) / 2
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin n → ℝ) R)
    fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by dsimp [R]; positivity)]
  intro l; by_contra hgt; push Not at hgt
  refine hx (Finset.prod_eq_zero (Finset.mem_univ l) ?_)
  have hnot : x l ∉ Set.Ico (-R) R := fun h ↦ by
    rw [Real.norm_eq_abs] at hgt; exact absurd (abs_le.mpr ⟨h.1, h.2.le⟩) (not_le_of_gt hgt)
  simp [BSpline.cardinalBasis_eq_zero_of_not_mem_Ico m hnot]

/-- Compact support of the multivariate tent kernel `tentKernel n`. -/
theorem hasCompactSupport_tentKernel (n : ℕ) : HasCompactSupport (tentKernel n) :=
  hasCompactSupport_tensorCardinalSpline n 1

/-- Uniform pointwise norm bound `‖tensorCardinalSpline n m x‖ ≤ 1`. -/
theorem norm_tensorCardinalSpline_le_one (n m : ℕ) (x : Fin n → ℝ) :
    ‖tensorCardinalSpline n m x‖ ≤ 1 := by
  rw [tensorCardinalSpline_def, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    (g := fun _ ↦ (1 : ℝ)) fun l _ ↦ ?_).trans_eq (by simp)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (BSpline.cardinalBasis_nonneg m _)]
  exact BSpline.cardinalBasis_le_one m _

/-- Uniform boundedness of the norm range of `tensorCardinalSpline n m`. -/
theorem bddAbove_norm_tensorCardinalSpline (n m : ℕ) :
    BddAbove (Set.range fun x : Fin n → ℝ ↦ ‖tensorCardinalSpline n m x‖) :=
  ⟨1, fun _ ⟨x, hx⟩ ↦ hx ▸ norm_tensorCardinalSpline_le_one n m x⟩

/-- Forward `H^{p, q, s}_{at}(ℤ^n) → H^{p, ∞, s}_{at}(ℝ^n)` energy bound for
`discreteToContExtension (tensorCardinalSpline n m)`. -/
theorem exists_contAtomicHardyEPow_extension_cardinalSpline_le {p : ℝ} (hp₀ : 0 < p)
    (hp₁ : p ≤ 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q) {s : ℕ}
    (hs : discreteHardyOrder n p ≤ s) (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ b : (Fin n → ℤ) → ℂ,
      contAtomicHardyEPow n p ∞ s (discreteToContExtension (tensorCardinalSpline n m) b) ≤
        ENNReal.ofReal C * discreteAtomicHardyEPow n p q s b :=
  exists_contAtomicHardyEPow_extension_le hp₀ hp₁ hq hpq hs
    (aestronglyMeasurable_tensorCardinalSpline n m) (hasCompactSupport_tensorCardinalSpline n m)
    (bddAbove_norm_tensorCardinalSpline n m)

/-- Forward Hardy-space membership preservation for
`discreteToContExtension (tensorCardinalSpline n m)`. -/
theorem MemDiscreteAtomicHardy.extension_cardinalSpline {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q) {s : ℕ}
    (hs : discreteHardyOrder n p ≤ s) (m : ℕ) {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteAtomicHardy n p q s b) :
    MemContAtomicHardy n p ∞ s (discreteToContExtension (tensorCardinalSpline n m) b) :=
  hb.extension hp₀ hp₁ hq hpq hs (aestronglyMeasurable_tensorCardinalSpline n m)
    (hasCompactSupport_tensorCardinalSpline n m) (bddAbove_norm_tensorCardinalSpline n m)

/-- Forward `H^{p, q, s}_{at}(ℤ^n) → H^{p, ∞, s}_{at}(ℝ^n)` energy bound for
`discreteToContExtension (tentKernel n)`. -/
theorem exists_contAtomicHardyEPow_extension_tent_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q) {s : ℕ}
    (hs : discreteHardyOrder n p ≤ s) :
    ∃ C > (0 : ℝ), ∀ b : (Fin n → ℤ) → ℂ,
      contAtomicHardyEPow n p ∞ s (discreteToContExtension (tentKernel n) b) ≤
        ENNReal.ofReal C * discreteAtomicHardyEPow n p q s b :=
  exists_contAtomicHardyEPow_extension_cardinalSpline_le hp₀ hp₁ hq hpq hs 1

/-- Forward Hardy-space membership preservation for `discreteToContExtension (tentKernel n)`. -/
theorem MemDiscreteAtomicHardy.extension_tent {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hpq : ENNReal.ofReal p < q) {s : ℕ}
    (hs : discreteHardyOrder n p ≤ s) {b : (Fin n → ℤ) → ℂ}
    (hb : MemDiscreteAtomicHardy n p q s b) :
    MemContAtomicHardy n p ∞ s (discreteToContExtension (tentKernel n) b) :=
  hb.extension_cardinalSpline hp₀ hp₁ hq hpq hs 1

example : tentKernel 1 0 = 1 := by simp [tentKernel_apply]

end ForwardExtension

end PaperLib.BozaCarroDiscreteHardy

/-! ### 3. Piecewise-Constant Extension, Restriction, and `H^1` Equivalence -/

namespace PaperLib.DiscreteHardy

open MeasureTheory Metric
open scoped ENNReal NNReal Topology

/-- Piecewise-constant Boza–Carro extension of `f : (Fin N → ℤ) → ℝ` to
`EuclideanSpace ℝ (Fin N)` via componentwise floor `fun i => ⌊x i⌋`. -/
@[expose]
noncomputable def bozaCarroExtend {N : ℕ} (f : (Fin N → ℤ) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  f (fun i => ⌊x i⌋)

/-- Cell-average Boza–Carro restriction of `F : EuclideanSpace ℝ (Fin N) → ℝ` to
`(Fin N → ℤ) → ℝ`, integrating `F` over each half-open unit cube `∏ i, [k i, k i + 1)`. -/
@[expose]
noncomputable def bozaCarroRestrict {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (k : Fin N → ℤ) : ℝ :=
  ∫ x in {x : EuclideanSpace ℝ (Fin N) | ∀ i, x i ∈ Set.Ico (k i : ℝ) (k i + 1)}, F x

lemma bozaCarroExtend_apply {N : ℕ} (f : (Fin N → ℤ) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    bozaCarroExtend f x = f (fun i => ⌊x i⌋) :=
  rfl

/-! #### Unit lattice cells and shared helpers -/

private def unitCell {N : ℕ} (k : Fin N → ℤ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | ∀ i, x i ∈ Set.Ico (k i : ℝ) (k i + 1)}

private lemma mem_unitCell_iff {N : ℕ} {k : Fin N → ℤ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ unitCell k ↔ (fun i => ⌊x i⌋) = k := by
  simp only [unitCell, Set.mem_ofPred_eq, Set.mem_Ico, funext_iff, Int.floor_eq_iff]

private lemma unitCell_eq_preimage_pi {N : ℕ} (k : Fin N → ℤ) :
    (WithLp.toLp 2 : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N)) ⁻¹' unitCell k =
      Set.univ.pi fun i => Set.Ico (k i : ℝ) (k i + 1) := by
  ext x; simp [unitCell, Set.mem_pi]

private lemma measurableSet_unitCell {N : ℕ} (k : Fin N → ℤ) : MeasurableSet (unitCell k) := by
  rw [show unitCell k = ⋂ i : Fin N, {x : EuclideanSpace ℝ (Fin N) |
      x i ∈ Set.Ico (k i : ℝ) (k i + 1)} by ext x; simp [unitCell]]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (PiLp.continuous_apply 2 (fun _ => ℝ) i).measurable

private lemma volume_unitCell {N : ℕ} (k : Fin N → ℤ) : volume (unitCell k) = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Fin N)).measure_preimage
    (measurableSet_unitCell k).nullMeasurableSet, unitCell_eq_preimage_pi, volume_pi_pi]
  simp [Real.volume_Ico]

private lemma volume_real_unitCell {N : ℕ} (k : Fin N → ℤ) : volume.real (unitCell k) = 1 := by
  simp [Measure.real, volume_unitCell]

private lemma iUnion_unitCell (N : ℕ) : (⋃ k : Fin N → ℤ, unitCell k) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, mem_unitCell_iff, Set.mem_univ, iff_true]
  exact ⟨fun i => ⌊x i⌋, rfl⟩

private lemma pairwise_disjoint_unitCell (N : ℕ) :
    Pairwise (Function.onFun Disjoint (unitCell (N := N))) := fun _ _ hne =>
  Set.disjoint_left.2 fun _ hx₁ hx₂ =>
    hne ((mem_unitCell_iff.1 hx₁).symm.trans (mem_unitCell_iff.1 hx₂))

private lemma bozaCarroExtend_eqOn_unitCell {N : ℕ} (f : (Fin N → ℤ) → ℝ) (k : Fin N → ℤ) :
    Set.EqOn (bozaCarroExtend f) (fun _ => f k) (unitCell k) := fun _ hx => by
  rw [bozaCarroExtend_apply, mem_unitCell_iff.1 hx]

private lemma measurable_bozaCarroExtend {N : ℕ} (f : (Fin N → ℤ) → ℝ) :
    Measurable (bozaCarroExtend f) := by
  refine (measurable_of_countable f).comp (measurable_pi_iff.2 fun i => ?_)
  have hfl : Measurable (Int.floor : ℝ → ℤ) := measurable_to_countable fun (y : ℝ) => by
    rw [show (Int.floor : ℝ → ℤ) ⁻¹' {⌊y⌋} = Set.Ico (⌊y⌋ : ℝ) (⌊y⌋ + 1) by ext x; simp]
    exact measurableSet_Ico
  exact hfl.comp (PiLp.continuous_apply 2 (fun _ => ℝ) i).measurable

/-- `bozaCarroRestrict` is a left inverse to `bozaCarroExtend`. -/
theorem bozaCarroRestrict_bozaCarroExtend {N : ℕ} (f : (Fin N → ℤ) → ℝ) (k : Fin N → ℤ) :
    bozaCarroRestrict (bozaCarroExtend f) k = f k := by
  change ∫ x in unitCell k, bozaCarroExtend f x = f k
  rw [setIntegral_congr_fun (measurableSet_unitCell k) (bozaCarroExtend_eqOn_unitCell f k),
    setIntegral_const, volume_real_unitCell, one_smul]

private lemma one_div_toReal_sub_one_nonpos {q : ℝ≥0∞} (hq : 1 ≤ q) : (1 / q).toReal - 1 ≤ 0 := by
  rcases eq_or_ne q ∞ with rfl | hqtop
  · simp
  · have h1 : (1 : ℝ) ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop hq
    simpa [one_div, ENNReal.toReal_inv] using sub_nonpos.2 (inv_le_one_of_one_le₀ h1)

private lemma tsum_enorm_eq_ofReal_tsum_abs {lam : ℕ → ℝ} (hlam : Summable fun j => |lam j|) :
    ∑' j, ‖lam j‖ₑ = ENNReal.ofReal (∑' j, |lam j|) := by
  have hnn : Summable (fun j => |lam j|.toNNReal) := by
    simpa [Real.toNNReal_abs] using hlam.toNNReal
  simp_rw [show ∀ j, ‖lam j‖ₑ = ((|lam j|.toNNReal : ℝ≥0) : ℝ≥0∞) by
    intro j; rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ (abs_nonneg _)]]
  rw [← ENNReal.coe_tsum hnn, ← ENNReal.ofReal_coe_nnreal]
  exact congrArg ENNReal.ofReal
    (NNReal.coe_tsum.trans (tsum_congr fun j => Real.coe_toNNReal _ (abs_nonneg _)))

private lemma bozaCarroExtend_eq_sum_indicator {N : ℕ} {Q : DiscreteCube N}
    {a : (Fin N → ℤ) → ℝ} (hsupp : ∀ k, k ∉ Q.toFinset → a k = 0) :
    bozaCarroExtend a = fun x => ∑ k ∈ Q.toFinset, (unitCell k).indicator (fun _ => a k) x := by
  ext x; rw [bozaCarroExtend_apply]
  by_cases hk : (fun i => ⌊x i⌋) ∈ Q.toFinset
  · rw [Finset.sum_eq_single (fun i => ⌊x i⌋)
      (fun k _ hkne => Set.indicator_of_notMem (fun hx => hkne (mem_unitCell_iff.1 hx).symm) _)
      (fun hnot => absurd hk hnot), Set.indicator_of_mem (mem_unitCell_iff.2 rfl)]
  · rw [hsupp _ hk, Finset.sum_eq_zero]
    exact fun k hkQ => Set.indicator_of_notMem (fun hx => hk ((mem_unitCell_iff.1 hx) ▸ hkQ)) _

private lemma integral_abs_le_one_of_isBallHardyAtom {N : ℕ} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {A : EuclideanSpace ℝ (Fin N) → ℝ} (hA : IsBallHardyAtom volume q A) :
    ∫ x, |A x| ≤ 1 := by
  have heq : ∫ x, |A x| = (eLpNorm A 1 volume).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hA.integrable.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _)
        hA.integrable.abs.aestronglyMeasurable]
    exact congrArg ENNReal.toReal
      (lintegral_congr_ae (ae_of_all _ fun x => (Real.eNorm_eq_ofReal_abs (A x)).symm))
  rw [heq]; simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hA.eLpNorm_one_le hq)

private lemma abs_bozaCarroRestrict_le_integral {N : ℕ} (A : EuclideanSpace ℝ (Fin N) → ℝ)
    (k : Fin N → ℤ) : |bozaCarroRestrict A k| ≤ ∫ x in unitCell k, |A x| := by
  change |∫ x in unitCell k, A x| ≤ ∫ x in unitCell k, |A x|
  simpa only [Real.norm_eq_abs] using
    norm_integral_le_integral_norm (μ := volume.restrict (unitCell k)) A

private lemma mem_cube_of_mem_ball_unitCell {N : ℕ} {c x : EuclideanSpace ℝ (Fin N)} {r : ℝ}
    {m : ℕ} (hr_le : r ≤ m) (hxB : x ∈ Metric.ball c r) {k : Fin N → ℤ} (hxk : x ∈ unitCell k) :
    k ∈ (⟨fun i => ⌊c i⌋ - (m : ℤ), 2 * m + 2, by omega⟩ : DiscreteCube N).toFinset := by
  rw [DiscreteCube.mem_toFinset, DiscreteCube.mem_iff]; intro i
  have hfl : ⌊x i⌋ = k i := congrFun (mem_unitCell_iff.1 hxk) i
  have hxi : (k i : ℝ) ≤ x i := hfl ▸ Int.floor_le (x i)
  have hxi_lt : x i < (k i : ℝ) + 1 := by simpa [hfl] using Int.lt_floor_add_one (x i)
  have hdist : |x i - c i| < r := by
    rw [Metric.mem_ball, dist_eq_norm] at hxB
    exact (show |x i - c i| ≤ ‖x - c‖ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - c) i).trans_lt hxB
  have h1 : (⌊c i⌋ : ℤ) - m - 1 < k i := Int.cast_lt (R := ℝ).mp (by
    have := Int.floor_le (c i); push_cast; linarith [abs_lt.1 hdist])
  have h2 : k i < (⌊c i⌋ : ℤ) + 1 + m := Int.cast_lt (R := ℝ).mp (by
    have := Int.lt_floor_add_one (c i); push_cast; linarith [abs_lt.1 hdist])
  exact ⟨by change ⌊c i⌋ - (m : ℤ) ≤ k i; omega,
    by change k i < (⌊c i⌋ - (m : ℤ)) + ((2 * m + 2 : ℕ) : ℤ); omega⟩

private lemma finset_rpow_smul {ι : Type*} (s : Finset ι) {β p : ℝ} (hβ : 0 < β) (hp : 0 < p)
    (g : ι → ℝ) :
    (∑ k ∈ s, |(β • g) k| ^ p) ^ (1 / p) = β * (∑ k ∈ s, |g k| ^ p) ^ p⁻¹ := by
  have hsub : ∀ k, |(β • g) k| ^ p = β ^ p * |g k| ^ p := fun k => by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hβ, Real.mul_rpow hβ.le (abs_nonneg _)]
  simp_rw [hsub, ← Finset.mul_sum, one_div]
  rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ => by positivity),
    ← Real.rpow_mul hβ.le, mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-! #### Quantitative ball-measure estimates in `EuclideanSpace ℝ (Fin N)` -/

private lemma lower_bound_volume_ball_euclidean {N : ℕ} (hN : 0 < N)
    (c : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal ((2 * r / Real.sqrt N) ^ N) ≤ volume (Metric.ball c r) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hpre : Set.univ.pi (fun i : Fin N => Set.Ioo (c i - r / Real.sqrt N)
      (c i + r / Real.sqrt N)) ⊆ (WithLp.toLp 2) ⁻¹' Metric.ball c r := fun y hy => by
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, PiLp.norm_eq_of_L2]
    have hcomp : ∀ i : Fin N, ‖(WithLp.toLp 2 y - c).ofLp i‖ ^ 2 < (r / Real.sqrt N) ^ 2 :=
      fun i => by
      have hi := Set.mem_pi.1 hy i (Set.mem_univ i)
      have hd : |y i - c i| < r / Real.sqrt N := abs_lt.2 ⟨by linarith [hi.1], by linarith [hi.2]⟩
      simpa [Real.norm_eq_abs] using sq_lt_sq' (by linarith [abs_nonneg (y i - c i), hd]) hd
    have hsum_lt : ∑ i : Fin N, ‖(WithLp.toLp 2 y - c).ofLp i‖ ^ 2 < r ^ 2 :=
      (Finset.sum_lt_sum (fun i _ => (hcomp i).le) ⟨⟨0, hN⟩, Finset.mem_univ _, hcomp _⟩).trans_eq
        (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, div_pow,
              Real.sq_sqrt hN_pos.le]; field_simp [hN_pos.ne'])
    exact (Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsum_lt).trans_eq
      (Real.sqrt_sq hr.le)
  rw [← (PiLp.volume_preserving_toLp (Fin N)).measure_preimage
    measurableSet_ball.nullMeasurableSet]
  refine (le_of_eq ?_).trans (measure_mono hpre)
  rw [volume_pi_pi]
  simp_rw [show ∀ i : Fin N, volume (Set.Ioo (c i - r / Real.sqrt N) (c i + r / Real.sqrt N)) =
    ENNReal.ofReal (2 * r / Real.sqrt N) by intro i; rw [Real.volume_Ioo]; congr 1; ring,
    Finset.prod_const, Finset.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

private lemma upper_bound_volume_ball_euclidean {N : ℕ}
    (c : EuclideanSpace ℝ (Fin N)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball c r) ≤ ENNReal.ofReal ((2 * r) ^ N) := by
  have hpre : (WithLp.toLp 2) ⁻¹' Metric.ball c r ⊆
      Set.univ.pi (fun i : Fin N => Set.Icc (c i - r) (c i + r)) := fun y hy => by
    rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hy
    refine Set.mem_pi.2 fun i _ => ?_
    have hle : |y i - c i| ≤ r := (show |y i - c i| ≤ ‖WithLp.toLp 2 y - c‖ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 y - c) i).trans hy.le
    exact ⟨by linarith [(abs_le.1 hle).1], by linarith [(abs_le.1 hle).2]⟩
  rw [← (PiLp.volume_preserving_toLp (Fin N)).measure_preimage
    measurableSet_ball.nullMeasurableSet]
  refine (measure_mono hpre).trans_eq ?_
  rw [volume_pi_pi]
  simp_rw [show ∀ i : Fin N, volume (Set.Icc (c i - r) (c i + r)) = ENNReal.ofReal (2 * r) by
    intro i; rw [Real.volume_Icc]; congr 1; ring, Finset.prod_const, Finset.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

/-! #### Forward direction: discrete `(1, q, 0)`-atoms extend to continuous `(1, q)`-atoms -/

private noncomputable def fwdAtomConst (N : ℕ) : ℝ :=
  (2 * (Real.sqrt N / 2 + 1)) ^ N

private lemma fwdAtomConst_pos (N : ℕ) : 0 < fwdAtomConst N := by
  unfold fwdAtomConst; positivity

private lemma integrable_bozaCarroExtend_of_finite_support {N : ℕ} {Q : DiscreteCube N}
    {a : (Fin N → ℤ) → ℝ} (hsupp : ∀ k, k ∉ Q.toFinset → a k = 0) :
    Integrable (bozaCarroExtend a) volume := by
  rw [bozaCarroExtend_eq_sum_indicator hsupp]
  exact integrable_finsetSum Q.toFinset fun k _ =>
    (integrable_indicator_iff (measurableSet_unitCell k)).2
      (integrableOn_const (volume_unitCell k ▸ ENNReal.one_ne_top) eNorm_ne_top)

private lemma integral_bozaCarroExtend_of_finite_support {N : ℕ} {Q : DiscreteCube N}
    {a : (Fin N → ℤ) → ℝ} (hsupp : ∀ k, k ∉ Q.toFinset → a k = 0) :
    ∫ x, bozaCarroExtend a x = ∑ k ∈ Q.toFinset, a k := by
  rw [bozaCarroExtend_eq_sum_indicator hsupp, integral_finsetSum _ fun k _ =>
    (integrable_indicator_iff (measurableSet_unitCell k)).2
      (integrableOn_const (volume_unitCell k ▸ ENNReal.one_ne_top) eNorm_ne_top)]
  exact Finset.sum_congr rfl fun k _ => by
    rw [integral_indicator (measurableSet_unitCell k), setIntegral_const, volume_real_unitCell,
      one_smul]

private lemma eLpNorm_bozaCarroExtend_eq {N : ℕ} {Q : DiscreteCube N} {q : ℝ≥0∞}
    (hq1 : 1 ≤ q) {a : (Fin N → ℤ) → ℝ} (hsupp : ∀ k, k ∉ Q.toFinset → a k = 0) :
    eLpNorm (bozaCarroExtend a) q volume = eLpNorm a q Measure.count := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [eLpNorm_exponent_top (measurable_bozaCarroExtend a).aestronglyMeasurable,
      eLpNorm_exponent_top (measurable_of_countable a).aestronglyMeasurable]
    refine le_antisymm (eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x => ?_))
      (eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun k => ?_))
    · rw [bozaCarroExtend_apply]; by_contra hlt; push Not at hlt
      exact (by simp : Measure.count ({fun i => ⌊x i⌋} : Set (Fin N → ℤ)) ≠ 0)
        (measure_mono_null (Set.singleton_subset_iff.2 (not_le.2 hlt))
          (ae_le_eLpNormEssSup (f := a) (μ := Measure.count)))
    · by_contra hlt; push Not at hlt
      have hsub : unitCell k ⊆ {x | ¬‖bozaCarroExtend a x‖ₑ ≤
          eLpNormEssSup (bozaCarroExtend a) volume} := fun x hx => by
        change ¬‖bozaCarroExtend a x‖ₑ ≤ eLpNormEssSup (bozaCarroExtend a) volume
        rw [bozaCarroExtend_eqOn_unitCell a k hx]; exact not_le.2 hlt
      exact one_ne_zero (volume_unitCell k ▸
        measure_mono_null hsub (ae_le_eLpNormEssSup (f := bozaCarroExtend a) (μ := volume)))
  · rw [eLpNorm_count_eq_ofReal_finset hq0 hqtop hsupp]
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    rw [eLpNorm_eq_eLpNorm' hq0 hqtop (measurable_bozaCarroExtend a).aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm]
    have hint : ∫⁻ x, ‖bozaCarroExtend a x‖ₑ ^ q.toReal ∂volume =
        ENNReal.ofReal (∑ k ∈ Q.toFinset, |a k| ^ q.toReal) := by
      rw [← setLIntegral_univ, ← iUnion_unitCell N,
        lintegral_iUnion measurableSet_unitCell (pairwise_disjoint_unitCell N)]
      have hterm : ∀ k : Fin N → ℤ, ∫⁻ x in unitCell k, ‖bozaCarroExtend a x‖ₑ ^ q.toReal ∂volume =
          if k ∈ Q.toFinset then ENNReal.ofReal (|a k| ^ q.toReal) else 0 := fun k => by
        have hcongr : Set.EqOn (fun x => ‖bozaCarroExtend a x‖ₑ ^ q.toReal)
            (fun _ => ‖a k‖ₑ ^ q.toReal) (unitCell k) := fun x hx => by
          change ‖bozaCarroExtend a x‖ₑ ^ q.toReal = ‖a k‖ₑ ^ q.toReal
          rw [bozaCarroExtend_eqOn_unitCell a k hx]
        rw [setLIntegral_congr_fun (measurableSet_unitCell k) hcongr, setLIntegral_const,
          volume_unitCell, mul_one, Real.eNorm_eq_ofReal_abs,
          ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
        by_cases hk : k ∈ Q.toFinset
        · simp [hk]
        · rw [ite_eq_right_iff.2 (fun h => absurd h hk), hsupp k hk, abs_zero,
            ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hq_pos]
      simp_rw [hterm]
      rw [tsum_eq_sum (s := Q.toFinset) (fun k hk => by simp [hk]),
        Finset.sum_congr rfl fun k hk => ite_eq_left_iff.2 (fun h => absurd hk h),
        ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    rw [hint, ← ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (abs_nonneg _) _) (by positivity)]

private lemma isBallHardyAtom_bozaCarroExtend {N : ℕ} {q : ℝ≥0∞}
    (hq : 1 ≤ q) {Q : DiscreteCube N} {a : (Fin N → ℤ) → ℝ}
    (ha : IsDiscreteHardyAtomOn 1 q 0 Q a) :
    IsBallHardyAtom volume q
      ((fwdAtomConst N ^ ((1 / q).toReal - 1)) • bozaCarroExtend a) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hsum0 : ∑ k ∈ Q.toFinset, a k = 0 := by
      simpa [discretePolyEval_one] using
        ha.moment_eq_zero (by simp : (1 : MvPolynomial (Fin 0) ℝ) ∈ polyDegreeLE 0 0)
    have ha0 : a = 0 := by
      ext k; obtain ⟨k₀, hk₀⟩ := Q.nonempty
      rwa [show Q.toFinset =
        {k} by ext m; simp [Subsingleton.elim m k, Subsingleton.elim k k₀ ▸ hk₀],
        Finset.sum_singleton] at hsum0
    rw [show (fwdAtomConst 0 ^ ((1 / q).toReal - 1)) • bozaCarroExtend a = 0 by
      ext x; simp [bozaCarroExtend, ha0]]
    exact isBallHardyAtom_zero
  · set α : ℝ := fwdAtomConst N ^ ((1 / q).toReal - 1)
    have hα_pos : 0 < α := Real.rpow_pos_of_pos (fwdAtomConst_pos N) _
    have hsupp : ∀ k, k ∉ Q.toFinset → a k = 0 := fun k hk => ha.eq_zero_of_notMem hk
    refine ⟨(integrable_bozaCarroExtend_of_finite_support hsupp).smul α, ?_⟩
    set c : EuclideanSpace ℝ (Fin N) :=
      WithLp.toLp 2 fun i => (Q.corner i : ℝ) + (Q.side : ℝ) / 2
    set r : ℝ := (Real.sqrt N / 2 + 1) * Q.side
    have hside_pos : (0 : ℝ) < Q.side := Nat.cast_pos.2 Q.side_pos
    have hr_pos : 0 < r := by positivity
    refine ⟨c, r, hr_pos,
      (ENNReal.ofReal_pos.2 (by positivity)).trans_le
        (lower_bound_volume_ball_euclidean hN c hr_pos),
      (upper_bound_volume_ball_euclidean c hr_pos.le).trans_lt ENNReal.ofReal_lt_top, ?_, ?_, ?_⟩
    · intro x hx_ball; simp only [Pi.smul_apply, smul_eq_mul]
      suffices hnot : (fun i => ⌊x i⌋) ∉ Q.toFinset by
        rw [bozaCarroExtend_apply, hsupp _ hnot, mul_zero]
      intro hkQ; apply hx_ball
      rw [DiscreteCube.mem_toFinset, DiscreteCube.mem_iff] at hkQ
      rw [Metric.mem_ball, dist_eq_norm, PiLp.norm_eq_of_L2]
      have hcomp : ∀ i : Fin N, ‖(x - c).ofLp i‖ ≤ (Q.side : ℝ) / 2 := fun i => by
        have hlo : (Q.corner i : ℝ) ≤ x i := (Int.cast_le.2 (hkQ i).1).trans (Int.floor_le (x i))
        have hhi : x i < (Q.corner i : ℝ) + Q.side := (Int.lt_floor_add_one (x i)).trans_le
          (by exact_mod_cast (by have := (hkQ i).2; omega : ⌊x i⌋ + 1 ≤ Q.corner i + Q.side))
        simpa [c, Real.norm_eq_abs] using abs_le.2 ⟨by linarith, by linarith⟩
      calc √(∑ i : Fin N, ‖(x - c).ofLp i‖ ^ 2)
          ≤ √(∑ _i : Fin N, ((Q.side : ℝ) / 2) ^ 2) :=
            Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
              sq_le_sq' (by linarith [norm_nonneg ((x - c).ofLp i), hcomp i]) (hcomp i))
        _ = (Real.sqrt N / 2) * Q.side := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq (by positivity)]; ring
        _ < r := by dsimp [r]; linarith
    · change ∫ x, α • bozaCarroExtend a x = 0
      rw [integral_smul, integral_bozaCarroExtend_of_finite_support hsupp]
      have hsum0 : ∑ k ∈ Q.toFinset, a k = 0 := by
        simpa [discretePolyEval_one] using
          ha.moment_eq_zero (by simp : (1 : MvPolynomial (Fin N) ℝ) ∈ polyDegreeLE N 0)
      rw [hsum0, smul_zero]
    · have hsub_nonneg : 0 ≤ 1 - (1 / q).toReal := by linarith [one_div_toReal_sub_one_nonpos hq]
      have hball_le : volume (Metric.ball c r) ≤
          ENNReal.ofReal (fwdAtomConst N * (Q.card : ℝ)) :=
        (upper_bound_volume_ball_euclidean c hr_pos.le).trans_eq (congrArg ENNReal.ofReal (by
          rw [DiscreteCube.card_eq_side_pow, Nat.cast_pow, fwdAtomConst, ← mul_pow]
          congr 1; dsimp [r]; ring))
      have hcard_pos : (0 : ℝ) < Q.card := Nat.cast_pos.2 Q.card_pos
      calc eLpNorm (α • bozaCarroExtend a) q volume
          = ENNReal.ofReal α * eLpNorm a q Measure.count := by
            rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hα_pos,
              eLpNorm_bozaCarroExtend_eq hq hsupp]
        _ ≤ ENNReal.ofReal α * ENNReal.ofReal ((Q.card : ℝ) ^ (q.toReal⁻¹ - 1)) := by
            gcongr; simpa using ha.2.2.1
        _ = ENNReal.ofReal ((fwdAtomConst N * (Q.card : ℝ)) ^ ((1 / q).toReal - 1)) := by
            rw [← ENNReal.ofReal_mul hα_pos.le]; congr 1; simp only [α, one_div, ENNReal.toReal_inv]
            exact (Real.mul_rpow (fwdAtomConst_pos N).le hcard_pos.le).symm
        _ = (ENNReal.ofReal (fwdAtomConst N * (Q.card : ℝ))) ^ ((1 / q).toReal - 1) :=
            (ENNReal.ofReal_rpow_of_pos (mul_pos (fwdAtomConst_pos N) hcard_pos)).symm
        _ = ((ENNReal.ofReal (fwdAtomConst N * (Q.card : ℝ))) ^ (1 - (1 / q).toReal))⁻¹ := by
            rw [show (1 / q).toReal - 1 = -(1 - (1 / q).toReal) by ring, ENNReal.rpow_neg]
        _ ≤ (volume (Metric.ball c r) ^ (1 - (1 / q).toReal))⁻¹ :=
            ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow hball_le hsub_nonneg)
        _ = volume (Metric.ball c r) ^ ((1 / q).toReal - 1) := by rw [← ENNReal.rpow_neg, neg_sub]

private lemma isAtomicHardyDecomp_bozaCarroExtend {N : ℕ} {q : ℝ≥0∞} {f : (Fin N → ℤ) → ℝ}
    {lam : ℕ → ℝ} {a : ℕ → (Fin N → ℤ) → ℝ}
    (hdec : IsDiscreteAtomicDecomp 1 q 0 f lam a) :
    IsAtomicHardyDecomp volume q (bozaCarroExtend f)
      (fun j => lam j * (fwdAtomConst N ^ ((1 / q).toReal - 1))⁻¹)
      (fun j => (fwdAtomConst N ^ ((1 / q).toReal - 1)) • bozaCarroExtend (a j)) := by
  set α : ℝ := fwdAtomConst N ^ ((1 / q).toReal - 1)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (fwdAtomConst_pos N) _
  refine ⟨(hdec.summable_abs_lam.mul_right |α⁻¹|).congr fun j => (abs_mul _ _).symm,
    fun j => by
      obtain ⟨Q, hQ⟩ := hdec.2.1 j
      exact isBallHardyAtom_bozaCarroExtend hQ.admissible.2.2.1 hQ,
    ae_of_all _ fun x => ?_⟩
  rw [bozaCarroExtend_apply, (hdec.2.2.2 (fun i => ⌊x i⌋)).2]
  exact tsum_congr fun j => by
    simp only [Pi.smul_apply, smul_eq_mul, bozaCarroExtend_apply]
    rw [mul_assoc, inv_mul_cancel_left₀ hα_pos.ne']

/-- Quantitative continuous atomic Hardy bound for the Boza–Carro extension of a discrete
`(1, q, 0)`-atomic Hardy function. -/
theorem eAtomicHardyNorm_bozaCarroExtend_le (N : ℕ) (q : ℝ≥0∞) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : (Fin N → ℤ) → ℝ,
      eAtomicHardyNorm volume q (bozaCarroExtend f) ≤
        (C : ℝ≥0∞) * eDiscreteHardyPNorm 1 q 0 f := by
  set α : ℝ := fwdAtomConst N ^ ((1 / q).toReal - 1)
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (fwdAtomConst_pos N) _
  let C : ℝ≥0 := ⟨α⁻¹, (inv_pos.2 hα_pos).le⟩
  have hC_pos : (0 : ℝ≥0) < C := inv_pos.2 hα_pos
  refine ⟨C, hC_pos, fun f => ?_⟩
  have hC_ne0 : (C : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.2 hC_pos).ne'
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (.inl hC_ne0) (.inl ENNReal.coe_ne_top)]
  refine le_eDiscreteHardyPNorm fun lam a hdec => ?_
  rw [ENNReal.div_le_iff_le_mul (.inl hC_ne0) (.inl ENNReal.coe_ne_top), mul_comm]
  refine (isAtomicHardyDecomp_bozaCarroExtend hdec).eAtomicHardyNorm_le.trans_eq ?_
  change ∑' j, ‖lam j * α⁻¹‖ₑ = (C : ℝ≥0∞) * ENNReal.ofReal (∑' j, |lam j| ^ (1 : ℝ))
  have hpt : ∀ j, ‖lam j * α⁻¹‖ₑ = (C : ℝ≥0∞) * ‖lam j‖ₑ := fun j => by
    rw [eNorm_mul, mul_comm, Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 hα_pos)]
    exact congrArg (· * ‖lam j‖ₑ) (ENNReal.ofReal_coe_nnreal (p := C))
  simp_rw [hpt, ENNReal.tsum_mul_left, tsum_enorm_eq_ofReal_tsum_abs hdec.summable_abs_lam,
    Real.rpow_one]

/-- If `f : (Fin N → ℤ) → ℝ` lies in the discrete atomic Hardy space `MemDiscreteAtomicHardy 1 q 0`,
then its Boza–Carro extension `bozaCarroExtend f` lies in `MemAtomicHardy volume q`. -/
theorem memDiscreteAtomicHardy_extension {N : ℕ} {q : ℝ≥0∞} {f : (Fin N → ℤ) → ℝ}
    (hf : MemDiscreteAtomicHardy 1 q 0 f) :
    MemAtomicHardy volume q (bozaCarroExtend f) := by
  obtain ⟨lam, a, hdec⟩ := hf
  exact ⟨_, _, isAtomicHardyDecomp_bozaCarroExtend hdec⟩

/-! #### Backward direction: continuous `(1, q)`-atoms restrict to discrete `(1, q, 0)`-atoms -/

private noncomputable def bwdAtomConst (N : ℕ) : ℝ :=
  max ((4 : ℝ) ^ N) ((3 * Real.sqrt N) ^ N)

private lemma bwdAtomConst_pos (N : ℕ) : 0 < bwdAtomConst N := by
  unfold bwdAtomConst; positivity

private lemma isDiscreteHardyAtom_bozaCarroRestrict {N : ℕ} {q : ℝ≥0∞}
    (hadm : IsAdmissibleAtomParams N 1 q 0) {A : EuclideanSpace ℝ (Fin N) → ℝ}
    (hA : IsBallHardyAtom volume q A) :
    IsDiscreteHardyAtom 1 q 0 ((bwdAtomConst N ^ ((1 / q).toReal - 1)) • bozaCarroRestrict A) := by
  have hq : 1 ≤ q := hadm.2.2.1
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  set β : ℝ := bwdAtomConst N ^ ((1 / q).toReal - 1)
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos (bwdAtomConst_pos N) _
  have hsub_nonpos : (1 / q).toReal - 1 ≤ 0 := one_div_toReal_sub_one_nonpos hq
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [show β • bozaCarroRestrict A = 0 by
      ext k; change β * ∫ x in unitCell k, A x = 0
      rw [show unitCell k = Set.univ by ext x; simp [unitCell], setIntegral_univ,
        hA.integral_eq_zero, mul_zero]]
    exact isDiscreteHardyAtom_zero hadm
  · have hA_orig : IsBallHardyAtom volume q A := hA
    obtain ⟨hA_int, c, r, hr_pos, hB0, hBtop, hsupp_ball, hmean_zero, hnorm_le⟩ := hA
    set m : ℕ := if r < 1 then 1 else Nat.ceil r
    have hr_le_m : r ≤ m := by
      dsimp [m]; split_ifs with hr1
      · exact hr1.le.trans (by norm_num)
      · exact Nat.le_ceil r
    set Q : DiscreteCube N := ⟨fun i => ⌊c i⌋ - (m : ℤ), 2 * m + 2, by omega⟩
    have hrestr_supp : ∀ k ∉ Q.toFinset, bozaCarroRestrict A k = 0 := fun k hkQ => by
      change ∫ x in unitCell k, A x = 0
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx =>
        hsupp_ball x fun hxB => hkQ (mem_cube_of_mem_ball_unitCell hr_le_m hxB hx)
    refine ⟨Q, hadm, fun k hkQ => by simp [Pi.smul_apply, smul_eq_mul, hrestr_supp k hkQ], ?_, ?_⟩
    · have hcard_pos : (0 : ℝ) < Q.card := Nat.cast_pos.2 Q.card_pos
      have hL1_le_one : ∑ k ∈ Q.toFinset, |bozaCarroRestrict A k| ≤ 1 := by
        calc ∑ k ∈ Q.toFinset, |bozaCarroRestrict A k|
            ≤ ∑ k ∈ Q.toFinset, ∫ x in unitCell k, |A x| :=
              Finset.sum_le_sum fun k _ => abs_bozaCarroRestrict_le_integral A k
          _ = ∫ x in ⋃ k ∈ Q.toFinset, unitCell k, |A x| :=
              (integral_biUnion_finset _ (fun k _ => measurableSet_unitCell k)
                (fun k₁ _ k₂ _ hne => pairwise_disjoint_unitCell N hne)
                (fun k _ => hA_int.abs.integrableOn)).symm
          _ ≤ ∫ x, |A x| := setIntegral_le_integral hA_int.abs (ae_of_all _ fun _ => abs_nonneg _)
          _ ≤ 1 := integral_abs_le_one_of_isBallHardyAtom hq hA_orig
      by_cases hr1 : r < 1
      · have hm1 : m = 1 := ite_eq_left_iff.2 fun h => absurd hr1 h
        have hβ_le : β ≤ (Q.card : ℝ) ^ ((1 / q).toReal - 1) := by
          rw [show (Q.card : ℝ) = (4 : ℝ) ^ N by
            rw [DiscreteCube.card_eq_side_pow, show Q.side = 4 by dsimp [Q]; omega]; norm_num]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) (le_max_left _ _) hsub_nonpos
        rcases eq_or_ne q ∞ with rfl | hqtop
        · rw [eLpNorm_top_count_le_iff (Q :=
          Q) (fun k hk => by simp [hrestr_supp k hk]) (by positivity)]
          intro k hkQ; simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hβ_pos]
          exact (mul_le_of_le_one_right hβ_pos.le ((Finset.single_le_sum
            (fun j _ => abs_nonneg (bozaCarroRestrict A j)) hkQ).trans hL1_le_one)).trans
            (by simpa using hβ_le)
        · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
          have h1_le_q : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hqtop hq
          rw [eLpNorm_count_eq_ofReal_finset (Q := Q) hq0 hqtop
            (fun k hk => by simp [hrestr_supp k hk])]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsum_le : ∑ k ∈ Q.toFinset, |bozaCarroRestrict A k| ^ q.toReal ≤ 1 := by
            calc ∑ k ∈ Q.toFinset, |bozaCarroRestrict A k| ^ q.toReal
                ≤ ∑ k ∈ Q.toFinset, |bozaCarroRestrict A k| :=
                  Finset.sum_le_sum fun k hk => Real.rpow_le_self_of_le_one (abs_nonneg _)
                    ((Finset.single_le_sum (fun j _ => abs_nonneg _) hk).trans hL1_le_one) h1_le_q
              _ ≤ 1 := hL1_le_one
          rw [finset_rpow_smul Q.toFinset hβ_pos hq_pos]
          exact (mul_le_of_le_one_right hβ_pos.le ((Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ => by positivity) hsum_le (by positivity)).trans_eq
            (Real.one_rpow _))).trans (by simpa [one_div] using hβ_le)
      · have hm_ceil : m = Nat.ceil r := ite_eq_right_iff.2 fun h => absurd h hr1
        have hside_le : (Q.side : ℝ) ≤ 6 * r := by
          have hm_lt : (m : ℝ) < r + 1 := by rw [hm_ceil]; exact Nat.ceil_lt_add_one (by linarith)
          dsimp [Q]; push_cast; linarith
        have hball_lb : (2 * r / Real.sqrt N) ^ N ≤ volume.real (Metric.ball c r) := by
          have hto := ENNReal.toReal_mono hBtop.ne (lower_bound_volume_ball_euclidean hN c hr_pos)
          rwa [ENNReal.toReal_ofReal (by positivity)] at hto
        have hvol_real_pos : 0 < volume.real (Metric.ball c r) :=
          ENNReal.toReal_pos hB0.ne' hBtop.ne
        have hQcard_bwd : (Q.card : ℝ) ≤ bwdAtomConst N * volume.real (Metric.ball c r) := by
          have hQcard_le : (Q.card : ℝ) ≤
              (3 * Real.sqrt N) ^ N * volume.real (Metric.ball c r) := by
            rw [DiscreteCube.card_eq_side_pow, Nat.cast_pow]
            calc (Q.side : ℝ) ^ N ≤ (6 * r) ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hside_le N
              _ = (3 * Real.sqrt N) ^ N * (2 * r / Real.sqrt N) ^ N := by
                  rw [← mul_pow]; congr 1
                  have hsq : Real.sqrt N ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hN)).ne'
                  field_simp [hsq]; ring
              _ ≤ (3 * Real.sqrt N) ^ N * volume.real (Metric.ball c r) :=
                  mul_le_mul_of_nonneg_left hball_lb (by positivity)
          exact hQcard_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hvol_real_pos.le)
        rcases eq_or_ne q ∞ with rfl | hqtop
        · rw [eLpNorm_top_count_le_iff (Q :=
          Q) (fun k hk => by simp [hrestr_supp k hk]) (by positivity)]
          intro k _; simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hβ_pos]
          have hA_ae : ∀ᵐ x ∂volume, |A x| ≤ (volume.real (Metric.ball c r))⁻¹ := by
            rw [eLpNorm_exponent_top hA_int.aestronglyMeasurable] at hnorm_le
            filter_upwards [ae_le_eLpNormEssSup (f := A) (μ := volume)] with x hx
            have hx2 := hx.trans hnorm_le
            rw [show (1 / (∞ : ℝ≥0∞)).toReal - 1 = -1 by simp, ENNReal.rpow_neg_one,
              Real.eNorm_eq_ofReal_abs, show (volume (Metric.ball c r))⁻¹ =
                ENNReal.ofReal ((volume.real (Metric.ball c r))⁻¹) by
                rw [← ENNReal.ofReal_toReal hBtop.ne, ENNReal.ofReal_inv_of_pos hvol_real_pos]; rfl]
              at hx2
            exact (ENNReal.ofReal_le_ofReal_iff (inv_nonneg.2 hvol_real_pos.le)).1 hx2
          have hk_le : |bozaCarroRestrict A k| ≤ (volume.real (Metric.ball c r))⁻¹ :=
            (abs_bozaCarroRestrict_le_integral A k).trans
              ((setIntegral_mono_ae_restrict hA_int.abs.integrableOn
                (integrableOn_const (volume_unitCell k ▸ ENNReal.one_ne_top) eNorm_ne_top)
                (ae_restrict_of_ae hA_ae)).trans_eq
                (by rw [setIntegral_const, volume_real_unitCell, one_smul]))
          rw [show β = (bwdAtomConst N)⁻¹ by simp [β, Real.rpow_neg_one]]
          exact ((mul_le_mul_of_nonneg_left hk_le (inv_nonneg.2 (bwdAtomConst_pos N).le)).trans_eq
            (by ring)).trans ((inv_anti₀ hcard_pos hQcard_bwd).trans_eq
              (by simp [Real.rpow_neg_one]))
        · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
          rw [eLpNorm_count_eq_ofReal_finset (Q := Q) hq0 hqtop
            (fun k hk => by simp [hrestr_supp k hk])]
          have hcell_bound : ∀ k ∈ Q.toFinset, ‖bozaCarroRestrict A k‖ₑ ^ q.toReal ≤
              ∫⁻ x in unitCell k, ‖A x‖ₑ ^ q.toReal ∂volume := fun k _ => by
            have h1 : ‖bozaCarroRestrict A k‖ₑ ≤ eLpNorm A 1 (volume.restrict (unitCell k)) := by
              rw [eLpNorm_one_eq_lintegral_eNorm hA_int.aestronglyMeasurable.restrict]
              exact eNorm_integral_le_lintegral_eNorm _
            have h2 : eLpNorm A 1 (volume.restrict (unitCell k)) ≤
                eLpNorm A q (volume.restrict (unitCell k)) := by
              simpa [Measure.restrict_apply_univ, volume_unitCell] using
                eLpNorm_le_eLpNorm_mul_rpow_measure_univ (f := A)
                  (μ := volume.restrict (unitCell k)) hq hA_int.aestronglyMeasurable.restrict
            have h3 := ENNReal.rpow_le_rpow (h1.trans h2) hq_pos.le
            rwa [eLpNorm_eq_eLpNorm' hq0 hqtop hA_int.aestronglyMeasurable.restrict,
              eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne',
              ENNReal.rpow_one] at h3
          have hsum_enorm :
              ENNReal.ofReal (∑ k ∈ Q.toFinset, |bozaCarroRestrict A k| ^ q.toReal) ≤
                (volume (Metric.ball c r)) ^ (1 - q.toReal) := by
            calc ENNReal.ofReal (∑ k ∈ Q.toFinset, |bozaCarroRestrict A k| ^ q.toReal)
                = ∑ k ∈ Q.toFinset, ‖bozaCarroRestrict A k‖ₑ ^ q.toReal := by
                  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
                  exact Finset.sum_congr rfl fun k _ => by
                    rw [Real.eNorm_eq_ofReal_abs,
                      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
              _ ≤ ∑ k ∈ Q.toFinset, ∫⁻ x in unitCell k, ‖A x‖ₑ ^ q.toReal ∂volume :=
                  Finset.sum_le_sum hcell_bound
              _ = ∫⁻ x in ⋃ k ∈ Q.toFinset, unitCell k, ‖A x‖ₑ ^ q.toReal ∂volume :=
                  (lintegral_biUnion_finset
                    (fun k₁ _ k₂ _ hne => pairwise_disjoint_unitCell N hne)
                    (fun k _ => measurableSet_unitCell k) _).symm
              _ ≤ ∫⁻ x, ‖A x‖ₑ ^ q.toReal ∂volume := setLIntegral_le_lintegral _ _
              _ = (eLpNorm A q volume) ^ q.toReal := by
                  rw [eLpNorm_eq_eLpNorm' hq0 hqtop hA_int.aestronglyMeasurable,
                    eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_mul,
                    one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
              _ ≤ (volume (Metric.ball c r) ^ ((1 / q).toReal - 1)) ^ q.toReal :=
                  ENNReal.rpow_le_rpow hnorm_le hq_pos.le
              _ = (volume (Metric.ball c r)) ^ (1 - q.toReal) := by
                  rw [← ENNReal.rpow_mul]; congr 1
                  simp only [one_div, ENNReal.toReal_inv]; field_simp [hq_pos.ne']
          have hnorm_le_ball :
              (∑ k ∈ Q.toFinset, |bozaCarroRestrict A k| ^ q.toReal) ^ q.toReal⁻¹ ≤
                (volume.real (Metric.ball c r)) ^ (q.toReal⁻¹ - 1) := by
            have hrpow := ENNReal.rpow_le_rpow hsum_enorm (inv_nonneg.2 hq_pos.le)
            rw [ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
              (inv_nonneg.2 hq_pos.le), ← ENNReal.rpow_mul, ← ENNReal.ofReal_toReal hBtop.ne]
              at hrpow
            change ENNReal.ofReal _ ≤ ENNReal.ofReal (volume.real (Metric.ball c r)) ^
              ((1 - q.toReal) * q.toReal⁻¹) at hrpow
            rw [ENNReal.ofReal_rpow_of_pos (p := (1 - q.toReal) * q.toReal⁻¹) hvol_real_pos]
              at hrpow
            exact ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hrpow).trans_eq
              (by congr 1; field_simp [hq_pos.ne'])
          refine ENNReal.ofReal_le_ofReal ?_
          rw [finset_rpow_smul Q.toFinset hβ_pos hq_pos]
          refine ((mul_le_mul_of_nonneg_left hnorm_le_ball hβ_pos.le).trans_eq (by
            simp only [β, one_div, ENNReal.toReal_inv]
            exact (Real.mul_rpow (bwdAtomConst_pos N).le hvol_real_pos.le).symm)).trans
            ((Real.rpow_le_rpow_of_nonpos hcard_pos hQcard_bwd
              (by simpa [one_div] using hsub_nonpos)).trans_eq (by simp))
    · intro P hP
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.1
        (Nat.eq_zero_of_le_zero (mem_polyDegreeLE_iff.1 hP))]
      simp only [discretePolyEval_apply, MvPolynomial.eval_C, Pi.smul_apply, smul_eq_mul]
      rw [show ∑ k ∈ Q.toFinset, (β * bozaCarroRestrict A k) * (P.coeff 0) =
          (β * (P.coeff 0)) * ∑ k ∈ Q.toFinset, bozaCarroRestrict A k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
      suffices hsum0 : ∑ k ∈ Q.toFinset, bozaCarroRestrict A k = 0 by rw [hsum0, mul_zero]
      have hball_sub : Metric.ball c r ⊆ ⋃ k ∈ Q.toFinset, unitCell k := fun x hxB =>
        Set.mem_iUnion₂.2 ⟨fun i => ⌊x i⌋,
          mem_cube_of_mem_ball_unitCell hr_le_m hxB (mem_unitCell_iff.2 rfl),
          mem_unitCell_iff.2 rfl⟩
      exact (integral_biUnion_finset _ (fun k _ => measurableSet_unitCell k)
        (fun k₁ _ k₂ _ hne => pairwise_disjoint_unitCell N hne)
        (fun k _ => hA_int.integrableOn)).symm.trans
        ((setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
          hsupp_ball x fun hxB => hx (hball_sub hxB)).trans hmean_zero)

private lemma isDiscreteAtomicDecomp_bozaCarroRestrict {N : ℕ} {q : ℝ≥0∞}
    (hadm : IsAdmissibleAtomParams N 1 q 0) {f : (Fin N → ℤ) → ℝ}
    {lam : ℕ → ℝ} {A : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hdec : IsAtomicHardyDecomp volume q (bozaCarroExtend f) lam A) :
    IsDiscreteAtomicDecomp 1 q 0 f
      (fun j => lam j * (bwdAtomConst N ^ ((1 / q).toReal - 1))⁻¹)
      (fun j => (bwdAtomConst N ^ ((1 / q).toReal - 1)) • bozaCarroRestrict (A j)) := by
  set β : ℝ := bwdAtomConst N ^ ((1 / q).toReal - 1)
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos (bwdAtomConst_pos N) _
  have hq : 1 ≤ q := hadm.2.2.1
  have hlam : Summable fun j => |lam j| := hdec.1
  refine ⟨hadm, fun j => isDiscreteHardyAtom_bozaCarroRestrict hadm (hdec.2.1 j),
    by simpa [Real.rpow_one, abs_mul] using hlam.mul_right |β⁻¹|, fun k => ?_⟩
  have hpt_le : ∀ j, |bozaCarroRestrict (A j) k| ≤ 1 := fun j =>
    (abs_bozaCarroRestrict_le_integral (A j) k).trans
      ((setIntegral_le_integral (hdec.2.1 j).integrable.abs
        (ae_of_all _ fun _ => abs_nonneg _)).trans
        (integral_abs_le_one_of_isBallHardyAtom hq (hdec.2.1 j)))
  have hsumm : Summable fun j => (lam j * β⁻¹) * (β * bozaCarroRestrict (A j) k) := by
    rw [show (fun j => (lam j * β⁻¹) * (β * bozaCarroRestrict (A j) k)) =
        fun j => lam j * bozaCarroRestrict (A j) k by
      ext j; rw [mul_assoc, inv_mul_cancel_left₀ hβ_pos.ne']]
    exact Summable.of_norm_bounded (g := fun j => |lam j|) hlam fun j => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hpt_le j)
  refine ⟨hsumm, ?_⟩
  have hfk : f k = ∫ x in unitCell k, ∑' j, lam j • A j x := by
    rw [← bozaCarroRestrict_bozaCarroExtend f k]
    exact setIntegral_congr_ae (measurableSet_unitCell k)
      (Filter.Eventually.mono hdec.2.2 fun _ hx _ => hx)
  have htsum_int : ∫ x in unitCell k, ∑' j, lam j • A j x =
      ∑' j, ∫ x in unitCell k, lam j • A j x := by
    refine integral_tsum
      (fun j => ((hdec.2.1 j).integrable.smul (lam j)).aestronglyMeasurable.restrict) ?_
    have hbound : ∑' j, ∫⁻ x in unitCell k, ‖lam j • A j x‖ₑ ∂volume ≤ ∑' j, ‖lam j‖ₑ :=
      tsum_le_tsum fun j => (setLIntegral_le_lintegral _ _).trans (by
        simp_rw [smul_eq_mul, eNorm_mul]
        rw [lintegral_const_mul' _ _ eNorm_ne_top,
          ← eLpNorm_one_eq_lintegral_eNorm (hdec.2.1 j).integrable.aestronglyMeasurable]
        exact (mul_le_mul_of_nonneg_left ((hdec.2.1 j).eLpNorm_one_le hq) bot_le).trans_eq
          (mul_one _))
    exact (hbound.trans_lt (tsum_enorm_eq_ofReal_tsum_abs hlam ▸ ENNReal.ofReal_lt_top)).ne
  rw [hfk, htsum_int]
  exact tsum_congr fun j => by
    change ∫ x in unitCell k, lam j • A j x = (lam j * β⁻¹) * (β * bozaCarroRestrict (A j) k)
    rw [integral_smul, smul_eq_mul, mul_assoc, inv_mul_cancel_left₀ hβ_pos.ne']; rfl

/-- Quantitative discrete atomic Hardy bound in terms of the continuous atomic Hardy norm of the
Boza–Carro extension (`IsAdmissibleAtomParams N 1 q 0`). -/
theorem eDiscreteHardyPNorm_le_eAtomicHardyNorm_bozaCarroExtend {N : ℕ} {q : ℝ≥0∞}
    (hadm : IsAdmissibleAtomParams N 1 q 0) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ f : (Fin N → ℤ) → ℝ,
      eDiscreteHardyPNorm 1 q 0 f ≤
        (C : ℝ≥0∞) * eAtomicHardyNorm volume q (bozaCarroExtend f) := by
  set β : ℝ := bwdAtomConst N ^ ((1 / q).toReal - 1)
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos (bwdAtomConst_pos N) _
  let C : ℝ≥0 := ⟨β⁻¹, (inv_pos.2 hβ_pos).le⟩
  have hC_pos : (0 : ℝ≥0) < C := inv_pos.2 hβ_pos
  refine ⟨C, hC_pos, fun f => ?_⟩
  have hC_ne0 : (C : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.2 hC_pos).ne'
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (.inl hC_ne0) (.inl ENNReal.coe_ne_top),
    eAtomicHardyNorm_def]
  refine le_sInf fun S ⟨lam, A, hdec, hS⟩ => hS ▸ ?_
  rw [ENNReal.div_le_iff_le_mul (.inl hC_ne0) (.inl ENNReal.coe_ne_top), mul_comm]
  refine (eDiscreteHardyPNorm_le_of_decomp
    (isDiscreteAtomicDecomp_bozaCarroRestrict hadm hdec)).trans_eq ?_
  change ENNReal.ofReal (∑' j, |lam j * β⁻¹| ^ (1 : ℝ)) = (C : ℝ≥0∞) * ∑' j, ‖lam j‖ₑ
  have hC_real : (C : ℝ) = β⁻¹ := rfl
  simp_rw [Real.rpow_one, abs_mul, abs_of_pos (inv_pos.2 hβ_pos), mul_comm _ β⁻¹, tsum_mul_left]
  rw [ENNReal.ofReal_mul (inv_pos.2 hβ_pos).le, ← hC_real, ENNReal.ofReal_coe_nnreal]
  exact congrArg ((C : ℝ≥0∞) * ·) (tsum_enorm_eq_ofReal_tsum_abs hdec.1).symm

/-- Boza–Carro atomic characterization: `f : (Fin N → ℤ) → ℝ` lies in `MemDiscreteAtomicHardy 1 q 0`
if and only if its piecewise-constant extension `bozaCarroExtend f` lies in
`MemAtomicHardy volume q`. -/
theorem memDiscreteAtomicHardy_iff_memAtomicHardy_extension {N : ℕ} {q : ℝ≥0∞}
    (hadm : IsAdmissibleAtomParams N 1 q 0) (f : (Fin N → ℤ) → ℝ) :
    MemDiscreteAtomicHardy 1 q 0 f ↔ MemAtomicHardy volume q (bozaCarroExtend f) :=
  ⟨memDiscreteAtomicHardy_extension,
    fun ⟨_, _, hdec⟩ => ⟨_, _, isDiscreteAtomicDecomp_bozaCarroRestrict hadm hdec⟩⟩

/-! #### Unifying bridges: unit-cube indicator specialization -/

/-- `bozaCarroExtend` is the unit-cube indicator specialization (`Φ = 𝟏_{[0, 1)^N}`) of
`BozaCarroDiscreteHardy.discreteToContExtension`. -/
theorem bozaCarroExtend_eq_discreteToContExtension {N : ℕ} (f : (Fin N → ℤ) → ℝ)
    (x : Fin N → ℝ) :
    (bozaCarroExtend f (WithLp.toLp 2 x) : ℂ) =
      BozaCarroDiscreteHardy.discreteToContExtension
        ((BozaCarroDiscreteHardy.contCube (0 : Fin N → ℝ) 1).indicator (fun _ ↦ (1 : ℂ)))
        (fun k ↦ (f k : ℂ)) x := by
  rw [BozaCarroDiscreteHardy.discreteToContExtension_def]
  have hmem : ∀ j : Fin N → ℤ,
      (x - fun l ↦ (j l : ℝ)) ∈ BozaCarroDiscreteHardy.contCube (0 : Fin N → ℝ) 1 ↔
        j = fun l ↦ ⌊x l⌋ := fun j ↦ by
    simp only [BozaCarroDiscreteHardy.mem_contCube, Pi.sub_apply, Pi.zero_apply, zero_add,
      sub_nonneg, sub_lt_iff_lt_add', funext_iff]
    exact forall_congr' fun l ↦ by rw [eq_comm, Int.floor_eq_iff]
  rw [tsum_eq_single (fun l ↦ ⌊x l⌋) fun j hj ↦ by
    rw [Set.indicator_of_notMem ((hmem j).not.mpr hj), mul_zero],
    Set.indicator_of_mem ((hmem _).mpr rfl), mul_one, bozaCarroExtend_apply]

/-- `bozaCarroRestrict` is the unit-cube indicator specialization (`χ = 𝟏_{[0, 1)^N}`) of
`BozaCarroDiscreteHardy.contToDiscreteRestriction`. -/
theorem bozaCarroRestrict_eq_contToDiscreteRestriction {N : ℕ}
    (F : EuclideanSpace ℝ (Fin N) → ℝ) (k : Fin N → ℤ) :
    (bozaCarroRestrict F k : ℂ) =
      BozaCarroDiscreteHardy.contToDiscreteRestriction
        ((BozaCarroDiscreteHardy.contCube (0 : Fin N → ℝ) 1).indicator (fun _ ↦ (1 : ℂ)))
        (fun x ↦ (F (WithLp.toLp 2 x) : ℂ)) k := by
  rw [BozaCarroDiscreteHardy.contToDiscreteRestriction_def]
  let S : Set (Fin N → ℝ) :=
    (WithLp.toLp 2 : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N)) ⁻¹' unitCell k
  have hpre : (fun x : Fin N → ℝ ↦ x - fun l ↦ (k l : ℝ)) ⁻¹'
      BozaCarroDiscreteHardy.contCube (0 : Fin N → ℝ) 1 = S := by
    rw [BozaCarroDiscreteHardy.preimage_sub_contCube, zero_add, BozaCarroDiscreteHardy.contCube_def]
    exact (unitCell_eq_preimage_pi k).symm
  have hfun : (fun x : Fin N → ℝ ↦ (F (WithLp.toLp 2 x) : ℂ) *
      (BozaCarroDiscreteHardy.contCube (0 : Fin N → ℝ) 1).indicator (fun _ ↦ (1 : ℂ))
        (x - fun l ↦ (k l : ℝ))) = S.indicator (fun x ↦ (F (WithLp.toLp 2 x) : ℂ)) := by
    ext x; by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx,
        Set.indicator_of_mem (Set.mem_preimage.1 ((Set.ext_iff.1 hpre x).2 hx)), mul_one]
    · rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (fun h => hx ((Set.ext_iff.1 hpre x).1 (Set.mem_preimage.2 h))),
        mul_zero]
  rw [hfun, integral_indicator (hpre ▸ ((BozaCarroDiscreteHardy.measurableSet_contCube 0 1).preimage
    (measurable_id.sub_const _)))]
  have hint_real : (∫ x in S, (F (WithLp.toLp 2 x) : ℂ)) =
      ((∫ x in S, F (WithLp.toLp 2 x) : ℝ) : ℂ) := integral_ofReal
  rw [hint_real]
  exact congrArg Complex.ofReal ((PiLp.volume_preserving_toLp (Fin N)).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin N → ℝ)).measurableEmbedding F (unitCell k)).symm

end PaperLib.DiscreteHardy
