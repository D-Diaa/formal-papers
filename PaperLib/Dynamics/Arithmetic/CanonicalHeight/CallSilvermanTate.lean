/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.PeriodicPts.PreperiodicSet
public import PaperLib.NumberTheory.FaltingsMordell.CallSilverman
public import Mathlib.NumberTheory.Height.NumberField

/-!
# Call--Silverman Canonical Dynamical Heights: Cauchy Tails, Linearity, and Unicritical Maps

This module complements `PaperLib.NumberTheory.FaltingsMordell.CallSilverman` and
`PaperLib.Dynamics.PeriodicPts.PreperiodicSet` by developing finite-horizon Cauchy tail
estimates for Tate's normalized sequence `n ↦ h (φ^[n] x) / d ^ n`, algebraic and functorial
properties of `Height.dynamicalHeight`, Northcott/Morton--Silverman finiteness and cardinality
bounds on `Dynamics.singlePreperiodicSet`, specialization to unicritical polynomials
`z ↦ z ^ d + c` over number fields and `ℚ`, and non-vacuity, sharpness, and `d = 1`
counterexample results under standard Lean axioms.

## Main results

* `PaperLib.Height.abs_div_pow_succ_sub_div_pow_le`,
  `PaperLib.Height.abs_div_pow_sub_div_pow_le`, and `PaperLib.Height.cauchySeq_div_pow`:
  Explicit finite-horizon Cauchy tail estimate and Cauchy convergence of Tate's normalized
  sequence.
* `PaperLib.Height.dynamicalHeight_zero`, `PaperLib.Height.dynamicalHeight_const`,
  `PaperLib.Height.dynamicalHeight_id`, `PaperLib.Height.dynamicalHeight_semiconj`,
  `PaperLib.Height.dynamicalHeight_mono`, `PaperLib.Height.dynamicalHeight_eq_of_abs_sub_le`,
  `PaperLib.Height.dynamicalHeight_const_mul`, `PaperLib.Height.dynamicalHeight_neg`,
  `PaperLib.Height.dynamicalHeight_add`, and `PaperLib.Height.dynamicalHeight_sub`: Vanishing,
  functoriality, monotonicity, `O(1)`-invariance, and linearity of `Height.dynamicalHeight`.
* `PaperLib.Height.finite_dynamicalHeight_le`,
  `PaperLib.Height.singlePreperiodicSet_eq_zeroLocus_dynamicalHeight`,
  `PaperLib.Height.singlePreperiodicSet_subset_sublevel_dynamicalHeight`,
  `PaperLib.Height.mortonSilverman_preperiodicFinite`, and
  `PaperLib.Height.mortonSilverman_preperiodic_ncard_le`: Sublevel finiteness, preperiodic
  zero-locus characterization, and effective Morton--Silverman cardinality bound.
* `PaperLib.Height.abs_logHeight₁_pow_add_sub_le`,
  `PaperLib.Height.unicritical_dynamicalHeight_apply_map`,
  `PaperLib.Height.unicritical_dynamicalHeight_sub_le`,
  `PaperLib.Height.unicritical_mem_singlePreperiodicSet_iff`,
  `PaperLib.Height.unicritical_preperiodicFinite`,
  `PaperLib.Height.unicritical_preperiodic_ncard_le`, and `rat_*` specializations:
  Quasi-scaling bounds and Morton--Silverman consequences for unicritical polynomials
  `z ↦ z ^ d + c` over number fields and `ℚ`.
* `PaperLib.Height.quadNegOne_*`, `PaperLib.Height.dynamicalHeight_sharpness_family`, and
  `PaperLib.Height.degOne_*`: Arithmetic dynamics benchmarks for `z ↦ z ^ 2 - 1` over `ℚ`,
  parametric sharpness of the proximity bound, and `d = 1` counterexamples.

## References

* G. S. Call and J. H. Silverman, *Canonical heights on varieties with morphisms*,
  Compositio Math. **89** (1993), no. 2, 163–205.
* P. Morton and J. H. Silverman, *Rational periodic points of rational functions*,
  Int. Math. Res. Notices **1994**, no. 2, 97–110.
* J. H. Silverman, *The Arithmetic of Dynamical Systems*, Graduate Texts in Mathematics **241**,
  Springer, New York, 2007, Chapter 3.
* [D. G. Northcott, *An inequality in the theory of arithmetic on algebraic
  varieties*][northcott1949] (1949), Mathematical Proceedings of the Cambridge Philosophical
  Society 45(4), 502-509, doi:10.1017/S0305004100025202.

## Tags

canonical height, dynamical height, Call-Silverman, Morton-Silverman, Northcott, preperiodic
-/

public section

namespace PaperLib.Height

open Filter Topology
open _root_.Height
open _root_.Dynamics (singlePreperiodicSet mem_singlePreperiodicSet_iff
  notMem_singlePreperiodicSet_succ)

/-! ### Finite-horizon Cauchy tail estimates -/

section CauchyTail

variable {X : Type*}

/-- Single-step telescoping bound for Tate's normalized sequence. -/
theorem abs_div_pow_succ_sub_div_pow_le {φ : X → X} {h : X → ℝ} {d C : ℝ}
    (hd : 1 < d) (hbound : ∀ x, |h (φ x) - d * h x| ≤ C) (x : X) (n : ℕ) :
    |h (φ^[n + 1] x) / d ^ (n + 1) - h (φ^[n] x) / d ^ n| ≤ C / d ^ (n + 1) := by
  have hd_pos : 0 < d := zero_lt_one.trans hd
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hpow_pos : 0 < d ^ (n + 1) := pow_pos hd_pos (n + 1)
  have heq :
      h (φ^[n + 1] x) / d ^ (n + 1) - h (φ^[n] x) / d ^ n =
        (h (φ (φ^[n] x)) - d * h (φ^[n] x)) / d ^ (n + 1) := by
    rw [Function.iterate_succ_apply', pow_succ]
    field_simp
  rw [heq, abs_div, abs_of_pos hpow_pos]
  exact div_le_div_of_nonneg_right (hbound (φ^[n] x)) hpow_pos.le

/-- Finite-horizon Cauchy tail bound for Tate's normalized sequence for all `m ≤ n`. -/
theorem abs_div_pow_sub_div_pow_le {φ : X → X} {h : X → ℝ} {d C : ℝ}
    (hd : 1 < d) (hC : 0 ≤ C) (hbound : ∀ x, |h (φ x) - d * h x| ≤ C)
    (x : X) {m n : ℕ} (hmn : m ≤ n) :
    |h (φ^[n] x) / d ^ n - h (φ^[m] x) / d ^ m| ≤ C / (d ^ m * (d - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  let u : ℕ → ℝ := fun j ↦ h (φ^[j] x) / d ^ j
  -- Step 1: Telescope the difference from `m` to `m + k` and bound each increment.
  have htele : u (m + k) - u m = ∑ j ∈ Finset.range k, (u (m + (j + 1)) - u (m + j)) :=
    (Finset.sum_range_sub (fun j ↦ u (m + j)) k).symm
  have habs_sum :
      |u (m + k) - u m| ≤ ∑ j ∈ Finset.range k, |u (m + j + 1) - u (m + j)| := by
    rw [htele]
    simpa only [add_assoc] using
      (Finset.abs_sum_le_sum_abs (fun j ↦ u (m + (j + 1)) - u (m + j)) (Finset.range k))
  have hstep_sum :
      ∑ j ∈ Finset.range k, |u (m + j + 1) - u (m + j)| ≤
        ∑ j ∈ Finset.range k, C / d ^ (m + j + 1) :=
    Finset.sum_le_sum fun j _ ↦ abs_div_pow_succ_sub_div_pow_le hd hbound x (m + j)
  -- Step 2: Factor out `C / d ^ (m + 1)` and bound the finite geometric sum.
  have hrewrite_sum :
      ∑ j ∈ Finset.range k, C / d ^ (m + j + 1) =
        (C / d ^ (m + 1)) * ∑ j ∈ Finset.range k, d⁻¹ ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inv_pow, show m + j + 1 = (m + 1) + j by omega, pow_add]
    ring
  have hd_pos : 0 < d := zero_lt_one.trans hd
  have hd_ne : d ≠ 0 := hd_pos.ne'
  have hd_sub_pos : 0 < d - 1 := sub_pos.mpr hd
  have hd_sub_ne : d - 1 ≠ 0 := hd_sub_pos.ne'
  have hinv_nonneg : 0 ≤ d⁻¹ := by positivity
  have hinv_lt : d⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd
  have hinv_ne : d⁻¹ ≠ 1 := hinv_lt.ne
  have hgeom_le : ∑ j ∈ Finset.range k, d⁻¹ ^ j ≤ d / (d - 1) := by
    rw [geom_sum_eq hinv_ne]
    have hpow_nonneg : 0 ≤ d⁻¹ ^ k := pow_nonneg hinv_nonneg k
    have hnum_le : 1 - d⁻¹ ^ k ≤ 1 := sub_le_self 1 hpow_nonneg
    have hden_pos : 0 < 1 - d⁻¹ := sub_pos.mpr hinv_lt
    have hrew1 : (d⁻¹ ^ k - 1) / (d⁻¹ - 1) = (1 - d⁻¹ ^ k) / (1 - d⁻¹) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    have hrew2 : 1 / (1 - d⁻¹) = d / (d - 1) := by
      have : 1 - d⁻¹ ≠ 0 := hden_pos.ne'
      field_simp
    rw [hrew1, ← hrew2]
    exact div_le_div_of_nonneg_right hnum_le hden_pos.le
  -- Step 3: Assemble the geometric tail bound.
  have hcoef_nonneg : 0 ≤ C / d ^ (m + 1) := by positivity
  have hmul_le :
      (C / d ^ (m + 1)) * ∑ j ∈ Finset.range k, d⁻¹ ^ j ≤
        (C / d ^ (m + 1)) * (d / (d - 1)) :=
    mul_le_mul_of_nonneg_left hgeom_le hcoef_nonneg
  have hprod_eq : (C / d ^ (m + 1)) * (d / (d - 1)) = C / (d ^ m * (d - 1)) := by
    rw [pow_succ]
    field_simp
  calc
    |u (m + k) - u m|
      ≤ ∑ j ∈ Finset.range k, |u (m + j + 1) - u (m + j)| := habs_sum
    _ ≤ ∑ j ∈ Finset.range k, C / d ^ (m + j + 1) := hstep_sum
    _ = (C / d ^ (m + 1)) * ∑ j ∈ Finset.range k, d⁻¹ ^ j := hrewrite_sum
    _ ≤ (C / d ^ (m + 1)) * (d / (d - 1)) := hmul_le
    _ = C / (d ^ m * (d - 1)) := hprod_eq

/-- Tate's normalized sequence `n ↦ h (φ^[n] x) / d ^ n` is Cauchy when `1 < d` and `h` is
quasi-scaling. -/
theorem cauchySeq_div_pow {φ : X → X} {h : X → ℝ} {d C : ℝ}
    (hd : 1 < d) (hC : 0 ≤ C) (hbound : ∀ x, |h (φ x) - d * h x| ≤ C) (x : X) :
    CauchySeq (fun n : ℕ ↦ h (φ^[n] x) / d ^ n) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hinv_nonneg : 0 ≤ d⁻¹ := by positivity
  have hinv_lt : d⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd
  have htend : Tendsto (fun m : ℕ ↦ (C / (d - 1)) * d⁻¹ ^ m) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt).const_mul (C / (d - 1))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend (Iio_mem_nhds hε))
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [Real.dist_eq]
  wlog hmn : m ≤ n generalizing m n
  · rw [abs_sub_comm]
    exact this n hn m hm (le_of_not_ge hmn)
  rw [abs_sub_comm]
  have h1 := abs_div_pow_sub_div_pow_le hd hC hbound x hmn
  have h2 : (C / (d - 1)) * d⁻¹ ^ m < ε := hN m hm
  have heq : C / (d ^ m * (d - 1)) = (C / (d - 1)) * d⁻¹ ^ m := by
    rw [inv_pow]
    field_simp
  exact (h1.trans_eq heq).trans_lt h2

end CauchyTail

/-! ### Structural and algebraic properties of `Height.dynamicalHeight` -/

section StructuralProperties

variable {X : Type*}

/-- The canonical dynamical height of the identically zero naive height vanishes. -/
@[simp]
theorem dynamicalHeight_zero (φ : X → X) (d : ℝ) (x : X) :
    dynamicalHeight φ d (fun _ ↦ 0) x = 0 := by
  simp [dynamicalHeight_def]

/-- The canonical dynamical height of any constant naive height vanishes when `1 < d`. -/
@[simp]
theorem dynamicalHeight_const (φ : X → X) {d : ℝ} (hd : 1 < d) (c : ℝ) (x : X) :
    dynamicalHeight φ d (fun _ ↦ c) x = 0 := by
  have hqs : IsQuasiScalingHeight φ d (fun _ ↦ c) :=
    (isQuasiScalingHeight_iff φ d (fun _ ↦ c)).mpr ⟨hd, |c - d * c|, fun _ ↦ le_rfl⟩
  have hzero : (fun _ : X ↦ (0 : ℝ)) = dynamicalHeight φ d (fun _ ↦ c) :=
    eq_dynamicalHeight_of_map_eq_and_bdd hqs (fun _ ↦ by simp)
      ⟨|c|, fun _ ↦ by simp⟩
  exact (congrFun hzero x).symm

/-- The canonical dynamical height of the identity map vanishes for any naive height when
`1 < d`. -/
@[simp]
theorem dynamicalHeight_id (h : X → ℝ) {d : ℝ} (hd : 1 < d) (x : X) :
    dynamicalHeight id d h x = 0 := by
  have heq : dynamicalHeight id d h x = dynamicalHeight id d (fun _ ↦ h x) x := by
    simp [dynamicalHeight_def]
  rw [heq, dynamicalHeight_const id hd (h x) x]

/-- Functoriality of `Height.dynamicalHeight` under semiconjugacy `ψ ∘ φ₁ = φ₂ ∘ ψ`. -/
theorem dynamicalHeight_semiconj {Y : Type*} {φ₁ : X → X} {φ₂ : Y → Y} {ψ : X → Y}
    (hsem : Function.Semiconj ψ φ₁ φ₂) (d : ℝ) (h₂ : Y → ℝ) (x : X) :
    dynamicalHeight φ₁ d (h₂ ∘ ψ) x = dynamicalHeight φ₂ d h₂ (ψ x) := by
  simp only [dynamicalHeight_def, Function.comp_apply]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [(hsem.iterate_right (k + 1)).eq x, (hsem.iterate_right k).eq x]

/-- Pointwise monotonicity of `Height.dynamicalHeight` with respect to the naive height. -/
@[gcongr]
theorem dynamicalHeight_mono {φ : X → X} {d : ℝ} {h₁ h₂ : X → ℝ}
    (hh₁ : IsQuasiScalingHeight φ d h₁) (hh₂ : IsQuasiScalingHeight φ d h₂)
    (hle : ∀ x, h₁ x ≤ h₂ x) (x : X) :
    dynamicalHeight φ d h₁ x ≤ dynamicalHeight φ d h₂ x := by
  have hd_pos : 0 < d := zero_lt_one.trans hh₁.one_lt
  refine le_of_tendsto_of_tendsto (tendsto_dynamicalHeight hh₁ x)
    (tendsto_dynamicalHeight hh₂ x) ?_
  exact Eventually.of_forall fun n ↦
    div_le_div_of_nonneg_right (hle (φ^[n] x)) (pow_pos hd_pos n).le

private lemma isQuasiScalingHeight_of_abs_sub_le {φ : X → X} {d M : ℝ} {h₁ h₂ : X → ℝ}
    (hh₁ : IsQuasiScalingHeight φ d h₁) (hM : ∀ x, |h₁ x - h₂ x| ≤ M) :
    IsQuasiScalingHeight φ d h₂ := by
  obtain ⟨C, -, hC⟩ := hh₁.exists_abs_sub_le
  have hd_pos : 0 < d := zero_lt_one.trans hh₁.one_lt
  rw [isQuasiScalingHeight_iff]
  refine ⟨hh₁.one_lt, C + (1 + d) * M, fun x ↦ ?_⟩
  have hsplit :
      h₂ (φ x) - d * h₂ x =
        (h₁ (φ x) - d * h₁ x) + ((h₂ (φ x) - h₁ (φ x)) + d * (h₁ x - h₂ x)) := by ring
  have h1 : |h₂ (φ x) - h₁ (φ x)| ≤ M := by
    rw [abs_sub_comm]
    exact hM (φ x)
  have h2 : |d * (h₁ x - h₂ x)| ≤ d * M := by
    rw [abs_mul, abs_of_pos hd_pos]
    exact mul_le_mul_of_nonneg_left (hM x) hd_pos.le
  calc
    |h₂ (φ x) - d * h₂ x|
      ≤ |h₁ (φ x) - d * h₁ x| + |(h₂ (φ x) - h₁ (φ x)) + d * (h₁ x - h₂ x)| := by
          rw [hsplit]
          exact abs_add_le _ _
    _ ≤ |h₁ (φ x) - d * h₁ x| + (|h₂ (φ x) - h₁ (φ x)| + |d * (h₁ x - h₂ x)|) :=
          add_le_add le_rfl (abs_add_le _ _)
    _ ≤ C + (M + d * M) := add_le_add (hC x) (add_le_add h1 h2)
    _ = C + (1 + d) * M := by ring

/-- Invariance of `Height.dynamicalHeight` under `O(1)`-bounded perturbations of the naive
height. -/
theorem dynamicalHeight_eq_of_abs_sub_le {φ : X → X} {d : ℝ} {h₁ h₂ : X → ℝ}
    (hh₁ : IsQuasiScalingHeight φ d h₁) {M : ℝ} (hM : ∀ x, |h₁ x - h₂ x| ≤ M) :
    dynamicalHeight φ d h₁ = dynamicalHeight φ d h₂ := by
  have hh₂ : IsQuasiScalingHeight φ d h₂ := isQuasiScalingHeight_of_abs_sub_le hh₁ hM
  obtain ⟨K, -, hK⟩ := exists_abs_dynamicalHeight_sub_le hh₁
  refine eq_dynamicalHeight_of_map_eq_and_bdd hh₂ (fun x ↦ dynamicalHeight_apply_map hh₁ x)
    ⟨K + M, fun x ↦ ?_⟩
  calc
    |dynamicalHeight φ d h₁ x - h₂ x|
      ≤ |dynamicalHeight φ d h₁ x - h₁ x| + |h₁ x - h₂ x| := abs_sub_le _ _ _
    _ ≤ K + M := add_le_add (hK x) (hM x)

private lemma isQuasiScalingHeight_const_mul {φ : X → X} {d : ℝ} {h : X → ℝ}
    (hh : IsQuasiScalingHeight φ d h) (a : ℝ) :
    IsQuasiScalingHeight φ d (fun y ↦ a * h y) := by
  obtain ⟨C, -, hC⟩ := hh.exists_abs_sub_le
  rw [isQuasiScalingHeight_iff]
  refine ⟨hh.one_lt, |a| * C, fun y ↦ ?_⟩
  have hsplit : a * h (φ y) - d * (a * h y) = a * (h (φ y) - d * h y) := by ring
  rw [hsplit, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC y) (abs_nonneg a)

/-- Scalar multiplication law for `Height.dynamicalHeight`. -/
theorem dynamicalHeight_const_mul {φ : X → X} {d : ℝ} {h : X → ℝ}
    (hh : IsQuasiScalingHeight φ d h) (a : ℝ) (x : X) :
    dynamicalHeight φ d (fun y ↦ a * h y) x = a * dynamicalHeight φ d h x := by
  have hh_mul : IsQuasiScalingHeight φ d (fun y ↦ a * h y) :=
    isQuasiScalingHeight_const_mul hh a
  have htend :
      Tendsto (fun n : ℕ ↦ (a * h (φ^[n] x)) / d ^ n) atTop
        (𝓝 (a * dynamicalHeight φ d h x)) := by
    refine ((tendsto_dynamicalHeight hh x).const_mul a).congr fun n ↦ ?_
    ring
  exact tendsto_nhds_unique (tendsto_dynamicalHeight hh_mul x) htend

/-- Negation law for `Height.dynamicalHeight`. -/
theorem dynamicalHeight_neg {φ : X → X} {d : ℝ} {h : X → ℝ}
    (hh : IsQuasiScalingHeight φ d h) (x : X) :
    dynamicalHeight φ d (fun y ↦ -h y) x = -dynamicalHeight φ d h x := by
  simpa only [neg_one_mul] using dynamicalHeight_const_mul hh (-1) x

/-- Additivity of `Height.dynamicalHeight` with respect to the naive height. -/
theorem dynamicalHeight_add {φ : X → X} {d : ℝ} {h₁ h₂ : X → ℝ}
    (hh₁ : IsQuasiScalingHeight φ d h₁) (hh₂ : IsQuasiScalingHeight φ d h₂) (x : X) :
    dynamicalHeight φ d (fun y ↦ h₁ y + h₂ y) x =
      dynamicalHeight φ d h₁ x + dynamicalHeight φ d h₂ x := by
  rw [dynamicalHeight_def, dynamicalHeight_def, dynamicalHeight_def]
  have hfun :
      (fun k : ℕ ↦
          (h₁ (φ^[k + 1] x) + h₂ (φ^[k + 1] x) - d * (h₁ (φ^[k] x) + h₂ (φ^[k] x))) /
            d ^ (k + 1)) =
        fun k : ℕ ↦
          (h₁ (φ^[k + 1] x) - d * h₁ (φ^[k] x)) / d ^ (k + 1) +
            (h₂ (φ^[k + 1] x) - d * h₂ (φ^[k] x)) / d ^ (k + 1) := by
    ext k
    ring
  rw [hfun,
    (summable_dynamicalHeight_term hh₁ x).tsum_add (summable_dynamicalHeight_term hh₂ x)]
  ring

/-- Subtraction law for `Height.dynamicalHeight` with respect to the naive height. -/
theorem dynamicalHeight_sub {φ : X → X} {d : ℝ} {h₁ h₂ : X → ℝ}
    (hh₁ : IsQuasiScalingHeight φ d h₁) (hh₂ : IsQuasiScalingHeight φ d h₂) (x : X) :
    dynamicalHeight φ d (fun y ↦ h₁ y - h₂ y) x =
      dynamicalHeight φ d h₁ x - dynamicalHeight φ d h₂ x := by
  rw [dynamicalHeight_def, dynamicalHeight_def, dynamicalHeight_def]
  have hfun :
      (fun k : ℕ ↦
          (h₁ (φ^[k + 1] x) - h₂ (φ^[k + 1] x) - d * (h₁ (φ^[k] x) - h₂ (φ^[k] x))) /
            d ^ (k + 1)) =
        fun k : ℕ ↦
          (h₁ (φ^[k + 1] x) - d * h₁ (φ^[k] x)) / d ^ (k + 1) -
            (h₂ (φ^[k + 1] x) - d * h₂ (φ^[k] x)) / d ^ (k + 1) := by
    ext k
    ring
  rw [hfun,
    (summable_dynamicalHeight_term hh₁ x).tsum_sub (summable_dynamicalHeight_term hh₂ x)]
  ring

end StructuralProperties

/-! ### Northcott property, `Dynamics.singlePreperiodicSet`, and Morton--Silverman bounds -/

section NorthcottAndPreperiodic

variable {X : Type*}

/-- Finiteness of sublevel sets of `Height.dynamicalHeight` when `h` satisfies the Northcott
property. -/
theorem finite_dynamicalHeight_le {φ : X → X} {d : ℝ} {h : X → ℝ}
    (hh : IsQuasiScalingHeight φ d h) [Northcott h] (B : ℝ) :
    {x : X | dynamicalHeight φ d h x ≤ B}.Finite :=
  ((northcott_dynamicalHeight_iff hh).mpr ‹Northcott h›).finite_le B

/-- Call--Silverman characterization of `Dynamics.singlePreperiodicSet` as the zero locus of
`Height.dynamicalHeight` under the Northcott property. -/
theorem singlePreperiodicSet_eq_zeroLocus_dynamicalHeight {φ : X → X} {d : ℝ} {h : X → ℝ}
    (hh : IsQuasiScalingHeight φ d h) [Northcott h] :
    singlePreperiodicSet φ = {x : X | dynamicalHeight φ d h x = 0} := by
  ext x
  rw [mem_singlePreperiodicSet_iff, Set.mem_ofPred_eq,
    dynamicalHeight_eq_zero_iff_exists_iterate_eq hh x]

/-- Every preperiodic point lies in the naive-height sublevel set `{x | h x ≤ C / (d - 1)}`. -/
theorem singlePreperiodicSet_subset_sublevel_dynamicalHeight {φ : X → X} {d C : ℝ} {h : X → ℝ}
    (hd : 1 < d) (hbound : ∀ x, |h (φ x) - d * h x| ≤ C) :
    singlePreperiodicSet φ ⊆ {x : X | h x ≤ C / (d - 1)} := by
  intro x hx
  rw [mem_singlePreperiodicSet_iff] at hx
  obtain ⟨m, n, hmn, heq⟩ := hx
  have hh : IsQuasiScalingHeight φ d h := (isQuasiScalingHeight_iff φ d h).mpr ⟨hd, C, hbound⟩
  have hzero : dynamicalHeight φ d h x = 0 := dynamicalHeight_eq_zero_of_iterate_eq hh hmn heq
  have hbd : |dynamicalHeight φ d h x - h x| ≤ C / (d - 1) :=
    abs_dynamicalHeight_sub_le hd hbound x
  rw [hzero, zero_sub, abs_neg] at hbd
  exact (le_abs_self (h x)).trans hbd

/-- Morton--Silverman finiteness of `Dynamics.singlePreperiodicSet φ` under quasi-scaling and
the Northcott property. -/
theorem mortonSilverman_preperiodicFinite {φ : X → X} {d C : ℝ} {h : X → ℝ}
    (hd : 1 < d) (hbound : ∀ x, |h (φ x) - d * h x| ≤ C) [Northcott h] :
    (singlePreperiodicSet φ).Finite :=
  (Northcott.finite_le (h := h) (C / (d - 1))).subset
    (singlePreperiodicSet_subset_sublevel_dynamicalHeight hd hbound)

/-- Explicit cardinality bound on `Dynamics.singlePreperiodicSet φ` via the naive-height
sublevel set `{x | h x ≤ C / (d - 1)}`. -/
theorem mortonSilverman_preperiodic_ncard_le {φ : X → X} {d C : ℝ} {h : X → ℝ}
    (hd : 1 < d) (hbound : ∀ x, |h (φ x) - d * h x| ≤ C) [Northcott h] :
    (singlePreperiodicSet φ).ncard ≤ {x : X | h x ≤ C / (d - 1)}.ncard :=
  Set.ncard_le_ncard (singlePreperiodicSet_subset_sublevel_dynamicalHeight hd hbound)
    (Northcott.finite_le (h := h) (C / (d - 1)))

end NorthcottAndPreperiodic

/-! ### Specialization to unicritical polynomials over number fields and `ℚ` -/

section UnicriticalPolynomials

/-- Quasi-scaling bound for `Height.logHeight₁` under `z ↦ z ^ d + c` over any number field
`K`. -/
theorem abs_logHeight₁_pow_add_sub_le {K : Type*} [Field K] [NumberField K]
    (d : ℕ) (c x : K) :
    |logHeight₁ (x ^ d + c) - (d : ℝ) * logHeight₁ x| ≤
      (Module.finrank ℚ K : ℝ) * Real.log 2 + logHeight₁ c := by
  have hadd := logHeight₁_add_le (x ^ d) c
  have hsub := logHeight₁_sub_le (x ^ d + c) c
  rw [NumberField.totalWeight_eq_finrank K] at hadd hsub
  rw [logHeight₁_pow x d] at hadd
  rw [add_sub_cancel_right, logHeight₁_pow x d] at hsub
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith
  · linarith

private lemma natCast_one_lt_of_two_le {d : ℕ} (hd : 2 ≤ d) : (1 : ℝ) < (d : ℝ) := by
  exact_mod_cast (by omega : 1 < d)

private lemma isQuasiScalingHeight_unicritical {K : Type*} [Field K] [NumberField K]
    {d : ℕ} (hd : 2 ≤ d) (c : K) :
    IsQuasiScalingHeight (fun z : K ↦ z ^ d + c) (d : ℝ) logHeight₁ := by
  rw [isQuasiScalingHeight_iff]
  exact ⟨natCast_one_lt_of_two_le hd,
    (Module.finrank ℚ K : ℝ) * Real.log 2 + logHeight₁ c,
    abs_logHeight₁_pow_add_sub_le d c⟩

/-- Functional equation of `Height.dynamicalHeight` for `z ↦ z ^ d + c` over a number field
`K`. -/
theorem unicritical_dynamicalHeight_apply_map {K : Type*} [Field K] [NumberField K]
    {d : ℕ} (hd : 2 ≤ d) (c x : K) :
    dynamicalHeight (fun z : K ↦ z ^ d + c) (d : ℝ) logHeight₁ (x ^ d + c) =
      (d : ℝ) * dynamicalHeight (fun z : K ↦ z ^ d + c) (d : ℝ) logHeight₁ x :=
  dynamicalHeight_apply_map (isQuasiScalingHeight_unicritical hd c) x

/-- Sharp error bound between canonical and logarithmic Weil heights for `z ↦ z ^ d + c` over
a number field `K`. -/
theorem unicritical_dynamicalHeight_sub_le {K : Type*} [Field K] [NumberField K]
    {d : ℕ} (hd : 2 ≤ d) (c x : K) :
    |dynamicalHeight (fun z : K ↦ z ^ d + c) (d : ℝ) logHeight₁ x - logHeight₁ x| ≤
      ((Module.finrank ℚ K : ℝ) * Real.log 2 + logHeight₁ c) / ((d : ℝ) - 1) :=
  abs_dynamicalHeight_sub_le (natCast_one_lt_of_two_le hd) (abs_logHeight₁_pow_add_sub_le d c) x

/-- Preperiodic characterization for `z ↦ z ^ d + c` over a number field `K`. -/
theorem unicritical_mem_singlePreperiodicSet_iff {K : Type*} [Field K] [NumberField K]
    {d : ℕ} (hd : 2 ≤ d) (c x : K) :
    x ∈ singlePreperiodicSet (fun z : K ↦ z ^ d + c) ↔
      dynamicalHeight (fun z : K ↦ z ^ d + c) (d : ℝ) logHeight₁ x = 0 := by
  rw [singlePreperiodicSet_eq_zeroLocus_dynamicalHeight (isQuasiScalingHeight_unicritical hd c),
    Set.mem_ofPred_eq]

/-- Finiteness of `K`-rational preperiodic points for `z ↦ z ^ d + c` (`2 ≤ d`). -/
theorem unicritical_preperiodicFinite {K : Type*} [Field K] [NumberField K]
    {d : ℕ} (hd : 2 ≤ d) (c : K) :
    (singlePreperiodicSet (fun z : K ↦ z ^ d + c)).Finite :=
  mortonSilverman_preperiodicFinite (natCast_one_lt_of_two_le hd)
    (abs_logHeight₁_pow_add_sub_le d c)

/-- Explicit cardinality bound on `K`-rational preperiodic points for `z ↦ z ^ d + c`. -/
theorem unicritical_preperiodic_ncard_le {K : Type*} [Field K] [NumberField K]
    {d : ℕ} (hd : 2 ≤ d) (c : K) :
    (singlePreperiodicSet (fun z : K ↦ z ^ d + c)).ncard ≤
      {x : K | logHeight₁ x ≤
        ((Module.finrank ℚ K : ℝ) * Real.log 2 + logHeight₁ c) / ((d : ℝ) - 1)}.ncard :=
  mortonSilverman_preperiodic_ncard_le (natCast_one_lt_of_two_le hd)
    (abs_logHeight₁_pow_add_sub_le d c)

/-- Quasi-scaling bound for `Height.logHeight₁` under `z ↦ z ^ d + c` over `ℚ`. -/
theorem rat_abs_logHeight₁_pow_add_sub_le (d : ℕ) (c x : ℚ) :
    |logHeight₁ (x ^ d + c) - (d : ℝ) * logHeight₁ x| ≤ Real.log 2 + logHeight₁ c := by
  simpa only [Module.finrank_self, Nat.cast_one, one_mul] using
    abs_logHeight₁_pow_add_sub_le (K := ℚ) d c x

/-- Functional equation of `Height.dynamicalHeight` for `z ↦ z ^ d + c` over `ℚ`. -/
theorem rat_unicritical_dynamicalHeight_apply_map {d : ℕ} (hd : 2 ≤ d) (c x : ℚ) :
    dynamicalHeight (fun z : ℚ ↦ z ^ d + c) (d : ℝ) logHeight₁ (x ^ d + c) =
      (d : ℝ) * dynamicalHeight (fun z : ℚ ↦ z ^ d + c) (d : ℝ) logHeight₁ x :=
  unicritical_dynamicalHeight_apply_map hd c x

/-- Sharp error bound between canonical and logarithmic Weil heights for `z ↦ z ^ d + c`
over `ℚ`. -/
theorem rat_unicritical_dynamicalHeight_sub_le {d : ℕ} (hd : 2 ≤ d) (c x : ℚ) :
    |dynamicalHeight (fun z : ℚ ↦ z ^ d + c) (d : ℝ) logHeight₁ x - logHeight₁ x| ≤
      (Real.log 2 + logHeight₁ c) / ((d : ℝ) - 1) :=
  abs_dynamicalHeight_sub_le (natCast_one_lt_of_two_le hd)
    (rat_abs_logHeight₁_pow_add_sub_le d c) x

/-- Preperiodic characterization for `z ↦ z ^ d + c` over `ℚ`. -/
theorem rat_unicritical_mem_singlePreperiodicSet_iff {d : ℕ} (hd : 2 ≤ d) (c x : ℚ) :
    x ∈ singlePreperiodicSet (fun z : ℚ ↦ z ^ d + c) ↔
      dynamicalHeight (fun z : ℚ ↦ z ^ d + c) (d : ℝ) logHeight₁ x = 0 :=
  unicritical_mem_singlePreperiodicSet_iff hd c x

/-- Finiteness of rational preperiodic points for `z ↦ z ^ d + c` (`2 ≤ d`). -/
theorem rat_unicritical_preperiodicFinite {d : ℕ} (hd : 2 ≤ d) (c : ℚ) :
    (singlePreperiodicSet (fun z : ℚ ↦ z ^ d + c)).Finite :=
  unicritical_preperiodicFinite hd c

/-- Explicit cardinality bound on rational preperiodic points for `z ↦ z ^ d + c`. -/
theorem rat_unicritical_preperiodic_ncard_le {d : ℕ} (hd : 2 ≤ d) (c : ℚ) :
    (singlePreperiodicSet (fun z : ℚ ↦ z ^ d + c)).ncard ≤
      {x : ℚ | logHeight₁ x ≤ (Real.log 2 + logHeight₁ c) / ((d : ℝ) - 1)}.ncard :=
  mortonSilverman_preperiodic_ncard_le (natCast_one_lt_of_two_le hd)
    (rat_abs_logHeight₁_pow_add_sub_le d c)

end UnicriticalPolynomials

/-! ### Non-vacuity, sharpness, and degree-one counterexamples -/

section CounterexamplesAndBenchmarks

/-- Under `x ↦ x ^ 2 - 1` over `ℚ`, `0` is a 2-periodic (hence preperiodic) point. -/
theorem quadNegOne_zero_mem_singlePreperiodicSet :
    (0 : ℚ) ∈ singlePreperiodicSet (fun x : ℚ ↦ x ^ 2 + (-1)) := by
  rw [mem_singlePreperiodicSet_iff]
  refine ⟨0, 2, by norm_num, ?_⟩
  norm_num [Function.iterate_succ_apply']

/-- Under `x ↦ x ^ 2 - 1` over `ℚ`, `-1` is a 2-periodic (hence preperiodic) point. -/
theorem quadNegOne_negOne_mem_singlePreperiodicSet :
    (-1 : ℚ) ∈ singlePreperiodicSet (fun x : ℚ ↦ x ^ 2 + (-1)) := by
  rw [mem_singlePreperiodicSet_iff]
  refine ⟨0, 2, by norm_num, ?_⟩
  norm_num [Function.iterate_succ_apply']

/-- Under `x ↦ x ^ 2 - 1` over `ℚ`, `1` is strictly preperiodic (`1 ↦ 0 ↦ -1 ↦ 0`). -/
theorem quadNegOne_one_mem_singlePreperiodicSet :
    (1 : ℚ) ∈ singlePreperiodicSet (fun x : ℚ ↦ x ^ 2 + (-1)) := by
  rw [mem_singlePreperiodicSet_iff]
  refine ⟨1, 3, by norm_num, ?_⟩
  norm_num [Function.iterate_succ_apply']

/-- The canonical height of `0` under `x ↦ x ^ 2 - 1` over `ℚ` is `0`. -/
theorem quadNegOne_zero_dynamicalHeight :
    dynamicalHeight (fun x : ℚ ↦ x ^ 2 + (-1)) 2 logHeight₁ 0 = 0 := by
  simpa only [Nat.cast_ofNat] using
    (rat_unicritical_mem_singlePreperiodicSet_iff (le_refl 2) (-1) 0).mp
      quadNegOne_zero_mem_singlePreperiodicSet

/-- The canonical height of `-1` under `x ↦ x ^ 2 - 1` over `ℚ` is `0`. -/
theorem quadNegOne_negOne_dynamicalHeight :
    dynamicalHeight (fun x : ℚ ↦ x ^ 2 + (-1)) 2 logHeight₁ (-1) = 0 := by
  simpa only [Nat.cast_ofNat] using
    (rat_unicritical_mem_singlePreperiodicSet_iff (le_refl 2) (-1) (-1)).mp
      quadNegOne_negOne_mem_singlePreperiodicSet

/-- The canonical height of `1` under `x ↦ x ^ 2 - 1` over `ℚ` is `0`. -/
theorem quadNegOne_one_dynamicalHeight :
    dynamicalHeight (fun x : ℚ ↦ x ^ 2 + (-1)) 2 logHeight₁ 1 = 0 := by
  simpa only [Nat.cast_ofNat] using
    (rat_unicritical_mem_singlePreperiodicSet_iff (le_refl 2) (-1) 1).mp
      quadNegOne_one_mem_singlePreperiodicSet

private lemma quadNegOne_two_iterate_ge (n : ℕ) :
    (2 : ℚ) ≤ (fun x : ℚ ↦ x ^ 2 + (-1))^[n] 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    nlinarith

private lemma quadNegOne_two_iterate_strictMono :
    StrictMono (fun n : ℕ ↦ (fun x : ℚ ↦ x ^ 2 + (-1))^[n] 2) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [Function.iterate_succ_apply']
  have hge := quadNegOne_two_iterate_ge n
  nlinarith

/-- Under `x ↦ x ^ 2 - 1` over `ℚ`, `2` escapes to infinity and is not preperiodic. -/
theorem quadNegOne_two_notMem_singlePreperiodicSet :
    (2 : ℚ) ∉ singlePreperiodicSet (fun x : ℚ ↦ x ^ 2 + (-1)) := by
  rw [mem_singlePreperiodicSet_iff]
  rintro ⟨m, n, hmn, heq⟩
  exact (quadNegOne_two_iterate_strictMono hmn).ne heq

/-- Under `x ↦ x ^ 2 - 1` over `ℚ`, `2` has strictly positive canonical height. -/
theorem quadNegOne_two_dynamicalHeight_pos :
    0 < dynamicalHeight (fun x : ℚ ↦ x ^ 2 + (-1)) 2 logHeight₁ 2 := by
  have hqs : IsQuasiScalingHeight (fun x : ℚ ↦ x ^ 2 + (-1)) 2 logHeight₁ := by
    simpa only [Nat.cast_ofNat] using isQuasiScalingHeight_unicritical (K := ℚ) (le_refl 2) (-1)
  have hbdd : BddBelow (Set.range (logHeight₁ : ℚ → ℝ)) :=
    ⟨0, by rintro _ ⟨x, rfl⟩; exact zero_le_logHeight₁ x⟩
  have hnonneg : 0 ≤ dynamicalHeight (fun x : ℚ ↦ x ^ 2 + (-1)) 2 logHeight₁ 2 :=
    dynamicalHeight_nonneg_of_bddBelow hqs hbdd 2
  have hne : dynamicalHeight (fun x : ℚ ↦ x ^ 2 + (-1)) 2 logHeight₁ 2 ≠ 0 := by
    intro hzero
    have hmem : (2 : ℚ) ∈ singlePreperiodicSet (fun x : ℚ ↦ x ^ 2 + (-1)) :=
      (rat_unicritical_mem_singlePreperiodicSet_iff (le_refl 2) (-1) 2).mpr
        (by simpa only [Nat.cast_ofNat] using hzero)
    exact quadNegOne_two_notMem_singlePreperiodicSet hmem
  exact lt_of_le_of_ne hnonneg hne.symm

/-- Parametric sharpness family: for any `d ≥ 2` and `C ≥ 0`, `φ (n) = d * n` and
`h (n) = n + C / (d - 1)` on `ℕ` satisfy `|h (φ n) - d * h n| = C` and attain equality
`|ĥ (0) - h (0)| = C / (d - 1)`. -/
theorem dynamicalHeight_sharpness_family {d : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 0 ≤ C) :
    let φ : ℕ → ℕ := fun n ↦ d * n
    let h : ℕ → ℝ := fun n ↦ (n : ℝ) + C / ((d : ℝ) - 1)
    (∀ n : ℕ, |h (φ n) - (d : ℝ) * h n| = C) ∧
      |dynamicalHeight φ (d : ℝ) h 0 - h 0| = C / ((d : ℝ) - 1) := by
  intro φ h
  have hd_gt : (1 : ℝ) < (d : ℝ) := natCast_one_lt_of_two_le hd
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := sub_pos.mpr hd_gt
  have hd_sub_ne : (d : ℝ) - 1 ≠ 0 := hd_sub_pos.ne'
  have hbound : ∀ n : ℕ, |h (φ n) - (d : ℝ) * h n| = C := fun n ↦ by
    have heq : h (φ n) - (d : ℝ) * h n = -C := by
      simp only [φ, h, Nat.cast_mul]
      field_simp
      ring
    rw [heq, abs_neg, abs_of_nonneg hC]
  refine ⟨hbound, ?_⟩
  have hqs : IsQuasiScalingHeight φ (d : ℝ) h :=
    (isQuasiScalingHeight_iff φ (d : ℝ) h).mpr ⟨hd_gt, C, fun n ↦ (hbound n).le⟩
  have hzero : dynamicalHeight φ (d : ℝ) h 0 = 0 :=
    dynamicalHeight_eq_zero_of_iterate_eq hqs Nat.zero_lt_one (by simp [φ])
  rw [hzero, zero_sub, abs_neg]
  simp only [h, CharP.cast_eq_zero, zero_add]
  exact abs_of_nonneg (div_nonneg hC hd_sub_pos.le)

-- Sharpness check attaining `|ĥ (0) - h (0)| = 1 = C / (d - 1)` for `d = 2, C = 1`.
example :
    let φ : ℕ → ℕ := fun n ↦ 2 * n
    let h : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
    (∀ n : ℕ, |h (φ n) - (2 : ℝ) * h n| = 1) ∧
      |dynamicalHeight φ 2 h 0 - h 0| = 1 / ((2 : ℝ) - 1) := by
  intro φ h
  have hfam := dynamicalHeight_sharpness_family (le_refl 2) zero_le_one
  dsimp only [φ, h]
  convert hfam using 2 <;> norm_num

/-- Negative result at `d = 1`: `φ (n) = n + 1` and `h (n) = n` on `ℕ` satisfy the `d = 1`
quasi-scaling condition `|h (φ n) - 1 * h (n)| = 1` and `Northcott h`, yet Tate's sequence
`h (φ^[n] 0) / 1 ^ n = n` is not Cauchy. -/
theorem degOne_shift_not_cauchySeq :
    let φ : ℕ → ℕ := fun n ↦ n + 1
    let h : ℕ → ℝ := fun n ↦ (n : ℝ)
    (∀ n : ℕ, |h (φ n) - (1 : ℝ) * h n| = 1) ∧ Northcott h ∧
      ¬ CauchySeq (fun n : ℕ ↦ h (φ^[n] 0) / (1 : ℝ) ^ n) := by
  intro φ h
  refine ⟨fun n ↦ ?_, ⟨fun B ↦ ?_⟩, ?_⟩
  · have heq : h (φ n) - (1 : ℝ) * h n = 1 := by
      simp [φ, h]
    rw [heq]
    norm_num
  · have hsub : {n : ℕ | h n ≤ B} ⊆ {n : ℕ | n < Nat.floor B + 1} := by
      intro n hn
      simp only [Set.mem_ofPred_eq, h] at hn ⊢
      exact Nat.lt_succ_of_le (Nat.le_floor hn)
    exact (Set.finite_lt_nat (Nat.floor B + 1)).subset hsub
  · intro hcauchy
    have hiter : ∀ n : ℕ, φ^[n] 0 = n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => simp [Function.iterate_succ_apply', φ, ih]
    rw [Metric.cauchySeq_iff] at hcauchy
    obtain ⟨N, hN⟩ := hcauchy (1 / 2) (by norm_num)
    have hdist := hN N (le_refl N) (N + 1) (Nat.le_succ N)
    rw [Real.dist_eq] at hdist
    simp only [hiter, h, Nat.cast_add, Nat.cast_one, one_pow, div_one] at hdist
    have habs : |(N : ℝ) - ((N : ℝ) + 1)| = 1 := by
      rw [show (N : ℝ) - ((N : ℝ) + 1) = -1 by ring, abs_neg, abs_one]
    linarith

/-- Negative result at `d = 1`: Tate's normalized sequence for `φ (n) = n + 1` and `h (n) = n`
has no finite limit. -/
theorem degOne_shift_not_tendsto :
    let φ : ℕ → ℕ := fun n ↦ n + 1
    let h : ℕ → ℝ := fun n ↦ (n : ℝ)
    ¬ ∃ l : ℝ, Tendsto (fun n : ℕ ↦ h (φ^[n] 0) / (1 : ℝ) ^ n) atTop (𝓝 l) := by
  intro φ h ⟨l, hl⟩
  exact degOne_shift_not_cauchySeq.2.2 hl.cauchySeq

/-- Negative result at `d = 1`: for `φ (n) = n + 1` and `h (n) = n` on `ℕ`, no function
`g : ℕ → ℝ` satisfies both `g (φ n) = 1 * g (n)` and `|g (n) - h (n)| ≤ M`. -/
theorem degOne_shift_no_invariant_height :
    let φ : ℕ → ℕ := fun n ↦ n + 1
    let h : ℕ → ℝ := fun n ↦ (n : ℝ)
    ¬ ∃ g : ℕ → ℝ, (∀ n, g (φ n) = (1 : ℝ) * g n) ∧ (∃ M : ℝ, ∀ n, |g n - h n| ≤ M) := by
  intro φ h
  rintro ⟨g, hg, M, hM⟩
  have hconst : ∀ n : ℕ, g n = g 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have h1 := hg n
      simp only [φ, one_mul] at h1
      rw [h1, ih]
  obtain ⟨N, hN⟩ := exists_nat_gt (M + g 0)
  have hbound := hM N
  rw [hconst N] at hbound
  have hle : (N : ℝ) - g 0 ≤ M := by
    rw [abs_sub_comm] at hbound
    exact (le_abs_self _).trans hbound
  linarith

/-- Negative result at `d = 1`: even when the limit converges (`φ (n) = n + 1`, `h = 0`, `C = 0`),
vanishing of `Height.dynamicalHeight` at `d = 1` does not imply preperiodicity. -/
theorem degOne_zeroHeight_preperiodic_iff_fails :
    let φ : ℕ → ℕ := fun n ↦ n + 1
    let h : ℕ → ℝ := fun _ ↦ 0
    (∀ n : ℕ, |h (φ n) - (1 : ℝ) * h n| ≤ 0) ∧
      dynamicalHeight φ 1 h 0 = 0 ∧ 0 ∉ singlePreperiodicSet φ := by
  intro φ h
  exact ⟨fun n ↦ by simp [h], dynamicalHeight_zero φ 1 0, notMem_singlePreperiodicSet_succ 0⟩

end CounterexamplesAndBenchmarks

end PaperLib.Height

end
