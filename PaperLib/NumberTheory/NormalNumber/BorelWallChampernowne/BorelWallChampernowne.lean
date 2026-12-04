/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Equidistribution.Basic
public import PaperLib.NumberTheory.NormalNumber.Basic

import PaperLib.NumberTheory.Equidistribution.Discrepancy
import PaperLib.NumberTheory.Equidistribution.WeylCriterion
import PaperLib.NumberTheory.NormalNumber.ChampernowneSeq
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.NumberTheory.Real.Irrational

/-!
# Borel's Measure-One Normality Theorem, Pillai's Criterion, Wall's Theorem, and Champernowne

Unconditional formalization under standard Lean axioms extending `Real.IsSimplyNormal`,
`Real.IsNormalInBase`, `Real.wordCount`, `Real.IsEquidistributedModOne`, and `CircleMethod.stdExp`:

1. **Predicates & invariances**: `IsSimplyNormalBase`, `IsBorelNormalBase`, shift/scale/negation
   invariances, rational obstructions, and `isBorelAbsolutelyNormal_iff`.
2. **Fourth-moment bound & block bridge**: `sum_digitDeviation_pow_four_le`,
   `hoeffding_fourthMoment_bound`, and block-frequency normality bridge.
3. **Pillai's criterion**: `pillai_isBorelNormalBase_iff` and `isBorelNormalBase_iff_wordCount`.
4. **Borel's measure-one theorem**: `volume_Ico_digitCount_deviation_le`,
   `borel_almostEveryReal_normalAllBases`, and `borel_almostEveryReal_normalAllBases_univ`.
5. **Wall & Weyl**: `wallTheorem_normal_iff_bPowX_equidistributed` and
   `wallTheorem_normal_iff_weylSum_tendsto`.
6. **Champernowne & witnesses**: `champernowneConstant`, `champernowneConstant_isNormalBase`,
   `champernowneConstant_irrational`, prefix digits, and `1 / 3` separation witnesses.

## Main declarations

* `PaperLib.NumberTheory.NormalMoreauKakutani.IsSimplyNormalBase`, `IsBorelNormalBase`
* `PaperLib.NumberTheory.NormalMoreauKakutani.pillai_isBorelNormalBase_iff`,
  `isBorelNormalBase_iff_wordCount`
* `PaperLib.NumberTheory.NormalMoreauKakutani.borel_almostEveryReal_normalAllBases`,
  `borel_almostEveryReal_normalAllBases_univ`
* `PaperLib.NumberTheory.NormalMoreauKakutani.wallTheorem_normal_iff_bPowX_equidistributed`,
  `wallTheorem_normal_iff_weylSum_tendsto`
* `PaperLib.NumberTheory.NormalMoreauKakutani.champernowneConstant`,
  `champernowneConstant_isNormalBase`

## References

* É. Borel, *Les probabilités dénombrables et leurs applications arithmétiques*,
  Rend. Circ. Mat. Palermo **27** (1909), 247–271, doi:10.1007/bf03019651.
* H. Weyl, *Über die Gleichverteilung von Zahlen mod. Eins*,
  Math. Ann. (1916), doi:10.1007/bf01475864.
* D. G. Champernowne, *The construction of decimals normal in the scale of ten*,
  J. London Math. Soc. **s1-8** (1933), no. 4, 254–260, doi:10.1112/jlms/s1-8.4.254.
* S. S. Pillai, *On normal numbers*,
  Proc. Indian Acad. Sci. Sect. A **12** (1940), doi:10.1007/bf03173913.
* I. Niven and H. S. Zuckerman, *On the definition of normal numbers*,
  Pacific J. Math. **1** (1951), 103–109, doi:10.2140/pjm.1951.1.103.
* J. Maxfield, *A short proof of Pillai's theorem on normal numbers*,
  Pacific J. Math. **2** (1952), 23–24, doi:10.2140/pjm.1952.2.23.
* M. Drmota and R. F. Tichy, *Sequences, Discrepancies and Applications*,
  Lecture Notes in Math. **1651**, Springer, 1997, doi:10.1007/bfb0093404.
* G. Harman, *Metric Number Theory*, London Math. Soc. Monogr.,
  Oxford Univ. Press, 1998, doi:10.1093/oso/9780198500834.001.0001.
* M. Einsiedler and T. Ward, *Ergodic Theory*,
  Springer, London, 2011, doi:10.1007/978-0-85729-021-2.

## Tags

normal number, Borel's theorem, Pillai's criterion, Wall's theorem, Champernowne constant
-/

public section

namespace PaperLib.NumberTheory.NormalMoreauKakutani

open Filter MeasureTheory

private lemma abs_card_filter_range_sub_Icc_le (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    |(((Finset.range N).filter P).card : ℝ) / (N : ℝ) -
        (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hcard : ∀ (A B : Finset ℕ) (a : ℕ), (∀ x ∈ A, x = a ∨ x ∈ B) →
        (A.card : ℝ) ≤ (B.card : ℝ) + 1 := fun A B a hAB ↦ by
      exact_mod_cast (Finset.card_le_card (t := insert a B) fun x hx ↦
        Finset.mem_insert.mpr (hAB x hx)).trans (Finset.card_insert_le a B)
    have hc1 := hcard ((Finset.range N).filter P) ((Finset.Icc 1 N).filter P) 0 fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hi ⊢
      exact (eq_or_ne i 0).imp id fun _ ↦ ⟨⟨by omega, by omega⟩, hi.2⟩
    have hc2 := hcard ((Finset.Icc 1 N).filter P) ((Finset.range N).filter P) N fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hi ⊢
      exact (eq_or_ne i N).imp id fun _ ↦ ⟨by omega, hi.2⟩
    rw [← sub_div, abs_div, abs_of_pos hNpos]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hNpos.le

private lemma tendsto_card_filter_range_sub_Icc (P : ℕ → Prop) [DecidablePred P] :
    Tendsto (fun N : ℕ ↦ (((Finset.range N).filter P).card : ℝ) / (N : ℝ) -
        (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ)) atTop (nhds 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds tendsto_one_div_atTop_nhds_zero_nat (fun _ ↦ norm_nonneg _) fun N ↦ by
      simpa only [sub_zero, Real.norm_eq_abs] using abs_card_filter_range_sub_Icc_le P N

private lemma tendsto_subwordCount_of_isEquidistributedModOne_pow {b : ℕ} [NeZero b]
    (hb : 1 < b) {x : ℝ}
    (heq : Real.IsEquidistributedModOne (fun n : ℕ ↦ (b : ℝ) ^ n * x))
    {k : ℕ} (w : Fin k → Fin b) :
    Tendsto
      (fun N : ℕ ↦ (PaperLib.Nat.subwordCount (Real.digits (Int.fract x) b) w N : ℝ) / (N : ℝ))
      atTop (nhds ((b : ℝ)⁻¹ ^ k)) := by
  classical
  let u : ℝ := (Fin.radixBlockToNat w : ℝ) / (b : ℝ) ^ k
  let v : ℝ := ((Fin.radixBlockToNat w : ℝ) + 1) / (b : ℝ) ^ k
  have hbk_pos : (0 : ℝ) < (b : ℝ) ^ k := by positivity
  have hIco := (Real.isEquidistributedModOne_iff_Ico _).mp heq u v (by positivity)
    (div_lt_div_of_pos_right (by linarith) hbk_pos)
    (by dsimp [v]; rw [div_le_one hbk_pos]; exact_mod_cast Fin.radixBlockToNat_lt w)
  rw [show v - u = (b : ℝ)⁻¹ ^ k by dsimp [u, v]; rw [inv_pow]; field_simp [hbk_pos.ne']; ring]
    at hIco
  let P : ℕ → Prop := fun n ↦ u ≤ Int.fract ((b : ℝ) ^ n * x) ∧ Int.fract ((b : ℝ) ^ n * x) < v
  have hrange := hIco.add (tendsto_card_filter_range_sub_Icc P); rw [add_zero] at hrange
  refine hrange.congr fun N ↦ ?_
  have hpred : ∀ n : ℕ, (∀ t : Fin k, Real.digits (Int.fract x) b (n + t.1) = w t) ↔ P n :=
    fun n ↦ by
      change _ ↔ Int.fract ((b : ℝ) ^ n * x) ∈ Set.Ico u v
      rw [← Real.radixCylinder_eq_Ico b w, Real.mem_radixCylinder_iff,
        and_iff_right ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩]
      exact forall_congr' fun t ↦ by rw [Real.digits_fract_pow_mul hb x n t.1, add_comm t.1 n]
  rw [PaperLib.Nat.subwordCount_def]; simp_rw [hpred]; ring

/-! ### 1. Simple Normality and Borel Base-`b` Normality -/

section Predicates

/-- `x` is *simply normal in base `b`* if `1 < b` and each digit `d < b` has density `1 / b`. -/
@[expose]
def IsSimplyNormalBase (b : ℕ) (x : ℝ) : Prop := Real.IsSimplyNormal b x

/-- Definitional expansion of `IsSimplyNormalBase`. -/
theorem isSimplyNormalBase_def (b : ℕ) (x : ℝ) :
    IsSimplyNormalBase b x = Real.IsSimplyNormal b x := rfl

/-- Bridge characterization equating `IsSimplyNormalBase b x` with `Real.IsSimplyNormal b x`. -/
@[grind =]
theorem isSimplyNormalBase_iff_real {b : ℕ} {x : ℝ} :
    IsSimplyNormalBase b x ↔ Real.IsSimplyNormal b x := Iff.rfl

/-- Explicit digit-frequency characterization of `IsSimplyNormalBase b x`. -/
theorem isSimplyNormalBase_iff {b : ℕ} {x : ℝ} :
    IsSimplyNormalBase b x ↔ 1 < b ∧ ∀ d : ℕ, d < b →
      Tendsto (fun N : ℕ ↦ (Real.digitCount b x d N : ℝ) / (N : ℝ)) atTop
        (nhds (1 / (b : ℝ))) := Real.isSimplyNormal_iff

/-- Characterization of `IsSimplyNormalBase b x` over `d : Fin b` when `1 < b`. -/
theorem isSimplyNormalBase_iff_fin {b : ℕ} (hb : 1 < b) (x : ℝ) :
    IsSimplyNormalBase b x ↔ ∀ d : Fin b,
      Tendsto (fun N : ℕ ↦ (Real.digitCount b x (d : ℕ) N : ℝ) / (N : ℝ)) atTop
        (nhds (1 / (b : ℝ))) := Real.isSimplyNormal_iff_fin hb x

/-- Any base in which `x` is simply normal satisfies `1 < b`. -/
theorem IsSimplyNormalBase.one_lt {b : ℕ} {x : ℝ} (h : IsSimplyNormalBase b x) : 1 < b :=
  Real.IsSimplyNormal.one_lt h

/-- Extracting digit-frequency convergence from `IsSimplyNormalBase`. -/
theorem IsSimplyNormalBase.tendsto_digitCount_div {b : ℕ} {x : ℝ}
    (h : IsSimplyNormalBase b x) {d : ℕ} (hd : d < b) :
    Tendsto (fun N : ℕ ↦ (Real.digitCount b x d N : ℝ) / (N : ℝ)) atTop
      (nhds (1 / (b : ℝ))) := Real.IsSimplyNormal.tendsto_digitCount_div h hd

/-- No real number is simply normal in a base `b ≤ 1`. -/
theorem not_isSimplyNormalBase_of_le_one {b : ℕ} (hb : b ≤ 1) (x : ℝ) :
    ¬ IsSimplyNormalBase b x := Real.not_isSimplyNormal_of_le_one hb x

/-- Simple normality in base `b` is invariant under right addition of an integer. -/
@[simp, grind =]
theorem isSimplyNormalBase_add_intCast_iff {b : ℕ} {x : ℝ} (z : ℤ) :
    IsSimplyNormalBase b (x + (z : ℝ)) ↔ IsSimplyNormalBase b x :=
  Real.isSimplyNormal_add_intCast_iff z

/-- Simple normality in base `b` is invariant under left addition of an integer. -/
@[simp, grind =]
theorem isSimplyNormalBase_intCast_add_iff {b : ℕ} (z : ℤ) {x : ℝ} :
    IsSimplyNormalBase b ((z : ℝ) + x) ↔ IsSimplyNormalBase b x :=
  Real.isSimplyNormal_intCast_add_iff z

/-- Simple normality in base `b` is invariant under multiplication by `b ^ k` (`k : ℕ`). -/
@[simp, grind =]
theorem isSimplyNormalBase_pow_mul_iff {b : ℕ} {x : ℝ} (k : ℕ) :
    IsSimplyNormalBase b ((b : ℝ) ^ k * x) ↔ IsSimplyNormalBase b x :=
  Real.isSimplyNormal_pow_mul_iff k

/-- Simple normality in base `b` is invariant under negation. -/
@[simp, grind =]
theorem isSimplyNormalBase_neg_iff {b : ℕ} {x : ℝ} :
    IsSimplyNormalBase b (-x) ↔ IsSimplyNormalBase b x := Real.isSimplyNormal_neg_iff

/-- Simple normality in base `b` is invariant under taking absolute value. -/
@[simp, grind =]
theorem isSimplyNormalBase_abs_iff {b : ℕ} {x : ℝ} :
    IsSimplyNormalBase b |x| ↔ IsSimplyNormalBase b x := Real.isSimplyNormal_abs_iff

/-- No `b`-adic rational `(u : ℝ) / (b : ℝ) ^ N` is simply normal in base `b`. -/
theorem not_isSimplyNormalBase_intCast_div_pow (b : ℕ) (u : ℤ) (N : ℕ) :
    ¬ IsSimplyNormalBase b ((u : ℝ) / (b : ℝ) ^ N) :=
  Real.not_isSimplyNormal_intCast_div_pow b u N

/-- Simple normality from geometric equidistribution modulo one (`1 < b`). -/
theorem isSimplyNormalBase_of_isEquidistributedModOne_pow {b : ℕ} (hb : 1 < b) {x : ℝ}
    (hx : Real.IsEquidistributedModOne (fun i : ℕ ↦ (b : ℝ) ^ i * x)) :
    IsSimplyNormalBase b x := by
  have : NeZero b := ⟨by omega⟩; rw [isSimplyNormalBase_iff_fin hb]; intro d
  simpa only [pow_one, ← one_div, PaperLib.Nat.subwordCount_def, Fin.forall_fin_one, Fin.val_zero,
    add_zero, ← Real.digitCount_eq_card_digits] using
    tendsto_subwordCount_of_isEquidistributedModOne_pow hb hx (fun _ : Fin 1 ↦ d)

/-- `x` is *Borel normal in base `b`* if `1 < b` and `b ^ m * x` is simply normal (`b ^ n`). -/
@[expose]
def IsBorelNormalBase (b : ℕ) (x : ℝ) : Prop := Real.IsNormalInBase b x

/-- Definitional expansion of `IsBorelNormalBase`. -/
theorem isBorelNormalBase_def (b : ℕ) (x : ℝ) :
    IsBorelNormalBase b x = Real.IsNormalInBase b x := rfl

/-- Bridge characterization equating `IsBorelNormalBase b x` with `Real.IsNormalInBase b x`. -/
@[grind =]
theorem isBorelNormalBase_iff_real {b : ℕ} {x : ℝ} :
    IsBorelNormalBase b x ↔ Real.IsNormalInBase b x := Iff.rfl

/-- Characterization of `IsBorelNormalBase b x` in terms of `IsSimplyNormalBase`. -/
theorem isBorelNormalBase_iff {b : ℕ} {x : ℝ} :
    IsBorelNormalBase b x ↔
      1 < b ∧ ∀ n : ℕ, 0 < n → ∀ m : ℕ, IsSimplyNormalBase (b ^ n) ((b : ℝ) ^ m * x) :=
  Real.isNormalInBase_iff

/-- Any base in which `x` is Borel normal satisfies `1 < b`. -/
theorem IsBorelNormalBase.one_lt {b : ℕ} {x : ℝ} (h : IsBorelNormalBase b x) : 1 < b :=
  Real.IsNormalInBase.one_lt h

/-- Extracting shifted power-base simple normality from `IsBorelNormalBase`. -/
theorem IsBorelNormalBase.isSimplyNormalBase_pow_mul {b : ℕ} {x : ℝ}
    (h : IsBorelNormalBase b x) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    IsSimplyNormalBase (b ^ n) ((b : ℝ) ^ m * x) :=
  Real.IsNormalInBase.isSimplyNormal_pow_mul h hn m

/-- Every real number Borel normal in base `b` is simply normal in base `b`. -/
theorem IsBorelNormalBase.isSimplyNormalBase {b : ℕ} {x : ℝ} (h : IsBorelNormalBase b x) :
    IsSimplyNormalBase b x := Real.IsNormalInBase.isSimplyNormal h

/-- No real number is Borel normal in a base `b ≤ 1`. -/
theorem not_isBorelNormalBase_of_le_one {b : ℕ} (hb : b ≤ 1) (x : ℝ) :
    ¬ IsBorelNormalBase b x := Real.not_isNormalInBase_of_le_one hb x

/-- Borel normality in base `b` is invariant under right addition of an integer. -/
@[simp, grind =]
theorem isBorelNormalBase_add_intCast_iff {b : ℕ} {x : ℝ} (z : ℤ) :
    IsBorelNormalBase b (x + (z : ℝ)) ↔ IsBorelNormalBase b x :=
  Real.isNormalInBase_add_intCast_iff z

/-- Borel normality in base `b` is invariant under left addition of an integer. -/
@[simp, grind =]
theorem isBorelNormalBase_intCast_add_iff {b : ℕ} (z : ℤ) {x : ℝ} :
    IsBorelNormalBase b ((z : ℝ) + x) ↔ IsBorelNormalBase b x :=
  Real.isNormalInBase_intCast_add_iff z

/-- Borel normality in base `b` is invariant under multiplication by `b ^ k` (`k : ℕ`). -/
@[simp, grind =]
theorem isBorelNormalBase_pow_mul_iff {b : ℕ} {x : ℝ} (k : ℕ) :
    IsBorelNormalBase b ((b : ℝ) ^ k * x) ↔ IsBorelNormalBase b x :=
  Real.isNormalInBase_pow_mul_iff k

/-- Borel normality in base `b` is invariant under negation. -/
@[simp, grind =]
theorem isBorelNormalBase_neg_iff {b : ℕ} {x : ℝ} :
    IsBorelNormalBase b (-x) ↔ IsBorelNormalBase b x := Real.isNormalInBase_neg_iff

/-- Borel normality in base `b` is invariant under taking absolute value. -/
@[simp, grind =]
theorem isBorelNormalBase_abs_iff {b : ℕ} {x : ℝ} :
    IsBorelNormalBase b |x| ↔ IsBorelNormalBase b x := Real.isNormalInBase_abs_iff

/-- Bounded-shift characterization of `IsBorelNormalBase b x` (`m < n`). -/
theorem isBorelNormalBase_iff_lt {b : ℕ} {x : ℝ} :
    IsBorelNormalBase b x ↔
      1 < b ∧ ∀ n : ℕ, 0 < n → ∀ m : ℕ, m < n → IsSimplyNormalBase (b ^ n) ((b : ℝ) ^ m * x) :=
  Real.isNormalInBase_iff_lt

/-- Every finite word `w : Fin k → Fin b` occurs with asymptotic density `(b : ℝ)⁻¹ ^ k`. -/
theorem IsBorelNormalBase.tendsto_wordCount_div {b : ℕ} {x : ℝ} (hx : IsBorelNormalBase b x)
    {k : ℕ} (w : Fin k → Fin b) :
    Tendsto (fun N : ℕ ↦ (Real.wordCount b x w N : ℝ) / (N : ℝ)) atTop
      (nhds ((b : ℝ)⁻¹ ^ k)) := by
  simpa only [one_div, inv_pow] using Real.IsNormalInBase.tendsto_wordCount_div hx w

/-- `x` is absolutely normal iff `IsBorelNormalBase b x` holds for every base `b ≥ 2`. -/
theorem isBorelAbsolutelyNormal_iff (x : ℝ) :
    Real.IsAbsolutelyNormal x ↔ ∀ b : ℕ, 2 ≤ b → IsBorelNormalBase b x :=
  Real.isAbsolutelyNormal_iff.trans
    ⟨fun h b hb ↦ h b (by omega), fun h b hb ↦ h b (by omega)⟩

/-- No rational real number is Borel normal in any base `b`. -/
theorem not_isBorelNormalBase_of_rat {b : ℕ} {x : ℝ} (hx : ∃ q : ℚ, (q : ℝ) = x) :
    ¬ IsBorelNormalBase b x := Real.not_isNormalInBase_of_rat hx

/-- No rational number `(q : ℝ)` is Borel normal in any base `b`. -/
theorem ratCast_not_isBorelNormalBase (b : ℕ) (q : ℚ) :
    ¬ IsBorelNormalBase b (q : ℝ) := Rat.not_isNormalInBase b q

end Predicates

/-! ### 2. Fourth-Moment Bound and Block-Frequency Normality Bridge -/

section FourthMoment

private lemma sum_indicator_sub_inv_eq_zero {b : ℕ} (hb : 1 ≤ b) (d : Fin b) :
    ∑ a : Fin b, ((if a = d then (1 : ℝ) else 0) - 1 / (b : ℝ)) = 0 := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_one_div_cancel hbR.ne', sub_self]

private lemma sum_quad_prod_vanish_of_isolated {b n : ℕ} (hb : 1 ≤ b) (d : Fin b)
    (Y : Fin n → (Fin n → Fin b) → ℝ)
    (hY : ∀ i w, Y i w = (if w i = d then (1 : ℝ) else 0) - 1 / (b : ℝ))
    {i₀ i₁ i₂ i₃ : Fin n} (h1 : i₀ ≠ i₁) (h2 : i₀ ≠ i₂) (h3 : i₀ ≠ i₃) :
    ∑ w : Fin n → Fin b, Y i₀ w * Y i₁ w * Y i₂ w * Y i₃ w = 0 := by
  let e := Equiv.piSplitAt i₀ (fun _ : Fin n ↦ Fin b)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  let f : Fin b → ℝ := fun a ↦ (if a = d then 1 else 0) - 1 / (b : ℝ)
  let g : ({j : Fin n // j ≠ i₀} → Fin b) → ℝ := fun v ↦
    ((if v ⟨i₁, h1.symm⟩ = d then (1 : ℝ) else 0) - 1 / (b : ℝ)) *
      ((if v ⟨i₂, h2.symm⟩ = d then (1 : ℝ) else 0) - 1 / (b : ℝ)) *
      ((if v ⟨i₃, h3.symm⟩ = d then (1 : ℝ) else 0) - 1 / (b : ℝ))
  have hprod : ∀ a v, Y i₀ (e.symm (a, v)) * Y i₁ (e.symm (a, v)) * Y i₂ (e.symm (a, v)) *
      Y i₃ (e.symm (a, v)) = f a * g v := fun a v ↦ by
    simp only [hY, show e.symm (a, v) i₀ = a by simp [e],
      show e.symm (a, v) i₁ = v ⟨i₁, h1.symm⟩ by simp [e, h1.symm],
      show e.symm (a, v) i₂ = v ⟨i₂, h2.symm⟩ by simp [e, h2.symm],
      show e.symm (a, v) i₃ = v ⟨i₃, h3.symm⟩ by simp [e, h3.symm], f, g]; ring
  simp_rw [hprod, ← Finset.mul_sum, ← Finset.sum_mul,
    show ∑ a : Fin b, f a = 0 from sum_indicator_sub_inv_eq_zero hb d, zero_mul]

private lemma sum_quad_prod_eq_zero_of_not_paired {b n : ℕ} (hb : 1 ≤ b) (d : Fin b)
    (Y : Fin n → (Fin n → Fin b) → ℝ)
    (hY : ∀ i w, Y i w = (if w i = d then (1 : ℝ) else 0) - 1 / (b : ℝ)) {i₁ i₂ i₃ i₄ : Fin n}
    (hnot : ¬ ((i₁ = i₂ ∧ i₃ = i₄) ∨ (i₁ = i₃ ∧ i₂ = i₄) ∨ (i₁ = i₄ ∧ i₂ = i₃))) :
    ∑ w : Fin n → Fin b, Y i₁ w * Y i₂ w * Y i₃ w * Y i₄ w = 0 := by
  have hv : ∀ {a b₁ b₂ b₃ : Fin n}, a ≠ b₁ → a ≠ b₂ → a ≠ b₃ →
      ∑ w : Fin n → Fin b, Y a w * Y b₁ w * Y b₂ w * Y b₃ w = 0 :=
    fun h1 h2 h3 ↦ sum_quad_prod_vanish_of_isolated hb d Y hY h1 h2 h3
  by_cases h12 : i₁ = i₂
  · have h34 : i₃ ≠ i₄ := fun h ↦ hnot (Or.inl ⟨h12, h⟩)
    by_cases h31 : i₃ = i₁
    · simpa only [mul_assoc, mul_left_comm, mul_comm] using hv (fun h ↦ h34 (h31.trans h.symm))
        (fun h ↦ h34 (h31.trans (h12.trans h.symm))) h34.symm
    · simpa only [mul_assoc, mul_left_comm, mul_comm] using
        hv h31 (fun h ↦ h31 (h.trans h12.symm)) h34
  · by_cases h13 : i₁ = i₃
    · simpa only [mul_assoc, mul_left_comm, mul_comm] using hv (Ne.symm h12)
        (fun h ↦ h12 (h.trans h13.symm).symm) (fun h ↦ hnot (Or.inr (Or.inl ⟨h13, h⟩)))
    · by_cases h14 : i₁ = i₄
      · simpa only [mul_assoc, mul_left_comm, mul_comm] using hv (Ne.symm h12)
          (fun h ↦ hnot (Or.inr (Or.inr ⟨h14, h⟩))) (fun h ↦ h12 (h.trans h14.symm).symm)
      · exact hv h12 h13 h14

private lemma sum_four_pair_eq {n : ℕ} (C : ℝ) :
    ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n,
        (if i₁ = i₂ ∧ i₃ = i₄ then C else 0) = (n : ℝ) ^ 2 * C := by
  have hinner : ∀ i₁ i₂ i₃ : Fin n, ∑ i₄ : Fin n,
      (if i₁ = i₂ ∧ i₃ = i₄ then C else 0) = if i₁ = i₂ then C else 0 :=
    fun i₁ i₂ _ ↦ by by_cases h : i₁ = i₂ <;> simp [h]
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; ring

/-- Fourth-moment bound on digit-count deviations over `Fin n → Fin b`. -/
theorem sum_digitDeviation_pow_four_le {b : ℕ} (hb : 1 ≤ b) (d : Fin b) (n : ℕ) :
    ∑ w : Fin n → Fin b,
        (((Finset.univ.filter fun i : Fin n ↦ w i = d).card : ℝ) - (n : ℝ) / (b : ℝ)) ^ 4 ≤
      3 * (n : ℝ) ^ 2 * (b : ℝ) ^ n := by
  let p : ℝ := 1 / (b : ℝ); have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hb) (by positivity)
  let Y : Fin n → (Fin n → Fin b) → ℝ := fun i w ↦ (if w i = d then 1 else 0) - p
  have hY : ∀ i w, Y i w = (if w i = d then (1 : ℝ) else 0) - 1 / (b : ℝ) := fun _ _ ↦ rfl
  have hdev_eq : ∀ w : Fin n → Fin b, ((Finset.univ.filter fun i : Fin n ↦
      w i = d).card : ℝ) - (n : ℝ) / b = ∑ i : Fin n, Y i w := fun w ↦ by
    simp only [Y, p, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_boole]; ring
  have hterm_le : ∀ i₁ i₂ i₃ i₄ : Fin n,
      ∑ w : Fin n → Fin b, Y i₁ w * Y i₂ w * Y i₃ w * Y i₄ w ≤ (b : ℝ) ^ n := fun i₁ i₂ i₃ i₄ ↦ by
    have hle1 : ∀ i w, |Y i w| ≤ 1 := fun i w ↦ by
      dsimp [Y]; rw [abs_le]; split_ifs <;> constructor <;> linarith
    have hsum1 : ∑ _w : Fin n → Fin b, (1 : ℝ) = (b : ℝ) ^ n := by
      simp [Fintype.card_fin, Nat.cast_pow]
    refine (Finset.sum_le_sum fun w _ ↦ (le_abs_self _).trans ?_).trans_eq hsum1
    rw [abs_mul, abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul (mul_le_mul (hle1 i₁ w) (hle1 i₂ w) (abs_nonneg _) zero_le_one)
      (hle1 i₃ w) (abs_nonneg _) (by positivity)) (hle1 i₄ w) (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
  let bound (i₁ i₂ i₃ i₄ : Fin n) : ℝ := (if i₁ = i₂ ∧ i₃ = i₄ then (b : ℝ) ^ n else 0) +
    (if i₁ = i₃ ∧ i₂ = i₄ then (b : ℝ) ^ n else 0) +
    (if i₁ = i₄ ∧ i₂ = i₃ then (b : ℝ) ^ n else 0)
  have hpoint_le : ∀ i₁ i₂ i₃ i₄ : Fin n, ∑ w : Fin n → Fin b,
      Y i₁ w * Y i₂ w * Y i₃ w * Y i₄ w ≤ bound i₁ i₂ i₃ i₄ := fun i₁ i₂ i₃ i₄ ↦ by
    have hbn_nn : (0 : ℝ) ≤ (b : ℝ) ^ n := by positivity
    by_cases hp : (i₁ = i₂ ∧ i₃ = i₄) ∨ (i₁ = i₃ ∧ i₂ = i₄) ∨ (i₁ = i₄ ∧ i₂ = i₃)
    · refine (hterm_le i₁ i₂ i₃ i₄).trans ?_; dsimp [bound]
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] <;> split_ifs <;> linarith
    · rw [sum_quad_prod_eq_zero_of_not_paired hb d Y hY hp]; dsimp [bound]; split_ifs <;> linarith
  have hs1 := sum_four_pair_eq (n := n) ((b : ℝ) ^ n)
  have hs2 : ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n,
      (if i₁ = i₃ ∧ i₂ = i₄ then (b : ℝ) ^ n else 0) = (n : ℝ) ^ 2 * (b : ℝ) ^ n :=
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans hs1
  have hs3 : ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n,
      (if i₁ = i₄ ∧ i₂ = i₃ then (b : ℝ) ^ n else 0) = (n : ℝ) ^ 2 * (b : ℝ) ^ n := by
    rw [← hs1]; exact Finset.sum_congr rfl fun _ _ ↦
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  calc ∑ w : Fin n → Fin b, (((Finset.univ.filter fun i : Fin n ↦ w i = d).card : ℝ) -
          (n : ℝ) / b) ^ 4
      = ∑ w : Fin n → Fin b, ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n,
          Y i₁ w * Y i₂ w * Y i₃ w * Y i₄ w := Finset.sum_congr rfl fun w _ ↦ by
        rw [hdev_eq w, show (4 : ℕ) = 2 + 2 by decide, pow_add, sq]
        simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          by ring
    _ = ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n,
          ∑ w : Fin n → Fin b, Y i₁ w * Y i₂ w * Y i₃ w * Y i₄ w := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ ≤ ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n, bound i₁ i₂ i₃ i₄ :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ hpoint_le _ _ _ _
    _ = 3 * (n : ℝ) ^ 2 * (b : ℝ) ^ n := by
        dsimp [bound]; simp only [Finset.sum_add_distrib]; rw [hs1, hs2, hs3]; ring

/-- Normalized fourth-moment bound on digit-frequency deviations over `Fin n → Fin b`. -/
theorem hoeffding_fourthMoment_bound {b : ℕ} (hb : 1 ≤ b) (d : Fin b) {n : ℕ} (hn : 0 < n) :
    ((b : ℝ) ^ n)⁻¹ * ∑ w : Fin n → Fin b, (((Finset.univ.filter fun i : Fin n ↦
        w i = d).card : ℝ) / (n : ℝ) - 1 / (b : ℝ)) ^ 4 ≤ 3 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := by positivity
  rw [show ∑ w : Fin n → Fin b, (((Finset.univ.filter fun i : Fin n ↦ w i = d).card : ℝ) /
      n - 1 / b) ^ 4 = ((n : ℝ) ^ 4)⁻¹ * ∑ w : Fin n → Fin b,
      (((Finset.univ.filter fun i : Fin n ↦ w i = d).card : ℝ) - (n : ℝ) / b) ^ 4 by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ ↦ by
      rw [show ((Finset.univ.filter fun i : Fin n ↦ w i = d).card : ℝ) / n - 1 / b =
        (n : ℝ)⁻¹ * (((Finset.univ.filter fun i : Fin n ↦ w i = d).card : ℝ) - (n : ℝ) / b) by
          field_simp [hn_pos.ne'], mul_pow, inv_pow]]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sum_digitDeviation_pow_four_le hb d n) (by positivity)) (by positivity)).trans_eq
      (by field_simp [hbn_pos.ne', hn_pos.ne'])

private def blockToWord {b K n : ℕ} [NeZero b] (hn : 0 < n)
    (u : Fin K → Fin (b ^ n)) : Fin (K * n) → Fin b :=
  fun s ↦ (Fin.radixBlockEquiv b n).symm
    (u ⟨s.1 / n, (Nat.div_lt_iff_lt_mul hn).mpr s.isLt⟩) ⟨s.1 % n, Nat.mod_lt s.1 hn⟩

private lemma sum_subwordCount_le_blockToWord {b K n : ℕ} [NeZero b] [NeZero (b ^ n)]
    (hb : 1 < b) (hn : 0 < n) (x : ℝ) (u : Fin K → Fin (b ^ n)) (J : ℕ) :
    ∑ m ∈ Finset.range n, PaperLib.Nat.subwordCount
        (fun j ↦ Real.digits (Int.fract ((b : ℝ) ^ m * x)) (b ^ n) j) u J ≤
      PaperLib.Nat.subwordCount (Real.digits (Int.fract x) b) (blockToWord hn u) (J * n) := by
  simp only [PaperLib.Nat.subwordCount_def, Finset.card_filter]; rw [← Finset.sum_product']
  simp_rw [← Finset.card_filter]
  refine Finset.card_le_card_of_injOn (fun mj : ℕ × ℕ ↦ mj.2 * n + mj.1) (fun ⟨m, j⟩ hmj ↦ ?_) ?_
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmj ⊢
    refine ⟨by nlinarith [hmj.1.1, hmj.1.2], fun s ↦ ?_⟩
    let r : Fin K := ⟨s.1 / n, (Nat.div_lt_iff_lt_mul hn).mpr s.isLt⟩
    let t : Fin n := ⟨s.1 % n, Nat.mod_lt s.1 hn⟩
    have hy := congrArg (fun z ↦ (Fin.radixBlockEquiv b n).symm z t)
      (Real.digits_fract_pow_mul_pow hb hn x m (j + r.1))
    rw [Equiv.symm_apply_apply] at hy
    have hdm : r.1 * n + t.1 = s.1 := by dsimp [r, t]; rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    rw [← show (j + r.1) * n + m + t.1 = j * n + m + s.1 by linarith]
    exact hy.symm.trans (congrArg (fun z ↦ (Fin.radixBlockEquiv b n).symm z t) (hmj.2 r))
  · rintro ⟨m₁, j₁⟩ h1 ⟨m₂, j₂⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h1 h2
    dsimp only at heq
    have hm : m₁ = m₂ := by
      have hmod := congrArg (· % n) heq
      rwa [Nat.mul_comm j₁ n, Nat.mul_comm j₂ n, Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt h1.1.1, Nat.mod_eq_of_lt h2.1.1] at hmod
    subst hm; exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_right hn (Nat.add_right_cancel heq))

private lemma abs_sum_digitCount_blk_sub_le {B K J : ℕ} (y : ℕ → Fin B) (d : Fin B) :
    |(∑ j ∈ Finset.range J, ((Finset.univ.filter fun r : Fin K ↦ y (j + r.1) = d).card : ℝ)) -
        (K : ℝ) * (((Finset.range J).filter fun i ↦ y i = d).card : ℝ)| ≤ (K : ℝ) ^ 2 := by
  have hswap : (∑ j ∈ Finset.range J, ((Finset.univ.filter fun r : Fin K ↦
        y (j + r.1) = d).card : ℝ)) = ∑ r : Fin K, (((Finset.range J).filter fun j ↦
        y (j + r.1) = d).card : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_comm
  let S₀ := (Finset.range J).filter fun i ↦ y i = d
  have hshift : ∀ r : Fin K, |(((Finset.range J).filter fun j ↦ y (j + r.1) = d).card : ℝ) -
      S₀.card| ≤ K := fun r ↦ by
    let Sr := (Finset.range J).filter fun j ↦ y (j + r.1) = d
    have himg : (Sr.image (· + r.1)).card = Sr.card :=
      Finset.card_image_of_injective Sr (add_left_injective r.1)
    have hc1 : (Sr.card : ℝ) ≤ S₀.card + r.1 := by
      exact_mod_cast (himg ▸ (Finset.card_le_card (t := S₀ ∪ Finset.Ico J (J + r.1)) fun z hz ↦ by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
        rw [Finset.mem_filter, Finset.mem_range] at hj
        by_cases hlt : j + r.1 < J
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hj.2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).trans
        (Finset.card_union_le _ _)).trans_eq (by simp [Nat.card_Ico])
    have hc2 : (S₀.card : ℝ) ≤ Sr.card + r.1 := by
      exact_mod_cast ((Finset.card_le_card (t := Sr.image (· + r.1) ∪ Finset.range r.1)
        fun i hi ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at hi; by_cases hlt : i < r.1
          · exact Finset.mem_union_right _ (Finset.mem_range.mpr hlt)
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i - r.1, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel (by omega)]; exact hi.2⟩,
              Nat.sub_add_cancel (by omega)⟩)).trans (Finset.card_union_le _ _)).trans_eq
        (by rw [himg, Finset.card_range])
    have hrK : (r.1 : ℝ) ≤ K := by exact_mod_cast r.isLt.le
    rw [abs_le]; constructor <;> linarith
  rw [hswap, show (K : ℝ) * S₀.card = ∑ _r : Fin K, (S₀.card : ℝ) by simp [nsmul_eq_mul],
    ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ ↦ hshift r).trans_eq
    (by simp [nsmul_eq_mul, sq]))

private lemma bad_word_card_div_le {B K : ℕ} (hB : 1 ≤ B) (d : Fin B) (hK : 0 < K)
    {δ : ℝ} (hδ : 0 < δ) :
    (((Finset.univ : Finset (Fin K → Fin B)).filter fun u ↦ δ ≤ |(((Finset.univ.filter fun
      r : Fin K ↦ u r = d).card : ℝ) / K) - 1 / B|).card : ℝ) / (B : ℝ) ^ K ≤
      3 / (δ ^ 4 * (K : ℝ) ^ 2) := by
  let Bad := (Finset.univ : Finset (Fin K → Fin B)).filter fun u ↦
    δ ≤ |(((Finset.univ.filter fun r : Fin K ↦ u r = d).card : ℝ) / K) - 1 / B|
  have hmarkov : (Bad.card : ℝ) * δ ^ 4 ≤ ∑ u : Fin K → Fin B,
      (((Finset.univ.filter fun r : Fin K ↦ u r = d).card : ℝ) / K - 1 / B) ^ 4 := by
    rw [show (Bad.card : ℝ) * δ ^ 4 = ∑ _u ∈ Bad, δ ^ 4 by rw [Finset.sum_const, nsmul_eq_mul]]
    exact (Finset.sum_le_sum fun u hu ↦ (pow_le_pow_left₀ hδ.le (Finset.mem_filter.mp hu).2
      4).trans_eq (by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul])).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
        Even.pow_nonneg (by decide) _)
  have hmul : (Bad.card : ℝ) / (B : ℝ) ^ K * δ ^ 4 ≤ 3 / (K : ℝ) ^ 2 := by
    rw [show (Bad.card : ℝ) / (B : ℝ) ^ K * δ ^ 4 = ((B : ℝ) ^ K)⁻¹ * ((Bad.card : ℝ) * δ ^ 4)
      by ring]
    exact (mul_le_mul_of_nonneg_left hmarkov (by positivity)).trans
      (hoeffding_fourthMoment_bound hB d hK)
  exact ((le_div_iff₀ (by positivity)).mpr hmul).trans_eq (by ring)

private lemma isNormalInBase_of_isNormalWordSeq_aux {b : ℕ} [NeZero b] (hb : 1 < b) {x : ℝ}
    (hx : PaperLib.Nat.IsNormalWordSeq (Real.digits (Int.fract x) b)) :
    Real.IsNormalInBase b x := by
  classical
  refine Real.isNormalInBase_of_isSimplyNormal_pow_mul_lt hb fun n hn m hm ↦ ?_
  let B : ℕ := b ^ n; have hB1 : 1 < B := Nat.one_lt_pow hn.ne' hb; have : NeZero B := ⟨by omega⟩
  rw [Real.isSimplyNormal_iff_fin hB1]; intro d; rw [Metric.tendsto_atTop]; intro ε hε
  let δ : ℝ := ε / 3; have hδ : 0 < δ := by positivity
  obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt (by positivity : 0 < (ε / 3) * (δ ^ 4 / (3 * n)))
  let K : ℕ := K₀ + 1; have hK : 0 < K := Nat.succ_pos K₀
  have hK_lt : 3 * (n : ℝ) / (δ ^ 4 * (K : ℝ) ^ 2) < ε / 3 := by
    have hk : ((K₀ : ℝ) + 1) ≤ (K : ℝ) ^ 2 := by
      push_cast [K]; nlinarith [show (0 : ℝ) ≤ K₀ by positivity]
    rw [show 3 * (n : ℝ) / (δ ^ 4 * (K : ℝ) ^ 2) = (3 * n / δ ^ 4) * (1 / (K : ℝ) ^ 2) by ring]
    exact (mul_lt_mul_of_pos_left ((one_div_le_one_div_of_le (by positivity) hk).trans_lt hK₀)
      (by positivity)).trans_eq (by field_simp [hδ.ne', show (n : ℝ) ≠ 0 by positivity])
  let cnt : (Fin K → Fin B) → ℕ := fun u ↦ (Finset.univ.filter fun r : Fin K ↦ u r = d).card
  let Bad := (Finset.univ : Finset (Fin K → Fin B)).filter fun u ↦
    δ ≤ |(cnt u : ℝ) / K - 1 / B|
  have hBad_lt : (n : ℝ) * ((Bad.card : ℝ) / (B : ℝ) ^ K) < ε / 3 := by
    have := mul_le_mul_of_nonneg_left (bad_word_card_div_le (by omega : 1 ≤ B) d hK hδ)
      (by positivity : (0 : ℝ) ≤ n)
    linarith [show (n : ℝ) * (3 / (δ ^ 4 * (K : ℝ) ^ 2)) = 3 * n / (δ ^ 4 * (K : ℝ) ^ 2) by ring]
  let d₀ := Real.digits (Int.fract x) b
  let y : ℕ → ℕ → Fin B := fun m' j ↦ Real.digits (Int.fract ((b : ℝ) ^ m' * x)) B j
  let badSum : ℕ → ℝ := fun J ↦ (n : ℝ) * ∑ u ∈ Bad,
    (PaperLib.Nat.subwordCount d₀ (blockToWord hn u) (J * n) : ℝ) / ((J * n : ℕ) : ℝ)
  have hBad_tend : Tendsto badSum atTop (nhds ((n : ℝ) * ((Bad.card : ℝ) / (B : ℝ) ^ K))) := by
    have hterm : ∀ u ∈ Bad, Tendsto (fun J : ℕ ↦ (PaperLib.Nat.subwordCount d₀ (blockToWord hn u)
        (J * n) : ℝ) / ((J * n : ℕ) : ℝ)) atTop (nhds ((B : ℝ)⁻¹ ^ K)) := fun u _ ↦ by
      have hlim := ((PaperLib.Nat.isNormalWordSeq_iff _).mp hx (K * n) (Nat.mul_pos hK hn)
        (blockToWord hn u)).comp (tendsto_atTop_atTop.mpr fun M ↦
          ⟨M, fun J hJ ↦ le_trans hJ (Nat.le_mul_of_pos_right J hn)⟩)
      rwa [show (b : ℝ)⁻¹ ^ (K * n) = (B : ℝ)⁻¹ ^ K by
        dsimp [B]; rw [Nat.cast_pow, inv_pow, inv_pow, ← pow_mul, mul_comm]] at hlim
    simpa [badSum, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm,
      mul_assoc] using (tendsto_finsetSum Bad hterm).const_mul (n : ℝ)
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (hBad_tend.eventually (gt_mem_nhds hBad_lt))
  obtain ⟨J₂, hJ₂⟩ := eventually_atTop.mp ((tendsto_const_nhds.div_atTop
    tendsto_natCast_atTop_atTop : Tendsto (fun J : ℕ ↦ (K : ℝ) / J) atTop (nhds 0)).eventually
      (gt_mem_nhds hδ))
  refine ⟨max 1 (max J₁ J₂), fun J hJ ↦ ?_⟩
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.mpr (le_trans (le_max_left _ _) hJ)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKJ := hJ₂ J (by omega); have hbad_J := hJ₁ J (by omega)
  let blk : ℕ → Fin K → Fin B := fun j r ↦ y m (j + r.1)
  let avgBlk : ℝ := (∑ j ∈ Finset.range J, (cnt (blk j) : ℝ) / K) / J
  have hstep1 : |(Real.digitCount B ((b : ℝ) ^ m * x) (d : ℕ) J : ℝ) / J - avgBlk| ≤ K / J := by
    rw [Real.digitCount_eq_card_digits, show (((Finset.range J).filter fun i ↦
        Real.digits (Int.fract ((b : ℝ) ^ m * x)) B i = d).card : ℝ) / J - avgBlk =
        ((K : ℝ) * (((Finset.range J).filter fun i ↦ y m i = d).card : ℝ) -
          ∑ j ∈ Finset.range J, (cnt (blk j) : ℝ)) / ((J : ℝ) * K) by
      dsimp [avgBlk, cnt, blk, y]; rw [← Finset.sum_div]; field_simp [hJpos.ne', hKpos.ne'],
      abs_div, abs_of_pos (mul_pos hJpos hKpos), abs_sub_comm]
    exact (div_le_div_of_nonneg_right (abs_sum_digitCount_blk_sub_le (y m) d)
      (by positivity)).trans_eq (by field_simp [hJpos.ne', hKpos.ne'])
  have hstep2 : |avgBlk - 1 / (B : ℝ)| ≤ δ + badSum J := by
    have hdev_eq : avgBlk - 1 / (B : ℝ) =
        (∑ j ∈ Finset.range J, ((cnt (blk j) : ℝ) / K - 1 / B)) / J := by
      dsimp [avgBlk]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hJpos.ne']
    have hfib : ∑ j ∈ Finset.range J, |(cnt (blk j) : ℝ) / K - 1 / B| = ∑ u : Fin K → Fin B,
        (PaperLib.Nat.subwordCount (y m) u J : ℝ) * |(cnt u : ℝ) / K - 1 / B| := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := blk)
        (fun _ _ ↦ Finset.mem_univ _) (fun j ↦ |(cnt (blk j) : ℝ) / K - 1 / B|)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2], Finset.sum_const,
        nsmul_eq_mul, PaperLib.Nat.subwordCount_def]
      congr 2; exact congrArg Finset.card (Finset.filter_congr fun j _ ↦ by simp [blk, funext_iff])
    have hterm_bnd : ∀ u : Fin K → Fin B, (PaperLib.Nat.subwordCount (y m) u J : ℝ) *
        |(cnt u : ℝ) / K - 1 / B| ≤ (PaperLib.Nat.subwordCount (y m) u J : ℝ) * δ +
          if u ∈ Bad then (PaperLib.Nat.subwordCount (y m) u J : ℝ) else 0 := fun u ↦ by
      have habs1 : |(cnt u : ℝ) / K - 1 / B| ≤ 1 := abs_le.mpr ⟨by
        have : (1 : ℝ) / B ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hB1.le) (by positivity)
        linarith [show 0 ≤ (cnt u : ℝ) / K by positivity], by
        have : (cnt u : ℝ) / K ≤ 1 := (div_le_one hKpos).mpr
          (by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin K))
        linarith [show 0 ≤ 1 / (B : ℝ) by positivity]⟩
      by_cases hu : u ∈ Bad
      · simp only [hu, ↓reduceIte]; linarith [mul_le_mul_of_nonneg_left habs1
          (Nat.cast_nonneg (PaperLib.Nat.subwordCount (y m) u J)),
          mul_nonneg (Nat.cast_nonneg (PaperLib.Nat.subwordCount (y m) u J)) hδ.le]
      · simp only [hu, ↓reduceIte, add_zero]
        exact mul_le_mul_of_nonneg_left (lt_of_not_ge fun hge ↦ hu
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)).le (Nat.cast_nonneg _)
    have hbad_m : (∑ u ∈ Bad, (PaperLib.Nat.subwordCount (y m) u J : ℝ)) / J ≤ badSum J := by
      have hnat : ∑ u ∈ Bad, PaperLib.Nat.subwordCount (y m) u J ≤ ∑ u ∈ Bad,
          PaperLib.Nat.subwordCount d₀ (blockToWord hn u) (J * n) := Finset.sum_le_sum fun u _ ↦
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hm)).trans
          (sum_subwordCount_le_blockToWord hb hn x u J)
      have hleR : ∑ u ∈ Bad, (PaperLib.Nat.subwordCount (y m) u J : ℝ) ≤ ∑ u ∈ Bad,
          (PaperLib.Nat.subwordCount d₀ (blockToWord hn u) (J * n) : ℝ) := by exact_mod_cast hnat
      rw [show badSum J =
          (∑ u ∈ Bad, (PaperLib.Nat.subwordCount d₀ (blockToWord hn u) (J * n) : ℝ)) / J by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        dsimp [badSum]; rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; field_simp [hJpos.ne', hn_pos.ne']]
      exact div_le_div_of_nonneg_right hleR hJpos.le
    calc |avgBlk - 1 / (B : ℝ)| ≤ (∑ j ∈ Finset.range J, |(cnt (blk j) : ℝ) / K - 1 / B|) / J :=
          by rw [hdev_eq, abs_div, abs_of_pos hJpos]
             exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hJpos.le
      _ ≤ (∑ u : Fin K → Fin B, ((PaperLib.Nat.subwordCount (y m) u J : ℝ) * δ +
            if u ∈ Bad then (PaperLib.Nat.subwordCount (y m) u J : ℝ) else 0)) / J := by
          rw [hfib]
          exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ ↦ hterm_bnd u) hJpos.le
      _ = δ + (∑ u ∈ Bad, (PaperLib.Nat.subwordCount (y m) u J : ℝ)) / J := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, add_div,
            ← Finset.sum_mul, ← Nat.cast_sum, PaperLib.Nat.sum_subwordCount_eq,
            mul_div_cancel_left₀ _ hJpos.ne']
      _ ≤ δ + badSum J := by gcongr
  have htri := abs_sub_le ((Real.digitCount B ((b : ℝ) ^ m * x) (d : ℕ) J : ℝ) / J) avgBlk (1 / B)
  have h3 : δ + δ + ε / 3 = ε := by dsimp [δ]; ring
  rw [Real.dist_eq]; linarith

end FourthMoment

/-! ### 3. Pillai's Theorem and Finite-Word Frequency Characterization -/

section Pillai

private lemma add_lt_succ_mul {K n i t : ℕ} (hi : i < K * n) (ht : t < n) :
    i + t < (K + 1) * n := by nlinarith

private def splitWinEquiv (b i n rem : ℕ) :
    (Fin (i + n + rem) → Fin b) ≃ (Fin i → Fin b) × (Fin n → Fin b) × (Fin rem → Fin b) where
  toFun u := (fun a ↦ u ⟨a.1, by omega⟩, fun t ↦ u ⟨i + t.1, by omega⟩,
    fun c ↦ u ⟨i + n + c.1, by omega⟩)
  invFun p idx := if h1 : idx.1 < i then p.1 ⟨idx.1, h1⟩
    else if h2 : idx.1 < i + n then p.2.1 ⟨idx.1 - i, by omega⟩
    else p.2.2 ⟨idx.1 - (i + n), by omega⟩
  left_inv u := by
    ext idx; dsimp only; split_ifs
    · rfl
    all_goals exact congrArg Fin.val (congrArg u (Fin.ext (by dsimp only; omega)))
  right_inv p := by
    rcases p with ⟨p1, p2, p3⟩; ext a
    · simp [a.isLt]
    · simp [show ¬ i + a.1 < i by omega, show i + a.1 < i + n by omega]
    · simp [show ¬ i + n + a.1 < i by omega, show ¬ i + n + a.1 < i + n by omega]

private lemma card_filter_match_at {b K n i : ℕ} (hi : i < K * n) (w : Fin n → Fin b) :
    ((Finset.univ : Finset (Fin ((K + 1) * n) → Fin b)).filter fun u ↦
        ∀ t : Fin n, u ⟨i + t.1, add_lt_succ_mul hi t.isLt⟩ = w t).card =
      b ^ ((K + 1) * n - n) := by
  let L : ℕ := (K + 1) * n; let rem : ℕ := L - (i + n)
  have hle : i + n ≤ L := by dsimp [L]; nlinarith
  let eCast : Fin L ≃ Fin (i + n + rem) := finCongr (by omega)
  let e := (Equiv.piCongrLeft' (fun _ ↦ Fin b) eCast).trans (splitWinEquiv b i n rem)
  have hidx : ∀ t : Fin n, eCast.symm ⟨i + t.1, by omega⟩ =
      ⟨i + t.1, add_lt_succ_mul hi t.isLt⟩ := fun t ↦ by ext; simp [eCast]
  have he : ((Finset.univ : Finset (Fin L → Fin b)).filter fun u ↦
        ∀ t : Fin n, u ⟨i + t.1, add_lt_succ_mul hi t.isLt⟩ = w t).card =
      ((Finset.univ : Finset (Fin i → Fin b)) ×ˢ (({w} : Finset (Fin n → Fin b)) ×ˢ
        (Finset.univ : Finset (Fin rem → Fin b)))).card := by
    refine Finset.card_bij (fun u _ ↦ e u) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
      fun p hp ↦ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_singleton, true_and, and_true]
      funext t; change u (eCast.symm ⟨i + t.1, by omega⟩) = w t; rw [hidx t]; exact hu t
    · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_singleton, true_and,
        and_true] at hp
      refine ⟨e.symm p, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun t ↦ ?_⟩), e.apply_symm_apply p⟩
      have hm : (e (e.symm p)).2.1 t = w t := by rw [e.apply_symm_apply, hp]
      change (e.symm p) (eCast.symm ⟨i + t.1, by omega⟩) = w t at hm; rwa [hidx t] at hm
  rw [he]; simp only [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, ← pow_add]
  have hnL : n ≤ L := by dsimp [L]; nlinarith
  congr 1; omega

private lemma subwordCount_block_bounds {b : ℕ} (d : ℕ → Fin b) {K n : ℕ} (hn : 1 ≤ n)
    (w : Fin n → Fin b) (N : ℕ) :
    let L : ℕ := (K + 1) * n
    let occIn : (Fin L → Fin b) → ℕ := fun u ↦ ((Finset.univ : Finset (Fin (K * n))).filter
      fun i ↦ ∀ t : Fin n, u ⟨i.1 + t.1, add_lt_succ_mul i.isLt t.isLt⟩ = w t).card
    let blk : ℕ → (Fin L → Fin b) := fun j r ↦ d (j * L + (r : ℕ))
    let S : ℕ := ∑ j ∈ Finset.range (N / L), occIn (blk j)
    S ≤ PaperLib.Nat.subwordCount d w N ∧
      PaperLib.Nat.subwordCount d w N ≤ S + (N / L) * n + L := by
  classical
  intro L occIn blk S
  have hL_pos : 0 < L := by dsimp [L]; nlinarith
  have hKn_le : K * n ≤ L := by dsimp [L]; nlinarith
  let J : ℕ := N / L; let P : ℕ → Prop := fun p ↦ ∀ t : Fin n, d (p + t.1) = w t
  let A : Finset (ℕ × Fin (K * n)) := (Finset.range J ×ˢ Finset.univ).filter fun ji ↦
    ∀ t : Fin n, d (ji.1 * L + ji.2.1 + t.1) = w t
  rw [show S = A.card by
    simp only [S, A, occIn, blk, Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [add_assoc]]
  have hdiv : ∀ j i : ℕ, i < L → (j * L + i) / L = j := fun j i hi ↦ by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL_pos, Nat.div_eq_of_lt hi, zero_add]
  have hlo : A.card ≤ PaperLib.Nat.subwordCount d w N := by
    rw [PaperLib.Nat.subwordCount_def]
    refine Finset.card_le_card_of_injOn (fun ji ↦ ji.1 * L + ji.2.1)
      (fun ⟨j, i⟩ hji ↦ ?_) (fun ⟨j₁, i₁⟩ _ ⟨j₂, i₂⟩ _ heq ↦ ?_)
    · simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_univ, and_true] at hji ⊢
      have h1 : j * L + i.1 < j.succ * L := by
        have : i.1 < L := lt_of_lt_of_le i.isLt hKn_le; rw [Nat.succ_mul]; omega
      exact ⟨h1.trans_le ((Nat.mul_le_mul_right L hji.1).trans (Nat.div_mul_le_self N L)), hji.2⟩
    · have hj : j₁ = j₂ := (hdiv j₁ i₁.1 (lt_of_lt_of_le i₁.isLt hKn_le)).symm.trans
        ((congrArg (· / L) heq).trans (hdiv j₂ i₂.1 (lt_of_lt_of_le i₂.isLt hKn_le)))
      rw [hj] at heq; exact Prod.ext hj (Fin.ext (Nat.add_left_cancel heq))
  refine ⟨hlo, ?_⟩; rw [PaperLib.Nat.subwordCount_def]
  let S₁ := (Finset.range N).filter fun p ↦ P p ∧ p < J * L ∧ p % L < K * n
  let S₂ := (Finset.range N).filter fun p ↦ p < J * L ∧ K * n ≤ p % L
  let S₃ := (Finset.range N).filter fun p ↦ J * L ≤ p
  have hsub : (Finset.range N).filter P ⊆ S₁ ∪ (S₂ ∪ S₃) := fun p hp ↦ by
    simp only [Finset.mem_union, S₁, S₂, S₃, Finset.mem_filter, Finset.mem_range] at hp ⊢
    by_cases h1 : p < J * L
    · by_cases h2 : p % L < K * n
      · exact Or.inl ⟨hp.1, hp.2, h1, h2⟩
      · exact Or.inr (Or.inl ⟨hp.1, h1, Nat.le_of_not_lt h2⟩)
    · exact Or.inr (Or.inr ⟨hp.1, Nat.le_of_not_lt h1⟩)
  have hc1 : S₁.card ≤ A.card := by
    rcases Nat.eq_zero_or_pos K with rfl | hK; · simp [S₁]
    have hKn_pos : 0 < K * n := Nat.mul_pos hK hn
    refine Finset.card_le_card_of_injOn (t := A) (fun p ↦ (p / L, ⟨min (p % L) (K * n - 1),
      by omega⟩)) (fun p hp ↦ ?_) (fun p₁ h1 p₂ h2 heq ↦ ?_)
    · simp only [S₁, A, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_univ, and_true] at hp ⊢
      refine ⟨(Nat.div_lt_iff_lt_mul hL_pos).mpr hp.2.2.1, fun t ↦ ?_⟩
      have hp_eq : p / L * L + p % L = p := by rw [Nat.mul_comm, Nat.div_add_mod]
      simp only [min_eq_left (by omega : p % L ≤ K * n - 1), hp_eq]; exact hp.2.1 t
    · simp only [S₁, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at h1 h2
      have hmod := congrArg (fun x : ℕ × Fin (K * n) ↦ x.2.1) heq; dsimp only at hmod
      rw [min_eq_left (by omega), min_eq_left (by omega)] at hmod
      rw [← Nat.div_add_mod p₁ L, ← Nat.div_add_mod p₂ L, (Prod.mk.inj heq).1, hmod]
  have hc2 : S₂.card ≤ J * n := (Finset.card_le_card_of_injOn
    (t := Finset.range J ×ˢ Finset.range n) (fun p ↦ (p / L, p % L - K * n)) (fun p hp ↦ by
      simp only [S₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_product]
        at hp ⊢
      have := Nat.mod_lt p hL_pos; have : L = K * n + n := by dsimp [L]; ring
      exact ⟨(Nat.div_lt_iff_lt_mul hL_pos).mpr hp.2.1, by omega⟩) (fun p₁ h1 p₂ h2 heq ↦ by
      simp only [S₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at h1 h2
      have hsub_mod : p₁ % L - K * n = p₂ % L - K * n := (Prod.mk.inj heq).2
      rw [← Nat.div_add_mod p₁ L, ← Nat.div_add_mod p₂ L, (Prod.mk.inj heq).1,
        show p₁ % L = p₂ % L by omega])).trans_eq (by simp)
  have hc3 : S₃.card ≤ L := (Finset.card_le_card_of_injOn (t := Finset.range L)
    (fun p ↦ p - J * L) (fun p hp ↦ by
      simp only [S₃, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hp ⊢
      have hN_lt : N < J * L + L := by have := Nat.lt_mul_div_succ N hL_pos; dsimp [J]; linarith
      omega) (fun p₁ h1 p₂ h2 heq ↦ by
      simp only [S₃, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at h1 h2
      dsimp only at heq; omega)).trans_eq (Finset.card_range L)
  calc ((Finset.range N).filter P).card ≤ (S₁ ∪ (S₂ ∪ S₃)).card := Finset.card_le_card hsub
    _ ≤ S₁.card + (S₂.card + S₃.card) :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le S₂ S₃) _)
    _ ≤ A.card + J * n + L := by omega

private lemma tendsto_div_mul_nat_div {L : ℕ} (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦ ((N / L : ℕ) : ℝ) / (N : ℝ)) atTop (nhds (1 / (L : ℝ))) := by
  have h0 : Tendsto (fun N : ℕ ↦ (L : ℝ) / (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun N : ℕ ↦ 1 / (L : ℝ) - (L : ℝ) / (N : ℝ)) atTop (nhds (1 / (L : ℝ))) := by
    simpa using tendsto_const_nhds.sub h0
  have hLR : (0 : ℝ) < L := Nat.cast_pos.mpr hL; have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hmul : (N : ℝ) ≤ L * (((N / L : ℕ) : ℝ) + 1) := by
      exact_mod_cast (Nat.lt_mul_div_succ N hL).le
    have hLL : (L : ℝ) ≤ L * L := le_mul_of_one_le_right hLR.le hL1
    rw [div_sub_div _ _ hLR.ne' hNR.ne', div_le_div_iff₀ (mul_pos hLR hNR) hNR]; nlinarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hle : (L : ℝ) * ((N / L : ℕ) : ℝ) ≤ N := by
      rw [mul_comm]; exact_mod_cast Nat.div_mul_le_self N L
    rw [div_le_div_iff₀ hNR hLR]; linarith

/-- Pillai's criterion (forward): simple normality in bases `b ^ k` implies Borel normality. -/
theorem pillai_isBorelNormalBase_of_forall_simplyNormal {b : ℕ} (hb : 1 < b) {x : ℝ}
    (h : ∀ k : ℕ, 0 < k → IsSimplyNormalBase (b ^ k) x) :
    IsBorelNormalBase b x := by
  classical
  have : NeZero b := ⟨by omega⟩; rw [isBorelNormalBase_iff_real]
  refine isNormalInBase_of_isNormalWordSeq_aux hb
    ((PaperLib.Nat.isNormalWordSeq_iff _).mpr fun n hn w ↦ ?_)
  let d : ℕ → Fin b := Real.digits (Int.fract x) b; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K₀, hK₀⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < ε / 4)
  let K : ℕ := K₀ + 1; let L : ℕ := (K + 1) * n
  have hK_bound : (1 : ℝ) / (K + 1) < ε / 4 :=
    (one_div_le_one_div_of_le (by positivity) (by push_cast [K]; linarith)).trans_lt hK₀
  have hL_pos : 0 < L := by dsimp [L]; nlinarith
  have hbn_pos : (0 : ℝ) < (b : ℝ) ^ n := by positivity
  have hsn : Real.IsSimplyNormal (b ^ L) x := isSimplyNormalBase_iff_real.mp (h L hL_pos)
  let occIn : (Fin L → Fin b) → ℕ := fun u ↦ ((Finset.univ : Finset (Fin (K * n))).filter
    fun i ↦ ∀ t : Fin n, u ⟨i.1 + t.1, add_lt_succ_mul i.isLt t.isLt⟩ = w t).card
  let blk : ℕ → (Fin L → Fin b) := fun j r ↦ d (j * L + (r : ℕ))
  let S : ℕ → ℕ := fun J ↦ ∑ j ∈ Finset.range J, occIn (blk j)
  have hsum_occ : ∑ u : Fin L → Fin b, (occIn u : ℝ) = (K * n : ℝ) * (b : ℝ) ^ (L - n) := by
    rw [show ∑ u : Fin L → Fin b, (occIn u : ℝ) = ∑ i : Fin (K * n),
        (((Finset.univ : Finset (Fin L → Fin b)).filter fun u ↦
          ∀ t : Fin n, u ⟨i.1 + t.1, add_lt_succ_mul i.isLt t.isLt⟩ = w t).card : ℝ) by
      simp_rw [occIn, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact Finset.sum_comm]
    have hcard : ∀ i : Fin (K * n), (((Finset.univ : Finset (Fin L → Fin b)).filter fun u ↦
        ∀ t : Fin n, u ⟨i.1 + t.1, add_lt_succ_mul i.isLt t.isLt⟩ = w t).card : ℝ) =
        (b : ℝ) ^ (L - n) := fun i ↦ by
      exact_mod_cast card_filter_match_at (b := b) (K := K) (n := n) i.isLt w
    rw [Finset.sum_congr rfl fun i _ ↦ hcard i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  have hS_eq : ∀ J : ℕ, (S J : ℝ) = ∑ u : Fin L → Fin b,
      (occIn u : ℝ) * (Real.digitCount (b ^ L) x (Fin.radixBlockToNat u) J : ℝ) := fun J ↦ by
    dsimp [S]; rw [Nat.cast_sum, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := blk)
      (fun _ _ ↦ Finset.mem_univ _) (fun j ↦ (occIn (blk j) : ℝ))]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2], Finset.sum_const,
      nsmul_eq_mul, mul_comm, Real.digitCount_eq_card_digits_val]
    congr 2; refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ ?_)
    have hdig := Real.digits_fract_pow_mul_pow hb hL_pos x 0 j
    simp only [pow_zero, one_mul, add_zero] at hdig; rw [hdig, Fin.val_radixBlockEquiv_apply]
    exact ⟨congrArg Fin.radixBlockToNat, fun heq ↦ Fin.radixBlockToNat_injective heq⟩
  have hSJ_lim : Tendsto (fun J : ℕ ↦ (S J : ℝ) / J) atTop (nhds ((K * n : ℝ) * (b : ℝ)⁻¹ ^ n))
    := by
    rw [show (fun J : ℕ ↦ (S J : ℝ) / J) = fun J : ℕ ↦ ∑ u : Fin L → Fin b, (occIn u : ℝ) *
        ((Real.digitCount (b ^ L) x (Fin.radixBlockToNat u) J : ℝ) / J) by
      ext J; rw [hS_eq J, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hterm : ∀ u ∈ (Finset.univ : Finset (Fin L → Fin b)), Tendsto (fun J : ℕ ↦
        (occIn u : ℝ) * ((Real.digitCount (b ^ L) x (Fin.radixBlockToNat u) J : ℝ) / J)) atTop
          (nhds ((occIn u : ℝ) * (1 / (b : ℝ) ^ L))) := fun u _ ↦ by
      simpa only [Nat.cast_pow] using
        tendsto_const_nhds.mul (hsn.tendsto_digitCount_div (Fin.radixBlockToNat_lt u))
    refine (tendsto_finsetSum Finset.univ hterm).trans (by rw [show ∑ u : Fin L → Fin b,
        (occIn u : ℝ) * (1 / (b : ℝ) ^ L) = (K * n : ℝ) * (b : ℝ)⁻¹ ^ n by
      have hpow : (b : ℝ) ^ L = (b : ℝ) ^ n * (b : ℝ) ^ (L - n) := by
        rw [← pow_add, Nat.add_sub_cancel' (by dsimp [L]; nlinarith)]
      rw [← Finset.sum_mul, hsum_occ, hpow, inv_pow]
      field_simp [hbn_pos.ne', show (b : ℝ) ^ (L - n) ≠ 0 by positivity]])
  have hSN_lim : Tendsto (fun N : ℕ ↦ (S (N / L) : ℝ) / N) atTop
      (nhds (((K : ℝ) / (K + 1)) * (b : ℝ)⁻¹ ^ n)) := by
    have hprod := (hSJ_lim.comp (tendsto_atTop_atTop.mpr fun B ↦ ⟨B * L, fun N hN ↦
      (Nat.le_div_iff_mul_le hL_pos).mpr hN⟩ : Tendsto (fun N : ℕ ↦ N / L) atTop atTop)).mul
        (tendsto_div_mul_nat_div hL_pos)
    rw [show ((K * n : ℝ) * (b : ℝ)⁻¹ ^ n) * (1 / L) = ((K : ℝ) / (K + 1)) * (b : ℝ)⁻¹ ^ n by
      rw [show (L : ℝ) = ((K : ℝ) + 1) * n by push_cast [L]; ring]
      field_simp [show (n : ℝ) ≠ 0 by positivity, show (K : ℝ) + 1 ≠ 0 by positivity]] at hprod
    refine hprod.congr' ?_; filter_upwards [eventually_ge_atTop L] with N hN
    have hJR : ((N / L : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.div_pos hN hL_pos).ne'
    dsimp only [Function.comp_def]; field_simp [hJR]
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hSN_lim (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp ((tendsto_const_nhds.div_atTop
    tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ ↦ (L : ℝ) / N) atTop (nhds 0)))
      (ε / 4) (by positivity)
  refine ⟨max 1 (max N₁ N₂), fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (le_trans (le_max_left _ _) hN)
  obtain ⟨hbnd_lo, hbnd_hi⟩ := subwordCount_block_bounds d hn w N
  have hcnt_lo : (S (N / L) : ℝ) / N ≤ (PaperLib.Nat.subwordCount d w N : ℝ) / N :=
    div_le_div_of_nonneg_right (by exact_mod_cast hbnd_lo) hN_pos.le
  have hcnt_hi : (PaperLib.Nat.subwordCount d w N : ℝ) / N ≤ (S (N / L) : ℝ) / N +
      ((N / L : ℕ) : ℝ) * n / N + L / N := by
    have hsub : (PaperLib.Nat.subwordCount d w N : ℝ) ≤ (S (N / L) : ℝ) +
        ((N / L : ℕ) : ℝ) * (n : ℝ) + (L : ℝ) := by exact_mod_cast hbnd_hi
    simpa [add_div] using div_le_div_of_nonneg_right hsub hN_pos.le
  have hJn_le : ((N / L : ℕ) : ℝ) * n / N ≤ 1 / ((K : ℝ) + 1) := by
    have hJL : ((N / L : ℕ) : ℝ) * L ≤ N := by exact_mod_cast Nat.div_mul_le_self N L
    rw [div_le_div_iff₀ hN_pos (by positivity), show ((N / L : ℕ) : ℝ) * n * (K + 1) =
      ((N / L : ℕ) : ℝ) * L by push_cast [L]; ring]; linarith
  have hS_close := hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
  have hL_close := hN₂ N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
  rw [Real.dist_eq, abs_lt] at hS_close hL_close
  have hbias : |((K : ℝ) / (K + 1)) * (b : ℝ)⁻¹ ^ n - (b : ℝ)⁻¹ ^ n| ≤ 1 / ((K : ℝ) + 1) := by
    have hpow_le1 : (b : ℝ)⁻¹ ^ n ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hb.le))
    rw [show ((K : ℝ) / (K + 1)) * (b : ℝ)⁻¹ ^ n - (b : ℝ)⁻¹ ^ n =
        -(1 / ((K : ℝ) + 1) * (b : ℝ)⁻¹ ^ n) by
      have : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      field_simp [this.ne']; ring, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hpow_le1
  rw [abs_le] at hbias; rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- **Pillai's Theorem**: `IsBorelNormalBase b x` iff `1 < b` and simple in all `b ^ k`. -/
theorem pillai_isBorelNormalBase_iff (b : ℕ) (x : ℝ) :
    IsBorelNormalBase b x ↔
      1 < b ∧ ∀ k : ℕ, 0 < k → IsSimplyNormalBase (b ^ k) x := by
  constructor
  · intro hx; refine ⟨hx.one_lt, fun k hk ↦ ?_⟩
    simpa only [pow_zero, one_mul] using hx.isSimplyNormalBase_pow_mul hk 0
  · rintro ⟨hb, h⟩; exact pillai_isBorelNormalBase_of_forall_simplyNormal hb h

/-- Finite-word asymptotic frequency characterization of Borel base-`b` normality. -/
theorem isBorelNormalBase_iff_wordCount (b : ℕ) (x : ℝ) :
    IsBorelNormalBase b x ↔
      1 < b ∧
        ∀ k : ℕ, 0 < k → ∀ w : Fin k → Fin b,
          Tendsto (fun N : ℕ ↦ (Real.wordCount b x w N : ℝ) / (N : ℝ)) atTop
            (nhds ((b : ℝ)⁻¹ ^ k)) := by
  constructor
  · intro hx; exact ⟨hx.one_lt, fun k _ w ↦ hx.tendsto_wordCount_div w⟩
  · rintro ⟨hb, hw⟩; have : NeZero b := ⟨by omega⟩; rw [isBorelNormalBase_iff_real]
    refine isNormalInBase_of_isNormalWordSeq_aux hb
      ((PaperLib.Nat.isNormalWordSeq_iff _).mpr fun k hk w ↦ (hw k hk w).congr fun N ↦ ?_)
    rw [Real.wordCount_eq_card_digits, PaperLib.Nat.subwordCount_def]

/-- Finite-word frequency characterization of Borel base-`b` normality for `1 < b`. -/
theorem isBorelNormalBase_iff_wordCount_of_one_lt {b : ℕ} (hb : 1 < b) (x : ℝ) :
    IsBorelNormalBase b x ↔
      ∀ k : ℕ, 0 < k → ∀ w : Fin k → Fin b,
        Tendsto (fun N : ℕ ↦ (Real.wordCount b x w N : ℝ) / (N : ℝ)) atTop
          (nhds ((b : ℝ)⁻¹ ^ k)) := by
  rw [isBorelNormalBase_iff_wordCount, and_iff_right hb]

end Pillai

/-! ### 4. Borel's Measure-One Normality Theorem -/

section BorelTheorem

/-- Explicit `O(n⁻²)` Lebesgue tail bound on `[0, 1)` for digit-count deviations. -/
theorem volume_Ico_digitCount_deviation_le {b : ℕ} [NeZero b] (hb : 1 < b) (d : Fin b)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n) :
    volume {x ∈ Set.Ico (0 : ℝ) 1 | ε * (n : ℝ) ≤
        |(((Finset.range n).filter fun i ↦ Real.digits x b i = d).card : ℝ) - (n : ℝ) / (b : ℝ)|} ≤
      ENNReal.ofReal (3 / (ε ^ 4 * (n : ℝ) ^ 2)) := by
  let P : Finset ℕ := (Finset.range (n + 1)).filter fun p ↦ ε * n ≤ |(p : ℝ) - (n : ℝ) / b|
  let L : ℕ → Set ℝ := fun p ↦
    {x ∈ Set.Ico (0 : ℝ) 1 | ((Finset.range n).filter fun i ↦ Real.digits x b i = d).card = p}
  let W : ℕ → Finset (Fin n → Fin b) := fun p ↦
    Finset.univ.filter fun w : Fin n → Fin b ↦ (Finset.univ.filter fun i : Fin n ↦ w i = d).card = p
  have hset : {x ∈ Set.Ico (0 : ℝ) 1 | ε * (n : ℝ) ≤ |(((Finset.range n).filter fun i ↦
        Real.digits x b i = d).card : ℝ) - (n : ℝ) / (b : ℝ)|} = ⋃ p ∈ P, L p := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, P, L, Finset.mem_filter]
    exact ⟨fun ⟨hx, hdev⟩ ↦ ⟨_, ⟨Finset.mem_range.mpr (((Finset.card_filter_le _ _).trans_eq
      (Finset.card_range n)).trans_lt (Nat.lt_succ_self n)), hdev⟩, hx, rfl⟩,
      fun ⟨_, ⟨_, hp⟩, hx, hcard⟩ ↦ ⟨hx, hcard ▸ hp⟩⟩
  have hdisj : (P : Set ℕ).PairwiseDisjoint L :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have hvol : ∀ p ∈ P, volume (L p) = ENNReal.ofReal (((W p).card : ℝ) / (b : ℝ) ^ n) := fun p _ ↦
    by rw [Real.volume_Ico_digit_count_eq hb d n p, Fin.card_filter_count_eq hb d n p]; congr 1
       rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hb.le, Nat.cast_one]
  have hmarkov : (∑ p ∈ P, ((W p).card : ℝ)) * (ε * (n : ℝ)) ^ 4 ≤ ∑ w : Fin n → Fin b,
      (((Finset.univ.filter fun i : Fin n ↦ w i = d).card : ℝ) - (n : ℝ) / (b : ℝ)) ^ 4 := by
    have hdisjW : (P : Set ℕ).PairwiseDisjoint W := fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr
      fun _ h1 h2 ↦ hne (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
    have hs1 : (∑ p ∈ P, ((W p).card : ℝ)) * (ε * (n : ℝ)) ^ 4 = ∑ p ∈ P, ∑ _w ∈ W p, (ε * n) ^ 4 :=
      by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
    have hs2 : ∑ p ∈ P, ∑ _w ∈ W p, (ε * (n : ℝ)) ^ 4 ≤ ∑ p ∈ P, ∑ w ∈ W p,
        (((Finset.univ.filter fun i : Fin n ↦ w i = d).card : ℝ) - (n : ℝ) / (b : ℝ)) ^ 4 :=
      Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun w hw ↦
        (pow_le_pow_left₀ (by positivity : 0 ≤ ε * (n : ℝ)) (Finset.mem_filter.mp hp).2 4).trans_eq
          (by rw [(Finset.mem_filter.mp hw).2, show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs,
            ← pow_mul])
    refine (hs1.trans_le hs2).trans ?_
    rw [← Finset.sum_biUnion hdisjW]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
      Even.pow_nonneg (by decide) _
  rw [hset, MeasureTheory.measure_biUnion_finset hdisj
      fun p _ ↦ Real.measurableSet_Ico_digit_count_eq d n p, Finset.sum_congr rfl hvol,
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← Finset.sum_div]
  exact ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr
    (hmarkov.trans (sum_digitDeviation_pow_four_le (by omega) d n))) (by positivity)).trans_eq
      (by field_simp [(by positivity : (0 : ℝ) < (b : ℝ) ^ n).ne', hε.ne',
        (Nat.cast_pos.mpr hn).ne']))

/-- Borel–Cantelli proof of a.e. simple normality on `[0, 1)` for `1 < b`. -/
theorem ae_restrict_Ico_isSimplyNormalBase_borelCantelli {b : ℕ} (hb : 1 < b) :
    ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), IsSimplyNormalBase b x := by
  have : NeZero b := ⟨by omega⟩; let μ : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  have hsingle : ∀ (d : Fin b) (m : ℕ), ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,
      |((Real.digitCount b x (d : ℕ) n : ℝ) / (n : ℝ)) - 1 / (b : ℝ)| < 1 / ((m : ℝ) + 1) := by
    intro d m; let ε : ℝ := 1 / ((m : ℝ) + 1); have hε : 0 < ε := by positivity
    let E : ℕ → Set ℝ := fun n ↦ if n = 0 then ∅ else {x ∈ Set.Ico (0 : ℝ) 1 | ε * (n : ℝ) ≤
      |(((Finset.range n).filter fun i ↦ Real.digits x b i = d).card : ℝ) - (n : ℝ) / (b : ℝ)|}
    have hμ_le : ∀ n : ℕ, μ (E n) ≤ ENNReal.ofReal (3 / (ε ^ 4 * (n : ℝ) ^ 2)) := by
      rintro (_ | k); · simp [E]
      have hsub : E (k + 1) ⊆ Set.Ico 0 1 := fun _ hx ↦ by
        simp only [E, Nat.succ_ne_zero, ↓reduceIte] at hx; exact hx.1
      dsimp only [μ]; rw [Measure.restrict_apply' measurableSet_Ico, Set.inter_eq_left.mpr hsub]
      simpa only [E, Nat.succ_ne_zero, ↓reduceIte] using
        volume_Ico_digitCount_deviation_le hb d hε (Nat.succ_pos k)
    have hsum_real : Summable (fun n : ℕ ↦ 3 / (ε ^ 4 * (n : ℝ) ^ 2)) :=
      ((by simpa only [Nat.cast_ofNat] using Real.summable_nat_pow_inv.mpr one_lt_two :
        Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℕ))⁻¹).mul_left (3 / ε ^ 4)).congr fun n ↦ by ring
    have hae_not : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, x ∉ E n := by
      rw [ae_iff, show {x : ℝ | ¬ ∀ᶠ n : ℕ in atTop, x ∉ E n} = limsup E atTop by
        ext x; simp [Filter.limsup_eq_iInf_iSup_of_nat]]
      exact MeasureTheory.measure_limsup_atTop_eq_zero
        (ne_top_of_le_ne_top hsum_real.tsum_ofReal_ne_top (tsum_le_tsum hμ_le))
    filter_upwards [hae_not, ae_restrict_mem measurableSet_Ico] with x hx_ev hxIco
    filter_upwards [hx_ev, eventually_ge_atTop 1] with n hn_not hn_pos
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hlt : |(((Finset.range n).filter fun i ↦ Real.digits x b i = d).card : ℝ) -
        (n : ℝ) / (b : ℝ)| < ε * (n : ℝ) := lt_of_not_ge fun hge ↦ hn_not (by
      dsimp only [E]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]; exact ⟨hxIco, hge⟩)
    rwa [Real.digitCount_Ico_eq hxIco d n, show (((Finset.range n).filter fun i ↦
        Real.digits x b i = d).card : ℝ) / (n : ℝ) - 1 / (b : ℝ) = ((((Finset.range n).filter
        fun i ↦ Real.digits x b i = d).card : ℝ) - (n : ℝ) / (b : ℝ)) / (n : ℝ) by
      field_simp [hnpos.ne'], abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
  filter_upwards [ae_all_iff.mpr fun d ↦ ae_all_iff.mpr fun m ↦ hsingle d m] with x hx
  rw [isSimplyNormalBase_iff_fin hb]; intro d; rw [Metric.tendsto_atTop]; intro δ hδ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ; obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hx d m)
  exact ⟨N₀, fun N hN ↦ (Real.dist_eq _ _).trans_lt ((hN₀ N hN).trans hm)⟩

/-- Almost every `x ∈ [0, 1)` is Borel normal in a fixed base `b ≥ 2`. -/
theorem ae_restrict_Ico_isBorelNormalBase {b : ℕ} (hb : 2 ≤ b) :
    ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), IsBorelNormalBase b x := by
  refine (ae_all_iff.mpr fun k ↦ ?_).mono fun _ hx ↦
    pillai_isBorelNormalBase_of_forall_simplyNormal (by omega) hx
  by_cases hk : 0 < k
  · exact (ae_restrict_Ico_isSimplyNormalBase_borelCantelli
      (Nat.one_lt_pow hk.ne' (by omega) : 1 < b ^ k)).mono fun _ hx _ ↦ hx
  · exact Eventually.of_forall fun _ h ↦ (hk h).elim

/-- **Borel's Theorem (`[0, 1)`)**: a.e. `x ∈ [0, 1)` is normal in every base `b ≥ 2`. -/
theorem borel_almostEveryReal_normalAllBases :
    ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), ∀ b : ℕ, 2 ≤ b → IsBorelNormalBase b x := by
  rw [ae_all_iff]; intro b; by_cases hb : 2 ≤ b
  · exact (ae_restrict_Ico_isBorelNormalBase hb).mono fun _ hx _ ↦ hx
  · exact Eventually.of_forall fun _ h ↦ (hb h).elim

/-- **Borel's Theorem (`ℝ`)**: a.e. `x : ℝ` is normal in every base `b ≥ 2`. -/
theorem borel_almostEveryReal_normalAllBases_univ :
    ∀ᵐ x ∂(volume : Measure ℝ), ∀ b : ℕ, 2 ≤ b → IsBorelNormalBase b x := by
  let E : Set ℝ := {x : ℝ | ¬ ∀ b : ℕ, 2 ≤ b → IsBorelNormalBase b x}
  have hIco : volume (E ∩ Set.Ico (0 : ℝ) 1) = 0 := by
    simpa only [ae_iff, Measure.restrict_apply' measurableSet_Ico] using
      borel_almostEveryReal_normalAllBases
  have hsub : E ⊆ ⋃ z : ℤ, (fun y : ℝ ↦ y + (z : ℝ)) '' (E ∩ Set.Ico (0 : ℝ) 1) :=
    fun x hx ↦ Set.mem_iUnion.mpr ⟨⌊x⌋, Int.fract x, ⟨fun hnorm ↦ hx fun b hb ↦ by
      rw [← Int.fract_add_floor x, isBorelNormalBase_add_intCast_iff]; exact hnorm b hb,
      Int.fract_nonneg x, Int.fract_lt_one x⟩, Int.fract_add_floor x⟩
  rw [ae_iff]; exact measure_mono_null hsub (measure_iUnion_null fun z ↦ by
    rw [Set.image_add_right, measure_preimage_add_right]; exact hIco)

/-- Borel's normal number theorem in terms of `Real.IsAbsolutelyNormal` on `[0, 1)`. -/
theorem borel_almostEveryReal_isAbsolutelyNormal_Ico :
    ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), Real.IsAbsolutelyNormal x :=
  borel_almostEveryReal_normalAllBases.mono fun x hx ↦ (isBorelAbsolutelyNormal_iff x).mpr hx

/-- Borel's normal number theorem in terms of `Real.IsAbsolutelyNormal` on `ℝ`. -/
theorem borel_almostEveryReal_isAbsolutelyNormal :
    ∀ᵐ x ∂(volume : Measure ℝ), Real.IsAbsolutelyNormal x :=
  borel_almostEveryReal_normalAllBases_univ.mono fun x hx ↦ (isBorelAbsolutelyNormal_iff x).mpr hx

end BorelTheorem

/-! ### 5. Wall's Theorem and Weyl's Criterion -/

section WallAndWeyl

/-- **Wall's Theorem (1949)**: `IsBorelNormalBase b x` iff `(b ^ n * x)` is u.d. mod 1. -/
theorem wallTheorem_normal_iff_bPowX_equidistributed {b : ℕ} (hb : 2 ≤ b) (x : ℝ) :
    IsBorelNormalBase b x ↔ Real.IsEquidistributedModOne (fun n : ℕ ↦ (b : ℝ) ^ n * x) := by
  classical
  have : NeZero b := ⟨by omega⟩; have hb1 : 1 < b := by omega
  constructor
  · intro hx; rw [Real.isEquidistributedModOne_iff_Ico]; intro a c ha hac hc
    have hc0 : 0 ≤ c := ha.trans hac.le
    let P : ℕ → Prop := fun n ↦ a ≤ Int.fract ((b : ℝ) ^ n * x) ∧ Int.fract ((b : ℝ) ^ n * x) < c
    suffices hr : Tendsto (fun N : ℕ ↦ (((Finset.range N).filter P).card : ℝ) / (N : ℝ))
        atTop (nhds (c - a)) by
      simpa only [sub_sub_cancel, sub_zero] using hr.sub (tendsto_card_filter_range_sub_Icc P)
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨L, hL⟩ := eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hb1 : (1 : ℝ) < (b : ℝ)))).eventually
        (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4)))
    let M : ℕ := b ^ L; have hM : (0 : ℝ) < (M : ℝ) := by positivity
    have h1M : 1 / (M : ℝ) < ε / 4 := by
      simpa only [inv_pow, Nat.cast_pow, one_div, M] using hL L le_rfl
    have h2M : 2 / (M : ℝ) < ε / 2 := by linarith [show 2 / (M : ℝ) = 2 * (1 / (M : ℝ)) by ring]
    let wOf : Fin M → Fin L → Fin b := fun k ↦ (Fin.radixBlockEquiv b L).symm k
    let J_in : Finset (Fin M) := Finset.univ.filter fun k ↦
      a ≤ (k.1 : ℝ) / M ∧ ((k.1 : ℝ) + 1) / M ≤ c
    let J_out : Finset (Fin M) := Finset.univ.filter fun k ↦
      (k.1 : ℝ) / M < c ∧ a < ((k.1 : ℝ) + 1) / M
    have hJin : c - a - 2 / (M : ℝ) ≤ (J_in.card : ℝ) / (M : ℝ) := by
      let k₁ := ⌊a * (M : ℝ)⌋₊ + 1; let k₂ := ⌊c * (M : ℝ)⌋₊
      have hk2le := Nat.floor_le (by positivity : 0 ≤ c * (M : ℝ))
      have hc : k₂ - k₁ ≤ J_in.card := by
        simpa [Nat.card_Ico, Finset.card_image_of_injective J_in Fin.val_injective] using
          Finset.card_le_card (s := Finset.Ico k₁ k₂) (t := J_in.image Fin.val) fun k hk ↦ by
            rw [Finset.mem_Ico] at hk
            exact Finset.mem_image.mpr ⟨⟨k, Nat.cast_lt.mp ((Nat.cast_lt.mpr hk.2).trans_le
              (hk2le.trans (by nlinarith)))⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (le_div_iff₀ hM).mpr ((Nat.lt_floor_add_one (a * M)).trans_le
                  (by exact_mod_cast hk.1)).le, (div_le_iff₀ hM).mpr ((by exact_mod_cast hk.2 :
                  (k : ℝ) + 1 ≤ k₂).trans hk2le)⟩, rfl⟩
      have hcR : (k₂ : ℝ) - (k₁ : ℝ) ≤ (J_in.card : ℝ) := by
        rcases le_or_gt k₁ k₂ with hle | hgt
        · rw [← Nat.cast_sub hle]; exact_mod_cast hc
        · linarith [show (k₂ : ℝ) < k₁ from Nat.cast_lt.mpr hgt]
      refine (mul_le_mul_iff_right₀ hM).mp ?_
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ hM.ne', mul_div_cancel₀ _ hM.ne']
      push_cast [k₁] at hcR
      linarith [Nat.floor_le (by positivity : 0 ≤ a * M), Nat.lt_floor_add_one (c * M)]
    have hJout : (J_out.card : ℝ) / (M : ℝ) ≤ c - a + 2 / (M : ℝ) := by
      let k₁ := ⌊a * (M : ℝ)⌋₊; let k₂ := ⌊c * (M : ℝ)⌋₊ + 1
      have hc : J_out.card ≤ k₂ - k₁ := by
        simpa [Nat.card_Ico, Finset.card_image_of_injective J_out Fin.val_injective] using
          Finset.card_le_card (s := J_out.image Fin.val) (t := Finset.Ico k₁ k₂) fun k hk ↦ by
            obtain ⟨k', hm, rfl⟩ := Finset.mem_image.mp hk; rw [Finset.mem_filter] at hm
            exact Finset.mem_Ico.mpr ⟨Nat.le_of_lt_succ (Nat.cast_lt.mp (by
              push_cast [k₁]; exact (Nat.floor_le (by positivity : 0 ≤ a * M)).trans_lt
                ((lt_div_iff₀ hM).mp hm.2.2))), Nat.cast_lt.mp (by
              push_cast [k₂]; exact ((div_lt_iff₀ hM).mp hm.2.1).trans
                (Nat.lt_floor_add_one (c * M)))⟩
      have hcR : (J_out.card : ℝ) ≤ (k₂ : ℝ) - (k₁ : ℝ) := by
        rw [← Nat.cast_sub ((Nat.floor_mono (by nlinarith)).trans (Nat.le_succ _))]
        exact_mod_cast hc
      refine (div_le_iff₀ hM).mpr ?_; rw [add_mul, sub_mul, div_mul_cancel₀ _ hM.ne']
      push_cast [k₂] at hcR
      linarith [Nat.lt_floor_add_one (a * M), Nat.floor_le (by positivity : 0 ≤ c * M)]
    have hcyl : ∀ k : Fin M, Real.radixCylinder b (wOf k) =
        Set.Ico ((k.1 : ℝ) / M) (((k.1 : ℝ) + 1) / M) := fun k ↦ by
      rw [Real.radixCylinder_eq_Ico, show (Fin.radixBlockToNat (wOf k) : ℝ) = (k.1 : ℝ) by
        have := Fin.val_radixBlockEquiv_apply b L (wOf k)
        rw [Equiv.apply_symm_apply] at this; exact_mod_cast this.symm]; dsimp [M]; rw [Nat.cast_pow]
    have hmem : ∀ (n : ℕ) (k : Fin M), (∀ t : Fin L, Real.digits (Int.fract x) b (n + t.1) =
        wOf k t) ↔ Int.fract ((b : ℝ) ^ n * x) ∈ Real.radixCylinder b (wOf k) := fun n k ↦ by
      rw [Real.mem_radixCylinder_iff, and_iff_right ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩]
      exact forall_congr' fun t ↦ by rw [Real.digits_fract_pow_mul hb1 x n t.1, add_comm t.1 n]
    have hcnt : ∀ N : ℕ, ∑ k ∈ J_in, Real.wordCount b x (wOf k) N ≤
        ((Finset.range N).filter P).card ∧ ((Finset.range N).filter P).card ≤
          ∑ k ∈ J_out, Real.wordCount b x (wOf k) N := fun N ↦ by
      let S : Fin M → Finset ℕ := fun k ↦ (Finset.range N).filter fun n ↦
        ∀ t : Fin L, Real.digits (Int.fract x) b (n + t.1) = wOf k t
      have hcard_eq : ∀ J : Finset (Fin M),
          (J.biUnion S).card = ∑ k ∈ J, Real.wordCount b x (wOf k) N := fun J ↦ by
        rw [Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ hne
          ((Fin.radixBlockEquiv b L).symm.injective (funext fun t ↦
            ((Finset.mem_filter.mp h1).2 t).symm.trans ((Finset.mem_filter.mp h2).2 t)))]
        exact Finset.sum_congr rfl fun k _ ↦
          (Real.wordCount_eq_card_digits (α := x) (w := wOf k) N).symm
      refine ⟨(hcard_eq J_in) ▸ Finset.card_le_card fun n hn ↦ ?_,
          (Finset.card_le_card fun n hn ↦ ?_).trans_eq (hcard_eq J_out)⟩
      · obtain ⟨k, hk, hnS⟩ := Finset.mem_biUnion.mp hn; rw [Finset.mem_filter] at hk hnS ⊢
        have hy := (hmem n k).mp hnS.2; rw [hcyl k, Set.mem_Ico] at hy
        exact ⟨hnS.1, hk.2.1.trans hy.1, hy.2.trans_le hk.2.2⟩
      · rw [Finset.mem_filter] at hn
        let k : Fin M := Fin.radixBlockEquiv b L fun t : Fin L ↦
          Real.digits (Int.fract ((b : ℝ) ^ n * x)) b t.1
        have hnS : n ∈ S k := Finset.mem_filter.mpr ⟨hn.1, fun t ↦ by
          rw [← show Real.digits (Int.fract ((b : ℝ) ^ n * x)) b t.1 = wOf k t from by
            dsimp [wOf, k]; rw [Equiv.symm_apply_apply],
            Real.digits_fract_pow_mul hb1 x n t.1, add_comm t.1 n]⟩
        have hy := (hmem n k).mp (Finset.mem_filter.mp hnS).2; rw [hcyl k] at hy
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hy.1.trans_lt hn.2.2, hn.2.1.trans_lt hy.2⟩, hnS⟩
    have hsum : ∀ J : Finset (Fin M), Tendsto (fun N : ℕ ↦ ∑ k ∈ J,
        (Real.wordCount b x (wOf k) N : ℝ) / N) atTop (nhds ((J.card : ℝ) / M)) := fun J ↦ by
      have ht := tendsto_finsetSum J fun k _ ↦ hx.tendsto_wordCount_div (wOf k)
      rwa [show ∑ _k ∈ J, (b : ℝ)⁻¹ ^ L = (J.card : ℝ) / M by
        rw [Finset.sum_const, nsmul_eq_mul, inv_pow, ← Nat.cast_pow]; dsimp [M]; ring] at ht
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hsum J_in) (ε / 2) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hsum J_out) (ε / 2) (by positivity)
    refine ⟨max 1 (max N₁ N₂), fun N hN ↦ ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_left _ _) hN)
    have hlo : ∑ k ∈ J_in, (Real.wordCount b x (wOf k) N : ℝ) / N ≤
        (((Finset.range N).filter P).card : ℝ) / N := (Finset.sum_div J_in _ (N : ℝ)).symm.trans_le
      (div_le_div_of_nonneg_right (by exact_mod_cast (hcnt N).1) hNpos.le)
    have hhi : (((Finset.range N).filter P).card : ℝ) / N ≤
        ∑ k ∈ J_out, (Real.wordCount b x (wOf k) N : ℝ) / N :=
      (div_le_div_of_nonneg_right (by exact_mod_cast (hcnt N).2) hNpos.le).trans_eq
        (Finset.sum_div J_out _ (N : ℝ))
    have hin := hN₁ N (by omega); have hout := hN₂ N (by omega)
    rw [Real.dist_eq, abs_lt] at hin hout; rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · intro heq; rw [isBorelNormalBase_iff_real]
    exact isNormalInBase_of_isNormalWordSeq_aux hb1 ((PaperLib.Nat.isNormalWordSeq_iff _).mpr
      fun k _ w ↦ tendsto_subwordCount_of_isEquidistributedModOne_pow hb1 heq w)

/-- **Wall–Weyl Criterion**: `IsBorelNormalBase b x` iff all Weyl sums converge to `0`. -/
theorem wallTheorem_normal_iff_weylSum_tendsto {b : ℕ} (hb : 2 ≤ b) (x : ℝ) :
    IsBorelNormalBase b x ↔
      ∀ h : ℕ, 1 ≤ h → Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ *
          ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * x)))
        atTop (nhds 0) :=
  (wallTheorem_normal_iff_bPowX_equidistributed hb x).trans
    (Real.isEquidistributedModOne_iff_tendsto_stdExp (fun n : ℕ ↦ (b : ℝ) ^ n * x))

/-- Signed-integer frequency form of the Wall–Weyl criterion for Borel base-`b` normality. -/
theorem wallTheorem_normal_iff_weylSum_tendsto_int {b : ℕ} (hb : 2 ≤ b) (x : ℝ) :
    IsBorelNormalBase b x ↔
      ∀ h : ℤ, h ≠ 0 → Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ *
          ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * ((b : ℝ) ^ n * x)))
        atTop (nhds 0) :=
  (wallTheorem_normal_iff_bPowX_equidistributed hb x).trans
    (Real.isEquidistributedModOne_iff_tendsto_stdExp_int (fun n : ℕ ↦ (b : ℝ) ^ n * x))

/-- Continuous `1`-periodic observable characterization of Borel base-`b` normality. -/
theorem wallTheorem_normal_iff_forall_periodic {b : ℕ} (hb : 2 ≤ b) (x : ℝ) :
    IsBorelNormalBase b x ↔
      ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f 1 →
        Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f ((b : ℝ) ^ n * x))
          atTop (nhds (∫ t in (0 : ℝ)..1, f t)) :=
  (wallTheorem_normal_iff_bPowX_equidistributed hb x).trans
    (Real.isEquidistributedModOne_iff_forall_periodic (fun n : ℕ ↦ (b : ℝ) ^ n * x))

end WallAndWeyl

/-! ### 6. Champernowne's Constant, Explicit Prefixes, and Separation Witnesses -/

section ChampernowneAndWitnesses

/-- Base-`b` Champernowne constant (`b ≥ 2`), concatenating base-`b` digits of `1, 2, 3, ...`. -/
noncomputable def champernowneConstant (b : ℕ) (hb : 2 ≤ b) : ℝ :=
  Real.ofDigits (PaperLib.Nat.champernowneSeq b hb)

private lemma champernowneSeq_eq_getD (b : ℕ) (hb : 2 ≤ b) (t : ℕ) :
    PaperLib.Nat.champernowneSeq b hb t =
      ⟨((List.range (t + 1)).flatMap fun m ↦ (Nat.digits b (m + 1)).reverse).getD t 0 % b,
        Nat.mod_lt _ (by omega)⟩ := by
  let g : ℕ → Fin b := fun d ↦ ⟨d % b, Nat.mod_lt d (by omega)⟩
  let l : List ℕ := (List.range (t + 1)).flatMap fun m ↦ (Nat.digits b (m + 1)).reverse
  have hpre : PaperLib.Nat.champernownePrefix b hb (t + 1) = l.map g := by
    rw [PaperLib.Nat.champernownePrefix_def]; dsimp [l]
    induction List.range (t + 1) with
    | nil => rfl
    | cons _ _ ih => simp only [List.flatMap_cons, List.map_append]; rw [← ih]; rfl
  have hlen : t < l.length := by
    simpa [hpre] using Nat.lt_of_lt_of_le (Nat.lt_succ_self t)
      (PaperLib.Nat.le_length_champernownePrefix b hb (t + 1))
  rw [PaperLib.Nat.champernowneSeq_def, show (PaperLib.Nat.champernownePrefix b hb (t + 1))[t]'(by
      simpa [hpre] using hlen) = (l.map g)[t]'(by simpa using hlen) by simp [hpre],
    List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]; rfl

private lemma isProperDigits_champernowneSeq (b : ℕ) (hb : 2 ≤ b) :
    Real.IsProperDigits (PaperLib.Nat.champernowneSeq b hb) := fun N ↦ by
  obtain ⟨i, hi, hm⟩ := PaperLib.Nat.exists_ge_subword_champernowneSeq hb
    (fun _ : Fin 1 ↦ ⟨0, by omega⟩) N
  have h0 := hm 0; simp only [Fin.val_zero, add_zero] at h0
  exact ⟨i, hi, by rw [h0]; dsimp; omega⟩

private lemma digits_champernowneConstant_eq_champernowneSeq (b : ℕ) [NeZero b] (hb : 2 ≤ b) :
    Real.digits (champernowneConstant b hb) b = PaperLib.Nat.champernowneSeq b hb :=
  Real.digits_ofDigits_of_isProperDigits (by omega) (isProperDigits_champernowneSeq b hb)

/-- Definitional expansion of `champernowneConstant b hb` via concatenated digits. -/
theorem champernowneConstant_def (b : ℕ) (hb : 2 ≤ b) :
    champernowneConstant b hb = Real.ofDigits (fun t : ℕ ↦
      (⟨((List.range (t + 1)).flatMap fun m ↦ (Nat.digits b (m + 1)).reverse).getD t 0 % b,
        Nat.mod_lt _ (by omega)⟩ : Fin b)) := by
  rw [champernowneConstant]; congr 1; ext t; exact congrArg Fin.val (champernowneSeq_eq_getD b hb t)

/-- Greedy base-`b` fractional digits of `champernowneConstant b hb`. -/
theorem digits_champernowneConstant (b : ℕ) [NeZero b] (hb : 2 ≤ b) :
    Real.digits (champernowneConstant b hb) b = fun t : ℕ ↦
      (⟨((List.range (t + 1)).flatMap fun m ↦ (Nat.digits b (m + 1)).reverse).getD t 0 % b,
        Nat.mod_lt _ (by omega)⟩ : Fin b) := by
  rw [digits_champernowneConstant_eq_champernowneSeq b hb]
  ext t; exact congrArg Fin.val (champernowneSeq_eq_getD b hb t)

/-- For every integer base `b ≥ 2`, `champernowneConstant b hb` is strictly positive. -/
theorem champernowneConstant_pos (b : ℕ) (hb : 2 ≤ b) : 0 < champernowneConstant b hb := by
  have h1 : (PaperLib.Nat.champernowneSeq b hb 0 : ℕ) = 1 := by
    have hseq := PaperLib.Nat.champernowneSeq_add_length_eq_msbDigits_getElem b hb 0 0 (by
      rw [PaperLib.Nat.length_msbDigits, Nat.length_digits b 1 (by omega) one_ne_zero]; omega)
    simp only [PaperLib.Nat.champernownePrefix_zero, List.length_nil, zero_add] at hseq
    simp [hseq, PaperLib.Nat.msbDigits_def, Nat.digits_of_lt b 1 one_ne_zero (by omega),
      Nat.mod_eq_of_lt hb]
  have hterm : (0 : ℝ) < Real.ofDigitsTerm (PaperLib.Nat.champernowneSeq b hb) 0 := by
    simp [Real.ofDigitsTerm, h1]; omega
  rw [champernowneConstant]; exact hterm.trans_le
    (by simpa using Real.sum_ofDigitsTerm_le_ofDigits (PaperLib.Nat.champernowneSeq b hb) 1)

/-- For every integer base `b ≥ 2`, `champernowneConstant b hb` is strictly less than `1`. -/
theorem champernowneConstant_lt_one (b : ℕ) (hb : 2 ≤ b) : champernowneConstant b hb < 1 :=
  ((isProperDigits_champernowneSeq b hb).ofDigits_mem_Ico (by omega)).2

/-- For every integer base `b ≥ 2`, `champernowneConstant b hb` belongs to `(0, 1)`. -/
theorem champernowneConstant_mem_Ioo {b : ℕ} (hb : 2 ≤ b) :
    champernowneConstant b hb ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨champernowneConstant_pos b hb, champernowneConstant_lt_one b hb⟩

/-- **Champernowne's Theorem (1933)**: `champernowneConstant b hb` is Borel normal in base `b`. -/
theorem champernowneConstant_isNormalBase {b : ℕ} (hb : 2 ≤ b) :
    IsBorelNormalBase b (champernowneConstant b hb) := by
  have : NeZero b := ⟨by omega⟩; rw [isBorelNormalBase_iff_real]
  refine isNormalInBase_of_isNormalWordSeq_aux (by omega) ?_
  have hm := champernowneConstant_mem_Ioo hb
  rw [Int.fract_eq_self.mpr ⟨hm.1.le, hm.2⟩, digits_champernowneConstant_eq_champernowneSeq b hb]
  exact PaperLib.Nat.isNormalWordSeq_champernowneSeq hb

/-- For every integer base `b ≥ 2`, `champernowneConstant b hb` is irrational. -/
theorem champernowneConstant_irrational {b : ℕ} (hb : 2 ≤ b) :
    Irrational (champernowneConstant b hb) :=
  fun ⟨q, hq⟩ ↦ not_isBorelNormalBase_of_rat ⟨q, hq⟩ (champernowneConstant_isNormalBase hb)

/-- Equidistribution modulo one of `n ↦ (b : ℝ) ^ n * champernowneConstant b hb`. -/
theorem champernowneConstant_isEquidistributedModOne {b : ℕ} (hb : 2 ≤ b) :
    Real.IsEquidistributedModOne (fun n : ℕ ↦ (b : ℝ) ^ n * champernowneConstant b hb) :=
  (wallTheorem_normal_iff_bPowX_equidistributed hb _).mp (champernowneConstant_isNormalBase hb)

/-- The decimal Champernowne constant `C₁₀` is Borel normal in base `10`. -/
theorem champernowneConstant_ten_isNormalBase :
    IsBorelNormalBase 10 (champernowneConstant 10 (by decide)) :=
  champernowneConstant_isNormalBase _

/-- The binary Champernowne constant `C₂` is Borel normal in base `2`. -/
theorem champernowneConstant_two_isNormalBase :
    IsBorelNormalBase 2 (champernowneConstant 2 (by decide)) := champernowneConstant_isNormalBase _

/-- Initial `13` decimal digits of `champernowneConstant 10`. -/
theorem champernowneConstant_ten_digits_prefix :
    (List.range 13).map (Real.digits (champernowneConstant 10 (by decide)) 10) =
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 1, 0, 1, 1] := by
  rw [digits_champernowneConstant_eq_champernowneSeq]
  exact PaperLib.Nat.champernowneSeq_ten_values

/-- Initial `8` binary digits of `champernowneConstant 2`. -/
theorem champernowneConstant_two_digits_prefix :
    (List.range 8).map (Real.digits (champernowneConstant 2 (by decide)) 2) =
      [1, 1, 0, 1, 1, 1, 0, 0] := by
  rw [digits_champernowneConstant_eq_champernowneSeq]
  exact PaperLib.Nat.champernowneSeq_two_values

/-- Non-vacuity witness: existence of a base-`b` Borel normal number in `(0, 1)`. -/
theorem exists_isBorelNormalBase_Ioo {b : ℕ} (hb : 2 ≤ b) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, IsBorelNormalBase b x :=
  ⟨champernowneConstant b hb, champernowneConstant_mem_Ioo hb, champernowneConstant_isNormalBase hb⟩

/-- Non-vacuity witness: there exists `x ∈ (0, 1)` Borel normal in every integer base `b ≥ 2`. -/
theorem exists_isAbsolutelyNormal_Ioo :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, ∀ b : ℕ, 2 ≤ b → IsBorelNormalBase b x := by
  have : NeBot (ae (volume.restrict (Set.Ico (0 : ℝ) 1))) := ae_neBot.mpr fun h0 ↦ by
    have h1 : (volume.restrict (Set.Ico (0 : ℝ) 1)) Set.univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ, Real.volume_Ico] at h1; norm_num at h1
  have hne0 : ∀ᵐ x ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), x ≠ 0 := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ico]
    exact measure_mono_null (fun x hx ↦ by simpa using hx.1) Real.volume_singleton
  exact ((ae_restrict_mem measurableSet_Ico).and (hne0.and borel_almostEveryReal_normalAllBases)
    |>.mono fun _ ⟨hx, h0, hb⟩ ↦ ⟨⟨lt_of_le_of_ne hx.1 h0.symm, hx.2⟩, hb⟩).exists

/-- Sharpness witness: `1 / 3` is simply normal in base `2`. -/
theorem one_third_isSimplyNormalBase_two :
    IsSimplyNormalBase 2 (1 / 3 : ℝ) := Real.isSimplyNormal_two_one_third

/-- Sharpness witness: `1 / 3` is not Borel normal in base `2`. -/
theorem one_third_not_isBorelNormalBase_two :
    ¬ IsBorelNormalBase 2 (1 / 3 : ℝ) := Real.not_isNormalInBase_two_one_third

/-- Sharpness witness: `1 / 3` is not simply normal in base `4`. -/
theorem one_third_not_isSimplyNormalBase_four :
    ¬ IsSimplyNormalBase 4 (1 / 3 : ℝ) := Real.not_isSimplyNormal_four_one_third

/-- Sharpness witness: `1 / 3` is not simply normal in base `10`. -/
theorem one_third_not_isSimplyNormalBase_ten :
    ¬ IsSimplyNormalBase 10 (1 / 3 : ℝ) := Real.not_isSimplyNormal_ten_one_third

/-- Separation witness: simple normality in base `2` does not imply Borel normality in base `2`. -/
theorem exists_simplyNormalBase_not_borelNormalBase :
    ∃ x : ℝ, IsSimplyNormalBase 2 x ∧ ¬ IsBorelNormalBase 2 x :=
  ⟨1 / 3, one_third_isSimplyNormalBase_two, one_third_not_isBorelNormalBase_two⟩

/-- Separation witness: simple normality in base `2` fails to imply bases `4` or `10`. -/
theorem exists_simplyNormalBase_two_not_four_ten :
    ∃ x : ℝ, IsSimplyNormalBase 2 x ∧ ¬ IsSimplyNormalBase 4 x ∧ ¬ IsSimplyNormalBase 10 x :=
  ⟨1 / 3, one_third_isSimplyNormalBase_two, one_third_not_isSimplyNormalBase_four,
    one_third_not_isSimplyNormalBase_ten⟩

/-- Negative Wall witness: `(b ^ n * q)` is never equidistributed mod `1` for `q : ℚ`. -/
theorem not_isEquidistributedModOne_pow_ratCast {b : ℕ} (hb : 2 ≤ b) (q : ℚ) :
    ¬ Real.IsEquidistributedModOne (fun n : ℕ ↦ (b : ℝ) ^ n * (q : ℝ)) := fun heq ↦
  ratCast_not_isBorelNormalBase b q ((wallTheorem_normal_iff_bPowX_equidistributed hb _).mpr heq)

end ChampernowneAndWitnesses

end PaperLib.NumberTheory.NormalMoreauKakutani

end
