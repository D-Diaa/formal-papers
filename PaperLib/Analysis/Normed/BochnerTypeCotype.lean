/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Analysis.BanachLocalTheory.Kahane
public import PaperLib.SetTheory.Ordinal.CocountableMeasure
public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype

import Mathlib.MeasureTheory.Constructions.UnitInterval
import PaperLib.Analysis.BanachLocalTheory.RBounded
import PaperLib.Analysis.BanachLocalTheory.TypeCotype
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Rademacher Type and Cotype of Bochner `Lp` Spaces (`1 ≤ p < ∞`)

Develops Rademacher type and cotype of vector-valued and scalar Bochner Lebesgue spaces `Lp E p μ`
for `1 ≤ p < ∞`, together with Dieudonné's cocountable probability measure counterexample showing
`IsAtomless` cannot be weakened to `NullSingletonClass` in Hilbert-obstruction theorems, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.MeasureTheory.hasType_bochnerLp`: if `1 ≤ p ≤ 2` and `E` has Rademacher type `p` with
  constant `C`, then `Lp E p μ` has Rademacher type `p` with constant `C`.
- `PaperLib.MeasureTheory.hasCotype_bochnerLp`: if `2 ≤ p < ∞` and `E` has Rademacher cotype `p`
  with constant `C`, then `Lp E p μ` has Rademacher cotype `p` with constant
  `√2 * C * khintchineUpperConst p.toReal`.
- `PaperLib.MeasureTheory.hasType_Lp_of_le_two`, `PaperLib.MeasureTheory.hasType_Lp_of_two_le`,
  `PaperLib.MeasureTheory.hasCotype_Lp_of_le_two`,
  `PaperLib.MeasureTheory.hasCotype_Lp_of_two_le`, `PaperLib.MeasureTheory.hasType_Lp`,
  `PaperLib.MeasureTheory.hasCotype_Lp`, `PaperLib.MeasureTheory.exists_hasType_Lp`,
  `PaperLib.MeasureTheory.exists_hasCotype_Lp`: exact Rademacher type `min p 2` and cotype
  `max p 2` of scalar `Lp 𝕜 p μ` (`𝕜 ∈ {ℝ, ℂ}`, `1 ≤ p < ∞`).
- `PaperLib.MeasureTheory.cocountableMeasure_ae_const`,
  `PaperLib.MeasureTheory.cocountableMeasure_L1_isomorphic_real`: `L^1` functions for Dieudonné's
  `cocountableMeasure α` on an uncountable type are almost everywhere constant, yielding
  `L^1(cocountableMeasure α) ≃ₗᵢ[ℝ] ℝ` (Rademacher type `2`) despite `NullSingletonClass` and
  nonvanishing.

## References

- T. Hytönen, J. van Neerven, M. Veraar, and L. Weis, *Analysis in Banach Spaces*, Vol. II,
  Springer, 2016, `doi:10.1007/978-3-319-48520-1`.
- M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Springer, 1991,
  `doi:10.1007/978-3-642-20212-4`.
- J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces II*, Springer, 1979,
  `doi:10.1007/978-3-662-35347-9`.
- U. Haagerup, *The best constants in the Khintchine inequality*, Studia Math. 70 (1981), no. 3,
  231–283, `doi:10.4064/sm-70-3-231-283`.
- A. Adler, A. Rosalsky, and R. L. Taylor, *A weak law for normed weighted sums of random elements
  in Rademacher type `p` Banach spaces*, J. Multivariate Anal. 37 (1991), no. 2, 259–268,
  `doi:10.1016/0047-259x(91)90083-e`.
- J. K. Brooks and N. Dinculeanu, *Weak compactness in spaces of Bochner integrable functions and
  applications*, Adv. Math. 24 (1977), no. 1, 172–188, `doi:10.1016/s0001-8708(77)80017-0`.
- M. M. Day, *Some more uniformly convex spaces*, Bull. Amer. Math. Soc. 47 (1941), no. 6,
  504–507, `doi:10.1090/s0002-9904-1941-07499-9`.

## Tags

Bochner space, Rademacher type, Rademacher cotype, Khintchine inequality, cocountable measure
-/

public section

noncomputable section

open Filter Function MeasureTheory TauCeti Topology
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace PaperLib.MeasureTheory
open PaperLib.BanachLocalTheory

/-! ### Helper lemmas -/

section Helpers

private lemma lp_norm_nonneg {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (f : Lp E p μ) : 0 ≤ ‖f‖ := by
  rw [Lp.norm_def]
  exact ENNReal.toReal_nonneg

private lemma norm_toLp_rpow {E ι : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    {q : ℝ≥0∞} (hq₀ : q ≠ 0) (hq : q ≠ ∞) (g : ι → E) :
    ‖WithLp.toLp q g‖ ^ q.toReal = ∑ i : ι, ‖g i‖ ^ q.toReal := by
  have hpos : 0 < q.toReal := ENNReal.toReal_pos hq₀ hq
  rw [PiLp.norm_eq_sum hpos, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
    one_div_mul_cancel hpos.ne', Real.rpow_one]

private lemma lintegral_enorm_rpow_eq_norm_rpow {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hp : p ≠ ∞) (f : Lp E p μ) :
    ∫⁻ x, ‖(f : α → E) x‖ₑ ^ p.toReal ∂μ = ENNReal.ofReal (‖f‖ ^ p.toReal) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  rw [← ENNReal.ofReal_rpow_of_nonneg (lp_norm_nonneg f) hp_pos.le, Lp.norm_def,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp (Lp.aestronglyMeasurable f),
    ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]

private lemma coeFn_sum_units_smul_lp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} {ι : Type*} [Fintype ι] (ε : ι → ℤˣ) (f : ι → Lp E p μ) :
    (⇑(∑ i : ι, ε i • f i) : α → E) =ᵐ[μ] fun x ↦ ∑ i : ι, ε i • (f i : α → E) x := by
  classical
  have hterm (i : ι) : (⇑(ε i • f i) : α → E) =ᵐ[μ] fun x ↦ ε i • (f i : α → E) x := by
    rcases Int.units_eq_one_or (ε i) with h | h
    · exact Eventually.of_forall fun x ↦ by simp [h]
    · filter_upwards [Lp.coeFn_neg (f i)] with x hx
      rw [h, Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul,
        Units.smul_def, Units.val_neg, Units.val_one, neg_one_smul, hx, Pi.neg_apply]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero E p μ] with x hx
    rw [Finset.sum_empty, Finset.sum_empty, hx, Pi.zero_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (ε a • f a) (∑ i ∈ s, ε i • f i), hterm a, ih] with
      x hadd h1 h2
    rw [hadd, Pi.add_apply, h1, h2, Finset.sum_insert ha]

private lemma enorm_rpow_toReal_eq_ofReal {E : Type*} [SeminormedAddCommGroup E]
    (x : E) {q : ℝ} (hq : 0 ≤ q) : ‖x‖ₑ ^ q = ENNReal.ofReal (‖x‖ ^ q) := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg x) hq, ofReal_norm]

private lemma aemeasurable_units_smul_enorm_rpow {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {n : ℕ} (f : Fin n → Lp E p μ) (q : ℝ) (ε : Fin n → ℤˣ) :
    AEMeasurable (fun x ↦ ‖∑ i : Fin n, ε i • (f i : α → E) x‖ₑ ^ q) μ :=
  (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (continuous_const_smul (ε i)).comp_stronglyMeasurable
      (Lp.stronglyMeasurable (f i))).eNorm.aemeasurable.pow_const q

private lemma ofReal_rademacherMoment_rpow_eq_sum {E : Type*} [SeminormedAddCommGroup E]
    {n : ℕ} (y : Fin n → E) {q : ℝ} (hq : 0 < q) :
    ENNReal.ofReal (rademacherMomentKhintchine q y ^ q) = (Fintype.card (Fin n → ℤˣ) : ℝ≥0∞)⁻¹ *
      ∑ ε : Fin n → ℤˣ, ‖∑ i : Fin n, ε i • y i‖ₑ ^ q := by
  have hcard : (0 : ℝ) < Fintype.card (Fin n → ℤˣ) := Nat.cast_pos.2 Fintype.card_pos
  rw [rademacherMoment_rpow_khintchine hq.ne', Fintype.expect_eq_sum_div_card,
    ENNReal.ofReal_div_of_pos hcard, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ENNReal.div_eq_inv_mul]
  congr 1
  exact Finset.sum_congr rfl fun ε _ ↦ (enorm_rpow_toReal_eq_ofReal _ hq.le).symm

private lemma aemeasurable_rademacherMoment_rpow {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} {n : ℕ} (f : Fin n → Lp E p μ) {q : ℝ} (hq : 0 < q) :
    AEMeasurable (fun x ↦ ENNReal.ofReal
      (rademacherMomentKhintchine q (fun i ↦ (f i : α → E) x) ^ q)) μ := by
  simp_rw [ofReal_rademacherMoment_rpow_eq_sum _ hq]
  exact AEMeasurable.const_mul (Finset.aemeasurable_fun_sum Finset.univ fun ε _ ↦
    aemeasurable_units_smul_enorm_rpow f q ε) _

private lemma ofReal_rademacherSecondMoment_rpow {E : Type*} [SeminormedAddCommGroup E]
    {n : ℕ} (y : Fin n → E) {q : ℝ} (hq : 0 < q) :
    ENNReal.ofReal (rademacherSecondMoment y ^ q) =
      ((Fintype.card (Fin n → ℤˣ) : ℝ≥0∞)⁻¹) ^ (q / 2) *
        (∑ ε : Fin n → ℤˣ, (‖∑ i : Fin n, ε i • y i‖ₑ ^ q) ^ (2 / q)) ^ (1 / (2 / q)) := by
  have hcard : (0 : ℝ) < Fintype.card (Fin n → ℤˣ) := Nat.cast_pos.2 Fintype.card_pos
  have h12 : (1 / 2 : ℝ) * q = q / 2 := by ring
  have h1r : 1 / (2 / q) = q / 2 := by field_simp [hq.ne']
  rw [rademacherSecondMoment_def, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _), Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul,
    Real.mul_rpow (inv_nonneg.2 hcard.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), h12,
    ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hcard.le) (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity),
    ENNReal.ofReal_inv_of_pos hcard, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _, h1r]
  congr 2
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hq.ne', ENNReal.rpow_two, ← ofReal_norm,
    ENNReal.ofReal_pow (norm_nonneg _)]

private lemma rademacherMoment_le_khintchineUpper_mul_R2 {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℝ} (hp : 2 ≤ p) {n : ℕ} (y : Fin n → E) :
    rademacherMomentKhintchine p y ≤ khintchineUpperConst p * rademacherSecondMoment y := by
  by_cases hp2 : p ≤ 2
  · rw [le_antisymm hp2 hp, khintchineUpperConst_of_le_two le_rfl, one_mul,
      rademacherMoment_two_eq_rademacherSecondMoment]
  · push Not at hp2
    rw [khintchineUpperConst_of_two_lt hp2]
    set m : ℕ := ⌈p / 2⌉₊
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (Nat.ceil_eq_zero.not.2 (by linarith))
    exact (rademacherMoment_mono (two_pos.trans_le hp)
      (by have := Nat.le_ceil (p / 2); linarith) y).trans (rademacherMoment_two_mul_le hm y)

private lemma finset_sum_lintegral_rpow_le {α Y : Type*} [MeasurableSpace α] [Fintype Y]
    (μ : Measure α) {u : Y → α → ℝ≥0∞} (hu_meas : ∀ y, AEMeasurable (u y) μ)
    (hu_fin : ∀ y, ∫⁻ x, u y x ∂μ < ∞) {r : ℝ} (hr : 1 ≤ r) :
    (∑ y : Y, (∫⁻ x, u y x ∂μ) ^ r) ^ (1 / r) ≤ ∫⁻ x, (∑ y : Y, u y x ^ r) ^ (1 / r) ∂μ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  rcases eq_or_lt_of_le hr with rfl | hr_gt
  · simp [lintegral_finsetSum' Finset.univ fun y _ ↦ hu_meas y]
  let : MeasurableSpace Y := ⊤
  have : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  let A : Y → ℝ≥0∞ := fun y ↦ ∫⁻ x, u y x ∂μ
  set S : ℝ≥0∞ := ∑ y : Y, A y ^ r
  have hS_fin : S < ∞ :=
    ENNReal.sum_lt_top.2 fun y _ ↦ ENNReal.rpow_lt_top_of_nonneg hr_pos.le (hu_fin y).ne
  rcases eq_or_ne S 0 with hS0 | hS_ne0
  · simp only [one_div]
    rw [hS0, ENNReal.zero_rpow_of_pos (inv_pos.2 hr_pos)]
    exact zero_le
  set q : ℝ := r / (r - 1)
  have hpq : r.HolderConjugate q := .conjExponent hr_gt
  have hq_inv : 1 / q = 1 - 1 / r := by have h := hpq.inv_add_inv_eq_one; simp at h ⊢; linarith
  have hrq : (r - 1) * q = r := by dsimp only [q]; field_simp [(sub_pos.2 hr_gt).ne']
  have hpt (x : α) :
      ∑ y : Y, u y x * A y ^ (r - 1) ≤ (∑ y : Y, u y x ^ r) ^ (1 / r) * S ^ (1 - 1 / r) := by
    have hm₁ : Measurable (fun y : Y ↦ u y x) := fun _ _ ↦ trivial
    have hm₂ : Measurable (fun y : Y ↦ A y ^ (r - 1)) := fun _ _ ↦ trivial
    simpa [lintegral_count, tsum_fintype, ← ENNReal.rpow_mul, hrq, hq_inv] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure Y) hpq
        hm₁.aemeasurable hm₂.aemeasurable
  have hS_lhs : S = ∫⁻ x, ∑ y : Y, u y x * A y ^ (r - 1) ∂μ := by
    rw [lintegral_finsetSum' Finset.univ fun y _ ↦ (hu_meas y).mul_const _]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [lintegral_mul_const'' _ (hu_meas y)]
    calc A y ^ r = (∫⁻ x, u y x ∂μ) ^ ((1 : ℝ) + (r - 1)) := by dsimp [A]; rw [add_sub_cancel]
      _ = (∫⁻ x, u y x ∂μ) ^ (1 : ℝ) * (∫⁻ x, u y x ∂μ) ^ (r - 1) :=
          ENNReal.rpow_add_of_nonneg _ _ zero_le_one (sub_nonneg.2 hr_gt.le)
      _ = (∫⁻ x, u y x ∂μ) * A y ^ (r - 1) := by rw [ENNReal.rpow_one]
  have hint :
      S ^ (1 - 1 / r) * S ^ (1 / r) ≤ S ^ (1 - 1 / r) * ∫⁻ x, (∑ y : Y, u y x ^ r) ^ (1 / r) ∂μ :=
    calc
      S ^ (1 - 1 / r) * S ^ (1 / r) = S := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 (div_le_self zero_le_one hr))
          (one_div_nonneg.2 hr_pos.le), sub_add_cancel, ENNReal.rpow_one]
      _ = ∫⁻ x, ∑ y : Y, u y x * A y ^ (r - 1) ∂μ := hS_lhs
      _ ≤ ∫⁻ x, (∑ y : Y, u y x ^ r) ^ (1 / r) * S ^ (1 - 1 / r) ∂μ := lintegral_mono hpt
      _ = S ^ (1 - 1 / r) * ∫⁻ x, (∑ y : Y, u y x ^ r) ^ (1 / r) ∂μ := by
          rw [lintegral_mul_const'' _ ((Finset.aemeasurable_fun_sum Finset.univ fun y _ ↦
            (hu_meas y).pow_const r).pow_const _), mul_comm]
  have hS1_ne0 : S ^ (1 - 1 / r) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, hS_ne0, hS_fin.ne]
  have hS1_top : S ^ (1 - 1 / r) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 (div_le_self zero_le_one hr)) hS_fin.ne
  calc S ^ (1 / r) = (S ^ (1 - 1 / r))⁻¹ * (S ^ (1 - 1 / r) * S ^ (1 / r)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hS1_ne0 hS1_top, one_mul]
    _ ≤ (S ^ (1 - 1 / r))⁻¹ * (S ^ (1 - 1 / r) * ∫⁻ x, (∑ y : Y, u y x ^ r) ^ (1 / r) ∂μ) :=
        mul_le_mul_right hint _
    _ = ∫⁻ x, (∑ y : Y, u y x ^ r) ^ (1 / r) ∂μ := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hS1_ne0 hS1_top, one_mul]

end Helpers

/-! ### Rademacher Type and Cotype of `Lp` Spaces (`1 ≤ p < ∞`) -/

section LpTypeAndCotype

/-- **Rademacher type of vector-valued `Lp` spaces (`1 ≤ p ≤ 2`).** -/
theorem hasType_bochnerLp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0}
    (hp : p ≤ 2) (hE : HasType E p C) : HasType (Lp E p μ) p C := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_top : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  have hr : 1 ≤ 2 / p.toReal :=
    (one_le_div hp_pos).2 (by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp)
  rw [hasType_iff]
  intro n f
  refine (Real.rpow_le_rpow_iff (rademacherSecondMoment_nonneg f)
    (mul_nonneg C.coe_nonneg (PiLp.norm_nonneg' _)) hp_pos).1 ?_
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
  let u : (Fin n → ℤˣ) → α → ℝ≥0∞ :=
    fun ε x ↦ ‖∑ i : Fin n, ε i • (f i : α → E) x‖ₑ ^ p.toReal
  have hu_int (ε : Fin n → ℤˣ) :
      ∫⁻ x, u ε x ∂μ = ENNReal.ofReal (‖∑ i : Fin n, ε i • f i‖ ^ p.toReal) := by
    rw [lintegral_congr_ae ((coeFn_sum_units_smul_lp ε f).symm.mono fun x hx ↦
        congrArg (fun z ↦ ‖z‖ₑ ^ p.toReal) hx),
      lintegral_enorm_rpow_eq_norm_rpow hp₀ hp_top]
  have hmink := finset_sum_lintegral_rpow_le μ (aemeasurable_units_smul_enorm_rpow f p.toReal)
    (fun ε ↦ by rw [hu_int]; exact ENNReal.ofReal_lt_top) hr
  set K : ℝ≥0∞ := ((Fintype.card (Fin n → ℤˣ) : ℝ≥0∞)⁻¹) ^ (p.toReal / 2)
  have hK_top : K ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
  have hlhs_eq : ENNReal.ofReal (rademacherSecondMoment f ^ p.toReal) =
      K * (∑ ε : Fin n → ℤˣ, (∫⁻ x, u ε x ∂μ) ^ (2 / p.toReal)) ^ (1 / (2 / p.toReal)) := by
    rw [ofReal_rademacherSecondMoment_rpow f hp_pos]
    congr 2
    exact Finset.sum_congr rfl fun ε _ ↦ by
      rw [hu_int ε, enorm_rpow_toReal_eq_ofReal _ hp_pos.le]
  have hpoint (x : α) :
      ENNReal.ofReal (rademacherSecondMoment (fun i ↦ (f i : α → E) x) ^ p.toReal) ≤
        ENNReal.ofReal (C : ℝ) ^ p.toReal * ∑ i : Fin n, ‖(f i : α → E) x‖ₑ ^ p.toReal := by
    have hE_x := Real.rpow_le_rpow (rademacherSecondMoment_nonneg _)
      (hasType_iff.1 hE n fun i ↦ (f i : α → E) x) hp_pos.le
    rw [Real.mul_rpow C.coe_nonneg (PiLp.norm_nonneg' _), norm_toLp_rpow hp₀ hp_top] at hE_x
    refine (ENNReal.ofReal_le_ofReal hE_x).trans_eq ?_
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg C.coe_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg C.coe_nonneg hp_pos.le,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (enorm_rpow_toReal_eq_ofReal _ hp_pos.le).symm
  have hmeas_sum (i : Fin n) : AEMeasurable (fun x ↦ ‖(f i : α → E) x‖ₑ ^ p.toReal) μ :=
    (Lp.stronglyMeasurable (f i)).eNorm.aemeasurable.pow_const p.toReal
  calc ENNReal.ofReal (rademacherSecondMoment f ^ p.toReal)
      ≤ K * ∫⁻ x, (∑ ε : Fin n → ℤˣ, u ε x ^ (2 / p.toReal)) ^ (1 / (2 / p.toReal)) ∂μ :=
        hlhs_eq ▸ mul_le_mul_right hmink K
    _ = ∫⁻ x, ENNReal.ofReal (rademacherSecondMoment (fun i ↦ (f i : α → E) x) ^ p.toReal) ∂μ := by
        rw [← lintegral_const_mul' _ _ hK_top]
        exact lintegral_congr fun x ↦
          (ofReal_rademacherSecondMoment_rpow (fun i ↦ (f i : α → E) x) hp_pos).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (C : ℝ) ^ p.toReal * ∑ i : Fin n, ‖(f i : α → E) x‖ₑ ^ p.toReal ∂μ :=
        lintegral_mono hpoint
    _ = ENNReal.ofReal (C : ℝ) ^ p.toReal *
          ∑ i : Fin n, ∫⁻ x, ‖(f i : α → E) x‖ₑ ^ p.toReal ∂μ := by
        rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hmeas_sum i),
          lintegral_finsetSum' Finset.univ fun i _ ↦ hmeas_sum i]
    _ = ENNReal.ofReal (((C : ℝ) * ‖WithLp.toLp p f‖) ^ p.toReal) := by
        rw [Real.mul_rpow C.coe_nonneg (PiLp.norm_nonneg' _), norm_toLp_rpow hp₀ hp_top,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg C.coe_nonneg hp_pos.le,
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ lintegral_enorm_rpow_eq_norm_rpow hp₀ hp_top _

/-- **Rademacher cotype of vector-valued `Lp` spaces (`2 ≤ p < ∞`).** -/
theorem hasCotype_bochnerLp {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : ℝ≥0}
    (hp₂ : 2 ≤ p) (hp_top : p ≠ ∞) (hE : HasCotype E p C) :
    HasCotype (Lp E p μ) p (Real.toNNReal (√2 * C * khintchineUpperConst p.toReal)) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_ge2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp₂
  have hp_pos : 0 < p.toReal := two_pos.trans_le hp_ge2
  have hp_ge1 : 1 ≤ p.toReal := one_le_two.trans hp_ge2
  rw [hasCotype_iff]
  intro n f
  rw [Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) C.coe_nonneg)
    (khintchineUpperConst_pos _).le)]
  have hstep1 : ‖WithLp.toLp p f‖ ≤ √2 * (C : ℝ) * rademacherMomentKhintchine p.toReal f := by
    refine (Real.rpow_le_rpow_iff (PiLp.norm_nonneg' _)
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) C.coe_nonneg)
        (rademacherMoment_nonneg_khintchine _ _))
      hp_pos).1 ?_
    refine (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (mul_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) C.coe_nonneg)
        (rademacherMoment_nonneg_khintchine _ _)) _)).1 ?_
    have hpoint (x : α) : ∑ i : Fin n, ‖(f i : α → E) x‖ₑ ^ p.toReal ≤
        ENNReal.ofReal ((√2 * (C : ℝ)) ^ p.toReal) * ENNReal.ofReal
          (rademacherMomentKhintchine p.toReal (fun i ↦ (f i : α → E) x) ^ p.toReal) := by
      have hk := one_div_sqrt_two_mul_rademacherSecondMoment_le_rademacherMoment_one
        (fun i ↦ (f i : α → E) x)
      have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
      rw [one_div, inv_mul_le_iff₀ hsqrt2] at hk
      have h1 : ‖WithLp.toLp p (fun i ↦ (f i : α → E) x)‖ ≤
          √2 * (C : ℝ) * rademacherMomentKhintchine p.toReal (fun i ↦ (f i : α → E) x) :=
        (hasCotype_iff.1 hE n _).trans <| (mul_le_mul_of_nonneg_left (hk.trans
          (mul_le_mul_of_nonneg_left (rademacherMoment_mono zero_lt_one hp_ge1 _)
            hsqrt2.le)) C.coe_nonneg).trans_eq (by ring)
      have hpow := Real.rpow_le_rpow (PiLp.norm_nonneg' _) h1 hp_pos.le
      rw [Real.mul_rpow (by positivity) (rademacherMoment_nonneg_khintchine _ _),
        norm_toLp_rpow hp₀ hp_top] at hpow
      refine le_trans (le_of_eq ?_)
        ((ENNReal.ofReal_le_ofReal hpow).trans_eq (ENNReal.ofReal_mul (by positivity)))
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
      exact Finset.sum_congr rfl fun i _ ↦ enorm_rpow_toReal_eq_ofReal _ hp_pos.le
    have hlm :
        ∫⁻ x, ENNReal.ofReal
            (rademacherMomentKhintchine p.toReal (fun i ↦ (f i : α → E) x) ^ p.toReal) ∂μ =
          ENNReal.ofReal (rademacherMomentKhintchine p.toReal f ^ p.toReal) := by
      simp_rw [ofReal_rademacherMoment_rpow_eq_sum _ hp_pos]
      rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum Finset.univ fun ε _ ↦
            aemeasurable_units_smul_enorm_rpow f p.toReal ε),
        lintegral_finsetSum' Finset.univ fun ε _ ↦ aemeasurable_units_smul_enorm_rpow f p.toReal ε]
      congr 1
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [lintegral_congr_ae ((coeFn_sum_units_smul_lp ε f).symm.mono fun x hx ↦
          congrArg (fun z ↦ ‖z‖ₑ ^ p.toReal) hx), lintegral_enorm_rpow_eq_norm_rpow hp₀ hp_top,
        enorm_rpow_toReal_eq_ofReal _ hp_pos.le]
    calc ENNReal.ofReal (‖WithLp.toLp p f‖ ^ p.toReal)
        = ∑ i : Fin n, ∫⁻ x, ‖(f i : α → E) x‖ₑ ^ p.toReal ∂μ := by
          rw [norm_toLp_rpow hp₀ hp_top, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
          exact Finset.sum_congr rfl fun i _ ↦ (lintegral_enorm_rpow_eq_norm_rpow hp₀ hp_top _).symm
      _ = ∫⁻ x, ∑ i : Fin n, ‖(f i : α → E) x‖ₑ ^ p.toReal ∂μ :=
          (lintegral_finsetSum' Finset.univ fun i _ ↦
            (Lp.stronglyMeasurable (f i)).eNorm.aemeasurable.pow_const p.toReal).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal ((√2 * (C : ℝ)) ^ p.toReal) * ENNReal.ofReal
            (rademacherMomentKhintchine p.toReal (fun i ↦ (f i : α → E) x) ^ p.toReal) ∂μ :=
          lintegral_mono hpoint
      _ = ENNReal.ofReal ((√2 * (C : ℝ) * rademacherMomentKhintchine p.toReal f) ^ p.toReal) := by
          rw [lintegral_const_mul'' _ (aemeasurable_rademacherMoment_rpow f hp_pos), hlm,
            ← ENNReal.ofReal_mul (by positivity),
            Real.mul_rpow (by positivity) (rademacherMoment_nonneg_khintchine _ _)]
  calc ‖WithLp.toLp p f‖ ≤ √2 * (C : ℝ) * rademacherMomentKhintchine p.toReal f := hstep1
    _ ≤ √2 * (C : ℝ) * (khintchineUpperConst p.toReal * rademacherSecondMoment f) :=
        mul_le_mul_of_nonneg_left (rademacherMoment_le_khintchineUpper_mul_R2 hp_ge2 f)
          (by positivity)
    _ = √2 * (C : ℝ) * khintchineUpperConst p.toReal * rademacherSecondMoment f := by ring

section ScalarLp

variable {α 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For `1 ≤ p ≤ 2`, scalar `Lp 𝕜 p μ` (`𝕜 ∈ {ℝ, ℂ}`) has Rademacher type `p` with constant `1`. -/
theorem hasType_Lp_of_le_two (hp : p ≤ 2) : HasType (Lp 𝕜 p μ) p 1 :=
  hasType_bochnerLp hp ((hasType_two_of_innerProductSpace 𝕜 𝕜).mono_exponent Fact.out hp)

/-- For `2 ≤ p < ∞`, scalar `Lp 𝕜 p μ` (`𝕜 ∈ {ℝ, ℂ}`) has Rademacher type `2` with constant
`khintchineUpperConst p.toReal`. -/
theorem hasType_Lp_of_two_le (hp₂ : 2 ≤ p) (hp_top : p ≠ ∞) :
    HasType (Lp 𝕜 p μ) 2 (Real.toNNReal (khintchineUpperConst p.toReal)) := by
  have hp_ge2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp₂
  have hp_pos : 0 < p.toReal := two_pos.trans_le hp_ge2
  have hB_pos : 0 < khintchineUpperConst p.toReal := khintchineUpperConst_pos p.toReal
  rw [hasType_iff]
  intro n f
  rw [Real.coe_toNNReal _ hB_pos.le]
  have hR : rademacherSecondMoment f ≤ rademacherMomentKhintchine p.toReal f := by
    rw [← rademacherMoment_two_eq_rademacherSecondMoment]
    exact rademacherMoment_mono two_pos hp_ge2 f
  set S := eLpNorm (fun x ↦ Real.sqrt (∑ i : Fin n, ‖(f i : α → 𝕜) x‖ ^ 2)) p μ
  have hS_le : S ≤ ENNReal.ofReal ‖WithLp.toLp 2 f‖ := by
    have hq_ge1 : 1 ≤ p.toReal / 2 := (one_le_div two_pos).2 hp_ge2
    have hp2_ne0 : p / 2 ≠ 0 :=
      ENNReal.div_ne_zero.2 ⟨(zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne', ENNReal.ofNat_ne_top⟩
    have hp2_top : p / 2 ≠ ∞ := ENNReal.div_ne_top hp_top two_ne_zero
    have hp2_toReal : (p / 2).toReal = p.toReal / 2 := by simp [ENNReal.toReal_div]
    have hS_sq :
        S ^ (2 : ℝ) = eLpNorm (fun x ↦ ∑ i : Fin n, ‖(f i : α → 𝕜) x‖ ^ 2) (p / 2) μ := by
      have hsum_meas : AEStronglyMeasurable (fun x ↦ ∑ i : Fin n, ‖(f i : α → 𝕜) x‖ ^ 2) μ :=
        (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          ((Lp.stronglyMeasurable (f i)).norm.pow 2)).aestronglyMeasurable
      dsimp only [S]
      rw [eLpNorm_sqrt_sum_sq_eq_lintegral hp_top f,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp2_ne0 hp2_top hsum_meas, hp2_toReal,
        ← ENNReal.rpow_mul]
      have hpt (x : α) : (∑ k : Fin n, ‖(f k : α → 𝕜) x‖ₑ ^ 2) ^ (p.toReal * 2⁻¹) =
          ‖∑ i : Fin n, ‖(f i : α → 𝕜) x‖ ^ 2‖ₑ ^ (p.toReal / 2) := by
        rw [Real.eNorm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
          show p.toReal * 2⁻¹ = p.toReal / 2 by ring]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      congr 1
      · exact lintegral_congr hpt
      · field_simp [hp_pos.ne']
    have hp2_ge1 : (1 : ℝ≥0∞) ≤ p / 2 := by
      rw [← ENNReal.ofReal_toReal hp2_top, hp2_toReal]
      exact ENNReal.one_le_ofReal.2 hq_ge1
    have hmink : eLpNorm (fun x ↦ ∑ i : Fin n, ‖(f i : α → 𝕜) x‖ ^ 2) (p / 2) μ ≤
        ∑ i : Fin n, eLpNorm (fun x ↦ ‖(f i : α → 𝕜) x‖ ^ 2) (p / 2) μ := by
      have hsum_fn : (fun x ↦ ∑ i : Fin n, ‖(f i : α → 𝕜) x‖ ^ 2) =
          ∑ i : Fin n, fun x ↦ ‖(f i : α → 𝕜) x‖ ^ 2 := by ext x; simp
      rw [hsum_fn]
      exact eLpNorm_sum_le hp2_ge1
    have hterm (i : Fin n) :
        eLpNorm (fun x ↦ ‖(f i : α → 𝕜) x‖ ^ 2) (p / 2) μ = ENNReal.ofReal (‖f i‖ ^ 2) := by
      have hsm : AEStronglyMeasurable (fun x ↦ ‖(f i : α → 𝕜) x‖ ^ 2) μ :=
        (continuous_pow 2).comp_aestronglyMeasurable
          (Lp.stronglyMeasurable (f i)).norm.aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp2_ne0 hp2_top hsm, hp2_toReal]
      have heq : (∫⁻ x, ‖‖(f i : α → 𝕜) x‖ ^ 2‖ₑ ^ (p.toReal / 2) ∂μ) =
            ∫⁻ x, ‖(f i : α → 𝕜) x‖ₑ ^ p.toReal ∂μ := lintegral_congr fun x ↦ by
        rw [Real.eNorm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
      have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
      rw [heq, lintegral_enorm_rpow_eq_norm_rpow hp₀ hp_top (f i),
        one_div, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ← Real.rpow_mul (norm_nonneg (f i)),
        show p.toReal * (p.toReal / 2)⁻¹ = 2 by field_simp [hp_pos.ne'], Real.rpow_two]
    have hsq_le : S ^ (2 : ℝ) ≤ ENNReal.ofReal ‖WithLp.toLp 2 f‖ ^ (2 : ℝ) := by
      rw [hS_sq]
      refine hmink.trans_eq ?_
      simp_rw [hterm]
      have hsum2 : ∑ i : Fin n, ‖f i‖ ^ 2 = ‖WithLp.toLp 2 f‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ Lp 𝕜 p μ) (WithLp.toLp 2 f)]
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _, hsum2, ENNReal.rpow_two,
        ENNReal.ofReal_pow (norm_nonneg (WithLp.toLp 2 f))]
    exact (ENNReal.rpow_le_rpow_iff two_pos).1 hsq_le
  have hreal : rademacherMomentKhintchine p.toReal f ≤
      khintchineUpperConst p.toReal * ‖WithLp.toLp 2 f‖ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB_pos.le (PiLp.norm_nonneg' _)),
      ENNReal.ofReal_mul hB_pos.le]
    exact (rademacherMoment_lp_bounds_eLpNorm hp_top f).2.trans
      (mul_le_mul_of_nonneg_left hS_le (by positivity))
  exact hR.trans hreal

/-- For `1 ≤ p ≤ 2`, scalar `Lp 𝕜 p μ` (`𝕜 ∈ {ℝ, ℂ}`) has Rademacher cotype `2`
with constant `√2`. -/
theorem hasCotype_Lp_of_le_two (hp : p ≤ 2) :
    HasCotype (Lp 𝕜 p μ) 2 (Real.toNNReal √2) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_top : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  have hp_le2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hp
  have hr : 1 ≤ 2 / p.toReal := (one_le_div hp_pos).2 hp_le2
  have hp_ge1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : 1 ≤ p)
  rw [hasCotype_iff]
  intro n f
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  refine (Real.rpow_le_rpow_iff (PiLp.norm_nonneg' _)
    (mul_nonneg (Real.sqrt_nonneg _) (rademacherSecondMoment_nonneg f)) hp_pos).1 ?_
  refine (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (rademacherSecondMoment_nonneg f)) _)).1 ?_
  let u : Fin n → α → ℝ≥0∞ := fun i x ↦ ‖(f i : α → 𝕜) x‖ₑ ^ p.toReal
  have hu_int (i : Fin n) : ∫⁻ x, u i x ∂μ = ENNReal.ofReal (‖f i‖ ^ p.toReal) :=
    lintegral_enorm_rpow_eq_norm_rpow hp₀ hp_top (f i)
  have hmink := finset_sum_lintegral_rpow_le μ
    (fun i ↦ (Lp.stronglyMeasurable (f i)).eNorm.aemeasurable.pow_const p.toReal)
    (fun i ↦ by rw [hu_int]; exact ENNReal.ofReal_lt_top) hr
  have h1r : 1 / (2 / p.toReal) = p.toReal / 2 := by field_simp [hp_pos.ne']
  have hlhs_eq : ENNReal.ofReal (‖WithLp.toLp 2 f‖ ^ p.toReal) =
      (∑ i : Fin n, (∫⁻ x, u i x ∂μ) ^ (2 / p.toReal)) ^ (1 / (2 / p.toReal)) := by
    rw [PiLp.norm_eq_sum two_pos, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
      one_div_mul_eq_div, h1r, ENNReal.toReal_ofNat,
      ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hu_int i, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← Real.rpow_mul (norm_nonneg (f i)), mul_div_cancel₀ _ hp_pos.ne', Real.rpow_two]
  have hpoint (x : α) : (∑ i : Fin n, u i x ^ (2 / p.toReal)) ^ (1 / (2 / p.toReal)) ≤
      ENNReal.ofReal (√2 ^ p.toReal) * ENNReal.ofReal
        (rademacherMomentKhintchine p.toReal (fun i ↦ (f i : α → 𝕜) x) ^ p.toReal) := by
    have h1 :=
      one_div_sqrt_two_mul_norm_toLp_two_le_rademacherMoment_one (fun i ↦ (f i : α → 𝕜) x)
    have hsqrt2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
    rw [one_div, inv_mul_le_iff₀ hsqrt2] at h1
    have hp_m :=
      h1.trans (mul_le_mul_of_nonneg_left (rademacherMoment_mono zero_lt_one hp_ge1 _) hsqrt2.le)
    have hpow := Real.rpow_le_rpow (PiLp.norm_nonneg' _) hp_m hp_pos.le
    rw [Real.mul_rpow hsqrt2.le (rademacherMoment_nonneg_khintchine _ _), PiLp.norm_eq_sum two_pos,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity), one_div_mul_eq_div,
      ENNReal.toReal_ofNat] at hpow
    refine le_trans (le_of_eq ?_)
      ((ENNReal.ofReal_le_ofReal hpow).trans_eq (ENNReal.ofReal_mul (by positivity)))
    rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, h1r]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [u]
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp_pos.ne', ENNReal.rpow_two,
      ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg ((f i : α → 𝕜) x)), Real.rpow_two]
  have hlm :
      ∫⁻ x, ENNReal.ofReal
          (rademacherMomentKhintchine p.toReal (fun i ↦ (f i : α → 𝕜) x) ^ p.toReal) ∂μ =
        ENNReal.ofReal (rademacherMomentKhintchine p.toReal f ^ p.toReal) := by
    simp_rw [← ENNReal.ofReal_rpow_of_nonneg (rademacherMoment_nonneg_khintchine _ _) hp_pos.le]
    exact (ofReal_rademacherMoment_rpow_lp_eq_lintegral hp_top f).symm
  have hRp_le_R2 : rademacherMomentKhintchine p.toReal f ≤ rademacherSecondMoment f := by
    rw [← rademacherMoment_two_eq_rademacherSecondMoment]
    exact rademacherMoment_mono hp_pos hp_le2 f
  calc ENNReal.ofReal (‖WithLp.toLp 2 f‖ ^ p.toReal)
      ≤ ∫⁻ x, (∑ i : Fin n, u i x ^ (2 / p.toReal)) ^ (1 / (2 / p.toReal)) ∂μ := hlhs_eq ▸ hmink
    _ ≤ ∫⁻ x, ENNReal.ofReal (√2 ^ p.toReal) * ENNReal.ofReal
          (rademacherMomentKhintchine p.toReal (fun i ↦ (f i : α → 𝕜) x) ^ p.toReal) ∂μ :=
        lintegral_mono hpoint
    _ = ENNReal.ofReal (√2 ^ p.toReal) *
          ENNReal.ofReal (rademacherMomentKhintchine p.toReal f ^ p.toReal) :=
        by rw [lintegral_const_mul'' _ (aemeasurable_rademacherMoment_rpow f hp_pos), hlm]
    _ ≤ ENNReal.ofReal ((√2 * rademacherSecondMoment f) ^ p.toReal) := by
        rw [← ENNReal.ofReal_mul (by positivity),
          Real.mul_rpow (Real.sqrt_nonneg _) (rademacherSecondMoment_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (rademacherMoment_nonneg_khintchine _ _) hRp_le_R2 hp_pos.le)
          (by positivity))

/-- For `2 ≤ p < ∞`, scalar `Lp 𝕜 p μ` (`𝕜 ∈ {ℝ, ℂ}`) has Rademacher cotype `p` with constant
`khintchineUpperConst p.toReal`. -/
theorem hasCotype_Lp_of_two_le (hp₂ : 2 ≤ p) (hp_top : p ≠ ∞) :
    HasCotype (Lp 𝕜 p μ) p (Real.toNNReal (khintchineUpperConst p.toReal)) := by
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hp_ge2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp₂
  have hp_pos : 0 < p.toReal := two_pos.trans_le hp_ge2
  have hB_pos : 0 < khintchineUpperConst p.toReal := khintchineUpperConst_pos p.toReal
  rw [hasCotype_iff]
  intro n f
  rw [Real.coe_toNNReal _ hB_pos.le]
  have hnorm_le_S : ENNReal.ofReal ‖WithLp.toLp p f‖ ≤
      eLpNorm (fun x ↦ Real.sqrt (∑ i : Fin n, ‖(f i : α → 𝕜) x‖ ^ 2)) p μ := by
    refine (ENNReal.rpow_le_rpow_iff hp_pos).1 ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (WithLp.toLp p f)) hp_pos.le,
      norm_toLp_rpow hp₀ hp_top, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity,
      eLpNorm_sqrt_sum_sq_eq_lintegral hp_top f, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
    have hsum_eq : ∑ i : Fin n, ENNReal.ofReal (‖f i‖ ^ p.toReal) =
        ∫⁻ x, ∑ i : Fin n, ‖(f i : α → 𝕜) x‖ₑ ^ p.toReal ∂μ := by
      rw [lintegral_finsetSum' Finset.univ fun i _ ↦
        (Lp.stronglyMeasurable (f i)).eNorm.aemeasurable.pow_const p.toReal]
      exact Finset.sum_congr rfl fun i _ ↦ (lintegral_enorm_rpow_eq_norm_rpow hp₀ hp_top (f i)).symm
    rw [hsum_eq]
    refine lintegral_mono fun x ↦ ?_
    have hpt := lp.norm_le_norm_of_exponent_le (E := fun _ : Fin n ↦ 𝕜) two_ne_zero hp₂
      (f := ⟨fun i ↦ (f i : α → 𝕜) x, Memℓp.all _⟩)
      (g := ⟨fun i ↦ (f i : α → 𝕜) x, Memℓp.all _⟩) (fun _ ↦ rfl)
    have hpow := Real.rpow_le_rpow (norm_nonneg _) hpt hp_pos.le
    rw [lp.norm_eq_tsum_rpow hp_pos, lp.norm_eq_tsum_rpow two_pos, ENNReal.toReal_ofNat,
      one_div, ← Real.rpow_mul (tsum_nonneg fun _ ↦ by positivity), inv_mul_cancel₀ hp_pos.ne',
      Real.rpow_one, ← Real.rpow_mul (tsum_nonneg fun _ ↦ by positivity), one_div,
      mul_comm (2 : ℝ)⁻¹, ← div_eq_mul_inv, tsum_fintype, tsum_fintype] at hpow
    simp only [Real.rpow_two] at hpow
    have hpow' : ∑ i : Fin n, ‖(f i : α → 𝕜) x‖ ^ p.toReal ≤
        (∑ i : Fin n, ‖(f i : α → 𝕜) x‖ ^ 2) ^ (p.toReal / 2) := hpow
    have hpow_en := ENNReal.ofReal_le_ofReal hpow'
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity,
      ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity] at hpow_en
    calc ∑ i : Fin n, ‖(f i : α → 𝕜) x‖ₑ ^ p.toReal
        = ∑ i : Fin n, ENNReal.ofReal (‖(f i : α → 𝕜) x‖ ^ p.toReal) :=
          Finset.sum_congr rfl fun i _ ↦ enorm_rpow_toReal_eq_ofReal _ hp_pos.le
      _ ≤ (∑ i : Fin n, ENNReal.ofReal (‖(f i : α → 𝕜) x‖ ^ 2)) ^ (p.toReal / 2) := hpow_en
      _ = (∑ i : Fin n, ‖(f i : α → 𝕜) x‖ₑ ^ 2) ^ (p.toReal / 2) := congrArg (· ^ (p.toReal / 2))
          (Finset.sum_congr rfl fun i _ ↦ by
            rw [ENNReal.ofReal_pow (norm_nonneg ((f i : α → 𝕜) x)), ofReal_norm])
  have hS_le_Rp : eLpNorm (fun x ↦ Real.sqrt (∑ i : Fin n, ‖(f i : α → 𝕜) x‖ ^ 2)) p μ ≤
      ENNReal.ofReal (rademacherMomentKhintchine p.toReal f) := by
    have hlow := (rademacherMoment_lp_bounds_eLpNorm hp_top f).1
    rwa [khintchineLowerConst_of_two_le hp_ge2, ENNReal.ofReal_one, one_mul] at hlow
  exact ((ENNReal.ofReal_le_ofReal_iff (rademacherMoment_nonneg_khintchine _ _)).1
    (hnorm_le_S.trans hS_le_Rp)).trans (rademacherMoment_le_khintchineUpper_mul_R2 hp_ge2 f)

/-- **Rademacher type of `Lp 𝕜 p μ` (`1 ≤ p < ∞`).** -/
theorem hasType_Lp (hp_top : p ≠ ∞) :
    HasType (Lp 𝕜 p μ) (min p 2)
      (if p ≤ 2 then 1 else Real.toNNReal (khintchineUpperConst p.toReal)) := by
  split_ifs with hp
  · simpa [min_eq_left hp] using hasType_Lp_of_le_two (𝕜 := 𝕜) (μ := μ) hp
  · push Not at hp
    simpa [min_eq_right hp.le] using hasType_Lp_of_two_le (𝕜 := 𝕜) (μ := μ) hp.le hp_top

/-- **Rademacher cotype of `Lp 𝕜 p μ` (`1 ≤ p < ∞`).** -/
theorem hasCotype_Lp (hp_top : p ≠ ∞) :
    HasCotype (Lp 𝕜 p μ) (max p 2)
      (if p ≤ 2 then Real.toNNReal √2 else Real.toNNReal (khintchineUpperConst p.toReal)) := by
  split_ifs with hp
  · simpa [max_eq_right hp] using hasCotype_Lp_of_le_two (𝕜 := 𝕜) (μ := μ) hp
  · push Not at hp
    simpa [max_eq_left hp.le] using hasCotype_Lp_of_two_le (𝕜 := 𝕜) (μ := μ) hp.le hp_top

/-- Existential form of Rademacher type `min p 2` for `Lp 𝕜 p μ` (`1 ≤ p < ∞`). -/
theorem exists_hasType_Lp (hp_top : p ≠ ∞) : ∃ C : ℝ≥0, HasType (Lp 𝕜 p μ) (min p 2) C :=
  ⟨_, hasType_Lp hp_top⟩

/-- Existential form of Rademacher cotype `max p 2` for `Lp 𝕜 p μ` (`1 ≤ p < ∞`). -/
theorem exists_hasCotype_Lp (hp_top : p ≠ ∞) : ∃ C : ℝ≥0, HasCotype (Lp 𝕜 p μ) (max p 2) C :=
  ⟨_, hasCotype_Lp hp_top⟩

end ScalarLp

end LpTypeAndCotype

/-! ### Positive `[Nontrivial]` Witnesses and Dieudonné's Cocountable Counterexample -/

section Witnesses

/-- Positive witness: `Lp ℝ 1 (volume : Measure unitInterval)` has Rademacher type `1` with
constant `1` and Rademacher cotype `2` with constant `√2`. -/
example :
    HasType (Lp ℝ 1 (volume : Measure I)) 1 1 ∧
      HasCotype (Lp ℝ 1 (volume : Measure I)) 2 (Real.toNNReal √2) :=
  ⟨hasType_Lp_of_le_two one_le_two, hasCotype_Lp_of_le_two one_le_two⟩

/-- Positive witness: `Lp ℝ p (volume : Measure unitInterval)` (`2 ≤ p < ∞`) has Rademacher
type `2` and cotype `p`. -/
example {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp₂ : 2 ≤ p) (hp_top : p ≠ ∞) :
    HasType (Lp ℝ p (volume : Measure I)) 2 (Real.toNNReal (khintchineUpperConst p.toReal)) ∧
      HasCotype (Lp ℝ p (volume : Measure I)) p (Real.toNNReal (khintchineUpperConst p.toReal)) :=
  ⟨hasType_Lp_of_two_le hp₂ hp_top, hasCotype_Lp_of_two_le hp₂ hp_top⟩

/-- Every `L^1` function for Dieudonné's `cocountableMeasure α` on an uncountable type `α` is
almost everywhere constant. -/
theorem cocountableMeasure_ae_const {α : Type*} [Uncountable α]
    (f : @Lp α ℝ (MeasurableSpace.countableCocountable α) inferInstance 1 (cocountableMeasure α)) :
    ∃ c : ℝ, (f : α → ℝ) =ᵐ[cocountableMeasure α] fun _ ↦ c := by
  let : MeasurableSpace α := MeasurableSpace.countableCocountable α
  let μ : Measure α := cocountableMeasure α
  have hsm : StronglyMeasurable (f : α → ℝ) := Lp.stronglyMeasurable f
  let S : Set ℝ := {t : ℝ | μ {x | (f : α → ℝ) x ≤ t} = 1}
  have hmeas_le (t : ℝ) : MeasurableSet {x | (f : α → ℝ) x ≤ t} :=
    hsm.measurable measurableSet_Iic
  have hval (A : Set α) (hA : MeasurableSet A) : μ A = 0 ∨ μ A = 1 :=
    (MeasurableSpace.measurableSet_countableCocountable_iff.1 hA).elim
      (fun hc ↦ Or.inl (cocountableMeasure_apply_of_countable hc))
      (fun hcc ↦ Or.inr (cocountableMeasure_apply_of_compl_countable hcc))
  have hS_ne : S.Nonempty := by
    have hcov : (⋃ n : ℕ, {x | (f : α → ℝ) x ≤ (n : ℝ)}) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact exists_nat_ge _
    by_contra hno
    simp only [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem, S,
      Set.mem_ofPred_eq] at hno
    have huniv : μ Set.univ = 0 := by
      rw [← hcov]
      exact measure_iUnion_null fun n ↦ (hval _ (hmeas_le n)).resolve_right (hno n)
    rw [measure_univ] at huniv
    exact one_ne_zero huniv
  have hS_bdd : BddBelow S := by
    have hcov : (⋃ n : ℕ, {x | (f : α → ℝ) x ≤ -(n : ℝ)}ᶜ) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_univ,
        iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (-(f : α → ℝ) x)
      exact ⟨n, by linarith⟩
    have hpos : ∃ n : ℕ, μ {x | (f : α → ℝ) x ≤ -(n : ℝ)} = 0 := by
      by_contra hno
      push Not at hno
      have huniv : μ Set.univ = 0 := by
        rw [← hcov]
        refine measure_iUnion_null fun n ↦ ?_
        have h1 := (hval _ (hmeas_le _)).resolve_left (hno n)
        rw [measure_compl (hmeas_le (-(n : ℝ))) (measure_ne_top μ _), measure_univ, h1, tsub_self]
      rw [measure_univ] at huniv
      exact one_ne_zero huniv
    rcases hpos with ⟨N, hN⟩
    refine ⟨-(N : ℝ), fun t ht ↦ ?_⟩
    by_contra! hlt
    have ht1 : μ {x | (f : α → ℝ) x ≤ t} = 1 := ht
    have h1 : (1 : ℝ≥0∞) ≤ 0 := by
      rw [← ht1, ← hN]
      exact measure_mono fun x hx ↦ hx.trans hlt.le
    norm_num at h1
  let c : ℝ := sInf S
  refine ⟨c, ?_⟩
  have hlt_zero : μ {x | (f : α → ℝ) x < c} = 0 := by
    have hcov : {x | (f : α → ℝ) x < c} = ⋃ n : ℕ, {x | (f : α → ℝ) x ≤ c - 1 / ((n : ℝ) + 1)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      refine ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx); ⟨n, by linarith⟩,
        fun ⟨n, hn⟩ ↦ ?_⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith [show (f : α → ℝ) x ≤ c - 1 / ((n : ℝ) + 1) from hn]
    rw [hcov]
    exact measure_iUnion_null fun n ↦ (hval _ (hmeas_le _)).resolve_right fun hm ↦ by
      have hle := csInf_le hS_bdd hm
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith [show c ≤ c - 1 / ((n : ℝ) + 1) from hle]
  have hgt_zero : μ {x | c < (f : α → ℝ) x} = 0 := by
    have hcov :
        {x | c < (f : α → ℝ) x} = ⋃ n : ℕ, {x | (f : α → ℝ) x ≤ c + 1 / ((n : ℝ) + 1)}ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_compl_iff, not_le]
      refine ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx); ⟨n, by linarith⟩,
        fun ⟨n, hn⟩ ↦ ?_⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith [show c + 1 / ((n : ℝ) + 1) < (f : α → ℝ) x from hn]
    rw [hcov]
    refine measure_iUnion_null fun n ↦ ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨t, htS, htc⟩ := (csInf_lt_iff hS_bdd hS_ne).1 (by linarith : c < c + 1 / ((n : ℝ) + 1))
    have ht1 : μ {x | (f : α → ℝ) x ≤ t} = 1 := htS
    have hsub_le : μ {x | (f : α → ℝ) x ≤ t} ≤ μ {x | (f : α → ℝ) x ≤ c + 1 / ((n : ℝ) + 1)} :=
      measure_mono fun x hx ↦ hx.trans htc.le
    have ht_le : μ {x | (f : α → ℝ) x ≤ c + 1 / ((n : ℝ) + 1)} = 1 :=
      le_antisymm ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
        (le_trans (le_of_eq ht1.symm) hsub_le)
    rw [measure_compl (hmeas_le (c + 1 / ((n : ℝ) + 1))) (measure_ne_top μ _), measure_univ,
      ht_le, tsub_self]
  rw [EventuallyEq, ae_iff,
    show {x | ¬ (f : α → ℝ) x = c} = {x | (f : α → ℝ) x < c} ∪ {x | c < (f : α → ℝ) x} from
      Set.ext fun _ ↦ ne_iff_lt_or_gt]
  exact measure_union_null hlt_zero hgt_zero

/-- Sharpness of `IsAtomless`: on any uncountable type `α` with
`MeasurableSpace.countableCocountable α`, Dieudonné's `cocountableMeasure α` is nonzero and
vanishes on singletons, yet integration `f ↦ ∫ x, (f : α → ℝ) x ∂cocountableMeasure α` is an
isometric `ℝ`-linear isomorphism `L^1(α, cocountableMeasure α; ℝ) ≃ₗᵢ[ℝ] ℝ` (hence `L^1` has
Rademacher type `2`), so `IsAtomless` cannot be weakened to `NullSingletonClass`. -/
theorem cocountableMeasure_L1_isomorphic_real (α : Type*) [Uncountable α] :
    @NullSingletonClass α (MeasurableSpace.countableCocountable α) (cocountableMeasure α) ∧
      cocountableMeasure α ≠ 0 ∧
        (∃ e : @Lp α ℝ (MeasurableSpace.countableCocountable α) inferInstance 1
              (cocountableMeasure α) ≃ₗᵢ[ℝ] ℝ,
            ∀ f, e f = @MeasureTheory.integral α ℝ _ _
              (MeasurableSpace.countableCocountable α) (cocountableMeasure α)
              (fun x ↦ (f : α → ℝ) x)) ∧
          HasType (@Lp α ℝ (MeasurableSpace.countableCocountable α) inferInstance 1
            (cocountableMeasure α)) 2 1 := by
  let : MeasurableSpace α := MeasurableSpace.countableCocountable α
  let μ : Measure α := cocountableMeasure α
  have hns : NullSingletonClass μ := inferInstance
  have hne : μ ≠ 0 := fun h0 ↦ by
    have h1 : μ Set.univ = 1 := measure_univ
    simp [h0] at h1
  have hμ_top : μ Set.univ ≠ ∞ := measure_ne_top μ Set.univ
  have hμ1 : μ.real Set.univ = 1 := by rw [Measure.real_def, measure_univ]; simp
  let e : Lp ℝ 1 μ ≃ₗᵢ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ x, (f : α → ℝ) x ∂μ
      map_add' := fun f g ↦ by
        rw [integral_congr_ae (Lp.coeFn_add f g)]
        simp_rw [Pi.add_apply]
        exact integral_add ((Lp.memLp f).integrable le_rfl) ((Lp.memLp g).integrable le_rfl)
      map_smul' := fun r f ↦ by
        rw [integral_congr_ae (Lp.coeFn_smul r f)]
        simp_rw [Pi.smul_apply]
        rw [integral_smul, RingHom.id_apply]
      invFun := fun r ↦ indicatorConstLp 1 MeasurableSet.univ hμ_top r
      left_inv := fun f ↦ by
        obtain ⟨c, hc⟩ := cocountableMeasure_ae_const f
        have hint : ∫ x, (f : α → ℝ) x ∂μ = c := by
          rw [integral_congr_ae hc, integral_const, smul_eq_mul, hμ1, one_mul]
        dsimp only
        rw [hint]
        refine Lp.ext ?_
        filter_upwards [indicatorConstLp_coeFn (μ := μ) (p := 1) (s := Set.univ)
            (hs := MeasurableSet.univ) (hμs := hμ_top) (c := c), hc] with x h1 h2
        rw [h1, h2, Set.indicator_univ]
      right_inv := fun r ↦ by
        change ∫ x, (⇑(indicatorConstLp 1 MeasurableSet.univ hμ_top r) : α → ℝ) x ∂μ = r
        have hconst : (Set.univ.indicator (fun _ : α ↦ r)) = fun _ : α ↦ r := Set.indicator_univ _
        rw [integral_congr_ae (indicatorConstLp_coeFn (μ := μ) (p := 1) (s := Set.univ)
            (hs := MeasurableSet.univ) (hμs := hμ_top) (c := r)),
          hconst, integral_const, smul_eq_mul, hμ1, one_mul]
      norm_map' := fun f ↦ by
        obtain ⟨c, hc⟩ := cocountableMeasure_ae_const f
        have hf_eq : f = indicatorConstLp 1 MeasurableSet.univ hμ_top c := by
          refine Lp.ext ?_
          filter_upwards [hc, indicatorConstLp_coeFn (μ := μ) (p := 1) (s := Set.univ)
              (hs := MeasurableSet.univ) (hμs := hμ_top) (c := c)] with x h1 h2
          rw [h1, h2, Set.indicator_univ]
        change ‖∫ x, (f : α → ℝ) x ∂μ‖ = ‖f‖
        have hint : ∫ x, (f : α → ℝ) x ∂μ = c := by
          rw [integral_congr_ae (hc : (f : α → ℝ) =ᵐ[μ] fun _ ↦ c),
            integral_const, smul_eq_mul, hμ1, one_mul]
        rw [hint, hf_eq, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top, hμ1]
        simp }
  exact ⟨hns, hne, ⟨e, fun _ ↦ rfl⟩,
    (hasType_two_of_innerProductSpace ℝ ℝ).of_linearIsometry e.toLinearIsometry⟩

end Witnesses

end PaperLib.MeasureTheory

end
