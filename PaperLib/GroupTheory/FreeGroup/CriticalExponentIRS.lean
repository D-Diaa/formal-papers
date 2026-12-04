/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.FreeGroup.Cogrowth
public import PaperLib.GroupTheory.Subgroup.Chabauty

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Critical Exponents of Invariant Random Subgroups in Free Groups

For a finitely generated free group `FreeGroup α` (`2 ≤ Fintype.card α`), this module establishes
Chabauty continuity, Borel measurability, and conjugation invariance of subgroup word-metric counts
and critical exponents, and proves the Gekhtman–Levit critical-exponent gap theorem for invariant
random subgroups (IRSs) of free groups: for every IRS `μ` on `Subgroup (FreeGroup α)`, `μ`-almost
every subgroup `H` satisfies either `H = ⊥` or
`(1 / 2) * Real.log (2 * Fintype.card α - 1) < H.criticalExponent`.

All results are proved under standard Lean axioms.

## Main results

* `Subgroup.continuous_ballCard`, `Subgroup.continuous_sphereCard`,
  `Subgroup.measurable_ballCard`, `Subgroup.measurable_sphereCard`: Chabauty continuity and
  measurability of `Subgroup.ballCard` and `Subgroup.sphereCard`.
* `Subgroup.measurable_criticalExponent`, `Subgroup.criticalExponent_conjAct_smul`: Borel
  measurability and `ConjAct (FreeGroup α)`-invariance of `Subgroup.criticalExponent`.
* `Subgroup.ae_eq_bot_or_half_log_lt_criticalExponent_of_isInvariantRandomSubgroup`: the
  Gekhtman–Levit critical-exponent gap theorem for IRSs of finitely generated non-abelian free
  groups.
* `Subgroup.ae_half_log_lt_criticalExponent_of_isInvariantRandomSubgroup_of_bot_null`,
  `Subgroup.exists_ae_eq_const_criticalExponent_of_isErgodicIRS`,
  `Subgroup.eq_dirac_bot_or_ae_half_log_lt_criticalExponent_of_isErgodicIRS`: corollaries for
  atomless-at-`⊥` IRSs and ergodic IRSs.
* `Subgroup.isErgodicIRS_dirac_freeGroupParitySubgroup_criticalExponent`,
  `Subgroup.criticalExponent_zpowers_of_fin_two`,
  `Subgroup.not_isInvariantRandomSubgroup_dirac_zpowers_fin_two`: nontrivial positive and
  conjugation-invariance sharpness examples on `FreeGroup (Fin 2)`.

## References

* I. Gekhtman and A. Levit, *Critical exponents of invariant random subgroups in negative
  curvature*, Geom. Funct. Anal. **29** (2019), 411–439, doi:10.1007/s00039-019-00485-5.
* M. Abért, Y. Glasner, and B. Virág, *Kesten's theorem for invariant random subgroups*,
  Duke Math. J. **163** (2014), 465–488, doi:10.1215/00127094-2410064.
* W. Woess, *Random Walks on Infinite Graphs and Groups*, Cambridge Tracts in Mathematics
  **138**, Cambridge University Press, 2000, ISBN 0-521-55292-3,
  doi:10.1017/cbo9780511470967.
* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
  mathematischen Wissenschaften **319**, Springer-Verlag, 1999, ISBN 978-3-540-64324-1,
  doi:10.1007/978-3-662-12494-9.
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped Chabauty ENNReal Pointwise Topology

namespace Subgroup

/-! ### 1. Chabauty continuity, measurability, and conjugation invariance -/

section MeasurabilityAndInvariance

variable {α : Type*}

private lemma continuous_card_filter_mem {G : Type*} [Group G] (F : Finset G) :
    Continuous (fun H : Subgroup G ↦
      (@Finset.filter G (· ∈ H) (fun g ↦ Classical.propDecidable (g ∈ H)) F).card) := by
  rw [continuous_iff_continuousAt]
  intro H
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(isClopen_agree_finset H F).isOpen.mem_nhds fun _ _ ↦ Iff.rfl] with K hK
  congr 1
  ext g
  simp only [Finset.mem_filter]
  exact (and_congr_right fun hg ↦ hK g hg).symm

private lemma measurable_card_filter_mem {G : Type*} [Group G] (F : Finset G) :
    Measurable (fun H : Subgroup G ↦
      (@Finset.filter G (· ∈ H) (fun g ↦ Classical.propDecidable (g ∈ H)) F).card) := by
  have heq : (fun H : Subgroup G ↦
      (@Finset.filter G (· ∈ H) (fun g ↦ Classical.propDecidable (g ∈ H)) F).card) =
      fun H : Subgroup G ↦ ∑ g ∈ F, @ite ℕ (g ∈ H) (Classical.propDecidable _) 1 0 := by
    ext H
    rw [Finset.card_filter]
  rw [heq]
  exact Finset.measurable_sum F fun g _ ↦
    Measurable.ite (measurableSet_mem g) measurable_const measurable_const

/-- For a finite alphabet `α` and radius `n : ℕ`, the subgroup ball count `H ↦ H.ballCard n` is
continuous in the Chabauty topology on `Subgroup (FreeGroup α)`. -/
@[fun_prop]
theorem continuous_ballCard [Finite α] (n : ℕ) :
    Continuous (fun H : Subgroup (FreeGroup α) ↦ H.ballCard n) := by
  classical
  let _ := Fintype.ofFinite α
  have heq : (fun H : Subgroup (FreeGroup α) ↦ H.ballCard n) =
      fun H ↦ ((FreeGroup.wordBallFinset α n).filter (· ∈ H)).card :=
    funext fun H ↦ H.ballCard_eq_card_filter n
  rw [heq]
  convert continuous_card_filter_mem (FreeGroup.wordBallFinset α n)

/-- For a finite alphabet `α` and radius `n : ℕ`, the subgroup sphere count `H ↦ H.sphereCard n` is
continuous in the Chabauty topology on `Subgroup (FreeGroup α)`. -/
@[fun_prop]
theorem continuous_sphereCard [Finite α] (n : ℕ) :
    Continuous (fun H : Subgroup (FreeGroup α) ↦ H.sphereCard n) := by
  classical
  let _ := Fintype.ofFinite α
  have heq : (fun H : Subgroup (FreeGroup α) ↦ H.sphereCard n) =
      fun H ↦ ((FreeGroup.wordSphereFinset α n).filter (· ∈ H)).card :=
    funext fun H ↦ H.sphereCard_eq_card_filter n
  rw [heq]
  convert continuous_card_filter_mem (FreeGroup.wordSphereFinset α n)

/-- For a finite alphabet `α` and radius `n : ℕ`, the subgroup ball count `H ↦ H.ballCard n` is
measurable with respect to the Chabauty measurable structure on `Subgroup (FreeGroup α)`. -/
@[fun_prop]
theorem measurable_ballCard [Finite α] (n : ℕ) :
    Measurable (fun H : Subgroup (FreeGroup α) ↦ H.ballCard n) := by
  classical
  let _ := Fintype.ofFinite α
  have heq : (fun H : Subgroup (FreeGroup α) ↦ H.ballCard n) =
      fun H ↦ ((FreeGroup.wordBallFinset α n).filter (· ∈ H)).card :=
    funext fun H ↦ H.ballCard_eq_card_filter n
  rw [heq]
  convert measurable_card_filter_mem (FreeGroup.wordBallFinset α n)

/-- For a finite alphabet `α` and radius `n : ℕ`, the subgroup sphere count `H ↦ H.sphereCard n` is
measurable with respect to the Chabauty measurable structure on `Subgroup (FreeGroup α)`. -/
@[fun_prop]
theorem measurable_sphereCard [Finite α] (n : ℕ) :
    Measurable (fun H : Subgroup (FreeGroup α) ↦ H.sphereCard n) := by
  classical
  let _ := Fintype.ofFinite α
  have heq : (fun H : Subgroup (FreeGroup α) ↦ H.sphereCard n) =
      fun H ↦ ((FreeGroup.wordSphereFinset α n).filter (· ∈ H)).card :=
    funext fun H ↦ H.sphereCard_eq_card_filter n
  rw [heq]
  convert measurable_card_filter_mem (FreeGroup.wordSphereFinset α n)

private lemma log_ballCard_div_le [Fintype α] (H : Subgroup (FreeGroup α)) (n : ℕ) :
    Real.log (H.ballCard n : ℝ) / (n : ℝ) ≤ Real.log (2 * (Fintype.card α : ℝ) + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, div_zero]
    exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)])
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [div_le_iff₀ hn_pos, mul_comm, ← Real.log_pow]
    refine Real.log_le_log (by exact_mod_cast H.one_le_ballCard n) ?_
    exact_mod_cast H.ballCard_le_pow n

private lemma criticalExponent_eq_toReal_limsup [Finite α] (H : Subgroup (FreeGroup α)) :
    H.criticalExponent =
      (Filter.limsup
        (fun n : ℕ ↦ ENNReal.ofReal (Real.log (H.ballCard n : ℝ) / (n : ℝ)))
        Filter.atTop).toReal := by
  let _ := Fintype.ofFinite α
  set u : ℕ → ℝ := fun n ↦ Real.log (H.ballCard n : ℝ) / (n : ℝ)
  set M : ℝ := Real.log (2 * (Fintype.card α : ℝ) + 1)
  set L : ℝ≥0∞ := Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (u n)) Filter.atTop
  have hL_le : L ≤ ENNReal.ofReal M :=
    Filter.limsup_le_of_le (h := Filter.Eventually.of_forall fun n ↦
      ENNReal.ofReal_le_ofReal (log_ballCard_div_le H n))
  have hL_ne_top : L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hL_le
  rw [H.criticalExponent_def]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hev_real : ∀ᶠ n : ℕ in Filter.atTop, u n ≤ L.toReal + ε / 2 := by
      have hlt2 : L < ENNReal.ofReal (L.toReal + ε / 2) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hL_ne_top]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
          (lt_add_of_pos_right L.toReal (half_pos hε))
      refine (Filter.eventually_lt_of_limsup_lt hlt2).mono fun n hn ↦ ?_
      exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hn).le
    have hle : Filter.limsup u Filter.atTop ≤ L.toReal + ε / 2 :=
      Filter.limsup_le_of_le H.isCoboundedUnder_log_ballCard_div hev_real
    linarith
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set r : ℝ := Filter.limsup u Filter.atTop
    have hr_nonneg : 0 ≤ r := by
      rw [show r = H.criticalExponent from H.criticalExponent_def.symm]
      exact H.criticalExponent_nonneg
    have hev : ∀ᶠ n : ℕ in Filter.atTop, u n < r + ε / 2 :=
      Filter.eventually_lt_of_limsup_lt (lt_add_of_pos_right r (half_pos hε))
        H.isBoundedUnder_log_ballCard_div
    have hle : L ≤ ENNReal.ofReal (r + ε / 2) :=
      Filter.limsup_le_of_le (h := hev.mono fun n hn ↦ ENNReal.ofReal_le_ofReal hn.le)
    have htoReal : L.toReal ≤ r + ε / 2 := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    linarith

/-- For a finite alphabet `α`, the critical exponent `H ↦ H.criticalExponent` is measurable with
respect to the Chabauty measurable structure on `Subgroup (FreeGroup α)`. -/
@[fun_prop]
theorem measurable_criticalExponent [Finite α] :
    Measurable (fun H : Subgroup (FreeGroup α) ↦ H.criticalExponent) := by
  have heq : (fun H : Subgroup (FreeGroup α) ↦ H.criticalExponent) =
      fun H ↦ (Filter.limsup
        (fun n : ℕ ↦ ENNReal.ofReal (Real.log (H.ballCard n : ℝ) / (n : ℝ)))
        Filter.atTop).toReal :=
    funext criticalExponent_eq_toReal_limsup
  rw [heq]
  refine ENNReal.measurable_toReal.comp (Measurable.limsup fun n ↦ ?_)
  exact ENNReal.measurable_ofReal.comp
    ((Real.measurable_log.comp (measurable_from_top.comp (measurable_ballCard n))).div_const _)

/-- Conjugation by `c : ConjAct (FreeGroup α)` preserves `Subgroup.criticalExponent`. -/
@[simp]
theorem criticalExponent_conjAct_smul [Finite α] (c : ConjAct (FreeGroup α))
    (H : Subgroup (FreeGroup α)) : (c • H).criticalExponent = H.criticalExponent := by
  have heq : c • H = MulAut.conj (ConjAct.ofConjAct c) • H := by
    ext x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply, ← ConjAct.toConjAct_ofConjAct c, ← ConjAct.toConjAct_inv,
      ConjAct.toConjAct_smul, ConjAct.ofConjAct_toConjAct]
  rw [heq, criticalExponent_conj]

end MeasurabilityAndInvariance

/-! ### 2. The Gekhtman–Levit critical-exponent gap theorem for IRSs of free groups -/

section GekhtmanLevitGap

variable {α : Type*}

private lemma countable_freeGroup_of_countable [Countable α] : Countable (FreeGroup α) := by
  classical
  exact FreeGroup.toWord_injective.countable

private lemma conjAct_smul_eq_bot_iff {G : Type*} [Group G] (c : ConjAct G) (H : Subgroup G) :
    c • H = ⊥ ↔ H = ⊥ :=
  ⟨fun h ↦ by simpa using congrArg (c⁻¹ • ·) h, fun h ↦ by simp [h]⟩

private lemma exists_ne_one_measure_inter_mem_ne_zero {G : Type*} [Group G] [Countable G]
    {μ : Measure (Subgroup G)} {B : Set (Subgroup G)} (hB : ∀ H ∈ B, H ≠ ⊥) (hμB : μ B ≠ 0) :
    ∃ w : G, w ≠ 1 ∧ μ (B ∩ {H | w ∈ H}) ≠ 0 := by
  by_contra hno
  push Not at hno
  have hsub : B ⊆ ⋃ w : {w : G // w ≠ 1}, B ∩ {H | w.1 ∈ H} := fun H hH ↦ by
    have ⟨w, hwH, hw1⟩ : ∃ w ∈ H, w ≠ 1 := by
      by_contra h1
      push Not at h1
      exact hB H hH (eq_bot_iff.mpr fun w hw ↦ Subgroup.mem_bot.mpr (h1 w hw))
    exact mem_iUnion.mpr ⟨⟨w, hw1⟩, hH, hwH⟩
  exact hμB (measure_mono_null hsub (measure_iUnion_null fun w ↦ hno w.1 w.2))

private noncomputable def goodConjAvg (α : Type*) [Fintype α] (w : FreeGroup α) (j : ℕ)
    (H : Subgroup (FreeGroup α)) : ℝ≥0∞ :=
  (∑ g ∈ FreeGroup.goodConjWords α w (j + 1),
    ({K : Subgroup (FreeGroup α) | g * w * g⁻¹ ∈ K}).indicator 1 H) /
    ((FreeGroup.goodConjWords α w (j + 1)).card : ℝ≥0∞)

private lemma measurable_goodConjAvg [Fintype α] (w : FreeGroup α) (j : ℕ) :
    Measurable (goodConjAvg α w j) :=
  (Finset.measurable_sum _ fun g _ ↦
    measurable_const.indicator (measurableSet_mem (g * w * g⁻¹))).div_const _

private lemma goodConjAvg_le_one [Fintype α] (w : FreeGroup α) (j : ℕ)
    (H : Subgroup (FreeGroup α)) : goodConjAvg α w j H ≤ 1 := by
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  calc ∑ g ∈ FreeGroup.goodConjWords α w (j + 1),
        ({K : Subgroup (FreeGroup α) | g * w * g⁻¹ ∈ K}).indicator
          (1 : Subgroup (FreeGroup α) → ℝ≥0∞) H
      ≤ ∑ _g ∈ FreeGroup.goodConjWords α w (j + 1), (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun g _ ↦ by
            by_cases hg : g * w * g⁻¹ ∈ H <;> simp [hg]
    _ = ((FreeGroup.goodConjWords α w (j + 1)).card : ℝ≥0∞) := by simp

private lemma lintegral_goodConjAvg_eq [Fintype α] (hα : 2 ≤ Fintype.card α)
    {ν : Measure (Subgroup (FreeGroup α))} {w : FreeGroup α} {p : ℝ≥0∞}
    (hconj : ∀ g : FreeGroup α, ν {H | g * w * g⁻¹ ∈ H} = p) (j : ℕ) :
    ∫⁻ H, goodConjAvg α w j H ∂ν = p := by
  set W := FreeGroup.goodConjWords α w (j + 1)
  have hW_pos : 0 < W.card :=
    lt_of_lt_of_le (Nat.one_le_pow j _ (by omega)) (FreeGroup.card_goodConjWords_succ_ge hα w j)
  have hcard0 : (W.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hW_pos.ne'
  have hcard_top : (W.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hterm (g : FreeGroup α) :
      Measurable (({K : Subgroup (FreeGroup α) | g * w * g⁻¹ ∈ K}).indicator
        (1 : Subgroup (FreeGroup α) → ℝ≥0∞)) :=
    measurable_const.indicator (measurableSet_mem (g * w * g⁻¹))
  have hsum (S : Finset (FreeGroup α)) :
      ∫⁻ H, (∑ g ∈ S, ({K : Subgroup (FreeGroup α) | g * w * g⁻¹ ∈ K}).indicator
        (1 : Subgroup (FreeGroup α) → ℝ≥0∞) H) ∂ν = (S.card : ℝ≥0∞) * p := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert g S hg ih =>
      simp only [Finset.sum_insert hg, Finset.card_insert_of_notMem hg, Nat.cast_add, Nat.cast_one]
      rw [lintegral_add_left (hterm g), lintegral_indicator_one (measurableSet_mem _), hconj g, ih,
        add_mul, one_mul, add_comm]
  simp only [goodConjAvg, div_eq_mul_inv]
  rw [lintegral_mul_const _ (Finset.measurable_sum W fun g _ ↦ hterm g), hsum W,
    mul_comm (W.card : ℝ≥0∞) p, mul_assoc, ENNReal.mul_inv_cancel hcard0 hcard_top, mul_one]

private lemma limsup_goodConjAvg_le [Fintype α] (hα : 2 ≤ Fintype.card α)
    {w : FreeGroup α} (hw : w ≠ 1) {p : ℝ≥0∞} (hp_pos : 0 < p) (hp_ne_top : p ≠ ⊤)
    {H : Subgroup (FreeGroup α)}
    (hcrit : H.criticalExponent ≤ (1 / 2 : ℝ) * Real.log (2 * (Fintype.card α : ℝ) - 1)) :
    Filter.limsup (fun j ↦ goodConjAvg α w j H) Filter.atTop ≤ p / 2 := by
  classical
  set q : ℝ := 2 * (Fintype.card α : ℝ) - 1
  have hq_pos : 0 < q := by
    have : (2 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hα
    linarith
  have hp_real_pos : 0 < p.toReal := ENNReal.toReal_pos hp_pos.ne' hp_ne_top
  set c : ℝ := (p.toReal / 2) / q
  have hc_pos : 0 < c := by positivity
  have hnot_freq : ¬ ∃ᶠ k : ℕ in Filter.atTop,
      c * q ^ k ≤
        (Nat.card {g : FreeGroup α |
          g ∈ FreeGroup.goodConjWords α w k ∧ g * w * g⁻¹ ∈ H} : ℝ) :=
    fun hfreq ↦ not_lt_of_ge hcrit
      (exists_half_log_lt_criticalExponent_of_goodConj_density hα H hw hc_pos hfreq)
  rw [Filter.not_frequently] at hnot_freq
  simp only [not_le] at hnot_freq
  have hev_succ : ∀ᶠ j : ℕ in Filter.atTop,
      (Nat.card {g : FreeGroup α |
        g ∈ FreeGroup.goodConjWords α w (j + 1) ∧ g * w * g⁻¹ ∈ H} : ℝ) <
      c * q ^ (j + 1) := by
    rw [Filter.eventually_atTop] at hnot_freq ⊢
    obtain ⟨N, hN⟩ := hnot_freq
    exact ⟨N, fun j hj ↦ hN (j + 1) (by omega)⟩
  refine Filter.limsup_le_of_le (h := hev_succ.mono fun j hj ↦ ?_)
  set W := FreeGroup.goodConjWords α w (j + 1)
  have hW_ge : (2 * Fintype.card α - 1) ^ j ≤ W.card :=
    FreeGroup.card_goodConjWords_succ_ge hα w j
  have hW_pos : 0 < W.card :=
    lt_of_lt_of_le (Nat.one_le_pow j _ (by omega)) hW_ge
  have hncard : Nat.card {g : FreeGroup α | g ∈ W ∧ g * w * g⁻¹ ∈ H} =
      (W.filter fun g ↦ g * w * g⁻¹ ∈ H).card := by
    rw [show ({g : FreeGroup α | g ∈ W ∧ g * w * g⁻¹ ∈ H} : Set _) =
        ((W.filter fun g ↦ g * w * g⁻¹ ∈ H : Finset _) : Set _) from by ext g; simp,
      Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hncard] at hj
  have hW_real : q ^ j ≤ (W.card : ℝ) := by
    have hq_nat : q = ((2 * Fintype.card α - 1 : ℕ) : ℝ) := by
      have h1 : 1 ≤ 2 * Fintype.card α := by omega
      simp [q, Nat.cast_sub h1]
    rw [hq_nat]
    exact_mod_cast hW_ge
  have hc_pow : c * q ^ (j + 1) = (p.toReal / 2) * q ^ j := by
    dsimp [c]
    rw [pow_succ]
    field_simp [hq_pos.ne']
  have hdiv_real : ((W.filter fun g ↦ g * w * g⁻¹ ∈ H).card : ℝ) / (W.card : ℝ) ≤
      p.toReal / 2 := by
    refine (div_le_iff₀ (Nat.cast_pos.mpr hW_pos)).mpr ?_
    calc ((W.filter fun g ↦ g * w * g⁻¹ ∈ H).card : ℝ)
        ≤ c * q ^ (j + 1) := hj.le
      _ = (p.toReal / 2) * q ^ j := hc_pow
      _ ≤ (p.toReal / 2) * (W.card : ℝ) :=
          mul_le_mul_of_nonneg_left hW_real (by positivity)
  have hsum_eq : ∑ g ∈ W,
      ({K : Subgroup (FreeGroup α) | g * w * g⁻¹ ∈ K}).indicator
        (1 : Subgroup (FreeGroup α) → ℝ≥0∞) H =
      ((W.filter fun g ↦ g * w * g⁻¹ ∈ H).card : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases hg : g * w * g⁻¹ ∈ H <;> simp [hg]
  have hfj_eq : goodConjAvg α w j H =
      ENNReal.ofReal (((W.filter fun g ↦ g * w * g⁻¹ ∈ H).card : ℝ) / (W.card : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hW_pos), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
    dsimp only [goodConjAvg]
    rw [hsum_eq]
  have hp2_eq : ENNReal.ofReal (p.toReal / 2) = p / 2 := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_toReal hp_ne_top,
      ENNReal.ofReal_ofNat]
  rw [hfj_eq, ← hp2_eq]
  exact ENNReal.ofReal_le_ofReal hdiv_real

/-- **Gekhtman–Levit Critical-Exponent Gap Theorem for Free Groups**: if `2 ≤ Fintype.card α` and
`μ` is an invariant random subgroup of `FreeGroup α`, then `μ`-almost every subgroup `H` satisfies
either `H = ⊥` or `(1 / 2) * Real.log (2 * Fintype.card α - 1) < H.criticalExponent`. -/
theorem ae_eq_bot_or_half_log_lt_criticalExponent_of_isInvariantRandomSubgroup
    [Fintype α] (hα : 2 ≤ Fintype.card α)
    (μ : Measure (Subgroup (FreeGroup α))) [IsInvariantRandomSubgroup (FreeGroup α) μ] :
    ∀ᵐ H ∂μ, H = ⊥ ∨
      (1 / 2 : ℝ) * Real.log (2 * (Fintype.card α : ℝ) - 1) < H.criticalExponent := by
  have _ : Countable (FreeGroup α) := countable_freeGroup_of_countable
  -- Step 1: Isolate the conjugation-invariant bad set `B`.
  set q : ℝ := 2 * (Fintype.card α : ℝ) - 1
  set B : Set (Subgroup (FreeGroup α)) :=
    {H | H ≠ ⊥ ∧ H.criticalExponent ≤ (1 / 2 : ℝ) * Real.log q}
  have hB_compl : {H : Subgroup (FreeGroup α) |
      ¬ (H = ⊥ ∨ (1 / 2 : ℝ) * Real.log q < H.criticalExponent)} = B := by
    ext H
    simp [B, not_or]
  rw [ae_iff, hB_compl]
  by_contra hB_ne
  have hB_meas : MeasurableSet B :=
    (isClosed_singleton (x := (⊥ : Subgroup (FreeGroup α)))).measurableSet.compl.inter
      (measurableSet_Iic.preimage measurable_criticalExponent)
  have hB_inv (c : ConjAct (FreeGroup α)) : (c • ·) ⁻¹' B = B := by
    ext H
    simp [B, conjAct_smul_eq_bot_iff, criticalExponent_conjAct_smul]
  -- Step 2: Find a nontrivial word `w` with positive restricted mass `p`, invariant under
  -- conjugation.
  obtain ⟨w, hw, hp_ne⟩ :=
    exists_ne_one_measure_inter_mem_ne_zero (B := B) (fun _ hH ↦ hH.1) hB_ne
  set p : ℝ≥0∞ := μ (B ∩ {H | w ∈ H})
  have hp_pos : 0 < p := pos_iff_ne_zero.mpr hp_ne
  have hp_ne_top : p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
  set ν : Measure (Subgroup (FreeGroup α)) := μ.restrict B
  have hconj_nu (g : FreeGroup α) : ν {H | g * w * g⁻¹ ∈ H} = p := by
    rw [Measure.restrict_apply (measurableSet_mem (g * w * g⁻¹)), Set.inter_comm]
    have hpre : (ConjAct.toConjAct g⁻¹ • ·) ⁻¹' (B ∩ {H | w ∈ H}) =
        B ∩ {H | g * w * g⁻¹ ∈ H} := by
      ext H
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
      have hB_iff : ConjAct.toConjAct g⁻¹ • H ∈ B ↔ H ∈ B := by
        simpa using Set.ext_iff.mp (hB_inv (ConjAct.toConjAct g⁻¹)) H
      have hw_iff : w ∈ ConjAct.toConjAct g⁻¹ • H ↔ g * w * g⁻¹ ∈ H := by
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv,
          ConjAct.toConjAct_smul]
      rw [hB_iff, hw_iff]
    rw [← hpre, measure_preimage_smul]
  -- Step 3: Average conjugate membership over cancellation-free conjugators and apply
  -- reverse Fatou on `ν = μ.restrict B`.
  have hfatou := MeasureTheory.limsup_lintegral_le (μ := ν) (f := goodConjAvg α w)
    (fun _ ↦ 1) (measurable_goodConjAvg w)
    (fun j ↦ Filter.Eventually.of_forall (goodConjAvg_le_one w j))
    (by simp [measure_ne_top ν Set.univ])
  simp only [lintegral_goodConjAvg_eq hα hconj_nu, Filter.limsup_const] at hfatou
  -- Step 4: Bound the integrated limsup by `p / 2` to contradict `0 < p < ∞`.
  have hint_le : ∫⁻ H, Filter.limsup (fun j ↦ goodConjAvg α w j H) Filter.atTop ∂ν ≤ p / 2 := by
    calc ∫⁻ H, Filter.limsup (fun j ↦ goodConjAvg α w j H) Filter.atTop ∂ν
        ≤ ∫⁻ _H, (p / 2) ∂ν :=
          lintegral_mono_ae ((ae_restrict_mem hB_meas).mono fun H (hH : H ∈ B) ↦
            limsup_goodConjAvg_le hα hw hp_pos hp_ne_top hH.2)
      _ = (p / 2) * ν Set.univ := by simp
      _ ≤ (p / 2) * 1 := by
          gcongr
          rw [Measure.restrict_apply_univ]
          exact prob_le_one
      _ = p / 2 := mul_one _
  have hp_real_le : p.toReal ≤ (p / 2).toReal :=
    ENNReal.toReal_mono (ENNReal.div_ne_top hp_ne_top two_ne_zero) (hfatou.trans hint_le)
  rw [ENNReal.toReal_div, ENNReal.toReal_ofNat] at hp_real_le
  linarith [ENNReal.toReal_pos hp_pos.ne' hp_ne_top]

/-- If `2 ≤ Fintype.card α` and `μ` is an invariant random subgroup of `FreeGroup α` with no atom
at the trivial subgroup (`μ {⊥} = 0`), then `μ`-almost every subgroup `H` satisfies
`(1 / 2) * Real.log (2 * Fintype.card α - 1) < H.criticalExponent`. -/
theorem ae_half_log_lt_criticalExponent_of_isInvariantRandomSubgroup_of_bot_null
    [Fintype α] (hα : 2 ≤ Fintype.card α)
    (μ : Measure (Subgroup (FreeGroup α))) [IsInvariantRandomSubgroup (FreeGroup α) μ]
    (hbot : μ {⊥} = 0) :
    ∀ᵐ H ∂μ, (1 / 2 : ℝ) * Real.log (2 * (Fintype.card α : ℝ) - 1) < H.criticalExponent := by
  have hne_bot : ∀ᵐ H ∂μ, H ≠ ⊥ := by
    rw [ae_iff]
    simpa using hbot
  filter_upwards [ae_eq_bot_or_half_log_lt_criticalExponent_of_isInvariantRandomSubgroup hα μ,
    hne_bot] with H hgap hne
  exact hgap.resolve_left hne

/-- For any ergodic invariant random subgroup `μ` of a finitely generated free group `FreeGroup α`,
the critical exponent `H.criticalExponent` is `μ`-almost everywhere constant. -/
theorem exists_ae_eq_const_criticalExponent_of_isErgodicIRS
    [Finite α] (μ : Measure (Subgroup (FreeGroup α))) [IsErgodicIRS (FreeGroup α) μ] :
    ∃ c : ℝ, ∀ᵐ H ∂μ, H.criticalExponent = c :=
  exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU ↦
    eventuallyEmptyOrUniv_iff.mp <|
      ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := ConjAct (FreeGroup α)) (μ := μ)
        (hU.preimage measurable_criticalExponent) fun c ↦ by
        rw [show ((c • ·) ⁻¹' ((fun H : Subgroup (FreeGroup α) ↦ H.criticalExponent) ⁻¹' U)) =
          (fun H ↦ H.criticalExponent) ⁻¹' U by ext H; simp]

/-- **Ergodic Critical-Exponent Dichotomy in Free Groups**: for any ergodic invariant random
subgroup `μ` of `FreeGroup α` (`2 ≤ Fintype.card α`), either `H = ⊥` holds `μ`-almost everywhere or
`(1 / 2) * Real.log (2 * Fintype.card α - 1) < H.criticalExponent` holds `μ`-almost everywhere. -/
theorem eq_dirac_bot_or_ae_half_log_lt_criticalExponent_of_isErgodicIRS
    [Fintype α] (hα : 2 ≤ Fintype.card α)
    (μ : Measure (Subgroup (FreeGroup α))) [IsErgodicIRS (FreeGroup α) μ] :
    (∀ᵐ H ∂μ, H = ⊥) ∨
      (∀ᵐ H ∂μ, (1 / 2 : ℝ) * Real.log (2 * (Fintype.card α : ℝ) - 1) < H.criticalExponent) := by
  have _ : Countable (FreeGroup α) := countable_freeGroup_of_countable
  have hmeas_bot : MeasurableSet {(⊥ : Subgroup (FreeGroup α))} := isClosed_singleton.measurableSet
  have hae := eventuallyEmptyOrUniv_iff.mp <|
    ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq (G := ConjAct (FreeGroup α)) (μ := μ)
      hmeas_bot fun c ↦ by
      rw [show ((c • ·) ⁻¹' {(⊥ : Subgroup (FreeGroup α))}) = {⊥} by
        ext H; simp [conjAct_smul_eq_bot_iff]]
  rcases hae with hall | hnone
  · left
    exact hall
  · right
    filter_upwards [ae_eq_bot_or_half_log_lt_criticalExponent_of_isInvariantRandomSubgroup hα μ,
      hnone] with H hgap hne
    exact hgap.resolve_left hne

end GekhtmanLevitGap

/-! ### 3. Nontrivial positive and sharpness witnesses on `FreeGroup (Fin 2)` -/

section Witnesses

/-- Positive nontrivial ergodic IRS witness on `FreeGroup (Fin 2)`: the Dirac measure at the
proper nontrivial index-`2` subgroup `Subgroup.freeGroupParitySubgroup` is an ergodic IRS assigning
measure `0` to `{⊥}` and satisfying `(1 / 2) * Real.log 3 < H.criticalExponent` almost surely. -/
theorem isErgodicIRS_dirac_freeGroupParitySubgroup_criticalExponent :
    let μ : Measure (Subgroup (FreeGroup (Fin 2))) := Measure.dirac freeGroupParitySubgroup
    IsErgodicIRS (FreeGroup (Fin 2)) μ ∧
      μ {⊥} = 0 ∧
      ∀ᵐ H ∂μ, (1 / 2 : ℝ) * Real.log 3 < H.criticalExponent := by
  intro μ
  have _ : Countable (FreeGroup (Fin 2)) := countable_freeGroup_of_countable
  have _ : freeGroupParitySubgroup.Normal :=
    freeGroupParitySubgroup_def ▸ freeGroupParityHom.normal_ker
  have herg : IsErgodicIRS (FreeGroup (Fin 2)) μ :=
    isErgodicIRS_dirac_of_normal freeGroupParitySubgroup
  have hbot : μ {⊥} = 0 := by
    rw [Measure.dirac_apply' _ isClosed_singleton.measurableSet]
    simp [freeGroupParitySubgroup_ne_bot_and_ne_top.1]
  refine ⟨herg, hbot, ?_⟩
  have hae := ae_half_log_lt_criticalExponent_of_isInvariantRandomSubgroup_of_bot_null
    (α := Fin 2) (by decide) μ hbot
  have h3 : (2 * (Fintype.card (Fin 2) : ℝ) - 1) = 3 := by norm_num
  rwa [h3] at hae

private lemma toWord_of_pow (i : Fin 2) :
    ∀ m : ℕ, ((FreeGroup.of i) ^ m).toWord = List.replicate m (i, true)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, ← FreeGroup.mk_toWord (x := (FreeGroup.of i) ^ m), toWord_of_pow i m,
      FreeGroup.of, FreeGroup.mul_mk, FreeGroup.toWord_mk, ← List.replicate_succ']
    exact FreeGroup.IsReduced.reduce_eq (List.isChain_replicate_of_rel _ fun _ ↦ rfl)

private lemma length_toWord_of_zpow (i : Fin 2) (k : ℤ) :
    ((FreeGroup.of i) ^ k).toWord.length = k.natAbs := by
  cases k with
  | ofNat m =>
    simp [toWord_of_pow i m]
  | negSucc m =>
    rw [Int.natAbs_negSucc, zpow_negSucc, FreeGroup.toWord_inv, FreeGroup.invRev_length,
      toWord_of_pow i (m + 1), List.length_replicate]

private lemma ballCard_zpowers_of_le (i : Fin 2) (n : ℕ) :
    (Subgroup.zpowers (FreeGroup.of i)).ballCard n ≤ 2 * n + 1 := by
  classical
  rw [ballCard_eq_card_filter]
  set I : Finset ℤ := Finset.Icc (-(n : ℤ)) (n : ℤ)
  have hsub : (FreeGroup.wordBallFinset (Fin 2) n).filter
      (· ∈ Subgroup.zpowers (FreeGroup.of i)) ⊆ I.image (fun k : ℤ ↦ (FreeGroup.of i) ^ k) := by
    intro g hg
    rw [Finset.mem_filter, FreeGroup.mem_wordBallFinset_iff, Subgroup.mem_zpowers_iff] at hg
    obtain ⟨hlen, k, rfl⟩ := hg
    rw [length_toWord_of_zpow] at hlen
    refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ?_, rfl⟩
    have hk : |k| ≤ (n : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hlen
    exact abs_le.mp hk
  calc ((FreeGroup.wordBallFinset (Fin 2) n).filter
        (· ∈ Subgroup.zpowers (FreeGroup.of i))).card
      ≤ (I.image (fun k : ℤ ↦ (FreeGroup.of i) ^ k)).card := Finset.card_le_card hsub
    _ ≤ I.card := Finset.card_image_le
    _ = 2 * n + 1 := by
        simp only [I, Int.card_Icc]
        omega

/-- Sharpness witness on `FreeGroup (Fin 2)`: the nontrivial cyclic subgroup generated by
`FreeGroup.of 0` has critical exponent `0`, strictly below `(1 / 2) * Real.log 3`. -/
theorem criticalExponent_zpowers_of_fin_two :
    let H : Subgroup (FreeGroup (Fin 2)) := Subgroup.zpowers (FreeGroup.of 0)
    H ≠ ⊥ ∧ H.criticalExponent = 0 ∧ H.criticalExponent < (1 / 2 : ℝ) * Real.log 3 := by
  intro H
  have hne : H ≠ ⊥ := by
    intro hbot
    have hmem : FreeGroup.of (0 : Fin 2) ∈ H := Subgroup.mem_zpowers _
    rw [hbot, Subgroup.mem_bot] at hmem
    exact FreeGroup.of_ne_one 0 hmem
  have hcrit : H.criticalExponent = 0 := by
    refine le_antisymm ?_ H.criticalExponent_nonneg
    rw [H.criticalExponent_def]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    rw [zero_add]
    set ε' : ℝ := ε / 2
    have hε' : 0 < ε' := half_pos hε
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / ε' ^ 2)
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        Real.log (H.ballCard n : ℝ) / (n : ℝ) ≤ ε' := by
      filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
      have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hnN : 8 / ε' ^ 2 < (n : ℝ) :=
        lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hn)
      have hquad : 2 * (n : ℝ) + 1 ≤ (1 + (ε' / 2) * (n : ℝ)) ^ 2 := by
        have hsq : 8 < (n : ℝ) * ε' ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hε')).mp hnN
        nlinarith
      have hexp : (1 + (ε' / 2) * (n : ℝ)) ^ 2 ≤ Real.exp (ε' * (n : ℝ)) := by
        calc (1 + (ε' / 2) * (n : ℝ)) ^ 2
            ≤ (Real.exp ((ε' / 2) * (n : ℝ))) ^ 2 := by
              gcongr
              linarith [Real.add_one_le_exp ((ε' / 2) * (n : ℝ))]
          _ = Real.exp (ε' * (n : ℝ)) := by
              rw [sq, ← Real.exp_add]
              ring_nf
      have hlog : Real.log (H.ballCard n : ℝ) ≤ ε' * (n : ℝ) := by
        calc Real.log (H.ballCard n : ℝ)
            ≤ Real.log (2 * (n : ℝ) + 1) :=
              Real.log_le_log (by exact_mod_cast H.one_le_ballCard n)
                (by exact_mod_cast ballCard_zpowers_of_le 0 n)
          _ ≤ Real.log (Real.exp (ε' * (n : ℝ))) :=
              Real.log_le_log (by positivity) (hquad.trans hexp)
          _ = ε' * (n : ℝ) := Real.log_exp _
      exact (div_le_iff₀ hn_pos).mpr hlog
    have hle : Filter.limsup (fun n : ℕ ↦ Real.log (H.ballCard n : ℝ) / (n : ℝ)) Filter.atTop ≤
        ε' := Filter.limsup_le_of_le H.isCoboundedUnder_log_ballCard_div hev
    dsimp only [ε'] at hle
    linarith
  refine ⟨hne, hcrit, ?_⟩
  rw [hcrit]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith

/-- Sharpness of conjugation-invariance in the Gekhtman–Levit theorem: on `FreeGroup (Fin 2)`, the
Dirac probability measure at `Subgroup.zpowers (FreeGroup.of 0)` is a probability measure supported
on nontrivial subgroups of critical exponent `0 < (1 / 2) * Real.log 3`, and is not an invariant
random subgroup. -/
theorem not_isInvariantRandomSubgroup_dirac_zpowers_fin_two :
    ¬ IsInvariantRandomSubgroup (FreeGroup (Fin 2))
        (Measure.dirac (Subgroup.zpowers (FreeGroup.of 0))) := by
  intro hIRS
  have _ : Countable (FreeGroup (Fin 2)) := countable_freeGroup_of_countable
  obtain ⟨hne, _, hlt⟩ := criticalExponent_zpowers_of_fin_two
  have hae := ae_eq_bot_or_half_log_lt_criticalExponent_of_isInvariantRandomSubgroup
    (α := Fin 2) (by decide) (Measure.dirac (Subgroup.zpowers (FreeGroup.of 0)))
  have h3 : (2 * (Fintype.card (Fin 2) : ℝ) - 1) = 3 := by norm_num
  rw [h3] at hae
  have hmeas : MeasurableSet {H : Subgroup (FreeGroup (Fin 2)) |
      H = ⊥ ∨ (1 / 2 : ℝ) * Real.log 3 < H.criticalExponent} :=
    isClosed_singleton.measurableSet.union (measurableSet_Ioi.preimage measurable_criticalExponent)
  rcases (ae_dirac_iff hmeas).mp hae with hbot | hgt
  · exact hne hbot
  · exact lt_irrefl _ (hlt.trans hgt)

end Witnesses

end Subgroup
