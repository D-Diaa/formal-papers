module

public import PaperLib.Probability.Decision.BeliefFunction.Qualitative

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinite Sharpness Counterexamples for Qualitative Uncertainty Orderings

This module constructs infinite sharpness counterexamples showing that finiteness of `W` is
essential in the finite qualitative representation theorems of
`PaperLib.Probability.Decision.BeliefFunction.Qualitative`:

- **Uncountable well-order sharpness**
  (`PaperLib.ProbabilityTheory.exists_kpsOrder_no_capacity_of_uncountable`,
  `PaperLib.ProbabilityTheory.exists_infinite_kpsOrder_no_capacity`): over any uncountable type `W`
  (and hence in every universe `u` via `ULift.{u} ℝ`), the lexicographic order induced by
  `WellOrderingRel` satisfies `Q1`–`Q3`, `PM`, and `KPS_m` for every `m`, yet agrees with no
  monotone set function `μ : Set W → ℝ`.
- **Countable dyadic–hyperfilter sharpness**
  (`PaperLib.ProbabilityTheory.exists_infinite_muKPS_no_probMeasure`): over `W = ℕ`, combining
  `∑' n ∈ X, (1 / 2) ^ (n + 1)` lexicographically with `Filter.hyperfilter ℕ` yields a
  normalized capacity satisfying `PM` and `KPS_m` for all `m` that agrees with no finitely additive
  probability measure.
-/

public section

namespace PaperLib.ProbabilityTheory

/-! ### Infinite sharpness counterexamples -/

section InfiniteCounterexamples
section WellOrderLex

private def wellOrderLexLt {W : Type*} (r : W → W → Prop) (X Y : Set W) : Prop :=
  ∃ w : W, w ∉ X ∧ w ∈ Y ∧ ∀ v : W, r v w → (v ∈ X ↔ v ∈ Y)

private def wellOrderLexLe {W : Type*} (r : W → W → Prop) (X Y : Set W) : Prop :=
  X = Y ∨ wellOrderLexLt r X Y

private lemma wellOrderLexLt_asymm {W : Type*} {r : W → W → Prop} [IsWellOrder W r]
    {X Y : Set W} (hXY : wellOrderLexLt r X Y) (hYX : wellOrderLexLt r Y X) : False := by
  obtain ⟨w₁, hw₁X, hw₁Y, hw₁min⟩ := hXY
  obtain ⟨w₂, hw₂Y, hw₂X, hw₂min⟩ := hYX
  rcases trichotomous_of r w₁ w₂ with hlt | rfl | hgt
  · exact hw₁X ((hw₂min w₁ hlt).mp hw₁Y)
  · exact hw₂Y hw₁Y
  · exact hw₂Y ((hw₁min w₂ hgt).mp hw₂X)

private lemma wellOrderLexLe_isLinearOrderRel {W : Type*} (r : W → W → Prop) [IsWellOrder W r] :
    IsLinearOrderRel (wellOrderLexLe r) := by
  refine (isLinearOrderRel_iff _).mpr
    ⟨(isTotalPreorderRel_iff _).mpr ⟨fun X Y ↦ ?_, fun X Y Z hXY hYZ ↦ ?_⟩,
      fun X Y hXY hYX ↦ ?_⟩
  · by_cases hXY : X = Y
    · exact Or.inl (Or.inl hXY)
    · let S : Set W := {w : W | ¬ (w ∈ X ↔ w ∈ Y)}
      have hSne : S.Nonempty := by_contra fun h ↦ by
        rw [Set.not_nonempty_iff_eq_empty] at h
        apply hXY; ext w; by_contra hd; exact Set.notMem_empty w (h ▸ (hd : w ∈ S))
      let wf : WellFounded r := IsWellOrder.wf; let w := wf.min S hSne
      have hw_min : ∀ v, r v w → (v ∈ X ↔ v ∈ Y) := fun v hvw ↦
        by_contra fun hv ↦ wf.not_lt_min S hv hvw
      by_cases hwX : w ∈ X
      · exact Or.inr (Or.inr ⟨w, fun h ↦ wf.min_mem S hSne ⟨fun _ ↦ h, fun _ ↦ hwX⟩,
          hwX, fun v hvw ↦ (hw_min v hvw).symm⟩)
      · exact Or.inl (Or.inr ⟨w, hwX, by_contra fun h ↦ wf.min_mem S hSne
          ⟨fun a ↦ absurd a hwX, fun a ↦ absurd a h⟩, hw_min⟩)
  · rcases hXY with rfl | ⟨w₁, hw₁X, hw₁Y, hw₁min⟩
    · exact hYZ
    · rcases hYZ with rfl | ⟨w₂, hw₂Y, hw₂Z, hw₂min⟩
      · exact Or.inr ⟨w₁, hw₁X, hw₁Y, hw₁min⟩
      · rcases trichotomous_of r w₁ w₂ with hlt | rfl | hgt
        · exact Or.inr ⟨w₁, hw₁X, (hw₂min w₁ hlt).mp hw₁Y, fun v hvw ↦
            (hw₁min v hvw).trans (hw₂min v (trans_of r hvw hlt))⟩
        · exact absurd hw₁Y hw₂Y
        · exact Or.inr ⟨w₂, mt (hw₁min w₂ hgt).mp hw₂Y, hw₂Z, fun v hvw ↦
            (hw₁min v (trans_of r hvw hgt)).trans (hw₂min v hvw)⟩
  · rcases hXY with rfl | hXY
    · rfl
    · rcases hYX with rfl | hYX
      · rfl
      · exact absurd hYX (fun h ↦ wellOrderLexLt_asymm hXY h)

private lemma wellOrderLexLe_mono {W : Type*} (r : W → W → Prop) [IsWellOrder W r] :
    SatisfiesQualMono (wellOrderLexLe r) := (satisfiesQualMono_iff _).mpr fun X Y hXY ↦ by
  by_cases heq : X = Y
  · exact Or.inl heq
  · let S : Set W := Y \ X
    have hSne : S.Nonempty := by_contra fun h ↦ by
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
      exact heq (Set.Subset.antisymm hXY h)
    let wf : WellFounded r := IsWellOrder.wf; let w := wf.min S hSne
    have hw_mem : w ∈ Y \ X := wf.min_mem S hSne
    refine Or.inr ⟨w, hw_mem.2, hw_mem.1, fun v hvw ↦ ⟨fun hvX ↦ hXY hvX, fun hvY ↦ ?_⟩⟩
    by_contra hvX; exact wf.not_lt_min S ⟨hvY, hvX⟩ hvw

private lemma wellOrderLexLe_kps {W : Type*} (r : W → W → Prop) [IsWellOrder W r] (m : ℕ) :
    SatisfiesQualKPS (wellOrderLexLe r) m := by
  classical
  rw [satisfiesQualKPS_iff]
  intro X Y hle hbal
  by_cases hall : ∀ i : Fin (m + 1), X i = Y i
  · exact Or.inl (hall (Fin.last m)).symm
  · push Not at hall
    let S : Set W := {w : W | ∃ i : Fin (m + 1), ¬ (w ∈ X i ↔ w ∈ Y i)}
    have hSne : S.Nonempty := by_contra fun h ↦ by
      obtain ⟨i, hi⟩ := hall; rw [Set.not_nonempty_iff_eq_empty] at h
      apply hi; ext w; by_contra hd; exact Set.notMem_empty w (h ▸ (⟨i, hd⟩ : w ∈ S))
    let wf : WellFounded r := IsWellOrder.wf; let w₀ := wf.min S hSne
    have hw₀_min : ∀ v, r v w₀ → ∀ i : Fin (m + 1), (v ∈ X i ↔ v ∈ Y i) := fun v hvw i ↦
      by_contra fun hv ↦ wf.not_lt_min S ⟨i, hv⟩ hvw
    have hpref_le : ∀ i : Fin m, (if w₀ ∈ X i.castSucc then (1 : ℕ) else 0) ≤
        (if w₀ ∈ Y i.castSucc then 1 else 0) := fun i ↦ by
      by_cases hX : w₀ ∈ X i.castSucc
      · by_cases hY : w₀ ∈ Y i.castSucc
        · simp [hX, hY]
        · exfalso; rcases hle i with heq | hlt_XY
          · exact hY (heq ▸ hX)
          · exact wellOrderLexLt_asymm hlt_XY
              ⟨w₀, hY, hX, fun v hvw ↦ (hw₀_min v hvw i.castSucc).symm⟩
      · simp [hX]
    have hsum_eq : (∑ i : Fin (m + 1), if w₀ ∈ X i then (1 : ℕ) else 0) =
        ∑ i : Fin (m + 1), if w₀ ∈ Y i then 1 else 0 := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter] using hbal w₀
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hsum_eq
    have hsum_pref := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpref_le i
    by_cases hlast : w₀ ∉ Y (Fin.last m) ∧ w₀ ∈ X (Fin.last m)
    · exact Or.inr ⟨w₀, hlast.1, hlast.2, fun v hvw ↦ (hw₀_min v hvw (Fin.last m)).symm⟩
    · exfalso
      have hlast_le : (if w₀ ∈ X (Fin.last m) then (1 : ℕ) else 0) ≤
          (if w₀ ∈ Y (Fin.last m) then 1 else 0) := by
        by_cases hX : w₀ ∈ X (Fin.last m)
        · have hY : w₀ ∈ Y (Fin.last m) := by_contra fun hY ↦ hlast ⟨hY, hX⟩
          simp [hX, hY]
        · simp [hX]
      have hpref_eq : ∀ i : Fin m, (w₀ ∈ X i.castSucc ↔ w₀ ∈ Y i.castSucc) := fun i ↦ by
        have : (if w₀ ∈ X i.castSucc then (1 : ℕ) else 0) =
            (if w₀ ∈ Y i.castSucc then 1 else 0) := by_contra fun hne ↦ by
          have := Finset.sum_lt_sum (fun j _ ↦ hpref_le j) ⟨i, Finset.mem_univ _, by
            have := hpref_le i; omega⟩
          omega
        by_cases hX : w₀ ∈ X i.castSucc <;> by_cases hY : w₀ ∈ Y i.castSucc <;> simp_all
      have hlast_eq : w₀ ∈ X (Fin.last m) ↔ w₀ ∈ Y (Fin.last m) := by
        have : (if w₀ ∈ X (Fin.last m) then (1 : ℕ) else 0) =
            (if w₀ ∈ Y (Fin.last m) then 1 else 0) := by omega
        by_cases hX : w₀ ∈ X (Fin.last m) <;> by_cases hY : w₀ ∈ Y (Fin.last m) <;> simp_all
      obtain ⟨i, hi⟩ := wf.min_mem S hSne
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · exact hi (hpref_eq j)
      · exact hi hlast_eq

end WellOrderLex

/-- **Uncountable well-order sharpness theorem**: on any uncountable type `W`, the lexicographic
order induced by `WellOrderingRel` on `Set W` is a linear order satisfying `Q1`–`Q3`, `PM`, and
`KPS_m` for every `m`, yet no monotone set function `μ : Set W → ℝ` agrees with it. -/
theorem exists_kpsOrder_no_capacity_of_uncountable {W : Type*} [Uncountable W] :
    ∃ r : Set W → Set W → Prop,
      IsLinearOrderRel r ∧ SatisfiesQualBounds r ∧ SatisfiesQualNontriv r ∧
        SatisfiesQualMono r ∧ SatisfiesQualPM r ∧ (∀ m, SatisfiesQualKPS r m) ∧
        ¬ ∃ μ : Set W → ℝ, Monotone μ ∧ AgreesWith μ r := by
  let rWO : W → W → Prop := WellOrderingRel
  have : IsWellOrder W rWO := inferInstance
  let r := wellOrderLexLe rWO
  have hlin := wellOrderLexLe_isLinearOrderRel rWO
  have hQ3 := wellOrderLexLe_mono rWO
  have hQ3' := (satisfiesQualMono_iff _).mp hQ3
  have hKPS := wellOrderLexLe_kps rWO
  refine ⟨r, hlin,
    (satisfiesQualBounds_iff _).mpr fun X ↦ ⟨hQ3' (Set.empty_subset X), hQ3' (Set.subset_univ X)⟩,
    (satisfiesQualNontriv_iff _).mpr fun h ↦
      Set.univ_nonempty.ne_empty (hlin.antisymm h (hQ3' (Set.empty_subset _))),
    hQ3, satisfiesQualPM_of_kps_one hQ3 (hKPS 1), hKPS, ?_⟩
  rintro ⟨μ, hmono, hagree⟩
  let Iio : W → Set W := fun w ↦ {v : W | rWO v w}
  let Iic : W → Set W := fun w ↦ {v : W | rWO v w ∨ v = w}
  have hrat : ∀ w : W, ∃ q : ℚ, μ (Iio w) < (q : ℝ) ∧ (q : ℝ) < μ (Iic w) := fun w ↦
    exists_rat_btwn ((hagree.strict_iff (Iio w) (Iic w)).mp
      ⟨hQ3' (fun _ ↦ Or.inl), fun hrev ↦ by
        have hw : w ∈ Iic w := Or.inr rfl
        rw [← hlin.antisymm (hQ3' (fun _ ↦ Or.inl)) hrev] at hw
        exact irrefl_of rWO w hw⟩)
  let q : W → ℚ := fun w ↦ (hrat w).choose
  have hq_inj : Function.Injective q := fun w₁ w₂ hq_eq ↦ by
    have hq12 : (q w₁ : ℝ) = (q w₂ : ℝ) := congrArg (Rat.cast : ℚ → ℝ) hq_eq
    rcases trichotomous_of rWO w₁ w₂ with hlt | rfl | hgt
    · linarith [(hrat w₁).choose_spec.2, (hrat w₂).choose_spec.1,
        hmono (fun v hv ↦ hv.elim (fun h ↦ trans_of rWO h hlt) (· ▸ hlt) : Iic w₁ ⊆ Iio w₂)]
    · rfl
    · linarith [(hrat w₂).choose_spec.2, (hrat w₁).choose_spec.1,
        hmono (fun v hv ↦ hv.elim (fun h ↦ trans_of rWO h hgt) (· ▸ hgt) : Iic w₂ ⊆ Iio w₁)]
  exact Uncountable.not_countable hq_inj.countable

/-- Universe-polymorphic infinite sharpness counterexample: in every universe `u`, there exists
an infinite type `W : Type u` and a linear order `r : Set W → Set W → Prop` satisfying
`Q1`–`Q3`, `PM`, and `KPS_m` for all `m`, yet admitting no agreeing capacity, uncertainty measure,
or finitely additive probability measure. -/
theorem exists_infinite_kpsOrder_no_capacity.{u} :
    ∃ (W : Type u) (r : Set W → Set W → Prop),
      Infinite W ∧ IsLinearOrderRel r ∧ SatisfiesQualBounds r ∧
        SatisfiesQualNontriv r ∧ SatisfiesQualMono r ∧ SatisfiesQualPM r ∧
        (∀ m, SatisfiesQualKPS r m) ∧
        (¬ ∃ μ : Set W → ℝ, IsCapacity μ ∧ AgreesWith μ r) ∧
        (¬ ∃ μ : Set W → ℝ, IsUncertaintyMeasure μ ∧ AgreesWith μ r) ∧
        (¬ ∃ μ : Set W → ℝ, IsFiniteAdditiveProb μ ∧ AgreesWith μ r) := by
  have hunc : Uncountable (ULift.{u} ℝ) := by
    rw [uncountable_iff_not_countable, countable_iff_exists_injective]
    rintro ⟨f, hf⟩
    have hle : Cardinal.mk ℝ ≤ Cardinal.aleph0 :=
      (Cardinal.mk_le_of_injective (hf.comp fun _ _ h ↦ ULift.up.inj h)).trans (by simp)
    exact (Cardinal.mk_real ▸ Cardinal.aleph0_lt_continuum).not_ge hle
  obtain ⟨r, hlin, hQ1, hQ2, hQ3, hPM, hKPS, hno⟩ :=
    exists_kpsOrder_no_capacity_of_uncountable (W := ULift.{u} ℝ)
  exact ⟨ULift.{u} ℝ, r, inferInstance, hlin, hQ1, hQ2, hQ3, hPM, hKPS,
    fun ⟨μ, hμ, ha⟩ ↦ hno ⟨μ, fun _ _ h ↦ hμ.mono h, ha⟩,
    fun ⟨μ, hμ, ha⟩ ↦ hno ⟨μ, fun _ _ h ↦ hμ.mono h, ha⟩,
    fun ⟨μ, hμ, ha⟩ ↦ hno ⟨μ, fun _ _ h ↦ hμ.mono h, ha⟩⟩

section DyadicHyperfilter

private noncomputable def dyadicWeight (X : Set ℕ) : ℝ := by
  classical exact ∑' n : ℕ, if n ∈ X then ((1 : ℝ) / 2) ^ (n + 1) else 0

private lemma summable_half_pow_succ : Summable (fun n : ℕ ↦ ((1 : ℝ) / 2) ^ (n + 1)) := by
  simpa [pow_succ'] using hasSum_geometric_two.summable.mul_left ((1 : ℝ) / 2)

private lemma tsum_half_pow_succ : (∑' n : ℕ, ((1 : ℝ) / 2) ^ (n + 1)) = 1 := by
  rw [show (∑' n : ℕ, ((1 : ℝ) / 2) ^ (n + 1)) = ((1 : ℝ) / 2) * ∑' n : ℕ, ((1 : ℝ) / 2) ^ n from by
    rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by ring, tsum_geometric_two]; norm_num

private lemma summable_dyadicWeight (X : Set ℕ) :
    Summable (fun n : ℕ ↦ by classical exact if n ∈ X then ((1 : ℝ) / 2) ^ (n + 1) else 0) := by
  classical
  exact summable_half_pow_succ.of_nonneg_of_le
    (fun n ↦ by split_ifs <;> positivity) (fun n ↦ by split_ifs <;> [exact le_rfl; positivity])

private lemma dyadicWeight_mono {X Y : Set ℕ} (hXY : X ⊆ Y) :
    dyadicWeight X ≤ dyadicWeight Y := by
  classical
  refine (summable_dyadicWeight X).tsum_le_tsum (fun n ↦ ?_) (summable_dyadicWeight Y)
  split_ifs with hX hY
  · exact le_rfl
  · exact absurd (hXY hX) hY
  · positivity
  · exact le_rfl

private lemma dyadicWeight_sdiff_add {X Y : Set ℕ} (hXY : X ⊆ Y) :
    dyadicWeight (Y \ X) + dyadicWeight X = dyadicWeight Y := by
  classical
  rw [dyadicWeight, dyadicWeight, dyadicWeight,
    ← (summable_dyadicWeight (Y \ X)).tsum_add (summable_dyadicWeight X)]
  refine tsum_congr fun n ↦ ?_
  by_cases hnX : n ∈ X
  · simp [hnX, hXY hnX]
  · by_cases hnY : n ∈ Y <;> simp [hnX, hnY]

private lemma dyadicWeight_singleton (k : ℕ) :
    dyadicWeight {k} = ((1 : ℝ) / 2) ^ (k + 1) := by
  classical
  rw [dyadicWeight, tsum_eq_single k]
  · simp
  · intro n hn; simp [hn]

private lemma dyadicWeight_eq_imp_finite_cofinite {X Y : Set ℕ} (hne : X ≠ Y)
    (heq : dyadicWeight X = dyadicWeight Y) :
    (X.Finite ∧ Yᶜ.Finite) ∨ (Y.Finite ∧ Xᶜ.Finite) := by
  classical
  have haux : ∀ A B : Set ℕ, dyadicWeight A = dyadicWeight B →
      ∀ k : ℕ, (∀ n < k, (n ∈ A ↔ n ∈ B)) → k ∉ A → k ∈ B → B.Finite ∧ Aᶜ.Finite := by
    intro A B hAB k hpref hkA hkB
    have hA := (summable_dyadicWeight A).sum_add_tsum_nat_add (k + 1)
    have hB := (summable_dyadicWeight B).sum_add_tsum_nat_add (k + 1)
    change _ = dyadicWeight A at hA; change _ = dyadicWeight B at hB
    rw [hAB, ← hB, Finset.sum_range_succ, Finset.sum_range_succ,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hkA),
      ite_eq_left_iff.mpr (fun h ↦ absurd hkB h)] at hA
    have hsum_pref : (∑ n ∈ Finset.range k, if n ∈ A then ((1 : ℝ) / 2) ^ (n + 1) else 0) =
        ∑ n ∈ Finset.range k, if n ∈ B then ((1 : ℝ) / 2) ^ (n + 1) else 0 :=
      Finset.sum_congr rfl fun n hn ↦ by simp [hpref n (Finset.mem_range.mp hn)]
    have htail_eq :
        (∑' m : ℕ, if m + (k + 1) ∈ A then ((1 : ℝ) / 2) ^ (m + (k + 1) + 1) else 0) =
          ((1 : ℝ) / 2) ^ (k + 1) +
            ∑' m : ℕ, if m + (k + 1) ∈ B then ((1 : ℝ) / 2) ^ (m + (k + 1) + 1) else 0 := by
      linarith
    have htail_sum :
        (∑' m : ℕ, ((1 : ℝ) / 2) ^ (m + (k + 1) + 1)) = ((1 : ℝ) / 2) ^ (k + 1) := by
      rw [show (∑' m : ℕ, ((1 : ℝ) / 2) ^ (m + (k + 1) + 1)) =
          ((1 : ℝ) / 2) ^ (k + 1) * ∑' m : ℕ, ((1 : ℝ) / 2) ^ (m + 1) from by
        rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by ring, tsum_half_pow_succ, mul_one]
    have hsumm_tail : Summable (fun m : ℕ ↦ ((1 : ℝ) / 2) ^ (m + (k + 1) + 1)) := by
      simpa [Function.comp_def, add_assoc] using summable_half_pow_succ.comp_injective
        (fun _ _ hab ↦ Nat.add_right_cancel hab : Function.Injective (· + (k + 1)))
    have hA_summ : Summable
        (fun m : ℕ ↦ if m + (k + 1) ∈ A then ((1 : ℝ) / 2) ^ (m + (k + 1) + 1) else 0) :=
      hsumm_tail.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
    have hB_summ : Summable
        (fun m : ℕ ↦ if m + (k + 1) ∈ B then ((1 : ℝ) / 2) ^ (m + (k + 1) + 1) else 0) :=
      hsumm_tail.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
    have hA_le : (∑' m : ℕ, if m + (k + 1) ∈ A then ((1 : ℝ) / 2) ^ (m + (k + 1) + 1) else 0) ≤
        ((1 : ℝ) / 2) ^ (k + 1) := htail_sum ▸
      hA_summ.tsum_le_tsum (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity]) hsumm_tail
    have hB_ge : (0 : ℝ) ≤
        ∑' m : ℕ, if m + (k + 1) ∈ B then ((1 : ℝ) / 2) ^ (m + (k + 1) + 1) else 0 :=
      tsum_nonneg fun m ↦ by split_ifs <;> positivity
    have hB_empty : ∀ m : ℕ, m + (k + 1) ∉ B := fun m hmB ↦ by
      have hle := hB_summ.sum_le_tsum {m} (fun _ _ ↦ by split_ifs <;> positivity)
      rw [Finset.sum_singleton, ite_eq_left_iff.mpr (fun h ↦ absurd hmB h)] at hle
      have hpos : (0 : ℝ) < ((1 : ℝ) / 2) ^ (m + (k + 1) + 1) := by positivity
      linarith [htail_eq]
    have hA_full : ∀ m : ℕ, m + (k + 1) ∈ A := fun m ↦ by_contra fun hnot ↦ by
      have hle := (hsumm_tail.sub hA_summ).sum_le_tsum {m} fun j _ ↦ by
        split_ifs <;> [exact sub_nonneg.mpr le_rfl; exact sub_nonneg.mpr (by positivity)]
      rw [Finset.sum_singleton, hsumm_tail.tsum_sub hA_summ, htail_sum] at hle
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), sub_zero] at hle
      have hpos : (0 : ℝ) < ((1 : ℝ) / 2) ^ (m + (k + 1) + 1) := by positivity
      linarith [htail_eq]
    refine ⟨(Finset.range (k + 1)).finite_toSet.subset fun n hnB ↦ by_contra fun hge ↦ ?_,
        (Finset.range (k + 1)).finite_toSet.subset fun n hnA ↦ by_contra fun hge ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_range, not_lt] at hge
      exact hB_empty (n - (k + 1)) (by rwa [Nat.sub_add_cancel hge])
    · rw [Finset.mem_coe, Finset.mem_range, not_lt] at hge
      exact hnA (by have := hA_full (n - (k + 1)); rwa [Nat.sub_add_cancel hge] at this)
  have hex : ∃ k : ℕ, ¬ (k ∈ X ↔ k ∈ Y) := by
    by_contra hall; push Not at hall; exact hne (Set.ext hall)
  let k := Nat.find hex
  have hk_min : ∀ n < k, (n ∈ X ↔ n ∈ Y) := fun n hn ↦ by_contra fun h ↦ Nat.find_min hex hn h
  by_cases hkX : k ∈ X
  · exact Or.inl (haux Y X heq.symm k (fun n hn ↦ (hk_min n hn).symm)
      (fun h ↦ Nat.find_spec hex ⟨fun _ ↦ h, fun _ ↦ hkX⟩) hkX)
  · exact Or.inr (haux X Y heq k hk_min hkX
      (by_contra fun h ↦ Nat.find_spec hex ⟨fun h' ↦ absurd h' hkX, fun h' ↦ absurd h' h⟩))

private noncomputable def finsetJumpWeight (F : Finset ℕ) : ℝ :=
  ((1 : ℝ) / 2) ^ ((Countable.exists_injective_nat (Finset ℕ)).choose F + 1)

private lemma summable_finsetJumpWeight : Summable finsetJumpWeight :=
  summable_half_pow_succ.comp_injective (Countable.exists_injective_nat (Finset ℕ)).choose_spec

private lemma finsetJumpWeight_pos (F : Finset ℕ) : 0 < finsetJumpWeight F := by
  dsimp [finsetJumpWeight]; positivity

private noncomputable def hyperfilterJump (X : Set ℕ) : ℝ := by
  classical
  exact ∑' F : {F : Finset ℕ // F.Nonempty},
    if dyadicWeight (F.1 : Set ℕ) < dyadicWeight X ∨
        (dyadicWeight (F.1 : Set ℕ) = dyadicWeight X ∧ X ∈ Filter.hyperfilter ℕ)
      then finsetJumpWeight F.1 else 0

private lemma summable_hyperfilterJump_terms (X : Set ℕ) :
    Summable (fun F : {F : Finset ℕ // F.Nonempty} ↦ by
      classical
      exact if dyadicWeight (F.1 : Set ℕ) < dyadicWeight X ∨
          (dyadicWeight (F.1 : Set ℕ) = dyadicWeight X ∧ X ∈ Filter.hyperfilter ℕ)
        then finsetJumpWeight F.1 else 0) := by
  classical
  exact (summable_finsetJumpWeight.comp_injective Subtype.coe_injective).of_nonneg_of_le
    (fun F ↦ by split_ifs <;> [exact (finsetJumpWeight_pos F.1).le; exact le_rfl])
    (fun F ↦ by split_ifs <;> [exact le_rfl; exact (finsetJumpWeight_pos F.1).le])

private noncomputable def hyperfilterJumpTotal : ℝ :=
  ∑' F : {F : Finset ℕ // F.Nonempty}, finsetJumpWeight F.1

private noncomputable def ultrafilterLexCapacity (X : Set ℕ) : ℝ :=
  (dyadicWeight X + hyperfilterJump X) / (1 + hyperfilterJumpTotal)

private lemma ultrafilterLexCapacity_le_iff (X Y : Set ℕ) :
    ultrafilterLexCapacity X ≤ ultrafilterLexCapacity Y ↔
      dyadicWeight X < dyadicWeight Y ∨
        (dyadicWeight X = dyadicWeight Y ∧
          (X ∈ Filter.hyperfilter ℕ → Y ∈ Filter.hyperfilter ℕ)) := by
  classical
  have htot_nonneg : 0 ≤ hyperfilterJumpTotal :=
    tsum_nonneg fun F ↦ (finsetJumpWeight_pos F.1).le
  have hden : 0 < 1 + hyperfilterJumpTotal := by linarith
  rw [ultrafilterLexCapacity, ultrafilterLexCapacity, div_le_div_iff_of_pos_right hden]
  have hmono_jump : ∀ A B : Set ℕ, dyadicWeight A < dyadicWeight B →
      hyperfilterJump A ≤ hyperfilterJump B := fun A B hAB ↦
    (summable_hyperfilterJump_terms A).tsum_le_tsum (fun F ↦ by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h1.elim (fun h ↦ Or.inl (h.trans hAB)) (fun h ↦ Or.inl (h.1.trans_lt hAB))) h2
      · exact (finsetJumpWeight_pos F.1).le
      · exact le_rfl) (summable_hyperfilterJump_terms B)
  have hstrict_pair : ∀ A B : Set ℕ, dyadicWeight A = dyadicWeight B →
      A ∉ Filter.hyperfilter ℕ → B ∈ Filter.hyperfilter ℕ →
      hyperfilterJump A < hyperfilterJump B := fun A B hAB hA hB ↦ by
    have hfinA : A.Finite := by
      rcases dyadicWeight_eq_imp_finite_cofinite (fun heq ↦ by rw [heq] at hA; exact hA hB) hAB
        with ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact absurd (Set.compl_inter_self B ▸
          Filter.inter_mem (Filter.compl_mem_hyperfilter_of_finite h) hB) (Filter.empty_notMem _)
    let F : Finset ℕ := hfinA.toFinset
    have hF_coe : (F : Set ℕ) = A := hfinA.coe_toFinset
    have hF_ne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hF0 ↦ by
      have hA0 : A = ∅ := by simpa [hF0] using hF_coe.symm
      have hB0 : dyadicWeight B = 0 := by rw [← hAB, hA0]; simp [dyadicWeight]
      have hB_emp : B = ∅ := by_contra fun hBne ↦ by
        obtain ⟨k, hk⟩ := Set.nonempty_iff_ne_empty.mpr hBne
        have hpos : ((1 : ℝ) / 2) ^ (k + 1) ≤ dyadicWeight B :=
          dyadicWeight_singleton k ▸ dyadicWeight_mono (Set.singleton_subset_iff.mpr hk)
        have h0 : (0 : ℝ) < ((1 : ℝ) / 2) ^ (k + 1) := by positivity
        linarith
      exact Filter.empty_notMem _ (hB_emp ▸ hB)
    refine Summable.tsum_lt_tsum (i := ⟨F, hF_ne⟩) (fun G ↦ by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h1.elim (fun h ↦ Or.inl (h.trans_eq hAB)) (fun h ↦ absurd h.2 hA)) h2
      · exact (finsetJumpWeight_pos G.1).le
      · exact le_rfl) ?_ (summable_hyperfilterJump_terms A) (summable_hyperfilterJump_terms B)
    have hFA : dyadicWeight (F : Set ℕ) = dyadicWeight A := by rw [hF_coe]
    have hc1 : ¬ (dyadicWeight (F : Set ℕ) < dyadicWeight A ∨
        (dyadicWeight (F : Set ℕ) = dyadicWeight A ∧ A ∈ Filter.hyperfilter ℕ)) := by
      rw [hFA]; exact not_or.mpr ⟨lt_irrefl _, fun h' ↦ hA h'.2⟩
    have hc2 : dyadicWeight (F : Set ℕ) < dyadicWeight B ∨
        (dyadicWeight (F : Set ℕ) = dyadicWeight B ∧ B ∈ Filter.hyperfilter ℕ) :=
      Or.inr ⟨hFA.trans hAB, hB⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc1), ite_eq_left_iff.mpr (fun h ↦ absurd hc2 h)]
    exact finsetJumpWeight_pos F
  refine ⟨fun hle ↦ ?_, ?_⟩
  · rcases lt_trichotomy (dyadicWeight X) (dyadicWeight Y) with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, fun hX ↦ by_contra fun hY ↦ by
        linarith [hstrict_pair Y X heq.symm hY hX]⟩
    · exfalso; linarith [hmono_jump Y X hgt]
  · rintro (hlt | ⟨heq, himp⟩)
    · linarith [hmono_jump X Y hlt]
    · by_cases hX : X ∈ Filter.hyperfilter ℕ
      · have hY := himp hX
        linarith [show hyperfilterJump X = hyperfilterJump Y from tsum_congr fun F ↦ by
          simp [heq, hX, hY]]
      · by_cases hY : Y ∈ Filter.hyperfilter ℕ
        · linarith [hstrict_pair X Y heq hX hY]
        · linarith [show hyperfilterJump X = hyperfilterJump Y from tsum_congr fun F ↦ by
            simp [heq, hX, hY]]

private lemma tsum_finset_sum_swap {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    ∑ i ∈ s, ∑' n : ℕ, f i n = ∑' n : ℕ, ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ← (hf a (Finset.mem_insert_self a t)).tsum_add
        (summable_sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    exact tsum_congr fun n ↦ (Finset.sum_insert ha (f := fun i ↦ f i n)).symm

end DyadicHyperfilter

/-- **Infinite `μ`-KPS sharpness counterexample**: on `W = ℕ`, combining `∑' n ∈ X, 2 ^ (-(n+1))`
lexicographically with `Filter.hyperfilter ℕ` embedded into `[0, 1]` yields a capacity `μ`
satisfying `SatisfiesMeasurePM μ` and `SatisfiesMeasureKPS μ m` for all `m`, yet no finitely
additive probability measure `π : Set ℕ → ℝ` agrees with `μ`. -/
theorem exists_infinite_muKPS_no_probMeasure :
    ∃ μ : Set ℕ → ℝ,
      IsCapacity μ ∧ SatisfiesMeasurePM μ ∧ (∀ m, SatisfiesMeasureKPS μ m) ∧
        ¬ ∃ π : Set ℕ → ℝ, IsFiniteAdditiveProb π ∧ AgreesWith π (measurePreorder μ) := by
  classical
  let μ := ultrafilterLexCapacity
  have hdy0 : dyadicWeight ∅ = 0 := by simp [dyadicWeight]
  have hdy1 : dyadicWeight Set.univ = 1 := by simpa [dyadicWeight] using tsum_half_pow_succ
  have hcap : IsCapacity μ := by
    rw [isCapacity_iff]
    refine ⟨fun X Y hXY ↦ ?_, ?_, ?_⟩
    · rw [ultrafilterLexCapacity_le_iff]
      rcases lt_or_eq_of_le (dyadicWeight_mono hXY) with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, fun hX ↦ Filter.mem_of_superset hX hXY⟩
    · have hj0 : hyperfilterJump ∅ = 0 := by
        rw [hyperfilterJump, show (fun F : {F : Finset ℕ // F.Nonempty} ↦
            if dyadicWeight (F.1 : Set ℕ) < dyadicWeight ∅ ∨
                (dyadicWeight (F.1 : Set ℕ) = dyadicWeight ∅ ∧ ∅ ∈ Filter.hyperfilter ℕ)
              then finsetJumpWeight F.1 else 0) = fun _ ↦ 0 from funext fun F ↦ by
          obtain ⟨k, hk⟩ := F.2
          have hp := dyadicWeight_singleton k ▸ dyadicWeight_mono (Set.singleton_subset_iff.mpr hk)
          have h0 : (0 : ℝ) < ((1 : ℝ) / 2) ^ (k + 1) := by positivity
          rw [hdy0]; exact ite_eq_right_iff.mpr fun h ↦ absurd h
            (not_or.mpr ⟨not_lt_of_gt (lt_of_lt_of_le h0 hp), fun h' ↦ Filter.empty_notMem _ h'.2⟩),
          tsum_zero]
      simp [μ, ultrafilterLexCapacity, hdy0, hj0]
    · have hj1 : hyperfilterJump Set.univ = hyperfilterJumpTotal := tsum_congr fun F ↦ by
        obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset F.1
        have hadd := dyadicWeight_sdiff_add (Set.subset_univ ({k} : Set ℕ))
        rw [← Set.compl_eq_univ_sdiff, hdy1, dyadicWeight_singleton] at hadd
        have hsub : (F.1 : Set ℕ) ⊆ ({k} : Set ℕ)ᶜ := fun n hn hnk ↦ hk (hnk ▸ hn)
        have hle := dyadicWeight_mono hsub
        have hpos : (0 : ℝ) < ((1 : ℝ) / 2) ^ (k + 1) := by positivity
        exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl (by linarith [hdy1])) h
      have htot_nn : 0 ≤ hyperfilterJumpTotal := tsum_nonneg fun F ↦ (finsetJumpWeight_pos F.1).le
      have hden : (1 + hyperfilterJumpTotal : ℝ) ≠ 0 := by linarith
      simp only [μ, ultrafilterLexCapacity, hdy1, hj1]; exact div_self hden
  have hkps : ∀ m, SatisfiesMeasureKPS μ m := fun m ↦ by
    rw [satisfiesMeasureKPS_iff]; intro X Y hle hbal
    have hbal' : ∀ n : ℕ, (Finset.univ.filter fun i : Fin (m + 1) ↦ n ∈ X i).card =
        (Finset.univ.filter fun i : Fin (m + 1) ↦ n ∈ Y i).card := fun n ↦ by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using hbal n
    have hle' := fun i : Fin m ↦ (ultrafilterLexCapacity_le_iff _ _).mp (hle i)
    have hsum_eq : ∑ i : Fin (m + 1), dyadicWeight (X i) =
        ∑ i : Fin (m + 1), dyadicWeight (Y i) := by
      have hswap : ∀ Z : Fin (m + 1) → Set ℕ, ∑ i : Fin (m + 1), dyadicWeight (Z i) =
          ∑' n : ℕ, ((Finset.univ.filter fun i : Fin (m + 1) ↦ n ∈ Z i).card : ℝ) *
            ((1 : ℝ) / 2) ^ (n + 1) := fun Z ↦ by
        simp only [dyadicWeight]
        rw [tsum_finset_sum_swap Finset.univ _ fun i _ ↦ summable_dyadicWeight (Z i)]
        exact tsum_congr fun n ↦ by
          rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
      rw [hswap X, hswap Y]; exact tsum_congr fun n ↦ by rw [hbal' n]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hsum_eq
    have hpref_le : ∀ i : Fin m, dyadicWeight (X i.castSucc) ≤ dyadicWeight (Y i.castSucc) :=
      fun i ↦ (hle' i).elim le_of_lt (fun h ↦ le_of_eq h.1)
    rw [ultrafilterLexCapacity_le_iff]
    by_cases hstrict : ∃ i : Fin m, dyadicWeight (X i.castSucc) < dyadicWeight (Y i.castSucc)
    · obtain ⟨i₀, hi₀⟩ := hstrict
      have hlt_sum := Finset.sum_lt_sum (fun i _ ↦ hpref_le i) ⟨i₀, Finset.mem_univ _, hi₀⟩
      exact Or.inl (by linarith)
    · push Not at hstrict
      have hpref_eq : ∀ i : Fin m, dyadicWeight (X i.castSucc) = dyadicWeight (Y i.castSucc) :=
        fun i ↦ le_antisymm (hpref_le i) (hstrict i)
      have hsum_pref : ∑ i : Fin m, dyadicWeight (X i.castSucc) =
          ∑ i : Fin m, dyadicWeight (Y i.castSucc) := Finset.sum_congr rfl fun i _ ↦ hpref_eq i
      refine Or.inr ⟨by linarith, fun hYlast ↦ ?_⟩
      let 𝒰 := Filter.hyperfilter ℕ
      have hmem : ∀ Z : Fin (m + 1) → Set ℕ, (⋂ i, if Z i ∈ 𝒰 then Z i else (Z i)ᶜ) ∈ 𝒰 :=
        fun Z ↦ Filter.iInter_mem.mpr fun i ↦ by
          by_cases h : Z i ∈ 𝒰 <;> [simp [h]; simpa [h] using 𝒰.compl_mem_iff_notMem.mpr h]
      obtain ⟨n, hn⟩ := Filter.nonempty_of_mem (Filter.inter_mem (hmem X) (hmem Y))
      have hnZ : ∀ (Z : Fin (m + 1) → Set ℕ), n ∈ (⋂ i, if Z i ∈ 𝒰 then Z i else (Z i)ᶜ) →
          ∀ i, n ∈ Z i ↔ Z i ∈ 𝒰 := fun Z hnZ i ↦ by
        have hi := Set.mem_iInter.mp hnZ i
        by_cases h : Z i ∈ 𝒰 <;> [simpa [h] using hi; (simp [h] at hi; simp [h, hi])]
      have hcard_u : (Finset.univ.filter fun i : Fin (m + 1) ↦ X i ∈ 𝒰).card =
          (Finset.univ.filter fun i : Fin (m + 1) ↦ Y i ∈ 𝒰).card := by
        rw [show (Finset.univ.filter fun i : Fin (m + 1) ↦ X i ∈ 𝒰) =
            Finset.univ.filter fun i ↦ n ∈ X i from by ext i; simp [hnZ X hn.1 i],
          show (Finset.univ.filter fun i : Fin (m + 1) ↦ Y i ∈ 𝒰) =
            Finset.univ.filter fun i ↦ n ∈ Y i from by ext i; simp [hnZ Y hn.2 i], hbal' n]
      simp only [Finset.card_filter, Fin.sum_univ_castSucc] at hcard_u
      have hsum_u_pre := Finset.sum_le_sum fun (i : Fin m) (_ : i ∈ Finset.univ) ↦ show
          (if X i.castSucc ∈ 𝒰 then (1 : ℕ) else 0) ≤ if Y i.castSucc ∈ 𝒰 then 1 else 0 from by
        by_cases h : X i.castSucc ∈ 𝒰
        · have hY := ((hle' i).resolve_left (not_lt_of_ge (hpref_eq i).ge)).2 h
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd hY hn)]
        · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn h)]
          exact Nat.zero_le _
      by_contra hXlast; change Y (Fin.last m) ∈ 𝒰 at hYlast
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hXlast),
        ite_eq_left_iff.mpr (fun h ↦ absurd hYlast h)] at hcard_u
      omega
  refine ⟨μ, hcap, by
    rw [satisfiesMeasurePM_def]
    exact satisfiesQualPM_of_kps_one
      ((satisfiesQualMono_iff _).mpr fun _ _ h ↦ (measurePreorder_iff _ _ _).mpr (hcap.mono h))
      (by simpa only [satisfiesMeasureKPS_def] using hkps 1),
    hkps, ?_⟩
  rintro ⟨π, hπ, hagree⟩
  have hs0 : dyadicWeight {0} = 1 / 2 := by rw [dyadicWeight_singleton]; norm_num
  have hs_ioi : dyadicWeight (Set.Ioi 0) = 1 / 2 := by
    have hadd := dyadicWeight_sdiff_add (Set.subset_univ ({0} : Set ℕ))
    rw [show (Set.univ \ ({0} : Set ℕ)) = Set.Ioi 0 from by ext n; simp [Nat.pos_iff_ne_zero],
      hdy1, hs0] at hadd; linarith
  have h0_lt : μ {0} < μ (Set.Ioi 0) := lt_of_not_ge <| by
    rw [ultrafilterLexCapacity_le_iff, hs_ioi, hs0]
    have hmem_u : Set.Ioi (0 : ℕ) ∈ Filter.hyperfilter ℕ := by
      have hfin : ((Set.Ioi (0 : ℕ))ᶜ).Finite :=
        (show (Set.Ioi (0 : ℕ))ᶜ = {0} by ext n; simp) ▸ Set.finite_singleton 0
      simpa using Filter.compl_mem_hyperfilter_of_finite hfin
    exact not_or.mpr ⟨lt_irrefl _, fun h ↦ Filter.empty_notMem _
      (Set.compl_inter_self ({0} : Set ℕ) ▸
        Filter.inter_mem (Filter.compl_mem_hyperfilter_of_finite (Set.finite_singleton 0))
          (h.2 hmem_u))⟩
  let ε : ℝ := π (Set.Ioi 0) - π {0}
  have hε_pos : 0 < ε := sub_pos.mpr
    ((hagree.strict_iff {0} (Set.Ioi 0)).mp
      ⟨(measurePreorder_iff _ _ _).mpr h0_lt.le,
       mt (measurePreorder_iff _ _ _).mp (not_le_of_gt h0_lt)⟩)
  have hlower : ∀ k : ℕ, 1 ≤ k → ε < π {k} := fun k hk ↦ by
    let B : Set ℕ := Set.Ioi 0 \ {k}
    have hk_mem : k ∈ Set.Ioi (0 : ℕ) := hk
    have hB_lt : μ B < μ {0} := lt_of_not_ge <| by
      rw [ultrafilterLexCapacity_le_iff, hs0]
      have hadd := dyadicWeight_sdiff_add (Set.singleton_subset_iff.mpr hk_mem)
      change dyadicWeight B + dyadicWeight {k} = dyadicWeight (Set.Ioi 0) at hadd
      have hpos : 0 < dyadicWeight {k} := by rw [dyadicWeight_singleton]; positivity
      have hsB : dyadicWeight B < 1 / 2 := by linarith
      exact not_or.mpr ⟨not_lt_of_gt hsB, fun h ↦ hsB.ne' h.1⟩
    have hπB_lt : π B < π {0} := (hagree.strict_iff B {0}).mp
      ⟨(measurePreorder_iff _ _ _).mpr hB_lt.le,
       mt (measurePreorder_iff _ _ _).mp (not_le_of_gt hB_lt)⟩
    have hadd := hπ.map_union (disjoint_sdiff_self_left : Disjoint B {k})
    rw [Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hk_mem)] at hadd
    dsimp [ε]; linarith
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε_pos
  let S : Finset ℕ := Finset.Icc 1 (N + 1)
  have hS_le : ∑ k ∈ S, π {k} ≤ 1 := (hπ.sum_finset S) ▸ hπ.le_one (S : Set ℕ)
  have hlt : ((N + 1 : ℕ) : ℝ) * ε < ∑ k ∈ S, π {k} := by
    have := Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_pos N⟩⟩
      fun k hk ↦ hlower k (Finset.mem_Icc.mp hk).1
    simpa [S, Finset.sum_const, nsmul_eq_mul] using this
  have hNp : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have h2 : 1 < ((N + 1 : ℕ) : ℝ) * ε := (div_lt_iff₀' hNp).mp (by simpa [one_div] using hN)
  linarith

end InfiniteCounterexamples

end PaperLib.ProbabilityTheory
