module

public import PaperLib.Probability.MultivariateExtremeValue.PseudoAngular

import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Multivariate Regular Variation Implies Radial–Angular Spectral Convergence

This module proves the forward de Haan–Resnick implication from multivariate regular variation of
a coordinatewise nonnegative probability measure `μ` on `Fin d → ℝ` (`[NeZero d]`) against
`exponentMeasure H` on `(0, ∞)^d` to radial tail regularity and weak convergence of the
conditional pseudo-angle laws `condPseudoAngleLaw μ u` to `H`:

1. **Grid-box inclusion–exclusion**: decomposing half-open orthant grid cells `gridCell η K m`
   into alternating sums over `unionGt` events (`indicator_gridBox_eq_sum`,
   `tendsto_measureReal_gridBox`).
2. **Radial tail convergence (`tendsto_pseudoRadius_of_regVar`)**: approximating
   `{1 < pseudoRadius z}` from inside and outside by `gridCell` unions to prove
   `u * μ.real {z | u < pseudoRadius z} → d`.
3. **Conditional pseudo-angular convergence (`tendsto_condPseudoAngleLaw_of_regVar`)**:
   approximating bounded Lipschitz angular observables on `gridCell`s and applying the Lipschitz
   Portmanteau theorem to prove `condPseudoAngleLaw μ u → H`.

## Main declarations

* `ProbabilityTheory.tendsto_pseudoRadius_of_regVar`:
  multivariate regular variation implies `u * μ.real {z | u < pseudoRadius z} → d`.
* `ProbabilityTheory.tendsto_condPseudoAngleLaw_of_regVar`:
  multivariate regular variation implies `condPseudoAngleLaw μ u → H`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Grid-Cell Inclusion–Exclusion and Pseudo-Angular Approximation -/

section GridBoxes

private def unionGt {d : ℕ} (x : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {z | ∃ i : Fin d, x i < z i}

private lemma measurableSet_unionGt {d : ℕ} (x : Fin d → ℝ) :
    MeasurableSet (unionGt x) := by
  rw [show unionGt x = ⋃ i : Fin d, {z : Fin d → ℝ | x i < z i} from by ext z; simp [unionGt]]
  exact MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const (measurable_pi_apply i)

private def gridBox {d : ℕ} (i₀ : Fin d) (T : Finset (Fin d)) (a : ℝ)
    (c b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {z | a < z i₀ ∧ z i₀ ≤ b i₀ ∧ (∀ j ∈ T, c j < z j ∧ z j ≤ b j) ∧
    (∀ j : Fin d, j ≠ i₀ → j ∉ T → z j ≤ b j)}

private lemma measurableSet_gridBox {d : ℕ} (i₀ : Fin d) (T : Finset (Fin d)) (a : ℝ)
    (c b : Fin d → ℝ) : MeasurableSet (gridBox i₀ T a c b) := by
  have hm1 : MeasurableSet {z : Fin d → ℝ | a < z i₀ ∧ z i₀ ≤ b i₀} :=
    (measurableSet_lt measurable_const (measurable_pi_apply i₀)).inter
      (measurableSet_le (measurable_pi_apply i₀) measurable_const)
  have hm2 : MeasurableSet {z : Fin d → ℝ | ∀ j ∈ T, c j < z j ∧ z j ≤ b j} := by
    rw [show {z : Fin d → ℝ | ∀ j ∈ T, c j < z j ∧ z j ≤ b j} =
      ⋂ j ∈ T, {z : Fin d → ℝ | c j < z j ∧ z j ≤ b j} from by ext z; simp]
    exact MeasurableSet.biInter T.countable_toSet fun j _ ↦
      (measurableSet_lt measurable_const (measurable_pi_apply j)).inter
        (measurableSet_le (measurable_pi_apply j) measurable_const)
  have hm3 : MeasurableSet {z : Fin d → ℝ | ∀ j : Fin d, j ≠ i₀ → j ∉ T → z j ≤ b j} := by
    rw [show {z : Fin d → ℝ | ∀ j : Fin d, j ≠ i₀ → j ∉ T → z j ≤ b j} =
      ⋂ j : Fin d, ⋂ (_ : j ≠ i₀), ⋂ (_ : j ∉ T), {z : Fin d → ℝ | z j ≤ b j} from by
        ext z; simp]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦ measurableSet_le (measurable_pi_apply j) measurable_const
  rw [show gridBox i₀ T a c b = {z : Fin d → ℝ | a < z i₀ ∧ z i₀ ≤ b i₀} ∩
      ({z : Fin d → ℝ | ∀ j ∈ T, c j < z j ∧ z j ≤ b j} ∩
        {z : Fin d → ℝ | ∀ j : Fin d, j ≠ i₀ → j ∉ T → z j ≤ b j}) from by
      ext z; simp only [gridBox, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto]
  exact hm1.inter (hm2.inter hm3)

private lemma gridBox_subset_unionGt {d : ℕ} (i₀ : Fin d) (T : Finset (Fin d)) {a m₀ : ℝ}
    (ha : m₀ ≤ a) (c b : Fin d → ℝ) : gridBox i₀ T a c b ⊆ unionGt (fun _ ↦ m₀) :=
  fun _ hz ↦ ⟨i₀, ha.trans_lt hz.1⟩

private lemma indicator_gridBox_eq_sum {d : ℕ} (i₀ : Fin d) (T : Finset (Fin d)) (hi₀ : i₀ ∉ T)
    (a : ℝ) (c b : Fin d → ℝ) (hab : a ≤ b i₀) (hcb : ∀ j ∈ T, c j ≤ b j)
    (z : Fin d → ℝ) :
    (gridBox i₀ T a c b).indicator (fun _ ↦ (1 : ℝ)) z =
      ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card *
        ((unionGt (Function.update (fun j ↦ if j ∈ S then c j else b j) i₀ a)).indicator
          (fun _ ↦ (1 : ℝ)) z -
         (unionGt (fun j ↦ if j ∈ S then c j else b j)).indicator (fun _ ↦ (1 : ℝ)) z) := by
  let upper (S : Finset (Fin d)) : Fin d → ℝ := fun j ↦ if j ∈ S then c j else b j
  let lower (S : Finset (Fin d)) : Fin d → ℝ := Function.update (upper S) i₀ a
  have hle (S : Finset (Fin d)) (hS : S ∈ T.powerset) (j : Fin d) :
      lower S j ≤ upper S j := by
    by_cases hji : j = i₀
    · subst hji
      have hi₀S : j ∉ S := fun h ↦ hi₀ ((Finset.mem_powerset.mp hS) h)
      simp [lower, upper, hi₀S, hab]
    · simp [lower, hji]
  have hdiff (S : Finset (Fin d)) (hS : S ∈ T.powerset) :
      (unionGt (lower S)).indicator (fun _ ↦ (1 : ℝ)) z -
        (unionGt (upper S)).indicator (fun _ ↦ (1 : ℝ)) z =
        {w : Fin d → ℝ | a < w i₀ ∧ w i₀ ≤ b i₀ ∧
          ∀ j : Fin d, j ≠ i₀ → w j ≤ upper S j}.indicator (fun _ ↦ (1 : ℝ)) z := by
    have hsub : unionGt (upper S) ⊆ unionGt (lower S) :=
      fun w ⟨j, hj⟩ ↦ ⟨j, (hle S hS j).trans_lt hj⟩
    have hi₀S : i₀ ∉ S := fun h ↦ hi₀ ((Finset.mem_powerset.mp hS) h)
    have hset : unionGt (lower S) \ unionGt (upper S) =
        {w : Fin d → ℝ | a < w i₀ ∧ w i₀ ≤ b i₀ ∧ ∀ j : Fin d, j ≠ i₀ → w j ≤ upper S j} := by
      ext w
      simp only [Set.mem_sdiff, unionGt, Set.mem_ofPred_eq, not_exists, not_lt]
      constructor
      · rintro ⟨⟨j, hj⟩, hle_all⟩
        have hji : j = i₀ := by
          by_contra hne
          have h1 : lower S j = upper S j := by simp [lower, hne]
          linarith [hle_all j]
        subst hji
        have hlow : lower S j = a := Function.update_self j a (upper S)
        have hupp : upper S j = b j := by simp [upper, hi₀S]
        refine ⟨hlow ▸ hj, hupp ▸ hle_all j, fun k hki ↦ hle_all k⟩
      · rintro ⟨ha_lt, hb_le, hrest⟩
        refine ⟨⟨i₀, by simpa [lower] using ha_lt⟩, fun k ↦ ?_⟩
        by_cases hki : k = i₀
        · subst hki; simpa [upper, hi₀S] using hb_le
        · exact hrest k hki
    by_cases hmem : z ∈ unionGt (upper S)
    · have hnot : z ∉ unionGt (lower S) \ unionGt (upper S) := fun h ↦ h.2 hmem
      rw [Set.indicator_of_mem (hsub hmem), Set.indicator_of_mem hmem, sub_self, ← hset,
        Set.indicator_of_notMem hnot]
    · by_cases hmemL : z ∈ unionGt (lower S)
      · have hmemD : z ∈ unionGt (lower S) \ unionGt (upper S) := ⟨hmemL, hmem⟩
        rw [Set.indicator_of_mem hmemL, Set.indicator_of_notMem hmem, sub_zero, ← hset,
          Set.indicator_of_mem hmemD]
      · have hnot : z ∉ unionGt (lower S) \ unionGt (upper S) := fun h ↦ hmemL h.1
        rw [Set.indicator_of_notMem hmemL, Set.indicator_of_notMem hmem, sub_zero, ← hset,
          Set.indicator_of_notMem hnot]
  have hrhs_congr : ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card *
      ((unionGt (lower S)).indicator (fun _ ↦ (1 : ℝ)) z -
        (unionGt (upper S)).indicator (fun _ ↦ (1 : ℝ)) z) =
      ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card *
        {w : Fin d → ℝ | a < w i₀ ∧ w i₀ ≤ b i₀ ∧
          ∀ j : Fin d, j ≠ i₀ → w j ≤ upper S j}.indicator (fun _ ↦ (1 : ℝ)) z :=
    Finset.sum_congr rfl fun S hS ↦ by rw [hdiff S hS]
  rw [hrhs_congr]
  by_cases hbase : a < z i₀ ∧ z i₀ ≤ b i₀ ∧ ∀ j : Fin d, j ≠ i₀ → j ∉ T → z j ≤ b j
  · have hbox : (gridBox i₀ T a c b).indicator (fun _ ↦ (1 : ℝ)) z =
        ∏ j ∈ T, ((Set.Iic (b j)).indicator (fun _ ↦ (1 : ℝ)) (z j) -
          (Set.Iic (c j)).indicator (fun _ ↦ (1 : ℝ)) (z j)) := by
      have hfac (j : Fin d) (hjT : j ∈ T) :
          (Set.Iic (b j)).indicator (fun _ ↦ (1 : ℝ)) (z j) -
            (Set.Iic (c j)).indicator (fun _ ↦ (1 : ℝ)) (z j) =
            (Set.Ioc (c j) (b j)).indicator (fun _ ↦ (1 : ℝ)) (z j) := by
        by_cases hzc : z j ≤ c j
        · simp [hzc, hzc.trans (hcb j hjT), not_lt.mpr hzc]
        · by_cases hzb : z j ≤ b j
          · simp [hzc, hzb, lt_of_not_ge hzc]
          · simp [hzc, hzb]
      rw [Finset.prod_congr rfl hfac]
      by_cases hz : z ∈ gridBox i₀ T a c b
      · rw [Set.indicator_of_mem hz]
        exact (Finset.prod_eq_one fun j hj ↦
          Set.indicator_of_mem (f := fun _ : ℝ ↦ (1 : ℝ)) (hz.2.2.1 j hj)).symm
      · rw [Set.indicator_of_notMem hz]
        have hex : ¬ ∀ j ∈ T, c j < z j ∧ z j ≤ b j := fun h ↦
          hz ⟨hbase.1, hbase.2.1, h, hbase.2.2⟩
        push Not at hex
        obtain ⟨j, hjT, hjnot⟩ := hex
        have hnot : z j ∉ Set.Ioc (c j) (b j) := fun h ↦ absurd h.2 (hjnot h.1).not_ge
        exact (Finset.prod_eq_zero hjT (Set.indicator_of_notMem hnot _)).symm
    rw [hbox, Finset.prod_sub]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hST : S ⊆ T := Finset.mem_powerset.mp hS
    rw [mul_assoc]
    congr 1
    by_cases hS_z : a < z i₀ ∧ z i₀ ≤ b i₀ ∧ ∀ j : Fin d, j ≠ i₀ → z j ≤ upper S j
    · rw [Set.indicator_of_mem hS_z]
      have h1 : ∏ j ∈ T \ S, (Set.Iic (b j)).indicator (fun _ ↦ (1 : ℝ)) (z j) = 1 :=
        Finset.prod_eq_one fun j hj ↦ Set.indicator_of_mem (f := fun _ : ℝ ↦ (1 : ℝ)) (by
          have h := hS_z.2.2 j (fun h ↦ hi₀ ((Finset.mem_sdiff.mp hj).1 |> (h ▸ ·)))
          simpa [upper, (Finset.mem_sdiff.mp hj).2] using h)
      have h2 : ∏ j ∈ S, (Set.Iic (c j)).indicator (fun _ ↦ (1 : ℝ)) (z j) = 1 :=
        Finset.prod_eq_one fun j hj ↦ Set.indicator_of_mem (f := fun _ : ℝ ↦ (1 : ℝ)) (by
          have h := hS_z.2.2 j (fun h ↦ hi₀ (hST (h ▸ hj)))
          simpa [upper, hj] using h)
      rw [h1, h2, mul_one]
    · rw [Set.indicator_of_notMem hS_z]
      have hnot : ¬ ∀ j : Fin d, j ≠ i₀ → z j ≤ upper S j := fun h ↦
        hS_z ⟨hbase.1, hbase.2.1, h⟩
      push Not at hnot
      obtain ⟨j, hji, hj_gt⟩ := hnot
      by_cases hjS : j ∈ S
      · have hgt : c j < z j := by simpa [upper, hjS] using hj_gt
        rw [Finset.prod_eq_zero hjS
          (Set.indicator_of_notMem (f := fun _ : ℝ ↦ (1 : ℝ)) (not_le.mpr hgt)), mul_zero]
      · have hgt : b j < z j := by simpa [upper, hjS] using hj_gt
        have hjT : j ∈ T := by
          by_contra hnT
          exact hgt.not_ge (hbase.2.2 j hji hnT)
        rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hjT, hjS⟩)
          (Set.indicator_of_notMem (f := fun _ : ℝ ↦ (1 : ℝ)) (not_le.mpr hgt)), zero_mul]
  · have hnot_box : z ∉ gridBox i₀ T a c b := fun h ↦ hbase ⟨h.1, h.2.1, h.2.2.2⟩
    rw [Set.indicator_of_notMem hnot_box]
    symm
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hnot_S : ¬ (a < z i₀ ∧ z i₀ ≤ b i₀ ∧ ∀ j : Fin d, j ≠ i₀ → z j ≤ upper S j) :=
      fun ⟨h1, h2, h3⟩ ↦ hbase ⟨h1, h2, fun j hj hnT ↦ by
        have h := h3 j hj
        have hnS : j ∉ S := fun hs ↦ hnT ((Finset.mem_powerset.mp hS) hs)
        simpa [upper, hnS] using h⟩
    rw [Set.indicator_of_notMem hnot_S, mul_zero]

private lemma tendsto_measureReal_gridBox {d : ℕ} [NeZero d] (H : AngularMeasure d)
    (ν : ℝ → Measure (Fin d → ℝ)) (hν_fin : ∀ u > 0, ∀ x : Fin d → ℝ, (∀ i, 0 < x i) →
      ν u (unionGt x) ≠ ∞)
    (hν_lim : ∀ x : Fin d → ℝ, (∀ i : Fin d, 0 < x i) →
      Tendsto (fun u ↦ (ν u).real (unionGt x)) atTop (𝓝 ((expMeasurePush H).real (unionGt x))))
    (i₀ : Fin d) (T : Finset (Fin d)) (hi₀ : i₀ ∉ T) {a : ℝ} (ha : 0 < a)
    {c b : Fin d → ℝ} (hc : ∀ j ∈ T, 0 < c j) (hb : ∀ j : Fin d, 0 < b j)
    (hab : a ≤ b i₀) (hcb : ∀ j ∈ T, c j ≤ b j) :
    Tendsto (fun u ↦ (ν u).real (gridBox i₀ T a c b)) atTop
      (𝓝 ((expMeasurePush H).real (gridBox i₀ T a c b))) := by
  let m₀ : ℝ := min a ((Finset.univ.inf' Finset.univ_nonempty fun j ↦ b j) ⊓
    (if hT : T.Nonempty then T.inf' hT c else 1))
  have hm₀_pos : 0 < m₀ := by
    refine lt_min ha (lt_inf_iff.mpr ⟨(Finset.lt_inf'_iff _).mpr fun j _ ↦ hb j, ?_⟩)
    split_ifs with hT
    · exact (Finset.lt_inf'_iff _).mpr fun j hj ↦ hc j hj
    · exact zero_lt_one
  let upper (S : Finset (Fin d)) : Fin d → ℝ := fun j ↦ if j ∈ S then c j else b j
  let lower (S : Finset (Fin d)) : Fin d → ℝ := Function.update (upper S) i₀ a
  have hupper_pos (S : Finset (Fin d)) (hS : S ∈ T.powerset) (j : Fin d) : 0 < upper S j := by
    dsimp [upper]; split_ifs with hj
    · exact hc j ((Finset.mem_powerset.mp hS) hj)
    · exact hb j
  have hlower_pos (S : Finset (Fin d)) (hS : S ∈ T.powerset) (j : Fin d) : 0 < lower S j := by
    by_cases hji : j = i₀
    · subst hji; simpa [lower] using ha
    · simpa [lower, hji] using hupper_pos S hS j
  have hm₀_le_upper (S : Finset (Fin d)) (hS : S ∈ T.powerset) (j : Fin d) :
      m₀ ≤ upper S j := by
    dsimp [upper]; split_ifs with hj
    · refine (min_le_right _ _).trans (inf_le_right.trans ?_)
      have hT : T.Nonempty := ⟨j, (Finset.mem_powerset.mp hS) hj⟩
      rw [dite_eq_left hT]
      exact Finset.inf'_le c ((Finset.mem_powerset.mp hS) hj)
    · exact (min_le_right _ _).trans (inf_le_left.trans (Finset.inf'_le b (Finset.mem_univ j)))
  have hm₀_le_lower (S : Finset (Fin d)) (hS : S ∈ T.powerset) (j : Fin d) :
      m₀ ≤ lower S j := by
    by_cases hji : j = i₀
    · subst hji; dsimp [lower]; rw [Function.update_self]; exact min_le_left _ _
    · simpa [lower, hji] using hm₀_le_upper S hS j
  have hformula (ρ : Measure (Fin d → ℝ)) (hfin : ρ (unionGt (fun _ ↦ m₀)) ≠ ∞) :
      ρ.real (gridBox i₀ T a c b) = ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card *
        (ρ.real (unionGt (lower S)) - ρ.real (unionGt (upper S))) := by
    have : IsFiniteMeasure (ρ.restrict (unionGt (fun _ ↦ m₀))) :=
      ⟨by
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
        exact lt_top_iff_ne_top.mpr hfin⟩
    have hsub_box : gridBox i₀ T a c b ⊆ unionGt (fun _ ↦ m₀) :=
      gridBox_subset_unionGt i₀ T (min_le_left a _) c b
    have hbox_eq : ρ.real (gridBox i₀ T a c b) =
        (ρ.restrict (unionGt (fun _ ↦ m₀))).real (gridBox i₀ T a c b) := by
      rw [measureReal_def, measureReal_def,
        Measure.restrict_apply (measurableSet_gridBox i₀ T a c b),
        Set.inter_eq_left.mpr hsub_box]
    have hU_eq (S : Finset (Fin d)) (hS : S ∈ T.powerset) :
        ρ.real (unionGt (upper S)) =
          (ρ.restrict (unionGt (fun _ ↦ m₀))).real (unionGt (upper S)) := by
      have hsub : unionGt (upper S) ⊆ unionGt (fun _ ↦ m₀) :=
        fun _ ⟨j, hj⟩ ↦ ⟨j, (hm₀_le_upper S hS j).trans_lt hj⟩
      rw [measureReal_def, measureReal_def, Measure.restrict_apply (measurableSet_unionGt _),
        Set.inter_eq_left.mpr hsub]
    have hL_eq (S : Finset (Fin d)) (hS : S ∈ T.powerset) :
        ρ.real (unionGt (lower S)) =
          (ρ.restrict (unionGt (fun _ ↦ m₀))).real (unionGt (lower S)) := by
      have hsub : unionGt (lower S) ⊆ unionGt (fun _ ↦ m₀) :=
        fun _ ⟨j, hj⟩ ↦ ⟨j, (hm₀_le_lower S hS j).trans_lt hj⟩
      rw [measureReal_def, measureReal_def, Measure.restrict_apply (measurableSet_unionGt _),
        Set.inter_eq_left.mpr hsub]
    rw [hbox_eq, ← integral_indicator_one (measurableSet_gridBox i₀ T a c b)]
    have hint : ∀ S ∈ T.powerset, Integrable (fun z ↦ (-1 : ℝ) ^ S.card *
        ((unionGt (lower S)).indicator (fun _ ↦ (1 : ℝ)) z -
         (unionGt (upper S)).indicator (fun _ ↦ (1 : ℝ)) z))
        (ρ.restrict (unionGt (fun _ ↦ m₀))) := fun S _ ↦
      (((integrable_const (1 : ℝ)).indicator (measurableSet_unionGt _)).sub
        ((integrable_const (1 : ℝ)).indicator (measurableSet_unionGt _))).const_mul _
    rw [show (gridBox i₀ T a c b).indicator (1 : (Fin d → ℝ) → ℝ) =
      fun z ↦ ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card *
        ((unionGt (lower S)).indicator (fun _ ↦ (1 : ℝ)) z -
         (unionGt (upper S)).indicator (fun _ ↦ (1 : ℝ)) z) from
      funext fun z ↦ indicator_gridBox_eq_sum i₀ T hi₀ a c b hab hcb z,
      integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [hL_eq S hS, hU_eq S hS, integral_const_mul,
      integral_sub ((integrable_const 1).indicator (measurableSet_unionGt _))
        ((integrable_const 1).indicator (measurableSet_unionGt _)),
      show (unionGt (lower S)).indicator (fun _ ↦ (1 : ℝ)) =
        (unionGt (lower S)).indicator (1 : (Fin d → ℝ) → ℝ) from rfl,
      show (unionGt (upper S)).indicator (fun _ ↦ (1 : ℝ)) =
        (unionGt (upper S)).indicator (1 : (Fin d → ℝ) → ℝ) from rfl,
      integral_indicator_one (measurableSet_unionGt _),
      integral_indicator_one (measurableSet_unionGt _)]
  have hH_fin : (expMeasurePush H) (unionGt (fun _ ↦ m₀)) ≠ ∞ := by
    rw [show unionGt (fun _ : Fin d ↦ m₀) = {z : Fin d → ℝ | ∃ i, m₀ < z i} from rfl,
      expMeasurePush_union_gt H (fun _ ↦ hm₀_pos)]
    exact ENNReal.ofReal_ne_top
  rw [hformula (expMeasurePush H) hH_fin]
  have hsum_lim : Tendsto (fun u ↦ ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card *
      ((ν u).real (unionGt (lower S)) - (ν u).real (unionGt (upper S)))) atTop
      (𝓝 (∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card *
        ((expMeasurePush H).real (unionGt (lower S)) -
          (expMeasurePush H).real (unionGt (upper S))))) := by
    refine tendsto_finsetSum _ fun S hS ↦ ?_
    exact ((hν_lim (lower S) (hlower_pos S hS)).sub
      (hν_lim (upper S) (hupper_pos S hS))).const_mul _
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  exact (hformula (ν u) (hν_fin u hu _ fun _ ↦ hm₀_pos)).symm

private def gridCell {d : ℕ} (η : ℝ) (K : ℕ) (m : Fin d → Fin K) : Set (Fin d → ℝ) :=
  {z | ∀ j : Fin d, (0 < (m j).1 → ((m j).1 : ℝ) * η < z j) ∧
    z j ≤ (((m j).1 : ℝ) + 1) * η}

private lemma measurableSet_gridCell {d : ℕ} (η : ℝ) (K : ℕ) (m : Fin d → Fin K) :
    MeasurableSet (gridCell η K m) := by
  rw [show gridCell η K m = ⋂ j : Fin d, {z : Fin d → ℝ |
    (0 < (m j).1 → ((m j).1 : ℝ) * η < z j) ∧ z j ≤ (((m j).1 : ℝ) + 1) * η} from by
      ext z; simp [gridCell]]
  refine MeasurableSet.iInter fun j ↦ ?_
  by_cases hj : 0 < (m j).1
  · simp only [hj, true_implies]
    exact (measurableSet_lt measurable_const (measurable_pi_apply j)).inter
      (measurableSet_le (measurable_pi_apply j) measurable_const)
  · simp only [hj, false_implies, true_and]
    exact measurableSet_le (measurable_pi_apply j) measurable_const

private lemma gridCell_eq_gridBox {d : ℕ} (η : ℝ) (K : ℕ) {m : Fin d → Fin K}
    {i₀ : Fin d} (hi₀ : 0 < (m i₀).1) :
    let T := (Finset.univ.filter fun j : Fin d ↦ 0 < (m j).1).erase i₀
    gridCell η K m = gridBox i₀ T ((m i₀).1 * η)
      (fun j ↦ (m j).1 * η) (fun j ↦ ((m j).1 + 1) * η) := by
  intro T
  ext z
  simp only [gridCell, gridBox, Set.mem_ofPred_eq, Finset.mem_erase, ne_eq, Finset.mem_filter,
    Finset.mem_univ, true_and, T]
  constructor
  · intro hz
    refine ⟨(hz i₀).1 hi₀, (hz i₀).2, fun j hj ↦ ⟨(hz j).1 hj.2, (hz j).2⟩,
      fun j _ _ ↦ (hz j).2⟩
  · rintro ⟨ha, hb, hcT, hb_rest⟩ j
    by_cases hji : j = i₀
    · subst hji; exact ⟨fun _ ↦ ha, hb⟩
    · by_cases hjm : 0 < (m j).1
      · have hj := hcT j ⟨hji, hjm⟩
        exact ⟨fun _ ↦ hj.1, hj.2⟩
      · exact ⟨fun h ↦ absurd h hjm, hb_rest j hji (fun h ↦ hjm h.2)⟩

private lemma gridCell_subset_unionGt {d : ℕ} {η : ℝ} (hη : 0 < η) (K : ℕ)
    {m : Fin d → Fin K} (hm : ∃ j : Fin d, 0 < (m j).1) :
    gridCell η K m ⊆ unionGt (fun _ ↦ η) := by
  obtain ⟨j, hj⟩ := hm
  intro z hz
  refine ⟨j, ?_⟩
  have h1 : (1 : ℝ) ≤ (m j).1 := by exact_mod_cast hj
  calc η = 1 * η := (one_mul η).symm
    _ ≤ ((m j).1 : ℝ) * η := mul_le_mul_of_nonneg_right h1 hη.le
    _ < z j := (hz j).1 hj

private lemma gridCell_pairwiseDisjoint {d : ℕ} {η : ℝ} (hη : 0 < η) (K : ℕ) :
    Set.PairwiseDisjoint {m : Fin d → Fin K | ∃ j : Fin d, 0 < (m j).1} (gridCell η K) := by
  intro m₁ _ m₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro z hz1 hz2
  apply hne; ext j
  have h1 := hz1 j; have h2 := hz2 j
  by_contra hneq
  have hlt : (m₁ j).1 < (m₂ j).1 ∨ (m₂ j).1 < (m₁ j).1 := lt_or_gt_of_ne hneq
  rcases hlt with h12 | h21
  · have hm2_pos : 0 < (m₂ j).1 := Nat.zero_lt_of_lt h12
    have hle_cast : ((m₁ j).1 : ℝ) + 1 ≤ ((m₂ j).1 : ℝ) := by exact_mod_cast h12
    have hm1_le : (((m₁ j).1 : ℝ) + 1) * η ≤ ((m₂ j).1 : ℝ) * η :=
      mul_le_mul_of_nonneg_right hle_cast hη.le
    linarith [h1.2, h2.1 hm2_pos]
  · have hm1_pos : 0 < (m₁ j).1 := Nat.zero_lt_of_lt h21
    have hle_cast : ((m₂ j).1 : ℝ) + 1 ≤ ((m₁ j).1 : ℝ) := by exact_mod_cast h21
    have hm2_le : (((m₂ j).1 : ℝ) + 1) * η ≤ ((m₁ j).1 : ℝ) * η :=
      mul_le_mul_of_nonneg_right hle_cast hη.le
    linarith [h2.2, h1.1 hm1_pos]

private lemma mem_gridCell_exists {d : ℕ} {η : ℝ} (hη : 0 < η) {K : ℕ} (hK : 0 < K)
    {z : Fin d → ℝ} (hz_lt : z ∈ unionGt (fun _ ↦ η))
    (hz_le : ∀ i : Fin d, z i ≤ (K : ℝ) * η) :
    ∃ m : Fin d → Fin K, (∃ j : Fin d, 0 < (m j).1) ∧ z ∈ gridCell η K m := by
  have hcoord (i : Fin d) : ∃ k : Fin K,
      (0 < k.1 → (k.1 : ℝ) * η < z i) ∧ z i ≤ ((k.1 : ℝ) + 1) * η := by
    by_cases hzi : z i ≤ η
    · refine ⟨⟨0, hK⟩, fun h ↦ absurd h (lt_irrefl 0), by simpa using hzi⟩
    · push Not at hzi
      have hceil_pos : 1 ≤ Nat.ceil (z i / η) := by
        rw [Nat.one_le_ceil_iff]; exact div_pos (hη.trans hzi) hη
      have hceil_le : Nat.ceil (z i / η) ≤ K := by
        rw [Nat.ceil_le]; exact (div_le_iff₀ hη).mpr (hz_le i)
      refine ⟨⟨Nat.ceil (z i / η) - 1, by omega⟩, fun _ ↦ ?_, ?_⟩
      · have hk_lt : ((Nat.ceil (z i / η) - 1 : ℕ) : ℝ) < z i / η := by
          have : (Nat.ceil (z i / η) - 1 : ℕ) < Nat.ceil (z i / η) := by omega
          exact Nat.lt_ceil.mp this
        exact (lt_div_iff₀ hη).mp hk_lt
      · have hk_eq : ((Nat.ceil (z i / η) - 1 : ℕ) : ℝ) + 1 = (Nat.ceil (z i / η) : ℝ) := by
          have : Nat.ceil (z i / η) - 1 + 1 = Nat.ceil (z i / η) := by omega
          exact_mod_cast this
        rw [hk_eq]
        exact (div_le_iff₀ hη).mp (Nat.le_ceil _)
  choose m hm using hcoord
  refine ⟨m, ?_, hm⟩
  obtain ⟨i₀, hi₀⟩ := hz_lt
  by_contra hzero
  push Not at hzero
  have hm0 : ((m i₀).1 : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_not_pos (not_lt.mpr (hzero i₀))
  have hz0 : z i₀ ≤ η := by simpa [hm0] using (hm i₀).2
  linarith

private lemma pseudoRadius_gridCell_bounds {d : ℕ} (η : ℝ) (K : ℕ)
    (m : Fin d → Fin K) {z : Fin d → ℝ} (hz_nn : ∀ j : Fin d, 0 ≤ z j)
    (hz : z ∈ gridCell η K m) :
    (∑ j : Fin d, ((m j).1 : ℝ) * η) ≤ pseudoRadius z ∧
      pseudoRadius z ≤ (∑ j : Fin d, ((m j).1 : ℝ) * η) + (d : ℝ) * η := by
  have hlo : ∑ j : Fin d, ((m j).1 : ℝ) * η ≤ ∑ j : Fin d, z j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hm0 : (m j).1 = 0
    · simp [hm0, hz_nn j]
    · exact ((hz j).1 (Nat.pos_of_ne_zero hm0)).le
  have hhi : ∑ j : Fin d, z j ≤ ∑ j : Fin d, (((m j).1 : ℝ) * η + η) :=
    Finset.sum_le_sum fun j _ ↦ by linarith [(hz j).2]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hhi
  exact ⟨hlo, hhi⟩

private lemma dist_pseudoAngle_le_of_le {d : ℕ} [NeZero d] {z w : Fin d → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hrz : 1 ≤ pseudoRadius z)
    (hrw : 1 ≤ pseudoRadius w) {δ : ℝ} (hzw : ∀ j, |z j - w j| ≤ δ) :
    dist (pseudoAngle z) (pseudoAngle w) ≤ (1 + (d : ℝ)) * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hzw 0)
  rw [dist_pi_le_iff (mul_nonneg (by positivity) hδ)]
  intro i
  rw [Real.dist_eq, pseudoAngle_def, pseudoAngle_def, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  have hdiff_r : |pseudoRadius w - pseudoRadius z| ≤ (d : ℝ) * δ := by
    rw [pseudoRadius_def, pseudoRadius_def, ← Finset.sum_sub_distrib]
    calc |∑ j : Fin d, (w j - z j)| ≤ ∑ j : Fin d, |w j - z j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, δ := Finset.sum_le_sum fun j _ ↦ by rw [abs_sub_comm]; exact hzw j
      _ = (d : ℝ) * δ := by simp
  have hwi_le : w i / pseudoRadius w ≤ 1 :=
    (div_le_one (zero_lt_one.trans_le hrw)).mpr
      (Finset.single_le_sum (fun j _ ↦ hw j) (Finset.mem_univ i))
  have hwi_nn : 0 ≤ w i / pseudoRadius w := div_nonneg (hw i) (zero_lt_one.trans_le hrw).le
  have hsplit : (pseudoRadius z)⁻¹ * z i - (pseudoRadius w)⁻¹ * w i =
      (z i - w i) / pseudoRadius z +
        (w i / pseudoRadius w) * ((pseudoRadius w - pseudoRadius z) / pseudoRadius z) := by
    field_simp [(zero_lt_one.trans_le hrz).ne', (zero_lt_one.trans_le hrw).ne']; ring
  rw [hsplit]
  calc |(z i - w i) / pseudoRadius z +
        (w i / pseudoRadius w) * ((pseudoRadius w - pseudoRadius z) / pseudoRadius z)|
      ≤ |(z i - w i) / pseudoRadius z| +
          |(w i / pseudoRadius w) * ((pseudoRadius w - pseudoRadius z) / pseudoRadius z)| :=
        abs_add_le _ _
    _ = |z i - w i| / pseudoRadius z +
          (w i / pseudoRadius w) * (|pseudoRadius w - pseudoRadius z| / pseudoRadius z) := by
        rw [abs_div, abs_of_pos (zero_lt_one.trans_le hrz), abs_mul, abs_of_nonneg hwi_nn,
          abs_div, abs_of_pos (zero_lt_one.trans_le hrz)]
    _ ≤ δ / 1 + 1 * ((d : ℝ) * δ / 1) :=
        add_le_add (div_le_div₀ hδ (hzw i) zero_lt_one hrz)
          (mul_le_mul hwi_le (div_le_div₀ (by positivity) hdiff_r zero_lt_one hrz)
            (div_nonneg (abs_nonneg _) (zero_lt_one.trans_le hrz).le) zero_le_one)
    _ = (1 + (d : ℝ)) * δ := by ring

end GridBoxes

/-! ### 2. Scaled Tail Measures and Forward Convergence Proofs -/

section ScaledTailHelpers

private def scaledTail {d : ℕ} (μ : Measure (Fin d → ℝ)) (u : ℝ) : Measure (Fin d → ℝ) :=
  (ENNReal.ofReal u) • (μ.map fun z ↦ u⁻¹ • z)

private lemma scaledTail_ne_top {d : ℕ} (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (u : ℝ) (s : Set (Fin d → ℝ)) : scaledTail μ u s ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ s)

private lemma scaledTail_real {d : ℕ} (μ : Measure (Fin d → ℝ)) {u : ℝ} (hu : 0 < u)
    {s : Set (Fin d → ℝ)} (hs : MeasurableSet s) :
    (scaledTail μ u).real s = u * μ.real {z | u⁻¹ • z ∈ s} := by
  rw [scaledTail, measureReal_def, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hu.le, Measure.map_apply (measurable_const_smul u⁻¹) hs]
  rfl

private lemma scaledTail_unionGt_tendsto {d : ℕ} [NeZero d] (H : AngularMeasure d)
    (μ : Measure (Fin d → ℝ))
    (h3 : ∀ x : Fin d → ℝ, (∀ i : Fin d, 0 < x i) →
      Tendsto (fun u : ℝ ↦ u * μ.real {z : Fin d → ℝ | ∃ i, u * x i < z i})
        atTop (𝓝 (exponentMeasure H x))) :
    ∀ x : Fin d → ℝ, (∀ i : Fin d, 0 < x i) →
      Tendsto (fun u ↦ (scaledTail μ u).real (unionGt x)) atTop
        (𝓝 ((expMeasurePush H).real (unionGt x))) := by
  intro x hx
  rw [show (expMeasurePush H).real (unionGt x) = exponentMeasure H x from
    measureReal_expMeasurePush_union_gt H hx]
  refine (h3 x hx).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
  dsimp only
  rw [scaledTail_real μ hu (measurableSet_unionGt x)]
  congr 2; ext z
  simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, unionGt]
  exact exists_congr fun i ↦ by rw [inv_mul_eq_div, lt_div_iff₀' hu]

private lemma scaledTail_ae_nonneg {d : ℕ} (μ : Measure (Fin d → ℝ))
    (hnn : ∀ᵐ z ∂μ, ∀ i : Fin d, 0 ≤ z i) {u : ℝ} (hu : 0 < u) :
    ∀ᵐ z ∂(scaledTail μ u), ∀ i : Fin d, 0 ≤ z i := by
  have hm : MeasurableSet {z : Fin d → ℝ | ∀ i : Fin d, 0 ≤ z i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
  rw [scaledTail, ae_iff, smul_apply, smul_eq_mul,
    show {a : Fin d → ℝ | ¬∀ i : Fin d, 0 ≤ a i} = {z : Fin d → ℝ | ∀ i : Fin d, 0 ≤ z i}ᶜ from
      rfl,
    Measure.map_apply (measurable_const_smul u⁻¹) hm.compl]
  have hpre : ((fun z : Fin d → ℝ ↦ u⁻¹ • z) ⁻¹' {z : Fin d → ℝ | ∀ i, 0 ≤ z i}ᶜ) =
      {z : Fin d → ℝ | ∀ i, 0 ≤ z i}ᶜ := by
    ext z; simp [mul_nonneg_iff_of_pos_left (inv_pos.mpr hu)]
  rw [hpre, show μ {z : Fin d → ℝ | ∀ i : Fin d, 0 ≤ z i}ᶜ = 0 from ae_iff.mp hnn, mul_zero]

private lemma scaledTail_gridCell_tendsto {d : ℕ} [NeZero d] (H : AngularMeasure d)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (h3 : ∀ x : Fin d → ℝ, (∀ i : Fin d, 0 < x i) →
      Tendsto (fun u : ℝ ↦ u * μ.real {z : Fin d → ℝ | ∃ i, u * x i < z i})
        atTop (𝓝 (exponentMeasure H x)))
    {η : ℝ} (hη : 0 < η) (K : ℕ) (m : Fin d → Fin K) (hm : ∃ j : Fin d, 0 < (m j).1) :
    Tendsto (fun u ↦ (scaledTail μ u).real (gridCell η K m)) atTop
      (𝓝 ((expMeasurePush H).real (gridCell η K m))) := by
  obtain ⟨i₀, hi₀⟩ := hm
  set T : Finset (Fin d) := (Finset.univ.filter fun j : Fin d ↦ 0 < (m j).1).erase i₀
  rw [gridCell_eq_gridBox η K hi₀]
  refine tendsto_measureReal_gridBox H (scaledTail μ)
    (fun u _ x _ ↦ scaledTail_ne_top μ u (unionGt x))
    (scaledTail_unionGt_tendsto H μ h3) i₀ T (Finset.notMem_erase _ _)
    (mul_pos (Nat.cast_pos.mpr hi₀) hη)
    (fun j hj ↦ mul_pos (Nat.cast_pos.mpr (Finset.mem_filter.mp
      (Finset.mem_of_mem_erase hj)).2) hη)
    (fun j ↦ mul_pos (by positivity) hη)
    (mul_le_mul_of_nonneg_right (by linarith) hη.le)
    (fun j _ ↦ mul_le_mul_of_nonneg_right (by linarith) hη.le)

private lemma expMeasurePush_pseudoRadius_gt_ne_top {d : ℕ} [NeZero d] (H : AngularMeasure d)
    {r : ℝ} (hr : 0 < r) : (expMeasurePush H) {z : Fin d → ℝ | r < pseudoRadius z} ≠ ∞ := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hsub : {z : Fin d → ℝ | r < pseudoRadius z} ∩ {z | ∀ i, 0 ≤ z i} ⊆
      unionGt fun _ ↦ r / d := by
    rintro z ⟨hrz, hz_nn⟩
    dsimp only [Set.mem_ofPred_eq] at hrz
    by_contra hnot
    simp only [unionGt, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
    have hle : ∑ i : Fin d, z i ≤ (d : ℝ) * (r / d) :=
      (Finset.sum_le_sum fun i _ ↦ hnot i).trans_eq (by simp)
    rw [mul_div_cancel₀ r hdR.ne'] at hle
    linarith [show pseudoRadius z = ∑ i : Fin d, z i from rfl]
  refine ne_top_of_le_ne_top ?_ (measure_mono_ae ((ae_nonneg_expMeasurePush H).mono fun z hz h ↦
    hsub ⟨h, hz⟩))
  rw [show unionGt (fun _ : Fin d ↦ r / d) = {z : Fin d → ℝ | ∃ i, r / d < z i} from rfl,
    expMeasurePush_union_gt H fun _ ↦ div_pos hr hdR]
  exact ENNReal.ofReal_ne_top

private lemma expMeasurePush_gridIn_ge {d : ℕ} [NeZero d] (H : AngularMeasure d)
    {η : ℝ} (hη_pos : 0 < η) {K : ℕ} (hK_pos : 0 < K) :
    (d : ℝ) / (1 + (d : ℝ) * η) - (d : ℝ) / ((K : ℝ) * η) ≤
      (expMeasurePush H).real (⋃ m ∈ Finset.univ.filter (fun m : Fin d → Fin K ↦
        (∃ j, 0 < (m j).1) ∧ 1 < ∑ j : Fin d, ((m j).1 : ℝ) * η), gridCell η K m) := by
  have hd : 0 < d := NeZero.pos d
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let M : ℝ := (K : ℝ) * η
  let L : (Fin d → Fin K) → ℝ := fun m ↦ ∑ j : Fin d, ((m j).1 : ℝ) * η
  let Min := Finset.univ.filter fun m : Fin d → Fin K ↦ (∃ j, 0 < (m j).1) ∧ 1 < L m
  have hae : ∀ᵐ z ∂(expMeasurePush H), z ∈ {z : Fin d → ℝ | 1 + (d : ℝ) * η < pseudoRadius z} →
      z ∈ unionGt (fun _ ↦ M) ∪ ⋃ m ∈ Min, gridCell η K m :=
    (ae_nonneg_expMeasurePush H).mono fun z hz_nn hrz ↦ by
      dsimp only [Set.mem_ofPred_eq] at hrz
      by_cases hM : z ∈ unionGt fun _ ↦ M
      · exact Or.inl hM
      · right
        simp only [unionGt, Set.mem_ofPred_eq, not_exists, not_lt] at hM
        have h1 : 1 < pseudoRadius z := by linarith [mul_nonneg hdR.le hη_pos.le]
        have hη_mem : z ∈ unionGt fun _ ↦ η := by
          by_contra hnot; simp only [unionGt, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
          have : ∑ i : Fin d, z i ≤ (d : ℝ) * η := by
            calc ∑ i : Fin d, z i ≤ ∑ _i : Fin d, η := Finset.sum_le_sum fun i _ ↦ hnot i
              _ = (d : ℝ) * η := by simp
          linarith [show pseudoRadius z = ∑ i : Fin d, z i from rfl]
        obtain ⟨m, hm0, hmc⟩ := mem_gridCell_exists hη_pos hK_pos hη_mem hM
        have hup := (pseudoRadius_gridCell_bounds η K m hz_nn hmc).2
        exact Set.mem_iUnion₂.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0,
          by dsimp [L] at *; linarith⟩, hmc⟩
  have hle1 : (expMeasurePush H).real {z | 1 + (d : ℝ) * η < pseudoRadius z} ≤
      (expMeasurePush H).real (unionGt fun _ ↦ M) +
        (expMeasurePush H).real (⋃ m ∈ Min, gridCell η K m) := by
    have hfin_G : (expMeasurePush H) (unionGt (fun _ ↦ M) ∪ ⋃ m ∈ Min, gridCell η K m) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (measure_union_le _ _)
      refine (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩).ne
      · rw [show unionGt (fun _ : Fin d ↦ M) = {z | ∃ i, M < z i} from rfl,
          expMeasurePush_union_gt H fun _ ↦ by positivity]
        exact ENNReal.ofReal_lt_top
      · refine (measure_biUnion_finset_le Min (gridCell η K)).trans_lt
          (ENNReal.sum_lt_top.mpr fun m hm ↦ ?_)
        have hm0 := (Finset.mem_filter.mp hm).2.1
        refine lt_of_le_of_lt (measure_mono (gridCell_subset_unionGt hη_pos K hm0)) ?_
        rw [show unionGt (fun _ : Fin d ↦ η) = {z | ∃ i, η < z i} from rfl,
          expMeasurePush_union_gt H fun _ ↦ hη_pos]
        exact ENNReal.ofReal_lt_top
    calc (expMeasurePush H).real {z | 1 + (d : ℝ) * η < pseudoRadius z}
        ≤ (expMeasurePush H).real (unionGt (fun _ ↦ M) ∪ ⋃ m ∈ Min, gridCell η K m) := by
          rw [measureReal_def, measureReal_def]
          exact ENNReal.toReal_mono hfin_G (measure_mono_ae hae)
      _ ≤ (expMeasurePush H).real (unionGt fun _ ↦ M) +
            (expMeasurePush H).real (⋃ m ∈ Min, gridCell η K m) := measureReal_union_le _ _
  have hEM_le : (expMeasurePush H).real (unionGt fun _ ↦ M) ≤ (d : ℝ) / M := by
    rw [show unionGt (fun _ : Fin d ↦ M) = {z | ∃ i, M < z i} from rfl,
      measureReal_expMeasurePush_union_gt H fun _ ↦ by positivity,
      exponentMeasure_of_pos H hd]
    have hint : ∫ w : Fin d → ℝ,
          (Finset.univ.sup' Finset.univ_nonempty fun i ↦ w i / M) ∂H.measure ≤
        ∫ _ : Fin d → ℝ, M⁻¹ ∂H.measure := by
      refine integral_mono_ae (integrable_sup_div H hd _) (integrable_const _)
        (H.ae_mem_simplexSet.mono fun w hw ↦ Finset.sup'_le _ _ fun i _ ↦ ?_)
      rw [← one_div]
      exact div_le_div_of_nonneg_right (mem_Icc_of_mem_simplexSet hw i).2 (by positivity : 0 ≤ M)
    rw [integral_const, probReal_univ, one_smul] at hint
    calc (d : ℝ) * _ ≤ (d : ℝ) * M⁻¹ := mul_le_mul_of_nonneg_left hint hdR.le
      _ = (d : ℝ) / M := (div_eq_mul_inv _ _).symm
  rw [measureReal_expMeasurePush_pseudoRadius_gt H (by positivity)] at hle1
  linarith

private lemma expMeasurePush_gridCell_ne_top {d : ℕ} [NeZero d] (H : AngularMeasure d)
    {η : ℝ} (hη_pos : 0 < η) (K : ℕ) {m : Fin d → Fin K} (hm : ∃ j : Fin d, 0 < (m j).1) :
    (expMeasurePush H) (gridCell η K m) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono (gridCell_subset_unionGt hη_pos K hm))
  rw [show unionGt (fun _ : Fin d ↦ η) = {z | ∃ i, η < z i} from rfl,
    expMeasurePush_union_gt H fun _ ↦ hη_pos]
  exact ENNReal.ofReal_ne_top

private lemma scaledTail_gridUnion_tendsto {d : ℕ} [NeZero d] (H : AngularMeasure d)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (h3 : ∀ x : Fin d → ℝ, (∀ i : Fin d, 0 < x i) →
      Tendsto (fun u : ℝ ↦ u * μ.real {z : Fin d → ℝ | ∃ i, u * x i < z i})
        atTop (𝓝 (exponentMeasure H x)))
    {η : ℝ} (hη_pos : 0 < η) (K : ℕ) (F : Finset (Fin d → Fin K))
    (hF : ∀ m ∈ F, ∃ j : Fin d, 0 < (m j).1) :
    Tendsto (fun u ↦ (scaledTail μ u).real (⋃ m ∈ F, gridCell η K m)) atTop
      (𝓝 ((expMeasurePush H).real (⋃ m ∈ F, gridCell η K m))) := by
  have hunion_eq (ρ : Measure (Fin d → ℝ)) (hfin : ∀ m ∈ F, ρ (gridCell η K m) ≠ ∞) :
      ρ.real (⋃ m ∈ F, gridCell η K m) = ∑ m ∈ F, ρ.real (gridCell η K m) := by
    rw [measureReal_def, measure_biUnion_finset (fun m₁ hm₁ m₂ hm₂ hne ↦
      gridCell_pairwiseDisjoint hη_pos K (hF m₁ hm₁) (hF m₂ hm₂) hne)
      (fun m _ ↦ measurableSet_gridCell η K m), ENNReal.toReal_sum fun m hm ↦ hfin m hm]
    rfl
  rw [hunion_eq (expMeasurePush H) fun m hm ↦ expMeasurePush_gridCell_ne_top H hη_pos K (hF m hm)]
  have hsum := tendsto_finsetSum F fun m hm ↦
    scaledTail_gridCell_tendsto H μ h3 hη_pos K m (hF m hm)
  refine hsum.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u _ ↦ ?_)
  exact (hunion_eq (scaledTail μ u) fun m _ ↦ scaledTail_ne_top μ u _).symm

/-- Under coordinatewise nonnegativity in `[NeZero d]`, multivariate regular variation against
`exponentMeasure H` implies radial tail convergence
`u * μ.real {z | u < pseudoRadius z} → d`. -/
theorem tendsto_pseudoRadius_of_regVar {d : ℕ} [NeZero d] (H : AngularMeasure d)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hnn : ∀ᵐ z ∂μ, ∀ i : Fin d, 0 ≤ z i)
    (h3 : ∀ x : Fin d → ℝ, (∀ i : Fin d, 0 < x i) →
      Tendsto (fun u : ℝ ↦ u * μ.real {z : Fin d → ℝ | ∃ i, u * x i < z i})
        atTop (𝓝 (exponentMeasure H x))) :
    Tendsto (fun u : ℝ ↦ u * μ.real {z : Fin d → ℝ | u < pseudoRadius z}) atTop (𝓝 (d : ℝ)) := by
  have hd : 0 < d := NeZero.pos d
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη_pos, hη_lt, hη_gap⟩ :
      ∃ η : ℝ, 0 < η ∧ η < (2 * (d : ℝ))⁻¹ ∧
        (d : ℝ) / (1 - (d : ℝ) * η) - (d : ℝ) / (1 + (d : ℝ) * η) < ε / 4 := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (d : ℝ) / (1 - (d : ℝ) * t) -
        (d : ℝ) / (1 + (d : ℝ) * t)) 0 := by fun_prop (disch := norm_num)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (hcont.eventually (Iio_mem_nhds (by norm_num; exact div_pos hε (by norm_num : (0 : ℝ) < 4))))
    let η := min (δ / 2) ((4 * (d : ℝ))⁻¹)
    refine ⟨η, by positivity, (min_le_right _ _).trans_lt (inv_strictAnti₀ (by positivity)
      (by linarith)), ?_⟩
    have hη_ball : η ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    exact hball hη_ball
  have hdη_half : (d : ℝ) * η < 1 / 2 := by
    calc (d : ℝ) * η < (d : ℝ) * (2 * (d : ℝ))⁻¹ := mul_lt_mul_of_pos_left hη_lt hdR
      _ = 1 / 2 := by field_simp [hdR.ne']
  obtain ⟨K, hK_pos, hKM_lt, hKM_gt⟩ : ∃ K : ℕ, 0 < K ∧ (d : ℝ) / ((K : ℝ) * η) < ε / 4 ∧
      1 < (K : ℝ) * η := by
    obtain ⟨K, hK⟩ := exists_nat_gt (max ((4 * (d : ℝ) / (ε * η)) + 1) (η⁻¹ + 1))
    have hK_pos : 0 < K := by
      have : (0 : ℝ) < K := lt_of_le_of_lt (le_trans (by positivity) (le_max_right _ _)) hK
      exact_mod_cast this
    have hK1 : 4 * (d : ℝ) / (ε * η) < (K : ℝ) :=
      lt_of_le_of_lt (by linarith [le_max_left ((4 * (d : ℝ) / (ε * η)) + 1) (η⁻¹ + 1)]) hK
    have hK2 : η⁻¹ < (K : ℝ) :=
      lt_of_le_of_lt (by linarith [le_max_right ((4 * (d : ℝ) / (ε * η)) + 1) (η⁻¹ + 1)]) hK
    refine ⟨K, hK_pos, ?_, (inv_lt_iff_one_lt_mul₀' hη_pos).mp hK2 |>.trans_eq (mul_comm _ _)⟩
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    have h1 := (div_lt_iff₀ (mul_pos hε hη_pos)).mp hK1
    linarith
  let M : ℝ := (K : ℝ) * η
  let L : (Fin d → Fin K) → ℝ := fun m ↦ ∑ j : Fin d, ((m j).1 : ℝ) * η
  let Min := Finset.univ.filter fun m : Fin d → Fin K ↦ (∃ j, 0 < (m j).1) ∧ 1 < L m
  let Mout := Finset.univ.filter fun m : Fin d → Fin K ↦
    (∃ j, 0 < (m j).1) ∧ 1 < L m + (d : ℝ) * η
  have hMin_sub (u : ℝ) (hu : 0 < u) :
      (scaledTail μ u).real (⋃ m ∈ Min, gridCell η K m) ≤
        (scaledTail μ u).real {z | 1 < pseudoRadius z} := by
    have hae : ∀ᵐ z ∂(scaledTail μ u), z ∈ ⋃ m ∈ Min, gridCell η K m →
        z ∈ {z : Fin d → ℝ | 1 < pseudoRadius z} :=
      (scaledTail_ae_nonneg μ hnn hu).mono fun z hz_nn hzm ↦ by
        obtain ⟨m, hm, hzc⟩ := Set.mem_iUnion₂.mp hzm
        exact (Finset.mem_filter.mp hm).2.2.trans_le
          (pseudoRadius_gridCell_bounds η K m hz_nn hzc).1
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (scaledTail_ne_top μ u _) (measure_mono_ae hae)
  have hMout_sup (u : ℝ) (hu : 0 < u) :
      (scaledTail μ u).real {z | 1 < pseudoRadius z} ≤
        (scaledTail μ u).real (unionGt fun _ ↦ M) +
          (scaledTail μ u).real (⋃ m ∈ Mout, gridCell η K m) := by
    have hae : ∀ᵐ z ∂(scaledTail μ u), z ∈ {z : Fin d → ℝ | 1 < pseudoRadius z} →
        z ∈ unionGt (fun _ ↦ M) ∪ ⋃ m ∈ Mout, gridCell η K m :=
      (scaledTail_ae_nonneg μ hnn hu).mono fun z hz_nn hrz ↦ by
        dsimp only [Set.mem_ofPred_eq] at hrz
        by_cases hM : z ∈ unionGt fun _ ↦ M
        · exact Or.inl hM
        · right
          simp only [unionGt, Set.mem_ofPred_eq, not_exists, not_lt] at hM
          have hη_mem : z ∈ unionGt fun _ ↦ η := by
            by_contra hnot
            simp only [unionGt, Set.mem_ofPred_eq, not_exists, not_lt] at hnot
            have hle : ∑ i : Fin d, z i ≤ (d : ℝ) * η := by
              calc ∑ i : Fin d, z i ≤ ∑ _i : Fin d, η := Finset.sum_le_sum fun i _ ↦ hnot i
                _ = (d : ℝ) * η := by simp
            linarith [show pseudoRadius z = ∑ i : Fin d, z i from rfl]
          obtain ⟨m, hm0, hmc⟩ := mem_gridCell_exists hη_pos hK_pos hη_mem hM
          exact Set.mem_iUnion₂.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0,
            hrz.trans_le (pseudoRadius_gridCell_bounds η K m hz_nn hmc).2⟩, hmc⟩
    calc (scaledTail μ u).real {z | 1 < pseudoRadius z}
        ≤ (scaledTail μ u).real (unionGt (fun _ ↦ M) ∪ ⋃ m ∈ Mout, gridCell η K m) := by
          rw [measureReal_def, measureReal_def]
          exact ENNReal.toReal_mono
            (ne_top_of_le_ne_top (ENNReal.add_lt_top.mpr
              ⟨lt_top_iff_ne_top.mpr (scaledTail_ne_top μ u _),
               lt_top_iff_ne_top.mpr (scaledTail_ne_top μ u _)⟩).ne (measure_union_le _ _))
            (measure_mono_ae hae)
      _ ≤ (scaledTail μ u).real (unionGt fun _ ↦ M) +
            (scaledTail μ u).real (⋃ m ∈ Mout, gridCell η K m) :=
          measureReal_union_le _ _
  have hMin_H := expMeasurePush_gridIn_ge H hη_pos hK_pos
  have hMout_H : (expMeasurePush H).real (⋃ m ∈ Mout, gridCell η K m) ≤
      (d : ℝ) / (1 - (d : ℝ) * η) := by
    have hsub : ∀ᵐ z ∂(expMeasurePush H), z ∈ ⋃ m ∈ Mout, gridCell η K m →
        z ∈ {z : Fin d → ℝ | 1 - (d : ℝ) * η < pseudoRadius z} :=
      (ae_nonneg_expMeasurePush H).mono fun z hz_nn hzm ↦ by
        obtain ⟨m, hm, hzc⟩ := Set.mem_iUnion₂.mp hzm
        have h1 := (Finset.mem_filter.mp hm).2.2
        have hlo := (pseudoRadius_gridCell_bounds η K m hz_nn hzc).1
        dsimp [L] at h1
        change 1 - (d : ℝ) * η < pseudoRadius z
        linarith
    rw [← measureReal_expMeasurePush_pseudoRadius_gt H (by linarith), measureReal_def,
      measureReal_def]
    exact ENNReal.toReal_mono (expMeasurePush_pseudoRadius_gt_ne_top H (by linarith))
      (measure_mono_ae hsub)
  have hMin_lim := scaledTail_gridUnion_tendsto H μ h3 hη_pos K Min
    fun m hm ↦ (Finset.mem_filter.mp hm).2.1
  have hMout_lim := scaledTail_gridUnion_tendsto H μ h3 hη_pos K Mout
    fun m hm ↦ (Finset.mem_filter.mp hm).2.1
  have hEM_lim := scaledTail_unionGt_tendsto H μ h3 (fun _ ↦ M) fun _ ↦ by positivity
  have hEM_H : (expMeasurePush H).real (unionGt fun _ ↦ M) ≤ (d : ℝ) / M := by
    rw [show unionGt (fun _ : Fin d ↦ M) = {z | ∃ i, M < z i} from rfl,
      measureReal_expMeasurePush_union_gt H fun _ ↦ by positivity,
      exponentMeasure_of_pos H hd]
    have hint : ∫ w : Fin d → ℝ,
          (Finset.univ.sup' Finset.univ_nonempty fun i ↦ w i / M) ∂H.measure ≤
        ∫ _ : Fin d → ℝ, M⁻¹ ∂H.measure := by
      refine integral_mono_ae (integrable_sup_div H hd _) (integrable_const _)
        (H.ae_mem_simplexSet.mono fun w hw ↦ Finset.sup'_le _ _ fun i _ ↦ ?_)
      rw [← one_div]
      exact div_le_div_of_nonneg_right (mem_Icc_of_mem_simplexSet hw i).2 (by positivity : 0 ≤ M)
    rw [integral_const, probReal_univ, one_smul] at hint
    calc (d : ℝ) * _ ≤ (d : ℝ) * M⁻¹ := mul_le_mul_of_nonneg_left hint hdR.le
      _ = (d : ℝ) / M := (div_eq_mul_inv _ _).symm
  have hdiff_lo : (d : ℝ) - ε / 2 < (expMeasurePush H).real (⋃ m ∈ Min, gridCell η K m) := by
    have hpos1 : 0 < 1 - (d : ℝ) * η := by linarith
    have hle1 : (d : ℝ) ≤ (d : ℝ) / (1 - (d : ℝ) * η) :=
      (le_div_iff₀ hpos1).mpr (by nlinarith [mul_nonneg hdR.le hη_pos.le])
    linarith
  have hdiff_hi : (expMeasurePush H).real (unionGt fun _ ↦ M) +
      (expMeasurePush H).real (⋃ m ∈ Mout, gridCell η K m) < (d : ℝ) + ε / 2 := by
    have hpos2 : 0 < 1 + (d : ℝ) * η := by positivity
    have hle2 : (d : ℝ) / (1 + (d : ℝ) * η) ≤ (d : ℝ) :=
      (div_le_iff₀ hpos2).mpr (by nlinarith [mul_nonneg hdR.le hη_pos.le])
    linarith
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hMin_lim.eventually (Ioi_mem_nhds hdiff_lo),
    (hEM_lim.add hMout_lim).eventually (Iio_mem_nhds hdiff_hi)] with u hu hlo_u hhi_u
  have hν_eq : (scaledTail μ u).real {z | 1 < pseudoRadius z} =
      u * μ.real {z | u < pseudoRadius z} := by
    rw [scaledTail_real μ hu (measurableSet_lt measurable_const measurable_pseudoRadius)]
    congr 2; ext z
    simp only [Set.mem_ofPred_eq, pseudoRadius_smul]
    rw [inv_mul_eq_div, lt_div_iff₀' hu, mul_one]
  have hlo1 := hMin_sub u hu
  have hhi1 := hMout_sup u hu
  rw [hν_eq] at hlo1 hhi1
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma abs_setIntegral_sub_sum_gridCell_le {d : ℕ} [NeZero d] (ρ : Measure (Fin d → ℝ))
    (hρ_ae : ∀ᵐ z ∂ρ, ∀ i : Fin d, 0 ≤ z i)
    (hρ_fin : ρ {z : Fin d → ℝ | 1 < pseudoRadius z} ≠ ∞)
    {η : ℝ} (hη : 0 < η) (K : ℕ) (Min : Finset (Fin d → Fin K))
    (hMin_pos : ∀ m ∈ Min, (∃ j : Fin d, 0 < (m j).1) ∧
      1 < ∑ j : Fin d, ((m j).1 : ℝ) * η)
    {f : (Fin d → ℝ) → ℝ} (hf_meas : Measurable f) {M : ℝ} {L : ℝ≥0}
    (hM : ∀ w, |f w| ≤ M) (hL : LipschitzWith L f) :
    |∫ z in {z : Fin d → ℝ | 1 < pseudoRadius z}, f (pseudoAngle z) ∂ρ -
        ∑ m ∈ Min, f (pseudoAngle fun j ↦ ((m j).1 : ℝ) * η + η / 2) *
          ρ.real (gridCell η K m)| ≤
      M * (ρ.real {z : Fin d → ℝ | 1 < pseudoRadius z} - ρ.real (⋃ m ∈ Min, gridCell η K m)) +
        ((L : ℝ) * (1 + (d : ℝ)) * (η / 2)) * ρ.real (⋃ m ∈ Min, gridCell η K m) := by
  let Rset : Set (Fin d → ℝ) := {z | 1 < pseudoRadius z}
  let G : Set (Fin d → ℝ) := ⋃ m ∈ Min, gridCell η K m
  let w_m (m : Fin d → Fin K) : Fin d → ℝ := fun j ↦ ((m j).1 : ℝ) * η + η / 2
  have hm_R : MeasurableSet Rset := measurableSet_lt measurable_const measurable_pseudoRadius
  have hm_G : MeasurableSet G := MeasurableSet.biUnion Min.countable_toSet
    fun m _ ↦ measurableSet_gridCell η K m
  have hG_ae : ∀ᵐ z ∂ρ, z ∈ G → z ∈ Rset := hρ_ae.mono fun z hz_nn hzm ↦ by
    obtain ⟨m, hm, hzc⟩ := Set.mem_iUnion₂.mp hzm
    exact (hMin_pos m hm).2.trans_le (pseudoRadius_gridCell_bounds η K m hz_nn hzc).1
  have hG_fin : ρ G ≠ ∞ := ne_top_of_le_ne_top hρ_fin (measure_mono_ae hG_ae)
  have hm_cell (m : Fin d → Fin K) : MeasurableSet (gridCell η K m) := measurableSet_gridCell η K m
  have hcell_fin (m : Fin d → Fin K) (hm : m ∈ Min) : ρ (gridCell η K m) ≠ ∞ :=
    ne_top_of_le_ne_top hG_fin
      (measure_mono (Set.subset_iUnion₂_of_subset m hm Set.Subset.rfl))
  have hG_real : ρ.real G = ∑ m ∈ Min, ρ.real (gridCell η K m) := by
    rw [measureReal_def, measure_biUnion_finset (fun m₁ hm₁ m₂ hm₂ hne ↦
      gridCell_pairwiseDisjoint hη K (hMin_pos m₁ hm₁).1 (hMin_pos m₂ hm₂).1 hne)
      (fun m _ ↦ hm_cell m), ENNReal.toReal_sum fun m hm ↦ hcell_fin m hm]
    rfl
  have hdiff_real : ρ.real (Rset \ G) = ρ.real Rset - ρ.real G := by
    have hGR_eq : ρ (G ∩ Rset) = ρ G := by
      refine measure_congr ?_
      filter_upwards [hG_ae] with z hz
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hz h⟩⟩
    have hRG_eq : ρ (Rset ∩ G) = ρ G := by rwa [Set.inter_comm]
    have hsplit := measure_inter_add_sdiff Rset hm_G (μ := ρ)
    rw [hRG_eq] at hsplit
    have hfin_diff : ρ (Rset \ G) ≠ ∞ := ne_top_of_le_ne_top hρ_fin (measure_mono Set.sdiff_subset)
    have hreal_split := congrArg ENNReal.toReal hsplit
    rw [ENNReal.toReal_add hG_fin hfin_diff] at hreal_split
    linarith [show ρ.real Rset = (ρ Rset).toReal from rfl,
      show ρ.real G = (ρ G).toReal from rfl,
      show ρ.real (Rset \ G) = (ρ (Rset \ G)).toReal from rfl]
  have hf_comp : Measurable (fun z : Fin d → ℝ ↦ f (pseudoAngle z)) :=
    hf_meas.comp measurable_pseudoAngle
  have hint_R : IntegrableOn (fun z ↦ f (pseudoAngle z)) Rset ρ :=
    IntegrableOn.of_bound hρ_fin.lt_top hf_comp.aestronglyMeasurable M
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hM _)
  have hint_G : IntegrableOn (fun z ↦ f (pseudoAngle z)) G ρ :=
    IntegrableOn.of_bound hG_fin.lt_top hf_comp.aestronglyMeasurable M
      (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hM _)
  have hint_diff : IntegrableOn (fun z ↦ f (pseudoAngle z)) (Rset \ G) ρ :=
    hint_R.mono_set Set.sdiff_subset
  have hint_cell (m : Fin d → Fin K) (hm : m ∈ Min) :
      IntegrableOn (fun z ↦ f (pseudoAngle z)) (gridCell η K m) ρ :=
    hint_G.mono_set (Set.subset_iUnion₂_of_subset m hm Set.Subset.rfl)
  have hint_diff_ind : Integrable ((Rset \ G).indicator (fun z ↦ f (pseudoAngle z))) ρ :=
    (integrable_indicator_iff (hm_R.diff hm_G)).mpr hint_diff
  have hint_cell_ind (m : Fin d → Fin K) (hm : m ∈ Min) :
      Integrable ((gridCell η K m).indicator (fun z ↦ f (pseudoAngle z))) ρ :=
    (integrable_indicator_iff (hm_cell m)).mpr (hint_cell m hm)
  have hae_split : Rset.indicator (fun z ↦ f (pseudoAngle z)) =ᵐ[ρ]
      fun z ↦ (Rset \ G).indicator (fun z ↦ f (pseudoAngle z)) z +
        ∑ m ∈ Min, (gridCell η K m).indicator (fun z ↦ f (pseudoAngle z)) z := by
    have hdisj (z : Fin d → ℝ) :
        G.indicator (fun z ↦ f (pseudoAngle z)) z =
          ∑ m ∈ Min, (gridCell η K m).indicator (fun z ↦ f (pseudoAngle z)) z := by
      by_cases hzG : z ∈ G
      · rw [Set.indicator_of_mem hzG]
        obtain ⟨m₀, hm₀, hzm₀⟩ := Set.mem_iUnion₂.mp hzG
        rw [Finset.sum_eq_single m₀]
        · rw [Set.indicator_of_mem hzm₀]
        · intro m hm hne
          have hdj := gridCell_pairwiseDisjoint hη K
            (hMin_pos m hm).1 (hMin_pos m₀ hm₀).1 hne
          rw [Set.indicator_of_notMem (Set.disjoint_right.mp hdj hzm₀)]
        · intro hnot; exact absurd hm₀ hnot
      · rw [Set.indicator_of_notMem hzG]
        symm; refine Finset.sum_eq_zero fun m hm ↦ ?_
        exact Set.indicator_of_notMem (fun hzm ↦ hzG (Set.mem_iUnion₂.mpr ⟨m, hm, hzm⟩)) _
    filter_upwards [hG_ae] with z hz
    rw [← hdisj z]
    by_cases hzR : z ∈ Rset
    · by_cases hzG : z ∈ G
      · simp [hzR, hzG]
      · simp [hzR, hzG]
    · have hzG : z ∉ G := fun h ↦ hzR (hz h)
      simp [hzR, hzG]
  have hint_eq : ∫ z in Rset, f (pseudoAngle z) ∂ρ -
        ∑ m ∈ Min, f (pseudoAngle (w_m m)) * ρ.real (gridCell η K m) =
      ∫ z in (Rset \ G), f (pseudoAngle z) ∂ρ +
        ∑ m ∈ Min, ∫ z in gridCell η K m, (f (pseudoAngle z) - f (pseudoAngle (w_m m))) ∂ρ := by
    rw [← integral_indicator hm_R, integral_congr_ae hae_split,
      integral_add hint_diff_ind (integrable_finsetSum Min hint_cell_ind),
      integral_finsetSum Min hint_cell_ind, integral_indicator (hm_R.diff hm_G)]
    have hterm (m : Fin d → Fin K) (hm : m ∈ Min) :
        ∫ z, (gridCell η K m).indicator (fun z ↦ f (pseudoAngle z)) z ∂ρ -
          f (pseudoAngle (w_m m)) * ρ.real (gridCell η K m) =
          ∫ z in gridCell η K m, (f (pseudoAngle z) - f (pseudoAngle (w_m m))) ∂ρ := by
      have : IsFiniteMeasure (ρ.restrict (gridCell η K m)) :=
        ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
            exact lt_top_iff_ne_top.mpr (hcell_fin m hm)⟩
      rw [integral_indicator (hm_cell m),
        integral_sub (hint_cell m hm) (integrableOn_const (hs := hcell_fin m hm)),
        setIntegral_const, smul_eq_mul, mul_comm (ρ.real (gridCell η K m)) _]
    rw [add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl hterm
  rw [hint_eq]
  have h1 : |∫ z in (Rset \ G), f (pseudoAngle z) ∂ρ| ≤ M * ρ.real (Rset \ G) := by
    have hfin_diff : ρ (Rset \ G) ≠ ∞ := ne_top_of_le_ne_top hρ_fin (measure_mono Set.sdiff_subset)
    have : IsFiniteMeasure (ρ.restrict (Rset \ G)) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
          exact lt_top_iff_ne_top.mpr hfin_diff⟩
    calc |∫ z in (Rset \ G), f (pseudoAngle z) ∂ρ|
        ≤ ∫ z in (Rset \ G), |f (pseudoAngle z)| ∂ρ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (f := fun z ↦ f (pseudoAngle z))
              (μ := ρ.restrict (Rset \ G))
      _ ≤ ∫ _ in (Rset \ G), M ∂ρ :=
          integral_mono hint_diff.norm (integrableOn_const (hs := hfin_diff)) fun z ↦ hM _
      _ = M * ρ.real (Rset \ G) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h2 (m : Fin d → Fin K) (hm : m ∈ Min) :
      |∫ z in gridCell η K m, (f (pseudoAngle z) - f (pseudoAngle (w_m m))) ∂ρ| ≤
        ((L : ℝ) * (1 + (d : ℝ)) * (η / 2)) * ρ.real (gridCell η K m) := by
    have : IsFiniteMeasure (ρ.restrict (gridCell η K m)) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
          exact lt_top_iff_ne_top.mpr (hcell_fin m hm)⟩
    have hae_cell : ∀ᵐ z ∂(ρ.restrict (gridCell η K m)),
        |f (pseudoAngle z) - f (pseudoAngle (w_m m))| ≤ (L : ℝ) * (1 + (d : ℝ)) * (η / 2) := by
      filter_upwards [ae_restrict_mem (hm_cell m), ae_restrict_of_ae hρ_ae] with z hzc hz_nn
      have hw_nn : ∀ j, 0 ≤ w_m m j := fun j ↦ by dsimp [w_m]; positivity
      have hrz : 1 ≤ pseudoRadius z :=
        (hMin_pos m hm).2.le.trans (pseudoRadius_gridCell_bounds η K m hz_nn hzc).1
      have hrw : 1 ≤ pseudoRadius (w_m m) := by
        have hsum_le : (∑ j : Fin d, ((m j).1 : ℝ) * η) ≤ pseudoRadius (w_m m) := by
          rw [pseudoRadius_def]
          exact Finset.sum_le_sum fun j _ ↦ by dsimp [w_m]; linarith
        exact (hMin_pos m hm).2.le.trans hsum_le
      have hzw : ∀ j, |z j - w_m m j| ≤ η / 2 := fun j ↦ by
        have hj1 : ((m j).1 : ℝ) * η ≤ z j := by
          by_cases hm0 : (m j).1 = 0
          · simp [hm0, hz_nn j]
          · exact ((hzc j).1 (Nat.pos_of_ne_zero hm0)).le
        have hj2 := (hzc j).2
        rw [abs_le]; dsimp [w_m]; exact ⟨by linarith, by linarith⟩
      calc |f (pseudoAngle z) - f (pseudoAngle (w_m m))|
          = dist (f (pseudoAngle z)) (f (pseudoAngle (w_m m))) := (Real.dist_eq _ _).symm
        _ ≤ (L : ℝ) * dist (pseudoAngle z) (pseudoAngle (w_m m)) := hL.dist_le_mul _ _
        _ ≤ (L : ℝ) * ((1 + (d : ℝ)) * (η / 2)) :=
            mul_le_mul_of_nonneg_left
              (dist_pseudoAngle_le_of_le hw_nn hrz hrw hzw) L.coe_nonneg
        _ = (L : ℝ) * (1 + (d : ℝ)) * (η / 2) := by ring
    calc |∫ z in gridCell η K m, (f (pseudoAngle z) - f (pseudoAngle (w_m m))) ∂ρ|
        ≤ ∫ z in gridCell η K m, |f (pseudoAngle z) - f (pseudoAngle (w_m m))| ∂ρ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (f := fun z ↦ f (pseudoAngle z) - f (pseudoAngle (w_m m)))
              (μ := ρ.restrict (gridCell η K m))
      _ ≤ ∫ _ in gridCell η K m, ((L : ℝ) * (1 + (d : ℝ)) * (η / 2)) ∂ρ :=
          integral_mono_ae ((hint_cell m hm).sub (integrableOn_const (hs := hcell_fin m hm))).norm
            (integrableOn_const (hs := hcell_fin m hm)) hae_cell
      _ = ((L : ℝ) * (1 + (d : ℝ)) * (η / 2)) * ρ.real (gridCell η K m) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  calc |∫ z in Rset \ G, f (pseudoAngle z) ∂ρ +
        ∑ m ∈ Min, ∫ z in gridCell η K m, (f (pseudoAngle z) - f (pseudoAngle (w_m m))) ∂ρ|
      ≤ |∫ z in Rset \ G, f (pseudoAngle z) ∂ρ| +
          |∑ m ∈ Min, ∫ z in gridCell η K m, (f (pseudoAngle z) - f (pseudoAngle (w_m m))) ∂ρ| :=
        abs_add_le _ _
    _ ≤ M * ρ.real (Rset \ G) +
          ∑ m ∈ Min, |∫ z in gridCell η K m, (f (pseudoAngle z) - f (pseudoAngle (w_m m))) ∂ρ| :=
        add_le_add h1 (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ M * (ρ.real Rset - ρ.real G) +
          ∑ m ∈ Min, ((L : ℝ) * (1 + (d : ℝ)) * (η / 2)) * ρ.real (gridCell η K m) :=
        add_le_add (by rw [hdiff_real]) (Finset.sum_le_sum fun m hm ↦ h2 m hm)
    _ = M * (ρ.real Rset - ρ.real G) + ((L : ℝ) * (1 + (d : ℝ)) * (η / 2)) * ρ.real G := by
        rw [← Finset.mul_sum, hG_real]

private lemma tendsto_setIntegral_scaledTail_of_regVar {d : ℕ} [NeZero d] (H : AngularMeasure d)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hnn : ∀ᵐ z ∂μ, ∀ i : Fin d, 0 ≤ z i)
    (h3 : ∀ x : Fin d → ℝ, (∀ i : Fin d, 0 < x i) →
      Tendsto (fun u : ℝ ↦ u * μ.real {z : Fin d → ℝ | ∃ i, u * x i < z i})
        atTop (𝓝 (exponentMeasure H x)))
    (hrad : Tendsto (fun u : ℝ ↦ u * μ.real {z : Fin d → ℝ | u < pseudoRadius z}) atTop (𝓝 (d : ℝ)))
    {f : (Fin d → ℝ) → ℝ} {M : ℝ} (hM_pos : 0 < M) (hM : ∀ w, |f w| ≤ M)
    {L : ℝ≥0} (hL : LipschitzWith L f) :
    Tendsto (fun u : ℝ ↦
        ∫ z in {z : Fin d → ℝ | 1 < pseudoRadius z}, f (pseudoAngle z) ∂(scaledTail μ u))
      atTop (𝓝 ((d : ℝ) * ∫ w, f w ∂H.measure)) := by
  have hd : 0 < d := NeZero.pos d
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hH_Rfin := expMeasurePush_pseudoRadius_gt_ne_top H one_pos
  rw [← div_one (d : ℝ), ← setIntegral_expMeasurePush_pseudoRadius_gt H one_pos
    hL.continuous.measurable hM, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη_pos, hη_gap, hη_lip⟩ :
      ∃ η : ℝ, 0 < η ∧ ((d : ℝ) - (d : ℝ) / (1 + (d : ℝ) * η)) < ε / (8 * M) ∧
        ((L : ℝ) * (1 + (d : ℝ)) * (η / 2)) * ((d : ℝ) + 1) < ε / 8 := by
    have hcont : ContinuousAt (fun t : ℝ ↦ (d : ℝ) - (d : ℝ) / (1 + (d : ℝ) * t)) 0 := by
      fun_prop (disch := norm_num)
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp
      (hcont.eventually (Iio_mem_nhds (by simpa using div_pos hε (by positivity : 0 < 8 * M))))
    let D_lip : ℝ := ((L : ℝ) * (1 + (d : ℝ)) / 2 + 1) * ((d : ℝ) + 1)
    have hD_pos : 0 < D_lip := by positivity
    let cap : ℝ := ε / (8 * D_lip)
    let η := min (δ₁ / 2) (cap / 2)
    have hη_pos : 0 < η := by positivity
    refine ⟨η, hη_pos, ?_, ?_⟩
    · exact hball₁ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη_pos]
                       exact (min_le_left _ _).trans_lt (half_lt_self hδ₁))
    · have hη_cap : η < cap := (min_le_right _ _).trans_lt (half_lt_self (by positivity))
      have h1 : η * D_lip < ε / 8 := by
        have hlt := mul_lt_mul_of_pos_right hη_cap hD_pos
        dsimp [cap] at hlt
        rwa [div_mul_eq_mul_div, mul_comm (8 : ℝ) D_lip, ← div_div,
          mul_div_cancel_right₀ _ hD_pos.ne'] at hlt
      have h2 : (L : ℝ) * (1 + (d : ℝ)) * (η / 2) * ((d : ℝ) + 1) ≤ η * D_lip := by
        dsimp [D_lip]; nlinarith [L.coe_nonneg, hη_pos.le, hdR.le]
      linarith
  obtain ⟨K, hK_pos, hKM_lt⟩ : ∃ K : ℕ, 0 < K ∧
      (d : ℝ) / ((K : ℝ) * η) < ε / (8 * M) := by
    obtain ⟨K, hK⟩ := exists_nat_gt ((8 * M * (d : ℝ) / (ε * η)) + 1)
    have hK_pos : 0 < K := by
      have : (0 : ℝ) < K := lt_of_le_of_lt (by positivity) hK
      exact_mod_cast this
    have hK1 : 8 * M * (d : ℝ) / (ε * η) < (K : ℝ) := lt_of_le_of_lt (by linarith) hK
    refine ⟨K, hK_pos, ?_⟩
    rw [div_lt_div_iff₀ (by positivity) (mul_pos (by norm_num) hM_pos)]
    have h1 := (div_lt_iff₀ (mul_pos hε hη_pos)).mp hK1
    nlinarith [hM_pos]
  let Lf : (Fin d → Fin K) → ℝ := fun m ↦ ∑ j : Fin d, ((m j).1 : ℝ) * η
  let Min := Finset.univ.filter fun m : Fin d → Fin K ↦ (∃ j, 0 < (m j).1) ∧ 1 < Lf m
  have hMin_pos : ∀ m ∈ Min, (∃ j : Fin d, 0 < (m j).1) ∧
      1 < ∑ j : Fin d, ((m j).1 : ℝ) * η := fun m hm ↦ (Finset.mem_filter.mp hm).2
  let G : Set (Fin d → ℝ) := ⋃ m ∈ Min, gridCell η K m
  let w_m (m : Fin d → Fin K) : Fin d → ℝ := fun j ↦ ((m j).1 : ℝ) * η + η / 2
  have hH_G_ge : (d : ℝ) / (1 + (d : ℝ) * η) - (d : ℝ) / ((K : ℝ) * η) ≤
      (expMeasurePush H).real G := expMeasurePush_gridIn_ge H hη_pos hK_pos
  have hH_R : (expMeasurePush H).real {z : Fin d → ℝ | 1 < pseudoRadius z} = (d : ℝ) := by
    rw [measureReal_expMeasurePush_pseudoRadius_gt H one_pos, div_one]
  have hH_diff_lt : M * ((expMeasurePush H).real {z | 1 < pseudoRadius z} -
      (expMeasurePush H).real G) < ε / 4 := by
    have h1 : (expMeasurePush H).real {z | 1 < pseudoRadius z} - (expMeasurePush H).real G ≤
        ((d : ℝ) - (d : ℝ) / (1 + (d : ℝ) * η)) + (d : ℝ) / ((K : ℝ) * η) := by
      rw [hH_R]; linarith
    have h2 : ((d : ℝ) - (d : ℝ) / (1 + (d : ℝ) * η)) + (d : ℝ) / ((K : ℝ) * η) <
        ε / (4 * M) := by
      have h8 : ε / (8 * M) + ε / (8 * M) = ε / (4 * M) := by field_simp; ring
      linarith
    calc M * ((expMeasurePush H).real {z | 1 < pseudoRadius z} - (expMeasurePush H).real G)
        < M * (ε / (4 * M)) := mul_lt_mul_of_pos_left (h1.trans_lt h2) hM_pos
      _ = ε / 4 := by field_simp [hM_pos.ne']
  have hH_G_le : (expMeasurePush H).real G ≤ (d : ℝ) := by
    have hae : ∀ᵐ z ∂(expMeasurePush H), z ∈ G → z ∈ {z : Fin d → ℝ | 1 < pseudoRadius z} :=
      (ae_nonneg_expMeasurePush H).mono fun z hz_nn hzm ↦ by
        obtain ⟨m, hm, hzc⟩ := Set.mem_iUnion₂.mp hzm
        exact (hMin_pos m hm).2.trans_le (pseudoRadius_gridCell_bounds η K m hz_nn hzc).1
    rw [← hH_R, measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono hH_Rfin (measure_mono_ae hae)
  have hH_lip : ((L : ℝ) * (1 + (d : ℝ)) * (η / 2)) * (expMeasurePush H).real G < ε / 8 := by
    calc ((L : ℝ) * (1 + (d : ℝ)) * (η / 2)) * (expMeasurePush H).real G
        ≤ ((L : ℝ) * (1 + (d : ℝ)) * (η / 2)) * ((d : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (hH_G_le.trans (by linarith)) (by positivity)
      _ < ε / 8 := hη_lip
  have hH_err : |∫ z in {z : Fin d → ℝ | 1 < pseudoRadius z}, f (pseudoAngle z)
        ∂expMeasurePush H - ∑ m ∈ Min, f (pseudoAngle (w_m m)) *
        (expMeasurePush H).real (gridCell η K m)| < 3 * ε / 8 := by
    have hb := abs_setIntegral_sub_sum_gridCell_le (expMeasurePush H)
      (ae_nonneg_expMeasurePush H) hH_Rfin hη_pos K Min hMin_pos
      hL.continuous.measurable hM hL
    linarith
  have hG_lim := scaledTail_gridUnion_tendsto H μ h3 hη_pos K Min
    fun m hm ↦ (Finset.mem_filter.mp hm).2.1
  have hsum_f_lim : Tendsto (fun u ↦ ∑ m ∈ Min, f (pseudoAngle (w_m m)) *
        (scaledTail μ u).real (gridCell η K m)) atTop
      (𝓝 (∑ m ∈ Min, f (pseudoAngle (w_m m)) * (expMeasurePush H).real (gridCell η K m))) :=
    tendsto_finsetSum Min fun m hm ↦
      (scaledTail_gridCell_tendsto H μ h3 hη_pos K m (hMin_pos m hm).1).const_mul _
  have hR_lim :
      Tendsto (fun u ↦ (scaledTail μ u).real {z : Fin d → ℝ | 1 < pseudoRadius z}) atTop
        (𝓝 (d : ℝ)) := by
    refine hrad.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
    dsimp only
    rw [scaledTail_real μ hu (measurableSet_lt measurable_const measurable_pseudoRadius)]
    congr 2; ext z
    simp only [Set.mem_ofPred_eq, pseudoRadius_smul]
    rw [inv_mul_eq_div, lt_div_iff₀' hu, mul_one]
  have hdiff_lim :
      Tendsto (fun u ↦ M * ((scaledTail μ u).real {z : Fin d → ℝ | 1 < pseudoRadius z} -
        (scaledTail μ u).real G)) atTop
      (𝓝 (M * ((expMeasurePush H).real {z : Fin d → ℝ | 1 < pseudoRadius z} -
        (expMeasurePush H).real G))) := by
    rw [hH_R]
    exact (hR_lim.sub hG_lim).const_mul M
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hG_lim.eventually (Iio_mem_nhds (by linarith : (expMeasurePush H).real G < (d : ℝ) + 1)),
    hdiff_lim.eventually (Iio_mem_nhds hH_diff_lt),
    (Metric.tendsto_nhds.mp hsum_f_lim) (ε / 4) (by positivity)]
    with u hu hGu hdiff_u hsum_u
  have hν_err : |∫ z in {z : Fin d → ℝ | 1 < pseudoRadius z}, f (pseudoAngle z) ∂(scaledTail μ u) -
      ∑ m ∈ Min, f (pseudoAngle (w_m m)) * (scaledTail μ u).real (gridCell η K m)| <
      3 * ε / 8 := by
    have hb := abs_setIntegral_sub_sum_gridCell_le (scaledTail μ u)
      (scaledTail_ae_nonneg μ hnn hu) (scaledTail_ne_top μ u _) hη_pos K Min hMin_pos
      hL.continuous.measurable hM hL
    have hlip_u : ((L : ℝ) * (1 + (d : ℝ)) * (η / 2)) * (scaledTail μ u).real G < ε / 8 :=
      (mul_le_mul_of_nonneg_left hGu.le (by positivity)).trans_lt hη_lip
    linarith
  rw [Real.dist_eq] at hsum_u ⊢
  have htri1 := abs_sub_le
    (∫ z in {z : Fin d → ℝ | 1 < pseudoRadius z}, f (pseudoAngle z) ∂(scaledTail μ u))
    (∑ m ∈ Min, f (pseudoAngle (w_m m)) * (scaledTail μ u).real (gridCell η K m))
    (∫ z in {z : Fin d → ℝ | 1 < pseudoRadius z}, f (pseudoAngle z) ∂expMeasurePush H)
  have htri2 := abs_sub_le
    (∑ m ∈ Min, f (pseudoAngle (w_m m)) * (scaledTail μ u).real (gridCell η K m))
    (∑ m ∈ Min, f (pseudoAngle (w_m m)) * (expMeasurePush H).real (gridCell η K m))
    (∫ z in {z : Fin d → ℝ | 1 < pseudoRadius z}, f (pseudoAngle z) ∂expMeasurePush H)
  rw [abs_sub_comm] at hH_err
  linarith

/-- Under coordinatewise nonnegativity in `[NeZero d]`, multivariate regular variation against
`exponentMeasure H` implies weak convergence `condPseudoAngleLaw μ u → H`. -/
theorem tendsto_condPseudoAngleLaw_of_regVar {d : ℕ} [NeZero d] (H : AngularMeasure d)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hnn : ∀ᵐ z ∂μ, ∀ i : Fin d, 0 ≤ z i)
    (h3 : ∀ x : Fin d → ℝ, (∀ i : Fin d, 0 < x i) →
      Tendsto (fun u : ℝ ↦ u * μ.real {z : Fin d → ℝ | ∃ i, u * x i < z i})
        atTop (𝓝 (exponentMeasure H x))) :
    Tendsto (condPseudoAngleLaw μ) atTop (𝓝 H.toProbabilityMeasure) := by
  have hd : 0 < d := NeZero.pos d
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hrad := tendsto_pseudoRadius_of_regVar H μ hnn h3
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  intro f ⟨C, hC⟩ ⟨L, hL⟩
  have hC_nn : 0 ≤ C := dist_nonneg.trans (hC 0 0)
  let M : ℝ := |f 0| + C + 1
  have hM_pos : 0 < M := by positivity
  have hM (w : Fin d → ℝ) : |f w| ≤ M := by
    have hd0 : |f w - f 0| ≤ C := by simpa only [Real.dist_eq] using hC w 0
    have htri := abs_sub_le (f w) (f 0) 0
    simp only [sub_zero] at htri
    linarith
  have hint_lim := tendsto_setIntegral_scaledTail_of_regVar H μ hnn h3 hrad hM_pos hM hL
  have hratio : Tendsto (fun u : ℝ ↦ (u * μ.real {z | u < pseudoRadius z})⁻¹ *
        ∫ z in {z : Fin d → ℝ | 1 < pseudoRadius z}, f (pseudoAngle z) ∂(scaledTail μ u))
      atTop (𝓝 ((d : ℝ)⁻¹ * ((d : ℝ) * ∫ w, f w ∂H.measure))) :=
    (hrad.inv₀ hdR.ne').mul hint_lim
  rw [← mul_assoc, inv_mul_cancel₀ hdR.ne', one_mul] at hratio
  refine hratio.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hrad.eventually (Ioi_mem_nhds (by linarith : (d : ℝ) / 2 < (d : ℝ)))] with u hu hpos_u
  have hpos_real : 0 < μ.real {z : Fin d → ℝ | u < pseudoRadius z} := by
    by_contra hle
    have h0 : μ.real {z : Fin d → ℝ | u < pseudoRadius z} = 0 :=
      le_antisymm (not_lt.mp hle) measureReal_nonneg
    rw [h0, mul_zero] at hpos_u
    linarith
  have hpos_meas : 0 < μ {z : Fin d → ℝ | u < pseudoRadius z} := by
    by_contra hle
    have h0 : μ {z : Fin d → ℝ | u < pseudoRadius z} = 0 := le_antisymm (not_lt.mp hle) bot_le
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos_real
    exact lt_irrefl 0 hpos_real
  have hcoe : ((condPseudoAngleLaw μ u : ProbabilityMeasure (Fin d → ℝ)) : Measure (Fin d → ℝ)) =
      (μ[|{z | u < pseudoRadius z}]).map pseudoAngle := coe_condPseudoAngleLaw_of_pos μ hpos_meas
  rw [hcoe, integral_map measurable_pseudoAngle.aemeasurable
    hL.continuous.measurable.aestronglyMeasurable]
  have hs_meas : MeasurableSet {z : Fin d → ℝ | u < pseudoRadius z} :=
    measurableSet_lt measurable_const measurable_pseudoRadius
  have hcond_int : ∫ z, f (pseudoAngle z) ∂(μ[|{z | u < pseudoRadius z}]) =
      (μ.real {z | u < pseudoRadius z})⁻¹ *
        ∫ z in {z | u < pseudoRadius z}, f (pseudoAngle z) ∂μ := by
    rw [cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, measureReal_def]
  have hν_int : ∫ z in {z : Fin d → ℝ | 1 < pseudoRadius z}, f (pseudoAngle z) ∂(scaledTail μ u) =
      u * ∫ z in {z | u < pseudoRadius z}, f (pseudoAngle z) ∂μ := by
    have hm_1 : MeasurableSet {z : Fin d → ℝ | 1 < pseudoRadius z} :=
      measurableSet_lt measurable_const measurable_pseudoRadius
    have hm_smul : Measurable (fun z : Fin d → ℝ ↦ u⁻¹ • z) := measurable_const_smul u⁻¹
    have hf_comp : Measurable (fun z : Fin d → ℝ ↦ f (pseudoAngle z)) :=
      hL.continuous.measurable.comp measurable_pseudoAngle
    rw [scaledTail, Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal hu.le, ← integral_indicator hm_1,
      integral_map hm_smul.aemeasurable (hf_comp.indicator hm_1).aestronglyMeasurable]
    congr 1
    rw [← integral_indicator hs_meas]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hmem : (1 < pseudoRadius (u⁻¹ • z)) ↔ (u < pseudoRadius z) := by
      rw [pseudoRadius_smul, inv_mul_eq_div, lt_div_iff₀' hu, mul_one]
    dsimp only
    by_cases hz : u < pseudoRadius z
    · rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz,
        pseudoAngle_smul (inv_pos.mpr hu).ne']
    · rw [Set.indicator_of_notMem (mt hmem.mp hz), Set.indicator_of_notMem hz]
  rw [hcond_int, hν_int, mul_inv]
  field_simp [hu.ne']

end ScaledTailHelpers

end ProbabilityTheory

end
