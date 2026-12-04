module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Basic

import TauCeti.MeasureTheory.OptimalTransport.Duality.CyclicalMonotonicity
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Existence
import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Finite.Duality

/-!
# Diagonal-Avoiding Couplings and Multi-Marginal Optimal Transport

This module proves diagonal-avoidance existence theorems for couplings and multi-marginal couplings
of a probability measure `ρ` whose open balls of radius `α` carry mass at most `1 / N`:

1. **Direct two-marginal diagonal avoidance**: on a Polish metric space, if every open ball of
   radius `α` has `ρ`-measure at most `1 / 2`, then there exists a coupling `π` of `ρ` with itself
   assigning measure `0` to `{(x, y) | dist x y < α}`. The proof minimizes the lower semicontinuous
   indicator cost `1_{dist < α}` via `TauCeti.exists_isOptimalCoupling` and rules out positive
   diagonal mass via `TauCeti.IsOptimalCoupling.exists_isCyclicallyMonotone_of_lowerSemicontinuous`.
2. **Finite symmetric-relation multi-marginal avoidance**: for a probability mass function `p` on a
   finite type `ι`, an integer `N ≥ 2`, and a symmetric relation `R` whose neighborhoods all have
   `p`-mass at most `1 / N`, finite multi-marginal Kantorovich duality
   (`TauCeti.exists_cost_eq_finiteMultiDualValue`) together with a greedy potential-averaging bound
   produces an `N`-marginal coupling avoiding `R` on all distinct pairs of coordinates.
3. **General `N`-marginal diagonal avoidance on Polish metric spaces**: combining finite cell
   discretization, lifting of finite multi-couplings, lower semicontinuous minimization
   (`TauCeti.exists_isMultiCoupling_isMinOn_lintegral`), and weak compactness
   (`TauCeti.isCompact_setOfPred_isMultiCoupling`) yields an `N`-marginal coupling of `ρ` assigning
   measure `0` to `{x | ∃ i ≠ j, dist (x i) (x j) < α}` whenever every open `α`-ball has `ρ`-mass
   at most `1 / N`.
4. **Non-vacuity and sharpness witnesses**: concrete probability measures on `ℝ` witnessing both
   the existence conclusions and the sharpness of the `1 / N` ball-mass threshold.

## Main declarations

- `MeasureTheory.exists_isCoupling_measure_dist_lt_zero`,
  `MeasureTheory.exists_isCoupling_measure_dist_lt_zero_of_closedBall`.
- `MeasureTheory.exists_finiteMultiCoupling_avoid_symm_rel`.
- `MeasureTheory.exists_isMultiCoupling_measure_dist_lt_zero`,
  `MeasureTheory.exists_isMultiCoupling_measure_dist_lt_zero_of_closedBall`.
- `MeasureTheory.exists_isCoupling_measure_dist_lt_zero_real_witness`,
  `MeasureTheory.not_exists_isCoupling_measure_dist_lt_zero_dirac`,
  `MeasureTheory.exists_isMultiCoupling_measure_dist_lt_zero_real_witness`,
  `MeasureTheory.not_exists_isMultiCoupling_measure_dist_lt_zero_dirac`.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Direct two-marginal diagonal avoidance -/

section TwoMarginal

variable {X : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **Two-marginal diagonal avoidance on a Polish metric space.** If every open ball of radius `α`
has `ρ`-measure at most `1 / 2`, then there exists a self-coupling `π` of `ρ` giving measure `0` to
`{p : X × X | dist p.1 p.2 < α}`. -/
theorem exists_isCoupling_measure_dist_lt_zero (ρ : Measure X) [IsProbabilityMeasure ρ] (α : ℝ)
    (hρ : ∀ x : X, ρ (Metric.ball x α) ≤ (1 / 2 : ℝ≥0∞)) :
    ∃ π : Measure (X × X),
      TauCeti.IsCoupling π ρ ρ ∧ π {p : X × X | dist p.1 p.2 < α} = 0 := by
  let U : Set (X × X) := {p | dist p.1 p.2 < α}
  by_cases hα : α ≤ 0
  · refine ⟨ρ.prod ρ, ⟨Measure.fst_prod, Measure.snd_prod⟩, ?_⟩
    have hU : U = ∅ := by
      ext p; simp only [U, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact hα.trans dist_nonneg
    change (ρ.prod ρ) U = 0; rw [hU, measure_empty]
  have hU_open : IsOpen U := isOpen_lt continuous_dist continuous_const
  let c : X × X → ℝ≥0∞ := U.indicator 1
  have hc : LowerSemicontinuous c := hU_open.lowerSemicontinuous_indicator zero_le_one
  obtain ⟨π, hπ⟩ := TauCeti.exists_isOptimalCoupling ρ ρ hc
  have : IsProbabilityMeasure π := hπ.toIsCoupling.isProbabilityMeasure
  have hfin : TauCeti.transportCost c ρ ρ ≠ ∞ := by
    have hle : TauCeti.transportCost c ρ ρ ≤ 1 := calc
      TauCeti.transportCost c ρ ρ ≤ ∫⁻ z, c z ∂(ρ.prod ρ) :=
        TauCeti.transportCost_le_lintegral ⟨Measure.fst_prod, Measure.snd_prod⟩ c
      _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂(ρ.prod ρ) :=
        lintegral_mono fun z ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) z
      _ = 1 := by simp
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  obtain ⟨S, -, hS, hS_compl⟩ := hπ.exists_isCyclicallyMonotone_of_lowerSemicontinuous hc hfin
  refine ⟨π, hπ.toIsCoupling, ?_⟩
  by_contra hπU
  have hbad_zero : π (Sᶜ ∪ π.supportᶜ) = 0 :=
    nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by simp [hS_compl]))
  have hgood_pos : 0 < π (S ∩ π.support ∩ U) := by
    have hsub : U ⊆ (S ∩ π.support ∩ U) ∪ (Sᶜ ∪ π.supportᶜ) := fun p hp ↦ by
      by_cases h1 : p ∈ S
      · by_cases h2 : p ∈ π.support
        · exact Or.inl ⟨⟨h1, h2⟩, hp⟩
        · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl h1)
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hπU) <| calc
      π U ≤ π ((S ∩ π.support ∩ U) ∪ (Sᶜ ∪ π.supportᶜ)) := measure_mono hsub
      _ ≤ π (S ∩ π.support ∩ U) + π (Sᶜ ∪ π.supportᶜ) := measure_union_le _ _
      _ = π (S ∩ π.support ∩ U) := by simp [hbad_zero]
  obtain ⟨⟨x, y⟩, ⟨hxyS, hxySupp⟩, hxyU⟩ := nonempty_of_measure_ne_zero hgood_pos.ne'
  let A : Set (X × X) := Metric.ball y α ×ˢ Set.univ
  let B : Set (X × X) := Set.univ ×ˢ Metric.ball x α
  have hA_meas : MeasurableSet A := Metric.isOpen_ball.measurableSet.prod MeasurableSet.univ
  have hB_meas : MeasurableSet B := MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet
  have hAB_pos : 0 < π (A ∩ B) := by
    have hAB_eq : A ∩ B = Metric.ball y α ×ˢ Metric.ball x α := by ext ⟨u, v⟩; simp [A, B]
    rw [hAB_eq]
    have hmem : (x, y) ∈ Metric.ball y α ×ˢ Metric.ball x α :=
      ⟨Metric.mem_ball.mpr hxyU, Metric.mem_ball.mpr (by rw [dist_comm]; exact hxyU)⟩
    exact (Measure.mem_support_iff_forall (x, y)).1 hxySupp _
      ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hmem)
  have hπA : π A = ρ (Metric.ball y α) := by
    have hpre : A = Prod.fst ⁻¹' Metric.ball y α := by ext ⟨u, v⟩; simp [A]
    rw [hpre, ← Measure.map_apply measurable_fst Metric.isOpen_ball.measurableSet,
      ← Measure.fst, hπ.toIsCoupling.fst_eq]
  have hπB : π B = ρ (Metric.ball x α) := by
    have hpre : B = Prod.snd ⁻¹' Metric.ball x α := by ext ⟨u, v⟩; simp [B]
    rw [hpre, ← Measure.map_apply measurable_snd Metric.isOpen_ball.measurableSet,
      ← Measure.snd, hπ.toIsCoupling.snd_eq]
  have hsum : π (A ∪ B) + π (A ∩ B) ≤ 1 := by
    rw [measure_union_add_inter A hB_meas, hπA, hπB]
    exact (add_le_add (hρ y) (hρ x)).trans_eq (ENNReal.add_halves 1)
  have hlt1 : π (A ∪ B) < 1 := by
    by_contra hge
    have hgt : 1 < π (A ∪ B) + π (A ∩ B) := by
      simpa only [add_zero] using
        ENNReal.add_lt_add_of_le_of_lt ENNReal.one_ne_top (not_lt.mp hge) hAB_pos
    exact hgt.not_ge hsum
  have hcompl_pos : 0 < π (A ∪ B)ᶜ := by
    rw [measure_compl (hA_meas.union hB_meas) (measure_ne_top π _), measure_univ]
    exact tsub_pos_of_lt hlt1
  have hS_inter_pos : 0 < π (S ∩ (A ∪ B)ᶜ) := lt_of_lt_of_le hcompl_pos <| calc
    π (A ∪ B)ᶜ ≤ π ((S ∩ (A ∪ B)ᶜ) ∪ Sᶜ) := measure_mono fun p hp ↦ by
          by_cases hpS : p ∈ S
          · exact Or.inl ⟨hpS, hp⟩
          · exact Or.inr hpS
    _ ≤ π (S ∩ (A ∪ B)ᶜ) + π Sᶜ := measure_union_le _ _
    _ = π (S ∩ (A ∪ B)ᶜ) := by simp [hS_compl]
  obtain ⟨⟨x', y'⟩, hx'y'S, hx'y'C⟩ := nonempty_of_measure_ne_zero hS_inter_pos.ne'
  have hxy'_not : (x, y') ∉ U := fun h ↦
    hx'y'C (Or.inr ⟨mem_univ x', Metric.mem_ball.mpr (by rw [dist_comm]; exact h)⟩)
  have hx'y_not : (x', y) ∉ U := fun h ↦ hx'y'C (Or.inl ⟨Metric.mem_ball.mpr h, mem_univ y'⟩)
  have hswap := hS.add_le_add_swap hxyS hx'y'S
  simp only [c, Set.indicator_of_mem hxyU, Set.indicator_of_notMem hxy'_not,
    Set.indicator_of_notMem hx'y_not, Pi.one_apply, add_zero] at hswap
  exact absurd (le_trans le_self_add hswap) (by norm_num)

/-- **Two-marginal diagonal avoidance from a closed-ball bound.** If every closed ball of radius
`α` has `ρ`-measure at most `1 / 2`, then there exists a self-coupling `π` of `ρ` giving measure
`0` to `{p : X × X | dist p.1 p.2 < α}`. -/
theorem exists_isCoupling_measure_dist_lt_zero_of_closedBall (ρ : Measure X)
    [IsProbabilityMeasure ρ] (α : ℝ)
    (hρ : ∀ x : X, ρ (Metric.closedBall x α) ≤ (1 / 2 : ℝ≥0∞)) :
    ∃ π : Measure (X × X),
      TauCeti.IsCoupling π ρ ρ ∧ π {p : X × X | dist p.1 p.2 < α} = 0 :=
  exists_isCoupling_measure_dist_lt_zero ρ α fun x ↦
    (measure_mono Metric.ball_subset_closedBall).trans (hρ x)

end TwoMarginal

/-! ### 2. Finite symmetric-relation multi-marginal avoidance -/

section FiniteMultiMarginal

/-- If weights `w : Fin N → ℝ` sum to `1` and satisfy `w k ≤ 1 / N` for all `k < N - 1`, and `v`
attains its minimum at `N - 1`, then the `w`-weighted average of `v` is at most its uniform
average. -/
private theorem sum_mul_le_inv_mul_sum {N : ℕ} (hN : 2 ≤ N) {w v : Fin N → ℝ}
    (hw_sum : ∑ k : Fin N, w k = 1) (hw_le : ∀ k : Fin N, k.val < N - 1 → w k ≤ 1 / (N : ℝ))
    (hv_ge : ∀ k : Fin N, v ⟨N - 1, by omega⟩ ≤ v k) :
    ∑ k : Fin N, w k * v k ≤ (1 / (N : ℝ)) * ∑ k : Fin N, v k := by
  have hNne : (N : ℝ) ≠ 0 := by positivity
  let last : Fin N := ⟨N - 1, by omega⟩
  have hlast_val : last.val = N - 1 := rfl
  rw [← sub_nonneg, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hshift : ∑ k : Fin N, (1 / (N : ℝ) - w k) * v last = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hw_sum, mul_one_div_cancel hNne, sub_self, zero_mul]
  have heq : ∑ k : Fin N, (1 / (N : ℝ) * v k - w k * v k) =
      ∑ k : Fin N, (1 / (N : ℝ) - w k) * (v k - v last) := by
    rw [← sub_zero (∑ k : Fin N, (1 / (N : ℝ) * v k - w k * v k)), ← hshift,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  by_cases hk : k.val < N - 1
  · exact mul_nonneg (sub_nonneg.mpr (hw_le k hk)) (sub_nonneg.mpr (hv_ge k))
  · have hklast : k = last := Fin.ext (by omega)
    simp [hklast]

/-- Greedy dual upper bound: if `u : ι → ℝ` satisfies `∑ i, u (f i) ≤ 0` on every `R`-independent
`N`-tuple `f : Fin N → ι` and every `R`-neighborhood has `p`-mass at most `1 / N`, then the
`p`-expectation of `u` is nonpositive. -/
private theorem sum_toReal_mul_le_zero_of_symm_rel {ι : Type*} [Fintype ι] {N : ℕ} (hN : 2 ≤ N)
    (p : PMF ι) {R : ι → ι → Prop} [DecidableRel R] (hR : ∀ a b, R a b → R b a)
    (hp : ∀ a : ι, (∑ b with R a b, p b) ≤ (1 : ℝ≥0∞) / N) {u : ι → ℝ}
    (hu : ∀ f : Fin N → ι, (∀ i j : Fin N, i ≠ j → ¬ R (f i) (f j)) → ∑ i : Fin N, u (f i) ≤ 0) :
    ∑ a : ι, (p a).toReal * u a ≤ 0 := by
  classical
  have hNpos : (0 : ℝ) < N := by positivity
  have hι : Nonempty ι := ⟨p.support_nonempty.some⟩
  have hp_real : ∀ a : ι, ∑ b with R a b, (p b).toReal ≤ 1 / (N : ℝ) := fun a ↦ by
    have hto := ENNReal.toReal_mono (ENNReal.div_ne_top ENNReal.one_ne_top (by positivity)) (hp a)
    rwa [ENNReal.toReal_sum (fun b _ ↦ p.apply_ne_top b), ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_natCast] at hto
  let pick : Finset ι → ι := fun S ↦
    if hS : S.Nonempty then Classical.choose (Finset.exists_max_image S u hS)
    else Classical.choice hι
  have pick_mem : ∀ {S : Finset ι}, S.Nonempty → pick S ∈ S := fun {S} hS ↦ by
    simp only [pick, hS, ↓reduceDIte]
    exact (Classical.choose_spec (Finset.exists_max_image S u hS)).1
  have le_u_pick : ∀ {S : Finset ι}, S.Nonempty → ∀ {b : ι}, b ∈ S → u b ≤ u (pick S) :=
    fun {S} hS {b} hb ↦ by
      simp only [pick, hS, ↓reduceDIte]
      exact (Classical.choose_spec (Finset.exists_max_image S u hS)).2 b hb
  let U : ℕ → Finset ι := Nat.rec Finset.univ fun _ S ↦ S \ Finset.univ.filter (R (pick S))
  have hU_succ : ∀ k, U (k + 1) = U k \ Finset.univ.filter (R (pick (U k))) := fun _ ↦ rfl
  have hU_anti : Antitone U := antitone_nat_of_succ_le fun k ↦ by
    rw [hU_succ]; exact Finset.sdiff_subset
  have hU_mass : ∀ k : ℕ, 1 - (k : ℝ) / N ≤ ∑ b ∈ U k, (p b).toReal := fun k ↦ by
    induction k with
    | zero => simp [U, PMF.sum_toReal_eq_one]
    | succ k ih =>
      have hsplit : U k = U (k + 1) ∪ (U k ∩ Finset.univ.filter (R (pick (U k)))) := by
        rw [hU_succ]; ext b; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
      have hdisj : Disjoint (U (k + 1)) (U k ∩ Finset.univ.filter (R (pick (U k)))) := by
        rw [hU_succ, Finset.disjoint_left]
        exact fun b hb1 hb2 ↦ (Finset.mem_sdiff.mp hb1).2 (Finset.mem_inter.mp hb2).2
      have hsum_eq : ∑ b ∈ U k, (p b).toReal = ∑ b ∈ U (k + 1), (p b).toReal +
          ∑ b ∈ U k ∩ Finset.univ.filter (R (pick (U k))), (p b).toReal := by
        conv_lhs => rw [hsplit]
        exact Finset.sum_union hdisj
      have hrem : ∑ b ∈ U k ∩ Finset.univ.filter (R (pick (U k))), (p b).toReal ≤ 1 / (N : ℝ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun _ _ _ ↦ ENNReal.toReal_nonneg)).trans (hp_real (pick (U k)))
      push_cast; rw [add_div]; linarith
  have hU_ne : ∀ k : Fin N, (U k.val).Nonempty := fun k ↦
    Finset.nonempty_iff_ne_empty.mpr fun hempty ↦ by
      have hge := hU_mass k.val; rw [hempty, Finset.sum_empty] at hge
      have hlt1 : (k.val : ℝ) / N < 1 := (div_lt_one hNpos).mpr (Nat.cast_lt.mpr k.isLt)
      linarith
  let a : Fin N → ι := fun k ↦ pick (U k.val)
  have ha_mem : ∀ k : Fin N, a k ∈ U k.val := fun k ↦ pick_mem (hU_ne k)
  let E : Fin N → Finset ι := fun k ↦
    if k.val < N - 1 then U k.val ∩ Finset.univ.filter (R (a k)) else U k.val
  have hE_sub : ∀ k : Fin N, E k ⊆ U k.val := fun k ↦ by
    dsimp only [E]; split_ifs
    · exact Finset.inter_subset_left
    · exact Finset.Subset.rfl
  have hE_disj : Pairwise (Function.onFun Disjoint E) := by
    have hlt : ∀ {i j : Fin N}, i.val < j.val → Disjoint (E i) (E j) := fun {i j} hlt ↦ by
      have hi : i.val < N - 1 := by omega
      have hEi : E i = U i.val ∩ Finset.univ.filter (R (a i)) := by simp only [E, hi, ↓reduceIte]
      have hEj : E j ⊆ U (i.val + 1) := (hE_sub j).trans (hU_anti (Nat.succ_le_of_lt hlt))
      rw [hEi, Finset.disjoint_left]
      exact fun b hb1 hb2 ↦
        (Finset.mem_sdiff.mp (hU_succ i.val ▸ hEj hb2)).2 (Finset.mem_inter.mp hb1).2
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact hlt h
    · exact (hlt h).symm
  have hE_cover : Finset.univ.biUnion E = Finset.univ := by
    ext b; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    have hstep : ∀ m ≤ N - 1, b ∈ U m ∨ ∃ j : Fin N, j.val < m ∧ b ∈ E j := fun m hm ↦ by
      induction m with
      | zero => exact Or.inl (Finset.mem_univ b)
      | succ m ih =>
        rcases ih (by omega) with hbU | ⟨j, hjlt, hjb⟩
        · have hm_lt : m < N - 1 := by omega
          by_cases hRb : R (a ⟨m, by omega⟩) b
          · refine Or.inr ⟨⟨m, by omega⟩, Nat.lt_succ_self m, ?_⟩
            simp only [E, hm_lt, ↓reduceIte]
            exact Finset.mem_inter.mpr ⟨hbU, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hRb⟩⟩
          · exact Or.inl (Finset.mem_sdiff.mpr ⟨hbU, by
              simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hRb⟩)
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hjlt, hjb⟩
    rcases hstep (N - 1) le_rfl with hbU | ⟨j, -, hjb⟩
    · exact ⟨⟨N - 1, by omega⟩, by simp only [E, lt_irrefl, ↓reduceIte]; exact hbU⟩
    · exact ⟨j, hjb⟩
  have ha_indep : ∀ i j : Fin N, i ≠ j → ¬ R (a i) (a j) := by
    have hlt : ∀ {i j : Fin N}, i.val < j.val → ¬ R (a i) (a j) := fun {i j} hlt ↦ by
      have hnot := (Finset.mem_sdiff.mp (hU_succ i.val ▸
        hU_anti (Nat.succ_le_of_lt hlt) (ha_mem j))).2
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hnot
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact hlt h
    · exact fun hRij ↦ hlt h (hR _ _ hRij)
  let w : Fin N → ℝ := fun k ↦ ∑ b ∈ E k, (p b).toReal
  have hw_sum : ∑ k : Fin N, w k = 1 := by
    dsimp only [w]
    rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ hE_disj hij), hE_cover, PMF.sum_toReal_eq_one]
  have hw_le : ∀ k : Fin N, k.val < N - 1 → w k ≤ 1 / (N : ℝ) := fun k hk ↦ by
    dsimp only [w, E]; simp only [hk, ↓reduceIte]
    exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      (fun _ _ _ ↦ ENNReal.toReal_nonneg)).trans (hp_real (a k))
  have hpart_le : ∑ b : ι, (p b).toReal * u b ≤ ∑ k : Fin N, w k * u (a k) := by
    rw [← hE_cover, Finset.sum_biUnion (fun i _ j _ hij ↦ hE_disj hij)]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    calc ∑ b ∈ E k, (p b).toReal * u b
        ≤ ∑ b ∈ E k, (p b).toReal * u (a k) :=
          Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left
            (le_u_pick (hU_ne k) (hE_sub k hb)) ENNReal.toReal_nonneg
      _ = w k * u (a k) := by rw [← Finset.sum_mul]
  have havg_ge := sum_mul_le_inv_mul_sum (v := fun k ↦ u (a k)) hN hw_sum hw_le fun k ↦
    le_u_pick (hU_ne k) (hU_anti (Nat.le_pred_of_lt k.isLt) (ha_mem ⟨N - 1, by omega⟩))
  exact hpart_le.trans (havg_ge.trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hu a ha_indep)))

/-- Finite symmetric-relation multi-marginal avoidance in `TauCeti.FiniteMultiCoupling` form. -/
private theorem exists_finiteMultiCoupling_pmf_avoid_symm_rel {ι : Type*} [Fintype ι] {N : ℕ}
    (hN : 2 ≤ N) (p : PMF ι) {R : ι → ι → Prop} [DecidableRel R] (hR : ∀ a b, R a b → R b a)
    (hp : ∀ a : ι, (∑ b with R a b, p b) ≤ (1 : ℝ≥0∞) / N) :
    ∃ π : TauCeti.FiniteMultiCoupling (fun _ : Fin N ↦ p),
      ∀ f : Fin N → ι, (∃ i j : Fin N, i ≠ j ∧ R (f i) (f j)) → π.1 f = 0 := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : Nonempty (Fin N) := ⟨0⟩
  have hNpos : (0 : ℝ) < N := by positivity
  let c : (Fin N → ι) → ℝ := fun f ↦ if ∃ i j : Fin N, i ≠ j ∧ R (f i) (f j) then 1 else 0
  obtain ⟨π, φ, -, hφ, heq⟩ :=
    TauCeti.exists_cost_eq_finiteMultiDualValue c (fun _ : Fin N ↦ p)
  let u : ι → ℝ := fun a ↦ (∑ i : Fin N, φ i a) / N
  have hdual_eq : TauCeti.finiteMultiDualValue (fun _ : Fin N ↦ p) φ =
      (N : ℝ) * ∑ a : ι, (p a).toReal * u a := by
    rw [TauCeti.finiteMultiDualValue_def, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.mul_sum]; dsimp only [u]; field_simp [hNpos.ne']
  have hu_le : ∀ f : Fin N → ι,
      (∀ i j : Fin N, i ≠ j → ¬ R (f i) (f j)) → ∑ i : Fin N, u (f i) ≤ 0 := fun f hf ↦ by
    have hshift : ∀ k : Fin N, ∑ i : Fin N, φ i (f (i + k)) ≤ 0 := fun k ↦ by
      have hcf : c (fun i ↦ f (i + k)) = 0 := by
        simp only [c, ite_eq_right_iff, one_ne_zero, imp_false, not_exists, not_and]
        exact fun i j hij ↦ hf (i + k) (j + k) (fun h ↦ hij (add_right_cancel h))
      exact (hφ.sum_le (fun i ↦ f (i + k))).trans_eq hcf
    have hsum_le : ∑ k : Fin N, ∑ i : Fin N, φ i (f (i + k)) ≤ 0 :=
      (Finset.sum_le_sum fun k _ ↦ hshift k).trans_eq Finset.sum_const_zero
    have hreidx : ∑ k : Fin N, ∑ i : Fin N, φ i (f (i + k)) =
        (N : ℝ) * ∑ j : Fin N, u (f j) := by
      rw [Finset.sum_comm]
      have hinner : ∀ i : Fin N, ∑ k : Fin N, φ i (f (i + k)) = ∑ j : Fin N, φ i (f j) := fun i ↦
        Equiv.sum_comp (Equiv.addLeft i) (fun j ↦ φ i (f j))
      simp_rw [hinner]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [u]; field_simp [hNpos.ne']
    rw [hreidx] at hsum_le
    exact nonpos_of_mul_nonpos_right hsum_le hNpos
  have hsum_le : ∑ f : Fin N → ι, c f * (π.1 f).toReal ≤ 0 := by
    have hdef := @TauCeti.FiniteMultiCoupling.cost_def (Fin N) (fun _ ↦ ι) (fun _ ↦ p)
      (@Pi.instFintype (Fin N) (fun _ ↦ ι) (Classical.decEq (Fin N)) _ _) c π
    have hcost_eq : ∑ f : Fin N → ι, c f * (π.1 f).toReal =
        TauCeti.finiteMultiDualValue (fun _ : Fin N ↦ p) φ :=
      (Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl).trans (hdef.symm.trans heq)
    rw [hcost_eq, hdual_eq]
    exact mul_nonpos_of_nonneg_of_nonpos hNpos.le
      (sum_toReal_mul_le_zero_of_symm_rel hN p hR hp hu_le)
  have hc_nonneg : ∀ f : Fin N → ι, 0 ≤ c f := fun f ↦ by dsimp only [c]; split_ifs <;> norm_num
  have hcost_zero : ∑ f : Fin N → ι, c f * (π.1 f).toReal = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun f _ ↦ mul_nonneg (hc_nonneg f) ENNReal.toReal_nonneg)
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun f _ ↦
    mul_nonneg (hc_nonneg f) ENNReal.toReal_nonneg).mp hcost_zero
  refine ⟨π, fun f hf ↦ ?_⟩
  have hm : (π.1 f).toReal = 0 := by
    simpa only [c, hf, ↓reduceIte, one_mul] using hterm_zero f (Finset.mem_univ f)
  rcases (ENNReal.toReal_eq_zero_iff (π.1 f)).mp hm with hzero | htop
  · exact hzero
  · exact (π.1.apply_ne_top f htop).elim

/-- **Finite symmetric-relation multi-marginal avoidance.** Given a finite measurable space `ι`
with measurable singletons, `N ≥ 2`, a `PMF ι` `p`, and a symmetric relation `R` such that every
`R`-neighborhood has `p`-mass at most `1 / N`, there exists an `N`-marginal coupling of
`p.toMeasure` giving measure `0` to `{f : Fin N → ι | ∃ i j : Fin N, i ≠ j ∧ R (f i) (f j)}`. -/
theorem exists_finiteMultiCoupling_avoid_symm_rel {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {N : ℕ} (hN : 2 ≤ N) (p : PMF ι) {R : ι → ι → Prop}
    [DecidableRel R] (hR : ∀ a b, R a b → R b a)
    (hp : ∀ a : ι, (∑ b with R a b, p b) ≤ (1 : ℝ≥0∞) / N) :
    ∃ π : Measure (Fin N → ι),
      TauCeti.Measure.IsMultiCoupling π (fun _ ↦ p.toMeasure) ∧
      π {f : Fin N → ι | ∃ i j : Fin N, i ≠ j ∧ R (f i) (f j)} = 0 := by
  obtain ⟨π, hπ⟩ := exists_finiteMultiCoupling_pmf_avoid_symm_rel hN p hR hp
  refine ⟨π.1.toMeasure, π.isMultiCoupling_toMeasure, ?_⟩
  rw [PMF.toMeasure_apply_fintype]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  by_cases hf : ∃ i j : Fin N, i ≠ j ∧ R (f i) (f j)
  · simp [Set.indicator, hf, hπ f hf]
  · simp [Set.indicator, hf]

end FiniteMultiMarginal

/-! ### 3. General `N`-marginal diagonal avoidance on Polish spaces -/

section CellHelpers

private def diagNeighborhood {X : Type*} [MetricSpace X] (N : ℕ) (γ : ℝ) : Set (Fin N → X) :=
  {x | ∃ i j : Fin N, i ≠ j ∧ dist (x i) (x j) < γ}

private theorem isOpen_diagNeighborhood {X : Type*} [MetricSpace X] (N : ℕ) (γ : ℝ) :
    IsOpen (diagNeighborhood (X := X) N γ) := by
  have heq : diagNeighborhood (X := X) N γ =
      ⋃ (i : Fin N) (j : Fin N) (_ : i ≠ j), {x : Fin N → X | dist (x i) (x j) < γ} := by
    ext x; simp [diagNeighborhood]
  rw [heq]
  exact isOpen_iUnion fun i ↦ isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦
    isOpen_lt ((continuous_apply i).dist (continuous_apply j)) continuous_const

private def cellCond {X : Type*} [MeasurableSpace X] (ρ : Measure X) (A : Set X) : Measure X :=
  if ρ A = 0 then ρ else (ρ A)⁻¹ • ρ.restrict A

private theorem isProbabilityMeasure_cellCond {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    [IsProbabilityMeasure ρ] (A : Set X) : IsProbabilityMeasure (cellCond ρ A) := by
  dsimp only [cellCond]; split_ifs with h0
  · infer_instance
  · exact ⟨by simp only [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
              exact ENNReal.inv_mul_cancel h0 (measure_ne_top ρ _)⟩

private theorem smul_cellCond {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    [IsProbabilityMeasure ρ] (A : Set X) : ρ A • cellCond ρ A = ρ.restrict A := by
  dsimp only [cellCond]; split_ifs with h0
  · rw [h0, zero_smul, (Measure.restrict_eq_zero.mpr h0).symm]
  · rw [smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top ρ _), one_smul]

private theorem cellCond_compl_eq_zero {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    {A : Set X} (hA : MeasurableSet A) (h0 : ρ A ≠ 0) : cellCond ρ A Aᶜ = 0 := by
  simp only [cellCond, h0, ↓reduceIte, smul_apply, smul_eq_mul,
    Measure.restrict_apply hA.compl, compl_inter_self, measure_empty, mul_zero]

private theorem finiteMultiCoupling_sum_filter_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {N : ℕ} {p : PMF κ} (q : TauCeti.FiniteMultiCoupling (fun _ : Fin N ↦ p))
    (i : Fin N) (a : κ) : (∑ f : Fin N → κ with f i = a, q.1 f) = p a := by
  have h := congrArg (fun ν : PMF κ ↦ ν a) (q.map_eval i)
  rw [PMF.map_apply, tsum_fintype] at h
  rw [Finset.sum_filter, ← h]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases hfa : f i = a
  · simp [hfa]
  · simp [hfa, Ne.symm hfa]

/-- Lifting a finite multi-coupling of cell masses along a measurable finite partition of `X`
yields an exact multi-coupling of `ρ`. -/
private theorem isMultiCoupling_liftCell {X κ : Type*} [MeasurableSpace X] [Finite κ]
    (ρ : Measure X) [IsProbabilityMeasure ρ] {N : ℕ} {A : κ → Set X}
    (hA_meas : ∀ a, MeasurableSet (A a)) (hA_disj : Pairwise (Function.onFun Disjoint A))
    (hA_cover : (⋃ a, A a) = Set.univ) {p : PMF κ} (hp : ∀ a, p a = ρ (A a))
    (q : TauCeti.FiniteMultiCoupling (fun _ : Fin N ↦ p)) :
    TauCeti.Measure.IsMultiCoupling
      (Measure.sum fun f : Fin N → κ ↦ q.1 f • Measure.pi fun i ↦ cellCond ρ (A (f i)))
      (fun _ ↦ ρ) := by
  classical
  have := Fintype.ofFinite κ
  refine ⟨fun i ↦ ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs, Measure.sum_apply_of_countable, tsum_fintype]
  have heval : ∑ f : Fin N → κ, (q.1 f • Measure.pi fun j ↦ cellCond ρ (A (f j)))
      (Function.eval i ⁻¹' s) = ∑ f : Fin N → κ, q.1 f * cellCond ρ (A (f i)) s := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have : ∀ j, IsProbabilityMeasure (cellCond ρ (A (f j))) := fun j ↦
      isProbabilityMeasure_cellCond ρ _
    rw [smul_apply, smul_eq_mul, ← Measure.map_apply (measurable_pi_apply i) hs,
      (measurePreserving_eval (fun j ↦ cellCond ρ (A (f j))) i).map_eq]
  rw [heval, ← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin N → κ ↦ f i) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  have hgroup : ∑ a : κ, ∑ f ∈ Finset.univ.filter (fun f ↦ f i = a),
      q.1 f * cellCond ρ (A (f i)) s = ∑ a : κ, ρ.restrict (A a) s := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hcongr : ∑ f ∈ Finset.univ.filter (fun f ↦ f i = a), q.1 f * cellCond ρ (A (f i)) s =
        (∑ f ∈ Finset.univ.filter (fun f ↦ f i = a), q.1 f) * cellCond ρ (A a) s := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]
    rw [hcongr, finiteMultiCoupling_sum_filter_eq q i a, hp a, ← smul_eq_mul, ← smul_apply,
      smul_cellCond ρ (A a)]
  rw [hgroup]
  simp_rw [Measure.restrict_apply hs]
  rw [← measure_biUnion_finset (fun a _ b _ hab ↦ (hA_disj hab).mono inter_subset_right
    inter_subset_right) (fun a _ ↦ hs.inter (hA_meas a))]
  simp only [Finset.mem_univ, iUnion_true, ← inter_iUnion, hA_cover, inter_univ]

end CellHelpers

section MultiMarginal

variable {X : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Every probability measure on a Polish metric space admits a finite measurable partition into
cells `A (some k) ⊆ ball (z k) r` together with a tail cell `A none` of measure `< δ`. -/
private theorem exists_finite_small_ball_partition (ρ : Measure X) [IsProbabilityMeasure ρ]
    {r : ℝ} (hr : 0 < r) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (M : ℕ) (z : Fin M → X) (A : Option (Fin M) → Set X),
      (∀ a, MeasurableSet (A a)) ∧ Pairwise (Function.onFun Disjoint A) ∧
      (⋃ a, A a) = Set.univ ∧ (∀ k : Fin M, A (some k) ⊆ Metric.ball (z k) r) ∧
      ρ (A none) < δ := by
  obtain ⟨x₀, -⟩ := nonempty_of_measure_ne_zero (by simp : ρ Set.univ ≠ 0)
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨z, hz⟩ := TopologicalSpace.exists_dense_seq X
  have hball_cover : (⋃ k : ℕ, Metric.ball (z k) r) = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true, Metric.mem_ball]
    exact Metric.denseRange_iff.mp hz x r hr
  let C : ℕ → Set X := disjointed fun k ↦ Metric.ball (z k) r
  have hC_meas : ∀ k, MeasurableSet (C k) :=
    MeasurableSet.disjointed fun _ ↦ Metric.isOpen_ball.measurableSet
  have hC_cover : (⋃ k : ℕ, C k) = Set.univ := iUnion_disjointed.trans hball_cover
  let T : ℕ → Set X := fun M ↦ (⋃ k : Fin M, C k.val)ᶜ
  have hT_anti : Antitone T := fun m n hmn x hx ↦ by
    simp only [T, mem_compl_iff, mem_iUnion] at hx ⊢
    rintro ⟨k, hk⟩; exact hx ⟨⟨k.val, lt_of_lt_of_le k.isLt hmn⟩, hk⟩
  have hT_meas : ∀ M, MeasurableSet (T M) := fun M ↦
    (MeasurableSet.iUnion fun k : Fin M ↦ hC_meas k.val).compl
  have hT_iInter : (⋂ M : ℕ, T M) = ∅ := by
    ext x
    simp only [T, mem_iInter, mem_compl_iff, mem_iUnion, mem_empty_iff_false, iff_false,
      not_forall, not_not]
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hC_cover.symm ▸ mem_univ x)
    exact ⟨k + 1, ⟨k, Nat.lt_succ_self k⟩, hk⟩
  have hT_tendsto : Tendsto (fun M ↦ ρ (T M)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (fun M ↦ (hT_meas M).nullMeasurableSet) hT_anti
      ⟨0, measure_ne_top ρ _⟩
    simpa only [Function.comp_def, hT_iInter, measure_empty] using ht
  obtain ⟨M, hM_tail⟩ := (hT_tendsto.eventually (Iio_mem_nhds hδ)).exists
  let A : Option (Fin M) → Set X := Option.elim' (T M) (fun k ↦ C k.val)
  refine ⟨M, fun k ↦ z k.val, A, ?_, ?_, ?_,
    fun k ↦ disjointed_subset (fun n ↦ Metric.ball (z n) r) k.val, hM_tail⟩
  · rintro (_ | k); exacts [hT_meas M, hC_meas k.val]
  · rintro (_ | k) (_ | l) hkl
    · exact absurd rfl hkl
    · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ hx1 (mem_iUnion.mpr ⟨l, hx2⟩)
    · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ hx2 (mem_iUnion.mpr ⟨k, hx1⟩)
    · exact disjoint_disjointed (fun n ↦ Metric.ball (z n) r) fun h ↦
        hkl (congrArg some (Fin.ext h))
  · ext x; simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hx : x ∈ ⋃ k : Fin M, C k.val
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hx; exact ⟨some k, hk⟩
    · exact ⟨none, hx⟩

/-- Approximate multi-marginal diagonal avoidance at any strict radius `γ < α`: finite cell
discretization and lifting produce an exact multi-coupling of `ρ` with bad-set mass `≤ N * δ`. -/
private theorem exists_isMultiCoupling_measure_diagNeighborhood_le (ρ : Measure X)
    [IsProbabilityMeasure ρ] {N : ℕ} (hN : 2 ≤ N) {α γ : ℝ} (hγα : γ < α)
    (hρ : ∀ x : X, ρ (Metric.ball x α) ≤ (1 : ℝ≥0∞) / N) {δ : ℝ≥0∞} (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ (1 : ℝ≥0∞) / N) :
    ∃ lam : Measure (Fin N → X),
      TauCeti.Measure.IsMultiCoupling lam (fun _ ↦ ρ) ∧
      lam (diagNeighborhood N γ) ≤ (N : ℝ≥0∞) * δ := by
  classical
  let ε : ℝ := (α - γ) / 4
  let β : ℝ := (α + γ) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨M, z, A, hA_meas, hA_disj, hA_cover, hA_sub, hA_tail⟩ :=
    exists_finite_small_ball_partition ρ (half_pos hε_pos) hδ_pos
  have hA_sum : ∑ a : Option (Fin M), ρ (A a) = 1 := by
    rw [← measure_biUnion_finset (fun a _ b _ hab ↦ hA_disj hab) (fun a _ ↦ hA_meas a)]
    simpa only [Finset.mem_univ, iUnion_true, hA_cover] using measure_univ (μ := ρ)
  let p : PMF (Option (Fin M)) := PMF.ofFintype (fun a ↦ ρ (A a)) hA_sum
  let R : Option (Fin M) → Option (Fin M) → Prop := fun a b ↦
    match a, b with
    | some k, some l => dist (z k) (z l) < β
    | none, none => True
    | _, _ => False
  have hR_symm : ∀ a b, R a b → R b a := by
    rintro (_ | k) (_ | l) h
    · trivial
    · exact h.elim
    · exact h.elim
    · simpa only [R, dist_comm] using h
  have hp_bound : ∀ a : Option (Fin M), (∑ b with R a b, p b) ≤ (1 : ℝ≥0∞) / N := by
    rintro (_ | k)
    · have hfilt : Finset.univ.filter (R none) = {none} := by ext (_ | l) <;> simp [R]
      rw [hfilt, Finset.sum_singleton]; exact hA_tail.le.trans hδ_le
    · have hsum_eq : (∑ b with R (some k) b, p b) =
          ρ (⋃ b ∈ Finset.univ.filter (R (some k)), A b) := by
        rw [measure_biUnion_finset (fun a _ b _ hab ↦ hA_disj hab) (fun b _ ↦ hA_meas b)]; rfl
      rw [hsum_eq]
      refine (measure_mono ?_).trans (hρ (z k))
      intro x hx
      simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨_ | l, hRkl, hxA⟩
      · exact hRkl.elim
      · have hxball : dist x (z l) < ε / 2 := Metric.mem_ball.mp (hA_sub l hxA)
        have htri := dist_triangle x (z l) (z k)
        rw [dist_comm (z l) (z k)] at htri
        dsimp only [R, ε, β] at hRkl hxball
        exact Metric.mem_ball.mpr (by linarith)
  obtain ⟨q, hq_avoid⟩ := exists_finiteMultiCoupling_pmf_avoid_symm_rel hN p hR_symm hp_bound
  refine ⟨Measure.sum fun f : Fin N → Option (Fin M) ↦
      q.1 f • Measure.pi fun i ↦ cellCond ρ (A (f i)),
    isMultiCoupling_liftCell ρ hA_meas hA_disj hA_cover (fun a ↦ PMF.ofFintype_apply _ a) q, ?_⟩
  rw [Measure.sum_apply_of_countable, tsum_fintype]
  simp only [smul_apply, smul_eq_mul]
  have hterm : ∀ f : Fin N → Option (Fin M),
      q.1 f * Measure.pi (fun i ↦ cellCond ρ (A (f i))) (diagNeighborhood N γ) ≤
        if ∃ i : Fin N, f i = none then q.1 f else 0 := fun f ↦ by
    have : ∀ i, IsProbabilityMeasure (cellCond ρ (A (f i))) := fun i ↦
      isProbabilityMeasure_cellCond ρ _
    split_ifs with hnone
    · exact mul_le_of_le_one_right zero_le prob_le_one
    · push Not at hnone
      by_cases hqf : q.1 f = 0
      · simp [hqf]
      have hsub : diagNeighborhood N γ ⊆ (Set.univ.pi fun i ↦ A (f i))ᶜ := by
        rintro x ⟨i, j, hij, hdist⟩ hbox
        obtain ⟨ki, hki⟩ := Option.ne_none_iff_exists'.mp (hnone i)
        obtain ⟨kj, hkj⟩ := Option.ne_none_iff_exists'.mp (hnone j)
        have hxi : dist (x i) (z ki) < ε / 2 :=
          Metric.mem_ball.mp (hA_sub ki (by have hm := hbox i (mem_univ i); dsimp only at hm
                                            rwa [hki] at hm))
        have hxj : dist (x j) (z kj) < ε / 2 :=
          Metric.mem_ball.mp (hA_sub kj (by have hm := hbox j (mem_univ j); dsimp only at hm
                                            rwa [hkj] at hm))
        have hge : β ≤ dist (z ki) (z kj) := by
          have hnot : ¬ R (f i) (f j) := fun hRij ↦ hqf (hq_avoid f ⟨i, j, hij, hRij⟩)
          rw [hki, hkj] at hnot; exact not_lt.mp hnot
        have htri1 := dist_triangle (z ki) (x i) (z kj)
        have htri2 := dist_triangle (x i) (x j) (z kj)
        rw [dist_comm (z ki) (x i)] at htri1
        dsimp only [ε, β] at hxi hxj hge; linarith
      have hp_ne : ∀ i : Fin N, ρ (A (f i)) ≠ 0 := fun i hzero ↦ by
        have hle : q.1 f ≤ p (f i) := by
          rw [← finiteMultiCoupling_sum_filter_eq q i (f i)]
          exact Finset.single_le_sum (f := fun g ↦ q.1 g) (fun _ _ ↦ zero_le)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ f, rfl⟩)
        exact hqf (nonpos_iff_eq_zero.mp (hle.trans_eq (by simpa [p] using hzero)))
      have hbox_zero : Measure.pi (fun i ↦ cellCond ρ (A (f i)))
          (Set.univ.pi fun i ↦ A (f i))ᶜ = 0 := by
        have hcov : (Set.univ.pi fun i ↦ A (f i))ᶜ ⊆
            ⋃ i : Fin N, Function.eval i ⁻¹' (A (f i))ᶜ := fun x hx ↦ by
          simpa only [mem_compl_iff, Set.mem_pi, mem_univ, true_implies, not_forall,
            mem_iUnion, mem_preimage, Function.eval] using hx
        have h0 : ∀ i : Fin N, Measure.pi (fun j ↦ cellCond ρ (A (f j)))
            (Function.eval i ⁻¹' (A (f i))ᶜ) = 0 := fun i ↦ by
          rw [← Measure.map_apply (measurable_pi_apply i) (hA_meas (f i)).compl,
            (measurePreserving_eval (fun j ↦ cellCond ρ (A (f j))) i).map_eq]
          exact cellCond_compl_eq_zero ρ (hA_meas (f i)) (hp_ne i)
        refine nonpos_iff_eq_zero.mp ((measure_mono hcov).trans
          ((measure_iUnion_fintype_le _ _).trans ?_))
        simp_rw [h0]; simp
      simp [measure_mono_null hsub hbox_zero]
  calc ∑ f : Fin N → Option (Fin M),
          q.1 f * Measure.pi (fun i ↦ cellCond ρ (A (f i))) (diagNeighborhood N γ)
      ≤ ∑ f : Fin N → Option (Fin M), if ∃ i : Fin N, f i = none then q.1 f else 0 :=
        Finset.sum_le_sum fun f _ ↦ hterm f
    _ ≤ ∑ f : Fin N → Option (Fin M), ∑ i : Fin N, if f i = none then q.1 f else 0 := by
        refine Finset.sum_le_sum fun f _ ↦ ?_
        split_ifs with hnone
        · rcases hnone with ⟨i, hi⟩
          exact (Finset.single_le_sum (f := fun j : Fin N ↦ if f j = none then q.1 f else 0)
            (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans' (by simp [hi])
        · exact zero_le
    _ = ∑ i : Fin N, ∑ f : Fin N → Option (Fin M) with f i = none, q.1 f := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_filter _ _).symm
    _ = ∑ _i : Fin N, p none :=
        Finset.sum_congr rfl fun i _ ↦ finiteMultiCoupling_sum_filter_eq q i none
    _ = (N : ℝ≥0∞) * ρ (A none) := by simp [p]
    _ ≤ (N : ℝ≥0∞) * δ := by gcongr

/-- Exact multi-marginal diagonal avoidance at any strict radius `γ < α`. -/
private theorem exists_isMultiCoupling_measure_diagNeighborhood_zero_of_lt (ρ : Measure X)
    [IsProbabilityMeasure ρ] {N : ℕ} (hN : 2 ≤ N) {α γ : ℝ} (hγα : γ < α)
    (hρ : ∀ x : X, ρ (Metric.ball x α) ≤ (1 : ℝ≥0∞) / N) :
    ∃ π : Measure (Fin N → X),
      TauCeti.Measure.IsMultiCoupling π (fun _ ↦ ρ) ∧
      π (diagNeighborhood N γ) = 0 := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hB_open : IsOpen (diagNeighborhood (X := X) N γ) := isOpen_diagNeighborhood N γ
  let c : (Fin N → X) → ℝ≥0∞ := (diagNeighborhood N γ).indicator 1
  have hc : LowerSemicontinuous c := hB_open.lowerSemicontinuous_indicator zero_le_one
  obtain ⟨π, hπ, hπ_min⟩ := TauCeti.exists_isMultiCoupling_isMinOn_lintegral
    (μ := fun _ : Fin N ↦ ρ) (fun _ ↦ isTightMeasureSet_singleton) hc
  refine ⟨π, hπ, ?_⟩
  have hle_all : ∀ ε : ℝ≥0∞, 0 < ε → π (diagNeighborhood N γ) ≤ ε := fun ε hε ↦ by
    let δ : ℝ≥0∞ := min ((1 : ℝ≥0∞) / N) (ε / N)
    have hN_ne_top : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
    have hδ_pos : 0 < δ :=
      lt_min (ENNReal.div_pos one_ne_zero hN_ne_top) (ENNReal.div_pos hε.ne' hN_ne_top)
    obtain ⟨lam, hlam, hlam_le⟩ :=
      exists_isMultiCoupling_measure_diagNeighborhood_le ρ hN hγα hρ hδ_pos (min_le_left _ _)
    have hmin : ∫⁻ x, c x ∂π ≤ ∫⁻ x, c x ∂lam := isMinOn_iff.mp hπ_min lam hlam
    simp only [c, lintegral_indicator_one hB_open.measurableSet] at hmin
    calc π (diagNeighborhood N γ) ≤ lam (diagNeighborhood N γ) := hmin
      _ ≤ (N : ℝ≥0∞) * δ := hlam_le
      _ ≤ (N : ℝ≥0∞) * (ε / N) := by gcongr; exact min_le_right _ _
      _ ≤ ε := ENNReal.mul_div_le
  by_contra hne
  obtain ⟨ε, hε0, hεlt⟩ := exists_between (pos_iff_ne_zero.mpr hne)
  exact hεlt.not_ge (hle_all ε hε0)

/-- **Colombo–De Pascale–Di Marino multi-marginal diagonal avoidance on Polish metric spaces.**
For any probability measure `ρ` on a Polish metric space `X`, any `N ≥ 2`, and any `α : ℝ`, if
every open ball of radius `α` has `ρ`-measure at most `1 / N`, then there exists an `N`-marginal
coupling `π` of `ρ` giving measure `0` to
`{x : Fin N → X | ∃ i j : Fin N, i ≠ j ∧ dist (x i) (x j) < α}`. -/
theorem exists_isMultiCoupling_measure_dist_lt_zero (ρ : Measure X) [IsProbabilityMeasure ρ]
    {N : ℕ} (hN : 2 ≤ N) (α : ℝ) (hρ : ∀ x : X, ρ (Metric.ball x α) ≤ (1 : ℝ≥0∞) / N) :
    ∃ π : Measure (Fin N → X),
      TauCeti.Measure.IsMultiCoupling π (fun _ ↦ ρ) ∧
      π {x : Fin N → X | ∃ i j : Fin N, i ≠ j ∧ dist (x i) (x j) < α} = 0 := by
  by_cases hα : α ≤ 0
  · refine ⟨Measure.pi fun _ : Fin N ↦ ρ, TauCeti.Measure.isMultiCoupling_pi _, ?_⟩
    have hempty : {x : Fin N → X | ∃ i j : Fin N, i ≠ j ∧ dist (x i) (x j) < α} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and, not_lt]
      exact fun _ _ _ ↦ hα.trans dist_nonneg
    rw [hempty, measure_empty]
  have hα_pos : 0 < α := not_le.mp hα
  let γ : ℕ → ℝ := fun n ↦ α * ((n : ℝ) + 1) / ((n : ℝ) + 2)
  have hγ_lt : ∀ n, γ n < α := fun n ↦ by
    dsimp only [γ]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]; nlinarith
  have hγ_mono : Monotone γ := monotone_nat_of_le_succ fun n ↦ by
    dsimp only [γ]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)
      (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 2)]
    push_cast; nlinarith
  let ρProb : ProbabilityMeasure X := ⟨ρ, inferInstance⟩
  let cs : ℕ → (Fin N → X) → ℝ≥0∞ := fun n ↦ (diagNeighborhood N (γ n)).indicator 1
  have hcs_lsc : ∀ n, LowerSemicontinuous (cs n) := fun n ↦
    (isOpen_diagNeighborhood N (γ n)).lowerSemicontinuous_indicator zero_le_one
  let K : ℕ → Set (ProbabilityMeasure (Fin N → X)) := fun n ↦
    {π | TauCeti.Measure.IsMultiCoupling π.toMeasure fun _ : Fin N ↦ ρProb.toMeasure} ∩
      {π | ∫⁻ x, cs n x ∂π.toMeasure ≤ 0}
  have hK_nonempty : ∀ n, (K n).Nonempty := fun n ↦ by
    obtain ⟨π, hπ, hπ0⟩ :=
      exists_isMultiCoupling_measure_diagNeighborhood_zero_of_lt ρ hN (hγ_lt n) hρ
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure ⟨0, by omega⟩
    refine ⟨⟨π, inferInstance⟩, hπ, ?_⟩
    change ∫⁻ x, (diagNeighborhood N (γ n)).indicator 1 x ∂π ≤ 0
    rw [lintegral_indicator_one (isOpen_diagNeighborhood N (γ n)).measurableSet, hπ0]
  have hK_succ : ∀ n, K (n + 1) ⊆ K n := fun n π ⟨hπ_mc, hπ_le⟩ ↦
    ⟨hπ_mc, hπ_le.trans' (lintegral_mono fun x ↦ Set.indicator_le_indicator_of_subset
      (by rintro y ⟨i, j, hij, hlt⟩
          exact ⟨i, j, hij, lt_of_lt_of_le hlt (hγ_mono (Nat.le_succ n))⟩)
      (fun _ ↦ zero_le_one) x)⟩
  have hK_closed : ∀ n, IsClosed (K n) := fun n ↦
    (TauCeti.isClosed_setOfPred_isMultiCoupling (fun _ : Fin N ↦ ρProb)).inter
      (TauCeti.isClosed_setOfPred_lintegral_le_probabilityMeasure (hcs_lsc n) 0)
  have hK_compact : IsCompact (K 0) :=
    (TauCeti.isCompact_setOfPred_isMultiCoupling (μ := fun _ : Fin N ↦ ρProb)
      (fun _ ↦ isTightMeasureSet_singleton)).inter_right
      (TauCeti.isClosed_setOfPred_lintegral_le_probabilityMeasure (hcs_lsc 0) 0)
  obtain ⟨π, hπ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    K hK_succ hK_nonempty hK_compact hK_closed
  have hπK : ∀ n, π ∈ K n := mem_iInter.mp hπ
  refine ⟨π.toMeasure, (hπK 0).1, ?_⟩
  have hunion : {x : Fin N → X | ∃ i j : Fin N, i ≠ j ∧ dist (x i) (x j) < α} =
      ⋃ n : ℕ, diagNeighborhood N (γ n) := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion, diagNeighborhood]
    constructor
    · rintro ⟨i, j, hij, hlt⟩
      have hdiff : 0 < α - dist (x i) (x j) := sub_pos.mpr hlt
      obtain ⟨n, hn⟩ := exists_nat_gt (α / (α - dist (x i) (x j)))
      refine ⟨n, i, j, hij, ?_⟩
      dsimp only [γ]; rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      have hmul := (div_lt_iff₀ hdiff).mp (by linarith : α / (α - dist (x i) (x j)) < (n : ℝ) + 2)
      nlinarith
    · rintro ⟨n, i, j, hij, hlt⟩; exact ⟨i, j, hij, hlt.trans (hγ_lt n)⟩
  rw [hunion]
  refine measure_iUnion_null fun n ↦ ?_
  have hle : ∫⁻ x, (diagNeighborhood N (γ n)).indicator 1 x ∂π.toMeasure ≤ 0 := (hπK n).2
  rw [lintegral_indicator_one (isOpen_diagNeighborhood N (γ n)).measurableSet] at hle
  exact nonpos_iff_eq_zero.mp hle

/-- **Multi-marginal diagonal avoidance from a closed-ball bound.** If every closed ball of radius
`α` has `ρ`-measure at most `1 / N`, then there exists an `N`-marginal coupling `π` of `ρ` giving
measure `0` to `{x : Fin N → X | ∃ i j : Fin N, i ≠ j ∧ dist (x i) (x j) < α}`. -/
theorem exists_isMultiCoupling_measure_dist_lt_zero_of_closedBall (ρ : Measure X)
    [IsProbabilityMeasure ρ] {N : ℕ} (hN : 2 ≤ N) (α : ℝ)
    (hρ : ∀ x : X, ρ (Metric.closedBall x α) ≤ (1 : ℝ≥0∞) / N) :
    ∃ π : Measure (Fin N → X),
      TauCeti.Measure.IsMultiCoupling π (fun _ ↦ ρ) ∧
      π {x : Fin N → X | ∃ i j : Fin N, i ≠ j ∧ dist (x i) (x j) < α} = 0 :=
  exists_isMultiCoupling_measure_dist_lt_zero ρ hN α fun x ↦
    (measure_mono Metric.ball_subset_closedBall).trans (hρ x)

end MultiMarginal

/-! ### 4. Non-vacuity and sharpness witnesses on `ℝ` -/

section Witnesses

private theorem twoPointReal_isProbabilityMeasure :
    IsProbabilityMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ)) :=
  ⟨by simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, ENNReal.add_halves]⟩

private theorem twoPointReal_ball_le (x : ℝ) :
    ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ))
      (Metric.ball x 1) ≤ (1 / 2 : ℝ≥0∞) := by
  simp only [add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet]
  by_cases h0 : (0 : ℝ) ∈ Metric.ball x 1
  · have h2 : (2 : ℝ) ∉ Metric.ball x 1 := fun h2 ↦ by
      rw [Metric.mem_ball, Real.dist_eq] at h0 h2
      have := abs_lt.mp h0; have := abs_lt.mp h2; linarith
    simp [Set.indicator_of_mem h0, Set.indicator_of_notMem h2]
  · by_cases h2 : (2 : ℝ) ∈ Metric.ball x 1
    · simp [Set.indicator_of_notMem h0, Set.indicator_of_mem h2]
    · simp [Set.indicator_of_notMem h0, Set.indicator_of_notMem h2]

/-- Positive non-vacuity witness for `exists_isCoupling_measure_dist_lt_zero` on `ℝ`: the
symmetric two-point distribution `(1 / 2) • δ₀ + (1 / 2) • δ₂` admits a self-coupling avoiding
`{(x, y) | dist x y < 1}`. -/
theorem exists_isCoupling_measure_dist_lt_zero_real_witness :
    ∃ π : Measure (ℝ × ℝ),
      TauCeti.IsCoupling π
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ))
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ)) ∧
      π {p : ℝ × ℝ | dist p.1 p.2 < 1} = 0 := by
  have := twoPointReal_isProbabilityMeasure
  exact exists_isCoupling_measure_dist_lt_zero _ 1 twoPointReal_ball_le

/-- Positive non-vacuity witness for `exists_isMultiCoupling_measure_dist_lt_zero` on `ℝ`: for
`N = 2`, the symmetric two-point distribution `(1 / 2) • δ₀ + (1 / 2) • δ₂` admits a
two-marginal coupling avoiding `{x : Fin 2 → ℝ | ∃ i ≠ j, dist (x i) (x j) < 1}`. -/
theorem exists_isMultiCoupling_measure_dist_lt_zero_real_witness :
    ∃ π : Measure (Fin 2 → ℝ),
      TauCeti.Measure.IsMultiCoupling π
        (fun _ ↦ (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac (2 : ℝ)) ∧
      π {x : Fin 2 → ℝ | ∃ i j : Fin 2, i ≠ j ∧ dist (x i) (x j) < 1} = 0 := by
  have := twoPointReal_isProbabilityMeasure
  exact exists_isMultiCoupling_measure_dist_lt_zero _ le_rfl 1 fun x ↦ by
    simpa using twoPointReal_ball_le x

/-- Sharpness witness for `exists_isMultiCoupling_measure_dist_lt_zero` on `ℝ`: for any `N ≥ 2`,
the Dirac mass `δ₀` violates the `1 / N` ball-mass bound and admits no `N`-marginal coupling
avoiding `{x : Fin N → ℝ | ∃ i ≠ j, dist (x i) (x j) < 1}`. -/
theorem not_exists_isMultiCoupling_measure_dist_lt_zero_dirac {N : ℕ} (hN : 2 ≤ N) :
    ¬ ∃ π : Measure (Fin N → ℝ),
      TauCeti.Measure.IsMultiCoupling π (fun _ ↦ Measure.dirac (0 : ℝ)) ∧
      π {x : Fin N → ℝ | ∃ i j : Fin N, i ≠ j ∧ dist (x i) (x j) < 1} = 0 := by
  rintro ⟨π, hπ, hzero⟩
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure ⟨0, by omega⟩
  let z0 : Fin N → ℝ := fun _ ↦ 0
  have hcompl : π ({z0} : Set (Fin N → ℝ))ᶜ = 0 := by
    have hsub : ({z0} : Set (Fin N → ℝ))ᶜ ⊆ ⋃ i : Fin N, Function.eval i ⁻¹' ({0} : Set ℝ)ᶜ := by
      intro x hx; by_contra hnot
      simp only [mem_iUnion, mem_preimage, mem_compl_iff, mem_singleton_iff, Function.eval,
        not_exists, not_not] at hnot
      exact hx (mem_singleton_iff.mpr (funext hnot))
    have h0 : ∀ i : Fin N, π (Function.eval i ⁻¹' ({0} : Set ℝ)ᶜ) = 0 := fun i ↦ by
      rw [← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton 0).compl,
        hπ.marginal_eq i, Measure.dirac_apply' _ (measurableSet_singleton 0).compl]; simp
    refine nonpos_iff_eq_zero.mp ((measure_mono hsub).trans
      ((measure_iUnion_fintype_le _ _).trans ?_))
    simp_rw [h0]; simp
  have h1 : π ({z0} : Set (Fin N → ℝ)) = 1 := by
    have := measure_compl (measurableSet_singleton z0) (measure_ne_top π _)
    rw [hcompl, measure_univ] at this
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp this.symm)
  have hle : (1 : ℝ≥0∞) ≤ 0 := by
    rw [← h1, ← hzero]
    refine measure_mono fun x hx ↦ ?_
    rcases mem_singleton_iff.mp hx with rfl
    exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], by simp [z0]⟩
  exact one_ne_zero (nonpos_iff_eq_zero.mp hle)

/-- Sharpness witness for `exists_isCoupling_measure_dist_lt_zero` on `ℝ`: when the ball-mass
condition fails (as for `δ₀`, where `δ₀ (ball 0 1) = 1 > 1 / 2`), no self-coupling can avoid
`{(x, y) | dist x y < 1}`. -/
theorem not_exists_isCoupling_measure_dist_lt_zero_dirac :
    ¬ ∃ π : Measure (ℝ × ℝ),
      TauCeti.IsCoupling π (Measure.dirac (0 : ℝ)) (Measure.dirac (0 : ℝ)) ∧
      π {p : ℝ × ℝ | dist p.1 p.2 < 1} = 0 := by
  rintro ⟨π, hπ, hzero⟩
  apply not_exists_isMultiCoupling_measure_dist_lt_zero_dirac (N := 2) le_rfl
  let Φ : ℝ × ℝ → Fin 2 → ℝ := fun p i ↦ if i = 0 then p.1 else p.2
  have hΦ : Measurable Φ := measurable_pi_iff.mpr fun i ↦ by
    fin_cases i <;> [exact measurable_fst; exact measurable_snd]
  refine ⟨π.map Φ, ⟨fun i ↦ ?_⟩, ?_⟩
  · rw [Measure.map_map (measurable_pi_apply i) hΦ]
    fin_cases i
    · change π.map Prod.fst = Measure.dirac 0
      exact hπ.fst_eq
    · change π.map Prod.snd = Measure.dirac 0
      exact hπ.snd_eq
  · change (π.map Φ) (diagNeighborhood 2 1) = 0
    rw [Measure.map_apply hΦ (isOpen_diagNeighborhood 2 1).measurableSet]
    refine measure_mono_null ?_ hzero
    rintro ⟨x, y⟩ ⟨i, j, hij, hlt⟩
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [Φ] using hlt
    · simpa [Φ, dist_comm] using hlt
    · exact (hij rfl).elim

end Witnesses

end MeasureTheory
