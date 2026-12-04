module

public import PaperLib.Probability.ConvexOrder.UniformMixability
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Complete Mixability of Monotone Densities on Bounded Intervals

Prokhorov weak-limit closure of complete mixability on compact intervals, complete mixability of
finite decreasing step densities, Wang–Wang's complete-mixability criterion for monotone densities
on bounded intervals $[a, b]$, and sharp corollaries for scaled `Beta(1, β)`, truncated `Exp(1)`,
and truncated `Pareto(1, α)` distributions.

## Main declarations

In `namespace ProbabilityTheory`:

* `isCompletelyMixable_of_decreasingStep`, `isCompletelyMixable_of_tendsto_Icc`.
* `isCompletelyMixable_of_antitoneOn_density`,
  `isCompletelyMixable_iff_mem_Icc_of_antitoneOn_density`,
  `isCompletelyMixable_of_monotoneOn_density`.
* `isCompletelyMixable_scaledBetaMeasure_iff`, `isCompletelyMixable_scaledBetaMeasure`,
  `isCompletelyMixable_cond_Iic_expMeasure_one`,
  `isCompletelyMixable_cond_Iic_paretoMeasure_one`.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Function MeasureTheory ProbabilityTheory Set
  TauCeti.Probability Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

private lemma measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (t : Set α) : (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u hau ih => rw [Finset.sum_insert hau, Finset.sum_insert hau, add_apply, ih]

/-! ### 3. Decreasing Step Densities, Prokhorov Closure, and Monotone Densities -/

private lemma isCompletelyMixable_finset_uniformZero {ι : Type*} {N : ℕ}
    (hN : 2 ≤ N) (s : Finset ι) (q t : ι → ℝ) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    (hq1 : ∑ i ∈ s, q i = 1) (ht : ∀ i ∈ s, 0 < t i ∧ t i ≤ 1)
    {μ : ℝ} (hμ_eq : ∑ i ∈ s, q i * (t i / 2) = μ) (hμlo : 1 / (N : ℝ) ≤ μ) :
    IsCompletelyMixable N (∑ i ∈ s, ENNReal.ofReal (q i) • uniformMeasure 0 (t i)) μ := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμlo
  have hμ_le : μ ≤ 1 / 2 := calc
    μ = ∑ i ∈ s, q i * (t i / 2) := hμ_eq.symm
    _ ≤ ∑ i ∈ s, q i * (1 / 2) := Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_left (by linarith [(ht i hi).2]) (hq0 i hi)
    _ = 1 / 2 := by rw [← Finset.sum_mul, hq1, one_mul]
  rcases eq_or_lt_of_le hμ_le with hμ_half | hμ_lt
  · have hzero : ∀ i ∈ s, q i * (1 - t i) = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
        mul_nonneg (hq0 i hi) (sub_nonneg.mpr (ht i hi).2)).mp (by
      have : ∑ i ∈ s, q i * (1 - t i) = ∑ i ∈ s, q i - 2 * ∑ i ∈ s, q i * (t i / 2) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [this, hq1, hμ_eq, hμ_half]; ring)
    have hmeq : ∑ i ∈ s, ENNReal.ofReal (q i) • uniformMeasure 0 (t i) = uniformMeasure 0 1 := by
      have h1 : ∑ i ∈ s, ENNReal.ofReal (q i) • uniformMeasure 0 (t i) =
          ∑ i ∈ s, ENNReal.ofReal (q i) • uniformMeasure 0 1 :=
        Finset.sum_congr rfl fun i hi ↦ by
          rcases mul_eq_zero.mp (hzero i hi) with hqi | hti
          · rw [hqi, ENNReal.ofReal_zero, zero_smul, zero_smul]
          · rw [show t i = 1 by linarith]
      rw [h1, ← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg hq0, hq1, ENNReal.ofReal_one,
        one_smul]
    rw [hmeq, hμ_half]; exact isCompletelyMixable_uniformMeasure_zero_one hN
  · have hN3 : 3 ≤ N := by
      by_contra hlt
      have hN2 : (N : ℝ) = 2 := by exact_mod_cast (show N = 2 by omega)
      rw [hN2] at hμlo; linarith
    let Sm : Finset ι := s.filter fun i ↦ t i < 2 * μ
    let S0 : Finset ι := s.filter fun i ↦ t i = 2 * μ
    let Sp : Finset ι := s.filter fun i ↦ 2 * μ < t i
    have hsplit_sum : ∀ {α : Type} [AddCommMonoid α] (g : ι → α),
        ∑ i ∈ s, g i = (∑ i ∈ Sm, g i) + (∑ i ∈ S0, g i) + (∑ i ∈ Sp, g i) := fun g ↦ by
      have hu : s = Sm ∪ S0 ∪ Sp := by
        ext i; simp only [Sm, S0, Sp, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun hi ↦ ?_, fun h ↦ by rcases h with (⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩ <;> exact hi⟩
        rcases lt_trichotomy (t i) (2 * μ) with h | h | h
        · exact Or.inl (Or.inl ⟨hi, h⟩)
        · exact Or.inl (Or.inr ⟨hi, h⟩)
        · exact Or.inr ⟨hi, h⟩
      rw [hu, Finset.sum_union (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt.mpr h1.le h2,
           Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ ne_of_lt h2 h1.symm⟩),
        Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ ne_of_lt h1 h2)]
    let M : ℝ := ∑ j ∈ Sm, q j * (2 * μ - t j)
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun j hj ↦
      mul_nonneg (hq0 j (Finset.mem_filter.mp hj).1) (sub_nonneg.mpr (Finset.mem_filter.mp hj).2.le)
    have hMp : ∑ k ∈ Sp, q k * (t k - 2 * μ) = M := by
      have htot : ∑ i ∈ s, q i * (t i - 2 * μ) = 0 := by
        have : ∑ i ∈ s, q i * (t i - 2 * μ) =
            2 * (∑ i ∈ s, q i * (t i / 2)) - 2 * μ * (∑ i ∈ s, q i) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [this, hμ_eq, hq1]; ring
      rw [hsplit_sum] at htot
      have h0 : ∑ i ∈ S0, q i * (t i - 2 * μ) = 0 := Finset.sum_eq_zero fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2, sub_self, mul_zero]
      have hm : ∑ j ∈ Sm, q j * (t j - 2 * μ) = -M := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    rcases eq_or_lt_of_le hM0 with hM_eq | hM_pos
    · have hqm : ∀ j ∈ Sm, q j = 0 := fun j hj ↦ ((mul_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ mul_nonneg (hq0 i (Finset.mem_filter.mp hi).1)
          (sub_nonneg.mpr (Finset.mem_filter.mp hi).2.le)).mp hM_eq.symm j hj)).resolve_right
        (sub_ne_zero.mpr (ne_of_gt (Finset.mem_filter.mp hj).2)))
      have hqp : ∀ k ∈ Sp, q k = 0 := fun k hk ↦ ((mul_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ mul_nonneg (hq0 i (Finset.mem_filter.mp hi).1)
          (sub_nonneg.mpr (Finset.mem_filter.mp hi).2.le)).mp
            (hMp.trans hM_eq.symm) k hk)).resolve_right
        (sub_ne_zero.mpr (ne_of_gt (Finset.mem_filter.mp hk).2)))
      have hqS0 : ∑ i ∈ S0, q i = 1 := by
        have := hsplit_sum q
        rw [hq1, Finset.sum_eq_zero hqm, Finset.sum_eq_zero hqp, zero_add, add_zero] at this
        exact this.symm
      rw [show ∑ i ∈ s, ENNReal.ofReal (q i) • uniformMeasure 0 (t i) = uniformMeasure 0 (2 * μ) by
        rw [hsplit_sum, Finset.sum_eq_zero (s := Sm) fun j hj ↦ by
              rw [hqm j hj, ENNReal.ofReal_zero, zero_smul],
          Finset.sum_eq_zero (s := Sp) fun k hk ↦ by rw [hqp k hk, ENNReal.ofReal_zero, zero_smul],
          zero_add, add_zero, Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
          ← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg fun i hi ↦
            hq0 i (Finset.mem_filter.mp hi).1, hqS0, ENNReal.ofReal_one, one_smul]]
      simpa using isCompletelyMixable_uniformMeasure (by positivity : (0 : ℝ) < 2 * μ) hN
    · let idx : Finset (Option (ι × ι)) := insert none ((Sm ×ˢ Sp).image some)
      let w : Option (ι × ι) → ℝ
        | none => ∑ i ∈ S0, q i
        | some (j, k) => q j * q k * (t k - t j) / M
      let νp : Option (ι × ι) → Measure ℝ
        | none => uniformMeasure 0 (2 * μ)
        | some (j, k) => (twoStepUniform (t j / t k) (μ / t k)).map (fun x : ℝ ↦ t k * x + 0)
      have hnone : none ∉ (Sm ×ˢ Sp).image some := by simp
      have hw0 : ∀ x ∈ idx, 0 ≤ w x := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.sum_nonneg fun i hi ↦ hq0 i (Finset.mem_filter.mp hi).1
        · rcases Finset.mem_image.mp hx' with ⟨⟨j, k⟩, hjk, rfl⟩
          rcases Finset.mem_product.mp hjk with ⟨hj, hk⟩
          exact div_nonneg (mul_nonneg (mul_nonneg (hq0 j (Finset.mem_filter.mp hj).1)
            (hq0 k (Finset.mem_filter.mp hk).1))
            (by linarith [(Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hk).2])) hM_pos.le
      have hwsum : ∑ x ∈ idx, w x = 1 := by
        rw [Finset.sum_insert hnone, Finset.sum_image (fun _ _ _ _ h ↦ Option.some_injective _ h),
          Finset.sum_product]
        have hpair : ∑ j ∈ Sm, ∑ k ∈ Sp, q j * q k * (t k - t j) / M =
            (∑ j ∈ Sm, q j) + (∑ k ∈ Sp, q k) := by
          simp_rw [show ∀ j k, q j * q k * (t k - t j) / M =
              q j * (q k * (t k - 2 * μ)) / M + q k * (q j * (2 * μ - t j)) / M from
              fun _ _ ↦ by ring,
            Finset.sum_add_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_div, ← Finset.mul_sum, hMp, mul_div_cancel_right₀ _ hM_pos.ne']
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Finset.sum_div, ← Finset.mul_sum]; exact mul_div_cancel_right₀ (q k) hM_pos.ne'
        have hs1 := hsplit_sum q; dsimp only [w]; rw [hpair]; linarith
      have hconv := isCompletelyMixable_finset_convex idx w νp hw0 hwsum fun x hx _ ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · simpa using isCompletelyMixable_uniformMeasure (by positivity : (0 : ℝ) < 2 * μ) hN
        · rcases Finset.mem_image.mp hx' with ⟨⟨j, k⟩, hjk, rfl⟩
          rcases Finset.mem_product.mp hjk with ⟨hj, hk⟩
          have hj' := Finset.mem_filter.mp hj; have hk' := Finset.mem_filter.mp hk
          have htk_pos : 0 < t k := (ht k hk'.1).1
          have hcm2 := isCompletelyMixable_twoStepUniform hN3
            (div_nonneg (ht j hj'.1).1.le htk_pos.le)
            (by rw [show 2 * (μ / t k) = (2 * μ) / t k by ring]
                exact div_lt_div_of_pos_right hj'.2 htk_pos)
            (hμlo.trans ((le_div_iff₀ htk_pos).mpr (by nlinarith [(ht k hk'.1).2])))
            (by rw [div_lt_iff₀ htk_pos]; linarith [hk'.2])
          simpa [νp, mul_div_cancel₀ _ htk_pos.ne'] using hcm2.affine (t k) 0
      suffices hmeq : ∑ i ∈ s, ENNReal.ofReal (q i) • uniformMeasure 0 (t i) =
          ∑ x ∈ idx, ENNReal.ofReal (w x) • νp x by rwa [hmeq]
      rw [Finset.sum_insert hnone, Finset.sum_image (fun _ _ _ _ h ↦ Option.some_injective _ h),
        Finset.sum_product]
      have hmap_pair : ∀ j ∈ Sm, ∀ k ∈ Sp,
          ENNReal.ofReal (w (some (j, k))) • νp (some (j, k)) =
            ENNReal.ofReal (q j * (q k * (t k - 2 * μ)) / M) • uniformMeasure 0 (t j) +
              ENNReal.ofReal (q k * (q j * (2 * μ - t j)) / M) • uniformMeasure 0 (t k) := by
        intro j hj k hk
        have hj' := Finset.mem_filter.mp hj; have hk' := Finset.mem_filter.mp hk
        have htj_pos : 0 < t j := (ht j hj'.1).1; have htk_pos : 0 < t k := (ht k hk'.1).1
        have hkj : 0 < t k - t j := by linarith [hj'.2, hk'.2]
        have hmap1 : (uniformMeasure 0 1).map (fun x : ℝ ↦ t k * x + 0) =
            uniformMeasure 0 (t k) := by
          simpa [zero_add, sub_zero, add_zero] using map_uniformMeasure_affine htk_pos
        have hmap2 : (uniformMeasure 0 (t j / t k)).map (fun x : ℝ ↦ t k * x + 0) =
            uniformMeasure 0 (t j) := by
          have h0 : (uniformMeasure 0 1).map (fun x : ℝ ↦ (t j / t k) * x) =
              uniformMeasure 0 (t j / t k) := by
            simpa [zero_add, sub_zero] using map_uniformMeasure_affine (div_pos htj_pos htk_pos)
          have h1 : (uniformMeasure 0 1).map (fun x : ℝ ↦ t j * x) = uniformMeasure 0 (t j) := by
            simpa [zero_add, sub_zero] using map_uniformMeasure_affine htj_pos
          rw [← h0, Measure.map_map (by fun_prop) (by fun_prop), ← h1]
          congr 1; ext x; dsimp only [Function.comp_apply]; field_simp [htk_pos.ne']; ring
        have hνp_eq : νp (some (j, k)) =
            ENNReal.ofReal ((t k - 2 * μ) / (t k - t j)) • uniformMeasure 0 (t j) +
              ENNReal.ofReal ((2 * μ - t j) / (t k - t j)) • uniformMeasure 0 (t k) := by
          have hm : Measurable (fun x : ℝ ↦ t k * x + 0) := by fun_prop
          ext u hu; dsimp only [νp]
          rw [twoStepUniform_def, uniformOrDirac_of_lt (div_pos htj_pos htk_pos),
            show (1 - 2 * (μ / t k)) / (1 - t j / t k) = (t k - 2 * μ) / (t k - t j) by
              field_simp [htk_pos.ne', hkj.ne'],
            show (2 * (μ / t k) - t j / t k) / (1 - t j / t k) = (2 * μ - t j) / (t k - t j) by
              field_simp [htk_pos.ne', hkj.ne'],
            Measure.map_apply hm hu, add_apply, smul_apply, smul_apply, add_apply, smul_apply,
            smul_apply, ← hmap2, ← hmap1, Measure.map_apply hm hu, Measure.map_apply hm hu]
        have hw_nn : 0 ≤ q j * q k * (t k - t j) / M :=
          div_nonneg (mul_nonneg (mul_nonneg (hq0 j hj'.1) (hq0 k hk'.1)) hkj.le) hM_pos.le
        dsimp only [w]; rw [hνp_eq, smul_add, smul_smul, smul_smul,
          ← ENNReal.ofReal_mul hw_nn, ← ENNReal.ofReal_mul hw_nn]
        congr 2 <;> field_simp [hM_pos.ne', hkj.ne']
      have hsum_pair : ∑ j ∈ Sm, ∑ k ∈ Sp, ENNReal.ofReal (w (some (j, k))) • νp (some (j, k)) =
          (∑ j ∈ Sm, ENNReal.ofReal (q j) • uniformMeasure 0 (t j)) +
            (∑ k ∈ Sp, ENNReal.ofReal (q k) • uniformMeasure 0 (t k)) := by
        rw [Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ hmap_pair j hj k hk]
        simp_rw [Finset.sum_add_distrib]; congr 1
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg fun k hk ↦
            div_nonneg (mul_nonneg (hq0 j (Finset.mem_filter.mp hj).1)
              (mul_nonneg (hq0 k (Finset.mem_filter.mp hk).1)
                (by linarith [(Finset.mem_filter.mp hk).2]))) hM_pos.le]
          congr 2; rw [← Finset.sum_div, ← Finset.mul_sum, hMp, mul_div_cancel_right₀ _ hM_pos.ne']
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg fun j hj ↦
            div_nonneg (mul_nonneg (hq0 k (Finset.mem_filter.mp hk).1)
              (mul_nonneg (hq0 j (Finset.mem_filter.mp hj).1)
                (by linarith [(Finset.mem_filter.mp hj).2]))) hM_pos.le]
          congr 2; rw [← Finset.sum_div, ← Finset.mul_sum]
          exact mul_div_cancel_right₀ (q k) hM_pos.ne'
      have hsum_0 : ENNReal.ofReal (w none) • νp none =
          ∑ i ∈ S0, ENNReal.ofReal (q i) • uniformMeasure 0 (t i) := by
        dsimp only [w, νp]
        rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦ hq0 i (Finset.mem_filter.mp hi).1,
          Finset.sum_smul]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      rw [hsplit_sum, hsum_pair, hsum_0]; ac_rfl

/-- **Complete mixability of finite decreasing step densities**: any `K`-bin decreasing step
density `h : Fin K → ℝ` on `[0, 1]` with average `1` and mean `μ ≥ 1 / N` is `N`-completely
mixable at `μ` (`2 ≤ N`). -/
theorem isCompletelyMixable_of_decreasingStep {K N : ℕ} (hK : 1 ≤ K) (hN : 2 ≤ N)
    (h : Fin K → ℝ) (h_anti : Antitone h) (h_nn : ∀ j, 0 ≤ h j)
    (h_sum : (∑ j : Fin K, h j) / (K : ℝ) = 1) {μ : ℝ}
    (hμ_eq : (∑ j : Fin K, h j * ((2 * (j.1 : ℝ) + 1) / (2 * (K : ℝ)))) / (K : ℝ) = μ)
    (hμlo : 1 / (N : ℝ) ≤ μ) :
    IsCompletelyMixable N
      (∑ j : Fin K, ENNReal.ofReal (h j / (K : ℝ)) •
        uniformMeasure ((j.1 : ℝ) / (K : ℝ)) (((j.1 : ℝ) + 1) / (K : ℝ))) μ := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  let t : Fin K → ℝ := fun k ↦ ((k.1 : ℝ) + 1) / (K : ℝ)
  let Δ : Fin K → ℝ := fun k ↦ if hk : k.1 + 1 < K then h k - h ⟨k.1 + 1, hk⟩ else h k
  let q : Fin K → ℝ := fun k ↦ t k * Δ k
  have hΔ0 : ∀ k, 0 ≤ Δ k := fun k ↦ by
    dsimp only [Δ]; split_ifs with hk
    · exact sub_nonneg.mpr (h_anti (Fin.mk_le_mk.mpr (Nat.le_succ _)))
    · exact h_nn k
  have hq0 : ∀ k ∈ (Finset.univ : Finset (Fin K)), 0 ≤ q k := fun k _ ↦
    mul_nonneg (by dsimp only [t]; positivity) (hΔ0 k)
  have ht : ∀ k ∈ (Finset.univ : Finset (Fin K)), 0 < t k ∧ t k ≤ 1 := fun k _ ↦
    ⟨by dsimp only [t]; positivity,
      (div_le_one hKpos).mpr (by exact_mod_cast Nat.succ_le_of_lt k.isLt)⟩
  have htele : ∀ j : Fin K, ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.1 ≤ k.1), Δ k = h j := by
    have haux : ∀ d (j : Fin K), j.1 + d = K - 1 →
        ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.1 ≤ k.1), Δ k = h j := fun d ↦ by
      induction d with
      | zero =>
        intro j hj
        have hflt : Finset.univ.filter (fun k : Fin K ↦ j.1 ≤ k.1) = {j} := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hle ↦ Fin.ext (by omega), fun h ↦ by rw [h]⟩
        rw [hflt, Finset.sum_singleton]; dsimp only [Δ]; rw [dite_eq_right (by omega)]
      | succ d ih =>
        intro j hj
        have hjlt : j.1 + 1 < K := by omega
        let j' : Fin K := ⟨j.1 + 1, hjlt⟩
        have hflt : Finset.univ.filter (fun k : Fin K ↦ j.1 ≤ k.1) =
            insert j (Finset.univ.filter (fun k : Fin K ↦ j'.1 ≤ k.1)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, j']; omega
        rw [hflt, Finset.sum_insert (by simp [j']), ih j' (by dsimp [j']; omega)]
        dsimp only [Δ]; rw [dite_eq_left hjlt]; dsimp only [j']; ring
    intro j; exact haux (K - 1 - j.1) j (by omega)
  have hsum_odd : ∀ k : Fin K,
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.1 ≤ k.1), (2 * (j.1 : ℝ) + 1) =
        ((k.1 : ℝ) + 1) ^ 2 := fun k ↦ by
    have haux : ∀ n : ℕ, ∑ i ∈ Finset.range n, (2 * (i : ℝ) + 1) = (n : ℝ) ^ 2 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
    have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.1 ≤ k.1), (2 * (j.1 : ℝ) + 1) =
        ∑ i ∈ Finset.range (k.1 + 1), (2 * (i : ℝ) + 1) :=
      Finset.sum_bij (fun j _ ↦ j.1)
        (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
        (fun _ _ _ _ hab ↦ Fin.ext hab)
        (fun i hi ↦ ⟨⟨i, lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) k.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.mp hi)⟩,
          rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, haux (k.1 + 1), Nat.cast_succ]
  have hcard_le : ∀ k : Fin K,
      (Finset.univ.filter (fun j : Fin K ↦ j.1 ≤ k.1)).card = k.1 + 1 := fun k ↦ by
    have h := Finset.card_bij (s := Finset.univ.filter (fun j : Fin K ↦ j.1 ≤ k.1))
      (t := Finset.range (k.1 + 1)) (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
      (fun _ _ _ _ hab ↦ Fin.ext hab)
      (fun i hi ↦ ⟨⟨i, lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) k.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ (Finset.mem_range.mp hi)⟩,
        rfl⟩)
    rwa [Finset.card_range] at h
  have hswap : ∀ {α : Type} [AddCommMonoid α] (F : Fin K → Fin K → α),
      ∑ j : Fin K, ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.1 ≤ k.1), F j k =
        ∑ k : Fin K, ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.1 ≤ k.1), F j k := fun F ↦ by
    simp_rw [Finset.sum_filter]; exact Finset.sum_comm
  have hq1 : ∑ k : Fin K, q k = 1 := by
    rw [← h_sum]
    calc ∑ k : Fin K, q k
        = ∑ k : Fin K, ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.1 ≤ k.1), (Δ k / (K : ℝ)) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.sum_const, hcard_le k, nsmul_eq_mul, Nat.cast_succ]
            dsimp only [q, t]; ring
      _ = ∑ j : Fin K, ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.1 ≤ k.1), (Δ k / (K : ℝ)) :=
          (hswap fun _ k ↦ Δ k / (K : ℝ)).symm
      _ = (∑ j : Fin K, h j) / (K : ℝ) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_div, htele j]
  have hμq : ∑ k : Fin K, q k * (t k / 2) = μ := by
    rw [← hμ_eq]
    calc ∑ k : Fin K, q k * (t k / 2)
        = ∑ k : Fin K, ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.1 ≤ k.1),
            Δ k * (2 * (j.1 : ℝ) + 1) / (2 * (K : ℝ) ^ 2) := Finset.sum_congr rfl fun k _ ↦ by
          rw [← Finset.sum_div, ← Finset.mul_sum, hsum_odd k]; dsimp only [q, t]; ring
      _ = ∑ j : Fin K, ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.1 ≤ k.1),
            Δ k * (2 * (j.1 : ℝ) + 1) / (2 * (K : ℝ) ^ 2) := (hswap _).symm
      _ = (∑ j : Fin K, h j * ((2 * (j.1 : ℝ) + 1) / (2 * (K : ℝ)))) / (K : ℝ) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [← Finset.sum_div, ← Finset.sum_mul, htele j]; ring
  have hunif_split : ∀ k : Fin K,
      ENNReal.ofReal (q k) • uniformMeasure 0 (t k) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.1 ≤ k.1),
          ENNReal.ofReal (Δ k / (K : ℝ)) •
            uniformMeasure ((j.1 : ℝ) / (K : ℝ)) (((j.1 : ℝ) + 1) / (K : ℝ)) := fun k ↦ by
    have htk_pos : 0 < t k := (ht k (Finset.mem_univ k)).1
    have hlhs : ENNReal.ofReal (q k) • uniformMeasure 0 (t k) =
        ENNReal.ofReal (Δ k) • volume.restrict (Ioc 0 (t k)) := by
      rw [uniformMeasure_eq_smul, sub_zero, smul_smul]; dsimp only [q]
      rw [ENNReal.ofReal_mul htk_pos.le, mul_comm (ENNReal.ofReal (t k)), mul_assoc,
        ENNReal.mul_inv_cancel (by simpa using htk_pos) (by simp), mul_one]
    have hbin : ∀ j : Fin K,
        ENNReal.ofReal (Δ k / (K : ℝ)) •
            uniformMeasure ((j.1 : ℝ) / (K : ℝ)) (((j.1 : ℝ) + 1) / (K : ℝ)) =
          ENNReal.ofReal (Δ k) •
            volume.restrict (Ioc ((j.1 : ℝ) / (K : ℝ)) (((j.1 : ℝ) + 1) / (K : ℝ))) := fun j ↦ by
      rw [uniformMeasure_eq_smul, smul_smul,
        show ((j.1 : ℝ) + 1) / (K : ℝ) - (j.1 : ℝ) / (K : ℝ) = 1 / (K : ℝ) by ring,
        ENNReal.ofReal_div_of_pos hKpos, ENNReal.ofReal_div_of_pos hKpos, ENNReal.ofReal_one,
        ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_one, inv_inv,
        mul_comm _ (ENNReal.ofReal (Δ k)), mul_assoc,
        ENNReal.inv_mul_cancel (by positivity) (by simp), mul_one]
    rw [hlhs, Finset.sum_congr rfl fun j _ ↦ hbin j, ← Finset.smul_sum]; congr 1
    have haux : ∀ n (hn : n < K),
        volume.restrict (Ioc (0 : ℝ) (((n : ℝ) + 1) / (K : ℝ))) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.1 ≤ n),
            volume.restrict (Ioc ((j.1 : ℝ) / (K : ℝ)) (((j.1 : ℝ) + 1) / (K : ℝ))) := fun n ↦ by
      induction n with
      | zero =>
        intro hn
        have hflt : Finset.univ.filter (fun j : Fin K ↦ j.1 ≤ 0) = {⟨0, hn⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]; omega
        rw [hflt, Finset.sum_singleton]; simp
      | succ n ih =>
        intro hn
        let jn : Fin K := ⟨n + 1, hn⟩
        have hflt : Finset.univ.filter (fun j : Fin K ↦ j.1 ≤ n + 1) =
            insert jn (Finset.univ.filter (fun j : Fin K ↦ j.1 ≤ n)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, jn]; omega
        rw [hflt, Finset.sum_insert (by simp [jn]), ← ih (by omega),
          ← Measure.restrict_union (Set.disjoint_left.mpr fun x h1 h2 ↦ by
            have h1' : ((n : ℝ) + 1) / (K : ℝ) < x := by simpa [jn, Nat.cast_succ] using h1.1
            linarith [h1', h2.2]) measurableSet_Ioc, Set.union_comm]
        congr 1
        simpa [jn, Nat.cast_succ] using (Ioc_union_Ioc_eq_Ioc
          (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) / (K : ℝ))
          (div_le_div_of_nonneg_right (by linarith : (n : ℝ) + 1 ≤ (n : ℝ) + 1 + 1) hKpos.le)).symm
    exact haux k.1 k.isLt
  have hmeq : ∑ j : Fin K, ENNReal.ofReal (h j / (K : ℝ)) •
        uniformMeasure ((j.1 : ℝ) / (K : ℝ)) (((j.1 : ℝ) + 1) / (K : ℝ)) =
      ∑ k : Fin K, ENNReal.ofReal (q k) • uniformMeasure 0 (t k) := by
    calc _ = ∑ j : Fin K, ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ j.1 ≤ k.1),
            ENNReal.ofReal (Δ k / (K : ℝ)) •
              uniformMeasure ((j.1 : ℝ) / (K : ℝ)) (((j.1 : ℝ) + 1) / (K : ℝ)) :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [← Finset.sum_smul, ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
              div_nonneg (hΔ0 k) hKpos.le, ← Finset.sum_div, htele j]
      _ = ∑ k : Fin K, ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j.1 ≤ k.1),
            ENNReal.ofReal (Δ k / (K : ℝ)) •
              uniformMeasure ((j.1 : ℝ) / (K : ℝ)) (((j.1 : ℝ) + 1) / (K : ℝ)) := hswap _
      _ = _ := Finset.sum_congr rfl fun k _ ↦ (hunif_split k).symm
  rw [hmeq]; exact isCompletelyMixable_finset_uniformZero hN Finset.univ q t hq0 hq1 ht hμq hμlo

/-- **Weak-limit closure of complete mixability on compact intervals**: if `νs k` are probability
measures supported on `[a, b]` that are `N`-completely mixable at `cs k`, `cs k → c₀`, and `νs k`
converges weakly to `ν` supported on `[a, b]`, then `ν` is `N`-completely mixable at `c₀`. -/
theorem isCompletelyMixable_of_tendsto_Icc {N : ℕ} {a b : ℝ} (hab : a ≤ b)
    {νs : ℕ → Measure ℝ} [∀ k, IsProbabilityMeasure (νs k)]
    (hsupp_s : ∀ k, νs k (Set.Icc a b)ᶜ = 0) {cs : ℕ → ℝ}
    (hcm : ∀ k, IsCompletelyMixable N (νs k) (cs k)) {c₀ : ℝ}
    (hc : Tendsto cs atTop (𝓝 c₀)) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hweak : ∀ g : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun k ↦ ∫ x, g x ∂νs k) atTop (𝓝 (∫ x, g x ∂ν))) :
    IsCompletelyMixable N ν c₀ := by
  let K := Set.Icc a b
  let E := Fin N → K
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let clamp : ℝ → K := fun x ↦ ⟨max a (min b x), le_max_left a _, max_le hab (min_le_left b x)⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hπ_ex : ∀ k : ℕ, ∃ π : ProbabilityMeasure E,
      (∀ i : Fin N, (π : Measure E).map (fun z : E ↦ (z i : ℝ)) = νs k) ∧
        ∀ᵐ z ∂(π : Measure E), ∑ i : Fin N, (z i : ℝ) = (N : ℝ) * cs k := fun k ↦ by
    rcases hcm k with ⟨Ω, _, P, hP, W, hmeas, hlaw, hsum⟩
    let Z : Ω → E := fun ω i ↦ clamp (W i ω)
    have hZ_meas : Measurable Z :=
      measurable_pi_iff.mpr fun i ↦ hclamp_cont.measurable.comp (hmeas i)
    have hae_eq : ∀ i : Fin N, (fun ω ↦ (Z ω i : ℝ)) =ᵐ[P] W i := fun i ↦
      (ae_iff.mpr (by
        change P (W i ⁻¹' Kᶜ) = 0
        rw [← Measure.map_apply (hmeas i) measurableSet_Icc.compl, hlaw i, hsupp_s k])).mono
        fun ω hω ↦ by dsimp only [Z, clamp]; rw [min_eq_right hω.2, max_eq_right hω.1]
    refine ⟨⟨P.map Z, ⟨by rw [Measure.map_apply hZ_meas MeasurableSet.univ, preimage_univ,
      measure_univ]⟩⟩, fun i ↦ ?_, ?_⟩
    · change (P.map Z).map (Subtype.val ∘ fun z : E ↦ z i) = νs k
      rw [Measure.map_map
        (continuous_subtype_val.measurable.comp (measurable_pi_apply (a := i))) hZ_meas]
      exact (Measure.map_congr (hae_eq i)).trans (hlaw i)
    · change ∀ᵐ z ∂P.map Z, ∑ i : Fin N, (z i : ℝ) = (N : ℝ) * cs k
      have hm_sum : Measurable (fun z : E ↦ ∑ i : Fin N, (z i : ℝ)) :=
        Finset.measurable_sum _ fun i _ ↦
          (continuous_subtype_val.comp (continuous_apply i)).measurable
      rw [ae_map_iff hZ_meas.aemeasurable (measurableSet_eq_fun hm_sum measurable_const)]
      filter_upwards [ae_all_iff.mpr hae_eq] with ω hω
      simp_rw [hω]; exact hsum ω
  choose π hπ_marg hπ_sum using hπ_ex
  obtain ⟨π₀, hπ₀⟩ : ∃ π₀ : ProbabilityMeasure E, ClusterPt π₀ (Filter.map π atTop) := by
    simpa [ClusterPt] using isCompact_univ.exists_clusterPt (f := Filter.map π atTop)
      (Filter.le_principal_iff.mpr Filter.univ_mem)
  let F : Filter ℕ := Filter.comap π (𝓝 π₀) ⊓ atTop
  have hF_ne : F.NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
    rcases Filter.inf_eq_bot_iff.mp hbot with ⟨U, hU, V, hV, hUV⟩
    rcases Filter.mem_comap.mp hU with ⟨W, hW, hWU⟩
    rcases hπ₀.nonempty_of_mem (Filter.inter_mem_inf hW (Filter.image_mem_map hV)) with
      ⟨_, hyW, k, hkV, rfl⟩
    exact Set.notMem_empty k (hUV ▸ Set.mem_inter (hWU hyW) hkV)
  have hπ_tend : Tendsto π F (𝓝 π₀) := tendsto_comap.mono_left inf_le_left
  let νP : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
  let νsP : ℕ → ProbabilityMeasure ℝ := fun k ↦ ⟨νs k, inferInstance⟩
  have hν_tend : Tendsto νsP F (𝓝 νP) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hweak).mono_left inf_le_right
  have hmarg₀ : ∀ i : Fin N, (π₀ : Measure E).map (fun z : E ↦ (z i : ℝ)) = ν := fun i ↦ by
    have ht1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous π π₀ hπ_tend
      (continuous_subtype_val.comp (continuous_apply i))
    have hfun : (fun k ↦ (π k).map (Subtype.val ∘ fun p : E ↦ p i)) = νsP := by
      ext k : 1; apply Subtype.ext; exact hπ_marg k i
    rw [hfun] at ht1
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique ht1 hν_tend)
  let G : C(E, ℝ) := ⟨fun z ↦ |∑ i : Fin N, (z i : ℝ) - (N : ℝ) * c₀|, by fun_prop⟩
  have hG_zero : ∫ z, G z ∂(π₀ : Measure E) = 0 := tendsto_nhds_unique
    ((ProbabilityMeasure.continuous_integral_continuousMap G).continuousAt.tendsto.comp hπ_tend)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
        have h1 : Tendsto (fun k ↦ (N : ℝ) * |cs k - c₀|) atTop (𝓝 ((N : ℝ) * |c₀ - c₀|)) :=
          tendsto_const_nhds.mul ((hc.sub tendsto_const_nhds).abs)
        rw [sub_self, abs_zero, mul_zero] at h1; exact h1.mono_left inf_le_right)
      (fun k ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (fun k ↦ le_of_eq (by
        change ∫ x, G x ∂(π k : Measure E) = (N : ℝ) * |cs k - c₀|
        have haeG : (fun z : E ↦ G z) =ᵐ[(π k : Measure E)] fun _ ↦ (N : ℝ) * |cs k - c₀| :=
          (hπ_sum k).mono fun z hz ↦ by
            dsimp only [G, ContinuousMap.coe_mk]
            rw [hz, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
        rw [integral_congr_ae haeG, integral_const, probReal_univ, one_smul])))
  let S : Set E := {z | ∑ i : Fin N, (z i : ℝ) = (N : ℝ) * c₀}
  have hS_meas : MeasurableSet S := measurableSet_eq_fun (Finset.measurable_sum _ fun i _ ↦
    (continuous_subtype_val.comp (continuous_apply i)).measurable) measurable_const
  have hS_ae : ∀ᵐ z ∂(π₀ : Measure E), z ∈ S :=
    ((integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
      (G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp
      hG_zero).mono fun _ hz ↦ sub_eq_zero.mp (abs_eq_zero.mp hz)
  refine ⟨E, inferInstance, (π₀ : Measure E), inferInstance,
    fun i z ↦ if z ∈ S then (z i : ℝ) else c₀,
    fun i ↦ Measurable.ite hS_meas (continuous_subtype_val.comp (continuous_apply i)).measurable
      measurable_const,
    fun i ↦ (Measure.map_congr (hS_ae.mono fun z hz ↦ by simp [hz])).trans (hmarg₀ i),
    fun z ↦ by
      by_cases hz : z ∈ S
      · simp only [hz, ↓reduceIte]; exact hz
      · simp [hz, Finset.sum_const, nsmul_eq_mul]⟩

private lemma integrable_id_of_isProbabilityMeasure_Icc_aux {a b : ℝ} (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hsupp : ν (Set.Icc a b)ᶜ = 0) : Integrable (fun x : ℝ ↦ x) ν :=
  Integrable.of_bound aestronglyMeasurable_id (max |a| |b|)
    ((ae_iff.mpr hsupp).mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
        by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩)

private lemma integral_id_map_affine {a b c d : ℝ} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Icc a b)ᶜ = 0) :
    ∫ x, x ∂(ν.map (fun y : ℝ ↦ c * y + d)) = c * (∫ y, y ∂ν) + d := by
  rw [integral_map (f := fun x : ℝ ↦ x) (by fun_prop) aestronglyMeasurable_id,
    integral_add ((integrable_id_of_isProbabilityMeasure_Icc_aux ν hsupp).const_mul c)
      (integrable_const d), integral_const_mul, integral_const, probReal_univ, one_smul]

private lemma integral_finset_sum_measure_aux {ι : Type*} (s : Finset ι) (μ : ι → Measure ℝ)
    (g : ℝ → ℝ) (hg : ∀ i ∈ s, Integrable g (μ i)) :
    ∫ x, g x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, g x ∂(μ i) := by
  classical
  have hint : ∀ t : Finset ι, (∀ i ∈ t, Integrable g (μ i)) → Integrable g (∑ i ∈ t, μ i) := by
    intro t; induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert a u hau ih =>
      intro h; rw [Finset.sum_insert hau]
      exact (h a (Finset.mem_insert_self a u)).add_measure
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat,
      integral_add_measure (hg a (Finset.mem_insert_self a t))
        (hint t fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma map_withDensity_affine {c d : ℝ} (hc : c ≠ 0) {s : Set ℝ} (hs : MeasurableSet s)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ((volume.restrict ((fun x : ℝ ↦ c * x + d) ⁻¹' s)).withDensity
      (fun x ↦ ENNReal.ofReal |c| * g (c * x + d))).map (fun x : ℝ ↦ c * x + d) =
      (volume.restrict s).withDensity g := by
  have hm : Measurable (fun x : ℝ ↦ c * x + d) := by fun_prop
  have hvol : volume.map (fun x : ℝ ↦ c * x + d) = ENNReal.ofReal |c|⁻¹ • volume := by
    change volume.map ((fun y : ℝ ↦ y + d) ∘ (fun x : ℝ ↦ c * x)) = _
    rw [← Measure.map_map (measurable_add_const d) (measurable_const_mul c),
      Real.map_volume_mul_left hc, Measure.map_smul, map_add_right_eq_self, abs_inv]
    exact (measurable_add_const d).aemeasurable
  ext t ht
  rw [Measure.map_apply hm ht, withDensity_apply _ (hm ht), withDensity_apply _ ht,
    Measure.restrict_restrict (hm ht), Measure.restrict_restrict ht,
    ← lintegral_indicator ((ht.preimage hm).inter (hs.preimage hm)),
    ← lintegral_indicator (ht.inter hs)]
  have hind : ((fun x ↦ c * x + d) ⁻¹' t ∩ (fun x ↦ c * x + d) ⁻¹' s).indicator
        (fun x ↦ ENNReal.ofReal |c| * g (c * x + d)) =
      fun x ↦ ENNReal.ofReal |c| * (t ∩ s).indicator g (c * x + d) := by
    ext x; by_cases hx : c * x + d ∈ t ∩ s
    · rw [Set.indicator_of_mem (by exact ⟨hx.1, hx.2⟩), Set.indicator_of_mem hx]
    · have hx' : x ∉ (fun x : ℝ ↦ c * x + d) ⁻¹' t ∩ (fun x : ℝ ↦ c * x + d) ⁻¹' s :=
        fun h ↦ hx ⟨h.1, h.2⟩
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx, mul_zero]
  rw [hind]; dsimp only
  have hm_ind : Measurable (fun a : ℝ ↦ (t ∩ s).indicator g (c * a + d)) :=
    (hg.indicator (ht.inter hs)).comp hm
  rw [lintegral_const_mul _ hm_ind,
    show ∫⁻ a, (t ∩ s).indicator g (c * a + d) ∂volume =
      ∫⁻ y, (t ∩ s).indicator g y ∂(volume.map (fun x : ℝ ↦ c * x + d)) from
      (lintegral_map (hg.indicator (ht.inter hs)) hm).symm,
    hvol, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.ofReal_inv_of_pos (abs_pos.mpr hc),
    ENNReal.mul_inv_cancel (by simpa using abs_pos.mpr hc) (by simp), one_mul]

private lemma antitoneOn_Ioo_aemeasurable {a b : ℝ} {f : ℝ → ℝ}
    (hf_anti : AntitoneOn f (Set.Ioo a b)) :
    ∃ F : ℝ → ℝ≥0∞, Measurable F ∧ ∀ x ∈ Set.Ioo a b, F x = ENNReal.ofReal (f x) := by
  let F : ℝ → ℝ≥0∞ := fun x ↦ if x ≤ a then ⊤ else if x < b then ENNReal.ofReal (f x) else 0
  have hF_anti : Antitone F := fun x y hxy ↦ by
    dsimp only [F]
    by_cases hxa : x ≤ a
    · simp [hxa]
    · by_cases hya : y ≤ a
      · exact absurd (hxy.trans hya) hxa
      · rw [ite_eq_right hxa, ite_eq_right hya]
        by_cases hyb : y < b
        · have hxb : x < b := lt_of_le_of_lt hxy hyb
          rw [ite_eq_left hxb, ite_eq_left hyb]
          exact ENNReal.ofReal_le_ofReal
            (hf_anti ⟨lt_of_not_ge hxa, hxb⟩ ⟨lt_of_not_ge hya, hyb⟩ hxy)
        · rw [ite_eq_right hyb]; exact zero_le
  refine ⟨F, hF_anti.measurable, fun x hx ↦ ?_⟩
  dsimp only [F]; rw [ite_eq_right (not_le.mpr hx.1), ite_eq_left hx.2]

private lemma isCompletelyMixable_of_antitoneOn_density_unit {N : ℕ} (hN : 2 ≤ N)
    {f : ℝ → ℝ} (hf_anti : AntitoneOn f (Set.Ioo 0 1)) (hf_nn : ∀ x ∈ Set.Ioo 0 1, 0 ≤ f x)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Set.Icc 0 1)).withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hμ : 1 / (N : ℝ) ≤ ∫ x, x ∂ν) : IsCompletelyMixable N ν (∫ x, x ∂ν) := by
  obtain ⟨F, hFm, hFeq⟩ := antitoneOn_Ioo_aemeasurable hf_anti
  have hν_Ioo : ν = (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity F := by
    rw [hν, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact withDensity_congr_ae
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ (hFeq x hx).symm)
  have hF_lint : ∫⁻ x in Set.Ioo (0 : ℝ) 1, F x = 1 := by
    have h1 : ν Set.univ = 1 := measure_univ
    rwa [hν_Ioo, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hf_meas : AEMeasurable f (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (ENNReal.measurable_toReal.comp hFm).aemeasurable.congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
        simp [hFeq x hx, ENNReal.toReal_ofReal (hf_nn x hx)])
  have hf_int : IntegrableOn f (Set.Ioo (0 : ℝ) 1) := ⟨hf_meas.aestronglyMeasurable, by
    rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      rw [Real.eNorm_eq_ofReal (hf_nn x hx), ← hFeq x hx], hF_lint]; exact ENNReal.one_lt_top⟩
  have hf_one : ∫ x in Set.Ioo (0 : ℝ) 1, f x = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioo).mono hf_nn)
        hf_meas.aestronglyMeasurable,
      setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ (hFeq x hx).symm, hF_lint,
      ENNReal.toReal_one]
  have hint_ν : ∀ {g : ℝ → ℝ}, Continuous g →
      ∫ x, g x ∂ν = ∫ x in Set.Ioo (0 : ℝ) 1, f x * g x := fun {g} _ ↦ by
    rw [hν_Ioo, integral_withDensity_eq_integral_toReal_smul hFm
      (ae_lt_top hFm (by rw [hF_lint]; exact ENNReal.one_ne_top))]
    refine setIntegral_congr_ae measurableSet_Ioo (ae_of_all _ fun x hx ↦ ?_)
    rw [hFeq x hx, ENNReal.toReal_ofReal (hf_nn x hx), smul_eq_mul]
  let μ : ℝ := ∫ x, x ∂ν
  have hμ_eq : μ = ∫ x in Set.Ioo (0 : ℝ) 1, x * f x := by
    dsimp only [μ]; rw [hint_ν (g := fun x ↦ x) continuous_id]
    exact setIntegral_congr_ae measurableSet_Ioo (ae_of_all _ fun x _ ↦ mul_comm _ _)
  let B : (k : ℕ) → Fin (k + 1) → Set ℝ := fun k j ↦
    Set.Ioo ((j.1 : ℝ) / ((k + 1 : ℕ) : ℝ)) (((j.1 : ℝ) + 1) / ((k + 1 : ℕ) : ℝ))
  let hbin : (k : ℕ) → Fin (k + 1) → ℝ := fun k j ↦ ((k + 1 : ℕ) : ℝ) * ∫ x in B k j, f x
  let νs : ℕ → Measure ℝ := fun k ↦
    ∑ j : Fin (k + 1), ENNReal.ofReal (hbin k j / ((k + 1 : ℕ) : ℝ)) •
      uniformMeasure ((j.1 : ℝ) / ((k + 1 : ℕ) : ℝ)) (((j.1 : ℝ) + 1) / ((k + 1 : ℕ) : ℝ))
  let cs : ℕ → ℝ := fun k ↦
    (∑ j : Fin (k + 1), hbin k j * ((2 * (j.1 : ℝ) + 1) / (2 * ((k + 1 : ℕ) : ℝ)))) /
      ((k + 1 : ℕ) : ℝ)
  have hB_sub : ∀ k (j : Fin (k + 1)), B k j ⊆ Set.Ioo (0 : ℝ) 1 := fun k j x hx ↦ by
    have hKpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    refine ⟨lt_of_le_of_lt (by positivity) hx.1, lt_of_lt_of_le hx.2 ?_⟩
    rw [div_le_one hKpos]; exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hB_disj : ∀ k, Pairwise (Disjoint on B k) := fun k i j hij ↦
    Set.disjoint_left.mpr fun x hxi hxj ↦ by
      have hKpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have : ((i.1 : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) ≤ (j.1 : ℝ) / ((k + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hKpos.le
        linarith [hxi.2, hxj.1]
      · have : ((j.1 : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) ≤ (i.1 : ℝ) / ((k + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hKpos.le
        linarith [hxj.2, hxi.1]
  have hB_ae : ∀ k, (⋃ j : Fin (k + 1), B k j) =ᵐ[volume] Set.Ioo (0 : ℝ) 1 := fun k ↦ by
    have hKpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hdiff : Set.Ioo (0 : ℝ) 1 \ (⋃ j : Fin (k + 1), B k j) ⊆
        (Finset.univ : Finset (Fin (k + 1))).image
          (fun j : Fin (k + 1) ↦ ((j.1 : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)) := fun x ⟨hx, hnot⟩ ↦ by
      let m : ℕ := Nat.floor (((k + 1 : ℕ) : ℝ) * x)
      have hm_le : (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * x := Nat.floor_le (mul_nonneg hKpos.le hx.1.le)
      have hm_lt : ((k + 1 : ℕ) : ℝ) * x < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hmK : m < k + 1 := by
        by_contra hge
        have : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast not_lt.mp hge
        nlinarith [hx.2]
      have hxeq : x = (m : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        by_contra hne
        exact hnot (Set.mem_iUnion.mpr ⟨⟨m, hmK⟩,
          lt_of_le_of_ne ((div_le_iff₀ hKpos).mpr (by linarith)) (Ne.symm hne),
          (lt_div_iff₀ hKpos).mpr (by linarith)⟩)
      have hm_pos : 1 ≤ m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0, Nat.cast_zero, zero_div] at hxeq; linarith [hx.1]
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      refine ⟨⟨m - 1, by omega⟩, ?_⟩
      dsimp only; rw [Nat.cast_sub hm_pos, Nat.cast_one, sub_add_cancel]; exact hxeq.symm
    exact MeasureTheory.ae_eq_set.mpr
      ⟨measure_mono_null
        (Set.sdiff_eq_empty.mpr (Set.iUnion_subset (hB_sub k))).subset measure_empty,
        measure_mono_null hdiff ((Finset.finite_toSet _).measure_zero volume)⟩
  have hsum_int : ∀ k {φ : ℝ → ℝ}, IntegrableOn φ (Set.Ioo (0 : ℝ) 1) →
      ∑ j : Fin (k + 1), ∫ x in B k j, φ x = ∫ x in Set.Ioo (0 : ℝ) 1, φ x := fun k _ hφ ↦ by
    rw [← integral_biUnion_finset Finset.univ (fun j _ ↦ measurableSet_Ioo)
        (fun _ _ _ _ hij ↦ hB_disj k hij) (fun j _ ↦ hφ.mono_set (hB_sub k j))]
    simpa only [Finset.mem_univ, Set.iUnion_true] using setIntegral_congr_set (hB_ae k)
  have hbin_nn : ∀ k j, 0 ≤ hbin k j := fun k j ↦
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun x hx ↦
      hf_nn x (hB_sub k j hx))
  have hbin_anti : ∀ k, Antitone (hbin k) := fun k i j hij ↦ by
    have hKpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    dsimp only [hbin]; refine mul_le_mul_of_nonneg_left ?_ hKpos.le
    let δ : ℝ := ((j.1 : ℝ) - (i.1 : ℝ)) / ((k + 1 : ℕ) : ℝ)
    have hδ0 : 0 ≤ δ := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hij)) hKpos.le
    have himg : (fun x ↦ x + δ) ⁻¹' B k j = B k i := by
      ext x; simp only [Set.mem_preimage, B, Set.mem_Ioo, δ]
      have h1 : (j.1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (i.1 : ℝ) / ((k + 1 : ℕ) : ℝ) =
          ((j.1 : ℝ) - (i.1 : ℝ)) / ((k + 1 : ℕ) : ℝ) := (sub_div _ _ _).symm
      have h2 : ((j.1 : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) - ((i.1 : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) =
          ((j.1 : ℝ) - (i.1 : ℝ)) / ((k + 1 : ℕ) : ℝ) := by ring
      exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hind : (B k i).indicator (fun x ↦ f (x + δ)) = fun x ↦ (B k j).indicator f (x + δ) := by
      ext x; by_cases hx : x ∈ B k i
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (by rwa [← himg] at hx)]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (by rwa [← himg] at hx)]
    rw [show ∫ x in B k j, f x = ∫ x in B k i, f (x + δ) by
      rw [← integral_indicator measurableSet_Ioo, ← integral_add_right_eq_self _ δ,
        ← integral_indicator measurableSet_Ioo, hind]]
    refine setIntegral_mono_on (by
        rw [← integrable_indicator_iff measurableSet_Ioo, hind]
        exact ((integrable_indicator_iff measurableSet_Ioo).mpr
          (hf_int.mono_set (hB_sub k j))).comp_add_right δ)
      (hf_int.mono_set (hB_sub k i)) measurableSet_Ioo fun x hx ↦
      hf_anti (hB_sub k i hx) (hB_sub k j (by rwa [← himg] at hx)) (by linarith)
  have hbin_sum : ∀ k, (∑ j : Fin (k + 1), hbin k j) / ((k + 1 : ℕ) : ℝ) = 1 := fun k ↦ by
    have hKpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    dsimp only [hbin]
    rw [← Finset.mul_sum, mul_div_cancel_left₀ _ hKpos.ne', hsum_int k hf_int, hf_one]
  have hxf_int : IntegrableOn (fun x ↦ x * f x) (Set.Ioo (0 : ℝ) 1) :=
    hf_int.bdd_mul continuous_id.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2.le)
  have hcs_bounds : ∀ k, μ ≤ cs k ∧ cs k ≤ μ + 1 / (2 * ((k + 1 : ℕ) : ℝ)) := fun k ↦ by
    have hKpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hcs_rew : cs k = ∑ j : Fin (k + 1),
        ((2 * (j.1 : ℝ) + 1) / (2 * ((k + 1 : ℕ) : ℝ))) * ∫ x in B k j, f x := by
      dsimp only [cs, hbin]; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [hKpos.ne']
    rw [hcs_rew, hμ_eq, ← hsum_int k hxf_int]
    constructor
    · refine Finset.sum_le_sum fun j _ ↦ ?_
      let cj : ℝ := (2 * (j.1 : ℝ) + 1) / (2 * ((k + 1 : ℕ) : ℝ))
      have hcj_mem : cj ∈ B k j := by
        simp only [B, Set.mem_Ioo, cj]
        exact ⟨(div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith),
          (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)⟩
      have h1 : IntegrableOn (fun x ↦ (x - cj) * f x) (B k j) :=
        (show (fun x ↦ (x - cj) * f x) = fun x ↦ x * f x - cj * f x from funext fun _ ↦ by ring) ▸
          (hxf_int.mono_set (hB_sub k j)).sub ((hf_int.mono_set (hB_sub k j)).const_mul cj)
      have h2 : IntegrableOn (fun x ↦ (x - cj) * f cj) (B k j) :=
        ((continuous_id.sub continuous_const).mul
          continuous_const).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hzero : ∫ x in B k j, (x - cj) = 0 := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le
            (div_le_div_of_nonneg_right (by linarith) hKpos.le),
          intervalIntegral.integral_sub (f := fun x : ℝ ↦ x) (continuous_id.intervalIntegrable _ _)
            intervalIntegrable_const, integral_id, intervalIntegral.integral_const, smul_eq_mul]
        dsimp only [cj]; field_simp [hKpos.ne']; ring
      have hint_np : ∫ x in B k j, (x - cj) * (f x - f cj) ≤ 0 :=
        setIntegral_nonpos measurableSet_Ioo fun x hx ↦ by
          rcases le_total x cj with hle | hge
          · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle)
              (sub_nonneg.mpr (hf_anti (hB_sub k j hx) (hB_sub k j hcj_mem) hle))
          · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hge)
              (sub_nonpos.mpr (hf_anti (hB_sub k j hcj_mem) (hB_sub k j hx) hge))
      have hexp : ∫ x in B k j, (x - cj) * (f x - f cj) =
          (∫ x in B k j, x * f x) - cj * ∫ x in B k j, f x := by
        rw [show (fun x ↦ (x - cj) * (f x - f cj)) =
              fun x ↦ (x - cj) * f x - (x - cj) * f cj from funext fun _ ↦ by ring,
          integral_sub h1 h2, integral_mul_const, hzero, zero_mul, sub_zero,
          show (fun x ↦ (x - cj) * f x) = fun x ↦ x * f x - cj * f x from funext fun _ ↦ by ring,
          integral_sub (hxf_int.mono_set (hB_sub k j))
            ((hf_int.mono_set (hB_sub k j)).const_mul cj),
          integral_const_mul]
      linarith
    · have h1 : (∑ j : Fin (k + 1),
            ((2 * (j.1 : ℝ) + 1) / (2 * ((k + 1 : ℕ) : ℝ))) * ∫ x in B k j, f x) -
          (∑ j : Fin (k + 1), ∫ x in B k j, x * f x) ≤
          ∑ j : Fin (k + 1), (1 / (2 * ((k + 1 : ℕ) : ℝ))) * ∫ x in B k j, f x := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun j _ ↦ ?_
        let cj : ℝ := (2 * (j.1 : ℝ) + 1) / (2 * ((k + 1 : ℕ) : ℝ))
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_sub ((hf_int.mono_set (hB_sub k j)).const_mul cj)
            (hxf_int.mono_set (hB_sub k j))]
        refine setIntegral_mono_on
          (((hf_int.mono_set (hB_sub k j)).const_mul cj).sub (hxf_int.mono_set (hB_sub k j)))
          ((hf_int.mono_set (hB_sub k j)).const_mul _) measurableSet_Ioo fun x hx ↦ ?_
        have hcx : cj - x ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ)) := by
          have := hx.1; dsimp only [cj]
          linarith [show (2 * (j.1 : ℝ) + 1) / (2 * ((k + 1 : ℕ) : ℝ)) -
            (j.1 : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / (2 * ((k + 1 : ℕ) : ℝ)) by
              field_simp [hKpos.ne']; ring]
        calc cj * f x - x * f x = (cj - x) * f x := by ring
          _ ≤ (1 / (2 * ((k + 1 : ℕ) : ℝ))) * f x :=
            mul_le_mul_of_nonneg_right hcx (hf_nn x (hB_sub k j hx))
      rw [← Finset.mul_sum, hsum_int k hf_int, hf_one, mul_one] at h1; linarith
  have hνs_prob : ∀ k, IsProbabilityMeasure (νs k) := fun k ↦ ⟨by
    have hKpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [measure_finset_sum_apply _ _ Set.univ]
    have hterm : ∀ j : Fin (k + 1),
        (ENNReal.ofReal (hbin k j / ((k + 1 : ℕ) : ℝ)) •
          uniformMeasure ((j.1 : ℝ) / ((k + 1 : ℕ) : ℝ)) (((j.1 : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)))
          Set.univ = ENNReal.ofReal (hbin k j / ((k + 1 : ℕ) : ℝ)) := fun j ↦ by
      have _ := isProbabilityMeasure_uniformMeasure (div_lt_div_of_pos_right
        (show (j.1 : ℝ) < (j.1 : ℝ) + 1 by linarith) hKpos)
      rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j,
      ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ div_nonneg (hbin_nn k j) hKpos.le,
      ← Finset.sum_div, hbin_sum k, ENNReal.ofReal_one]⟩
  have hνs_supp : ∀ k, νs k (Set.Icc (0 : ℝ) 1)ᶜ = 0 := fun k ↦ by
    have hKpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [measure_finset_sum_apply _ _ (Set.Icc (0 : ℝ) 1)ᶜ]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [smul_apply, uniformMeasure_apply, smul_eq_mul]
    have he : (Set.Icc (0 : ℝ) 1)ᶜ ∩
        Set.Ioc ((j.1 : ℝ) / ((k + 1 : ℕ) : ℝ)) (((j.1 : ℝ) + 1) / ((k + 1 : ℕ) : ℝ)) = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc, Set.mem_Ioc,
        Set.mem_empty_iff_false, iff_false]
      rintro ⟨hnot, h1, h2⟩
      exact hnot ⟨le_of_lt (lt_of_le_of_lt (by positivity) h1), h2.trans
        ((div_le_one hKpos).mpr (by exact_mod_cast Nat.succ_le_of_lt j.isLt))⟩
    rw [he, measure_empty, mul_zero, mul_zero]
  have hcs_tend : Tendsto cs atTop (𝓝 μ) := by
    have htop : Tendsto (fun k : ℕ ↦ μ + 1 / (2 * ((k + 1 : ℕ) : ℝ))) atTop (𝓝 (μ + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (Tendsto.const_mul_atTop two_pos (tendsto_natCast_atTop_atTop.comp
          (tendsto_add_atTop_nat 1))))
    rw [add_zero] at htop
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
      (fun k ↦ (hcs_bounds k).1) (fun k ↦ (hcs_bounds k).2)
  have hweak : ∀ g : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun k ↦ ∫ x, g x ∂νs k) atTop (𝓝 (∫ x, g x ∂ν)) := fun g ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous g.continuous.continuousOn)
      (ε / 3) (by positivity)
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / δ)
    refine ⟨K₀, fun k hk ↦ ?_⟩
    have hKpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hKinv : 1 / ((k + 1 : ℕ) : ℝ) < δ := (div_lt_iff₀ hKpos).mpr (by
      have hk' : (K₀ : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ_of_le hk
      have := (div_lt_iff₀ hδ).mp (lt_of_lt_of_le hK₀ hk')
      linarith)
    have hint_νs : ∫ x, g x ∂νs k = ∑ j : Fin (k + 1),
        (∫ x in B k j, f x) * (((k + 1 : ℕ) : ℝ) * ∫ x in B k j, g x) := by
      have hνs_rw : νs k =
          ∑ j : Fin (k + 1), ENNReal.ofReal (hbin k j) • volume.restrict (B k j) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [uniformMeasure_eq_smul, smul_smul,
            show ((j.1 : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) - (j.1 : ℝ) / ((k + 1 : ℕ) : ℝ) =
              1 / ((k + 1 : ℕ) : ℝ) by ring,
            ENNReal.ofReal_div_of_pos hKpos, ENNReal.ofReal_div_of_pos hKpos, ENNReal.ofReal_one,
            ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_one, inv_inv,
            mul_comm _ (ENNReal.ofReal (hbin k j)), mul_assoc,
            ENNReal.inv_mul_cancel (by positivity) (by simp), mul_one,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      rw [hνs_rw, integral_finset_sum_measure_aux _ _ _ fun j _ ↦
        (g.integrable _).smul_measure (by simp)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_smul_measure, ENNReal.toReal_ofReal (hbin_nn k j), smul_eq_mul]
      dsimp only [hbin]; ring
    have hfg_int : IntegrableOn (fun x ↦ f x * g x) (Set.Ioo (0 : ℝ) 1) :=
      (hf_int.bdd_mul g.continuous.aestronglyMeasurable
        (ae_of_all _ fun x ↦ g.norm_coe_le_norm x)).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
    rw [Real.dist_eq, hint_νs, hint_ν g.continuous, ← hsum_int k hfg_int, ← Finset.sum_sub_distrib]
    calc |∑ j : Fin (k + 1),
            ((∫ x in B k j, f x) * (((k + 1 : ℕ) : ℝ) * ∫ x in B k j, g x) -
              ∫ x in B k j, f x * g x)|
        ≤ ∑ j : Fin (k + 1),
            |(∫ x in B k j, f x) * (((k + 1 : ℕ) : ℝ) * ∫ x in B k j, g x) -
              ∫ x in B k j, f x * g x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (k + 1), (2 * (ε / 3)) * ∫ x in B k j, f x := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          let cj : ℝ := (2 * (j.1 : ℝ) + 1) / (2 * ((k + 1 : ℕ) : ℝ))
          have hcj_mem : cj ∈ B k j := by
            simp only [B, Set.mem_Ioo, cj]
            exact ⟨(div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith),
              (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)⟩
          have hclose : ∀ x ∈ B k j, |g x - g cj| ≤ ε / 3 := fun x hx ↦
            (hδ_spec x (Set.Ioo_subset_Icc_self (hB_sub k j hx))
              cj (Set.Ioo_subset_Icc_self (hB_sub k j hcj_mem)) (by
                rw [Real.dist_eq, abs_lt]
                have hdiff1 : ((j.1 : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) - cj =
                    1 / (2 * ((k + 1 : ℕ) : ℝ)) := by dsimp only [cj]; field_simp [hKpos.ne']; ring
                have hdiff2 : cj - (j.1 : ℝ) / ((k + 1 : ℕ) : ℝ) =
                    1 / (2 * ((k + 1 : ℕ) : ℝ)) := by dsimp only [cj]; field_simp [hKpos.ne']; ring
                have hhalf : (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ)) < 1 / ((k + 1 : ℕ) : ℝ) :=
                  (div_lt_div_iff₀ (by positivity) hKpos).mpr (by linarith)
                exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).le
          have hvol_B : (volume (B k j)).toReal = 1 / ((k + 1 : ℕ) : ℝ) := by
            rw [Real.volume_Ioo,
              show ((j.1 : ℝ) + 1) / ((k + 1 : ℕ) : ℝ) - (j.1 : ℝ) / ((k + 1 : ℕ) : ℝ) =
                1 / ((k + 1 : ℕ) : ℝ) by ring, ENNReal.toReal_ofReal (by positivity)]
          have hB_fin : volume (B k j) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
          have hpt1 : |((k + 1 : ℕ) : ℝ) * (∫ x in B k j, g x) - g cj| ≤ ε / 3 := by
            have hg_int : IntegrableOn g (B k j) :=
              g.continuous.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
            have hconst : ((k + 1 : ℕ) : ℝ) * (∫ _ in B k j, g cj) = g cj := by
              rw [setIntegral_const, measureReal_def, hvol_B, smul_eq_mul, ← mul_assoc,
                mul_one_div_cancel hKpos.ne', one_mul]
            rw [← hconst, ← mul_sub, ← integral_sub hg_int (integrableOn_const hB_fin),
              abs_mul, abs_of_pos hKpos]
            calc ((k + 1 : ℕ) : ℝ) * |∫ x in B k j, (g x - g cj)|
                ≤ ((k + 1 : ℕ) : ℝ) * ∫ x in B k j, |g x - g cj| :=
                  mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hKpos.le
              _ ≤ ((k + 1 : ℕ) : ℝ) * ∫ _ in B k j, (ε / 3) :=
                  mul_le_mul_of_nonneg_left (setIntegral_mono_on
                    (hg_int.sub (integrableOn_const hB_fin)).abs
                    (integrableOn_const hB_fin) measurableSet_Ioo hclose) hKpos.le
              _ = ε / 3 := by
                  rw [setIntegral_const, measureReal_def, hvol_B, smul_eq_mul, ← mul_assoc,
                    mul_one_div_cancel hKpos.ne', one_mul]
          have hpt2 : |(∫ x in B k j, f x) * g cj - ∫ x in B k j, f x * g x| ≤
              (ε / 3) * ∫ x in B k j, f x := by
            rw [← integral_mul_const, ← integral_sub ((hf_int.mono_set (hB_sub k j)).mul_const _)
              (hfg_int.mono_set (hB_sub k j)), ← integral_const_mul]
            calc |∫ x in B k j, (f x * g cj - f x * g x)|
                ≤ ∫ x in B k j, |f x * g cj - f x * g x| := abs_integral_le_integral_abs
              _ ≤ ∫ x in B k j, (ε / 3) * f x :=
                  setIntegral_mono_on
                    (((hf_int.mono_set (hB_sub k j)).mul_const _).sub
                      (hfg_int.mono_set (hB_sub k j))).abs
                    ((hf_int.mono_set (hB_sub k j)).const_mul _) measurableSet_Ioo fun x hx ↦ by
                    rw [show f x * g cj - f x * g x = f x * (-(g x - g cj)) by ring, abs_mul,
                      abs_neg, abs_of_nonneg (hf_nn x (hB_sub k j hx)), mul_comm]
                    exact mul_le_mul_of_nonneg_right (hclose x hx) (hf_nn x (hB_sub k j hx))
          have hI0 : 0 ≤ ∫ x in B k j, f x :=
            setIntegral_nonneg measurableSet_Ioo fun x hx ↦ hf_nn x (hB_sub k j hx)
          calc |(∫ x in B k j, f x) * (((k + 1 : ℕ) : ℝ) * ∫ x in B k j, g x) -
                ∫ x in B k j, f x * g x|
              = |(∫ x in B k j, f x) * (((k + 1 : ℕ) : ℝ) * (∫ x in B k j, g x) - g cj) +
                  ((∫ x in B k j, f x) * g cj - ∫ x in B k j, f x * g x)| := by congr 1; ring
            _ ≤ (∫ x in B k j, f x) * |((k + 1 : ℕ) : ℝ) * (∫ x in B k j, g x) - g cj| +
                  |(∫ x in B k j, f x) * g cj - ∫ x in B k j, f x * g x| := by
                simpa [abs_mul, abs_of_nonneg hI0] using abs_add_le
                  ((∫ x in B k j, f x) * (((k + 1 : ℕ) : ℝ) * (∫ x in B k j, g x) - g cj))
                  ((∫ x in B k j, f x) * g cj - ∫ x in B k j, f x * g x)
            _ ≤ (2 * (ε / 3)) * ∫ x in B k j, f x := by
                linarith [mul_le_mul_of_nonneg_left hpt1 hI0]
      _ = 2 * (ε / 3) := by rw [← Finset.mul_sum, hsum_int k hf_int, hf_one, mul_one]
      _ < ε := by linarith
  exact isCompletelyMixable_of_tendsto_Icc zero_le_one hνs_supp
    (fun k ↦ isCompletelyMixable_of_decreasingStep (Nat.succ_pos k) hN (hbin k) (hbin_anti k)
      (hbin_nn k) (hbin_sum k) rfl (hμ.trans (hcs_bounds k).1))
    hcs_tend hweak

/-- **Complete mixability of decreasing densities on bounded intervals**: if `ν` is a probability
measure on `[a, b]` (`a < b`) with a nonnegative decreasing density `f` on `(a, b)` and mean
`∫ x, x ∂ν ≥ a + (b - a) / N` (`2 ≤ N`), then `ν` is `N`-completely mixable at its mean. -/
theorem isCompletelyMixable_of_antitoneOn_density {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf_anti : AntitoneOn f (Set.Ioo a b)) (hf_nn : ∀ x ∈ Set.Ioo a b, 0 ≤ f x)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hμ : a + (b - a) / (N : ℝ) ≤ ∫ x, x ∂ν) : IsCompletelyMixable N ν (∫ x, x ∂ν) := by
  let d : ℝ := b - a
  have hd : 0 < d := sub_pos.mpr hab
  obtain ⟨F, hFm, hFeq⟩ := antitoneOn_Ioo_aemeasurable hf_anti
  let ν₀ : Measure ℝ := (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
    (fun y ↦ ENNReal.ofReal (d * f (d * y + a)))
  have hpre : (fun y : ℝ ↦ d * y + a) ⁻¹' Set.Ioo a b = Set.Ioo (0 : ℝ) 1 := by
    ext y; simp only [Set.mem_preimage, Set.mem_Ioo, d]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
  have hmap : ν₀.map (fun y : ℝ ↦ d * y + a) = ν := by
    have h1 : ν₀ = (volume.restrict (Set.Ioo (0 : ℝ) 1)).withDensity
        (fun y ↦ ENNReal.ofReal |d| * F (d * y + a)) := by
      dsimp only [ν₀]; rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      refine withDensity_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun y hy ↦ ?_)
      have hy' : d * y + a ∈ Set.Ioo a b := by rwa [← hpre] at hy
      dsimp only; rw [hFeq _ hy', abs_of_pos hd, ← ENNReal.ofReal_mul hd.le]
    have h2 : ν = (volume.restrict (Set.Ioo a b)).withDensity F := by
      rw [hν, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact withDensity_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
        (hFeq x hx).symm)
    rw [h1, h2, ← hpre]; exact map_withDensity_affine hd.ne' measurableSet_Ioo hFm
  have hν₀_prob : IsProbabilityMeasure ν₀ := ⟨by
    have h1 : (ν₀.map (fun y : ℝ ↦ d * y + a)) Set.univ = 1 := by rw [hmap]; exact measure_univ
    rwa [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ] at h1⟩
  have hmean : ∫ x, x ∂ν = d * (∫ y, y ∂ν₀) + a := by
    rw [← hmap]
    exact integral_id_map_affine (a := 0) (b := 1) ν₀ (by
      dsimp only [ν₀]; rw [withDensity_apply _ measurableSet_Icc.compl,
        Measure.restrict_restrict measurableSet_Icc.compl, Set.compl_inter_self,
        Measure.restrict_empty, lintegral_zero_measure])
  have hμ₀ : 1 / (N : ℝ) ≤ ∫ y, y ∂ν₀ := le_of_mul_le_mul_left (by
    rw [hmean] at hμ; linarith [mul_one_div d (N : ℝ)]) hd
  have hcm := (isCompletelyMixable_of_antitoneOn_density_unit hN
    (fun x hx y hy hxy ↦ mul_le_mul_of_nonneg_left
      (hf_anti (by rwa [← hpre] at hx) (by rwa [← hpre] at hy) (by nlinarith)) hd.le)
    (fun y hy ↦ mul_nonneg hd.le (hf_nn _ (by rwa [← hpre] at hy))) rfl hμ₀).affine d a
  rwa [hmap, ← hmean] at hcm

/-- **Exact characterization for strictly positive decreasing densities**: if `ν` is a probability
measure on `[a, b]` (`a < b`) with a strictly positive decreasing density `f` on `(a, b)`, then
`ν` is `N`-completely mixable at its mean if and only if its mean lies in
`[a + (b - a) / N, b - (b - a) / N]` (`2 ≤ N`). -/
theorem isCompletelyMixable_iff_mem_Icc_of_antitoneOn_density {N : ℕ} (hN : 2 ≤ N)
    {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf_anti : AntitoneOn f (Set.Ioo a b))
    (hf_pos : ∀ x ∈ Set.Ioo a b, 0 < f x) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    IsCompletelyMixable N ν (∫ x, x ∂ν) ↔
      ∫ x, x ∂ν ∈ Set.Icc (a + (b - a) / (N : ℝ)) (b - (b - a) / (N : ℝ)) := by
  have hf_nn : ∀ x ∈ Set.Ioo a b, 0 ≤ f x := fun x hx ↦ (hf_pos x hx).le
  have hpos_Ioo : ∀ {u v : ℝ}, a ≤ u → u < v → v ≤ b → 0 < ν (Set.Ioo u v) :=
    fun {u v} hau huv hvb ↦ by
      obtain ⟨F, hFm, hFeq⟩ := antitoneOn_Ioo_aemeasurable hf_anti
      let m : ℝ := (u + v) / 2
      have hum : u < m := by dsimp only [m]; linarith
      have hmv : m < v := by dsimp only [m]; linarith
      have hm_mem : m ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
      have hsub : Set.Ioo u m ⊆ Set.Ioo u v := Set.Ioo_subset_Ioo_right hmv.le
      have hν_Ioo : ν = (volume.restrict (Set.Ioo a b)).withDensity F := by
        rw [hν, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
        exact withDensity_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
          (hFeq x hx).symm)
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [hν_Ioo, withDensity_apply _ measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo hau (hmv.le.trans hvb))]
      have hle : ∫⁻ _ in Set.Ioo u m, ENNReal.ofReal (f m) ≤ ∫⁻ x in Set.Ioo u m, F x :=
        setLIntegral_mono_ae hFm.aemeasurable (ae_of_all _ fun x hx ↦ by
          have hx' : x ∈ Set.Ioo a b := ⟨lt_of_le_of_lt hau hx.1, lt_of_lt_of_le hx.2 hm_mem.2.le⟩
          rw [hFeq x hx']; exact ENNReal.ofReal_le_ofReal (hf_anti hx' hm_mem hx.2.le))
      refine lt_of_lt_of_le ?_ hle
      rw [setLIntegral_const, Real.volume_Ioo]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (hf_pos m hm_mem)).ne'
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr hum)).ne'
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  refine ⟨fun hcm ↦ ⟨?_, ?_⟩, fun hmem ↦
    isCompletelyMixable_of_antitoneOn_density hN hab hf_anti hf_nn hν hmem.1⟩
  · by_contra hlt; push Not at hlt
    let ν' := ν.map (fun x : ℝ ↦ 1 * x + (-a))
    have hsupp' : ν' (Set.Iio 0) = 0 := by
      have hm : Measurable (fun x : ℝ ↦ 1 * x + (-a)) := by fun_prop
      rw [Measure.map_apply hm measurableSet_Iio, hν, withDensity_apply _ (hm measurableSet_Iio),
        Measure.restrict_restrict (hm measurableSet_Iio)]
      have he : (fun x : ℝ ↦ 1 * x + (-a)) ⁻¹' Set.Iio 0 ∩ Set.Icc a b = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_Icc,
          Set.mem_empty_iff_false, iff_false, not_and]; intro h1 h2; linarith
      rw [he, Measure.restrict_empty, lintegral_zero_measure]
    let u : ℝ := max a (a + (N : ℝ) * ((∫ x, x ∂ν) - a))
    have hub : u < b := max_lt hab (by
      have := (lt_div_iff₀ hNpos).mp (show (∫ x, x ∂ν) - a < (b - a) / (N : ℝ) by linarith)
      linarith)
    have htail' : 0 < ν' (Set.Ioi ((N : ℝ) * (1 * (∫ x, x ∂ν) + (-a)))) := by
      rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
      refine lt_of_lt_of_le (hpos_Ioo (le_max_left _ _) hub le_rfl) (measure_mono fun x hx ↦ ?_)
      simp only [Set.mem_preimage, Set.mem_Ioi]
      linarith [lt_of_le_of_lt (le_max_right a _) hx.1]
    exact not_isCompletelyMixable_of_pos_tail hN1 hsupp' htail' (hcm.affine 1 (-a))
  · by_contra hgt; push Not at hgt
    let ν' := ν.map (fun x : ℝ ↦ (-1) * x + b)
    have hsupp' : ν' (Set.Iio 0) = 0 := by
      have hm : Measurable (fun x : ℝ ↦ (-1) * x + b) := by fun_prop
      rw [Measure.map_apply hm measurableSet_Iio, hν, withDensity_apply _ (hm measurableSet_Iio),
        Measure.restrict_restrict (hm measurableSet_Iio)]
      have he : (fun x : ℝ ↦ (-1) * x + b) ⁻¹' Set.Iio 0 ∩ Set.Icc a b = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_Icc,
          Set.mem_empty_iff_false, iff_false, not_and]; intro h1 h2; linarith
      rw [he, Measure.restrict_empty, lintegral_zero_measure]
    let u : ℝ := min b (b - (N : ℝ) * (b - ∫ x, x ∂ν))
    have hau : a < u := lt_min hab (by
      have := (lt_div_iff₀ hNpos).mp (show b - ∫ x, x ∂ν < (b - a) / (N : ℝ) by linarith)
      linarith)
    have htail' : 0 < ν' (Set.Ioi ((N : ℝ) * ((-1) * (∫ x, x ∂ν) + b))) := by
      rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
      refine lt_of_lt_of_le (hpos_Ioo le_rfl hau (min_le_left _ _)) (measure_mono fun x hx ↦ ?_)
      simp only [Set.mem_preimage, Set.mem_Ioi]
      linarith [lt_of_lt_of_le hx.2 (min_le_right b _)]
    exact not_isCompletelyMixable_of_pos_tail hN1 hsupp' htail' (hcm.affine (-1) b)

private lemma reflect_monotone_density {N : ℕ} {a b : ℝ} {f : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Set.Ioo a b)) (hf_nn : ∀ x ∈ Set.Ioo a b, 0 ≤ f x)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (f x))) :
    let ν' := ν.map (fun x : ℝ ↦ (-1) * x + (a + b))
    IsProbabilityMeasure ν' ∧
      AntitoneOn (fun x ↦ f ((-1) * x + (a + b))) (Set.Ioo a b) ∧
      (∀ x ∈ Set.Ioo a b, 0 ≤ f ((-1) * x + (a + b))) ∧
      ν' = (volume.restrict (Set.Icc a b)).withDensity
        (fun x ↦ ENNReal.ofReal (f ((-1) * x + (a + b)))) ∧
      ∫ x, x ∂ν' = (a + b) - ∫ x, x ∂ν ∧
      (IsCompletelyMixable N ν (∫ x, x ∂ν) ↔ IsCompletelyMixable N ν' (∫ x, x ∂ν')) := by
  let g : ℝ → ℝ := fun x ↦ f ((-1) * x + (a + b))
  have hg_anti : AntitoneOn g (Set.Ioo a b) := fun x hx y hy hxy ↦
    hf_mono ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
      (by linarith)
  have hg_nn : ∀ x ∈ Set.Ioo a b, 0 ≤ g x := fun x hx ↦
    hf_nn _ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨G, hGm, hGeq⟩ := antitoneOn_Ioo_aemeasurable hg_anti
  let ν' : Measure ℝ := ν.map (fun x : ℝ ↦ (-1) * x + (a + b))
  have hpre : (fun x : ℝ ↦ (-1) * x + (a + b)) ⁻¹' Set.Ioo a b = Set.Ioo a b := by
    ext x; simp only [Set.mem_preimage, Set.mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hν'_eq : ν' = (volume.restrict (Set.Icc a b)).withDensity
      (fun x ↦ ENNReal.ofReal (g x)) := by
    have h1 : ν = (volume.restrict ((fun x : ℝ ↦ (-1) * x + (a + b)) ⁻¹' Set.Ioo a b)).withDensity
        (fun x ↦ ENNReal.ofReal |(-1 : ℝ)| * G ((-1) * x + (a + b))) := by
      rw [hpre, hν, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      refine withDensity_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_)
      have hx' : (-1) * x + (a + b) ∈ Set.Ioo a b := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      dsimp only; rw [hGeq _ hx', abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
      dsimp only [g]; congr 2; ring
    have h2 : (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (g x)) =
        (volume.restrict (Set.Ioo a b)).withDensity G := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact withDensity_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦
        (hGeq x hx).symm)
    dsimp only [ν']; rw [h1, h2]
    exact map_withDensity_affine (by norm_num) measurableSet_Ioo hGm
  have hmean' : ∫ x, x ∂ν' = (a + b) - ∫ x, x ∂ν := by
    have h := integral_id_map_affine (a := a) (b := b) (c := -1) (d := a + b) ν (by
      rw [hν, withDensity_apply _ measurableSet_Icc.compl,
        Measure.restrict_restrict measurableSet_Icc.compl, Set.compl_inter_self,
        Measure.restrict_empty, lintegral_zero_measure])
    dsimp only [ν']; rw [h]; ring
  refine ⟨⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩, hg_anti, hg_nn, hν'_eq, hmean', ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have h' := h.affine (-1) (a + b)
    rwa [show (-1) * (∫ x, x ∂ν) + (a + b) = ∫ x, x ∂ν' by rw [hmean']; ring] at h'
  · have h' := h.affine (-1) (a + b)
    have hinv : ν'.map (fun x : ℝ ↦ (-1) * x + (a + b)) = ν := by
      dsimp only [ν']; rw [Measure.map_map (by fun_prop) (by fun_prop)]
      convert Measure.map_id; ext x; dsimp only [Function.comp_apply, id_eq]; ring
    rwa [hinv, hmean', show (-1) * ((a + b) - ∫ x, x ∂ν) + (a + b) = ∫ x, x ∂ν by ring] at h'

/-- **Complete mixability of increasing densities on bounded intervals**: if `ν` is a probability
measure on `[a, b]` (`a < b`) with a nonnegative increasing density `f` on `(a, b)` and mean
`∫ x, x ∂ν ≤ b - (b - a) / N` (`2 ≤ N`), then `ν` is `N`-completely mixable at its mean. -/
theorem isCompletelyMixable_of_monotoneOn_density {N : ℕ} (hN : 2 ≤ N) {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ioo a b)) (hf_nn : ∀ x ∈ Set.Ioo a b, 0 ≤ f x)
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν = (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hμ : ∫ x, x ∂ν ≤ b - (b - a) / (N : ℝ)) : IsCompletelyMixable N ν (∫ x, x ∂ν) := by
  obtain ⟨_, hg_anti, hg_nn, hν'_eq, hmean', hiff⟩ :=
    reflect_monotone_density (N := N) hf_mono hf_nn hν
  exact hiff.mpr (isCompletelyMixable_of_antitoneOn_density hN hab hg_anti hg_nn hν'_eq
    (by rw [hmean']; linarith))

/-! ### 4. Corollaries for Scaled Beta, Truncated Exponential, and Truncated Pareto Laws -/

/-- **Exact complete-mixability threshold for scaled `Beta(1, β)`**: for `0 < b`, `0 < β`, and
`2 ≤ N`, `scaledBetaMeasure b β` is `N`-completely mixable at its mean `b / (β + 1)` if and only
if `b / (β + 1) ∈ [b / N, b - b / N]`. -/
theorem isCompletelyMixable_scaledBetaMeasure_iff {b β : ℝ} {N : ℕ} (hb : 0 < b) (hβ : 0 < β)
    (hN : 2 ≤ N) :
    IsCompletelyMixable N (scaledBetaMeasure b β) (b / (β + 1)) ↔
      b / (β + 1) ∈ Set.Icc (b / (N : ℝ)) (b - b / (N : ℝ)) := by
  have _ := isProbabilityMeasureBeta one_pos hβ
  have hβ_eq : betaMeasure 1 β = (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity
      (fun x ↦ ENNReal.ofReal (betaPDFReal 1 β x)) := by
    rw [betaMeasure_eq_withDensity_restrict_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Icc]; rfl
  have hpdf : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      betaPDFReal 1 β t = (ProbabilityTheory.beta 1 β)⁻¹ * (1 - t) ^ (β - 1) := fun t ht ↦ by
    simp [betaPDFReal, ht.1, ht.2, sub_self, Real.rpow_zero]
  have hpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < betaPDFReal 1 β t := fun t ht ↦ by
    rw [hpdf t ht]
    exact mul_pos (inv_pos.mpr (beta_pos one_pos hβ)) (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)
  have hmean : ∫ x, x ∂betaMeasure 1 β = 1 / (β + 1) := by
    rw [integral_id_betaMeasure one_pos hβ, add_comm]
  have haff_iff : IsCompletelyMixable N (scaledBetaMeasure b β) (b / (β + 1)) ↔
      IsCompletelyMixable N (betaMeasure 1 β) (1 / (β + 1)) := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := h.affine b⁻¹ 0
      rw [scaledBetaMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)] at h'
      have hid : (fun x : ℝ ↦ b⁻¹ * x + 0) ∘ (fun x : ℝ ↦ b * x) = id := by
        ext x; dsimp only [Function.comp_apply, id_eq]; rw [add_zero]; field_simp [hb.ne']
      rwa [hid, Measure.map_id, show b⁻¹ * (b / (β + 1)) + 0 = 1 / (β + 1) by
        field_simp [hb.ne']; ring] at h'
    · have h' := h.affine b 0
      rw [show (fun x : ℝ ↦ b * x + 0) = fun x ↦ b * x from funext fun _ ↦ add_zero _,
        show b * (1 / (β + 1)) + 0 = b / (β + 1) by ring] at h'
      rwa [scaledBetaMeasure_def]
  have hIcc_iff : b / (β + 1) ∈ Set.Icc (b / (N : ℝ)) (b - b / (N : ℝ)) ↔
      1 / (β + 1) ∈ Set.Icc (0 + (1 - 0) / (N : ℝ)) (1 - (1 - 0) / (N : ℝ)) := by
    simp only [Set.mem_Icc, zero_add, sub_zero]
    have h1 : b * (1 / (N : ℝ)) = b / (N : ℝ) := by ring
    have h2 : b * (1 / (β + 1)) = b / (β + 1) := by ring
    have h3 : b * (1 - 1 / (N : ℝ)) = b - b / (N : ℝ) := by ring
    exact ⟨fun ⟨hl, hr⟩ ↦ ⟨le_of_mul_le_mul_left (by linarith) hb,
        le_of_mul_le_mul_left (by linarith) hb⟩,
      fun ⟨hl, hr⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩
  rw [haff_iff, hIcc_iff, ← hmean]
  rcases le_or_gt 1 β with hβ1 | hβ1
  · refine isCompletelyMixable_iff_mem_Icc_of_antitoneOn_density hN zero_lt_one ?_ hpos hβ_eq
    intro x hx y hy hxy; rw [hpdf x hx, hpdf y hy]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sub_nonneg.mpr hy.2.le) (by linarith) (by linarith))
      (inv_nonneg.mpr (beta_pos one_pos hβ).le)
  · have hmono : MonotoneOn (betaPDFReal 1 β) (Set.Ioo (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
      rw [hpdf x hx, hpdf y hy]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hy.2) (by linarith) (by linarith))
        (inv_nonneg.mpr (beta_pos one_pos hβ).le)
    obtain ⟨_, hg_anti, _, hν'_eq, hmean', hiff⟩ := reflect_monotone_density (N := N) hmono
      (fun x hx ↦ (hpos x hx).le) hβ_eq
    rw [hiff, isCompletelyMixable_iff_mem_Icc_of_antitoneOn_density hN zero_lt_one hg_anti
      (fun x hx ↦ hpos _ ⟨by linarith [hx.2], by linarith [hx.1]⟩) hν'_eq, hmean']
    simp only [Set.mem_Icc, zero_add, sub_zero]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- **Complete mixability of scaled `Beta(1, β)` laws**: for `0 < b`, `1 ≤ β`, `2 ≤ N`, and
`β + 1 ≤ N`, `scaledBetaMeasure b β` is `N`-completely mixable at its mean `b / (β + 1)`. -/
theorem isCompletelyMixable_scaledBetaMeasure {b β : ℝ} {N : ℕ} (hb : 0 < b) (hβ : 1 ≤ β)
    (hN : 2 ≤ N) (hle : β + 1 ≤ (N : ℝ)) :
    IsCompletelyMixable N (scaledBetaMeasure b β) (b / (β + 1)) := by
  rw [isCompletelyMixable_scaledBetaMeasure_iff hb (by linarith) hN]
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine ⟨div_le_div_of_nonneg_left hb.le (by linarith) hle, ?_⟩
  have h1 : b / (β + 1) ≤ b / 2 := div_le_div_of_nonneg_left hb.le two_pos (by linarith)
  have h2 : b / (N : ℝ) ≤ b / 2 := div_le_div_of_nonneg_left hb.le two_pos hN2
  linarith

/-- **Complete mixability of truncated `Exp(1)`**: for `0 < b`, `2 ≤ N`, and mean
`b / N ≤ ∫ x, x ∂(expMeasure 1)[|Set.Iic b]`, the conditional law `(expMeasure 1)[|Set.Iic b]`
is `N`-completely mixable at its mean. -/
theorem isCompletelyMixable_cond_Iic_expMeasure_one {b : ℝ} {N : ℕ} (hb : 0 < b) (hN : 2 ≤ N)
    (hμ : b / (N : ℝ) ≤ ∫ x, x ∂(expMeasure 1)[|Set.Iic b]) :
    IsCompletelyMixable N ((expMeasure 1)[|Set.Iic b])
      (∫ x, x ∂(expMeasure 1)[|Set.Iic b]) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hZ_lt : expMeasure 1 (Set.Ioi b) < 1 := by
    rw [measure_Ioi_expMeasure one_pos, ite_eq_left hb.le]
    exact ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hZ_pos : 0 < expMeasure 1 (Set.Iic b) := by
    have hcomp : expMeasure 1 (Set.Iic b) + expMeasure 1 (Set.Ioi b) = 1 := by
      rw [← measure_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1 h2) measurableSet_Ioi,
        Set.Iic_union_Ioi, measure_univ]
    by_contra h0
    rw [nonpos_iff_eq_zero.mp (not_lt.mp h0), zero_add] at hcomp; exact hZ_lt.ne hcomp
  have : IsProbabilityMeasure ((expMeasure 1)[|Set.Iic b]) := cond_isProbabilityMeasure hZ_pos.ne'
  let Z : ℝ := (expMeasure 1 (Set.Iic b)).toReal
  have hZ_real : 0 < Z := ENNReal.toReal_pos hZ_pos.ne' (measure_ne_top _ _)
  have hcond_eq : (expMeasure 1)[|Set.Iic b] =
      (volume.restrict (Set.Icc (0 : ℝ) b)).withDensity
        (fun x ↦ ENNReal.ofReal (Z⁻¹ * Real.exp (-x))) := by
    have hmeas : Measurable (exponentialPDF 1) := by
      have : exponentialPDF 1 =
          fun x ↦ ENNReal.ofReal (if 0 ≤ x then 1 * Real.exp (-(1 * x)) else 0) :=
        funext fun x ↦ exponentialPDF_eq 1 x
      rw [this]
      exact ENNReal.measurable_ofReal.comp
        (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const)
    have hZ_eq : (expMeasure 1 (Set.Iic b))⁻¹ = ENNReal.ofReal Z⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hZ_real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [ProbabilityTheory.cond, hZ_eq,
      expMeasure_eq_withDensity_restrict_Ioi, restrict_withDensity measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Set.Iic_inter_Ioi,
      Measure.restrict_congr_set Ioc_ae_eq_Icc, ← withDensity_smul _ hmeas]
    refine withDensity_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ ?_)
    have hexp : exponentialPDF 1 x = ENNReal.ofReal (Real.exp (-x)) := by
      rw [exponentialPDF_eq]; simp [hx.1]
    dsimp only; rw [Pi.smul_apply, smul_eq_mul, hexp,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_real.le)]
  refine isCompletelyMixable_of_antitoneOn_density hN hb
    (fun x _ y _ hxy ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (inv_nonneg.mpr hZ_real.le))
    (fun x _ ↦ mul_nonneg (inv_nonneg.mpr hZ_real.le) (Real.exp_nonneg _)) hcond_eq
    (by simpa using hμ)

/-- **Complete mixability of truncated `Pareto(1, α)`**: for `1 < α`, `1 < b`, `2 ≤ N`, and mean
`1 + (b - 1) / N ≤ ∫ x, x ∂(paretoMeasure 1 α)[|Set.Iic b]`, the conditional law
`(paretoMeasure 1 α)[|Set.Iic b]` is `N`-completely mixable at its mean. -/
theorem isCompletelyMixable_cond_Iic_paretoMeasure_one {α b : ℝ} {N : ℕ} (hα : 1 < α)
    (hb : 1 < b) (hN : 2 ≤ N)
    (hμ : 1 + (b - 1) / (N : ℝ) ≤ ∫ x, x ∂(paretoMeasure 1 α)[|Set.Iic b]) :
    IsCompletelyMixable N ((paretoMeasure 1 α)[|Set.Iic b])
      (∫ x, x ∂(paretoMeasure 1 α)[|Set.Iic b]) := by
  have hα0 : 0 < α := by linarith
  have _ : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure one_pos hα0
  let Z : ℝ := (paretoMeasure 1 α (Set.Iic b)).toReal
  have hZ_real : 0 < Z := by
    have h1 : Z = 1 - (1 / b) ^ α := by
      dsimp only [Z]; rw [← measureReal_def, ← cdf_eq_real, cdf_paretoMeasure_eq one_pos hα0,
        ite_eq_right (not_lt.mpr hb.le)]
    rw [h1, sub_pos]; exact Real.rpow_lt_one (by positivity) ((div_lt_one (by linarith)).mpr hb) hα0
  have hZ_pos : 0 < paretoMeasure 1 α (Set.Iic b) := (ENNReal.toReal_pos_iff.mp hZ_real).1
  have : IsProbabilityMeasure ((paretoMeasure 1 α)[|Set.Iic b]) :=
    cond_isProbabilityMeasure hZ_pos.ne'
  have hcond_eq : (paretoMeasure 1 α)[|Set.Iic b] =
      (volume.restrict (Set.Icc (1 : ℝ) b)).withDensity
        (fun x ↦ ENNReal.ofReal (Z⁻¹ * α * x ^ (-(α + 1)))) := by
    have hpar_Ici : paretoMeasure 1 α =
        (volume.restrict (Set.Ici (1 : ℝ))).withDensity
          (fun x ↦ ENNReal.ofReal (paretoPDFReal 1 α x)) := by
      rw [paretoMeasure_eq_withDensity_ofReal]
      ext s hs
      rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs,
        ← lintegral_indicator hs, ← lintegral_indicator (hs.inter measurableSet_Ici)]
      congr 1; ext x; by_cases hx : x ∈ s
      · by_cases h1 : (1 : ℝ) ≤ x
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_inter hx h1)]
        · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (fun h : x ∈ s ∩ Set.Ici 1 ↦ h1 h.2)]
          simp [paretoPDFReal, h1]
      · rw [Set.indicator_of_notMem hx,
          Set.indicator_of_notMem (fun h : x ∈ s ∩ Set.Ici 1 ↦ hx h.1)]
    have hmeas_par : Measurable (fun x : ℝ ↦ ENNReal.ofReal (paretoPDFReal 1 α x)) :=
      ENNReal.measurable_ofReal.comp (measurable_paretoPDFReal 1 α)
    have hZ_eq : (paretoMeasure 1 α (Set.Iic b))⁻¹ = ENNReal.ofReal Z⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hZ_real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [ProbabilityTheory.cond, hZ_eq, hpar_Ici,
      restrict_withDensity measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Set.Iic_inter_Ici, ← withDensity_smul _ hmeas_par]
    refine withDensity_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ ?_)
    dsimp only; rw [Pi.smul_apply, smul_eq_mul, show paretoPDFReal 1 α x = α * x ^ (-(α + 1)) by
      simp [paretoPDFReal, hx.1],
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_real.le), mul_assoc]
  refine isCompletelyMixable_of_antitoneOn_density hN hb
    (fun x hx y _ hxy ↦ by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)) hα0.le)
        (inv_nonneg.mpr hZ_real.le))
    (fun x hx ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr hZ_real.le) hα0.le)
      (Real.rpow_nonneg (by linarith [hx.1]) _)) hcond_eq hμ

end ProbabilityTheory

end


