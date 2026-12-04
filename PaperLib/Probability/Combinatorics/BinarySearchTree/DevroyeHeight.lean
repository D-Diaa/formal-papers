module

public import PaperLib.Probability.Combinatorics.BinarySearchTree.UniformSplitTree

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Devroye's Height Theorem for Uniform Binary Search Trees

Lower convergence in probability toward Devroye's constant `c*` via supercritical block branching
on the infinite uniform split tree, together with two-sided convergence in probability and `L^p`
(`p ≥ 1`) convergence for `h(T(σ)) / log n`.

## Main declarations

- `ProbabilityTheory.tendsto_uniformMeasure_edgeHeight_bstOfPerm_lt`.
- `ProbabilityTheory.tendsto_uniformMeasure_edgeHeight_bstOfPerm`.
- `ProbabilityTheory.tendsto_Lp_edgeHeight_bstOfPerm`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

section DevroyeHeight

private noncomputable def wordsOfLen (k : ℕ) : Finset (List Bool) :=
  (Finset.univ : Finset (Fin k → Bool)).map ⟨List.ofFn, List.ofFn_injective⟩

private lemma mem_wordsOfLen {k : ℕ} {w : List Bool} : w ∈ wordsOfLen k ↔ w.length = k := by
  simp only [wordsOfLen, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨f, hf⟩ ↦ hf ▸ List.length_ofFn, fun hlen ↦ ?_⟩
  exact ⟨fun i : Fin k ↦ w[i.1]'(by omega),
    List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp⟩

private lemma factorial_le_exp_mul_pow : ∀ L : ℕ, 1 ≤ L →
    (L.factorial : ℝ) ≤ Real.exp 1 * (L : ℝ) * ((L : ℝ) / Real.exp 1) ^ L
  | 0, h => absurd h (by omega)
  | 1, _ => by
    simp only [Nat.factorial_one, Nat.cast_one, mul_one, pow_one, one_div]
    rw [mul_inv_cancel₀ (Real.exp_pos 1).ne']
  | k + 2, _ => by
    have ih := factorial_le_exp_mul_pow (k + 1) (by omega)
    let m := k + 1
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep_ratio : ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) ≤ (Real.exp 1)⁻¹ := by
      have h1 : -(1 / ((m + 1 : ℕ) : ℝ)) + 1 ≤ Real.exp (-(1 / ((m + 1 : ℕ) : ℝ))) :=
        Real.add_one_le_exp _
      have h2 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) = -(1 / ((m + 1 : ℕ) : ℝ)) + 1 := by
        field_simp [hm1_pos.ne']; push_cast; ring
      rw [← h2] at h1
      have hp := pow_le_pow_left₀ (by positivity) h1 (m + 1)
      have hexp : Real.exp (-(1 / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) = (Real.exp 1)⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]
        congr 1; field_simp [hm1_pos.ne']
      rwa [hexp] at hp
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    change ((m + 1).factorial : ℝ) ≤
      Real.exp 1 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)
    rw [hfac]
    calc ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)
        ≤ ((m + 1 : ℕ) : ℝ) * (Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) :=
          mul_le_mul_of_nonneg_left ih hm1_pos.le
      _ = Real.exp 1 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) *
            (Real.exp 1 * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1)) := by
          rw [div_pow, div_pow, div_pow, pow_succ (((m + 1 : ℕ) : ℝ))]
          field_simp [(Real.exp_pos 1).ne', hm1_pos.ne']
          ring
      _ ≤ Real.exp 1 * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc Real.exp 1 * ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1)
              ≤ Real.exp 1 * (Real.exp 1)⁻¹ :=
                mul_le_mul_of_nonneg_left hstep_ratio (Real.exp_pos 1).le
            _ = 1 := mul_inv_cancel₀ (Real.exp_pos 1).ne'
      _ = _ := mul_one _

private def HasGoodChain (L : ℕ) (θ : ℝ) : ℕ → (List Bool → ℝ) → Prop
  | 0, _ => True
  | t + 1, u =>
    ∃ w : Fin L → Bool,
      θ ≤ uniformPathWeight u (List.ofFn w) ∧
        HasGoodChain L θ t (fun y ↦ u (List.ofFn w ++ y))

private lemma measurableSet_hasGoodChain (L : ℕ) (θ : ℝ) :
    ∀ t : ℕ, MeasurableSet {u : List Bool → ℝ | HasGoodChain L θ t u}
  | 0 => MeasurableSet.univ
  | t + 1 => by
    have heq : {u : List Bool → ℝ | HasGoodChain L θ (t + 1) u} =
        ⋃ w : Fin L → Bool,
          {u | θ ≤ uniformPathWeight u (List.ofFn w)} ∩
            ((fun (u : List Bool → ℝ) (y : List Bool) ↦ u (List.ofFn w ++ y)) ⁻¹'
              {v | HasGoodChain L θ t v}) := by
      ext u; simp [HasGoodChain]
    rw [heq]
    exact MeasurableSet.iUnion fun w ↦
      (measurableSet_le measurable_const (measurable_uniformPathWeight (List.ofFn w))).inter
        ((measurable_pi_iff.mpr fun y ↦ measurable_pi_apply (List.ofFn w ++ y))
          (measurableSet_hasGoodChain L θ t))

private lemma exists_word_of_hasGoodChain {L : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) :
    ∀ {t : ℕ} {u : List Bool → ℝ}, (∀ v, u v ∈ Set.Ioo (0 : ℝ) 1) →
      HasGoodChain L θ t u →
      ∃ z : List Bool, z.length = t * L ∧ θ ^ t ≤ uniformPathWeight u z
  | 0, _, _, _ => ⟨[], by simp, by simp [uniformPathWeight]⟩
  | t + 1, u, hu, ⟨w, hw_wt, hw_ch⟩ => by
    obtain ⟨z', hz'_len, hz'_wt⟩ :=
      exists_word_of_hasGoodChain hθ (fun y ↦ hu (List.ofFn w ++ y)) hw_ch
    refine ⟨List.ofFn w ++ z', by simp [hz'_len, Nat.succ_mul, Nat.add_comm], ?_⟩
    rw [uniformPathWeight_append, pow_succ']
    exact mul_le_mul hw_wt hz'_wt (pow_nonneg hθ t) (uniformPathWeight_nonneg hu _)

/-- Lower convergence in probability `ℙ(h(T(σ)) / log n < c* - ε) → 0` as `n → ∞`. -/
theorem tendsto_uniformMeasure_edgeHeight_bstOfPerm_lt
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Equiv.Perm.uniformMeasure (Fin n)).real
      {σ | ((bstOfPerm σ).edgeHeight : ℝ) / Real.log (n : ℝ) < devroyeConstant - ε})
      atTop (𝓝 0) := by
  let c₀ : ℝ := max 2 (devroyeConstant - ε)
  have hc₀_ge2 : 2 ≤ c₀ := le_max_left _ _
  have hc₀_lt : c₀ < devroyeConstant := max_lt two_lt_devroyeConstant (by linarith)
  let c₁ : ℝ := (c₀ + devroyeConstant) / 2
  have hc₁_gt : c₀ < c₁ := by dsimp [c₁]; linarith
  have hc₁_lt : c₁ < devroyeConstant := by dsimp [c₁]; linarith
  have hc₁_ge2 : 2 ≤ c₁ := hc₀_ge2.trans hc₁_gt.le
  have hc₁_pos : 0 < c₁ := by linarith
  let ρ : ℝ := 2 * Real.exp (1 - 1 / c₁) / c₁
  have hρ_gt1 : 1 < ρ := two_mul_exp_one_sub_inv_div_gt_one hc₁_ge2 hc₁_lt
  have hex_L : ∃ L : ℕ, 1 ≤ L ∧ 2 < ρ ^ L / (Real.exp 1 * (L : ℝ)) := by
    let δ : ℝ := ρ - 1
    have hδ : 0 < δ := sub_pos.mpr hρ_gt1
    have hquad : ∀ k : ℕ, 1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 ≤ ρ ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
          rcases k with _ | k'
          · simp
          · exact mul_nonneg (by positivity) (by push_cast; linarith)
        have hrem : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 3 :=
          mul_nonneg (div_nonneg hk_nn zero_le_two) (pow_nonneg hδ.le 3)
        calc 1 + ((k + 1 : ℕ) : ℝ) * δ +
              ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2 * δ ^ 2
            ≤ (1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2) * (1 + δ) := by
              have hexp : (1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2) * (1 + δ) =
                  (1 + ((k + 1 : ℕ) : ℝ) * δ +
                    ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) - 1) / 2 * δ ^ 2) +
                    (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 3 := by
                push_cast; ring
              linarith
          _ ≤ ρ ^ k * (1 + δ) := mul_le_mul_of_nonneg_right ih (by positivity)
          _ = ρ ^ (k + 1) := by rw [pow_succ, show 1 + δ = ρ by dsimp [δ]; ring]
    let L : ℕ := max 2 (⌈4 * Real.exp 1 / δ ^ 2⌉₊ + 2)
    have hL1 : 1 ≤ L := by omega
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
    refine ⟨L, hL1, (lt_div_iff₀ (mul_pos (Real.exp_pos 1) hL_pos)).mpr ?_⟩
    have hLm1 : 4 * Real.exp 1 / δ ^ 2 + 1 ≤ (L : ℝ) - 1 := by
      have hge : ⌈4 * Real.exp 1 / δ ^ 2⌉₊ + 2 ≤ L := le_max_right _ _
      have hc : 4 * Real.exp 1 / δ ^ 2 ≤ (⌈4 * Real.exp 1 / δ ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have hge' : (⌈4 * Real.exp 1 / δ ^ 2⌉₊ : ℝ) + 2 ≤ (L : ℝ) := by exact_mod_cast hge
      linarith
    have h1 : (L : ℝ) * (2 * Real.exp 1 + δ ^ 2 / 2) ≤
        (L : ℝ) * ((L : ℝ) - 1) / 2 * δ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hLm1 (show 0 ≤ (L : ℝ) * (δ ^ 2 / 2) by positivity)
      have hrew : (L : ℝ) * (δ ^ 2 / 2) * (4 * Real.exp 1 / δ ^ 2 + 1) =
          (L : ℝ) * (2 * Real.exp 1 + δ ^ 2 / 2) := by field_simp [hδ.ne']; ring
      linarith
    have hqL := hquad L
    nlinarith [Real.exp_pos 1, pow_pos hδ 2]
  obtain ⟨L, hL1, hL_gt2⟩ := hex_L
  let θ : ℝ := Real.exp (-(L : ℝ) / c₁)
  have hθ_nn : 0 ≤ θ := (Real.exp_pos _).le
  -- Good block subset A(u) ⊆ (Fin L → Bool)
  let goodSet (u : List Bool → ℝ) : Finset (Fin L → Bool) := by
    classical exact Finset.univ.filter fun w ↦ θ ≤ uniformPathWeight u (List.ofFn w)
  have h_mean_gt2 : 2 < ∑ w : Fin L → Bool,
      uniformSplitSpaceMeasure.real {u | θ ≤ uniformPathWeight u (List.ofFn w)} := by
    have hterm : ∀ w : Fin L → Bool,
        ((Real.exp (1 - 1 / c₁) / c₁) ^ L) / (Real.exp 1 * (L : ℝ)) ≤
          uniformSplitSpaceMeasure.real {u | θ ≤ uniformPathWeight u (List.ofFn w)} := by
      intro w
      have hpw := uniformSplitSpaceMeasure_uniformPathWeight_ge (List.ofFn w)
        (a := (L : ℝ) / c₁) (by positivity)
      rw [List.length_ofFn, show -((L : ℝ) / c₁) = -(L : ℝ) / c₁ by ring] at hpw
      refine le_trans ?_ hpw
      have hfac := factorial_le_exp_mul_pow L hL1
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
      have hden_pos : 0 < (L.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos L)
      refine (div_le_div_of_nonneg_left (by positivity) hden_pos hfac).trans_eq' ?_
      have hexpL : Real.exp (-(L : ℝ) / c₁) = (Real.exp (-1 / c₁)) ^ L := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      have he1 : Real.exp (1 - 1 / c₁) = Real.exp 1 * Real.exp (-1 / c₁) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexpL, he1]
      generalize c₁ = C at hc₁_pos ⊢
      rw [div_pow, div_pow, div_pow, mul_pow]
      field_simp [hL_pos.ne', (Real.exp_pos 1).ne', hc₁_pos.ne']
    refine lt_of_lt_of_le hL_gt2 ?_
    refine le_trans ?_ (Finset.sum_le_sum fun w _ ↦ hterm w)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    push_cast
    apply le_of_eq
    rw [← mul_div_assoc, ← mul_pow]
    congr 2
    dsimp [ρ]
    ring
  -- Probability generating function G(s) of |goodSet u|
  classical
  let pA (A : Finset (Fin L → Bool)) : ℝ :=
    uniformSplitSpaceMeasure.real {u | goodSet u = A}
  have hgoodSet_meas (A : Finset (Fin L → Bool)) :
      MeasurableSet {u : List Bool → ℝ | goodSet u = A} := by
    have heq : {u : List Bool → ℝ | goodSet u = A} =
        (⋂ w ∈ A, {u | θ ≤ uniformPathWeight u (List.ofFn w)}) ∩
          (⋂ w ∈ Aᶜ, {u | θ ≤ uniformPathWeight u (List.ofFn w)}ᶜ) := by
      ext u
      simp only [goodSet, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_inter_iff, mem_iInter, mem_ofPred, Finset.mem_compl, mem_compl_iff]
      exact ⟨fun h ↦ ⟨fun w hw ↦ (h w).mpr hw, fun w hw hle ↦ hw ((h w).mp hle)⟩,
        fun ⟨h1, h2⟩ w ↦ ⟨fun hle ↦ by by_contra hna; exact h2 w hna hle, h1 w⟩⟩
    rw [heq]
    exact (Finset.measurableSet_biInter _ fun w _ ↦
      measurableSet_le measurable_const (measurable_uniformPathWeight _)).inter
      (Finset.measurableSet_biInter _ fun w _ ↦
        (measurableSet_le measurable_const (measurable_uniformPathWeight _)).compl)
  let G (s : ℝ) : ℝ := ∑ A : Finset (Fin L → Bool), pA A * s ^ A.card
  have hpA_sum : ∑ A : Finset (Fin L → Bool), pA A = 1 := by
    have huniv : (⋃ A ∈ (Finset.univ : Finset (Finset (Fin L → Bool))),
        {u : List Bool → ℝ | goodSet u = A}) = Set.univ := by ext u; simp
    have hdisj : Set.PairwiseDisjoint
        ((Finset.univ : Finset (Finset (Fin L → Bool))) : Set (Finset (Fin L → Bool)))
        (fun A ↦ {u : List Bool → ℝ | goodSet u = A}) := by
      intro A₁ _ A₂ _ hne
      rw [Function.onFun, disjoint_left]; intro u h1 h2; exact hne (h1.symm.trans h2)
    have hm := congrArg ENNReal.toReal
      (measure_biUnion_finset (μ := uniformSplitSpaceMeasure) hdisj fun A _ ↦ hgoodSet_meas A)
    rw [huniv, measure_univ, ENNReal.toReal_one,
      ENNReal.toReal_sum fun A _ ↦ measure_ne_top _ _] at hm
    exact hm.symm
  have hG1 : G 1 = 1 := by simp [G, hpA_sum]
  have hG_deriv : HasDerivAt G
      (∑ A : Finset (Fin L → Bool), pA A * (A.card : ℝ)) 1 := by
    have hd : ∀ A : Finset (Fin L → Bool),
        HasDerivAt (fun s : ℝ ↦ pA A * s ^ A.card) (pA A * (A.card : ℝ)) 1 := fun A ↦
      ((hasDerivAt_pow A.card (1 : ℝ)).const_mul (pA A)).congr_deriv (by simp)
    exact HasDerivAt.fun_sum fun A _ ↦ hd A
  have hmean_eq : ∑ A : Finset (Fin L → Bool), pA A * (A.card : ℝ) =
      ∑ w : Fin L → Bool,
        uniformSplitSpaceMeasure.real {u | θ ≤ uniformPathWeight u (List.ofFn w)} := by
    have hcard_sum : ∀ A : Finset (Fin L → Bool),
        (A.card : ℝ) = ∑ w : Fin L → Bool, if w ∈ A then (1 : ℝ) else 0 := fun A ↦ by
      simp
    simp_rw [hcard_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have heq_set : {u : List Bool → ℝ | θ ≤ uniformPathWeight u (List.ofFn w)} =
        ⋃ A ∈ Finset.univ.filter (fun A : Finset (Fin L → Bool) ↦ w ∈ A),
          {u | goodSet u = A} := by
      ext u
      simp only [mem_ofPred, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        exists_prop]
      exact ⟨fun hw ↦ ⟨goodSet u, by simp [goodSet, hw], rfl⟩,
        fun ⟨A, hwA, huA⟩ ↦ by subst huA; simpa [goodSet] using hwA⟩
    have hdisj : Set.PairwiseDisjoint
        ((Finset.univ.filter (fun A : Finset (Fin L → Bool) ↦ w ∈ A)) : Set _)
        (fun A ↦ {u : List Bool → ℝ | goodSet u = A}) := by
      intro A₁ _ A₂ _ hne
      rw [Function.onFun, disjoint_left]; intro u h1 h2; exact hne (h1.symm.trans h2)
    have hm := congrArg ENNReal.toReal
      (measure_biUnion_finset (μ := uniformSplitSpaceMeasure) hdisj fun A _ ↦ hgoodSet_meas A)
    rw [← heq_set, ENNReal.toReal_sum fun A _ ↦ measure_ne_top _ _] at hm
    simp only [← measureReal_def] at hm
    rw [hm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hw : w ∈ A <;> simp [pA, hw]
  have hslope_gt1 : 1 < ∑ A : Finset (Fin L → Bool), pA A * (A.card : ℝ) := by
    linarith [hmean_eq, h_mean_gt2]
  have hex_s₀ : ∃ s₀ ∈ Set.Ioo (0 : ℝ) 1, G s₀ ≤ s₀ := by
    have hd_sub : HasDerivAt (fun s : ℝ ↦ G s - s)
        ((∑ A, pA A * (A.card : ℝ)) - 1) 1 := hG_deriv.fun_sub (hasDerivAt_id 1)
    have hd_pos : 0 < (∑ A, pA A * (A.card : ℝ)) - 1 := by linarith
    have htend := hd_sub.tendsto_slope_zero_left
    obtain ⟨δ_s, hδ_s, hlt_sl⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend
      (((∑ A, pA A * (A.card : ℝ)) - 1) / 2) (by positivity)
    let h_step := min (1 / 2 : ℝ) (δ_s / 2)
    have hh_pos : 0 < h_step := lt_min (by norm_num) (by positivity)
    have hh_mem : -h_step ∈ Set.Iio (0 : ℝ) := by simp [hh_pos]
    have hh_dist : dist (-h_step) 0 < δ_s := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hh_pos]
      exact (min_le_right _ _).trans_lt (by linarith)
    have hsl := hlt_sl hh_mem hh_dist
    rw [Real.dist_eq] at hsl
    have hsl_pos : 0 < (-h_step)⁻¹ • ((G (1 + -h_step) - (1 + -h_step)) - (G 1 - 1)) := by
      linarith [(abs_lt.mp hsl).1]
    rw [hG1, sub_self, sub_zero, smul_eq_mul] at hsl_pos
    have hneg_inv : (-h_step)⁻¹ < 0 := inv_lt_zero.mpr (neg_lt_zero.mpr hh_pos)
    have hdiff_neg : G (1 - h_step) - (1 - h_step) < 0 := by
      by_contra hnn
      push Not at hnn
      have : (-h_step)⁻¹ * (G (1 - h_step) - (1 - h_step)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg_inv.le hnn
      have h1sub : 1 + -h_step = 1 - h_step := by ring
      rw [h1sub] at hsl_pos
      linarith
    exact ⟨1 - h_step,
      ⟨by linarith [min_le_left (1 / 2 : ℝ) (δ_s / 2)], by linarith⟩, by linarith⟩
  obtain ⟨s₀, ⟨hs₀_pos, hs₀_lt1⟩, hs₀_G⟩ := hex_s₀
  -- Galton-Watson extinction bound: ℙ(¬ HasGoodChain L θ t u) ≤ s₀ for all t
  have hbad_le_s₀ : ∀ t : ℕ,
      uniformSplitSpaceMeasure.real {u | ¬ HasGoodChain L θ t u} ≤ s₀ := by
    intro t
    induction t with
    | zero => simp [HasGoodChain, hs₀_pos.le]
    | succ t iht =>
      let PrefT := (k : Fin L) × (Fin k.1 → Bool)
      let goodPref (f : PrefT → ℝ) : Finset (Fin L → Bool) :=
        Finset.univ.filter fun w ↦
          θ ≤ uniformPathWeight
            (fun v ↦ if hv : v.length < L then f ⟨⟨v.length, hv⟩, fun i ↦ v[i.1]'i.2⟩ else 0)
            (List.ofFn w)
      have hgoodPref_eq : ∀ u : List Bool → ℝ,
          goodPref (fun p : PrefT ↦ u (List.ofFn p.2)) = goodSet u := by
        intro u
        ext w
        simp only [goodPref, goodSet, Finset.mem_filter, Finset.mem_univ, true_and]
        have hcongr : uniformPathWeight
            (fun v ↦ if hv : v.length < L then
              u (List.ofFn fun i : Fin v.length ↦ v[i.1]'i.2) else 0)
            (List.ofFn w) = uniformPathWeight u (List.ofFn w) := by
          refine uniformPathWeight_congr fun v hv ↦ ?_
          rw [List.length_ofFn] at hv
          simp only [hv, ↓reduceDIte]
          congr 1
          exact List.ext_getElem (by simp) fun i _ _ ↦ by simp
        rw [hcongr]
      let Ψ : (List Bool → ℝ) → (PrefT → ℝ) × ((Fin L → Bool) → List Bool → ℝ) :=
        fun u ↦ ((fun p : PrefT ↦ u (List.ofFn p.2)),
          (fun (w : Fin L → Bool) (y : List Bool) ↦ u (List.ofFn w ++ y)))
      let BadSub : Set (List Bool → ℝ) := {v | ¬ HasGoodChain L θ t v}
      have hBadSub_meas : MeasurableSet BadSub := (measurableSet_hasGoodChain L θ t).compl
      let B_prod : Set ((PrefT → ℝ) × ((Fin L → Bool) → List Bool → ℝ)) :=
        ⋃ A : Finset (Fin L → Bool),
          {f | goodPref f = A} ×ˢ Set.pi (A : Set (Fin L → Bool)) (fun _ ↦ BadSub)
      have hpre_bad : {u | ¬ HasGoodChain L θ (t + 1) u} = Ψ ⁻¹' B_prod := by
        ext u
        simp only [mem_ofPred, HasGoodChain, not_exists, not_and, mem_preimage, B_prod,
          mem_iUnion, mem_prod, Set.mem_pi, Finset.mem_coe, Ψ, hgoodPref_eq]
        exact ⟨fun h ↦ ⟨goodSet u, rfl, fun w hw ↦
            h w (Finset.mem_filter.mp hw).2⟩,
          fun ⟨A, hA, hsub⟩ w hw ↦ hsub w (hA ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)⟩
      have hgp_meas (A : Finset (Fin L → Bool)) :
          MeasurableSet {f : PrefT → ℝ | goodPref f = A} := by
        let liftF : (PrefT → ℝ) → (List Bool → ℝ) := fun f v ↦
          if hv : v.length < L then f ⟨⟨v.length, hv⟩, fun i ↦ v[i.1]'i.2⟩ else 0
        have hlift_meas : Measurable liftF := by
          refine measurable_pi_iff.mpr fun v ↦ ?_
          dsimp [liftF]
          by_cases hv : v.length < L
          · simp only [hv, ↓reduceDIte]
            exact measurable_pi_apply _
          · simp only [hv, ↓reduceDIte]
            exact measurable_const
        have : {f : PrefT → ℝ | goodPref f = A} = liftF ⁻¹' {u | goodSet u = A} := by
          ext f; simp [goodPref, goodSet, liftF]
        rw [this]
        exact hlift_meas (hgoodSet_meas A)
      have hB_meas : MeasurableSet B_prod :=
        MeasurableSet.iUnion fun A ↦
          (hgp_meas A).prod (MeasurableSet.pi A.countable_toSet fun _ _ ↦ hBadSub_meas)
      have hB_disj : Pairwise (Function.onFun Disjoint fun A : Finset (Fin L → Bool) ↦
          {f : PrefT → ℝ | goodPref f = A} ×ˢ
            Set.pi (A : Set (Fin L → Bool)) (fun _ ↦ BadSub)) := by
        intro A₁ A₂ hne
        simp only [Function.onFun, Set.disjoint_left]
        intro p hp1 hp2
        exact hne (hp1.1.symm.trans hp2.1)
      have hprob_eq : uniformSplitSpaceMeasure (Ψ ⁻¹' B_prod) =
          ((Measure.pi fun _ : PrefT ↦ uniformSplitUnitMeasure).prod
            (Measure.pi fun _ : Fin L → Bool ↦ uniformSplitSpaceMeasure)) B_prod := by
        rw [← map_blockSplit_uniformSplitSpaceMeasure L, Measure.map_apply (by fun_prop) hB_meas]
      have hpA_pref (A : Finset (Fin L → Bool)) :
          (Measure.pi fun _ : PrefT ↦ uniformSplitUnitMeasure).real
            {f | goodPref f = A} = pA A := by
        have hfst : uniformSplitSpaceMeasure.map
            (fun u : List Bool → ℝ ↦ fun p : PrefT ↦ u (List.ofFn p.2)) =
            Measure.pi fun _ : PrefT ↦ uniformSplitUnitMeasure := by
          have := congrArg (fun ν ↦ ν.map Prod.fst) (map_blockSplit_uniformSplitSpaceMeasure L)
          rw [Measure.map_map measurable_fst (by fun_prop), Measure.map_fst_prod,
            measure_univ, one_smul] at this
          exact this
        rw [← hfst, map_measureReal_apply (by fun_prop) (hgp_meas A)]
        dsimp [pA]
        congr 1; ext u; simp [hgoodPref_eq]
      have hpi_sub (A : Finset (Fin L → Bool)) :
          (Measure.pi fun _ : Fin L → Bool ↦ uniformSplitSpaceMeasure).real
            (Set.pi (A : Set (Fin L → Bool)) (fun _ ↦ BadSub)) =
            (uniformSplitSpaceMeasure.real BadSub) ^ A.card := by
        rw [← Measure.infinitePi_eq_pi _, measureReal_def,
          Measure.infinitePi_pi _ (fun _ _ ↦ hBadSub_meas), ENNReal.toReal_prod]
        simp [measureReal_def]
      rw [hpre_bad, measureReal_def, hprob_eq,
        measure_iUnion hB_disj fun A ↦
          (hgp_meas A).prod (MeasurableSet.pi A.countable_toSet fun _ _ ↦ hBadSub_meas),
        tsum_fintype, ENNReal.toReal_sum fun A _ ↦ measure_ne_top _ _]
      simp only [Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, hpA_pref, hpi_sub]
      refine (Finset.sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ measureReal_nonneg iht A.card) measureReal_nonneg).trans hs₀_G
  -- Conclude convergence to 0 via Metric.tendsto_atTop
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hpow_tendsto : Tendsto (fun m : ℕ ↦ s₀ ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hs₀_pos.le hs₀_lt1
  have h2pow_tendsto : Tendsto (fun r : ℕ ↦ (2 : ℕ) ^ r) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two
  obtain ⟨r, hr_s₀⟩ := eventually_atTop.mp
    ((hpow_tendsto.comp h2pow_tendsto).eventually (gt_mem_nhds (half_pos hδ)))
  dsimp at hr_s₀
  -- Choose η > 0 so that ℙ(∃ v ∈ wordsOfLen r, W(u, v) < η) < δ / 2
  let smallWt (m : ℕ) : Set (List Bool → ℝ) :=
    {u | ∃ v ∈ wordsOfLen r, uniformPathWeight u v < 1 / ((m : ℝ) + 1)}
  have hsmall_meas (m : ℕ) : MeasurableSet (smallWt m) := by
    have heq : smallWt m =
        ⋃ v ∈ wordsOfLen r, {u | uniformPathWeight u v < 1 / ((m : ℝ) + 1)} := by
      ext u; simp [smallWt]
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun v _ ↦
      measurableSet_lt (measurable_uniformPathWeight v) measurable_const
  have hsmall_inter : uniformSplitSpaceMeasure (⋂ m : ℕ, smallWt m) = 0 := by
    refine measure_mono_null (t := {u | ∀ v, u v ∈ Set.Ioo (0 : ℝ) 1}ᶜ) (fun u hu huIoo ↦ ?_)
      (ae_iff.mp ae_mem_Ioo_uniformSplitSpaceMeasure)
    have hne : (wordsOfLen r).Nonempty := ⟨List.replicate r false, by simp [mem_wordsOfLen]⟩
    obtain ⟨v₀, hv₀, hmin⟩ := (wordsOfLen r).exists_min_image (uniformPathWeight u) hne
    have hv₀_pos : 0 < uniformPathWeight u v₀ := uniformPathWeight_pos huIoo v₀
    obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / uniformPathWeight u v₀)
    obtain ⟨v₁, hv₁, hlt⟩ := mem_iInter.mp hu m₀
    have hle := hmin v₁ hv₁
    have h1 : 1 / ((m₀ : ℝ) + 1) < uniformPathWeight u v₀ := by
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hv₀_pos).mp hm₀
      linarith
    linarith
  have hsmall_tendsto :
      Tendsto (fun m : ℕ ↦ uniformSplitSpaceMeasure.real (smallWt m)) atTop (𝓝 0) := by
    have hlim := tendsto_measure_iInter_atTop (μ := uniformSplitSpaceMeasure)
      (fun m ↦ (hsmall_meas m).nullMeasurableSet)
      (fun a b hab u ⟨v, hv, hlt⟩ ↦ ⟨v, hv, hlt.trans_le
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1))⟩)
      ⟨0, measure_ne_top _ _⟩
    rw [Function.comp_def, hsmall_inter] at hlim
    simpa [Measure.real, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  obtain ⟨m_η, hm_η⟩ := eventually_atTop.mp (hsmall_tendsto.eventually (gt_mem_nhds (half_pos hδ)))
  let η : ℝ := 1 / ((m_η : ℝ) + 1)
  have hη_pos : 0 < η := by positivity
  -- Choose N₀ large enough so (k_n + 1) / (η * n) ≤ exp(-t_n * L / c₁)
  let α : ℝ := 1 - c₀ / c₁
  have hα_pos : 0 < α := sub_pos.mpr ((div_lt_one hc₁_pos).mpr hc₁_gt)
  have hdecay : Tendsto (fun n : ℕ ↦ (c₀ * Real.log (n : ℝ) + 2) / (n : ℝ) ^ α) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ α) atTop (𝓝 0) := by
      exact (isLittleO_log_rpow_atTop hα_pos).tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ ↦ (c₀ * Real.log x + 2) / x ^ α) atTop (𝓝 0) := by
      have hrew : (fun x : ℝ ↦ (c₀ * Real.log x + 2) / x ^ α) =ᶠ[atTop]
          fun x ↦ c₀ * (Real.log x / x ^ α) + 2 * (x ^ α)⁻¹ := by
        filter_upwards [eventually_gt_atTop 0] with x _
        ring
      have hinv : Tendsto (fun x : ℝ ↦ (x ^ α)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hα_pos)
      have hsum_lim := (h1.const_mul c₀).add (hinv.const_mul 2)
      rw [mul_zero, mul_zero, add_zero] at hsum_lim
      exact hsum_lim.congr' hrew.symm
    exact h2.comp tendsto_natCast_atTop_atTop
  have hthresh_pos : 0 < η * Real.exp (-((1 + (L : ℝ)) / c₁)) := by positivity
  have hlog_atTop : Tendsto (fun n : ℕ ↦ c₀ * Real.log (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by linarith) (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 2).and
      ((hlog_atTop.eventually_ge_atTop (r : ℝ)).and
        (hdecay.eventually (gt_mem_nhds hthresh_pos))))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hn2, hkr_real, hdec_n⟩ := hN₀ n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let k_n : ℕ := ⌈c₀ * Real.log (n : ℝ)⌉₊
  have hk_n1 : 1 ≤ k_n := Nat.ceil_pos.mpr (by positivity)
  have hkr : r ≤ k_n := Nat.cast_le.mp (hkr_real.trans (Nat.le_ceil _))
  -- Event inclusion on Perm (Fin n)
  have hsub_perm :
      {σ : Equiv.Perm (Fin n) |
        ((bstOfPerm σ).edgeHeight : ℝ) / Real.log (n : ℝ) < devroyeConstant - ε} ⊆
      {σ | ∀ w ∈ wordsOfLen k_n, (bstOfPerm σ).subtreeCount w = 0} := by
    intro σ hσ w hw
    have hlt_c₀ : ((bstOfPerm σ).edgeHeight : ℝ) / Real.log (n : ℝ) < c₀ :=
      lt_of_lt_of_le hσ (le_max_right _ _)
    have hlt_kn : (bstOfPerm σ).edgeHeight < k_n := by
      have h1 : ((bstOfPerm σ).edgeHeight : ℝ) < c₀ * Real.log (n : ℝ) :=
        (div_lt_iff₀ hlog_pos).mp hlt_c₀
      have h2 := h1.trans_le (Nat.le_ceil _)
      exact_mod_cast h2
    by_contra hne0
    have hdom := BinaryTree.pos_subtreeCount_iff.mp (Nat.pos_of_ne_zero hne0)
    have hge := (BinaryTree.le_edgeHeight_iff_exists_wordDom hk_n1).mpr
      ⟨w, hdom, mem_wordsOfLen.mp hw⟩
    omega
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  refine lt_of_le_of_lt
    ((measureReal_mono hsub_perm (measure_ne_top _ _)).trans_eq
      (by simp_rw [mem_wordsOfLen]
          exact uniformMeasure_subtreeCount_bstOfPerm_eq_zero_eq_uniformSplitSpace k_n n)) ?_
  -- Bound split-tree zero-level probability by smallWt m_η ∪ all-subtrees-bad at depth r
  let t_n : ℕ := (k_n - r) / L + 1
  let allBadR : Set (List Bool → ℝ) :=
    {u | ∀ w : Fin r → Bool, ¬ HasGoodChain L θ t_n (fun y ↦ u (List.ofFn w ++ y))}
  have hallBadR_le : uniformSplitSpaceMeasure.real allBadR ≤ s₀ ^ (2 ^ r) := by
    let Ψ_r : (List Bool → ℝ) →
        ((k : Fin r) × (Fin k.1 → Bool) → ℝ) × ((Fin r → Bool) → List Bool → ℝ) :=
      fun u ↦ ((fun p ↦ u (List.ofFn p.2)),
        (fun (w : Fin r → Bool) (y : List Bool) ↦ u (List.ofFn w ++ y)))
    have hsnd : uniformSplitSpaceMeasure.map (Prod.snd ∘ Ψ_r) =
        Measure.pi fun _ : Fin r → Bool ↦ uniformSplitSpaceMeasure := by
      rw [← Measure.map_map measurable_snd (by fun_prop), map_blockSplit_uniformSplitSpaceMeasure r,
        Measure.map_snd_prod, measure_univ, one_smul]
    let BadT : Set (List Bool → ℝ) := {v | ¬ HasGoodChain L θ t_n v}
    have hBadT_m : MeasurableSet BadT := (measurableSet_hasGoodChain L θ t_n).compl
    have hpre : allBadR = (Prod.snd ∘ Ψ_r) ⁻¹' Set.pi Set.univ (fun _ ↦ BadT) := by
      ext u; simp [allBadR, BadT, Ψ_r]
    rw [hpre, ← map_measureReal_apply (by fun_prop)
      (MeasurableSet.pi (Set.countable_univ) fun _ _ ↦ hBadT_m), hsnd,
      ← Measure.infinitePi_eq_pi _, measureReal_def,
      Measure.infinitePi_pi_univ _ (fun _ ↦ hBadT_m), tprod_fintype, ENNReal.toReal_prod]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, ← measureReal_def]
    exact pow_le_pow_left₀ measureReal_nonneg (hbad_le_s₀ t_n) _
  have hcover : {u : List Bool → ℝ | ∀ w ∈ wordsOfLen k_n, uniformSplitCount n u w = 0} ⊆
      {u | ∀ v, u v ∈ Set.Ioo (0 : ℝ) 1}ᶜ ∪ smallWt m_η ∪ allBadR := by
    intro u hu0
    by_contra hgood
    simp only [mem_union, mem_compl_iff, not_or, Classical.not_not] at hgood
    obtain ⟨⟨huIoo, hnot_small⟩, hnot_allBad⟩ := hgood
    simp only [allBadR, mem_ofPred, not_forall, Classical.not_not] at hnot_allBad
    obtain ⟨w_r, hgood_wr⟩ := hnot_allBad
    have hv_ge_η : η ≤ uniformPathWeight u (List.ofFn w_r) := by
      by_contra hlt
      exact hnot_small ⟨List.ofFn w_r, mem_wordsOfLen.mpr List.length_ofFn, not_le.mp hlt⟩
    obtain ⟨z, hz_len, hz_wt⟩ :=
      exists_word_of_hasGoodChain hθ_nn (fun y ↦ huIoo (List.ofFn w_r ++ y)) hgood_wr
    let full := List.ofFn w_r ++ z
    have hkn_le_full : k_n ≤ full.length := by
      have hdiv : k_n - r < ((k_n - r) / L + 1) * L := by
        rw [Nat.mul_comm]
        exact Nat.lt_mul_div_succ (k_n - r) (show 0 < L by omega)
      simp only [full, List.length_append, List.length_ofFn, hz_len, t_n]
      omega
    let w_fin := full.take k_n
    have hw_fin_len : w_fin ∈ wordsOfLen k_n :=
      mem_wordsOfLen.mpr (by rw [List.length_take, min_eq_left hkn_le_full])
    have hw_fin_wt : η * Real.exp (-((t_n : ℝ) * (L : ℝ)) / c₁) ≤ uniformPathWeight u w_fin := by
      refine le_trans ?_ (uniformPathWeight_take_ge huIoo full k_n)
      rw [show full = List.ofFn w_r ++ z from rfl, uniformPathWeight_append]
      have hpow_θ : θ ^ t_n = Real.exp (-((t_n : ℝ) * (L : ℝ)) / c₁) := by
        dsimp [θ]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [← hpow_θ]
      exact mul_le_mul hv_ge_η hz_wt (pow_nonneg hθ_nn t_n) (hη_pos.le.trans hv_ge_η)
    -- Arithmetic lower bound n * uniformPathWeight u w_fin - k_n ≥ 1
    have hkn_le : (k_n : ℝ) ≤ c₀ * Real.log (n : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have htnL_le : (t_n : ℝ) * (L : ℝ) ≤ c₀ * Real.log (n : ℝ) + 1 + (L : ℝ) := by
      have hdiv_le : ((k_n - r) / L) * L ≤ k_n - r := Nat.div_mul_le_self _ _
      have h1 : t_n * L ≤ k_n + L := by
        dsimp [t_n]; rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : ((t_n : ℝ) * (L : ℝ)) ≤ (k_n : ℝ) + (L : ℝ) := by exact_mod_cast h1
      linarith
    have hexp_ge : Real.exp (-((1 + (L : ℝ)) / c₁)) * (n : ℝ) ^ (-(c₀ / c₁)) ≤
        Real.exp (-((t_n : ℝ) * (L : ℝ)) / c₁) := by
      rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add, Real.exp_le_exp]
      have hdiv := div_le_div_of_nonneg_right htnL_le hc₁_pos.le
      have h1 : -((t_n : ℝ) * (L : ℝ)) / c₁ = -(((t_n : ℝ) * (L : ℝ)) / c₁) := neg_div _ _
      have h2 : -((1 + (L : ℝ)) / c₁) + Real.log (n : ℝ) * -(c₀ / c₁) =
          -((c₀ * Real.log (n : ℝ) + 1 + (L : ℝ)) / c₁) := by ring
      linarith
    have hprod_ge : ((k_n : ℝ) + 1) ≤ (n : ℝ) * uniformPathWeight u w_fin := by
      have h1 : ((k_n : ℝ) + 1) / (n : ℝ) ^ α < η * Real.exp (-((1 + (L : ℝ)) / c₁)) := by
        refine lt_of_le_of_lt ?_ hdec_n
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        linarith
      have h2 : (k_n : ℝ) + 1 ≤
          (n : ℝ) * (η * (Real.exp (-((1 + (L : ℝ)) / c₁)) * (n : ℝ) ^ (-(c₀ / c₁)))) := by
        have halg : (n : ℝ) ^ α * (Real.exp (-((1 + (L : ℝ)) / c₁))) * η =
            (n : ℝ) * (η * (Real.exp (-((1 + (L : ℝ)) / c₁)) * (n : ℝ) ^ (-(c₀ / c₁)))) := by
          have hn_split : (n : ℝ) * (n : ℝ) ^ (-(c₀ / c₁)) = (n : ℝ) ^ α := by
            calc (n : ℝ) * (n : ℝ) ^ (-(c₀ / c₁))
                = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(c₀ / c₁)) := by rw [Real.rpow_one]
              _ = (n : ℝ) ^ (1 + -(c₀ / c₁)) := (Real.rpow_add hn_pos _ _).symm
              _ = (n : ℝ) ^ α := by congr 1
          linarith [congrArg (fun z ↦ z * (Real.exp (-((1 + (L : ℝ)) / c₁)) * η)) hn_split]
        have := (div_lt_iff₀ (by positivity : 0 < (n : ℝ) ^ α)).mp h1
        linarith
      refine h2.trans ?_
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hexp_ge hη_pos.le).trans hw_fin_wt) hn_pos.le
    have hsc := uniformSplitCount_ge_sub_length huIoo w_fin n
    rw [mem_wordsOfLen.mp hw_fin_len] at hsc
    have hsc0 : uniformSplitCount n u w_fin = 0 := hu0 w_fin hw_fin_len
    rw [hsc0, Nat.cast_zero] at hsc
    linarith
  have hnull_Ioo : uniformSplitSpaceMeasure.real {u | ∀ v, u v ∈ Set.Ioo (0 : ℝ) 1}ᶜ = 0 := by
    have h0 : uniformSplitSpaceMeasure {u | ∀ v, u v ∈ Set.Ioo (0 : ℝ) 1}ᶜ = 0 :=
      measure_mono_null (fun _ h ↦ h) (ae_iff.mp ae_mem_Ioo_uniformSplitSpaceMeasure)
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  simp_rw [← mem_wordsOfLen]
  calc uniformSplitSpaceMeasure.real {u | ∀ w ∈ wordsOfLen k_n, uniformSplitCount n u w = 0}
      ≤ uniformSplitSpaceMeasure.real
          ({u | ∀ v, u v ∈ Set.Ioo (0 : ℝ) 1}ᶜ ∪ smallWt m_η ∪ allBadR) :=
        measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ uniformSplitSpaceMeasure.real ({u | ∀ v, u v ∈ Set.Ioo (0 : ℝ) 1}ᶜ ∪ smallWt m_η) +
          uniformSplitSpaceMeasure.real allBadR := measureReal_union_le _ _
    _ ≤ uniformSplitSpaceMeasure.real {u | ∀ v, u v ∈ Set.Ioo (0 : ℝ) 1}ᶜ +
          uniformSplitSpaceMeasure.real (smallWt m_η) + uniformSplitSpaceMeasure.real allBadR :=
        add_le_add (measureReal_union_le _ _) le_rfl
    _ < 0 + δ / 2 + δ / 2 := by
        rw [hnull_Ioo]
        linarith [hallBadR_le, hr_s₀ r le_rfl, hm_η m_η le_rfl]
    _ = δ := by ring

/-- Two-sided convergence in probability `ℙ(|h(T(σ)) / log n - c*| > ε) → 0` as `n → ∞`. -/
theorem tendsto_uniformMeasure_edgeHeight_bstOfPerm
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (Equiv.Perm.uniformMeasure (Fin n)).real
      {σ | ε < |((bstOfPerm σ).edgeHeight : ℝ) / Real.log (n : ℝ) - devroyeConstant|})
      atTop (𝓝 0) := by
  have hsum := (tendsto_uniformMeasure_edgeHeight_bstOfPerm_lt hε).add
    (tendsto_uniformMeasure_real_edgeHeight_bstOfPerm_gt hε)
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun n ↦ ?_)
  have hsub :
      {σ : Equiv.Perm (Fin n) |
        ε < |((bstOfPerm σ).edgeHeight : ℝ) / Real.log (n : ℝ) - devroyeConstant|} ⊆
      {σ | ((bstOfPerm σ).edgeHeight : ℝ) / Real.log (n : ℝ) < devroyeConstant - ε} ∪
        {σ | devroyeConstant + ε < ((bstOfPerm σ).edgeHeight : ℝ) / Real.log (n : ℝ)} := by
    intro σ hσ
    change ε < |((bstOfPerm σ).edgeHeight : ℝ) / Real.log (n : ℝ) - devroyeConstant| at hσ
    rcases lt_abs.mp hσ with hgt | hlt
    · right
      change devroyeConstant + ε < ((bstOfPerm σ).edgeHeight : ℝ) / Real.log (n : ℝ)
      linarith
    · left
      change ((bstOfPerm σ).edgeHeight : ℝ) / Real.log (n : ℝ) < devroyeConstant - ε
      linarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)

/-- `L^p` convergence (`p ≥ 1`) `∫ |h(T(σ)) / log n - c*|^p dℙ → 0` as `n → ∞`. -/
theorem tendsto_Lp_edgeHeight_bstOfPerm
    {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun n : ℕ ↦
      ∫ σ, |((bstOfPerm σ).edgeHeight : ℝ) / Real.log (n : ℝ) - devroyeConstant| ^ p
        ∂(Equiv.Perm.uniformMeasure (Fin n)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_integral_rpow_edgeHeight_div_log_bstOfPerm_le (p := 2 * p) (by positivity)
  let M : ℝ := (2 : ℝ) ^ (2 * p) * (C + devroyeConstant ^ (2 * p))
  have hM_pos : 0 < M := mul_pos (by positivity)
    (add_pos hC_pos (Real.rpow_pos_of_pos devroyeConstant_pos (2 * p)))
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let ε : ℝ := min 1 (δ / 3)
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  let c : ℝ := δ / (3 * M)
  have hc_pos : 0 < c := by positivity
  have hprob := tendsto_uniformMeasure_edgeHeight_bstOfPerm hε_pos
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 2).and
      (hprob.eventually
        (gt_mem_nhds (mul_pos (by positivity : 0 < δ / 3) (by positivity : 0 < 2 * c)))))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hn2, hpn⟩ := hN₀ n hn
  let μ := Equiv.Perm.uniformMeasure (Fin n)
  let X (σ : Equiv.Perm (Fin n)) : ℝ := ((bstOfPerm σ).edgeHeight : ℝ) / Real.log (n : ℝ)
  let Y (σ : Equiv.Perm (Fin n)) : ℝ := |X σ - devroyeConstant|
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hX_nn (σ : Equiv.Perm (Fin n)) : 0 ≤ X σ := by dsimp [X]; positivity
  have hY2p_le (σ : Equiv.Perm (Fin n)) :
      Y σ ^ (2 * p) ≤ (2 : ℝ) ^ (2 * p) * (X σ ^ (2 * p) + devroyeConstant ^ (2 * p)) := by
    have h1 : Y σ ≤ 2 * max (X σ) devroyeConstant := by
      have htri : Y σ ≤ X σ + devroyeConstant := by
        dsimp [Y]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (hX_nn σ), abs_of_pos devroyeConstant_pos]
      linarith [le_max_left (X σ) devroyeConstant, le_max_right (X σ) devroyeConstant]
    have hmax_nn : 0 ≤ max (X σ) devroyeConstant := le_trans (hX_nn σ) (le_max_left _ _)
    calc Y σ ^ (2 * p)
        ≤ (2 * max (X σ) devroyeConstant) ^ (2 * p) :=
          Real.rpow_le_rpow (abs_nonneg _) h1 (by positivity)
      _ = (2 : ℝ) ^ (2 * p) * (max (X σ) devroyeConstant) ^ (2 * p) :=
          Real.mul_rpow zero_le_two hmax_nn
      _ ≤ (2 : ℝ) ^ (2 * p) * (X σ ^ (2 * p) + devroyeConstant ^ (2 * p)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases max_cases (X σ) devroyeConstant with ⟨hmx, _⟩ | ⟨hmx, _⟩
          · rw [hmx]; linarith [Real.rpow_nonneg devroyeConstant_pos.le (2 * p)]
          · rw [hmx]; linarith [Real.rpow_nonneg (hX_nn σ) (2 * p)]
  have hint_Y2p : ∫ σ, Y σ ^ (2 * p) ∂μ ≤ M := by
    refine (integral_mono (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _) hY2p_le).trans ?_
    rw [integral_const_mul, integral_add (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _), integral_const, probReal_univ, one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add (hC n hn2) le_rfl) (by positivity)
  have hpt (σ : Equiv.Perm (Fin n)) :
      Y σ ^ p ≤ ε ^ p + (2 * c)⁻¹ * {σ' | ε < Y σ'}.indicator 1 σ + (c / 2) * Y σ ^ (2 * p) := by
    by_cases hgt : ε < Y σ
    · rw [indicator_of_mem hgt, Pi.one_apply, mul_one]
      have hsq : 0 ≤ (c * Y σ ^ p - 1) ^ 2 := sq_nonneg _
      have h2p : (Y σ ^ p) ^ 2 = Y σ ^ (2 * p) := by
        rw [← Real.rpow_natCast (Y σ ^ p) 2, ← Real.rpow_mul (abs_nonneg _)]
        congr 1; push_cast; ring
      have hquad : Y σ ^ p ≤ (2 * c)⁻¹ + (c / 2) * Y σ ^ (2 * p) := by
        have hmul : 2 * c * Y σ ^ p ≤ 1 + c ^ 2 * Y σ ^ (2 * p) := by
          nlinarith [hsq, h2p]
        have := (le_div_iff₀ (by positivity : 0 < 2 * c)).mpr
          (by linarith : Y σ ^ p * (2 * c) ≤ 1 + c ^ 2 * Y σ ^ (2 * p))
        refine this.trans_eq ?_
        field_simp [hc_pos.ne']
      linarith [Real.rpow_nonneg hε_pos.le p]
    · push Not at hgt
      rw [indicator_of_notMem (not_lt.mpr hgt), mul_zero, add_zero]
      have hY_nn : 0 ≤ Y σ := abs_nonneg _
      have h1 : Y σ ^ p ≤ ε ^ p := Real.rpow_le_rpow hY_nn hgt (by positivity)
      linarith [mul_nonneg (by positivity : 0 ≤ c / 2) (Real.rpow_nonneg hY_nn (2 * p))]
  have hint_nn : 0 ≤ ∫ σ, Y σ ^ p ∂μ := integral_nonneg fun σ ↦ by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hint_nn]
  have hint_le : ∫ σ, Y σ ^ p ∂μ ≤
      ε ^ p + (2 * c)⁻¹ * μ.real {σ' | ε < Y σ'} + (c / 2) * ∫ σ, Y σ ^ (2 * p) ∂μ := by
    refine (integral_mono (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _) hpt).trans ?_
    rw [integral_add (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _),
      integral_add (Equiv.Perm.integrable_uniformMeasure _)
      (Equiv.Perm.integrable_uniformMeasure _),
      integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_indicator_one (.of_discrete), integral_const_mul]
  have hεp_le : ε ^ p ≤ δ / 3 :=
    ((Real.rpow_le_rpow_of_exponent_ge hε_pos hε_le1 hp).trans_eq (Real.rpow_one ε)).trans
      (min_le_right _ _)
  have hterm2 : (2 * c)⁻¹ * μ.real {σ' | ε < Y σ'} < δ / 3 := by
    have := mul_lt_mul_of_pos_left hpn (inv_pos.mpr (by positivity : 0 < 2 * c))
    field_simp [hc_pos.ne'] at this ⊢
    linarith
  have hterm3 : (c / 2) * ∫ σ, Y σ ^ (2 * p) ∂μ ≤ δ / 6 := by
    calc (c / 2) * ∫ σ, Y σ ^ (2 * p) ∂μ
        ≤ (c / 2) * M := mul_le_mul_of_nonneg_left hint_Y2p (by positivity)
      _ = δ / 6 := by dsimp [c]; field_simp [hM_pos.ne']; ring
  linarith


end DevroyeHeight

end ProbabilityTheory
