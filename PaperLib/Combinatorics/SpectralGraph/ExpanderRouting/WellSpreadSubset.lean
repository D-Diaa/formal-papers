module

public import PaperLib.Combinatorics.ExpanderRouting.Basic
public import PaperLib.Combinatorics.SpectralGraph.ExpanderRouting.LazyWalkBridge

import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Probabilistic Alteration for Well-Spread Terminal Subsets on Expanders

This module proves the Stage 1 probabilistic alteration lemma
(`PaperLib.ExpanderRouting.exists_well_spread_subset_threshold`) used in the Broder--Frieze--Upfal
sparse-demand expander routing theorem, under standard Lean axioms.

Given a finite `d`-regular graph `G` (`2 ≤ d`) and a symmetric stochastic random-walk kernel
`P : ℕ → V → V → ℝ` with exponential mixing gap `γ = β ^ 2 / (4 d ^ 2)` and finite-speed
propagation in graph balls `PaperLib.ExpanderRouting.graphBall`, sampling vertices independently
with probability `p = 4 K / |V|` and deleting locally crowded vertices and medium-range random-walk
outliers yields a terminal subset `R ⊆ V` of size `K` such that:

1. Every ball `graphBall G u r₁` of radius `r₁ = ⌊L / (100 log (d + 1))⌋₊` contains at most `2`
   vertices of `R`.
2. For every vertex `u : V`, the total transition mass from `R \ graphBall G u r₁` to `u` over
   steps `t < T = ⌈2 log |V| / γ⌉₊` is at most
   `(48 e / γ) * (K log |V| / |V|) + 2 exp(-(c₅ / 2) L)`, where `L = log (log |V|)` and
   `c₅ = γ / (100 log (d + 1))`.

## Main declarations

- `PaperLib.ExpanderRouting.exists_linear_le_exp`
- `PaperLib.ExpanderRouting.exists_well_spread_subset_threshold`
-/

public section

open Finset SimpleGraph
open scoped BigOperators

namespace PaperLib.ExpanderRouting

/-! ### 1. Asymptotic and Bernoulli Concentration Helpers -/

section Helpers

/-- Elementary exponential domination: for every `a > 0` and `A, B : ℝ`, there exists `L₀ : ℝ`
such that `A + B * L ≤ Real.exp (a * L)` for all `L ≥ L₀`. -/
theorem exists_linear_le_exp (a : ℝ) (ha : 0 < a) (A B : ℝ) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, A + B * L ≤ Real.exp (a * L) := by
  refine ⟨max 1 (4 * (max A 0 + max B 0) / a ^ 2), fun L hL ↦ ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hL2 : 4 * (max A 0 + max B 0) / a ^ 2 ≤ L := le_trans (le_max_right _ _) hL
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hsq : 4 * (max A 0 + max B 0) ≤ a ^ 2 * L := by
    have := mul_le_mul_of_nonneg_left hL2 ha2.le
    rw [mul_div_cancel₀ _ ha2.ne'] at this
    linarith
  have hquad : A + B * L ≤ (a ^ 2 / 4) * L ^ 2 := by
    have hA : A ≤ max A 0 := le_max_left _ _
    have hB : B ≤ max B 0 := le_max_left _ _
    have hA0 : 0 ≤ max A 0 := le_max_right _ _
    have hAB : A + B * L ≤ (max A 0 + max B 0) * L := by nlinarith
    nlinarith
  have hexp_half : 1 + a * L / 2 ≤ Real.exp (a * L / 2) := by
    linarith [Real.add_one_le_exp (a * L / 2)]
  have hnonneg : 0 ≤ 1 + a * L / 2 := by positivity
  have hexp_sq : (1 + a * L / 2) ^ 2 ≤ Real.exp (a * L) := by
    calc
      (1 + a * L / 2) ^ 2 ≤ Real.exp (a * L / 2) ^ 2 := by gcongr
      _ = Real.exp (a * L / 2 + a * L / 2) := by rw [sq, ← Real.exp_add]
      _ = Real.exp (a * L) := by ring_nf
  nlinarith [sq_nonneg (a * L / 2)]

private lemma toOuterMeasure_biUnion_toReal_le {α ι : Type*} (p : PMF α) (s : Finset ι)
    (E : ι → Set α) :
    (p.toOuterMeasure (⋃ i ∈ s, E i)).toReal ≤
      ∑ i ∈ s, (p.toOuterMeasure (E i)).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsub : (⋃ i ∈ insert a s, E i) = E a ∪ (⋃ i ∈ s, E i) := by
      ext x; simp
    rw [hsub]
    have hle := MeasureTheory.measure_union_le (μ := p.toOuterMeasure) (E a) (⋃ i ∈ s, E i)
    exact (ENNReal.toReal_le_add hle
      (Cslib.Probability.PMF.toOuterMeasure_ne_top p _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top p _)).trans (add_le_add le_rfl ih)

private noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one])

private lemma bernoulliPMF_true_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 true).toReal = p := by
  simp [bernoulliPMF, ENNReal.toReal_ofReal hp0]

private lemma sum_bool_pmf_ite (q : PMF Bool) (w : ℝ) :
    ∑ b : Bool, (q b).toReal * (if b then w else 0) = (q true).toReal * w := by
  rw [Fintype.sum_bool]
  simp

private lemma pmf_bool_sum_toReal (q : PMF Bool) :
    ∑ b : Bool, (q b).toReal = 1 := by
  have hsum : ∑ b : Bool, q b = 1 := by simpa only [tsum_fintype] using q.tsum_coe
  rw [← ENNReal.toReal_sum (fun b _ ↦ PMF.apply_ne_top q b), hsum, ENNReal.toReal_one]

private lemma chernoff_scaled_two_e {V : Type*} [Fintype V]
    (q : V → PMF Bool) (w : V → ℝ) {M_w μ t_add : ℝ}
    (hM : 0 < M_w) (hw : ∀ x : V, 0 ≤ w x ∧ w x ≤ M_w)
    (hmean : ∑ x : V, (q x true).toReal * w x ≤ μ) (ht : 0 < t_add) :
    ((Cslib.Probability.PMF.pi q).toOuterMeasure
      {Y : V → Bool | 2 * Real.exp 1 * μ + t_add ≤
        ∑ x : V, if Y x then w x else 0}).toReal ≤
      Real.exp (-t_add / (2 * Real.exp 1 * M_w)) := by
  let score : V → Bool → ℝ := fun x b ↦ if b then w x / M_w else 0
  have hscore : ∀ x b, b ∈ (q x).support → score x b ∈ Set.Icc 0 1 := by
    intro x b _
    dsimp only [score]
    split_ifs
    · exact ⟨div_nonneg (hw x).1 hM.le, (div_le_one hM).mpr (hw x).2⟩
    · norm_num
  have hμ_nn : 0 ≤ μ := (Finset.sum_nonneg fun x _ ↦
    mul_nonneg ENNReal.toReal_nonneg (hw x).1).trans hmean
  let μ' : ℝ := (μ + t_add / (2 * Real.exp 1)) / M_w
  have hmean' : ∑ x : V, ∑ b : Bool, (q x b).toReal * score x b ≤ μ' := by
    have hrew : ∀ x : V, ∑ b : Bool, (q x b).toReal * score x b =
        (q x true).toReal * w x / M_w := fun x ↦ by
      dsimp only [score]
      rw [sum_bool_pmf_ite, mul_div_assoc]
    rw [Finset.sum_congr rfl fun x _ ↦ hrew x, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hM.le
    have hdiv_pos : 0 < t_add / (2 * Real.exp 1) := by positivity
    linarith
  have he1 : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hδ : 0 ≤ 2 * Real.exp 1 - 1 := by linarith
  have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log q score hscore hmean' hδ
  have hsub : {Y : V → Bool | 2 * Real.exp 1 * μ + t_add ≤ ∑ x : V, if Y x then w x else 0} ⊆
      {Y : V → Bool | (1 + (2 * Real.exp 1 - 1)) * μ' ≤ ∑ x : V, score x (Y x)} := by
    intro Y hY
    simp only [Set.mem_ofPred_eq] at hY ⊢
    have hsum_eq : ∑ x : V, score x (Y x) = (∑ x : V, if Y x then w x else 0) / M_w := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ ↦ by dsimp only [score]; split_ifs <;> simp
    rw [hsum_eq]
    have hlhs : (1 + (2 * Real.exp 1 - 1)) * μ' = (2 * Real.exp 1 * μ + t_add) / M_w := by
      dsimp only [μ']
      have he0 : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      field_simp [he0, hM.ne']
      ring
    rw [hlhs]
    exact div_le_div_of_nonneg_right hY hM.le
  refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
    ((Cslib.Probability.PMF.pi q).toOuterMeasure.mono hsub)).trans (hch.trans ?_)
  apply Real.exp_le_exp.mpr
  have h1d : 1 + (2 * Real.exp 1 - 1) = 2 * Real.exp 1 := by ring
  rw [h1d]
  have hlog2e : (3 : ℝ) / 2 ≤ Real.log (2 * Real.exp 1) := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    linarith [half_le_log_two]
  have hbrack : (2 * Real.exp 1 - 1) - 2 * Real.exp 1 * Real.log (2 * Real.exp 1) ≤ -1 := by
    nlinarith
  have hμ'_ge : t_add / (2 * Real.exp 1 * M_w) ≤ μ' := by
    dsimp only [μ']
    rw [← div_div]
    exact div_le_div_of_nonneg_right (by linarith) hM.le
  have hμ'_nn : 0 ≤ μ' := (by positivity : 0 ≤ t_add / (2 * Real.exp 1 * M_w)).trans hμ'_ge
  calc
    μ' * ((2 * Real.exp 1 - 1) - 2 * Real.exp 1 * Real.log (2 * Real.exp 1))
      ≤ μ' * (-1) := mul_le_mul_of_nonneg_left hbrack hμ'_nn
    _ ≤ -(t_add / (2 * Real.exp 1 * M_w)) := by linarith
    _ = -t_add / (2 * Real.exp 1 * M_w) := by ring

private lemma pi_bool_prob_two_true {V : Type*} [Fintype V]
    (q : V → PMF Bool) {y₁ y₂ : V} (hne : y₁ ≠ y₂) :
    ((Cslib.Probability.PMF.pi q).toOuterMeasure
      {Y : V → Bool | Y y₁ = true ∧ Y y₂ = true}).toReal =
      (q y₁ true).toReal * (q y₂ true).toReal := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
  let f : V → Bool → ℝ := fun v b ↦
    (q v b).toReal * (if v = y₁ ∨ v = y₂ then (if b then 1 else 0) else 1)
  have hpt : ∀ Y : V → Bool,
      (Cslib.Probability.PMF.pi q Y).toReal *
        (if Y ∈ {Y : V → Bool | Y y₁ = true ∧ Y y₂ = true} then (1 : ℝ) else 0) =
      ∏ v : V, f v (Y v) := fun Y ↦ by
    have hpi : (Cslib.Probability.PMF.pi q Y).toReal = ∏ v : V, (q v (Y v)).toReal := by
      rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
    rw [Finset.prod_mul_distrib, ← hpi]
    have hprod_ind : ∏ v : V, (if v = y₁ ∨ v = y₂ then (if Y v then (1 : ℝ) else 0) else 1) =
        if Y y₁ = true ∧ Y y₂ = true then 1 else 0 := by
      have hsub : ({y₁, y₂} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_subset hsub]
      · rw [Finset.prod_pair hne]
        by_cases h1 : Y y₁ = true <;> by_cases h2 : Y y₂ = true <;> simp [h1, h2]
      · intro v _ hv
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp [hv.1, hv.2]
    rw [hprod_ind]
    simp only [Set.mem_ofPred_eq]
  have hsum_prod : ∑ Y : V → Bool, ∏ v : V, f v (Y v) = ∏ v : V, ∑ b : Bool, f v b :=
    (Fintype.prod_sum f).symm
  rw [Finset.sum_congr rfl fun Y _ ↦ hpt Y, hsum_prod]
  have hsub : ({y₁, y₂} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_pair hne]
    have h1 : ∑ b : Bool, f y₁ b = (q y₁ true).toReal := by
      dsimp only [f]
      simp only [true_or, ↓reduceIte]
      rw [sum_bool_pmf_ite, mul_one]
    have h2 : ∑ b : Bool, f y₂ b = (q y₂ true).toReal := by
      dsimp only [f]
      simp only [or_true, ↓reduceIte]
      rw [sum_bool_pmf_ite, mul_one]
    rw [h1, h2]
  · intro v _ hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    dsimp only [f]
    simp only [hv.1, hv.2, or_self, ↓reduceIte, mul_one]
    exact pmf_bool_sum_toReal (q v)

private lemma pi_bool_prob_true_and_le {V : Type*} [Fintype V] [DecidableEq V]
    (q : V → PMF Bool) (x₀ : V) (E : Set (V → Bool)) :
    ((Cslib.Probability.PMF.pi q).toOuterMeasure {Y | Y x₀ = true ∧ Y ∈ E}).toReal ≤
      (q x₀ true).toReal *
        ((Cslib.Probability.PMF.pi
          (Function.update q x₀ (PMF.pure true))).toOuterMeasure E).toReal := by
  have hbind := Cslib.Probability.PMF.pi_bind_update q x₀
  rw [← hbind, PMF.toOuterMeasure_bind_apply, tsum_fintype, Fintype.sum_bool]
  have hfalse : (Cslib.Probability.PMF.pi
      (Function.update q x₀ (PMF.pure false))).toOuterMeasure {Y | Y x₀ = true ∧ Y ∈ E} = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff]
    rw [Set.disjoint_left]
    intro Y hY hmem
    have hx := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hY x₀
    simp only [Function.update_self, PMF.mem_support_pure_iff] at hx
    exact absurd (hx.symm.trans hmem.1) (by decide)
  rw [hfalse, mul_zero, add_zero, ENNReal.toReal_mul]
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((Cslib.Probability.PMF.pi _).toOuterMeasure.mono fun Y hY ↦ hY.2))
    ENNReal.toReal_nonneg

private lemma markov_card_bad {V : Type*} [Fintype V]
    (π : PMF (V → Bool)) (bad : (V → Bool) → V → Prop) [∀ Y, DecidablePred (bad Y)]
    {c : ℝ} (hc : 0 < c) :
    (π.toOuterMeasure {Y | c ≤ (#(Finset.univ.filter (bad Y)) : ℝ)}).toReal ≤
      (∑ x : V, (π.toOuterMeasure {Y | bad Y x}).toReal) / c := by
  classical
  rw [le_div_iff₀ hc]
  rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.sum_mul]
  have hstep1 : ∑ Y : V → Bool,
        ((π Y).toReal *
          if Y ∈ {Y | c ≤ (#(Finset.univ.filter (bad Y)) : ℝ)} then (1 : ℝ) else 0) * c ≤
      ∑ Y : V → Bool, (π Y).toReal * (#(Finset.univ.filter (bad Y)) : ℝ) := by
    refine Finset.sum_le_sum fun Y _ ↦ ?_
    simp only [Set.mem_ofPred_eq]
    split_ifs with hY
    · rw [mul_one]
      exact mul_le_mul_of_nonneg_left hY ENNReal.toReal_nonneg
    · rw [mul_zero, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hstep2 : ∑ Y : V → Bool, (π Y).toReal * (#(Finset.univ.filter (bad Y)) : ℝ) =
      ∑ x : V, (π.toOuterMeasure {Y | bad Y x}).toReal := by
    calc
      ∑ Y : V → Bool, (π Y).toReal * (#(Finset.univ.filter (bad Y)) : ℝ)
        = ∑ Y : V → Bool, ∑ x : V, (π Y).toReal * (if bad Y x then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun Y _ ↦ ?_
            rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
      _ = ∑ x : V, ∑ Y : V → Bool, (π Y).toReal * (if bad Y x then (1 : ℝ) else 0) :=
            Finset.sum_comm
      _ = ∑ x : V, (π.toOuterMeasure {Y | bad Y x}).toReal := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
            refine Finset.sum_congr rfl fun Y _ ↦ by simp only [Set.mem_ofPred_eq]
  exact hstep1.trans_eq hstep2

private lemma geom_sum_Ico_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {a b : ℕ} (hab : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, (1 - γ) ^ t ≤ (1 - γ) ^ a / γ := by
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  rw [le_div_iff₀ hγ0]
  have htel : (∑ t ∈ Finset.Ico a b, (1 - γ) ^ t) * γ = (1 - γ) ^ a - (1 - γ) ^ b := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ k hak ih =>
      rw [Finset.sum_Ico_succ_top hak, add_mul, ih]
      ring
  rw [htel]
  linarith [pow_nonneg h1γ b]

end Helpers

/-! ### 2. Stage 1 Probabilistic Alteration: Well-Spread Terminal Subset -/

section Stage1Alteration

private lemma stage1_event_E1 {V : Type*} [Fintype V]
    {K : ℕ} (hK : 32 ≤ K) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp_eq : p = 4 * (K : ℝ) / (Fintype.card V : ℝ)) (hn_pos : (0 : ℝ) < (Fintype.card V : ℝ)) :
    let q_fam : V → PMF Bool := fun _ ↦ bernoulliPMF p hp0 hp1
    let π : PMF (V → Bool) := Cslib.Probability.PMF.pi q_fam
    let S : (V → Bool) → Finset V := fun Y ↦ Finset.univ.filter fun x ↦ Y x = true
    (π.toOuterMeasure {Y | (#(S Y) : ℝ) ≤ 3 * (K : ℝ)}).toReal ≤ 1 / 5 := by
  intro q_fam π S
  let sc₁ : V → Bool → ℝ := fun _ b ↦ if b then 1 else 0
  have hsc₁ : ∀ x b, b ∈ (q_fam x).support → sc₁ x b ∈ Set.Icc 0 1 := by
    intro x b _; dsimp only [sc₁]; split_ifs <;> norm_num
  have hmean₁ : 4 * (K : ℝ) ≤ ∑ x : V, ∑ b : Bool, (q_fam x b).toReal * sc₁ x b := by
    have hrew : ∀ x : V, ∑ b : Bool, (q_fam x b).toReal * sc₁ x b = p := fun x ↦ by
      dsimp only [sc₁, q_fam]
      rw [sum_bool_pmf_ite, bernoulliPMF_true_toReal, mul_one]
    rw [Finset.sum_congr rfl fun x _ ↦ hrew x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hp_eq]
    field_simp [hn_pos.ne']
    exact le_rfl
  have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul q_fam sc₁ hsc₁ hmean₁
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have heq₁ : {Y : V → Bool | (#(S Y) : ℝ) ≤ 3 * (K : ℝ)} =
      {Y : V → Bool | ∑ x : V, sc₁ x (Y x) ≤ (1 - 1 / 4) * (4 * (K : ℝ))} := by
    ext Y
    simp only [Set.mem_ofPred_eq, S, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, sc₁]
    constructor <;> intro h <;> linarith
  rw [heq₁]
  refine hch.trans ?_
  have hexp_le : -((1 / 4 : ℝ) ^ 2 * (4 * (K : ℝ)) / 2) ≤ -4 := by
    have hK32 : (32 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  refine (Real.exp_le_exp.mpr hexp_le).trans ?_
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (4 : ℝ)])

private lemma stage1_event_E2 {V : Type*} [Fintype V]
    (P : ℕ → V → V → ℝ)
    {γ c₅ L p : ℝ} {K r₀ T : ℕ}
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 4) (hc₅_lt1 : c₅ < 1)
    (hL_ge4 : 4 ≤ L) (hn_pos : (0 : ℝ) < (Fintype.card V : ℝ))
    (hexpL : Real.exp L = Real.log (Fintype.card V : ℝ))
    (hexpexpL : Real.exp (Real.exp L) = (Fintype.card V : ℝ))
    (hb : Real.log 3 + 1 + 21 * L ≤ Real.exp L)
    (hc : 4 * Real.exp 1 / γ * 4 + 4 * Real.exp 1 / γ * L ≤ Real.exp (18 * L))
    (hr₀_ge : 20 * L / γ ≤ (r₀ : ℝ)) (hr₀_le_T : r₀ ≤ T)
    (hT_le : (T : ℝ) ≤ 3 * Real.exp L / γ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp_eq : p = 4 * (K : ℝ) / (Fintype.card V : ℝ))
    (hP_nn : ∀ t u v, 0 ≤ P t u v)
    (hP_symm : ∀ t u v, P t u v = P t v u)
    (hP_sum : ∀ t u, ∑ v : V, P t u v = 1)
    (hP_mix : ∀ t u v, |P t u v - 1 / (Fintype.card V : ℝ)| ≤ (1 - γ) ^ t) :
    let q_fam : V → PMF Bool := fun _ ↦ bernoulliPMF p hp0 hp1
    let π : PMF (V → Bool) := Cslib.Probability.PMF.pi q_fam
    let w₂ : V → V → ℝ := fun u x ↦ ∑ t ∈ Finset.Ico r₀ T, P t x u
    let E₂_at : V → Set (V → Bool) := fun u ↦
      {Y | 2 * Real.exp 1 * (4 * (T : ℝ) * (K : ℝ) / (Fintype.card V : ℝ)) +
          Real.exp (-(c₅ / 2) * L) ≤ ∑ x : V, if Y x then w₂ u x else 0}
    (π.toOuterMeasure (⋃ u ∈ (Finset.univ : Finset V), E₂_at u)).toReal ≤ 1 / 5 := by
  intro q_fam π w₂ E₂_at
  let n : ℕ := Fintype.card V
  let M_tail : ℝ := (2 / γ) * Real.exp (-20 * L)
  have hM_tail_pos : 0 < M_tail := by dsimp only [M_tail]; positivity
  have hw₂_bd : ∀ u x : V, 0 ≤ w₂ u x ∧ w₂ u x ≤ M_tail := fun u x ↦ by
    refine ⟨Finset.sum_nonneg fun t _ ↦ hP_nn t x u, ?_⟩
    have hpt : ∀ t ∈ Finset.Ico r₀ T, P t x u ≤ 1 / (n : ℝ) + (1 - γ) ^ t := fun t _ ↦ by
      have h := (abs_le.mp (hP_mix t x u)).2
      linarith
    calc
      w₂ u x ≤ ∑ t ∈ Finset.Ico r₀ T, (1 / (n : ℝ) + (1 - γ) ^ t) := Finset.sum_le_sum hpt
      _ = ((T - r₀ : ℕ) : ℝ) / (n : ℝ) + ∑ t ∈ Finset.Ico r₀ T, (1 - γ) ^ t := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
      _ ≤ (T : ℝ) / (n : ℝ) + (1 - γ) ^ r₀ / γ := by
          refine add_le_add ?_ (geom_sum_Ico_le hγ_pos (by linarith) hr₀_le_T)
          exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le T r₀) hn_pos.le
      _ ≤ (1 / γ) * Real.exp (-20 * L) + (1 / γ) * Real.exp (-20 * L) := by
          refine add_le_add ?_ ?_
          · have hT_div : (T : ℝ) / (n : ℝ) ≤ (3 * Real.exp L / γ) / (n : ℝ) :=
              div_le_div_of_nonneg_right hT_le hn_pos.le
            refine hT_div.trans ?_
            rw [show (3 * Real.exp L / γ) / (n : ℝ) = (1 / γ) * (3 * Real.exp L / (n : ℝ)) by ring]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_iff₀ hn_pos, ← hexpexpL, ← Real.exp_add]
            have hlog3 : (3 : ℝ) * Real.exp L = Real.exp (Real.log 3 + L) := by
              rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
            rw [hlog3]
            exact Real.exp_le_exp.mpr (by linarith)
          · rw [div_eq_mul_inv, one_div, mul_comm]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h1γ : 0 ≤ 1 - γ := by linarith
            have hle_exp : 1 - γ ≤ Real.exp (-γ) := by linarith [Real.add_one_le_exp (-γ)]
            calc
              (1 - γ) ^ r₀ ≤ Real.exp (-γ) ^ r₀ := pow_le_pow_left₀ h1γ hle_exp r₀
              _ = Real.exp (-(γ * (r₀ : ℝ))) := by rw [← Real.exp_nat_mul]; ring_nf
              _ ≤ Real.exp (-20 * L) := by
                  apply Real.exp_le_exp.mpr
                  have hmul := mul_le_mul_of_nonneg_left hr₀_ge hγ_pos.le
                  rw [mul_div_cancel₀ _ hγ_pos.ne'] at hmul
                  linarith
      _ = M_tail := by dsimp only [M_tail]; ring
  have hE₂_at : ∀ u : V, (π.toOuterMeasure (E₂_at u)).toReal ≤ 1 / (5 * (n : ℝ)) := fun u ↦ by
    have hmean₂ : ∑ x : V, (q_fam x true).toReal * w₂ u x ≤
        4 * (T : ℝ) * (K : ℝ) / (n : ℝ) := by
      have hrew : ∀ x : V, (q_fam x true).toReal * w₂ u x = p * w₂ u x := fun x ↦ by
        simp [q_fam, bernoulliPMF_true_toReal]
      rw [Finset.sum_congr rfl fun x _ ↦ hrew x, ← Finset.mul_sum]
      have hsum_w : ∑ x : V, w₂ u x = ((T - r₀ : ℕ) : ℝ) := by
        dsimp only [w₂]
        rw [Finset.sum_comm]
        have hinner : ∀ t ∈ Finset.Ico r₀ T, ∑ x : V, P t x u = 1 := fun t _ ↦ by
          simpa [hP_symm t _ u] using hP_sum t u
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      rw [hsum_w, hp_eq]
      have hsub : ((T - r₀ : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast Nat.sub_le T r₀
      have h1 : 4 * (K : ℝ) / (n : ℝ) * ((T - r₀ : ℕ) : ℝ) ≤
          4 * (K : ℝ) / (n : ℝ) * (T : ℝ) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)
      linarith [show 4 * (K : ℝ) / (n : ℝ) * (T : ℝ) = 4 * (T : ℝ) * (K : ℝ) / (n : ℝ) by ring]
    have hch := chernoff_scaled_two_e q_fam (w₂ u) hM_tail_pos (hw₂_bd u) hmean₂
      (Real.exp_pos (-(c₅ / 2) * L))
    refine hch.trans ?_
    have hexp_cmp : -(Real.exp (-(c₅ / 2) * L)) / (2 * Real.exp 1 * M_tail) ≤
        -(Real.log (n : ℝ) + 4) := by
      rw [neg_div, neg_le_neg_iff]
      have hsimp : Real.exp (-(c₅ / 2) * L) / (2 * Real.exp 1 * M_tail) =
          (γ / (4 * Real.exp 1)) * Real.exp ((20 - c₅ / 2) * L) := by
        dsimp only [M_tail]
        rw [show (20 - c₅ / 2) * L = -(c₅ / 2) * L - (-20 * L) by ring, Real.exp_sub]
        field_simp [hγ_pos.ne', (Real.exp_pos 1).ne', (Real.exp_pos (-20 * L)).ne']
        norm_num
      rw [hsimp, ← hexpL]
      have h1 : Real.exp L + 4 ≤ (γ / (4 * Real.exp 1)) * Real.exp (18 * L) * Real.exp L := by
        have hmul := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ γ / (4 * Real.exp 1))
        have hsimp_lhs : γ / (4 * Real.exp 1) *
            (4 * Real.exp 1 / γ * 4 + 4 * Real.exp 1 / γ * L) = 4 + L := by
          field_simp [hγ_pos.ne', (Real.exp_pos 1).ne']
        rw [hsimp_lhs] at hmul
        have h1_le : 1 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
        nlinarith [Real.exp_pos L]
      refine h1.trans ?_
      rw [mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
    refine (Real.exp_le_exp.mpr hexp_cmp).trans ?_
    rw [Real.exp_neg, Real.exp_add, Real.exp_log hn_pos, ← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (by nlinarith [Real.add_one_le_exp (4 : ℝ)])
  refine (toOuterMeasure_biUnion_toReal_le π Finset.univ E₂_at).trans ?_
  refine (Finset.sum_le_sum fun u _ ↦ hE₂_at u).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  dsimp only [n]
  field_simp [hn_pos.ne']
  exact le_rfl

private lemma stage1_event_E3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {d K r₁ : ℕ} (hreg : G.IsRegularOfDegree d) (hK_pos : (0 : ℝ) < (K : ℝ))
    {L p : ℝ} (hn_pos : (0 : ℝ) < (Fintype.card V : ℝ))
    (hlogd1_pos : 0 < Real.log ((d : ℝ) + 1))
    (hr₁_le : (r₁ : ℝ) ≤ L / (100 * Real.log ((d : ℝ) + 1)))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp_eq : p = 4 * (K : ℝ) / (Fintype.card V : ℝ))
    (hp_le_two_exp : p ≤ 2 / Real.exp L)
    (h400 : (400 : ℝ) ≤ Real.exp (197 / 100 * L)) :
    let q_fam : V → PMF Bool := fun _ ↦ bernoulliPMF p hp0 hp1
    let π : PMF (V → Bool) := Cslib.Probability.PMF.pi q_fam
    let S : (V → Bool) → Finset V := fun Y ↦ Finset.univ.filter fun x ↦ Y x = true
    let bad₁ : (V → Bool) → V → Prop := fun Y x ↦
      Y x = true ∧ ∃ u ∈ graphBall G x r₁, 3 ≤ #(S Y ∩ graphBall G u r₁)
    (π.toOuterMeasure
      {Y | (2 : ℝ) / 5 * (K : ℝ) ≤ (#(Finset.univ.filter (bad₁ Y)) : ℝ)}).toReal ≤ 1 / 10 := by
  classical
  intro q_fam π S bad₁
  have hbad₁_prob : ∀ x₀ : V, (π.toOuterMeasure {Y | bad₁ Y x₀}).toReal ≤ p / 100 := fun x₀ ↦ by
    let q' : V → PMF Bool := Function.update q_fam x₀ (PMF.pure true)
    have hcond := pi_bool_prob_true_and_le q_fam x₀
      {Y | ∃ u ∈ graphBall G x₀ r₁, 3 ≤ #(S Y ∩ graphBall G u r₁)}
    rw [show (q_fam x₀ true).toReal = p by simp [q_fam, bernoulliPMF_true_toReal]] at hcond
    refine hcond.trans ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hp0
    let triples : Finset (V × V × V) :=
      (graphBall G x₀ r₁).biUnion fun u ↦
        (((graphBall G u r₁).erase x₀) ×ˢ ((graphBall G u r₁).erase x₀)).filter
          (fun y ↦ y.1 ≠ y.2) |>.image (fun y ↦ (u, y.1, y.2))
    have hsub' : {Y : V → Bool | ∃ u ∈ graphBall G x₀ r₁, 3 ≤ #(S Y ∩ graphBall G u r₁)} ⊆
        {Y : V → Bool | Y x₀ = true}ᶜ ∪
          ⋃ t ∈ triples, {Y : V → Bool | Y t.2.1 = true ∧ Y t.2.2 = true} := by
      intro Y hY
      by_cases hx : Y x₀ = true
      · right
        obtain ⟨u, hu, hcard⟩ := hY
        have herase : 2 ≤ #((S Y ∩ graphBall G u r₁).erase x₀) := by
          have hle : #(S Y ∩ graphBall G u r₁) - 1 ≤ #((S Y ∩ graphBall G u r₁).erase x₀) := by
            by_cases hm : x₀ ∈ S Y ∩ graphBall G u r₁
            · rw [Finset.card_erase_of_mem hm]
            · rw [Finset.erase_eq_of_notMem hm]; omega
          omega
        obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < #((S Y ∩ graphBall G u r₁).erase x₀))
        simp only [Finset.mem_erase, Finset.mem_inter, S, Finset.mem_filter, Finset.mem_univ,
          true_and] at hy₁ hy₂
        have hmem_t : (u, y₁, y₂) ∈ triples := by
          simp only [triples, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
            Finset.mem_product, Finset.mem_erase, Prod.mk.injEq]
          exact ⟨u, hu, (y₁, y₂), ⟨⟨⟨hy₁.1, hy₁.2.2⟩, ⟨hy₂.1, hy₂.2.2⟩⟩, hne⟩, rfl, rfl, rfl⟩
        exact Set.mem_biUnion hmem_t ⟨hy₁.2.1, hy₂.2.1⟩
      · left; exact hx
    have hcompl_zero : (Cslib.Probability.PMF.pi q').toOuterMeasure
        {Y : V → Bool | Y x₀ = true}ᶜ = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro Y hY hc
      have hx := (Cslib.Probability.PMF.mem_support_pi_iff _ _).mp hY x₀
      simp only [q', Function.update_self, PMF.mem_support_pure_iff] at hx
      exact hc hx
    have hprob_le : ((Cslib.Probability.PMF.pi q').toOuterMeasure
          {Y : V → Bool | ∃ u ∈ graphBall G x₀ r₁, 3 ≤ #(S Y ∩ graphBall G u r₁)}).toReal ≤
        ((Cslib.Probability.PMF.pi q').toOuterMeasure
          (⋃ t ∈ triples, {Y : V → Bool | Y t.2.1 = true ∧ Y t.2.2 = true})).toReal := by
      refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
      calc
        (Cslib.Probability.PMF.pi q').toOuterMeasure _
          ≤ (Cslib.Probability.PMF.pi q').toOuterMeasure ({Y | Y x₀ = true}ᶜ ∪ _) :=
            (Cslib.Probability.PMF.pi q').toOuterMeasure.mono hsub'
        _ ≤ (Cslib.Probability.PMF.pi q').toOuterMeasure {Y | Y x₀ = true}ᶜ +
            (Cslib.Probability.PMF.pi q').toOuterMeasure _ :=
            MeasureTheory.measure_union_le _ _
        _ = (Cslib.Probability.PMF.pi q').toOuterMeasure _ := by rw [hcompl_zero, zero_add]
    refine hprob_le.trans ((toOuterMeasure_biUnion_toReal_le _ triples _).trans ?_)
    have hterm : ∀ t ∈ triples,
        ((Cslib.Probability.PMF.pi q').toOuterMeasure
          {Y : V → Bool | Y t.2.1 = true ∧ Y t.2.2 = true}).toReal = p ^ 2 := fun t ht ↦ by
      simp only [triples, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_erase] at ht
      obtain ⟨u, _, ⟨y₁, y₂⟩, ⟨⟨⟨hy₁x, _⟩, ⟨hy₂x, _⟩⟩, hne⟩, rfl⟩ := ht
      rw [pi_bool_prob_two_true q' hne]
      simp [q', Function.update_of_ne hy₁x, Function.update_of_ne hy₂x, q_fam,
        bernoulliPMF_true_toReal, sq]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard_triples : #triples ≤ ((d + 1) ^ r₁) ^ 3 := by
      have hball : ∀ v : V, #(graphBall G v r₁) ≤ (d + 1) ^ r₁ :=
        fun v ↦ card_graphBall_le hreg v r₁
      calc
        #triples ≤ ∑ u ∈ graphBall G x₀ r₁,
            #((((graphBall G u r₁).erase x₀) ×ˢ ((graphBall G u r₁).erase x₀)).filter
              (fun y ↦ y.1 ≠ y.2) |>.image (fun y ↦ (u, y.1, y.2))) := Finset.card_biUnion_le
        _ ≤ ∑ u ∈ graphBall G x₀ r₁, ((d + 1) ^ r₁) ^ 2 := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
            rw [Finset.card_product, sq]
            exact Nat.mul_le_mul ((Finset.card_erase_le).trans (hball u))
              ((Finset.card_erase_le).trans (hball u))
        _ = #(graphBall G x₀ r₁) * ((d + 1) ^ r₁) ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (d + 1) ^ r₁ * ((d + 1) ^ r₁) ^ 2 := Nat.mul_le_mul_right _ (hball x₀)
        _ = ((d + 1) ^ r₁) ^ 3 := by ring
    have hball_exp : (((d + 1) ^ r₁ : ℕ) : ℝ) ≤ Real.exp (L / 100) := by
      push_cast
      have hpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      rw [← Real.exp_log hpos, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right hr₁_le hlogd1_pos.le
      calc
        (r₁ : ℝ) * Real.log ((d : ℝ) + 1)
          ≤ L / (100 * Real.log ((d : ℝ) + 1)) * Real.log ((d : ℝ) + 1) := this
        _ = L / 100 := by field_simp [hlogd1_pos.ne']
    have hcard_real : (#triples : ℝ) ≤ Real.exp (3 * L / 100) := by
      calc
        (#triples : ℝ) ≤ ((((d + 1) ^ r₁ : ℕ) : ℝ)) ^ 3 := by exact_mod_cast hcard_triples
        _ ≤ Real.exp (L / 100) ^ 3 := pow_le_pow_left₀ (by positivity) hball_exp 3
        _ = Real.exp (3 * L / 100) := by rw [← Real.exp_nat_mul]; ring_nf
    have hp2 : p ^ 2 ≤ 4 * Real.exp (-2 * L) := by
      calc
        p ^ 2 ≤ (2 / Real.exp L) ^ 2 := pow_le_pow_left₀ hp0 hp_le_two_exp 2
        _ = 4 * Real.exp (-2 * L) := by
            rw [div_pow, show (-2 * L : ℝ) = -(((2 : ℕ) : ℝ) * L) by push_cast; ring,
              Real.exp_neg, Real.exp_nat_mul]
            ring
    calc
      (#triples : ℝ) * p ^ 2
        ≤ Real.exp (3 * L / 100) * (4 * Real.exp (-2 * L)) :=
          mul_le_mul hcard_real hp2 (sq_nonneg p) (Real.exp_pos _).le
      _ = 4 * Real.exp (-(197 / 100 * L)) := by
          rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ 100⁻¹ := by
          rw [Real.exp_neg, inv_eq_one_div, inv_eq_one_div, mul_one_div]
          rw [div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
          linarith
  have hmark := markov_card_bad π bad₁ (by positivity : (0 : ℝ) < 2 / 5 * (K : ℝ))
  refine hmark.trans ?_
  have hsum_le : ∑ x : V, (π.toOuterMeasure {Y | bad₁ Y x}).toReal ≤ (K : ℝ) / 25 := by
    refine (Finset.sum_le_sum fun x _ ↦ hbad₁_prob x).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp_eq]
    field_simp [hn_pos.ne']
    linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma stage1_w4_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ℕ → V → V → ℝ)
    {d r₁ r₀ : ℕ} {γ c₅ L : ℝ}
    (hc₅_def : c₅ = γ / (100 * Real.log ((d : ℝ) + 1)))
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / 4)
    (hL_ge4 : 4 ≤ L) (hn_pos : (0 : ℝ) < (Fintype.card V : ℝ))
    (hexpexpL : Real.exp (Real.exp L) = (Fintype.card V : ℝ))
    (hr₁_gt : L / (100 * Real.log ((d : ℝ) + 1)) - 1 < (r₁ : ℝ))
    (hr₁_le_r₀ : r₁ ≤ r₀)
    (hr₀_lt : (r₀ : ℝ) < 20 * L / γ + 1)
    (hg : Real.log (20 + γ) + 1 + (1 + c₅) * L ≤ Real.exp L)
    (hP_nn : ∀ t u v, 0 ≤ P t u v)
    (hP_mix : ∀ t u v, |P t u v - 1 / (Fintype.card V : ℝ)| ≤ (1 - γ) ^ t) :
    let w₄ : V → V → ℝ := fun u y ↦
      if y ∈ graphBall G u r₀ \ graphBall G u r₁ then ∑ t ∈ Finset.Ico r₁ r₀, P t y u else 0
    ∀ u y : V, 0 ≤ w₄ u y ∧ w₄ u y ≤ (3 / γ) * Real.exp (-c₅ * L) := by
  intro w₄ u y
  let n : ℕ := Fintype.card V
  let M_mid : ℝ := (3 / γ) * Real.exp (-c₅ * L)
  have hM_mid_pos : 0 < M_mid := by dsimp only [M_mid]; positivity
  dsimp only [w₄]
  split_ifs
  · refine ⟨Finset.sum_nonneg fun t _ ↦ hP_nn t y u, ?_⟩
    have hpt : ∀ t ∈ Finset.Ico r₁ r₀, P t y u ≤ 1 / (n : ℝ) + (1 - γ) ^ t := fun t _ ↦ by
      have h := (abs_le.mp (hP_mix t y u)).2; linarith
    calc
      ∑ t ∈ Finset.Ico r₁ r₀, P t y u
        ≤ ∑ t ∈ Finset.Ico r₁ r₀, (1 / (n : ℝ) + (1 - γ) ^ t) := Finset.sum_le_sum hpt
      _ = ((r₀ - r₁ : ℕ) : ℝ) / (n : ℝ) + ∑ t ∈ Finset.Ico r₁ r₀, (1 - γ) ^ t := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
      _ ≤ (r₀ : ℝ) / (n : ℝ) + (1 - γ) ^ r₁ / γ := by
          refine add_le_add ?_ (geom_sum_Ico_le hγ_pos (by linarith) hr₁_le_r₀)
          exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le r₀ r₁) hn_pos.le
      _ ≤ (1 / γ) * Real.exp (-c₅ * L) + (2 / γ) * Real.exp (-c₅ * L) := by
          refine add_le_add ?_ ?_
          · have hr0_bound : (r₀ : ℝ) ≤ (20 + γ) * L / γ := by
              have h1 : (20 * L + γ) / γ ≤ (20 + γ) * L / γ :=
                div_le_div_of_nonneg_right (by nlinarith) hγ_pos.le
              linarith [show 20 * L / γ + 1 = (20 * L + γ) / γ by field_simp [hγ_pos.ne']]
            refine (div_le_div_of_nonneg_right hr0_bound hn_pos.le).trans ?_
            rw [show (20 + γ) * L / γ / (n : ℝ) = (1 / γ) * ((20 + γ) * L / (n : ℝ)) by ring]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_iff₀ hn_pos, ← hexpexpL, ← Real.exp_add]
            have hL_le_exp : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
            have h20g : (20 + γ) * L ≤ Real.exp (Real.log (20 + γ) + L) := by
              rw [Real.exp_add, Real.exp_log (by positivity)]
              exact mul_le_mul_of_nonneg_left hL_le_exp (by positivity)
            exact h20g.trans (Real.exp_le_exp.mpr (by linarith))
          · rw [div_eq_mul_inv, show 2 / γ * Real.exp (-c₅ * L) =
              (2 * Real.exp (-c₅ * L)) * γ⁻¹ by ring]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have h1γ : 0 ≤ 1 - γ := by linarith
            have hle_exp : 1 - γ ≤ Real.exp (-γ) := by linarith [Real.add_one_le_exp (-γ)]
            have hγr₁ : c₅ * L - γ ≤ γ * (r₁ : ℝ) := by
              have := mul_le_mul_of_nonneg_left hr₁_gt.le hγ_pos.le
              rw [hc₅_def]
              have heq : γ * (L / (100 * Real.log ((d : ℝ) + 1)) - 1) =
                  γ / (100 * Real.log ((d : ℝ) + 1)) * L - γ := by ring
              linarith
            have hexpγ : Real.exp γ ≤ 2 := by
              have h1 : Real.exp γ ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr hγ_le
              have h2 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
                have hpow : Real.exp (1 / 4 : ℝ) ^ 4 ≤ 2 ^ 4 := by
                  rw [← Real.exp_nat_mul]
                  norm_num
                  linarith [Real.exp_one_lt_three]
                have hpos := Real.exp_pos (1 / 4 : ℝ)
                nlinarith [sq_nonneg (Real.exp (1 / 4 : ℝ) - 2),
                  sq_nonneg (Real.exp (1 / 4 : ℝ) ^ 2 - 4)]
              exact h1.trans h2
            calc
              (1 - γ) ^ r₁ ≤ Real.exp (-γ) ^ r₁ := pow_le_pow_left₀ h1γ hle_exp r₁
              _ = Real.exp (-(γ * (r₁ : ℝ))) := by rw [← Real.exp_nat_mul]; ring_nf
              _ ≤ Real.exp (γ - c₅ * L) := Real.exp_le_exp.mpr (by linarith)
              _ = Real.exp γ * Real.exp (-c₅ * L) := by rw [← Real.exp_add]; ring_nf
              _ ≤ 2 * Real.exp (-c₅ * L) :=
                  mul_le_mul_of_nonneg_right hexpγ (Real.exp_pos _).le
      _ = M_mid := by dsimp only [M_mid]; ring
  · exact ⟨le_rfl, hM_mid_pos.le⟩

private lemma stage1_event_E4 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : ℕ → V → V → ℝ)
    {d K r₁ r₀ : ℕ} (hreg : G.IsRegularOfDegree d) (hK_pos : (0 : ℝ) < (K : ℝ))
    {γ c₅ L p : ℝ} (hγ_pos : 0 < γ)
    (hlogd1_pos : 0 < Real.log ((d : ℝ) + 1))
    (hn_pos : (0 : ℝ) < (Fintype.card V : ℝ))
    (hr₀_lt : (r₀ : ℝ) < 20 * L / γ + 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp_eq : p = 4 * (K : ℝ) / (Fintype.card V : ℝ))
    (h6 : 6 / γ ≤ Real.exp (c₅ / 2 * L))
    (hf : (12 * Real.exp 1 / γ) * (Real.log ((d : ℝ) + 1) + 100) +
        (12 * Real.exp 1 / γ) * (20 * Real.log ((d : ℝ) + 1) / γ) * L ≤
        Real.exp (c₅ / 2 * L))
    (hP_nn : ∀ t u v, 0 ≤ P t u v)
    (hP_symm : ∀ t u v, P t u v = P t v u)
    (hP_sum : ∀ t u, ∑ v : V, P t u v = 1)
    (hw₄_bd : ∀ u y : V,
      0 ≤ (if y ∈ graphBall G u r₀ \ graphBall G u r₁ then
        ∑ t ∈ Finset.Ico r₁ r₀, P t y u else 0) ∧
      (if y ∈ graphBall G u r₀ \ graphBall G u r₁ then
        ∑ t ∈ Finset.Ico r₁ r₀, P t y u else 0) ≤ (3 / γ) * Real.exp (-c₅ * L)) :
    let q_fam : V → PMF Bool := fun _ ↦ bernoulliPMF p hp0 hp1
    let π : PMF (V → Bool) := Cslib.Probability.PMF.pi q_fam
    let w₄ : V → V → ℝ := fun u y ↦
      if y ∈ graphBall G u r₀ \ graphBall G u r₁ then ∑ t ∈ Finset.Ico r₁ r₀, P t y u else 0
    let bad₂ : (V → Bool) → V → Prop := fun Y x ↦
      Y x = true ∧ ∃ u ∈ graphBall G x r₀,
        2 * Real.exp 1 * (4 * (r₀ : ℝ) * (K : ℝ) / (Fintype.card V : ℝ)) +
          Real.exp (-(c₅ / 2) * L) ≤ ∑ y : V, if Y y then w₄ u y else 0
    (π.toOuterMeasure
      {Y | (2 : ℝ) / 5 * (K : ℝ) ≤ (#(Finset.univ.filter (bad₂ Y)) : ℝ)}).toReal ≤ 1 / 10 := by
  classical
  intro q_fam π w₄ bad₂
  let n : ℕ := Fintype.card V
  let M_mid : ℝ := (3 / γ) * Real.exp (-c₅ * L)
  have hM_mid_pos : 0 < M_mid := by dsimp only [M_mid]; positivity
  have hM_mid_half : M_mid ≤ (1 / 2) * Real.exp (-(c₅ / 2) * L) := by
    dsimp only [M_mid]
    have h1 : (3 / γ) * Real.exp (-(c₅ / 2) * L) ≤ 1 / 2 := by
      rw [show -(c₅ / 2) * L = -(c₅ / 2 * L) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      have h23 : 2 * (3 / γ) = 6 / γ := by ring
      linarith
    calc
      (3 / γ) * Real.exp (-c₅ * L)
        = (3 / γ) * Real.exp (-(c₅ / 2) * L) * Real.exp (-(c₅ / 2) * L) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ (1 / 2) * Real.exp (-(c₅ / 2) * L) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hbad₂_prob : ∀ x₀ : V, (π.toOuterMeasure {Y | bad₂ Y x₀}).toReal ≤ p / 100 := fun x₀ ↦ by
    let q' : V → PMF Bool := Function.update q_fam x₀ (PMF.pure true)
    have hcond := pi_bool_prob_true_and_le q_fam x₀
      {Y | ∃ u ∈ graphBall G x₀ r₀,
        2 * Real.exp 1 * (4 * (r₀ : ℝ) * (K : ℝ) / (n : ℝ)) + Real.exp (-(c₅ / 2) * L) ≤
          ∑ y : V, if Y y then w₄ u y else 0}
    rw [show (q_fam x₀ true).toReal = p by simp [q_fam, bernoulliPMF_true_toReal]] at hcond
    refine hcond.trans ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hp0
    let B_at : V → Set (V → Bool) := fun u ↦
      {Y | 2 * Real.exp 1 * (4 * (r₀ : ℝ) * (K : ℝ) / (n : ℝ)) +
          (1 / 2) * Real.exp (-(c₅ / 2) * L) ≤
        ∑ y : V, if Y y then (if y = x₀ then 0 else w₄ u y) else 0}
    have hsub : {Y : V → Bool | ∃ u ∈ graphBall G x₀ r₀,
          2 * Real.exp 1 * (4 * (r₀ : ℝ) * (K : ℝ) / (n : ℝ)) + Real.exp (-(c₅ / 2) * L) ≤
            ∑ y : V, if Y y then w₄ u y else 0} ⊆
        ⋃ u ∈ graphBall G x₀ r₀, B_at u := by
      intro Y ⟨u, hu, hge⟩
      refine Set.mem_biUnion hu ?_
      simp only [B_at, Set.mem_ofPred_eq]
      have hdiff : (∑ y : V, if Y y then w₄ u y else 0) -
          (∑ y : V, if Y y then (if y = x₀ then 0 else w₄ u y) else 0) ≤ M_mid := by
        rw [← Finset.sum_sub_distrib]
        have hsingle : ∀ y : V, y ≠ x₀ →
            (if Y y then w₄ u y else 0) -
              (if Y y then (if y = x₀ then 0 else w₄ u y) else 0) = 0 := fun y hy ↦ by
          simp [hy]
        rw [Finset.sum_eq_single x₀ (fun y _ hy ↦ hsingle y hy)
          (fun hx ↦ absurd (Finset.mem_univ x₀) hx)]
        simp only [↓reduceIte]
        split_ifs
        · rw [sub_zero]; exact (hw₄_bd u x₀).2
        · rw [sub_zero]; exact hM_mid_pos.le
      linarith
    refine (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((Cslib.Probability.PMF.pi q').toOuterMeasure.mono hsub)).trans
      ((toOuterMeasure_biUnion_toReal_le _ (graphBall G x₀ r₀) B_at).trans ?_)
    have hBat : ∀ u ∈ graphBall G x₀ r₀,
        ((Cslib.Probability.PMF.pi q').toOuterMeasure (B_at u)).toReal ≤
          Real.exp (-((γ / (12 * Real.exp 1)) * Real.exp (c₅ / 2 * L))) := fun u _ ↦ by
      let w' : V → ℝ := fun y ↦ if y = x₀ then 0 else w₄ u y
      have hw' : ∀ y : V, 0 ≤ w' y ∧ w' y ≤ M_mid := fun y ↦ by
        dsimp only [w']; split_ifs
        · exact ⟨le_rfl, hM_mid_pos.le⟩
        · exact hw₄_bd u y
      have hmean' : ∑ y : V, (q' y true).toReal * w' y ≤
          4 * (r₀ : ℝ) * (K : ℝ) / (n : ℝ) := by
        have hpt : ∀ y : V, (q' y true).toReal * w' y ≤ p * w₄ u y := fun y ↦ by
          dsimp only [w', q']
          by_cases hy : y = x₀
          · subst hy; simp only [↓reduceIte, mul_zero]; exact mul_nonneg hp0 (hw₄_bd u y).1
          · simp only [hy, ↓reduceIte, Function.update_of_ne hy, q_fam,
              bernoulliPMF_true_toReal, le_rfl]
        refine (Finset.sum_le_sum fun y _ ↦ hpt y).trans ?_
        rw [← Finset.mul_sum]
        have hsum_w4 : ∑ y : V, w₄ u y ≤ (r₀ : ℝ) := by
          have hpt2 : ∀ y : V, w₄ u y ≤ ∑ t ∈ Finset.Ico r₁ r₀, P t y u := fun y ↦ by
            dsimp only [w₄]; split_ifs
            · exact le_rfl
            · exact Finset.sum_nonneg fun t _ ↦ hP_nn t y u
          refine (Finset.sum_le_sum fun y _ ↦ hpt2 y).trans ?_
          rw [Finset.sum_comm]
          have hinner : ∀ t ∈ Finset.Ico r₁ r₀, ∑ y : V, P t y u = 1 := fun t _ ↦ by
            simpa [hP_symm t _ u] using hP_sum t u
          rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
          exact_mod_cast Nat.sub_le r₀ r₁
        calc
          p * ∑ y : V, w₄ u y ≤ p * (r₀ : ℝ) := mul_le_mul_of_nonneg_left hsum_w4 hp0
          _ = 4 * (r₀ : ℝ) * (K : ℝ) / (n : ℝ) := by rw [hp_eq]; ring
      have hch := chernoff_scaled_two_e q' w' hM_mid_pos hw' hmean'
        (by positivity : 0 < (1 / 2) * Real.exp (-(c₅ / 2) * L))
      refine hch.trans_eq ?_
      congr 1
      dsimp only [M_mid]
      rw [show c₅ / 2 * L = -(c₅ / 2) * L - (-c₅ * L) by ring, Real.exp_sub]
      field_simp [hγ_pos.ne', (Real.exp_pos 1).ne', (Real.exp_pos (-c₅ * L)).ne']
      ring
    refine (Finset.sum_le_sum hBat).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hball_r₀ : (#(graphBall G x₀ r₀) : ℝ) ≤
        Real.exp ((20 * L / γ + 1) * Real.log ((d : ℝ) + 1)) := by
      calc
        (#(graphBall G x₀ r₀) : ℝ) ≤ (((d + 1) ^ r₀ : ℕ) : ℝ) := by
          exact_mod_cast card_graphBall_le hreg x₀ r₀
        _ = Real.exp ((r₀ : ℝ) * Real.log ((d : ℝ) + 1)) := by
          push_cast
          rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
        _ ≤ Real.exp ((20 * L / γ + 1) * Real.log ((d : ℝ) + 1)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr₀_lt.le hlogd1_pos.le)
    calc
      (#(graphBall G x₀ r₀) : ℝ) *
          Real.exp (-((γ / (12 * Real.exp 1)) * Real.exp (c₅ / 2 * L)))
        ≤ Real.exp ((20 * L / γ + 1) * Real.log ((d : ℝ) + 1)) *
            Real.exp (-((γ / (12 * Real.exp 1)) * Real.exp (c₅ / 2 * L))) :=
          mul_le_mul_of_nonneg_right hball_r₀ (Real.exp_pos _).le
      _ = Real.exp ((20 * L / γ + 1) * Real.log ((d : ℝ) + 1) -
            (γ / (12 * Real.exp 1)) * Real.exp (c₅ / 2 * L)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-100) := by
          apply Real.exp_le_exp.mpr
          have hmul := mul_le_mul_of_nonneg_left hf
            (by positivity : 0 ≤ γ / (12 * Real.exp 1))
          have hsimp : γ / (12 * Real.exp 1) *
              ((12 * Real.exp 1 / γ) * (Real.log ((d : ℝ) + 1) + 100) +
                (12 * Real.exp 1 / γ) * (20 * Real.log ((d : ℝ) + 1) / γ) * L) =
              (20 * L / γ + 1) * Real.log ((d : ℝ) + 1) + 100 := by
            field_simp [hγ_pos.ne', (Real.exp_pos 1).ne']
            ring
          linarith
      _ ≤ 100⁻¹ := by
          rw [Real.exp_neg, inv_eq_one_div, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num)
            (by linarith [Real.add_one_le_exp (100 : ℝ)])
  have hmark := markov_card_bad π bad₂ (by positivity : (0 : ℝ) < 2 / 5 * (K : ℝ))
  refine hmark.trans ?_
  have hsum_le : ∑ x : V, (π.toOuterMeasure {Y | bad₂ Y x}).toReal ≤ (K : ℝ) / 25 := by
    refine (Finset.sum_le_sum fun x _ ↦ hbad₂_prob x).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp_eq]
    field_simp [hn_pos.ne']
    linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Stage 1 Probabilistic Alteration (Well-Spread Terminal Subset)**: for every `2 ≤ d` and
`0 < β ≤ d`, letting `γ = β ^ 2 / (4 d ^ 2)` and `c₅ = γ / (100 log (d + 1))`, there exists a
threshold `L₁ ≥ 4` (depending only on `d, β`) such that on every finite `d`-regular graph `G`
with `3 ≤ |V|` and `L₁ ≤ L := log (log |V|)`, equipped with any symmetric stochastic kernel
`P : ℕ → V → V → ℝ` satisfying `|P t u v - 1 / |V|| ≤ (1 - γ) ^ t` and finite-speed propagation in
`graphBall G u t`, for every `32 ≤ K` with `α := K * log |V| / |V| < 1 / 2`, there exists a subset
`R : Finset V` of cardinality `K` such that every radius-`r₁` ball (`r₁ = ⌊L / (100 log (d + 1))⌋₊`)
contains at most `2` vertices of `R` and the total transition mass from `R \ graphBall G u r₁` to
`u` over `t < T = ⌈2 log |V| / γ⌉₊` is at most `(48 e / γ) * α + 2 * exp (-(c₅ / 2) * L)`. -/
theorem exists_well_spread_subset_threshold (d : ℕ) (hd : 2 ≤ d)
    {β : ℝ} (hβ : 0 < β) (hβd : β ≤ (d : ℝ)) :
    let γ : ℝ := β ^ 2 / (4 * (d : ℝ) ^ 2)
    let c₅ : ℝ := γ / (100 * Real.log ((d : ℝ) + 1))
    ∃ L₁ : ℝ, 4 ≤ L₁ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsRegularOfDegree d → 3 ≤ Fintype.card V →
        L₁ ≤ Real.log (Real.log (Fintype.card V : ℝ)) →
        ∀ (P : ℕ → V → V → ℝ),
          let n := Fintype.card V
          let L := Real.log (Real.log (n : ℝ))
          let T := ⌈2 * Real.log (n : ℝ) / γ⌉₊
          let r₁ := ⌊L / (100 * Real.log ((d : ℝ) + 1))⌋₊
          (∀ t u v, 0 ≤ P t u v) →
          (∀ t u v, P t u v = P t v u) →
          (∀ t u, ∑ v : V, P t u v = 1) →
          (∀ t u v, |P t u v - 1 / (n : ℝ)| ≤ (1 - γ) ^ t) →
          (∀ t u v, v ∉ graphBall G u t → P t u v = 0) →
          ∀ {K : ℕ}, 32 ≤ K →
            (K : ℝ) * Real.log (n : ℝ) / (n : ℝ) < 1 / 2 →
            ∃ R : Finset V, #R = K ∧
              (∀ u : V, #(R ∩ graphBall G u r₁) ≤ 2) ∧
              ∀ u : V,
                ∑ x ∈ R \ graphBall G u r₁, ∑ t ∈ Finset.range T, P t x u ≤
                  (48 * Real.exp 1 / γ) * ((K : ℝ) * Real.log (n : ℝ) / (n : ℝ)) +
                    2 * Real.exp (-(c₅ / 2) * L) := by
  intro γ c₅
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogd1 : 1 < Real.log ((d : ℝ) + 1) := by
    have h3 : ((3 : ℕ) : ℝ) ≤ (d : ℝ) + 1 := by norm_num; linarith
    exact lt_of_lt_of_le (one_lt_log_of_three_le (le_refl 3))
      (Real.log_le_log (by norm_num) h3)
  have hlogd1_pos : 0 < Real.log ((d : ℝ) + 1) := zero_lt_one.trans hlogd1
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hγ_le : γ ≤ 1 / 4 := by
    dsimp only [γ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg ((d : ℝ) - β)]
  have hc₅_pos : 0 < c₅ := by dsimp only [c₅]; positivity
  have hc₅_lt1 : c₅ < 1 := by
    dsimp only [c₅]
    rw [div_lt_one (by positivity)]
    nlinarith
  obtain ⟨L_a, hL_a⟩ := exists_linear_le_exp 1 zero_lt_one 2 (20 / γ)
  obtain ⟨L_b, hL_b⟩ := exists_linear_le_exp 1 zero_lt_one (Real.log 3 + 1) 21
  obtain ⟨L_c, hL_c⟩ := exists_linear_le_exp 18 (by norm_num) (4 * Real.exp 1 / γ * 4)
    (4 * Real.exp 1 / γ)
  obtain ⟨L_d, hL_d⟩ := exists_linear_le_exp (197 / 100) (by norm_num) 400 0
  obtain ⟨L_e, hL_e⟩ := exists_linear_le_exp (c₅ / 2) (by positivity) (6 / γ) 0
  obtain ⟨L_f, hL_f⟩ := exists_linear_le_exp (c₅ / 2) (by positivity)
    ((12 * Real.exp 1 / γ) * (Real.log ((d : ℝ) + 1) + 100))
    ((12 * Real.exp 1 / γ) * (20 * Real.log ((d : ℝ) + 1) / γ))
  obtain ⟨L_g, hL_g⟩ := exists_linear_le_exp 1 zero_lt_one (Real.log (20 + γ) + 1) (1 + c₅)
  let L₁ : ℝ := max 4 (max (max L_a L_b) (max (max L_c L_d) (max L_e (max L_f L_g))))
  refine ⟨L₁, le_max_left _ _, ?_⟩
  intro V _ _ G _ hreg hn hL₁ P n L T r₁ hP_nn hP_symm hP_sum hP_mix hP_ball K hK hα_lt
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_gt1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans hlog_gt1
  have hL_ge4 : 4 ≤ L := (le_max_left _ _).trans hL₁
  have hL_pos : 0 < L := by linarith
  have hexpL : Real.exp L = Real.log (n : ℝ) := Real.exp_log hlog_pos
  have hexpexpL : Real.exp (Real.exp L) = (n : ℝ) := by rw [hexpL, Real.exp_log hn_pos]
  have hLa : L_a ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hL₁
  have hLb : L_b ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_right _ _))) hL₁
  have hLc : L_c ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hL₁
  have hLd : L_d ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hL₁
  have hLe : L_e ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _)))) hL₁
  have hLf : L_f ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hL₁
  have hLg : L_g ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hL₁
  let α : ℝ := (K : ℝ) * Real.log (n : ℝ) / (n : ℝ)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  let r₀ : ℕ := ⌈20 * L / γ⌉₊
  have hr₀_ge : 20 * L / γ ≤ (r₀ : ℝ) := Nat.le_ceil _
  have hr₀_lt : (r₀ : ℝ) < 20 * L / γ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hr₁_le : (r₁ : ℝ) ≤ L / (100 * Real.log ((d : ℝ) + 1)) := Nat.floor_le (by positivity)
  have hr₁_gt : L / (100 * Real.log ((d : ℝ) + 1)) - 1 < (r₁ : ℝ) := by
    linarith [Nat.lt_floor_add_one (L / (100 * Real.log ((d : ℝ) + 1)))]
  have hr₁_le_r₀ : r₁ ≤ r₀ := by
    have h1 : (r₁ : ℝ) ≤ (r₀ : ℝ) := by
      have hdiv : L / (100 * Real.log ((d : ℝ) + 1)) ≤ 20 * L / γ := by
        rw [div_le_div_iff₀ (by positivity) hγ_pos]
        nlinarith
      exact hr₁_le.trans (hdiv.trans hr₀_ge)
    exact_mod_cast h1
  have hr₀_le_T : r₀ ≤ T := by
    have h1 : (r₀ : ℝ) ≤ 2 * Real.log (n : ℝ) / γ := by
      have ha := hL_a L hLa
      rw [one_mul, hexpL] at ha
      have hmul := mul_le_mul_of_nonneg_left ha hγ_pos.le
      have hsimp : γ * (2 + 20 / γ * L) = 2 * γ + 20 * L := by
        field_simp [hγ_pos.ne']
      have hγlog : γ * Real.log (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by nlinarith
      have h20 : 20 * L / γ + 1 ≤ 2 * Real.log (n : ℝ) / γ := by
        rw [show 20 * L / γ + 1 = (20 * L + γ) / γ by field_simp [hγ_pos.ne']]
        exact div_le_div_of_nonneg_right (by linarith) hγ_pos.le
      linarith
    have h2 : (r₀ : ℝ) ≤ (T : ℝ) := h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have hT_le : (T : ℝ) ≤ 3 * Real.exp L / γ := by
    have hT_lt : (T : ℝ) < 2 * Real.log (n : ℝ) / γ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1_le : 1 ≤ Real.exp L / γ := by
      rw [one_le_div hγ_pos]
      linarith [Real.add_one_le_exp L]
    rw [← hexpL] at hT_lt
    have hsum3 : 2 * Real.exp L / γ + Real.exp L / γ = 3 * Real.exp L / γ := by ring
    linarith
  let p : ℝ := 4 * (K : ℝ) / (n : ℝ)
  have hp_eq : p = 4 * α / Real.exp L := by
    dsimp only [p, α]
    rw [hexpL]
    field_simp [hn_pos.ne', hlog_pos.ne']
  have hp0 : 0 ≤ p := by dsimp only [p]; positivity
  have hp_le_two_exp : p ≤ 2 / Real.exp L := by
    rw [hp_eq]
    exact div_le_div_of_nonneg_right (by linarith) (Real.exp_pos L).le
  have hp1 : p ≤ 1 := by
    refine hp_le_two_exp.trans ?_
    rw [div_le_one (Real.exp_pos L)]
    linarith [Real.add_one_le_exp L]
  let q_fam : V → PMF Bool := fun _ ↦ bernoulliPMF p hp0 hp1
  let π : PMF (V → Bool) := Cslib.Probability.PMF.pi q_fam
  let S : (V → Bool) → Finset V := fun Y ↦ Finset.univ.filter fun x ↦ Y x = true
  let E₁ : Set (V → Bool) := {Y | (#(S Y) : ℝ) ≤ 3 * (K : ℝ)}
  have hE₁ : (π.toOuterMeasure E₁).toReal ≤ 1 / 5 :=
    stage1_event_E1 hK hp0 hp1 rfl hn_pos
  let w₂ : V → V → ℝ := fun u x ↦ ∑ t ∈ Finset.Ico r₀ T, P t x u
  let E₂_at : V → Set (V → Bool) := fun u ↦
    {Y | 2 * Real.exp 1 * (4 * (T : ℝ) * (K : ℝ) / (n : ℝ)) + Real.exp (-(c₅ / 2) * L) ≤
      ∑ x : V, if Y x then w₂ u x else 0}
  let E₂ : Set (V → Bool) := ⋃ u ∈ (Finset.univ : Finset V), E₂_at u
  have hE₂ : (π.toOuterMeasure E₂).toReal ≤ 1 / 5 :=
    stage1_event_E2 P hγ_pos hγ_le hc₅_lt1 hL_ge4 hn_pos hexpL hexpexpL
      (by simpa [one_mul] using hL_b L hLb) (hL_c L hLc) hr₀_ge hr₀_le_T hT_le hp0 hp1 rfl
      hP_nn hP_symm hP_sum hP_mix
  let bad₁ : (V → Bool) → V → Prop := fun Y x ↦
    Y x = true ∧ ∃ u ∈ graphBall G x r₁, 3 ≤ #(S Y ∩ graphBall G u r₁)
  let E₃ : Set (V → Bool) :=
    {Y | (2 : ℝ) / 5 * (K : ℝ) ≤ (#(Finset.univ.filter (bad₁ Y)) : ℝ)}
  have hE₃ : (π.toOuterMeasure E₃).toReal ≤ 1 / 10 :=
    stage1_event_E3 G hreg hK_pos hn_pos hlogd1_pos hr₁_le hp0 hp1 rfl hp_le_two_exp
      (by linarith [hL_d L hLd])
  let w₄ : V → V → ℝ := fun u y ↦
    if y ∈ graphBall G u r₀ \ graphBall G u r₁ then ∑ t ∈ Finset.Ico r₁ r₀, P t y u else 0
  have hw₄_bd : ∀ u y : V, 0 ≤ w₄ u y ∧ w₄ u y ≤ (3 / γ) * Real.exp (-c₅ * L) :=
    stage1_w4_bound G P rfl hγ_pos hγ_le hL_ge4 hn_pos hexpexpL hr₁_gt hr₁_le_r₀ hr₀_lt
      (by simpa [one_mul] using hL_g L hLg) hP_nn hP_mix
  let bad₂ : (V → Bool) → V → Prop := fun Y x ↦
    Y x = true ∧ ∃ u ∈ graphBall G x r₀,
      2 * Real.exp 1 * (4 * (r₀ : ℝ) * (K : ℝ) / (n : ℝ)) + Real.exp (-(c₅ / 2) * L) ≤
        ∑ y : V, if Y y then w₄ u y else 0
  let E₄ : Set (V → Bool) :=
    {Y | (2 : ℝ) / 5 * (K : ℝ) ≤ (#(Finset.univ.filter (bad₂ Y)) : ℝ)}
  have hE₄ : (π.toOuterMeasure E₄).toReal ≤ 1 / 10 :=
    stage1_event_E4 G P hreg hK_pos hγ_pos hlogd1_pos hn_pos hr₀_lt hp0 hp1 rfl
      (by linarith [hL_e L hLe]) (hL_f L hLf) hP_nn hP_symm hP_sum hw₄_bd
  -- Union bound of all 4 events: `1/5 + 1/5 + 1/10 + 1/10 = 3/5 < 1`.
  let E_all : Set (V → Bool) := E₁ ∪ (E₂ ∪ (E₃ ∪ E₄))
  have hE_all_lt : (π.toOuterMeasure E_all).toReal < 1 := by
    have h1 := ENNReal.toReal_le_add
      (MeasureTheory.measure_union_le (μ := π.toOuterMeasure) E₁ (E₂ ∪ (E₃ ∪ E₄)))
      (Cslib.Probability.PMF.toOuterMeasure_ne_top π E₁)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top π (E₂ ∪ (E₃ ∪ E₄)))
    have h2 := ENNReal.toReal_le_add
      (MeasureTheory.measure_union_le (μ := π.toOuterMeasure) E₂ (E₃ ∪ E₄))
      (Cslib.Probability.PMF.toOuterMeasure_ne_top π E₂)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top π (E₃ ∪ E₄))
    have h3 := ENNReal.toReal_le_add
      (MeasureTheory.measure_union_le (μ := π.toOuterMeasure) E₃ E₄)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top π E₃)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top π E₄)
    linarith
  have hex : ∃ Y : V → Bool, Y ∉ E_all := by
    by_contra hall
    push Not at hall
    have huniv : E_all = Set.univ := Set.eq_univ_iff_forall.mpr hall
    have h1 : (π.toOuterMeasure E_all).toReal = 1 := by
      rw [huniv, PMF.toOuterMeasure_apply, Set.indicator_univ, π.tsum_coe, ENNReal.toReal_one]
    linarith
  obtain ⟨Y, hY_good⟩ := hex
  have hnot1 : Y ∉ E₁ := fun h ↦ hY_good (Or.inl h)
  have hnot2 : Y ∉ E₂ := fun h ↦ hY_good (Or.inr (Or.inl h))
  have hnot3 : Y ∉ E₃ := fun h ↦ hY_good (Or.inr (Or.inr (Or.inl h)))
  have hnot4 : Y ∉ E₄ := fun h ↦ hY_good (Or.inr (Or.inr (Or.inr h)))
  let B1 : Finset V := Finset.univ.filter (bad₁ Y)
  let B2 : Finset V := Finset.univ.filter (bad₂ Y)
  let S' : Finset V := S Y \ (B1 ∪ B2)
  have hS'_ge : K ≤ #S' := by
    have hS_gt : 3 * (K : ℝ) < (#(S Y) : ℝ) := lt_of_not_ge hnot1
    have hB1_lt : (#B1 : ℝ) < 2 / 5 * (K : ℝ) := lt_of_not_ge hnot3
    have hB2_lt : (#B2 : ℝ) < 2 / 5 * (K : ℝ) := lt_of_not_ge hnot4
    have hsub : #(S Y) ≤ #S' + #(B1 ∪ B2) := by
      dsimp only [S']
      have := Finset.card_sdiff_add_card_inter (S Y) (B1 ∪ B2)
      have hinter : #(S Y ∩ (B1 ∪ B2)) ≤ #(B1 ∪ B2) := Finset.card_le_card Finset.inter_subset_right
      omega
    have hunion : #(B1 ∪ B2) ≤ #B1 + #B2 := Finset.card_union_le B1 B2
    have hS'_real : (K : ℝ) ≤ (#S' : ℝ) := by
      have h1 : (#(S Y) : ℝ) ≤ (#S' : ℝ) + (#B1 : ℝ) + (#B2 : ℝ) := by
        exact_mod_cast (show #(S Y) ≤ #S' + #B1 + #B2 by omega)
      linarith
    exact_mod_cast hS'_real
  obtain ⟨R, hRS', hR_card⟩ := Finset.exists_subset_card_eq hS'_ge
  have hR_sub_S : R ⊆ S Y := hRS'.trans Finset.sdiff_subset
  refine ⟨R, hR_card, ?_, ?_⟩
  · intro u
    by_contra hgt
    push Not at hgt
    have hne : (R ∩ graphBall G u r₁).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hne
    have hxR : x ∈ R := (Finset.mem_inter.mp hx).1
    have hxB : x ∈ graphBall G u r₁ := (Finset.mem_inter.mp hx).2
    have hxS' : x ∈ S' := hRS' hxR
    have hxS : Y x = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxS').1).2
    have hx_not_B1 : x ∉ B1 := fun h ↦ (Finset.mem_sdiff.mp hxS').2 (Finset.mem_union_left _ h)
    apply hx_not_B1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS, u,
      mem_graphBall_symm.mp hxB, ?_⟩
    exact (by omega : 3 ≤ #(R ∩ graphBall G u r₁)).trans
      (Finset.card_le_card (Finset.inter_subset_inter_right hR_sub_S))
  · intro u
    have hsplit : ∀ x ∈ R \ graphBall G u r₁,
        ∑ t ∈ Finset.range T, P t x u =
          ∑ t ∈ Finset.Ico r₁ r₀, P t x u + ∑ t ∈ Finset.Ico r₀ T, P t x u := fun x hx ↦ by
      have hrange : Finset.range T =
          Finset.range r₁ ∪ (Finset.Ico r₁ r₀ ∪ Finset.Ico r₀ T) := by
        ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hd1 : Disjoint (Finset.range r₁) (Finset.Ico r₁ r₀ ∪ Finset.Ico r₀ T) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico] at ht1 ht2
        omega
      have hd2 : Disjoint (Finset.Ico r₁ r₀) (Finset.Ico r₀ T) := by
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [Finset.mem_Ico] at ht1 ht2
        omega
      rw [hrange, Finset.sum_union hd1, Finset.sum_union hd2]
      have hzero : ∑ t ∈ Finset.range r₁, P t x u = 0 := by
        refine Finset.sum_eq_zero fun t ht ↦ ?_
        rw [hP_symm t x u]
        exact hP_ball t u x fun hmem ↦
          (Finset.mem_sdiff.mp hx).2 (graphBall_mono G u (Finset.mem_range.mp ht).le hmem)
      rw [hzero, zero_add]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hmid_le : ∑ x ∈ R \ graphBall G u r₁, ∑ t ∈ Finset.Ico r₁ r₀, P t x u ≤
        2 * Real.exp 1 * (4 * (r₀ : ℝ) * (K : ℝ) / (n : ℝ)) + Real.exp (-(c₅ / 2) * L) := by
      by_cases hne : (R ∩ graphBall G u r₀).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hne
        have hx₀R : x₀ ∈ R := (Finset.mem_inter.mp hx₀).1
        have hx₀B : x₀ ∈ graphBall G u r₀ := (Finset.mem_inter.mp hx₀).2
        have hx₀S' : x₀ ∈ S' := hRS' hx₀R
        have hx₀S : Y x₀ = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx₀S').1).2
        have hx₀_not_B2 : x₀ ∉ B2 :=
          fun h ↦ (Finset.mem_sdiff.mp hx₀S').2 (Finset.mem_union_right _ h)
        have hlt : ∑ y : V, (if Y y then w₄ u y else 0) <
            2 * Real.exp 1 * (4 * (r₀ : ℝ) * (K : ℝ) / (n : ℝ)) + Real.exp (-(c₅ / 2) * L) := by
          by_contra hge
          push Not at hge
          exact hx₀_not_B2 (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hx₀S, u, mem_graphBall_symm.mp hx₀B, hge⟩)
        refine le_trans ?_ hlt.le
        have hzero_out : ∀ x ∈ R \ graphBall G u r₁,
            ∑ t ∈ Finset.Ico r₁ r₀, P t x u = (if Y x then w₄ u x else 0) := fun x hx ↦ by
          have hxY : Y x = true := (Finset.mem_filter.mp (hR_sub_S (Finset.mem_sdiff.mp hx).1)).2
          rw [ite_eq_left hxY]
          dsimp only [w₄]
          by_cases hxB0 : x ∈ graphBall G u r₀
          · have hmem : x ∈ graphBall G u r₀ \ graphBall G u r₁ :=
              Finset.mem_sdiff.mpr ⟨hxB0, (Finset.mem_sdiff.mp hx).2⟩
            rw [ite_eq_left hmem]
          · have hnot : x ∉ graphBall G u r₀ \ graphBall G u r₁ :=
              fun h ↦ hxB0 (Finset.mem_sdiff.mp h).1
            rw [ite_eq_right hnot]
            refine Finset.sum_eq_zero fun t ht ↦ ?_
            rw [hP_symm t x u]
            exact hP_ball t u x fun hmem ↦
              hxB0 (graphBall_mono G u (Finset.mem_Ico.mp ht).2.le hmem)
        rw [Finset.sum_congr rfl hzero_out]
        exact Finset.sum_le_univ_sum_of_nonneg fun y ↦ by
          split_ifs
          · exact (hw₄_bd u y).1
          · exact le_rfl
      · have hzero : ∑ x ∈ R \ graphBall G u r₁, ∑ t ∈ Finset.Ico r₁ r₀, P t x u = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun t ht ↦ ?_
          rw [hP_symm t x u]
          exact hP_ball t u x fun hmem ↦ hne ⟨x, Finset.mem_inter.mpr
            ⟨(Finset.mem_sdiff.mp hx).1, graphBall_mono G u (Finset.mem_Ico.mp ht).2.le hmem⟩⟩
        rw [hzero]
        positivity
    have htail_le : ∑ x ∈ R \ graphBall G u r₁, ∑ t ∈ Finset.Ico r₀ T, P t x u ≤
        2 * Real.exp 1 * (4 * (T : ℝ) * (K : ℝ) / (n : ℝ)) + Real.exp (-(c₅ / 2) * L) := by
      have hnot_u : Y ∉ E₂_at u := fun hu ↦ hnot2 (Set.mem_biUnion (Finset.mem_univ u) hu)
      have hlt : ∑ x : V, (if Y x then w₂ u x else 0) <
          2 * Real.exp 1 * (4 * (T : ℝ) * (K : ℝ) / (n : ℝ)) + Real.exp (-(c₅ / 2) * L) :=
        lt_of_not_ge hnot_u
      refine le_trans ?_ hlt.le
      have hpt : ∀ x ∈ R \ graphBall G u r₁,
          ∑ t ∈ Finset.Ico r₀ T, P t x u = if Y x then w₂ u x else 0 := fun x hx ↦ by
        have hxY : Y x = true := (Finset.mem_filter.mp (hR_sub_S (Finset.mem_sdiff.mp hx).1)).2
        rw [ite_eq_left hxY]
      rw [Finset.sum_congr rfl hpt]
      exact Finset.sum_le_univ_sum_of_nonneg fun x ↦ by
        split_ifs
        · exact Finset.sum_nonneg fun t _ ↦ hP_nn t x u
        · exact le_rfl
    have hsum_terms : 2 * Real.exp 1 * (4 * (r₀ : ℝ) * (K : ℝ) / (n : ℝ)) +
          2 * Real.exp 1 * (4 * (T : ℝ) * (K : ℝ) / (n : ℝ)) ≤
        (48 * Real.exp 1 / γ) * α := by
      have hr0T : (r₀ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hr₀_le_T
      have h1 : 2 * Real.exp 1 * (4 * (r₀ : ℝ) * (K : ℝ) / (n : ℝ)) +
          2 * Real.exp 1 * (4 * (T : ℝ) * (K : ℝ) / (n : ℝ)) ≤
          16 * Real.exp 1 * ((T : ℝ) * (K : ℝ) / (n : ℝ)) := by
        have hle := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hr0T hK_pos.le) hn_pos.le
        have hle2 : 2 * Real.exp 1 * (4 * (r₀ : ℝ) * (K : ℝ) / (n : ℝ)) ≤
            2 * Real.exp 1 * (4 * (T : ℝ) * (K : ℝ) / (n : ℝ)) := by
          have h4 := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 8 * Real.exp 1)
          linarith [show 8 * Real.exp 1 * ((r₀ : ℝ) * (K : ℝ) / (n : ℝ)) =
              2 * Real.exp 1 * (4 * (r₀ : ℝ) * (K : ℝ) / (n : ℝ)) by ring,
            show 8 * Real.exp 1 * ((T : ℝ) * (K : ℝ) / (n : ℝ)) =
              2 * Real.exp 1 * (4 * (T : ℝ) * (K : ℝ) / (n : ℝ)) by ring]
        linarith [show 2 * Real.exp 1 * (4 * (T : ℝ) * (K : ℝ) / (n : ℝ)) +
            2 * Real.exp 1 * (4 * (T : ℝ) * (K : ℝ) / (n : ℝ)) =
            16 * Real.exp 1 * ((T : ℝ) * (K : ℝ) / (n : ℝ)) by ring]
      refine h1.trans ?_
      have h2 : (T : ℝ) * (K : ℝ) / (n : ℝ) ≤ (3 / γ) * α := by
        dsimp only [α]
        rw [← hexpL]
        have hmul := mul_le_mul_of_nonneg_right hT_le hK_pos.le
        have hdiv := div_le_div_of_nonneg_right hmul hn_pos.le
        linarith [show 3 * Real.exp L / γ * (K : ℝ) / (n : ℝ) =
          3 / γ * ((K : ℝ) * Real.exp L / (n : ℝ)) by ring]
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 16 * Real.exp 1)
      linarith [show 16 * Real.exp 1 * (3 / γ * α) = 48 * Real.exp 1 / γ * α by ring]
    linarith

end Stage1Alteration

end PaperLib.ExpanderRouting
