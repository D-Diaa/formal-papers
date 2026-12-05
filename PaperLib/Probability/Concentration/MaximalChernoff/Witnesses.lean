module

public import PaperLib.Probability.Concentration.MaximalChernoff.Core
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Maximal and Varying-Rate Sequential Chernoff Witnesses

This module provides explicit positive and sharpness witnesses for
`PaperLib.Probability.Concentration.MaximalChernoff.Core`:

1. `ProbabilityTheory.exists_nontrivial_varying_sequential_chernoff_witness`: dependent adapted
   process on `Fin 2 → Bool` with strictly varying conditional drift bounds (`p_hi 0 ≠ p_hi 1`,
   `p_lo 0 ≠ p_lo 1`) and strictly positive upper- and lower-tail probabilities.
2. `ProbabilityTheory.exists_nontrivial_maximal_chernoff_witness`: independent fair bit indicators
   on `Fin 2 → Bool` exhibiting a strict gap between endpoint and running-maximum tail
   probabilities (`1 / 4 < 1 / 2`), together with infinite product `Ber((1 : ℝ), 0, 1 / 2)`
   coordinate witnesses.
3. `ProbabilityTheory.exists_average_mean_violates_maximal_chernoff`: sharpness counterexample
   showing that replacing the per-step drift hypothesis `∫ ω, X j ω ∂P ≤ p` (`j < n`) by the
   weaker average-drift hypothesis `∑ j < n, ∫ ω, X j ω ∂P ≤ n * p` violates Doob's maximal
   Chernoff inequality.

## Main declarations

- `ProbabilityTheory.exists_nontrivial_varying_sequential_chernoff_witness`,
  `ProbabilityTheory.exists_nontrivial_maximal_chernoff_witness`,
  `ProbabilityTheory.exists_average_mean_violates_maximal_chernoff`
-/

@[expose] public section

open MeasureTheory Real Set
open scoped ProbabilityTheory unitInterval ENNReal

namespace ProbabilityTheory

section Witnesses

private noncomputable def twoBitProb : Measure (Fin 2 → Bool) := (4 : ℝ≥0∞)⁻¹ • Measure.count

private lemma isProbabilityMeasure_twoBitProb : IsProbabilityMeasure twoBitProb := by
  constructor
  rw [twoBitProb, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    show Fintype.card (Fin 2 → Bool) = 4 by decide]
  simp [ENNReal.inv_mul_cancel]

private def twoBit (a b : Bool) : Fin 2 → Bool := Fin.cons a (Fin.cons b Fin.elim0)

private lemma twoBit_zero (a b : Bool) : twoBit a b 0 = a := rfl

private lemma twoBit_one (a b : Bool) : twoBit a b 1 = b := rfl

private def bitVar (j : ℕ) (ω : Fin 2 → Bool) : ℝ :=
  match j with | 0 => if ω 0 then 1 else 0 | 1 => if ω 1 then 1 else 0 | _ + 2 => 0

private lemma sum_range_two_bitVar (a b : Bool) :
    ∑ j ∈ Finset.range 2, bitVar j (twoBit a b) =
      (if a then (1 : ℝ) else 0) + (if b then 1 else 0) := by
  rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]; rfl

private lemma sum_twoBit (f : (Fin 2 → Bool) → ℝ) :
    ∑ ω : Fin 2 → Bool, f ω =
      f (twoBit true true) + f (twoBit true false) +
      f (twoBit false true) + f (twoBit false false) := by
  rw [show (Finset.univ : Finset (Fin 2 → Bool)) =
    {twoBit true true, twoBit true false, twoBit false true, twoBit false false} by decide]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show twoBit true true ≠ twoBit true false by decide,
    show twoBit true true ≠ twoBit false true by decide,
    show twoBit true true ≠ twoBit false false by decide,
    show twoBit true false ≠ twoBit false true by decide,
    show twoBit true false ≠ twoBit false false by decide,
    show twoBit false true ≠ twoBit false false by decide, or_self, not_false_eq_true]
  ring

private lemma integral_twoBitProb (f : (Fin 2 → Bool) → ℝ) :
    ∫ ω, f ω ∂twoBitProb = (∑ ω : Fin 2 → Bool, f ω) / 4 := by
  rw [twoBitProb, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    MeasureTheory.integral_count, smul_eq_mul, inv_mul_eq_div]

private lemma twoBitProb_real_apply (s : Set (Fin 2 → Bool)) :
    twoBitProb.real s = (∑ ω : Fin 2 → Bool, s.indicator (fun _ ↦ (1 : ℝ)) ω) / 4 := by
  rw [← integral_indicator_one (μ := twoBitProb) MeasurableSet.of_discrete, integral_twoBitProb]
  rfl

private lemma twoBitProb_real_of_T {P : (Fin 2 → Bool) → Prop}
    (h11 : P (twoBit true true)) (h10 : P (twoBit true false))
    (h01 : ¬ P (twoBit false true)) (h00 : ¬ P (twoBit false false)) :
    twoBitProb.real {ω | P ω} = 1 / 2 := by
  rw [twoBitProb_real_apply, sum_twoBit]; simp [Set.indicator, h11, h10, h01, h00]; norm_num

private lemma twoBitProb_real_of_F {P : (Fin 2 → Bool) → Prop}
    (h11 : ¬ P (twoBit true true)) (h10 : ¬ P (twoBit true false))
    (h01 : P (twoBit false true)) (h00 : P (twoBit false false)) :
    twoBitProb.real {ω | P ω} = 1 / 2 := by
  rw [twoBitProb_real_apply, sum_twoBit]; simp [Set.indicator, h11, h10, h01, h00]; norm_num

private lemma twoBitProb_real_of_TT {P : (Fin 2 → Bool) → Prop}
    (h11 : P (twoBit true true)) (h10 : ¬ P (twoBit true false))
    (h01 : ¬ P (twoBit false true)) (h00 : ¬ P (twoBit false false)) :
    twoBitProb.real {ω | P ω} = 1 / 4 := by
  rw [twoBitProb_real_apply, sum_twoBit]; simp [Set.indicator, h11, h10, h01, h00]

private lemma twoBitProb_real_of_FF {P : (Fin 2 → Bool) → Prop}
    (h11 : ¬ P (twoBit true true)) (h10 : ¬ P (twoBit true false))
    (h01 : ¬ P (twoBit false true)) (h00 : P (twoBit false false)) :
    twoBitProb.real {ω | P ω} = 1 / 4 := by
  rw [twoBitProb_real_apply, sum_twoBit]; simp [Set.indicator, h11, h10, h01, h00]

private lemma condExp_bot_twoBitProb (f : (Fin 2 → Bool) → ℝ) (c : ℝ)
    (hsum : ∑ ω : Fin 2 → Bool, f ω = 4 * c) :
    twoBitProb[f | ⊥] =ᵐ[twoBitProb] fun _ ↦ c := by
  have : IsProbabilityMeasure twoBitProb := isProbabilityMeasure_twoBitProb
  refine (ae_eq_condExp_of_forall_setIntegral_eq bot_le (Integrable.of_finite (μ := twoBitProb))
    (fun _ _ _ ↦ (integrable_const c).integrableOn) ?_
    stronglyMeasurable_const.aestronglyMeasurable).symm
  intro s hs _; rcases MeasurableSpace.measurableSet_bot_iff.mp hs with rfl | rfl
  · simp
  · rw [setIntegral_univ, setIntegral_univ, integral_twoBitProb, integral_twoBitProb, hsum,
      sum_twoBit]
    ring

private lemma condExp_firstBit_twoBitProb (f : (Fin 2 → Bool) → ℝ) (a b : ℝ)
    (hT : f (twoBit true true) + f (twoBit true false) = 2 * a)
    (hF : f (twoBit false true) + f (twoBit false false) = 2 * b) :
    twoBitProb[f | MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 0) ⊤] =ᵐ[twoBitProb]
      fun ω ↦ if ω 0 then a else b := by
  have : IsProbabilityMeasure twoBitProb := isProbabilityMeasure_twoBitProb
  let g : (Fin 2 → Bool) → ℝ := fun ω ↦ if ω 0 then a else b
  have hg_meas : StronglyMeasurable[MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 0) ⊤] g := by
    refine Measurable.stronglyMeasurable ?_
    change Measurable[MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 0) ⊤]
      ((fun x : Bool ↦ if x then a else b) ∘ fun ω : Fin 2 → Bool ↦ ω 0)
    exact Measurable.comp (fun _ _ ↦ trivial) (comap_measurable _)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (fun _ _ ↦ MeasurableSet.of_discrete)
    (Integrable.of_finite (μ := twoBitProb))
    (fun _ _ _ ↦ (Integrable.of_finite (μ := twoBitProb)).integrableOn) ?_
    hg_meas.aestronglyMeasurable).symm
  rintro s ⟨t, -, rfl⟩ _
  rw [← integral_indicator MeasurableSet.of_discrete, integral_twoBitProb,
    ← integral_indicator MeasurableSet.of_discrete, integral_twoBitProb, sum_twoBit, sum_twoBit]
  congr 1
  by_cases ht : true ∈ t <;> by_cases hf : false ∈ t <;>
    simp only [g, twoBit_zero, Set.indicator, Set.mem_preimage, ht, hf, ↓reduceIte,
      Bool.false_eq_true] <;> linarith

private lemma twoBit_finset_eq {s : Finset ℕ} (hs : ∀ j ∈ s, j < 2) :
    s = {0, 1} ∨ s = {0} ∨ s = {1} ∨ s = ∅ := by
  have hlt : ∀ j ∈ s, j = 0 ∨ j = 1 := fun j hj ↦ (by have := hs j hj; omega)
  by_cases h0 : 0 ∈ s <;> by_cases h1 : 1 ∈ s
  · exact Or.inl (by ext j; simp only [Finset.mem_insert, Finset.mem_singleton]; exact
      ⟨hlt j, by rintro (rfl | rfl) <;> assumption⟩)
  · exact Or.inr (Or.inl (by ext j; simp only [Finset.mem_singleton]; exact
      ⟨fun hj ↦ (hlt j hj).elim id fun h ↦ absurd (h ▸ hj) h1, by rintro rfl; exact h0⟩))
  · exact Or.inr (Or.inr (Or.inl (by ext j; simp only [Finset.mem_singleton]; exact
      ⟨fun hj ↦ (hlt j hj).elim (fun h ↦ absurd (h ▸ hj) h0) id, by rintro rfl; exact h1⟩)))
  · refine Or.inr (Or.inr (Or.inr ?_))
    ext j; simp only [Finset.notMem_empty, iff_false]
    intro hj; exact (hlt j hj).elim (fun h ↦ h0 (h ▸ hj)) fun h ↦ h1 (h ▸ hj)

private lemma iIndepFun_twoBitProb_of_ge_two {X : ℕ → (Fin 2 → Bool) → ℝ}
    (hge2 : ∀ j ≥ 2, X j = fun _ ↦ 0)
    (hpair : ∀ A B : Set ℝ,
      twoBitProb (X 0 ⁻¹' A ∩ X 1 ⁻¹' B) = twoBitProb (X 0 ⁻¹' A) * twoBitProb (X 1 ⁻¹' B)) :
    iIndepFun X twoBitProb := by
  have : IsProbabilityMeasure twoBitProb := isProbabilityMeasure_twoBitProb
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s S hS
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hbig : ∃ a ∈ s, 2 ≤ a
    · obtain ⟨a, has, ha2⟩ := hbig
      have ih' := ih (s.erase a) (Finset.erase_ssubset has)
        (fun i hi ↦ hS i (Finset.erase_subset a s hi))
      rw [← Finset.insert_erase has, Finset.set_biInter_insert,
        Finset.prod_insert (Finset.notMem_erase a s)]
      by_cases h0 : (0 : ℝ) ∈ S a
      · rw [show X a ⁻¹' S a = Set.univ from by ext ω; simp [hge2 a ha2, h0],
          Set.univ_inter, measure_univ, one_mul, ih']
      · rw [show X a ⁻¹' S a = ∅ from by ext ω; simp [hge2 a ha2, h0],
          Set.empty_inter, measure_empty, zero_mul]
    · push Not at hbig
      rcases twoBit_finset_eq hbig with rfl | rfl | rfl | rfl
      · rw [Finset.set_biInter_insert, Finset.set_biInter_singleton,
          Finset.prod_insert (by decide), Finset.prod_singleton]
        exact hpair (S 0) (S 1)
      · rw [Finset.set_biInter_singleton, Finset.prod_singleton]
      · rw [Finset.set_biInter_singleton, Finset.prod_singleton]
      · simp

private lemma iIndepFun_twoBitProb_bitVar : iIndepFun bitVar twoBitProb := by
  have : IsProbabilityMeasure twoBitProb := isProbabilityMeasure_twoBitProb
  refine iIndepFun_twoBitProb_of_ge_two (fun j hj ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj; rfl) fun A B ↦ ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
  change twoBitProb.real (bitVar 0 ⁻¹' A ∩ bitVar 1 ⁻¹' B) =
    twoBitProb.real (bitVar 0 ⁻¹' A) * twoBitProb.real (bitVar 1 ⁻¹' B)
  rw [twoBitProb_real_apply, twoBitProb_real_apply, twoBitProb_real_apply,
    sum_twoBit, sum_twoBit, sum_twoBit]
  by_cases ha1 : (1 : ℝ) ∈ A <;> by_cases ha0 : (0 : ℝ) ∈ A <;>
    by_cases hb1 : (1 : ℝ) ∈ B <;> by_cases hb0 : (0 : ℝ) ∈ B <;>
    simp [bitVar, twoBit_zero, twoBit_one, ha1, ha0, hb1, hb0] <;> norm_num

private lemma not_exists_le_two_of {Q : ℕ → Prop} (h0 : ¬ Q 0) (h1 : ¬ Q 1) (h2 : ¬ Q 2) :
    ¬ ∃ m ≤ (2 : ℕ), Q m := by
  rintro ⟨m, hm, hQ⟩; have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases this with rfl | rfl | rfl <;> contradiction

/-- **Positive varying-parameter dependent sequential Chernoff witness on `Fin 2 → Bool`**:
there exists a `[Nontrivial]` probability space `(Fin 2 → Bool, P)` with filtration `ℋ`,
dependent `[0, 1]`-valued adapted variables `J`, and strictly varying weights `p_hi`, `p_lo`
(`p_hi 0 ≠ p_hi 1`, `p_lo 0 ≠ p_lo 1`) such that both the varying-rate upper-tail and lower-tail
Chernoff bounds hold nontrivially with strictly positive tail probabilities. -/
theorem exists_nontrivial_varying_sequential_chernoff_witness :
    ∃ (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P)
      (ℋ : ℕ → MeasurableSpace (Fin 2 → Bool)) (J : ℕ → (Fin 2 → Bool) → ℝ)
      (p_hi p_lo : ℕ → ℝ),
      Nontrivial (Fin 2 → Bool) ∧ (∀ j, ℋ j ≤ ℋ (j + 1)) ∧
      (∀ j, ℋ j ≤ (inferInstance : MeasurableSpace (Fin 2 → Bool))) ∧
      (∀ j, StronglyMeasurable[ℋ (j + 1)] (J j)) ∧
      (∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) ∧
      p_hi 0 ≠ p_hi 1 ∧ p_lo 0 ≠ p_lo 1 ∧
      (∀ j < 2, p_hi j ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ j < 2, p_lo j ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ j < 2, ∀ᵐ ω ∂P, P[J j | ℋ j] ω ≤ p_hi j) ∧
      (∀ j < 2, ∀ᵐ ω ∂P, p_lo j ≤ P[J j | ℋ j] ω) ∧
      0 < P.real {ω | (3 / 4 : ℝ) + 1 / 4 ≤ ∑ j ∈ Finset.range 2, J j ω} ∧
      P.real {ω | (3 / 4 : ℝ) + 1 / 4 ≤ ∑ j ∈ Finset.range 2, J j ω} ≤
        Real.exp (-((1 / 4 : ℝ) ^ 2 / (2 * ((3 / 4 : ℝ) + (1 / 4 : ℝ) / 3)))) ∧
      0 < P.real {ω | ∑ j ∈ Finset.range 2, J j ω ≤ (5 / 8 : ℝ) - 1 / 8} ∧
      P.real {ω | ∑ j ∈ Finset.range 2, J j ω ≤ (5 / 8 : ℝ) - 1 / 8} ≤
        Real.exp (-((1 / 8 : ℝ) ^ 2 / (2 * (5 / 8 : ℝ)))) := by
  have : IsProbabilityMeasure twoBitProb := isProbabilityMeasure_twoBitProb
  let ℋ : ℕ → MeasurableSpace (Fin 2 → Bool)
    | 0 => ⊥ | 1 => MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 0) ⊤ | _ + 2 => inferInstance
  let J : ℕ → (Fin 2 → Bool) → ℝ
    | 0 => fun ω ↦ if ω 0 then (1 : ℝ) else 0
    | 1 => fun ω ↦ if ω 0 then (if ω 1 then 1 / 2 else 0) else (if ω 1 then 1 / 4 else 0)
    | _ + 2 => fun _ ↦ 0
  let p_hi : ℕ → ℝ | 0 => 1 / 2 | _ + 1 => 1 / 4
  let p_lo : ℕ → ℝ | 0 => 1 / 2 | _ + 1 => 1 / 8
  have hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1) := fun j ↦ by
    rcases j with _ | _ | _
    · exact bot_le
    · exact fun _ _ ↦ MeasurableSet.of_discrete
    · exact le_rfl
  have hℋ_le : ∀ j, ℋ j ≤ (inferInstance : MeasurableSpace (Fin 2 → Bool)) :=
    fun _ _ _ ↦ MeasurableSet.of_discrete
  have hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j) := fun j ↦ by
    rcases j with _ | _
    · refine Measurable.stronglyMeasurable ?_
      change Measurable[MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 0) ⊤]
        ((fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ fun ω : Fin 2 → Bool ↦ ω 0)
      exact Measurable.comp (fun _ _ ↦ trivial) (comap_measurable _)
    · exact (Measurable.of_discrete (α := Fin 2 → Bool)).stronglyMeasurable
  have hJ01 : ∀ j, ∀ᵐ ω ∂twoBitProb, J j ω ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    Filter.Eventually.of_forall fun ω ↦ by
      rw [Set.mem_Icc]
      rcases j with _ | _ | _ <;> by_cases h0 : ω 0 <;> by_cases h1 : ω 1 <;>
        simp [J, h0, h1] <;> norm_num
  have hce0 : twoBitProb[J 0 | ℋ 0] =ᵐ[twoBitProb] fun _ ↦ (1 / 2 : ℝ) :=
    condExp_bot_twoBitProb (J 0) (1 / 2)
      (by rw [sum_twoBit]; simp only [J, twoBit_zero]; norm_num)
  have hce1 : twoBitProb[J 1 | ℋ 1] =ᵐ[twoBitProb] fun ω ↦ if ω 0 then (1 / 4 : ℝ) else 1 / 8 :=
    condExp_firstBit_twoBitProb (J 1) (1 / 4) (1 / 8)
      (by simp only [J, twoBit_zero, twoBit_one, ite_true]; norm_num)
      (by simp only [J, twoBit_zero, twoBit_one, ite_true, Bool.false_eq_true]; norm_num)
  have hcond_hi : ∀ j < 2, ∀ᵐ ω ∂twoBitProb, twoBitProb[J j | ℋ j] ω ≤ p_hi j := fun j hj ↦ by
    interval_cases j
    · exact hce0.mono fun _ h ↦ by rw [h]
    · exact hce1.mono fun ω h ↦ by rw [h]; dsimp only [p_hi]; split_ifs <;> norm_num
  have hcond_lo : ∀ j < 2, ∀ᵐ ω ∂twoBitProb, p_lo j ≤ twoBitProb[J j | ℋ j] ω := fun j hj ↦ by
    interval_cases j
    · exact hce0.mono fun _ h ↦ by rw [h]
    · exact hce1.mono fun ω h ↦ by rw [h]; dsimp only [p_lo]; split_ifs <;> norm_num
  have hp_hi01 : ∀ j < 2, p_hi j ∈ Set.Icc (0 : ℝ) 1 := fun j hj ↦ by
    rw [Set.mem_Icc]; interval_cases j <;> exact ⟨by norm_num, by norm_num⟩
  have hp_lo01 : ∀ j < 2, p_lo j ∈ Set.Icc (0 : ℝ) 1 := fun j hj ↦ by
    rw [Set.mem_Icc]; interval_cases j <;> exact ⟨by norm_num, by norm_num⟩
  refine ⟨twoBitProb, isProbabilityMeasure_twoBitProb, ℋ, J, p_hi, p_lo, inferInstance,
    hℋ_mono, hℋ_le, hJ_meas, hJ01, by norm_num, by norm_num, hp_hi01, hp_lo01, hcond_hi, hcond_lo,
    lt_of_lt_of_eq (by norm_num) (twoBitProb_real_of_T
      (by simp [Finset.sum_range_succ, J, twoBit_zero, twoBit_one]; norm_num)
      (by simp [Finset.sum_range_succ, J, twoBit_zero, twoBit_one]; norm_num)
      (by simp [Finset.sum_range_succ, J, twoBit_zero, twoBit_one])
      (by simp [Finset.sum_range_succ, J, twoBit_zero, twoBit_one]; norm_num)).symm, ?_,
    lt_of_lt_of_eq (by norm_num) (twoBitProb_real_of_F
      (by simp [Finset.sum_range_succ, J, twoBit_zero, twoBit_one]; norm_num)
      (by simp [Finset.sum_range_succ, J, twoBit_zero, twoBit_one]; norm_num)
      (by simp [Finset.sum_range_succ, J, twoBit_zero, twoBit_one]; norm_num)
      (by simp [Finset.sum_range_succ, J, twoBit_zero, twoBit_one]; norm_num)).symm, ?_⟩
  · exact measureReal_sum_range_ge_le_exp_of_condExp_le_seq hℋ_mono hℋ_le hJ_meas hJ01 2
      hp_hi01 hcond_hi (by norm_num)
      (by rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
          dsimp [p_hi]; norm_num)
      (by norm_num)
  · exact measureReal_sum_range_le_le_exp_of_le_condExp_seq hℋ_mono hℋ_le hJ_meas hJ01 2
      hp_lo01 hcond_lo (by norm_num)
      (by rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
          dsimp [p_lo]; norm_num)
      (by norm_num)

/-- **Positive maximal Chernoff witness on `Fin 2 → Bool` (`twoBitProb`) and `Ber(1, 0, 1/2)`**:
1. On `Fin 2 → Bool` under `twoBitProb`, for independent fair bit indicators `X`, at `n = 2`,
   `p = 1 / 2`, `τ = 1 / 2`, the running-maximum upper-tail event has probability `1 / 2`, strictly
   exceeding the endpoint event probability `1 / 4`, and satisfies Doob's maximal upper- and
   lower-tail bounds.
2. On `ℕ → ℝ` under `Measure.infinitePi fun _ ↦ Ber((1 : ℝ), 0, 1 / 2)`, coordinate projections
   satisfy both `iIndepFun.measureReal_max_sum_range_ge_le_exp` and
   `iIndepFun.measureReal_max_sum_range_le_le_exp`. -/
theorem exists_nontrivial_maximal_chernoff_witness :
    (∃ (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P)
      (X : ℕ → (Fin 2 → Bool) → ℝ),
      iIndepFun X P ∧ (∀ j, AEMeasurable (X j) P) ∧
      (∀ j, ∀ᵐ ω ∂P, X j ω ∈ Set.Icc (0 : ℝ) 1) ∧
      P.real {ω | (2 : ℝ) * (1 / 2 : ℝ) + 1 / 2 ≤ ∑ j ∈ Finset.range 2, X j ω} <
        P.real {ω | ∃ m ≤ (2 : ℕ), (m : ℝ) * (1 / 2 : ℝ) + 1 / 2 ≤
          ∑ j ∈ Finset.range m, X j ω} ∧
      P.real {ω | ∃ m ≤ (2 : ℕ), (m : ℝ) * (1 / 2 : ℝ) + 1 / 2 ≤
          ∑ j ∈ Finset.range m, X j ω} ≤
        Real.exp (-((1 / 2 : ℝ) ^ 2 / (2 * ((2 : ℝ) * (1 / 2 : ℝ) + (1 / 2 : ℝ) / 3)))) ∧
      P.real {ω | ∑ j ∈ Finset.range 2, X j ω ≤ (2 : ℝ) * (1 / 2 : ℝ) - 1 / 2} <
        P.real {ω | ∃ m ≤ (2 : ℕ), ∑ j ∈ Finset.range m, X j ω ≤
          (m : ℝ) * (1 / 2 : ℝ) - 1 / 2} ∧
      P.real {ω | ∃ m ≤ (2 : ℕ), ∑ j ∈ Finset.range m, X j ω ≤
          (m : ℝ) * (1 / 2 : ℝ) - 1 / 2} ≤
        Real.exp (-((1 / 2 : ℝ) ^ 2 / (2 * ((2 : ℝ) * (1 / 2 : ℝ)))))) ∧
    (let Q : Measure (ℕ → ℝ) :=
      Measure.infinitePi fun _ : ℕ ↦ Ber((1 : ℝ), 0, ⟨1 / 2, by norm_num, by norm_num⟩)
     Q.real {ω | ∃ m ≤ (2 : ℕ), (m : ℝ) * (1 / 2 : ℝ) + 1 / 2 ≤ ∑ j ∈ Finset.range m, ω j} ≤
       Real.exp (-((1 / 2 : ℝ) ^ 2 / (2 * ((2 : ℝ) * (1 / 2 : ℝ) + (1 / 2 : ℝ) / 3)))) ∧
     Q.real {ω | ∃ m ≤ (2 : ℕ), ∑ j ∈ Finset.range m, ω j ≤ (m : ℝ) * (1 / 2 : ℝ) - 1 / 2} ≤
       Real.exp (-((1 / 2 : ℝ) ^ 2 / (2 * ((2 : ℝ) * (1 / 2 : ℝ)))))) := by
  have : IsProbabilityMeasure twoBitProb := isProbabilityMeasure_twoBitProb
  have hX_meas : ∀ j, AEMeasurable (bitVar j) twoBitProb :=
    fun _ ↦ Measurable.of_discrete.aemeasurable
  have hX01 : ∀ j, ∀ᵐ ω ∂twoBitProb, bitVar j ω ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    Filter.Eventually.of_forall fun ω ↦ by
      rw [Set.mem_Icc]
      rcases j with _ | _ | _ <;> by_cases h0 : ω 0 <;> by_cases h1 : ω 1 <;> simp [bitVar, h0, h1]
  have hmean : ∀ j < 2, ∫ ω, bitVar j ω ∂twoBitProb = (1 / 2 : ℝ) := fun j hj ↦ by
    rw [integral_twoBitProb, sum_twoBit]
    interval_cases j <;> simp [bitVar, twoBit_zero, twoBit_one] <;> norm_num
  have hend_hi :
      twoBitProb.real {ω | (2 : ℝ) * (1 / 2 : ℝ) + 1 / 2 ≤ ∑ j ∈ Finset.range 2, bitVar j ω} =
        1 / 4 :=
    twoBitProb_real_of_TT (by simp [sum_range_two_bitVar]; norm_num)
      (by simp [sum_range_two_bitVar]) (by simp [sum_range_two_bitVar])
      (by simp [sum_range_two_bitVar]; norm_num)
  have hmax_hi :
      twoBitProb.real {ω | ∃ m ≤ (2 : ℕ),
        (m : ℝ) * (1 / 2 : ℝ) + 1 / 2 ≤ ∑ j ∈ Finset.range m, bitVar j ω} = 1 / 2 :=
    twoBitProb_real_of_T ⟨1, by omega, by simp [bitVar, twoBit_zero]; norm_num⟩
      ⟨1, by omega, by simp [bitVar, twoBit_zero]; norm_num⟩
      (not_exists_le_two_of (by simp) (by simp [bitVar, twoBit_zero])
        (by simp [sum_range_two_bitVar]))
      (not_exists_le_two_of (by simp) (by simp [bitVar, twoBit_zero])
        (by simp [sum_range_two_bitVar]; norm_num))
  have hend_lo :
      twoBitProb.real {ω | ∑ j ∈ Finset.range 2, bitVar j ω ≤ (2 : ℝ) * (1 / 2 : ℝ) - 1 / 2} =
        1 / 4 :=
    twoBitProb_real_of_FF (by simp [sum_range_two_bitVar]; norm_num)
      (by simp [sum_range_two_bitVar]) (by simp [sum_range_two_bitVar])
      (by simp [sum_range_two_bitVar]; norm_num)
  have hmax_lo :
      twoBitProb.real {ω | ∃ m ≤ (2 : ℕ),
        ∑ j ∈ Finset.range m, bitVar j ω ≤ (m : ℝ) * (1 / 2 : ℝ) - 1 / 2} = 1 / 2 :=
    twoBitProb_real_of_F
      (not_exists_le_two_of (by simp) (by simp [bitVar, twoBit_zero])
        (by simp [sum_range_two_bitVar]; norm_num))
      (not_exists_le_two_of (by simp) (by simp [bitVar, twoBit_zero])
        (by simp [sum_range_two_bitVar]))
      ⟨1, by omega, by simp [bitVar, twoBit_zero]⟩ ⟨1, by omega, by simp [bitVar, twoBit_zero]⟩
  refine ⟨⟨twoBitProb, isProbabilityMeasure_twoBitProb, bitVar, iIndepFun_twoBitProb_bitVar,
    hX_meas, hX01, by rw [hend_hi, hmax_hi]; norm_num, ?_,
    by rw [hend_lo, hmax_lo]; norm_num, ?_⟩, ?_⟩
  · exact iIndepFun_twoBitProb_bitVar.measureReal_max_sum_range_ge_le_exp hX_meas hX01
      (p := 1 / 2) (τ := 1 / 2) (by norm_num) (by norm_num) 2 fun j hj ↦ (hmean j hj).le
  · exact iIndepFun_twoBitProb_bitVar.measureReal_max_sum_range_le_le_exp hX_meas hX01
      (p := 1 / 2) (τ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) 2
      fun j hj ↦ (hmean j hj).ge
  · let p0 : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let Q : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ Ber((1 : ℝ), 0, p0)
    have hQ_indep : iIndepFun (fun (j : ℕ) (ω : ℕ → ℝ) ↦ ω j) Q :=
      iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
    have hQ_meas : ∀ j : ℕ, AEMeasurable (fun ω : ℕ → ℝ ↦ ω j) Q :=
      fun j ↦ (measurable_pi_apply j).aemeasurable
    have hQ_law : ∀ j : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ ω j) Ber((1 : ℝ), 0, p0) Q :=
      fun j ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Ber((1 : ℝ), 0, p0)) j).hasLaw
    have hQ01 : ∀ j : ℕ, ∀ᵐ ω ∂Q, ω j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
      have hm : Measurable (fun x : ℝ ↦ x ∈ Set.Icc (0 : ℝ) 1) :=
        measurableSet_setOfPred.mp isClosed_Icc.measurableSet
      rw [(hQ_law j).ae_iff hm, ae_iff]
      exact bernoulliMeasure_apply_of_notMem_of_notMem p0 isClosed_Icc.measurableSet.compl
        (by simp) (by simp)
    have hQ_mean : ∀ j : ℕ, ∫ ω, ω j ∂Q = (1 / 2 : ℝ) := fun j ↦ by
      simpa [p0] using TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hQ_law j)
    refine ⟨?_, ?_⟩
    · exact hQ_indep.measureReal_max_sum_range_ge_le_exp hQ_meas hQ01
        (p := 1 / 2) (τ := 1 / 2) (by norm_num) (by norm_num) 2 fun j _ ↦ (hQ_mean j).le
    · exact hQ_indep.measureReal_max_sum_range_le_le_exp hQ_meas hQ01
        (p := 1 / 2) (τ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) 2
        fun j _ ↦ (hQ_mean j).ge

/-- **Sharpness witness for the per-step drift hypothesis in maximal Chernoff**:
on `Fin 2 → Bool` under `twoBitProb`, taking deterministic `X 0 = 1`, `X 1 = 0`, `p = 1 / 2`,
`τ = 1 / 4`, `n = 2`, the endpoint mean sum satisfies `∑ j < 2, E[X j] ≤ 2 * p` and the endpoint
Chernoff bound holds, yet `E[X 0] = 1 > 1 / 2` and the maximal tail probability strictly exceeds
the maximal Chernoff bound (`1 > exp (-3 / 104)`). -/
theorem exists_average_mean_violates_maximal_chernoff :
    ∃ (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P)
      (X : ℕ → (Fin 2 → Bool) → ℝ),
      iIndepFun X P ∧ (∀ j, AEMeasurable (X j) P) ∧
      (∀ j, ∀ᵐ ω ∂P, X j ω ∈ Set.Icc (0 : ℝ) 1) ∧
      ∑ j ∈ Finset.range 2, ∫ ω, X j ω ∂P ≤ (2 : ℝ) * (1 / 2 : ℝ) ∧
      Real.exp (-((1 / 4 : ℝ) ^ 2 / (2 * ((2 : ℝ) * (1 / 2 : ℝ) + (1 / 4 : ℝ) / 3)))) <
        P.real {ω | ∃ m ≤ (2 : ℕ),
          (m : ℝ) * (1 / 2 : ℝ) + 1 / 4 ≤ ∑ j ∈ Finset.range m, X j ω} := by
  have : IsProbabilityMeasure twoBitProb := isProbabilityMeasure_twoBitProb
  let X : ℕ → (Fin 2 → Bool) → ℝ
    | 0 => fun _ ↦ 1
    | _ + 1 => fun _ ↦ 0
  have hX_indep : iIndepFun X twoBitProb := by
    refine iIndepFun_twoBitProb_of_ge_two (fun j hj ↦ by rcases j with _ | _ | _ <;> simp_all [X])
      fun A B ↦ ?_
    change twoBitProb ((fun _ : Fin 2 → Bool ↦ (1 : ℝ)) ⁻¹' A ∩ (fun _ ↦ (0 : ℝ)) ⁻¹' B) =
      twoBitProb ((fun _ : Fin 2 → Bool ↦ (1 : ℝ)) ⁻¹' A) *
        twoBitProb ((fun _ : Fin 2 → Bool ↦ (0 : ℝ)) ⁻¹' B)
    by_cases h1 : (1 : ℝ) ∈ A <;> by_cases h0 : (0 : ℝ) ∈ B <;> simp [h1, h0]
  have hsum : ∑ j ∈ Finset.range 2, ∫ ω, X j ω ∂twoBitProb ≤ (2 : ℝ) * (1 / 2 : ℝ) := by
    rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, integral_twoBitProb,
      integral_twoBitProb, sum_twoBit, sum_twoBit]
    simp [X]; norm_num
  have hev :
      {ω : Fin 2 → Bool | ∃ m ≤ (2 : ℕ),
        (m : ℝ) * (1 / 2 : ℝ) + 1 / 4 ≤ ∑ j ∈ Finset.range m, X j ω} = Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨1, by omega, by simp [X]; norm_num⟩
  refine ⟨twoBitProb, isProbabilityMeasure_twoBitProb, X, hX_indep,
    fun j ↦ by cases j <;> exact measurable_const.aemeasurable,
    fun j ↦ Filter.Eventually.of_forall fun _ ↦ by
      rw [Set.mem_Icc]; cases j <;> exact ⟨by norm_num, by norm_num⟩,
    hsum, ?_⟩
  rw [hev, probReal_univ]; exact Real.exp_lt_one_iff.mpr (by norm_num)

end Witnesses

end ProbabilityTheory
