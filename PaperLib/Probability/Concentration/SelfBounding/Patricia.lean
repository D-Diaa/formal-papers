module

public import PaperLib.Combinatorics.Enumerative.PatriciaTree.Measurable
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProductMeasure

import PaperLib.Probability.Concentration.SelfBounding.Basic

/-!
# Devroye's Lower-Tail Concentration Inequality for Random PATRICIA Tree Heights

This module proves Devroye's (2005) lower-tail concentration inequality for the height
`PaperLib.PatriciaTree.patriciaTupleHeight` of random PATRICIA trees built from `n` independent
binary sequences in `ℕ → Fin 2` (requiring neither identical distribution nor atomlessness).

Combining the measurable leave-one-out self-bounding bounds of
`PaperLib.Combinatorics.Enumerative.PatriciaTree.Measurable` with the `(1, 1)`-self-bounding
lower-tail inequality of `PaperLib.Probability.Concentration.SelfBounding.Basic` yields
Gaussian-scale lower-tail bounds with denominator `2 * (∫ H + 1)` and universal ceiling `2 * n`,
both on finite product spaces `Measure.pi μ` and for arbitrary independent families
`Ξ : Fin n → Ω → (ℕ → Fin 2)` (`iIndepFun` and i.i.d. `HasLaw` specializations).

## Main definitions

* `PaperLib.ProbabilityTheory.fairBit`, `PaperLib.ProbabilityTheory.fairBit_def`,
  `PaperLib.ProbabilityTheory.fairBit_apply`,
  `PaperLib.ProbabilityTheory.instIsProbabilityMeasureFairBit`,
  `PaperLib.ProbabilityTheory.fairBit_singleton`:
  symmetric fair-bit probability measure on `Fin 2`.

## Main results

All public declarations live in `PaperLib.ProbabilityTheory`:

* `patriciaTupleHeight_measureReal_sub_integral_le_exp`,
  `patriciaTupleHeight_measureReal_lt_sub_integral_le_exp`,
  `patriciaTupleHeight_measureReal_sub_integral_le_exp_div_two_mul_nat`,
  `patriciaTupleHeight_measureReal_lt_sub_integral_le_exp_div_two_mul_nat`:
  Devroye's lower-tail concentration on finite product spaces `Measure.pi μ`.
* `iIndepFun.integral_patriciaTupleHeight_eq_pi`,
  `iIndepFun.measureReal_patriciaTupleHeight_sub_integral_le_exp`,
  `iIndepFun.measureReal_patriciaTupleHeight_sub_integral_le_exp_div_two_mul_nat`,
  `iIndepFun.measureReal_patriciaTupleHeight_lt_sub_integral_le_exp`,
  `iIndepFun.measureReal_patriciaTupleHeight_lt_sub_integral_le_exp_div_two_mul_nat`:
  general independent-family lower-tail bounds under `iIndepFun Ξ P` and coordinatewise
  `AEMeasurable` (in `PaperLib.ProbabilityTheory`).
* `iIndepFun.measureReal_patriciaTupleHeight_sub_integral_le_exp_iid`,
  `iIndepFun.measureReal_patriciaTupleHeight_sub_integral_le_exp_nat_iid`,
  `iIndepFun.measureReal_patriciaTupleHeight_lt_sub_integral_le_exp_iid`,
  `iIndepFun.measureReal_patriciaTupleHeight_lt_sub_integral_le_exp_nat_iid`:
  i.i.d. `HasLaw` specializations expressing expectations on `Measure.pi fun _ : Fin n ↦ μ`.
* `PaperLib.ProbabilityTheory.integral_patriciaTupleHeight_finTwo_fairBit`:
  exact expected PATRICIA height `1` for two independent fair-bit sequences.

## References

* Luc Devroye, *Universal Asymptotics for Random Tries and PATRICIA Trees*, Algorithmica 42
  (2005), 11–29, DOI `10.1007/s00453-004-1137-7`.
* Stéphane Boucheron, Gábor Lugosi, and Pascal Massart, *Concentration Inequalities: A
  Nonasymptotic Theory of Independence*, Oxford University Press, 2013,
  DOI `10.1093/acprof:oso/9780199535255.001.0001`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Product-Measure Devroye Lower-Tail Concentration -/

section ProductMeasure

private lemma measurable_patriciaTupleHeight_real (n : ℕ) :
    Measurable (fun x : Fin n → (ℕ → Fin 2) ↦ (PatriciaTree.patriciaTupleHeight x : ℝ)) :=
  measurable_from_top.comp (PatriciaTree.measurable_patriciaTupleHeight n)

private lemma measurable_patriciaTupleEraseHeight_real {n : ℕ} (i : Fin n) :
    Measurable
      (fun x : Fin n → (ℕ → Fin 2) ↦ (PatriciaTree.patriciaTupleEraseHeight i x : ℝ)) :=
  measurable_from_top.comp (PatriciaTree.measurable_patriciaTupleEraseHeight i)

private lemma patriciaTupleHeight_real_le_nat {n : ℕ} (x : Fin n → (ℕ → Fin 2)) :
    (PatriciaTree.patriciaTupleHeight x : ℝ) ≤ (n : ℝ) := by
  exact_mod_cast (PatriciaTree.patriciaTupleHeight_le_sub_one x).trans (Nat.sub_le n 1)

private lemma integrable_patriciaTupleHeight_real {n : ℕ}
    (μ : Fin n → Measure (ℕ → Fin 2)) [∀ i, IsProbabilityMeasure (μ i)] :
    Integrable (fun x : Fin n → (ℕ → Fin 2) ↦ (PatriciaTree.patriciaTupleHeight x : ℝ))
      (Measure.pi μ) :=
  Integrable.of_bound (measurable_patriciaTupleHeight_real n).aestronglyMeasurable (n : ℝ)
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact patriciaTupleHeight_real_le_nat x)

private lemma integral_patriciaTupleHeight_add_one_le_nat {n : ℕ}
    (μ : Fin n → Measure (ℕ → Fin 2)) [∀ i, IsProbabilityMeasure (μ i)] (hn : 1 ≤ n) :
    ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂(Measure.pi μ) + 1 ≤ (n : ℝ) := by
  have hle : ∀ y : Fin n → (ℕ → Fin 2),
      (PatriciaTree.patriciaTupleHeight y : ℝ) ≤ (n : ℝ) - 1 := fun y ↦ by
    have hnat : PatriciaTree.patriciaTupleHeight y ≤ n - 1 :=
      PatriciaTree.patriciaTupleHeight_le_sub_one y
    have hreal : (PatriciaTree.patriciaTupleHeight y : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub hn, Nat.cast_one] at hreal
  have hint := integral_mono (integrable_patriciaTupleHeight_real μ)
    (integrable_const ((n : ℝ) - 1)) hle
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint
  linarith

private lemma exp_neg_sq_div_two_mul_add_one_le_exp_div_two_mul_nat {n : ℕ} {m t : ℝ}
    (hm_nn : 0 ≤ m) (hm_le : 1 ≤ n → m + 1 ≤ (n : ℝ)) :
    Real.exp (-(t ^ 2) / (2 * (m + 1))) ≤ Real.exp (-(t ^ 2) / (2 * (n : ℝ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, mul_zero, div_zero, Real.exp_zero, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (by linarith)
  · rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by linarith) (by linarith [hm_le hn])

/-- **Devroye's lower-tail concentration inequality for PATRICIA tree heights on product spaces**:
for any finite family `μ : Fin n → Measure (ℕ → Fin 2)` of probability measures (neither identical
distribution nor atomlessness is needed) and every `t ≥ 0`,
`(Measure.pi μ).real {x | (patriciaTupleHeight x : ℝ) ≤ ∫ y, (patriciaTupleHeight y : ℝ) - t} ≤
  Real.exp (-(t ^ 2) / (2 * (∫ y, (patriciaTupleHeight y : ℝ) + 1)))`. -/
theorem patriciaTupleHeight_measureReal_sub_integral_le_exp {n : ℕ}
    (μ : Fin n → Measure (ℕ → Fin 2)) [∀ i, IsProbabilityMeasure (μ i)]
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real
        {x | (PatriciaTree.patriciaTupleHeight x : ℝ) ≤
          ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂(Measure.pi μ) - t} ≤
      Real.exp (-(t ^ 2) /
        (2 * (∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂(Measure.pi μ) + 1))) := by
  let Z : (Fin n → (ℕ → Fin 2)) → ℝ := fun x ↦ (PatriciaTree.patriciaTupleHeight x : ℝ)
  let Z_loo : Fin n → (Fin n → (ℕ → Fin 2)) → ℝ :=
    fun i x ↦ (PatriciaTree.patriciaTupleEraseHeight i x : ℝ)
  have hloo_upd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x := fun i x y ↦ by
    dsimp only [Z_loo]
    rw [PatriciaTree.patriciaTupleEraseHeight_update]
  have hdiff : ∀ i x, 0 ≤ Z x - Z_loo i x ∧ Z x - Z_loo i x ≤ 1 := fun i x ↦ by
    dsimp only [Z, Z_loo]
    have hlo : (PatriciaTree.patriciaTupleEraseHeight i x : ℝ) ≤
        (PatriciaTree.patriciaTupleHeight x : ℝ) := by
      exact_mod_cast PatriciaTree.patriciaTupleEraseHeight_le i x
    have hhi : (PatriciaTree.patriciaTupleHeight x : ℝ) ≤
        (PatriciaTree.patriciaTupleEraseHeight i x : ℝ) + 1 := by
      exact_mod_cast PatriciaTree.patriciaTupleHeight_le_erase_add_one i x
    exact ⟨sub_nonneg.mpr hlo, by linarith⟩
  have hsum : ∀ x, ∑ i : Fin n, (Z x - Z_loo i x) ≤ Z x + 1 := fun x ↦ by
    dsimp only [Z, Z_loo]
    have hsub : ∀ i : Fin n,
        (PatriciaTree.patriciaTupleHeight x : ℝ) -
            (PatriciaTree.patriciaTupleEraseHeight i x : ℝ) =
          ((PatriciaTree.patriciaTupleHeight x -
            PatriciaTree.patriciaTupleEraseHeight i x : ℕ) : ℝ) := fun i ↦ by
      rw [Nat.cast_sub (PatriciaTree.patriciaTupleEraseHeight_le i x)]
    simp_rw [hsub, ← Nat.cast_sum]
    exact_mod_cast PatriciaTree.sum_patriciaTupleHeight_sub_erase_le x
  exact measureReal_sub_integral_ge_le_exp_of_selfBounding μ
    (measurable_patriciaTupleHeight_real n) (fun _ ↦ Nat.cast_nonneg _)
    patriciaTupleHeight_real_le_nat measurable_patriciaTupleEraseHeight_real
    hloo_upd hdiff hsum zero_le_one ht

/-- **Strict lower-tail concentration for PATRICIA tree heights on product spaces**: under the
hypotheses of `patriciaTupleHeight_measureReal_sub_integral_le_exp`, for every `t ≥ 0`,
`(Measure.pi μ).real {x | (patriciaTupleHeight x : ℝ) < ∫ y, (patriciaTupleHeight y : ℝ) - t} ≤
  Real.exp (-(t ^ 2) / (2 * (∫ y, (patriciaTupleHeight y : ℝ) + 1)))`. -/
theorem patriciaTupleHeight_measureReal_lt_sub_integral_le_exp {n : ℕ}
    (μ : Fin n → Measure (ℕ → Fin 2)) [∀ i, IsProbabilityMeasure (μ i)]
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real
        {x | (PatriciaTree.patriciaTupleHeight x : ℝ) <
          ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂(Measure.pi μ) - t} ≤
      Real.exp (-(t ^ 2) /
        (2 * (∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂(Measure.pi μ) + 1))) := by
  have hsub :
      {x : Fin n → (ℕ → Fin 2) | (PatriciaTree.patriciaTupleHeight x : ℝ) <
        ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂(Measure.pi μ) - t} ⊆
      {x : Fin n → (ℕ → Fin 2) | (PatriciaTree.patriciaTupleHeight x : ℝ) ≤
        ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂(Measure.pi μ) - t} := fun _ hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact hx.le
  exact (measureReal_mono hsub).trans
    (patriciaTupleHeight_measureReal_sub_integral_le_exp μ ht)

/-- **Devroye's universal `2 * n` lower-tail bound for PATRICIA tree heights on product spaces**:
for any `n : ℕ`, any family `μ : Fin n → Measure (ℕ → Fin 2)` of probability measures, and `t ≥ 0`,
`(Measure.pi μ).real {x | (patriciaTupleHeight x : ℝ) ≤ ∫ y, (patriciaTupleHeight y : ℝ) - t} ≤
  Real.exp (-(t ^ 2) / (2 * (n : ℝ)))`. -/
theorem patriciaTupleHeight_measureReal_sub_integral_le_exp_div_two_mul_nat {n : ℕ}
    (μ : Fin n → Measure (ℕ → Fin 2)) [∀ i, IsProbabilityMeasure (μ i)]
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real
        {x | (PatriciaTree.patriciaTupleHeight x : ℝ) ≤
          ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂(Measure.pi μ) - t} ≤
      Real.exp (-(t ^ 2) / (2 * (n : ℝ))) := by
  refine (patriciaTupleHeight_measureReal_sub_integral_le_exp μ ht).trans ?_
  exact exp_neg_sq_div_two_mul_add_one_le_exp_div_two_mul_nat
    (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    (integral_patriciaTupleHeight_add_one_le_nat μ)

/-- **Strict universal `2 * n` lower-tail bound for PATRICIA tree heights on product spaces**:
strict `<` version of `patriciaTupleHeight_measureReal_sub_integral_le_exp_div_two_mul_nat`. -/
theorem patriciaTupleHeight_measureReal_lt_sub_integral_le_exp_div_two_mul_nat {n : ℕ}
    (μ : Fin n → Measure (ℕ → Fin 2)) [∀ i, IsProbabilityMeasure (μ i)]
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real
        {x | (PatriciaTree.patriciaTupleHeight x : ℝ) <
          ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂(Measure.pi μ) - t} ≤
      Real.exp (-(t ^ 2) / (2 * (n : ℝ))) := by
  refine (patriciaTupleHeight_measureReal_lt_sub_integral_le_exp μ ht).trans ?_
  exact exp_neg_sq_div_two_mul_add_one_le_exp_div_two_mul_nat
    (integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    (integral_patriciaTupleHeight_add_one_le_nat μ)

end ProductMeasure

/-! ### 2. Independent-Family (`iIndepFun`) and I.I.D. `HasLaw` Concentration -/

section IndependentFamily

/-- Expectation transfer for `patriciaTupleHeight` of an independent family `Ξ` with prescribed
coordinate laws `HasLaw (Ξ i) (μ i) P`. -/
theorem iIndepFun.integral_patriciaTupleHeight_eq_pi
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {Ξ : Fin n → Ω → (ℕ → Fin 2)} {μ : Fin n → Measure (ℕ → Fin 2)}
    (hIndep : iIndepFun Ξ P) (hLaw : ∀ i, HasLaw (Ξ i) (μ i) P) :
    ∫ ω, (PatriciaTree.patriciaTupleHeight (fun i ↦ Ξ i ω) : ℝ) ∂P =
      ∫ x, (PatriciaTree.patriciaTupleHeight x : ℝ) ∂(Measure.pi μ) := by
  exact (hIndep.hasLaw_pi hLaw).integral_comp
    (measurable_patriciaTupleHeight_real n).aestronglyMeasurable

/-- **Devroye's lower-tail concentration inequality for arbitrary independent binary sequences**:
for any independent family `Ξ : Fin n → Ω → (ℕ → Fin 2)` of a.e.-measurable random sequences
under `P` and every `t ≥ 0`,
`P.real {ω | (patriciaTupleHeight (fun i ↦ Ξ i ω) : ℝ) ≤
  ∫ ω', (patriciaTupleHeight (fun i ↦ Ξ i ω') : ℝ) ∂P - t} ≤
  Real.exp (-(t ^ 2) / (2 * (∫ ω', (patriciaTupleHeight (fun i ↦ Ξ i ω') : ℝ) ∂P + 1)))`. -/
theorem iIndepFun.measureReal_patriciaTupleHeight_sub_integral_le_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {Ξ : Fin n → Ω → (ℕ → Fin 2)} (hIndep : iIndepFun Ξ P)
    (hMeas : ∀ i, AEMeasurable (Ξ i) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (PatriciaTree.patriciaTupleHeight (fun i ↦ Ξ i ω) : ℝ) ≤
        ∫ ω', (PatriciaTree.patriciaTupleHeight (fun i ↦ Ξ i ω') : ℝ) ∂P - t} ≤
      Real.exp (-(t ^ 2) /
        (2 * (∫ ω', (PatriciaTree.patriciaTupleHeight (fun i ↦ Ξ i ω') : ℝ) ∂P + 1))) := by
  have hP : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  let μ : Fin n → Measure (ℕ → Fin 2) := fun i ↦ P.map (Ξ i)
  have hμ : ∀ i, IsProbabilityMeasure (μ i) := fun _ ↦ inferInstance
  have hLaw : HasLaw (fun ω i ↦ Ξ i ω) (Measure.pi μ) P :=
    hIndep.hasLaw_pi (fun i ↦ hasLaw_map (hMeas i))
  have hint :
      ∫ ω', (PatriciaTree.patriciaTupleHeight (fun i ↦ Ξ i ω') : ℝ) ∂P =
        ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂(Measure.pi μ) :=
    hLaw.integral_comp (measurable_patriciaTupleHeight_real n).aestronglyMeasurable
  have hmeas_set : MeasurableSet
      {x : Fin n → (ℕ → Fin 2) | (PatriciaTree.patriciaTupleHeight x : ℝ) ≤
        ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂(Measure.pi μ) - t} :=
    (measurable_patriciaTupleHeight_real n) measurableSet_Iic
  rw [hint, hLaw.measureReal_eq hmeas_set]
  exact @patriciaTupleHeight_measureReal_sub_integral_le_exp n μ hμ t ht

/-- **Devroye's universal `2 * n` lower-tail bound for arbitrary independent binary sequences**:
for any independent family `Ξ : Fin n → Ω → (ℕ → Fin 2)` of a.e.-measurable random sequences
under `P` and every `t ≥ 0`,
`P.real {ω | (patriciaTupleHeight (fun i ↦ Ξ i ω) : ℝ) ≤
  ∫ ω', (patriciaTupleHeight (fun i ↦ Ξ i ω') : ℝ) ∂P - t} ≤
  Real.exp (-(t ^ 2) / (2 * (n : ℝ)))`. -/
theorem iIndepFun.measureReal_patriciaTupleHeight_sub_integral_le_exp_div_two_mul_nat
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {Ξ : Fin n → Ω → (ℕ → Fin 2)} (hIndep : iIndepFun Ξ P)
    (hMeas : ∀ i, AEMeasurable (Ξ i) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (PatriciaTree.patriciaTupleHeight (fun i ↦ Ξ i ω) : ℝ) ≤
        ∫ ω', (PatriciaTree.patriciaTupleHeight (fun i ↦ Ξ i ω') : ℝ) ∂P - t} ≤
      Real.exp (-(t ^ 2) / (2 * (n : ℝ))) := by
  have hP : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  let μ : Fin n → Measure (ℕ → Fin 2) := fun i ↦ P.map (Ξ i)
  have hμ : ∀ i, IsProbabilityMeasure (μ i) := fun _ ↦ inferInstance
  have hLaw : HasLaw (fun ω i ↦ Ξ i ω) (Measure.pi μ) P :=
    hIndep.hasLaw_pi (fun i ↦ hasLaw_map (hMeas i))
  have hint :
      ∫ ω', (PatriciaTree.patriciaTupleHeight (fun i ↦ Ξ i ω') : ℝ) ∂P =
        ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂(Measure.pi μ) :=
    hLaw.integral_comp (measurable_patriciaTupleHeight_real n).aestronglyMeasurable
  have hmeas_set : MeasurableSet
      {x : Fin n → (ℕ → Fin 2) | (PatriciaTree.patriciaTupleHeight x : ℝ) ≤
        ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂(Measure.pi μ) - t} :=
    (measurable_patriciaTupleHeight_real n) measurableSet_Iic
  rw [hint, hLaw.measureReal_eq hmeas_set]
  exact @patriciaTupleHeight_measureReal_sub_integral_le_exp_div_two_mul_nat n μ hμ t ht

/-- **Strict lower-tail concentration for arbitrary independent binary sequences**: under the
hypotheses of `iIndepFun.measureReal_patriciaTupleHeight_sub_integral_le_exp`, for every `t ≥ 0`,
`P.real {ω | (patriciaTupleHeight (fun i ↦ Ξ i ω) : ℝ) <
  ∫ ω', (patriciaTupleHeight (fun i ↦ Ξ i ω') : ℝ) ∂P - t} ≤
  Real.exp (-(t ^ 2) / (2 * (∫ ω', (patriciaTupleHeight (fun i ↦ Ξ i ω') : ℝ) ∂P + 1)))`. -/
theorem iIndepFun.measureReal_patriciaTupleHeight_lt_sub_integral_le_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {Ξ : Fin n → Ω → (ℕ → Fin 2)} (hIndep : iIndepFun Ξ P)
    (hMeas : ∀ i, AEMeasurable (Ξ i) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (PatriciaTree.patriciaTupleHeight (fun i ↦ Ξ i ω) : ℝ) <
        ∫ ω', (PatriciaTree.patriciaTupleHeight (fun i ↦ Ξ i ω') : ℝ) ∂P - t} ≤
      Real.exp (-(t ^ 2) /
        (2 * (∫ ω', (PatriciaTree.patriciaTupleHeight (fun i ↦ Ξ i ω') : ℝ) ∂P + 1))) := by
  have hP : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hsub :
      {ω : Ω | (PatriciaTree.patriciaTupleHeight (fun i ↦ Ξ i ω) : ℝ) <
        ∫ ω', (PatriciaTree.patriciaTupleHeight (fun i ↦ Ξ i ω') : ℝ) ∂P - t} ⊆
      {ω : Ω | (PatriciaTree.patriciaTupleHeight (fun i ↦ Ξ i ω) : ℝ) ≤
        ∫ ω', (PatriciaTree.patriciaTupleHeight (fun i ↦ Ξ i ω') : ℝ) ∂P - t} := fun _ hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact hx.le
  exact (measureReal_mono hsub).trans
    (iIndepFun.measureReal_patriciaTupleHeight_sub_integral_le_exp hIndep hMeas ht)

/-- **Strict universal `2 * n` lower-tail bound for arbitrary independent binary sequences**:
strict `<` version of
`iIndepFun.measureReal_patriciaTupleHeight_sub_integral_le_exp_div_two_mul_nat`. -/
theorem iIndepFun.measureReal_patriciaTupleHeight_lt_sub_integral_le_exp_div_two_mul_nat
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {Ξ : Fin n → Ω → (ℕ → Fin 2)} (hIndep : iIndepFun Ξ P)
    (hMeas : ∀ i, AEMeasurable (Ξ i) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (PatriciaTree.patriciaTupleHeight (fun i ↦ Ξ i ω) : ℝ) <
        ∫ ω', (PatriciaTree.patriciaTupleHeight (fun i ↦ Ξ i ω') : ℝ) ∂P - t} ≤
      Real.exp (-(t ^ 2) / (2 * (n : ℝ))) := by
  have hP : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hsub :
      {ω : Ω | (PatriciaTree.patriciaTupleHeight (fun i ↦ Ξ i ω) : ℝ) <
        ∫ ω', (PatriciaTree.patriciaTupleHeight (fun i ↦ Ξ i ω') : ℝ) ∂P - t} ⊆
      {ω : Ω | (PatriciaTree.patriciaTupleHeight (fun i ↦ Ξ i ω) : ℝ) ≤
        ∫ ω', (PatriciaTree.patriciaTupleHeight (fun i ↦ Ξ i ω') : ℝ) ∂P - t} := fun _ hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact hx.le
  exact (measureReal_mono hsub).trans
    (iIndepFun.measureReal_patriciaTupleHeight_sub_integral_le_exp_div_two_mul_nat hIndep hMeas ht)

/-- **I.I.D. `HasLaw` specialization of Devroye's lower-tail inequality**: if `Ξ` is independent
with common marginal law `μ` (`∀ i, HasLaw (Ξ i) μ P`), then for every `t ≥ 0`,
`P.real {ω | (patriciaTupleHeight (fun i ↦ Ξ i ω) : ℝ) ≤
  ∫ y, (patriciaTupleHeight y : ℝ) ∂(Measure.pi fun _ : Fin n ↦ μ) - t} ≤
  Real.exp (-(t ^ 2) /
    (2 * (∫ y, (patriciaTupleHeight y : ℝ) ∂(Measure.pi fun _ : Fin n ↦ μ) + 1)))`. -/
theorem iIndepFun.measureReal_patriciaTupleHeight_sub_integral_le_exp_iid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {Ξ : Fin n → Ω → (ℕ → Fin 2)} {μ : Measure (ℕ → Fin 2)}
    (hIndep : iIndepFun Ξ P) (hLaw : ∀ i, HasLaw (Ξ i) μ P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (PatriciaTree.patriciaTupleHeight (fun i ↦ Ξ i ω) : ℝ) ≤
        ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ)
          ∂(Measure.pi fun _ : Fin n ↦ μ) - t} ≤
      Real.exp (-(t ^ 2) / (2 * (∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ)
        ∂(Measure.pi fun _ : Fin n ↦ μ) + 1))) := by
  have hint := iIndepFun.integral_patriciaTupleHeight_eq_pi hIndep hLaw
  rw [← hint]
  exact iIndepFun.measureReal_patriciaTupleHeight_sub_integral_le_exp hIndep
    (fun i ↦ (hLaw i).aemeasurable) ht

/-- **I.I.D. `HasLaw` specialization of Devroye's universal `2 * n` lower-tail inequality**. -/
theorem iIndepFun.measureReal_patriciaTupleHeight_sub_integral_le_exp_nat_iid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {Ξ : Fin n → Ω → (ℕ → Fin 2)} {μ : Measure (ℕ → Fin 2)}
    (hIndep : iIndepFun Ξ P) (hLaw : ∀ i, HasLaw (Ξ i) μ P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (PatriciaTree.patriciaTupleHeight (fun i ↦ Ξ i ω) : ℝ) ≤
        ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ)
          ∂(Measure.pi fun _ : Fin n ↦ μ) - t} ≤
      Real.exp (-(t ^ 2) / (2 * (n : ℝ))) := by
  have hint := iIndepFun.integral_patriciaTupleHeight_eq_pi hIndep hLaw
  rw [← hint]
  exact iIndepFun.measureReal_patriciaTupleHeight_sub_integral_le_exp_div_two_mul_nat hIndep
    (fun i ↦ (hLaw i).aemeasurable) ht

/-- **Strict i.i.d. `HasLaw` specialization of Devroye's lower-tail inequality**. -/
theorem iIndepFun.measureReal_patriciaTupleHeight_lt_sub_integral_le_exp_iid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {Ξ : Fin n → Ω → (ℕ → Fin 2)} {μ : Measure (ℕ → Fin 2)}
    (hIndep : iIndepFun Ξ P) (hLaw : ∀ i, HasLaw (Ξ i) μ P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (PatriciaTree.patriciaTupleHeight (fun i ↦ Ξ i ω) : ℝ) <
        ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ)
          ∂(Measure.pi fun _ : Fin n ↦ μ) - t} ≤
      Real.exp (-(t ^ 2) / (2 * (∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ)
        ∂(Measure.pi fun _ : Fin n ↦ μ) + 1))) := by
  have hint := iIndepFun.integral_patriciaTupleHeight_eq_pi hIndep hLaw
  rw [← hint]
  exact iIndepFun.measureReal_patriciaTupleHeight_lt_sub_integral_le_exp hIndep
    (fun i ↦ (hLaw i).aemeasurable) ht

/-- **Strict i.i.d. `HasLaw` specialization of Devroye's universal `2 * n` lower-tail
inequality**. -/
theorem iIndepFun.measureReal_patriciaTupleHeight_lt_sub_integral_le_exp_nat_iid
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {Ξ : Fin n → Ω → (ℕ → Fin 2)} {μ : Measure (ℕ → Fin 2)}
    (hIndep : iIndepFun Ξ P) (hLaw : ∀ i, HasLaw (Ξ i) μ P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | (PatriciaTree.patriciaTupleHeight (fun i ↦ Ξ i ω) : ℝ) <
        ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ)
          ∂(Measure.pi fun _ : Fin n ↦ μ) - t} ≤
      Real.exp (-(t ^ 2) / (2 * (n : ℝ))) := by
  have hint := iIndepFun.integral_patriciaTupleHeight_eq_pi hIndep hLaw
  rw [← hint]
  exact iIndepFun.measureReal_patriciaTupleHeight_lt_sub_integral_le_exp_div_two_mul_nat hIndep
    (fun i ↦ (hLaw i).aemeasurable) ht

end IndependentFamily

/-! ### 3. Boundary (`n = 0`) and Nontrivial (`n = 2`) Product Witnesses -/

section Witnesses

/-- Symmetric fair-bit probability measure `(1 / 2) • δ_0 + (1 / 2) • δ_1` on `Fin 2`. -/
@[expose] noncomputable def fairBit : Measure (Fin 2) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1

/-- Defining equation for `fairBit`. -/
theorem fairBit_def :
    fairBit = (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 := rfl

/-- Evaluation of `fairBit` on a set `s : Set (Fin 2)`. -/
@[simp, grind =]
theorem fairBit_apply (s : Set (Fin 2)) :
    fairBit s = (2⁻¹ : ℝ≥0∞) * Measure.dirac 0 s + (2⁻¹ : ℝ≥0∞) * Measure.dirac 1 s := by
  simp [fairBit_def]

/-- `fairBit` is a probability measure on `Fin 2`. -/
instance instIsProbabilityMeasureFairBit : IsProbabilityMeasure fairBit := ⟨by
  simp [fairBit_apply, ENNReal.inv_two_add_inv_two]⟩

/-- Every singleton `{b} : Set (Fin 2)` has `fairBit`-measure `2⁻¹`. -/
theorem fairBit_singleton (b : Fin 2) : fairBit {b} = (2⁻¹ : ℝ≥0∞) := by
  fin_cases b <;> simp [fairBit_apply]

private lemma infinitePi_fairBit_singleton (u : ℕ → Fin 2) :
    (Measure.infinitePi fun _ : ℕ ↦ fairBit) {u} = 0 := by
  rw [Measure.infinitePi_singleton]
  simp_rw [fairBit_singleton]
  rw [ENNReal.tprod_eq_iInf_prod (fun _ ↦ by norm_num)]
  have hpow : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ k) atTop (𝓝 0) := by simp
  refine le_antisymm ?_ bot_le
  refine ge_of_tendsto hpow (Eventually.of_forall fun k ↦ ?_)
  exact iInf_le_of_le (Finset.range k) (by simp)

private lemma patriciaTupleHeight_finTwo_eq_one_of_ne {x : Fin 2 → (ℕ → Fin 2)}
    (hx : x 0 ≠ x 1) : PatriciaTree.patriciaTupleHeight x = 1 := by
  classical
  have hle : PatriciaTree.patriciaTupleHeight x ≤ 1 := by
    simpa using PatriciaTree.patriciaTupleHeight_le_sub_one x
  have hge : 1 ≤ PatriciaTree.patriciaTupleHeight x := by
    rw [PatriciaTree.patriciaTupleHeight_def, PatriciaTree.patriciaHeight_eq_sup]
    have hmem : PatriciaTree.lcp (x 0) (x 1) ∈
        PatriciaTree.branchingPrefixes (Finset.univ.image x) (x 0) := by
      rw [PatriciaTree.mem_branchingPrefixes_iff]
      exact ⟨x 1, Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩, hx.symm,
        fun j hj ↦ (PatriciaTree.eq_of_lt_lcp hj).symm,
        (PatriciaTree.apply_lcp_ne hx).symm⟩
    have hcard : 1 ≤ (PatriciaTree.branchingPrefixes (Finset.univ.image x) (x 0)).card :=
      Finset.card_pos.mpr ⟨_, hmem⟩
    exact hcard.trans (Finset.le_sup (f := fun z ↦
      (PatriciaTree.branchingPrefixes (Finset.univ.image x) z).card)
      (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, rfl⟩))
  exact le_antisymm hle hge

/-- Under the two-sequence fair-bit product measure
`Measure.pi (fun _ : Fin 2 ↦ Measure.infinitePi (fun _ : ℕ ↦ fairBit))`, the expected PATRICIA
height equals `1`. -/
theorem integral_patriciaTupleHeight_finTwo_fairBit :
    ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ)
      ∂(Measure.pi fun _ : Fin 2 ↦ Measure.infinitePi fun _ : ℕ ↦ fairBit) = 1 := by
  let μ : Measure (ℕ → Fin 2) := Measure.infinitePi fun _ : ℕ ↦ fairBit
  let P : Measure (Fin 2 → (ℕ → Fin 2)) := Measure.pi fun _ : Fin 2 ↦ μ
  let Δ : Set ((ℕ → Fin 2) × (ℕ → Fin 2)) := {p | p.1 = p.2}
  have hΔ_eq : Δ = ⋂ k : ℕ, {p : (ℕ → Fin 2) × (ℕ → Fin 2) | p.1 k = p.2 k} := by
    ext p
    simp [Δ, funext_iff]
  have hΔ_meas : MeasurableSet Δ := by
    rw [hΔ_eq]
    refine MeasurableSet.iInter fun k ↦ ?_
    have hpair : Measurable (fun p : (ℕ → Fin 2) × (ℕ → Fin 2) ↦ (p.1 k, p.2 k)) :=
      ((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd)
    exact hpair (MeasurableSet.of_discrete (s := Set.diagonal (Fin 2)))
  have hdiag_zero : P {x : Fin 2 → (ℕ → Fin 2) | x 0 = x 1} = 0 := by
    have hpre : {x : Fin 2 → (ℕ → Fin 2) | x 0 = x 1} =
        MeasurableEquiv.finTwoArrow ⁻¹' Δ := by
      ext x
      simp [Δ, MeasurableEquiv.finTwoArrow]
    have hmp : MeasurePreserving MeasurableEquiv.finTwoArrow P (μ.prod μ) :=
      measurePreserving_finTwoArrow μ
    rw [hpre, hmp.measure_preimage hΔ_meas.nullMeasurableSet, Measure.prod_apply hΔ_meas]
    have hslice : ∀ u : ℕ → Fin 2, μ (Prod.mk u ⁻¹' Δ) = 0 := fun u ↦ by
      have heq : Prod.mk u ⁻¹' Δ = {u} := by
        ext v
        simp [Δ, eq_comm]
      rw [heq]
      exact infinitePi_fairBit_singleton u
    simp [hslice]
  have hae_ne : ∀ᵐ x ∂P, x 0 ≠ x 1 := ae_iff.mpr (by simpa [not_not] using hdiag_zero)
  have hae_one : ∀ᵐ x ∂P, (PatriciaTree.patriciaTupleHeight x : ℝ) = 1 :=
    hae_ne.mono fun x hx ↦ by
      rw [patriciaTupleHeight_finTwo_eq_one_of_ne hx, Nat.cast_one]
  rw [integral_congr_ae hae_one, integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- **Boundary `n = 0` witness**: on `Fin 0 → (ℕ → Fin 2)` under `Measure.pi Fin.elim0`, the
PATRICIA height is identically `0` with expectation `0`; at `t = 1` the sharp `2 * (∫ H + 1)`
bound yields `0 ≤ exp (-1 / 2) < 1`, while at `t = 0` the `2 * (0 : ℝ)` ceiling gives `1 = exp 0`
(consistent with Mathlib's totalized `/ 0 = 0`). -/
private theorem exists_patriciaTupleHeight_zero_boundary_witness :
    let μ₀ : Fin 0 → Measure (ℕ → Fin 2) := Fin.elim0
    (∀ i, IsProbabilityMeasure (μ₀ i)) ∧
    ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂(Measure.pi μ₀) = 0 ∧
    (Measure.pi μ₀).real
        {x | (PatriciaTree.patriciaTupleHeight x : ℝ) ≤
          ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂(Measure.pi μ₀) - 1} = 0 ∧
    (Measure.pi μ₀).real
        {x | (PatriciaTree.patriciaTupleHeight x : ℝ) ≤
          ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂(Measure.pi μ₀) - 1} ≤
      Real.exp (-(1 : ℝ) ^ 2 /
        (2 * (∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂(Measure.pi μ₀) + 1))) ∧
    Real.exp (-(1 : ℝ) ^ 2 /
      (2 * (∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂(Measure.pi μ₀) + 1))) < 1 ∧
    (Measure.pi μ₀).real
        {x | (PatriciaTree.patriciaTupleHeight x : ℝ) ≤
          ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂(Measure.pi μ₀) - 0} =
      Real.exp (-(0 : ℝ) ^ 2 / (2 * (0 : ℝ))) := by
  intro μ₀
  have hμ₀ : ∀ i : Fin 0, IsProbabilityMeasure (μ₀ i) := fun i ↦ i.elim0
  have hint : ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂(Measure.pi μ₀) = 0 := by
    simp
  have hempty :
      {x : Fin 0 → (ℕ → Fin 2) | (PatriciaTree.patriciaTupleHeight x : ℝ) ≤
        ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂(Measure.pi μ₀) - 1} = ∅ := by
    ext x
    simp
  have huniv :
      {x : Fin 0 → (ℕ → Fin 2) | (PatriciaTree.patriciaTupleHeight x : ℝ) ≤
        ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂(Measure.pi μ₀) - 0} = Set.univ := by
    ext x
    simp
  have htail := patriciaTupleHeight_measureReal_sub_integral_le_exp μ₀ zero_le_one
  have hexp_lt :
      Real.exp (-(1 : ℝ) ^ 2 /
        (2 * (∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂(Measure.pi μ₀) + 1))) < 1 := by
    rw [hint, Real.exp_lt_one_iff]
    norm_num
  have hprob0 :
      (Measure.pi μ₀).real
        {x | (PatriciaTree.patriciaTupleHeight x : ℝ) ≤
          ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂(Measure.pi μ₀) - 1} = 0 := by
    rw [hempty, measureReal_empty]
  have hprob_univ :
      (Measure.pi μ₀).real
        {x | (PatriciaTree.patriciaTupleHeight x : ℝ) ≤
          ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂(Measure.pi μ₀) - 0} =
        Real.exp (-(0 : ℝ) ^ 2 / (2 * (0 : ℝ))) := by
    rw [huniv, probReal_univ]
    norm_num
  exact ⟨hμ₀, hint, hprob0, htail, hexp_lt, hprob_univ⟩

/-- **Nontrivial `n = 2` witness under the fair-bit product measure**: on
`Fin 2 → (ℕ → Fin 2)` equipped with `Measure.pi fun _ ↦ Measure.infinitePi fun _ ↦ fairBit`, the
space is nontrivial, `0 < ∫ H ≤ 1`, and at deviation `t = 1 / 4` Devroye's lower-tail inequality
yields a strict `< 1` exponential bound. -/
private theorem exists_nontrivial_patriciaTupleHeight_fairBit_witness :
    let P : Measure (Fin 2 → (ℕ → Fin 2)) :=
      Measure.pi fun _ : Fin 2 ↦ Measure.infinitePi fun _ : ℕ ↦ fairBit
    let m : ℝ := ∫ y, (PatriciaTree.patriciaTupleHeight y : ℝ) ∂P
    Nontrivial (Fin 2 → (ℕ → Fin 2)) ∧
    0 < m ∧ m ≤ 1 ∧
    P.real {x | (PatriciaTree.patriciaTupleHeight x : ℝ) ≤ m - 1 / 4} ≤
      Real.exp (-((1 / 4 : ℝ) ^ 2) / (2 * (m + 1))) ∧
    Real.exp (-((1 / 4 : ℝ) ^ 2) / (2 * (m + 1))) < 1 := by
  intro P m
  have hm : m = 1 := integral_patriciaTupleHeight_finTwo_fairBit
  have htail := patriciaTupleHeight_measureReal_sub_integral_le_exp
    (fun _ : Fin 2 ↦ Measure.infinitePi fun _ : ℕ ↦ fairBit) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hexp_lt : Real.exp (-((1 / 4 : ℝ) ^ 2) / (2 * (m + 1))) < 1 := by
    rw [hm, Real.exp_lt_one_iff]
    norm_num
  exact ⟨inferInstance, by linarith, by linarith, htail, hexp_lt⟩

end Witnesses

end PaperLib.ProbabilityTheory
