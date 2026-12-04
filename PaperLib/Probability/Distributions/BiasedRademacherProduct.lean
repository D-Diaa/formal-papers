/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.Distributions.BiasedRademacher
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification

import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.MeasureTheory.Integral.Prod

/-!
# Product Closure, Sign Symmetries, and Divergences for Biased Rademacher Laws

This module develops multiplicative closure, sign symmetries, and exact information-theoretic
divergences for the biased Rademacher family `ProbabilityTheory.biasedRademacherMeasure p` on `ℝ`
(`p ∈ [-1, 1]`), together with its interaction with the symmetric Rademacher law
`TauCeti.Probability.rademacherMeasure`.

Specifically:
1. **Sign symmetries and binary scaling**: scaling by `c ∈ {-1, 1}` transforms
   `biasedRademacherMeasure p` into `biasedRademacherMeasure (c * p)` for every `p : ℝ`, with
   corresponding `HasLaw` pushforward rules under negation and `±1`-multiplication.
2. **Multiplicative closure and `IndepFun`/`HasLaw` transfer**: for `p, q ∈ [-1, 1]`, the product
   of independent biased Rademacher variables with parameters `p` and `q` has law
   `biasedRademacherMeasure (p * q)`. In particular, multiplying a symmetric Rademacher variable
   (`p = 0`) by any independent `biasedRademacherMeasure q` variable (`q ∈ [-1, 1]`) preserves
   `TauCeti.Probability.rademacherMeasure`, and any finite product of mutually independent biased
   Rademacher variables with parameters `p i ∈ [-1, 1]` has parameter `∏ i ∈ s, p i`.
3. **Exact total variation, chi-squared, and Kullback–Leibler divergences**: for `p, q ∈ [-1, 1]`,
   the normalized total-variation distance is `probTvDist = |p - q| / 2` (and `tvDist = |p - q|`).
   Whenever `q ∈ (-1, 1)`, `biasedRademacherMeasure p ≪ biasedRademacherMeasure q`, with
   `chiSqDiv = ENNReal.ofReal ((p - q) ^ 2 / (1 - q ^ 2))` and exact closed-form `klDiv`; at
   `q = 0` (`TauCeti.Probability.rademacherMeasure`), `chiSqDiv = ENNReal.ofReal (p ^ 2)` and
   `klDiv = ENNReal.ofReal (((1 - p) / 2) * Real.log (1 - p) + ((1 + p) / 2) * Real.log (1 + p))`.

## Main results

* `PaperLib.ProbabilityTheory.biasedRademacherMeasure_neg`,
  `PaperLib.ProbabilityTheory.biasedRademacherMeasure_const_mul`,
  `PaperLib.ProbabilityTheory.biasedRademacherMeasure_mul_const`,
  `PaperLib.ProbabilityTheory.HasLaw.neg_biasedRademacherMeasure`,
  `PaperLib.ProbabilityTheory.HasLaw.const_mul_biasedRademacherMeasure`,
  `PaperLib.ProbabilityTheory.HasLaw.mul_const_biasedRademacherMeasure`.
* `PaperLib.ProbabilityTheory.biasedRademacherMeasure_mul`,
  `PaperLib.ProbabilityTheory.HasLaw.mul_biasedRademacherMeasure`,
  `PaperLib.ProbabilityTheory.IndepFun.hasLaw_mul_biasedRademacherMeasure`,
  `PaperLib.ProbabilityTheory.rademacherMeasure_mul_biasedRademacherMeasure`,
  `PaperLib.ProbabilityTheory.biasedRademacherMeasure_mul_rademacherMeasure`,
  `PaperLib.ProbabilityTheory.HasLaw.rademacherMeasure_mul_biasedRademacherMeasure`,
  `PaperLib.ProbabilityTheory.IndepFun.hasLaw_rademacherMeasure_mul_biasedRademacherMeasure`,
  `PaperLib.ProbabilityTheory.HasLaw.biasedRademacherMeasure_mul_rademacherMeasure`,
  `PaperLib.ProbabilityTheory.IndepFun.hasLaw_biasedRademacherMeasure_mul_rademacherMeasure`,
  `PaperLib.ProbabilityTheory.iIndepFun.hasLaw_finset_prod_biasedRademacherMeasure`,
  `PaperLib.ProbabilityTheory.iIndepFun.hasLaw_prod_biasedRademacherMeasure`.
* `PaperLib.ProbabilityTheory.probTvDist_biasedRademacherMeasure`,
  `PaperLib.ProbabilityTheory.probTvDist_biasedRademacherMeasure_zero`,
  `PaperLib.ProbabilityTheory.tvDist_biasedRademacherMeasure`,
  `PaperLib.ProbabilityTheory.biasedRademacherMeasure_ac_of_mem_Ioo`,
  `PaperLib.ProbabilityTheory.biasedRademacherMeasure_ac_rademacherMeasure`,
  `PaperLib.ProbabilityTheory.chiSqDiv_biasedRademacherMeasure`,
  `PaperLib.ProbabilityTheory.chiSqDiv_biasedRademacherMeasure_zero`,
  `PaperLib.ProbabilityTheory.klDiv_biasedRademacherMeasure`,
  `PaperLib.ProbabilityTheory.klDiv_biasedRademacherMeasure_zero`.

## References

* T. M. Cover and J. A. Thomas, *Elements of Information Theory* (2006), Wiley-Interscience,
  Hoboken, NJ, Chapters 2 and 11, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), Springer Nature
  Switzerland, Chapters 3 and 5, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.

## Tags

biased Rademacher distribution, Rademacher distribution, total variation distance,
chi-squared divergence, Kullback-Leibler divergence
-/

public section

noncomputable section

open Filter MeasureTheory Real Set _root_.ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

namespace PaperLib.ProbabilityTheory

private lemma zero_mem_Icc_neg_one_one : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨by norm_num, by norm_num⟩

private lemma zero_mem_Ioo_neg_one_one : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 :=
  ⟨by norm_num, by norm_num⟩

/-! ### 1. Sign symmetries and multiplication by `±1` -/

section SignSymmetries

/-- Negation reverses the bias parameter `p ↦ -p` on `biasedRademacherMeasure p`. -/
theorem biasedRademacherMeasure_neg (p : ℝ) :
    (biasedRademacherMeasure p).map (-·) = biasedRademacherMeasure (-p) :=
  biasedRademacherMeasure_map_neg p

/-- Scaling `biasedRademacherMeasure p` by `c ∈ {-1, 1}` gives
`biasedRademacherMeasure (c * p)`. -/
theorem biasedRademacherMeasure_const_mul {c : ℝ} (hc : c = -1 ∨ c = 1) (p : ℝ) :
    (biasedRademacherMeasure p).map (c * ·) = biasedRademacherMeasure (c * p) := by
  rcases hc with rfl | rfl
  · simp
  · simp

/-- Right-multiplication of `biasedRademacherMeasure p` by `c ∈ {-1, 1}` gives
`biasedRademacherMeasure (p * c)`. -/
theorem biasedRademacherMeasure_mul_const {c : ℝ} (hc : c = -1 ∨ c = 1) (p : ℝ) :
    (biasedRademacherMeasure p).map (· * c) = biasedRademacherMeasure (p * c) := by
  simpa only [mul_comm _ c] using biasedRademacherMeasure_const_mul hc p

/-- If `X` has law `biasedRademacherMeasure p`, then `-X` has law
`biasedRademacherMeasure (-p)`. -/
theorem HasLaw.neg_biasedRademacherMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {p : ℝ} (hX : HasLaw X (biasedRademacherMeasure p) P) :
    HasLaw (fun ω ↦ -X ω) (biasedRademacherMeasure (-p)) P :=
  (HasLaw.mk measurable_neg.aemeasurable (biasedRademacherMeasure_neg p)).fun_comp hX

/-- If `X` has law `biasedRademacherMeasure p` and `c ∈ {-1, 1}`, then `c * X` has law
`biasedRademacherMeasure (c * p)`. -/
theorem HasLaw.const_mul_biasedRademacherMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {p c : ℝ} (hX : HasLaw X (biasedRademacherMeasure p) P) (hc : c = -1 ∨ c = 1) :
    HasLaw (fun ω ↦ c * X ω) (biasedRademacherMeasure (c * p)) P :=
  (HasLaw.mk (measurable_const_mul c).aemeasurable
    (biasedRademacherMeasure_const_mul hc p)).fun_comp hX

/-- If `X` has law `biasedRademacherMeasure p` and `c ∈ {-1, 1}`, then `X * c` has law
`biasedRademacherMeasure (p * c)`. -/
theorem HasLaw.mul_const_biasedRademacherMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {p c : ℝ} (hX : HasLaw X (biasedRademacherMeasure p) P) (hc : c = -1 ∨ c = 1) :
    HasLaw (fun ω ↦ X ω * c) (biasedRademacherMeasure (p * c)) P :=
  (HasLaw.mk (measurable_mul_const c).aemeasurable
    (biasedRademacherMeasure_mul_const hc p)).fun_comp hX

end SignSymmetries

/-! ### 2. Multiplicative closure of biased and symmetric Rademacher laws -/

section ProductClosure

private lemma prod_ae_mem_pair {p q : ℝ} :
    ∀ᵐ z ∂((biasedRademacherMeasure p).prod (biasedRademacherMeasure q)),
      z.1 ∈ ({(-1 : ℝ), 1} : Set ℝ) ∧ z.2 ∈ ({(-1 : ℝ), 1} : Set ℝ) :=
  (TauCeti.ae_of_ae_fst (ae_mem_pair_biasedRademacherMeasure p)).and
    (TauCeti.ae_of_ae_snd (ae_mem_pair_biasedRademacherMeasure q))

private lemma prod_mul_singleton_eq {p q : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1)
    (hq : q ∈ Set.Icc (-1 : ℝ) 1) {a : ℝ} (ha : a = -1 ∨ a = 1) :
    (((biasedRademacherMeasure p).prod (biasedRademacherMeasure q)).map
        (fun z : ℝ × ℝ ↦ z.1 * z.2)) {a} =
      ENNReal.ofReal ((1 + a * (p * q)) / 2) := by
  let m : ℝ × ℝ → ℝ := fun z ↦ z.1 * z.2
  have hm : Measurable m := measurable_fst.mul measurable_snd
  rw [Measure.map_apply hm (measurableSet_singleton a)]
  have h1p : 0 ≤ (1 - p) / 2 := by linarith [hp.2]
  have h2p : 0 ≤ (1 + p) / 2 := by linarith [hp.1]
  have h1aq : 0 ≤ (1 - a * q) / 2 := by rcases ha with rfl | rfl <;> linarith [hq.1, hq.2]
  have h2aq : 0 ≤ (1 + a * q) / 2 := by rcases ha with rfl | rfl <;> linarith [hq.1, hq.2]
  have hae : m ⁻¹' {a} =ᵐ[(biasedRademacherMeasure p).prod (biasedRademacherMeasure q)]
      ({(-1 : ℝ)} ×ˢ {-a}) ∪ ({(1 : ℝ)} ×ˢ {a}) := by
    filter_upwards [prod_ae_mem_pair (p := p) (q := q)] with z ⟨hz1, hz2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 hz2
    simp only [m, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_prod]
    rcases ha with rfl | rfl <;> rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2 <;>
      (rw [h1, h2]; norm_num)
  have hdisj : Disjoint (({(-1 : ℝ)} ×ˢ {-a}) : Set (ℝ × ℝ)) ({(1 : ℝ)} ×ˢ {a}) :=
    Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
      simp only [Set.mem_prod, Set.mem_singleton_iff] at hz1 hz2
      linarith [hz1.1, hz2.1]
  have hqneg : biasedRademacherMeasure q {-a} = ENNReal.ofReal ((1 - a * q) / 2) := by
    rcases ha with rfl | rfl
    · rw [neg_neg, biasedRademacherMeasure_singleton_one]
      simp [sub_eq_add_neg]
    · rw [biasedRademacherMeasure_singleton_neg_one]
      simp
  have hqpos : biasedRademacherMeasure q {a} = ENNReal.ofReal ((1 + a * q) / 2) := by
    rcases ha with rfl | rfl
    · rw [biasedRademacherMeasure_singleton_neg_one]
      simp [sub_eq_add_neg]
    · rw [biasedRademacherMeasure_singleton_one]
      simp
  rw [measure_congr hae,
    measure_union hdisj ((measurableSet_singleton 1).prod (measurableSet_singleton a)),
    Measure.prod_prod, Measure.prod_prod,
    biasedRademacherMeasure_singleton_neg_one, biasedRademacherMeasure_singleton_one,
    hqneg, hqpos, ← ENNReal.ofReal_mul h1p, ← ENNReal.ofReal_mul h2p,
    ← ENNReal.ofReal_add (mul_nonneg h1p h1aq) (mul_nonneg h2p h2aq)]
  congr 1
  ring

/-- **Multiplicative closure of biased Rademacher laws**: for `p, q ∈ [-1, 1]`, the product map
`(x, y) ↦ x * y` pushes `(biasedRademacherMeasure p).prod (biasedRademacherMeasure q)` forward to
`biasedRademacherMeasure (p * q)`. -/
theorem biasedRademacherMeasure_mul {p q : ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 1) (hq : q ∈ Set.Icc (-1 : ℝ) 1) :
    ((biasedRademacherMeasure p).prod (biasedRademacherMeasure q)).map
        (fun z : ℝ × ℝ ↦ z.1 * z.2) =
      biasedRademacherMeasure (p * q) := by
  have hm : Measurable (fun z : ℝ × ℝ ↦ z.1 * z.2) := measurable_fst.mul measurable_snd
  have hset : MeasurableSet ({(-1 : ℝ), 1} : Set ℝ) :=
    (measurableSet_singleton (-1)).union (measurableSet_singleton 1)
  refine eq_biasedRademacherMeasure ?_ ?_ ?_
  · refine (ae_map_iff hm.aemeasurable hset).mpr ?_
    filter_upwards [prod_ae_mem_pair (p := p) (q := q)] with z ⟨hz1, hz2⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz1 hz2 ⊢
    rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2 <;> (rw [h1, h2]; norm_num)
  · simpa [sub_eq_add_neg] using prod_mul_singleton_eq hp hq (a := -1) (Or.inl rfl)
  · simpa using prod_mul_singleton_eq hp hq (a := 1) (Or.inr rfl)

/-- If `X` and `Y` are independent with laws `biasedRademacherMeasure p` and
`biasedRademacherMeasure q` for `p, q ∈ [-1, 1]`, then `X * Y` has law
`biasedRademacherMeasure (p * q)`. -/
theorem HasLaw.mul_biasedRademacherMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {p q : ℝ}
    (hX : HasLaw X (biasedRademacherMeasure p) P)
    (hY : HasLaw Y (biasedRademacherMeasure q) P)
    (hXY : X ⟂ᵢ[P] Y)
    (hp : p ∈ Set.Icc (-1 : ℝ) 1) (hq : q ∈ Set.Icc (-1 : ℝ) 1) :
    HasLaw (fun ω ↦ X ω * Y ω) (biasedRademacherMeasure (p * q)) P := by
  have hP : IsProbabilityMeasure P :=
    (hX.isProbabilityMeasure_iff).mpr (isProbabilityMeasure_biasedRademacherMeasure hp)
  exact (HasLaw.mk (measurable_fst.mul measurable_snd).aemeasurable
    (biasedRademacherMeasure_mul hp hq)).comp (hXY.hasLaw_prod hX hY)

/-- `IndepFun`-receiver form of
`PaperLib.ProbabilityTheory.HasLaw.mul_biasedRademacherMeasure`. -/
theorem IndepFun.hasLaw_mul_biasedRademacherMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {p q : ℝ}
    (hXY : X ⟂ᵢ[P] Y)
    (hX : HasLaw X (biasedRademacherMeasure p) P)
    (hY : HasLaw Y (biasedRademacherMeasure q) P)
    (hp : p ∈ Set.Icc (-1 : ℝ) 1) (hq : q ∈ Set.Icc (-1 : ℝ) 1) :
    HasLaw (fun ω ↦ X ω * Y ω) (biasedRademacherMeasure (p * q)) P :=
  HasLaw.mul_biasedRademacherMeasure hX hY hXY hp hq

/-- **Symmetric absorption law**: multiplying the symmetric Rademacher law on the left by any
biased Rademacher law with `p ∈ [-1, 1]` preserves `TauCeti.Probability.rademacherMeasure`. -/
theorem rademacherMeasure_mul_biasedRademacherMeasure {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    (TauCeti.Probability.rademacherMeasure.prod (biasedRademacherMeasure p)).map
        (fun z : ℝ × ℝ ↦ z.1 * z.2) =
      TauCeti.Probability.rademacherMeasure := by
  rw [← biasedRademacherMeasure_zero]
  simpa using biasedRademacherMeasure_mul zero_mem_Icc_neg_one_one hp

/-- Symmetric absorption law on the right: multiplying `biasedRademacherMeasure p` (`p ∈ [-1, 1]`)
by `TauCeti.Probability.rademacherMeasure` preserves `TauCeti.Probability.rademacherMeasure`. -/
theorem biasedRademacherMeasure_mul_rademacherMeasure {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    ((biasedRademacherMeasure p).prod TauCeti.Probability.rademacherMeasure).map
        (fun z : ℝ × ℝ ↦ z.1 * z.2) =
      TauCeti.Probability.rademacherMeasure := by
  rw [← biasedRademacherMeasure_zero]
  simpa using biasedRademacherMeasure_mul hp zero_mem_Icc_neg_one_one

/-- If `X` has law `rademacherMeasure` and `Y` is independent of `X` with law
`biasedRademacherMeasure p` (`p ∈ [-1, 1]`), then `X * Y` has law `rademacherMeasure`. -/
theorem HasLaw.rademacherMeasure_mul_biasedRademacherMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} {p : ℝ}
    (hX : HasLaw X TauCeti.Probability.rademacherMeasure P)
    (hY : HasLaw Y (biasedRademacherMeasure p) P)
    (hXY : X ⟂ᵢ[P] Y) (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    HasLaw (fun ω ↦ X ω * Y ω) TauCeti.Probability.rademacherMeasure P := by
  rw [← biasedRademacherMeasure_zero] at hX ⊢
  simpa using HasLaw.mul_biasedRademacherMeasure hX hY hXY zero_mem_Icc_neg_one_one hp

/-- `IndepFun`-receiver form of
`PaperLib.ProbabilityTheory.HasLaw.rademacherMeasure_mul_biasedRademacherMeasure`. -/
theorem IndepFun.hasLaw_rademacherMeasure_mul_biasedRademacherMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {p : ℝ}
    (hXY : X ⟂ᵢ[P] Y)
    (hX : HasLaw X TauCeti.Probability.rademacherMeasure P)
    (hY : HasLaw Y (biasedRademacherMeasure p) P) (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    HasLaw (fun ω ↦ X ω * Y ω) TauCeti.Probability.rademacherMeasure P :=
  HasLaw.rademacherMeasure_mul_biasedRademacherMeasure hX hY hXY hp

/-- If `X` has law `biasedRademacherMeasure p` (`p ∈ [-1, 1]`) and `Y` is independent of `X` with
law `rademacherMeasure`, then `X * Y` has law `rademacherMeasure`. -/
theorem HasLaw.biasedRademacherMeasure_mul_rademacherMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : Ω → ℝ} {p : ℝ}
    (hX : HasLaw X (biasedRademacherMeasure p) P)
    (hY : HasLaw Y TauCeti.Probability.rademacherMeasure P)
    (hXY : X ⟂ᵢ[P] Y) (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    HasLaw (fun ω ↦ X ω * Y ω) TauCeti.Probability.rademacherMeasure P := by
  rw [← biasedRademacherMeasure_zero] at hY ⊢
  simpa using HasLaw.mul_biasedRademacherMeasure hX hY hXY hp zero_mem_Icc_neg_one_one

/-- `IndepFun`-receiver form of
`PaperLib.ProbabilityTheory.HasLaw.biasedRademacherMeasure_mul_rademacherMeasure`. -/
theorem IndepFun.hasLaw_biasedRademacherMeasure_mul_rademacherMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {p : ℝ}
    (hXY : X ⟂ᵢ[P] Y)
    (hX : HasLaw X (biasedRademacherMeasure p) P)
    (hY : HasLaw Y TauCeti.Probability.rademacherMeasure P) (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    HasLaw (fun ω ↦ X ω * Y ω) TauCeti.Probability.rademacherMeasure P :=
  HasLaw.biasedRademacherMeasure_mul_rademacherMeasure hX hY hXY hp

private lemma finset_prod_mem_Icc_neg_one_one {ι : Type*} {p : ι → ℝ} (s : Finset ι)
    (hp : ∀ i ∈ s, p i ∈ Set.Icc (-1 : ℝ) 1) : ∏ i ∈ s, p i ∈ Set.Icc (-1 : ℝ) 1 := by
  refine Finset.prod_induction p (· ∈ Set.Icc (-1 : ℝ) 1) ?_ ⟨by norm_num, le_rfl⟩ hp
  intro a b ha hb
  have habs : |a * b| ≤ 1 := by
    rw [abs_mul]
    have h1 : |a| ≤ 1 := abs_le.mpr ha
    have h2 : |b| ≤ 1 := abs_le.mpr hb
    nlinarith [abs_nonneg a, abs_nonneg b]
  exact abs_le.mp habs

/-- Any finite product of mutually independent biased Rademacher random variables indexed by
`s : Finset ι` has law `biasedRademacherMeasure (∏ i ∈ s, p i)`. -/
theorem iIndepFun.hasLaw_finset_prod_biasedRademacherMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ι → Ω → ℝ} {p : ι → ℝ}
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (biasedRademacherMeasure (p i)) P)
    (hp : ∀ i, p i ∈ Set.Icc (-1 : ℝ) 1) (s : Finset ι) :
    HasLaw (fun ω ↦ ∏ i ∈ s, X i ω) (biasedRademacherMeasure (∏ i ∈ s, p i)) P := by
  classical
  have hP : IsProbabilityMeasure P := hind.isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, biasedRademacherMeasure_one]
    exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
  | @insert i s hi ih =>
    have hind0 : IndepFun (∏ j ∈ s, X j) (X i) P :=
      hind.indepFun_finsetProd_of_notMem₀ (fun j ↦ (hX j).aemeasurable) hi
    have hind' : IndepFun (X i) (fun ω ↦ ∏ j ∈ s, X j ω) P := by
      refine hind0.symm.congr (Filter.Eventually.of_forall fun _ ↦ rfl) ?_
      exact Filter.Eventually.of_forall fun ω ↦ by simp
    have hprod := IndepFun.hasLaw_mul_biasedRademacherMeasure hind' (hX i) ih (hp i)
      (finset_prod_mem_Icc_neg_one_one s fun j _ ↦ hp j)
    simpa [Finset.prod_insert hi] using hprod

/-- Full finite-type product of mutually independent biased Rademacher random variables. -/
theorem iIndepFun.hasLaw_prod_biasedRademacherMeasure {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {X : ι → Ω → ℝ} {p : ι → ℝ}
    (hind : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (biasedRademacherMeasure (p i)) P)
    (hp : ∀ i, p i ∈ Set.Icc (-1 : ℝ) 1) :
    HasLaw (fun ω ↦ ∏ i : ι, X i ω) (biasedRademacherMeasure (∏ i : ι, p i)) P :=
  iIndepFun.hasLaw_finset_prod_biasedRademacherMeasure hind hX hp Finset.univ

end ProductClosure

/-! ### 3. Total variation, chi-squared, and Kullback–Leibler divergences -/

section Divergences

private lemma biasedRademacherMeasure_singleton_neg_one_ne_zero {q : ℝ} (hq : q < 1) :
    biasedRademacherMeasure q {(-1 : ℝ)} ≠ 0 := by
  rw [biasedRademacherMeasure_singleton_neg_one]
  exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'

private lemma biasedRademacherMeasure_singleton_one_ne_zero {q : ℝ} (hq : -1 < q) :
    biasedRademacherMeasure q {(1 : ℝ)} ≠ 0 := by
  rw [biasedRademacherMeasure_singleton_one]
  exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'

/-- **Normalized total-variation distance between biased Rademacher laws**: for `p, q ∈ [-1, 1]`,
`probTvDist (biasedRademacherMeasure p) (biasedRademacherMeasure q) = |p - q| / 2`. -/
theorem probTvDist_biasedRademacherMeasure {p q : ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 1) (hq : q ∈ Set.Icc (-1 : ℝ) 1) :
    probTvDist (biasedRademacherMeasure p) (biasedRademacherMeasure q) = |p - q| / 2 := by
  have hpProb := isProbabilityMeasure_biasedRademacherMeasure hp
  have hqProb := isProbabilityMeasure_biasedRademacherMeasure hq
  have h1p : 0 ≤ (1 - p) / 2 := by linarith [hp.2]
  have h2p : 0 ≤ (1 + p) / 2 := by linarith [hp.1]
  have h1q : 0 ≤ (1 - q) / 2 := by linarith [hq.2]
  have h2q : 0 ≤ (1 + q) / 2 := by linarith [hq.1]
  have hnonneg : 0 ≤ |p - q| / 2 := div_nonneg (abs_nonneg (p - q)) zero_le_two
  refine le_antisymm ?_ ?_
  -- Step 1: bound every measurable event `B` by splitting on membership of `-1` and `1`.
  · rw [probTvDist_eq_iSup_abs_measureReal_sub]
    refine ciSup_le fun B ↦ ?_
    by_cases hB : MeasurableSet B
    · rw [ciSup_pos hB]
      classical
      rw [measureReal_def, measureReal_def, biasedRademacherMeasure_apply p hB,
        biasedRademacherMeasure_apply q hB]
      by_cases hm1 : (-1 : ℝ) ∈ B <;> by_cases hp1 : (1 : ℝ) ∈ B
      · have hdiff :
            (ENNReal.ofReal ((1 - p) / 2) + ENNReal.ofReal ((1 + p) / 2)).toReal -
              (ENNReal.ofReal ((1 - q) / 2) + ENNReal.ofReal ((1 + q) / 2)).toReal = 0 := by
          rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
            ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal h1p, ENNReal.toReal_ofReal h2p,
            ENNReal.toReal_ofReal h1q, ENNReal.toReal_ofReal h2q]
          ring
        simpa [hm1, hp1, hdiff] using hnonneg
      · simp only [hm1, hp1, ↓reduceIte, add_zero, ENNReal.toReal_ofReal h1p,
          ENNReal.toReal_ofReal h1q]
        rw [show (1 - p) / 2 - (1 - q) / 2 = -(p - q) / 2 by ring, neg_div, abs_neg, abs_div,
          abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      · simp only [hm1, hp1, ↓reduceIte, zero_add, ENNReal.toReal_ofReal h2p,
          ENNReal.toReal_ofReal h2q]
        rw [show (1 + p) / 2 - (1 + q) / 2 = (p - q) / 2 by ring, abs_div,
          abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      · simpa [hm1, hp1] using hnonneg
    · simpa [hB] using hnonneg
  -- Step 2: attain `|p - q| / 2` on the singleton event `{1}`.
  · have hbound := abs_measureReal_sub_le_probTvDist (biasedRademacherMeasure p)
      (biasedRademacherMeasure q) (measurableSet_singleton (1 : ℝ))
    rw [measureReal_def, measureReal_def, biasedRademacherMeasure_singleton_one,
      biasedRademacherMeasure_singleton_one, ENNReal.toReal_ofReal h2p,
      ENNReal.toReal_ofReal h2q, show (1 + p) / 2 - (1 + q) / 2 = (p - q) / 2 by ring,
      abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at hbound
    exact hbound

/-- Normalized total-variation distance from `biasedRademacherMeasure p` (`p ∈ [-1, 1]`) to the
symmetric Rademacher law `TauCeti.Probability.rademacherMeasure`. -/
theorem probTvDist_biasedRademacherMeasure_zero {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    probTvDist (biasedRademacherMeasure p) TauCeti.Probability.rademacherMeasure = |p| / 2 := by
  rw [← biasedRademacherMeasure_zero]
  simpa using probTvDist_biasedRademacherMeasure hp zero_mem_Icc_neg_one_one

/-- Unnormalized total-variation distance between biased Rademacher laws for `p, q ∈ [-1, 1]`:
`tvDist (biasedRademacherMeasure p) (biasedRademacherMeasure q) = |p - q|`. -/
theorem tvDist_biasedRademacherMeasure {p q : ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 1) (hq : q ∈ Set.Icc (-1 : ℝ) 1) :
    tvDist (biasedRademacherMeasure p) (biasedRademacherMeasure q) = |p - q| := by
  have h := probTvDist_biasedRademacherMeasure hp hq
  rw [probTvDist_def] at h
  linarith

/-- For every `p : ℝ` and interior reference bias `q ∈ (-1, 1)`, `biasedRademacherMeasure p` is
absolutely continuous with respect to `biasedRademacherMeasure q`. -/
theorem biasedRademacherMeasure_ac_of_mem_Ioo (p : ℝ) {q : ℝ} (hq : q ∈ Set.Ioo (-1 : ℝ) 1) :
    biasedRademacherMeasure p ≪ biasedRademacherMeasure q := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hνs ↦ ?_
  have hm1_not : (-1 : ℝ) ∉ s := fun hmem ↦ by
    have hle : biasedRademacherMeasure q {(-1 : ℝ)} ≤ biasedRademacherMeasure q s :=
      measure_mono (Set.singleton_subset_iff.mpr hmem)
    rw [hνs, nonpos_iff_eq_zero] at hle
    exact biasedRademacherMeasure_singleton_neg_one_ne_zero hq.2 hle
  have hp1_not : (1 : ℝ) ∉ s := fun hmem ↦ by
    have hle : biasedRademacherMeasure q {(1 : ℝ)} ≤ biasedRademacherMeasure q s :=
      measure_mono (Set.singleton_subset_iff.mpr hmem)
    rw [hνs, nonpos_iff_eq_zero] at hle
    exact biasedRademacherMeasure_singleton_one_ne_zero hq.1 hle
  classical
  rw [biasedRademacherMeasure_apply p hs]
  simp [hm1_not, hp1_not]

/-- Every `biasedRademacherMeasure p` is absolutely continuous with respect to
`TauCeti.Probability.rademacherMeasure`. -/
theorem biasedRademacherMeasure_ac_rademacherMeasure (p : ℝ) :
    biasedRademacherMeasure p ≪ TauCeti.Probability.rademacherMeasure := by
  rw [← biasedRademacherMeasure_zero]
  exact biasedRademacherMeasure_ac_of_mem_Ioo p zero_mem_Ioo_neg_one_one

private lemma lintegral_biasedRademacherMeasure (q : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂biasedRademacherMeasure q =
      ENNReal.ofReal ((1 - q) / 2) * f (-1) + ENNReal.ofReal ((1 + q) / 2) * f 1 := by
  rw [biasedRademacherMeasure_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac' _ hf, lintegral_dirac' _ hf]
  simp only [smul_eq_mul]

private lemma toReal_rnDeriv_biasedRademacher_neg_one {p q : ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 1) (hq : q ∈ Set.Ioo (-1 : ℝ) 1) :
    ((biasedRademacherMeasure p).rnDeriv (biasedRademacherMeasure q) (-1 : ℝ)).toReal =
      (1 - p) / (1 - q) := by
  have hne0 := biasedRademacherMeasure_singleton_neg_one_ne_zero hq.2
  rw [Measure.rnDeriv_eq_measure_singleton_div hne0 (measure_ne_top _ _),
    biasedRademacherMeasure_singleton_neg_one, biasedRademacherMeasure_singleton_neg_one,
    ENNReal.toReal_div, ENNReal.toReal_ofReal (by linarith [hp.2]),
    ENNReal.toReal_ofReal (by linarith [hq.2]), div_div_div_cancel_right₀ two_ne_zero]

private lemma toReal_rnDeriv_biasedRademacher_one {p q : ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 1) (hq : q ∈ Set.Ioo (-1 : ℝ) 1) :
    ((biasedRademacherMeasure p).rnDeriv (biasedRademacherMeasure q) (1 : ℝ)).toReal =
      (1 + p) / (1 + q) := by
  have hne0 := biasedRademacherMeasure_singleton_one_ne_zero hq.1
  rw [Measure.rnDeriv_eq_measure_singleton_div hne0 (measure_ne_top _ _),
    biasedRademacherMeasure_singleton_one, biasedRademacherMeasure_singleton_one,
    ENNReal.toReal_div, ENNReal.toReal_ofReal (by linarith [hp.1]),
    ENNReal.toReal_ofReal (by linarith [hq.1]), div_div_div_cancel_right₀ two_ne_zero]

/-- **Pearson chi-squared divergence between biased Rademacher laws**: for `p ∈ [-1, 1]` and
interior reference bias `q ∈ (-1, 1)`,
`InformationTheory.chiSqDiv (biasedRademacherMeasure p) (biasedRademacherMeasure q) =
  ENNReal.ofReal ((p - q) ^ 2 / (1 - q ^ 2))`. -/
theorem chiSqDiv_biasedRademacherMeasure {p q : ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 1) (hq : q ∈ Set.Ioo (-1 : ℝ) 1) :
    InformationTheory.chiSqDiv (biasedRademacherMeasure p) (biasedRademacherMeasure q) =
      ENNReal.ofReal ((p - q) ^ 2 / (1 - q ^ 2)) := by
  have hac := biasedRademacherMeasure_ac_of_mem_Ioo p hq
  rw [InformationTheory.chiSqDiv_of_ac hac]
  have hf_meas : Measurable (fun x : ℝ ↦
      ENNReal.ofReal
        ((((biasedRademacherMeasure p).rnDeriv (biasedRademacherMeasure q) x).toReal - 1) ^ 2)) :=
    by fun_prop
  rw [lintegral_biasedRademacherMeasure q hf_meas,
    toReal_rnDeriv_biasedRademacher_neg_one hp hq, toReal_rnDeriv_biasedRademacher_one hp hq]
  have h1q : 0 ≤ (1 - q) / 2 := by linarith [hq.2]
  have h2q : 0 ≤ (1 + q) / 2 := by linarith [hq.1]
  rw [← ENNReal.ofReal_mul h1q, ← ENNReal.ofReal_mul h2q,
    ← ENNReal.ofReal_add (mul_nonneg h1q (sq_nonneg _)) (mul_nonneg h2q (sq_nonneg _))]
  have h1q_ne : 1 - q ≠ 0 := by linarith [hq.2]
  have h2q_ne : 1 + q ≠ 0 := by linarith [hq.1]
  have hsq_ne : 1 - q ^ 2 ≠ 0 := by nlinarith [hq.1, hq.2]
  congr 1
  field_simp [h1q_ne, h2q_ne, hsq_ne]
  ring

/-- **Pearson chi-squared divergence against the symmetric Rademacher law**: for `p ∈ [-1, 1]`,
`InformationTheory.chiSqDiv (biasedRademacherMeasure p) TauCeti.Probability.rademacherMeasure =
  ENNReal.ofReal (p ^ 2)`. -/
theorem chiSqDiv_biasedRademacherMeasure_zero {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    InformationTheory.chiSqDiv (biasedRademacherMeasure p) TauCeti.Probability.rademacherMeasure =
      ENNReal.ofReal (p ^ 2) := by
  rw [← biasedRademacherMeasure_zero]
  simpa using chiSqDiv_biasedRademacherMeasure hp zero_mem_Ioo_neg_one_one

/-- **Kullback–Leibler divergence between biased Rademacher laws**: for `p ∈ [-1, 1]` and
interior reference bias `q ∈ (-1, 1)`,
`InformationTheory.klDiv (biasedRademacherMeasure p) (biasedRademacherMeasure q) =
  ENNReal.ofReal (((1 - p) / 2) * Real.log ((1 - p) / (1 - q)) +
    ((1 + p) / 2) * Real.log ((1 + p) / (1 + q)))`. -/
theorem klDiv_biasedRademacherMeasure {p q : ℝ}
    (hp : p ∈ Set.Icc (-1 : ℝ) 1) (hq : q ∈ Set.Ioo (-1 : ℝ) 1) :
    InformationTheory.klDiv (biasedRademacherMeasure p) (biasedRademacherMeasure q) =
      ENNReal.ofReal
        (((1 - p) / 2) * Real.log ((1 - p) / (1 - q)) +
          ((1 + p) / 2) * Real.log ((1 + p) / (1 + q))) := by
  have hac := biasedRademacherMeasure_ac_of_mem_Ioo p hq
  have hpProb := isProbabilityMeasure_biasedRademacherMeasure hp
  have hqProb := isProbabilityMeasure_biasedRademacherMeasure ⟨hq.1.le, hq.2.le⟩
  rw [InformationTheory.klDiv_of_ac_of_integrable hac (integrable_biasedRademacherMeasure p _),
    probReal_univ, probReal_univ, add_sub_cancel_right, integral_biasedRademacherMeasure hp]
  have hq_neg_ne0 := biasedRademacherMeasure_singleton_neg_one_ne_zero hq.2
  have hq_pos_ne0 := biasedRademacherMeasure_singleton_one_ne_zero hq.1
  rw [Measure.llr_eq_log_real_div_real_singleton _ _ (-1) hq_neg_ne0 (measure_ne_top _ _),
    Measure.llr_eq_log_real_div_real_singleton _ _ 1 hq_pos_ne0 (measure_ne_top _ _),
    measureReal_def, measureReal_def, measureReal_def, measureReal_def,
    biasedRademacherMeasure_singleton_neg_one, biasedRademacherMeasure_singleton_neg_one,
    biasedRademacherMeasure_singleton_one, biasedRademacherMeasure_singleton_one,
    ENNReal.toReal_ofReal (by linarith [hp.2]), ENNReal.toReal_ofReal (by linarith [hq.2]),
    ENNReal.toReal_ofReal (by linarith [hp.1]), ENNReal.toReal_ofReal (by linarith [hq.1]),
    div_div_div_cancel_right₀ two_ne_zero, div_div_div_cancel_right₀ two_ne_zero]
  simp only [smul_eq_mul]

/-- **Kullback–Leibler divergence against the symmetric Rademacher law**: for `p ∈ [-1, 1]`,
`InformationTheory.klDiv (biasedRademacherMeasure p) TauCeti.Probability.rademacherMeasure =
  ENNReal.ofReal (((1 - p) / 2) * Real.log (1 - p) + ((1 + p) / 2) * Real.log (1 + p))`. -/
theorem klDiv_biasedRademacherMeasure_zero {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) :
    InformationTheory.klDiv (biasedRademacherMeasure p) TauCeti.Probability.rademacherMeasure =
      ENNReal.ofReal (((1 - p) / 2) * Real.log (1 - p) + ((1 + p) / 2) * Real.log (1 + p)) := by
  rw [← biasedRademacherMeasure_zero]
  simpa using klDiv_biasedRademacherMeasure hp zero_mem_Ioo_neg_one_one

end Divergences

end PaperLib.ProbabilityTheory
