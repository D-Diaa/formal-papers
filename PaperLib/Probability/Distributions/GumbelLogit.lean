module

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import TauCeti.Probability.Distributions.Gumbel.Basic
public import TauCeti.Probability.Distributions.Logistic.Basic

import PaperLib.Probability.Distributions.GumbelTruncation
import TauCeti.Probability.Distributions.Logistic.Gumbel

/-!
# Gumbel-Max and Gumbel-Min Logit Choice Laws

This module develops the McFadden multinomial logit (softmax) choice identities for maxima and
minima of independent shifted standard Gumbel random variables
(`TauCeti.Probability.gumbelMeasure 0 1`, in the maximum convention with CDF
$t \mapsto \exp(-e^{-t})$):

1. **Coordinate-vs-complement-maximum independence**: for a mutually independent family
   `(ζ z)_z`, a shifted coordinate `ζ i + u i` is independent of the finite maximum
   `K.sup' hK (fun z ↦ ζ z + u z)` over any nonempty finite index set `K` not containing `i`
   (in particular `K = J.erase i`).
2. **Tie-zero probabilities**: independent shifted Gumbel variables of a common positive scale
   collide with probability zero because their difference has a continuous logistic law; in
   particular, `ζ i + u i` almost surely never ties another coordinate `ζ j + u j` (`i ≠ j`) or
   the maximum over `J.erase i`.
3. **Gumbel-Max logit choice law**: for any finite index set `J`, member `i ∈ J`, deterministic
   utilities `u : ι → ℝ`, and mutually independent standard Gumbel noise `(ζ z)_{z ∈ J}`, both the
   weak argmax event `{ω | ζ i ω + u i = J.sup' ⟨i, hi⟩ (fun z ↦ ζ z ω + u z)}` and the strict
   argmax event `{ω | ∀ j ∈ J, j ≠ i → ζ j ω + u j < ζ i ω + u i}` have probability
   `J.softmax u i = Real.exp (u i) / ∑ z ∈ J, Real.exp (u z)`, proved directly in `ℝ≥0∞` and
   `ℝ` as well as on `[Fintype ι]` and canonical product spaces.
4. **Gumbel-Min logit choice law with temperature scale `σ > 0`**: minimizing perturbed costs
   `c z - σ * ζ z` selects `i ∈ J` with logit probability `J.softmax (fun z ↦ -(c z / σ)) i`,
   including measurability helpers and indicator-expectation identities on `Measure.pi`.
5. **Non-vacuity and sharpness witnesses**: concrete `Fin 2` evaluations showing uniform `1 / 2`
   probabilities for equal utilities, exact distinct probabilities `1 / 3 < 2 / 3` for utilities
   `0` and `Real.log 2`, and reversed `2 / 3 > 1 / 3` probabilities for Gumbel-Min costs.

## Main declarations

- `ProbabilityTheory.indepFun_add_sup'_add_of_notMem`,
  `ProbabilityTheory.indepFun_add_sup'_erase_add`:
  independence of one shifted coordinate from the maximum of disjoint shifted coordinates.
- `ProbabilityTheory.logisticMeasure_singleton`,
  `ProbabilityTheory.measure_eq_of_indepFun_gumbel`,
  `ProbabilityTheory.measure_add_eq_add_of_gumbel`,
  `ProbabilityTheory.measure_add_eq_sup'_add_of_gumbel`,
  `ProbabilityTheory.measure_add_eq_sup'_erase_add_of_gumbel`:
  zero singleton mass for logistic laws and zero tie probability for shifted independent Gumbel
  variables and their finite maxima.
- `ProbabilityTheory.measure_eq_sup'_add_of_gumbel`,
  `ProbabilityTheory.measureReal_eq_sup'_add_of_gumbel`,
  `ProbabilityTheory.measure_forall_lt_add_of_gumbel`,
  `ProbabilityTheory.measureReal_forall_lt_add_of_gumbel`,
  `ProbabilityTheory.measureReal_eq_sup'_univ_add_of_gumbel`,
  `ProbabilityTheory.measureReal_pi_eq_sup'_univ_add_of_gumbel`:
  Gumbel-Max multinomial logit choice formulas in `ℝ≥0∞` and `ℝ`, both weak and strict, over
  arbitrary finite sets and finite product spaces.
- `ProbabilityTheory.measurableSet_eq_sup'_add`,
  `ProbabilityTheory.measurableSet_eq_inf'_sub_mul`,
  `ProbabilityTheory.measurableSet_pi_eq_inf'_sub_mul`,
  `ProbabilityTheory.measure_eq_inf'_sub_mul_of_gumbel`,
  `ProbabilityTheory.measureReal_eq_inf'_sub_mul_of_gumbel`,
  `ProbabilityTheory.measureReal_eq_inf'_sub_mul_of_gumbel_eq_div`,
  `ProbabilityTheory.measure_forall_lt_sub_mul_of_gumbel`,
  `ProbabilityTheory.measureReal_forall_lt_sub_mul_of_gumbel`,
  `ProbabilityTheory.measureReal_pi_eq_inf'_sub_mul_of_gumbel`,
  `ProbabilityTheory.integral_indicator_one_eq_inf'_sub_mul_of_gumbel`,
  `ProbabilityTheory.integral_pi_indicator_one_eq_inf'_sub_mul_of_gumbel`:
  Gumbel-Min logit choice formulas with positive temperature scale `σ > 0`, measurability helpers,
  and indicator-expectation identities.
- `ProbabilityTheory.measureReal_pi_fin2_eq_sup'_zero`,
  `ProbabilityTheory.measureReal_pi_fin2_eq_sup'_zero_log_two_zero`,
  `ProbabilityTheory.measureReal_pi_fin2_eq_sup'_zero_log_two_one`,
  `ProbabilityTheory.measureReal_pi_fin2_eq_sup'_zero_log_two_lt`,
  `ProbabilityTheory.measureReal_pi_fin2_eq_inf'_zero_log_two_zero`,
  `ProbabilityTheory.measureReal_pi_fin2_eq_inf'_zero_log_two_one`:
  concrete `Fin 2` non-vacuity and sharpness witnesses.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set TauCeti.Probability
open scoped ENNReal ProbabilityTheory BigOperators

namespace ProbabilityTheory

/-! ### Helper measurability and shift lemmas -/

section Helpers

private lemma measurable_finset_sup' {ι Ω : Type*} [MeasurableSpace Ω]
    {J : Finset ι} (hJ : J.Nonempty) {f : ι → Ω → ℝ}
    (hf : ∀ z ∈ J, Measurable (f z)) :
    Measurable (fun ω ↦ J.sup' hJ fun z ↦ f z ω) := by
  classical
  refine Finset.Nonempty.cons_induction (s := J) (hs := hJ) ?_ ?_ hf
  · intro a ha
    simpa using ha a (Finset.mem_singleton_self a)
  · intro a s has hs ih hms
    have h1 : Measurable (f a) := hms a (Finset.mem_cons_self a s)
    have h2 : Measurable (fun ω ↦ s.sup' hs fun z ↦ f z ω) :=
      ih fun z hz ↦ hms z (Finset.mem_cons_of_mem hz)
    have hfun : (fun ω ↦ (s.cons a has).sup' (Finset.cons_nonempty has) fun z ↦ f z ω) =
        fun ω ↦ f a ω ⊔ s.sup' hs fun z ↦ f z ω := by
      funext ω
      exact Finset.sup'_cons (f := fun z ↦ f z ω) hs
    rw [hfun]
    exact h1.sup h2

private lemma measurable_finset_inf' {ι Ω : Type*} [MeasurableSpace Ω]
    {J : Finset ι} (hJ : J.Nonempty) {f : ι → Ω → ℝ}
    (hf : ∀ z ∈ J, Measurable (f z)) :
    Measurable (fun ω ↦ J.inf' hJ fun z ↦ f z ω) := by
  classical
  refine Finset.Nonempty.cons_induction (s := J) (hs := hJ) ?_ ?_ hf
  · intro a ha
    simpa using ha a (Finset.mem_singleton_self a)
  · intro a s has hs ih hms
    have h1 : Measurable (f a) := hms a (Finset.mem_cons_self a s)
    have h2 : Measurable (fun ω ↦ s.inf' hs fun z ↦ f z ω) :=
      ih fun z hz ↦ hms z (Finset.mem_cons_of_mem hz)
    have hfun : (fun ω ↦ (s.cons a has).inf' (Finset.cons_nonempty has) fun z ↦ f z ω) =
        fun ω ↦ f a ω ⊓ s.inf' hs fun z ↦ f z ω := by
      funext ω
      exact Finset.inf'_cons (f := fun z ↦ f z ω) hs
    rw [hfun]
    exact h1.inf h2

private lemma hasLaw_add_const_gumbelMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m s : ℝ} (hX : HasLaw X (gumbelMeasure m s) P) (a : ℝ) :
    HasLaw (fun ω ↦ X ω + a) (gumbelMeasure (m + a) s) P := by
  have h := hasLaw_affine_gumbelMeasure one_pos a hX
  simpa only [one_mul, add_comm a] using h

private lemma iIndepFun_eval_pi_gumbel {ι : Type*} [Fintype ι] :
    iIndepFun (fun z (ε : ι → ℝ) ↦ ε z) (Measure.pi fun _ : ι ↦ gumbelMeasure 0 1) := by
  have : IsProbabilityMeasure (gumbelMeasure 0 1) := isProbabilityMeasure_gumbelMeasure one_pos 0
  exact iIndepFun_pi (X := fun _ : ι ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id

private lemma hasLaw_eval_pi_gumbel {ι : Type*} [Fintype ι] (z : ι) :
    HasLaw (fun ε : ι → ℝ ↦ ε z) (gumbelMeasure 0 1)
      (Measure.pi fun _ : ι ↦ gumbelMeasure 0 1) := by
  have : IsProbabilityMeasure (gumbelMeasure 0 1) := isProbabilityMeasure_gumbelMeasure one_pos 0
  exact (measurePreserving_eval (fun _ : ι ↦ gumbelMeasure 0 1) z).hasLaw

end Helpers

/-! ### Independence of a coordinate from the maximum of remaining coordinates -/

section CoordinateMaxIndependence

/-- For a mutually independent family `(ζ z)_z`, a shifted coordinate `ζ i + u i` is independent
of the finite maximum `K.sup' hK (fun z ↦ ζ z + u z)` over any nonempty finite set `K` not
containing `i`, requiring `AEMeasurable` only on `insert i K`. -/
theorem indepFun_add_sup'_add_of_notMem {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : Finset ι} (hK : K.Nonempty) {i : ι} (hi : i ∉ K) {ζ : ι → Ω → ℝ} (u : ι → ℝ)
    (hindep : iIndepFun ζ P) (hmeas_i : AEMeasurable (ζ i) P)
    (hmeas_K : ∀ z ∈ K, AEMeasurable (ζ z) P) :
    IndepFun (fun ω ↦ ζ i ω + u i) (fun ω ↦ K.sup' hK fun z ↦ ζ z ω + u z) P := by
  classical
  let L : Finset ι := insert i K
  have hindepL : iIndepFun (fun z : L ↦ ζ z.1) P := hindep.precomp Subtype.val_injective
  have hmeasL : ∀ z : L, AEMeasurable (ζ z.1) P := fun z ↦ by
    rcases Finset.mem_insert.mp z.2 with hzi | hzK
    · rw [hzi]
      exact hmeas_i
    · exact hmeas_K z.1 hzK
  let iL : L := ⟨i, Finset.mem_insert_self i K⟩
  let S : Finset L := {iL}
  let emb : {z // z ∈ K} ↪ L :=
    ⟨fun z ↦ ⟨z.1, Finset.mem_insert_of_mem z.2⟩, fun a b hab ↦
      Subtype.ext (Subtype.mk.inj hab)⟩
  let T : Finset L := K.attach.map emb
  have hST : Disjoint S T := by
    refine Finset.disjoint_singleton_left.mpr ?_
    simp only [T, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, emb,
      iL, not_exists]
    intro z hz hzi
    exact hi (Subtype.mk.inj hzi ▸ hz)
  have hST_indep : IndepFun (fun ω (z : S) ↦ ζ z.1.1 ω) (fun ω (z : T) ↦ ζ z.1.1 ω) P :=
    hindepL.indepFun_finset₀ S T hST hmeasL
  let φ : (S → ℝ) → ℝ := fun x ↦ x ⟨iL, Finset.mem_singleton_self iL⟩ + u i
  have hφ : Measurable φ := by
    dsimp only [φ]
    fun_prop
  have hT_ne : T.attach.Nonempty := by
    rcases hK with ⟨z₀, hz₀⟩
    exact ⟨⟨emb ⟨z₀, hz₀⟩, Finset.mem_map.mpr ⟨⟨z₀, hz₀⟩, Finset.mem_attach _ _, rfl⟩⟩,
      Finset.mem_attach _ _⟩
  let ψ : (T → ℝ) → ℝ := fun y ↦ T.attach.sup' hT_ne fun z ↦ y z + u z.1.1
  have hψ : Measurable ψ :=
    measurable_finset_sup' hT_ne fun z _ ↦ by fun_prop
  have hcomp := hST_indep.comp hφ hψ
  have hright : (ψ ∘ fun ω (z : T) ↦ ζ z.1.1 ω) = fun ω ↦ K.sup' hK fun z ↦ ζ z ω + u z := by
    funext ω
    simp only [Function.comp_apply, ψ]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hT_ne _ fun z _ ↦ ?_
      rcases Finset.mem_map.mp z.2 with ⟨⟨w, hw⟩, _, hweq⟩
      have hval : z.1.1 = w := congrArg Subtype.val hweq.symm
      rw [hval]
      exact Finset.le_sup' (f := fun z ↦ ζ z ω + u z) hw
    · refine Finset.sup'_le hK _ fun w hw ↦ ?_
      have hmemT : emb ⟨w, hw⟩ ∈ T := Finset.mem_map.mpr ⟨⟨w, hw⟩, Finset.mem_attach _ _, rfl⟩
      exact Finset.le_sup' (f := fun z : T ↦ ζ z.1.1 ω + u z.1.1)
        (Finset.mem_attach T ⟨emb ⟨w, hw⟩, hmemT⟩)
  have hleft : (φ ∘ fun ω (z : S) ↦ ζ z.1.1 ω) = fun ω ↦ ζ i ω + u i := rfl
  rw [hleft, hright] at hcomp
  exact hcomp

/-- For a mutually independent family `(ζ z)_z`, a finite index set `J`, and `i ∈ J` with
`J.erase i` nonempty, `ζ i + u i` is independent of the maximum of `ζ z + u z` over `J.erase i`. -/
theorem indepFun_add_sup'_erase_add {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} {J : Finset ι} {i : ι} (hi : i ∈ J) (hJ' : (J.erase i).Nonempty)
    {ζ : ι → Ω → ℝ} (u : ι → ℝ) (hindep : iIndepFun ζ P)
    (hmeas : ∀ z ∈ J, AEMeasurable (ζ z) P) :
    IndepFun (fun ω ↦ ζ i ω + u i)
      (fun ω ↦ (J.erase i).sup' hJ' fun z ↦ ζ z ω + u z) P :=
  indepFun_add_sup'_add_of_notMem hJ' (Finset.notMem_erase i J) u hindep (hmeas i hi)
    fun z hz ↦ hmeas z (Finset.mem_of_mem_erase hz)

end CoordinateMaxIndependence

/-! ### Tie-zero probabilities for independent Gumbel variables -/

section TieZero

/-- Every logistic measure assigns measure zero to every singleton `{x}`. -/
@[simp]
theorem logisticMeasure_singleton (m s x : ℝ) : logisticMeasure m s {x} = 0 := by
  rw [logisticMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous volume _ (measure_singleton x)

/-- Two independent Gumbel random variables with a common positive scale `s` coincide with
probability zero. -/
theorem measure_eq_of_indepFun_gumbel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {m₁ m₂ s : ℝ} (hXY : IndepFun X Y P) (hs : 0 < s)
    (hX : HasLaw X (gumbelMeasure m₁ s) P) (hY : HasLaw Y (gumbelMeasure m₂ s) P) :
    P {ω | X ω = Y ω} = 0 := by
  have hsub := hXY.hasLaw_sub_gumbelMeasure hs hX hY
  have hset : {ω | X ω = Y ω} = (fun ω ↦ X ω - Y ω) ⁻¹' {0} := by
    ext ω
    simp [sub_eq_zero]
  rw [hset, ← Measure.map_apply_of_aemeasurable hsub.aemeasurable (measurableSet_singleton 0),
    hsub.map_eq, logisticMeasure_singleton]

/-- Two independent shifted standard Gumbel variables tie with probability zero. -/
theorem measure_add_eq_add_of_gumbel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (gumbelMeasure 0 1) P) (hY : HasLaw Y (gumbelMeasure 0 1) P)
    (u₁ u₂ : ℝ) :
    P {ω | X ω + u₁ = Y ω + u₂} = 0 := by
  have hXY' : IndepFun (fun ω ↦ X ω + u₁) (fun ω ↦ Y ω + u₂) P :=
    hXY.comp (measurable_id.add_const u₁) (measurable_id.add_const u₂)
  exact measure_eq_of_indepFun_gumbel hXY' one_pos
    (hasLaw_add_const_gumbelMeasure hX u₁) (hasLaw_add_const_gumbelMeasure hY u₂)

/-- A shifted standard Gumbel coordinate `ζ i + u i` ties the maximum over a disjoint nonempty
finite set `K` (`i ∉ K`) of independent shifted standard Gumbel variables with probability zero. -/
theorem measure_add_eq_sup'_add_of_gumbel {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K : Finset ι} (hK : K.Nonempty) {i : ι} (hi : i ∉ K) {ζ : ι → Ω → ℝ} (u : ι → ℝ)
    (hindep : iIndepFun ζ P) (hlaw_i : HasLaw (ζ i) (gumbelMeasure 0 1) P)
    (hlaw_K : ∀ z ∈ K, HasLaw (ζ z) (gumbelMeasure 0 1) P) :
    P {ω | ζ i ω + u i = K.sup' hK fun z ↦ ζ z ω + u z} = 0 := by
  have hind := indepFun_add_sup'_add_of_notMem hK hi u hindep hlaw_i.aemeasurable
    fun z hz ↦ (hlaw_K z hz).aemeasurable
  have hXi := hasLaw_add_const_gumbelMeasure hlaw_i (u i)
  have hM := hasLaw_sup'_add_gumbelMeasure (c := u) hK hindep hlaw_K
  exact measure_eq_of_indepFun_gumbel hind one_pos hXi hM

/-- For `i ∈ J` with `J.erase i` nonempty, `ζ i + u i` ties the maximum over `J.erase i` with
probability zero. -/
theorem measure_add_eq_sup'_erase_add_of_gumbel {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {P : Measure Ω} {J : Finset ι} {i : ι} (hi : i ∈ J) (hJ' : (J.erase i).Nonempty)
    {ζ : ι → Ω → ℝ} (u : ι → ℝ) (hindep : iIndepFun ζ P)
    (hlaw : ∀ z ∈ J, HasLaw (ζ z) (gumbelMeasure 0 1) P) :
    P {ω | ζ i ω + u i = (J.erase i).sup' hJ' fun z ↦ ζ z ω + u z} = 0 :=
  measure_add_eq_sup'_add_of_gumbel hJ' (Finset.notMem_erase i J) u hindep (hlaw i hi)
    fun z hz ↦ hlaw z (Finset.mem_of_mem_erase hz)

end TieZero

/-! ### Gumbel-Max logit choice law -/

section GumbelMaxLogit

private lemma sigmoid_sub_logSumExp_erase {ι : Type*} [DecidableEq ι] {J : Finset ι} {i : ι}
    (hi : i ∈ J) (hJ' : (J.erase i).Nonempty) (u : ι → ℝ) :
    Real.sigmoid (u i - (J.erase i).logSumExp u) = J.softmax u i := by
  rw [Real.sigmoid_def, Finset.softmax_apply]
  have hneg : -(u i - (J.erase i).logSumExp u) = (J.erase i).logSumExp u - u i := by ring
  rw [hneg, Real.exp_sub, (J.erase i).exp_logSumExp hJ' u]
  have hexp_pos : 0 < Real.exp (u i) := Real.exp_pos (u i)
  have hsum : Real.exp (u i) + ∑ z ∈ J.erase i, Real.exp (u z) = ∑ z ∈ J, Real.exp (u z) :=
    Finset.add_sum_erase J (fun z ↦ Real.exp (u z)) hi
  have h1 : 1 + (∑ z ∈ J.erase i, Real.exp (u z)) / Real.exp (u i) =
      (∑ z ∈ J, Real.exp (u z)) / Real.exp (u i) := by
    rw [← hsum, add_div, div_self hexp_pos.ne']
  rw [h1, inv_div]

/-- **Gumbel-Max logit choice law (`ℝ≥0∞` form).** For a finite index set `J`, `i ∈ J`, utilities
`u : ι → ℝ`, and mutually independent standard Gumbel variables `(ζ z)_{z ∈ J}`, the probability
that `i` attains the maximum `J.sup' ⟨i, hi⟩ (fun z ↦ ζ z ω + u z)` equals
`ENNReal.ofReal (J.softmax u i)`. -/
theorem measure_eq_sup'_add_of_gumbel {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Finset ι} {i : ι} (hi : i ∈ J) {ζ : ι → Ω → ℝ} (u : ι → ℝ)
    (hindep : iIndepFun ζ P)
    (hlaw : ∀ z ∈ J, HasLaw (ζ z) (gumbelMeasure 0 1) P) :
    P {ω | ζ i ω + u i = J.sup' ⟨i, hi⟩ fun z ↦ ζ z ω + u z} =
      ENNReal.ofReal (J.softmax u i) := by
  classical
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  by_cases hJ' : (J.erase i).Nonempty
  · have hset : {ω | ζ i ω + u i = J.sup' ⟨i, hi⟩ fun z ↦ ζ z ω + u z} =
        (fun ω ↦ ((J.erase i).sup' hJ' fun z ↦ ζ z ω + u z) - (ζ i ω + u i)) ⁻¹' Iic 0 := by
      ext ω
      simp only [mem_ofPred_eq, mem_preimage, mem_Iic, sub_nonpos]
      constructor
      · intro h
        rw [h]
        exact Finset.sup'_le hJ' _ fun z hz ↦
          Finset.le_sup' (f := fun z ↦ ζ z ω + u z) (Finset.mem_of_mem_erase hz)
      · intro hle
        refine le_antisymm (Finset.le_sup' (f := fun z ↦ ζ z ω + u z) hi) ?_
        refine Finset.sup'_le ⟨i, hi⟩ _ fun z hz ↦ ?_
        by_cases hzi : z = i
        · rw [hzi]
        · exact (Finset.le_sup' (f := fun z ↦ ζ z ω + u z)
            (Finset.mem_erase.mpr ⟨hzi, hz⟩)).trans hle
    have hXi : HasLaw (fun ω ↦ ζ i ω + u i) (gumbelMeasure (u i) 1) P := by
      simpa only [zero_add] using hasLaw_add_const_gumbelMeasure (hlaw i hi) (u i)
    have hM' : HasLaw (fun ω ↦ (J.erase i).sup' hJ' fun z ↦ ζ z ω + u z)
        (gumbelMeasure ((J.erase i).logSumExp u) 1) P := by
      simpa only [Finset.logSumExp_def] using
        hasLaw_sup'_add_gumbelMeasure (c := u) hJ' hindep
          fun z hz ↦ hlaw z (Finset.mem_of_mem_erase hz)
    have hind : IndepFun (fun ω ↦ (J.erase i).sup' hJ' fun z ↦ ζ z ω + u z)
        (fun ω ↦ ζ i ω + u i) P :=
      (indepFun_add_sup'_erase_add hi hJ' u hindep fun z hz ↦ (hlaw z hz).aemeasurable).symm
    have hdiff := hind.hasLaw_sub_gumbelMeasure one_pos hM' hXi
    rw [hset, ← Measure.map_apply_of_aemeasurable hdiff.aemeasurable measurableSet_Iic,
      hdiff.map_eq, logisticMeasure_Iic one_pos]
    have harg : (0 - ((J.erase i).logSumExp u - u i)) / 1 = u i - (J.erase i).logSumExp u := by
      ring
    rw [harg, sigmoid_sub_logSumExp_erase hi hJ' u]
  · have hJ_eq : J = {i} := by
      rw [← Finset.insert_erase hi, Finset.not_nonempty_iff_eq_empty.mp hJ']
      rfl
    have hset : {ω | ζ i ω + u i = J.sup' ⟨i, hi⟩ fun z ↦ ζ z ω + u z} = Set.univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      refine le_antisymm (Finset.le_sup' (f := fun z ↦ ζ z ω + u z) hi) ?_
      refine Finset.sup'_le ⟨i, hi⟩ _ fun z hz ↦ ?_
      rw [hJ_eq, Finset.mem_singleton] at hz
      rw [hz]
    rw [hset, measure_univ, hJ_eq, Finset.softmax_singleton_self, ENNReal.ofReal_one]

/-- **Gumbel-Max logit choice law (`ℝ` form).** For a finite index set `J`, `i ∈ J`, utilities
`u : ι → ℝ`, and mutually independent standard Gumbel variables `(ζ z)_{z ∈ J}`,
`P.real {ω | ζ i ω + u i = J.sup' ⟨i, hi⟩ (fun z ↦ ζ z ω + u z)} = J.softmax u i`. -/
theorem measureReal_eq_sup'_add_of_gumbel {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Finset ι} {i : ι} (hi : i ∈ J) {ζ : ι → Ω → ℝ} (u : ι → ℝ)
    (hindep : iIndepFun ζ P)
    (hlaw : ∀ z ∈ J, HasLaw (ζ z) (gumbelMeasure 0 1) P) :
    P.real {ω | ζ i ω + u i = J.sup' ⟨i, hi⟩ fun z ↦ ζ z ω + u z} = J.softmax u i := by
  rw [measureReal_def, measure_eq_sup'_add_of_gumbel hi u hindep hlaw,
    ENNReal.toReal_ofReal (J.softmax_nonneg u i)]

/-- **Strict Gumbel-Max logit choice law (`ℝ≥0∞` form).** The probability that `ζ i + u i` strictly
exceeds `ζ j + u j` for all `j ∈ J \ {i}` equals `ENNReal.ofReal (J.softmax u i)`. -/
theorem measure_forall_lt_add_of_gumbel {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Finset ι} {i : ι} (hi : i ∈ J) {ζ : ι → Ω → ℝ} (u : ι → ℝ)
    (hindep : iIndepFun ζ P)
    (hlaw : ∀ z ∈ J, HasLaw (ζ z) (gumbelMeasure 0 1) P) :
    P {ω | ∀ j ∈ J, j ≠ i → ζ j ω + u j < ζ i ω + u i} =
      ENNReal.ofReal (J.softmax u i) := by
  classical
  let A : Set Ω := {ω | ∀ j ∈ J, j ≠ i → ζ j ω + u j < ζ i ω + u i}
  let B : Set Ω := {ω | ζ i ω + u i = J.sup' ⟨i, hi⟩ fun z ↦ ζ z ω + u z}
  have hAB : A ⊆ B := fun ω hω ↦ by
    refine le_antisymm (Finset.le_sup' (f := fun z ↦ ζ z ω + u z) hi) ?_
    refine Finset.sup'_le ⟨i, hi⟩ _ fun j hj ↦ ?_
    by_cases hji : j = i
    · rw [hji]
    · exact (hω j hj hji).le
  rw [← measure_eq_sup'_add_of_gumbel hi u hindep hlaw]
  by_cases hJ' : (J.erase i).Nonempty
  · let E : Set Ω := {ω | ζ i ω + u i = (J.erase i).sup' hJ' fun z ↦ ζ z ω + u z}
    have hE0 : P E = 0 := measure_add_eq_sup'_erase_add_of_gumbel hi hJ' u hindep hlaw
    have hBA : B ⊆ A ∪ E := fun ω hω ↦ by
      by_cases hA : ω ∈ A
      · exact Or.inl hA
      · refine Or.inr ?_
        simp only [A, mem_ofPred_eq, not_forall, not_lt] at hA
        rcases hA with ⟨j, hj, hji, hle⟩
        refine le_antisymm ?_ ?_
        · exact hle.trans (Finset.le_sup' (f := fun z ↦ ζ z ω + u z)
            (Finset.mem_erase.mpr ⟨hji, hj⟩))
        · rw [hω]
          exact Finset.sup'_le hJ' _ fun z hz ↦
            Finset.le_sup' (f := fun z ↦ ζ z ω + u z) (Finset.mem_of_mem_erase hz)
    refine le_antisymm (measure_mono hAB) ?_
    calc
      P B ≤ P (A ∪ E) := measure_mono hBA
      _ ≤ P A + P E := measure_union_le A E
      _ = P A := by rw [hE0, add_zero]
  · have hBA : B ⊆ A := fun ω _ j hj hji ↦ by
      exact absurd ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩⟩ hJ'
    exact congrArg P (Subset.antisymm hAB hBA)

/-- **Strict Gumbel-Max logit choice law (`ℝ` form).** The probability that `ζ i + u i` strictly
exceeds `ζ j + u j` for all `j ∈ J \ {i}` equals `J.softmax u i`. -/
theorem measureReal_forall_lt_add_of_gumbel {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Finset ι} {i : ι} (hi : i ∈ J) {ζ : ι → Ω → ℝ} (u : ι → ℝ)
    (hindep : iIndepFun ζ P)
    (hlaw : ∀ z ∈ J, HasLaw (ζ z) (gumbelMeasure 0 1) P) :
    P.real {ω | ∀ j ∈ J, j ≠ i → ζ j ω + u j < ζ i ω + u i} = J.softmax u i := by
  rw [measureReal_def, measure_forall_lt_add_of_gumbel hi u hindep hlaw,
    ENNReal.toReal_ofReal (J.softmax_nonneg u i)]

/-- `[Fintype ι]` specialization of the Gumbel-Max logit choice law over `Finset.univ`. -/
theorem measureReal_eq_sup'_univ_add_of_gumbel {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} (i : ι) {ζ : ι → Ω → ℝ} (u : ι → ℝ) (hindep : iIndepFun ζ P)
    (hlaw : ∀ z, HasLaw (ζ z) (gumbelMeasure 0 1) P) :
    P.real {ω | ζ i ω + u i = Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun z ↦ ζ z ω + u z} =
      Finset.univ.softmax u i :=
  measureReal_eq_sup'_add_of_gumbel (Finset.mem_univ i) u hindep fun z _ ↦ hlaw z

/-- Canonical product-measure specialization of the Gumbel-Max logit choice law on `ι → ℝ` equipped
with `Measure.pi (fun _ : ι ↦ gumbelMeasure 0 1)`. -/
theorem measureReal_pi_eq_sup'_univ_add_of_gumbel {ι : Type*} [Fintype ι] (i : ι) (u : ι → ℝ) :
    (Measure.pi fun _ : ι ↦ gumbelMeasure 0 1).real
        {ε | ε i + u i = Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun z ↦ ε z + u z} =
      Finset.univ.softmax u i :=
  measureReal_eq_sup'_univ_add_of_gumbel i u iIndepFun_eval_pi_gumbel hasLaw_eval_pi_gumbel

end GumbelMaxLogit

/-! ### Gumbel-Min logit choice law, measurability, and indicator expectation -/

section GumbelMinLogit

/-- Measurability of the weak Gumbel-Max argmax event `{ω | ζ i ω + u i = J.sup' ...}`. -/
theorem measurableSet_eq_sup'_add {ι Ω : Type*} [MeasurableSpace Ω] {J : Finset ι} {i : ι}
    (hi : i ∈ J) {ζ : ι → Ω → ℝ} (u : ι → ℝ) (hmeas : ∀ z ∈ J, Measurable (ζ z)) :
    MeasurableSet {ω | ζ i ω + u i = J.sup' ⟨i, hi⟩ fun z ↦ ζ z ω + u z} :=
  measurableSet_eq_fun ((hmeas i hi).add_const (u i))
    (measurable_finset_sup' ⟨i, hi⟩ fun z hz ↦ (hmeas z hz).add_const (u z))

/-- Measurability of the weak Gumbel-Min argmin event `{ω | c i - σ * ζ i ω = J.inf' ...}`. -/
theorem measurableSet_eq_inf'_sub_mul {ι Ω : Type*} [MeasurableSpace Ω] {J : Finset ι} {i : ι}
    (hi : i ∈ J) {ζ : ι → Ω → ℝ} (c : ι → ℝ) (σ : ℝ) (hmeas : ∀ z ∈ J, Measurable (ζ z)) :
    MeasurableSet {ω | c i - σ * ζ i ω = J.inf' ⟨i, hi⟩ fun z ↦ c z - σ * ζ z ω} :=
  measurableSet_eq_fun (measurable_const.sub (measurable_const.mul (hmeas i hi)))
    (measurable_finset_inf' ⟨i, hi⟩ fun z hz ↦
      measurable_const.sub (measurable_const.mul (hmeas z hz)))

/-- Measurability of the weak Gumbel-Min argmin event on the finite product space `ι → ℝ`. -/
theorem measurableSet_pi_eq_inf'_sub_mul {ι : Type*} [Fintype ι] (i : ι) (c : ι → ℝ) (σ : ℝ) :
    MeasurableSet
      {ε : ι → ℝ |
        c i - σ * ε i = Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ fun z ↦ c z - σ * ε z} :=
  measurableSet_eq_inf'_sub_mul (Finset.mem_univ i) c σ fun z _ ↦ measurable_pi_apply z

private lemma eq_inf'_sub_mul_iff_eq_sup'_add {ι : Type*} {J : Finset ι} {i : ι} (hi : i ∈ J)
    {σ : ℝ} (hσ : 0 < σ) (c x : ι → ℝ) :
    (c i - σ * x i = J.inf' ⟨i, hi⟩ fun z ↦ c z - σ * x z) ↔
      (x i + (-(c i / σ)) = J.sup' ⟨i, hi⟩ fun z ↦ x z + (-(c z / σ))) := by
  have hle_iff : ∀ z : ι,
      (c i - σ * x i ≤ c z - σ * x z) ↔ (x z + (-(c z / σ)) ≤ x i + (-(c i / σ))) := by
    intro z
    have hmul : (x z + (-(c z / σ)) ≤ x i + (-(c i / σ))) ↔
        (σ * (x z + (-(c z / σ))) ≤ σ * (x i + (-(c i / σ)))) :=
      (mul_le_mul_iff_right₀ hσ).symm
    have h1 : σ * (x z + (-(c z / σ))) = σ * x z - c z := by
      field_simp [hσ.ne']
      ring
    have h2 : σ * (x i + (-(c i / σ))) = σ * x i - c i := by
      field_simp [hσ.ne']
      ring
    rw [hmul, h1, h2]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    refine le_antisymm (Finset.le_sup' (f := fun z ↦ x z + (-(c z / σ))) hi) ?_
    refine Finset.sup'_le ⟨i, hi⟩ _ fun z hz ↦ (hle_iff z).mp ?_
    rw [h]
    exact Finset.inf'_le (f := fun z ↦ c z - σ * x z) hz
  · intro h
    refine le_antisymm ?_ (Finset.inf'_le (f := fun z ↦ c z - σ * x z) hi)
    refine Finset.le_inf' ⟨i, hi⟩ _ fun z hz ↦ (hle_iff z).mpr ?_
    rw [h]
    exact Finset.le_sup' (f := fun z ↦ x z + (-(c z / σ))) hz

private lemma lt_sub_mul_iff_lt_add {σ : ℝ} (hσ : 0 < σ) (ci cj xi xj : ℝ) :
    (ci - σ * xi < cj - σ * xj) ↔ (xj + (-(cj / σ)) < xi + (-(ci / σ))) := by
  have hmul : (xj + (-(cj / σ)) < xi + (-(ci / σ))) ↔
      (σ * (xj + (-(cj / σ))) < σ * (xi + (-(ci / σ)))) :=
    (mul_lt_mul_iff_right₀ hσ).symm
  have h1 : σ * (xj + (-(cj / σ))) = σ * xj - cj := by
    field_simp [hσ.ne']
    ring
  have h2 : σ * (xi + (-(ci / σ))) = σ * xi - ci := by
    field_simp [hσ.ne']
    ring
  rw [hmul, h1, h2]
  constructor <;> intro h <;> linarith

/-- **Gumbel-Min logit choice law (`ℝ≥0∞` form).** For a finite index set `J`, `i ∈ J`, positive
noise scale `σ > 0`, deterministic costs `c : ι → ℝ`, and mutually independent standard Gumbel
variables `(ζ z)_{z ∈ J}`, the probability that `c i - σ * ζ i` attains the minimum over `J`
equals `ENNReal.ofReal (J.softmax (fun z ↦ -(c z / σ)) i)`. -/
theorem measure_eq_inf'_sub_mul_of_gumbel {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Finset ι} {i : ι} (hi : i ∈ J) {σ : ℝ} (hσ : 0 < σ) (c : ι → ℝ) {ζ : ι → Ω → ℝ}
    (hindep : iIndepFun ζ P)
    (hlaw : ∀ z ∈ J, HasLaw (ζ z) (gumbelMeasure 0 1) P) :
    P {ω | c i - σ * ζ i ω = J.inf' ⟨i, hi⟩ fun z ↦ c z - σ * ζ z ω} =
      ENNReal.ofReal (J.softmax (fun z ↦ -(c z / σ)) i) := by
  have hset : {ω | c i - σ * ζ i ω = J.inf' ⟨i, hi⟩ fun z ↦ c z - σ * ζ z ω} =
      {ω | ζ i ω + (-(c i / σ)) = J.sup' ⟨i, hi⟩ fun z ↦ ζ z ω + (-(c z / σ))} := by
    ext ω
    exact eq_inf'_sub_mul_iff_eq_sup'_add hi hσ c (fun z ↦ ζ z ω)
  rw [hset]
  exact measure_eq_sup'_add_of_gumbel hi (fun z ↦ -(c z / σ)) hindep hlaw

/-- **Gumbel-Min logit choice law (`ℝ` form).** For a finite index set `J`, `i ∈ J`, positive noise
scale `σ > 0`, costs `c : ι → ℝ`, and mutually independent standard Gumbel variables
`(ζ z)_{z ∈ J}`,
`P.real {ω | c i - σ * ζ i ω = J.inf' ⟨i, hi⟩ (fun z ↦ c z - σ * ζ z ω)} =
  J.softmax (fun z ↦ -(c z / σ)) i`. -/
theorem measureReal_eq_inf'_sub_mul_of_gumbel {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Finset ι} {i : ι} (hi : i ∈ J) {σ : ℝ} (hσ : 0 < σ) (c : ι → ℝ) {ζ : ι → Ω → ℝ}
    (hindep : iIndepFun ζ P)
    (hlaw : ∀ z ∈ J, HasLaw (ζ z) (gumbelMeasure 0 1) P) :
    P.real {ω | c i - σ * ζ i ω = J.inf' ⟨i, hi⟩ fun z ↦ c z - σ * ζ z ω} =
      J.softmax (fun z ↦ -(c z / σ)) i := by
  rw [measureReal_def, measure_eq_inf'_sub_mul_of_gumbel hi hσ c hindep hlaw,
    ENNReal.toReal_ofReal (J.softmax_nonneg _ i)]

/-- Expanded exponential-ratio form of the Gumbel-Min logit choice law. -/
theorem measureReal_eq_inf'_sub_mul_of_gumbel_eq_div {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {J : Finset ι} {i : ι} (hi : i ∈ J) {σ : ℝ} (hσ : 0 < σ) (c : ι → ℝ)
    {ζ : ι → Ω → ℝ} (hindep : iIndepFun ζ P)
    (hlaw : ∀ z ∈ J, HasLaw (ζ z) (gumbelMeasure 0 1) P) :
    P.real {ω | c i - σ * ζ i ω = J.inf' ⟨i, hi⟩ fun z ↦ c z - σ * ζ z ω} =
      Real.exp (-(c i / σ)) / ∑ z ∈ J, Real.exp (-(c z / σ)) := by
  rw [measureReal_eq_inf'_sub_mul_of_gumbel hi hσ c hindep hlaw, Finset.softmax_apply]

/-- **Strict Gumbel-Min logit choice law (`ℝ≥0∞` form).** The probability that `c i - σ * ζ i` is
strictly smaller than `c j - σ * ζ j` for all `j ∈ J \ {i}` equals
`ENNReal.ofReal (J.softmax (fun z ↦ -(c z / σ)) i)`. -/
theorem measure_forall_lt_sub_mul_of_gumbel {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Finset ι} {i : ι} (hi : i ∈ J) {σ : ℝ} (hσ : 0 < σ) (c : ι → ℝ) {ζ : ι → Ω → ℝ}
    (hindep : iIndepFun ζ P)
    (hlaw : ∀ z ∈ J, HasLaw (ζ z) (gumbelMeasure 0 1) P) :
    P {ω | ∀ j ∈ J, j ≠ i → c i - σ * ζ i ω < c j - σ * ζ j ω} =
      ENNReal.ofReal (J.softmax (fun z ↦ -(c z / σ)) i) := by
  have hset : {ω | ∀ j ∈ J, j ≠ i → c i - σ * ζ i ω < c j - σ * ζ j ω} =
      {ω | ∀ j ∈ J, j ≠ i → ζ j ω + (-(c j / σ)) < ζ i ω + (-(c i / σ))} := by
    ext ω
    simp only [mem_ofPred_eq]
    exact forall₂_congr fun j _ ↦ imp_congr_right fun _ ↦
      lt_sub_mul_iff_lt_add hσ (c i) (c j) (ζ i ω) (ζ j ω)
  rw [hset]
  exact measure_forall_lt_add_of_gumbel hi (fun z ↦ -(c z / σ)) hindep hlaw

/-- **Strict Gumbel-Min logit choice law (`ℝ` form).** The probability that `c i - σ * ζ i` is
strictly smaller than `c j - σ * ζ j` for all `j ∈ J \ {i}` equals
`J.softmax (fun z ↦ -(c z / σ)) i`. -/
theorem measureReal_forall_lt_sub_mul_of_gumbel {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Finset ι} {i : ι} (hi : i ∈ J) {σ : ℝ} (hσ : 0 < σ) (c : ι → ℝ) {ζ : ι → Ω → ℝ}
    (hindep : iIndepFun ζ P)
    (hlaw : ∀ z ∈ J, HasLaw (ζ z) (gumbelMeasure 0 1) P) :
    P.real {ω | ∀ j ∈ J, j ≠ i → c i - σ * ζ i ω < c j - σ * ζ j ω} =
      J.softmax (fun z ↦ -(c z / σ)) i := by
  rw [measureReal_def, measure_forall_lt_sub_mul_of_gumbel hi hσ c hindep hlaw,
    ENNReal.toReal_ofReal (J.softmax_nonneg _ i)]

/-- Canonical product-measure specialization of the Gumbel-Min logit choice law on `ι → ℝ` equipped
with `Measure.pi (fun _ : ι ↦ gumbelMeasure 0 1)`. -/
theorem measureReal_pi_eq_inf'_sub_mul_of_gumbel {ι : Type*} [Fintype ι] (i : ι) {σ : ℝ}
    (hσ : 0 < σ) (c : ι → ℝ) :
    (Measure.pi fun _ : ι ↦ gumbelMeasure 0 1).real
        {ε | c i - σ * ε i = Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ fun z ↦ c z - σ * ε z} =
      Finset.univ.softmax (fun z ↦ -(c z / σ)) i :=
  measureReal_eq_inf'_sub_mul_of_gumbel (Finset.mem_univ i) hσ c iIndepFun_eval_pi_gumbel
    fun z _ ↦ hasLaw_eval_pi_gumbel z

/-- Indicator expectation identity for the Gumbel-Min logit choice event on a general probability
space. -/
theorem integral_indicator_one_eq_inf'_sub_mul_of_gumbel {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {J : Finset ι} {i : ι} (hi : i ∈ J) {σ : ℝ} (hσ : 0 < σ) (c : ι → ℝ)
    {ζ : ι → Ω → ℝ} (hindep : iIndepFun ζ P)
    (hlaw : ∀ z ∈ J, HasLaw (ζ z) (gumbelMeasure 0 1) P)
    (hmeas : ∀ z ∈ J, Measurable (ζ z)) :
    ∫ ω, ({ω | c i - σ * ζ i ω = J.inf' ⟨i, hi⟩ fun z ↦ c z - σ * ζ z ω}.indicator
        (fun _ ↦ (1 : ℝ)) ω) ∂P =
      J.softmax (fun z ↦ -(c z / σ)) i := by
  rw [MeasureTheory.integral_indicator_const (1 : ℝ) (measurableSet_eq_inf'_sub_mul hi c σ hmeas),
    smul_eq_mul, mul_one]
  exact measureReal_eq_inf'_sub_mul_of_gumbel hi hσ c hindep hlaw

/-- Indicator expectation identity for the Gumbel-Min logit choice event on the canonical product
space `ι → ℝ` with `Measure.pi (fun _ : ι ↦ gumbelMeasure 0 1)`. -/
theorem integral_pi_indicator_one_eq_inf'_sub_mul_of_gumbel {ι : Type*} [Fintype ι] (i : ι)
    {σ : ℝ} (hσ : 0 < σ) (c : ι → ℝ) :
    ∫ ε, ({ε : ι → ℝ |
        c i - σ * ε i = Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ fun z ↦ c z - σ * ε z}.indicator
        (fun _ ↦ (1 : ℝ)) ε) ∂(Measure.pi fun _ : ι ↦ gumbelMeasure 0 1) =
      Finset.univ.softmax (fun z ↦ -(c z / σ)) i := by
  rw [MeasureTheory.integral_indicator_const (1 : ℝ) (measurableSet_pi_eq_inf'_sub_mul i c σ),
    smul_eq_mul, mul_one]
  exact measureReal_pi_eq_inf'_sub_mul_of_gumbel i hσ c

end GumbelMinLogit

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness: on `Fin 2` with equal zero utilities, each coordinate attains the
Gumbel-Max maximum with probability `1 / 2`. -/
theorem measureReal_pi_fin2_eq_sup'_zero (i : Fin 2) :
    (Measure.pi fun _ : Fin 2 ↦ gumbelMeasure 0 1).real
      {ε | ε i = Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun z ↦ ε z} = 1 / 2 := by
  have h := measureReal_pi_eq_sup'_univ_add_of_gumbel i (fun _ : Fin 2 ↦ (0 : ℝ))
  simp only [add_zero] at h
  rw [h, Finset.softmax_const Finset.univ_nonempty 0 i]
  norm_num

/-- Sharpness witness: on `Fin 2` with distinct utilities `u 0 = 0` and `u 1 = Real.log 2`,
alternative `0` is chosen with exact probability `1 / 3`. -/
theorem measureReal_pi_fin2_eq_sup'_zero_log_two_zero :
    (Measure.pi fun _ : Fin 2 ↦ gumbelMeasure 0 1).real
      {ε | ε 0 + (![0, Real.log 2] : Fin 2 → ℝ) 0 =
        Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ fun z ↦ ε z + (![0, Real.log 2] : Fin 2 → ℝ) z} =
      1 / 3 := by
  rw [measureReal_pi_eq_sup'_univ_add_of_gumbel 0 (![0, Real.log 2] : Fin 2 → ℝ),
    Finset.softmax_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Sharpness witness: on `Fin 2` with distinct utilities `u 0 = 0` and `u 1 = Real.log 2`,
alternative `1` is chosen with exact probability `2 / 3`. -/
theorem measureReal_pi_fin2_eq_sup'_zero_log_two_one :
    (Measure.pi fun _ : Fin 2 ↦ gumbelMeasure 0 1).real
      {ε | ε 1 + (![0, Real.log 2] : Fin 2 → ℝ) 1 =
        Finset.univ.sup' ⟨1, Finset.mem_univ 1⟩ fun z ↦ ε z + (![0, Real.log 2] : Fin 2 → ℝ) z} =
      2 / 3 := by
  rw [measureReal_pi_eq_sup'_univ_add_of_gumbel 1 (![0, Real.log 2] : Fin 2 → ℝ),
    Finset.softmax_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Separation witness: on `Fin 2` with utilities `0 < Real.log 2`, alternative `0` has strictly
smaller Gumbel-Max choice probability than alternative `1`. -/
theorem measureReal_pi_fin2_eq_sup'_zero_log_two_lt :
    (Measure.pi fun _ : Fin 2 ↦ gumbelMeasure 0 1).real
      {ε | ε 0 + (![0, Real.log 2] : Fin 2 → ℝ) 0 =
        Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ fun z ↦
          ε z + (![0, Real.log 2] : Fin 2 → ℝ) z} <
    (Measure.pi fun _ : Fin 2 ↦ gumbelMeasure 0 1).real
      {ε | ε 1 + (![0, Real.log 2] : Fin 2 → ℝ) 1 =
        Finset.univ.sup' ⟨1, Finset.mem_univ 1⟩ fun z ↦
          ε z + (![0, Real.log 2] : Fin 2 → ℝ) z} := by
  rw [measureReal_pi_fin2_eq_sup'_zero_log_two_zero,
    measureReal_pi_fin2_eq_sup'_zero_log_two_one]
  norm_num

/-- Gumbel-Min sign-convention witness: on `Fin 2` at unit scale `σ = 1` with costs `c 0 = 0` and
`c 1 = Real.log 2`, the lower-cost alternative `0` minimizes `c z - 1 * ε z` with probability
`2 / 3`. -/
theorem measureReal_pi_fin2_eq_inf'_zero_log_two_zero :
    (Measure.pi fun _ : Fin 2 ↦ gumbelMeasure 0 1).real
      {ε | (![0, Real.log 2] : Fin 2 → ℝ) 0 - 1 * ε 0 =
        Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ fun z ↦
          (![0, Real.log 2] : Fin 2 → ℝ) z - 1 * ε z} = 2 / 3 := by
  rw [measureReal_pi_eq_inf'_sub_mul_of_gumbel 0 one_pos (![0, Real.log 2] : Fin 2 → ℝ),
    Finset.softmax_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero, div_one, Real.exp_zero,
    Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Gumbel-Min sign-convention witness: on `Fin 2` at unit scale `σ = 1` with costs `c 0 = 0` and
`c 1 = Real.log 2`, the higher-cost alternative `1` minimizes `c z - 1 * ε z` with probability
`1 / 3`. -/
theorem measureReal_pi_fin2_eq_inf'_zero_log_two_one :
    (Measure.pi fun _ : Fin 2 ↦ gumbelMeasure 0 1).real
      {ε | (![0, Real.log 2] : Fin 2 → ℝ) 1 - 1 * ε 1 =
        Finset.univ.inf' ⟨1, Finset.mem_univ 1⟩ fun z ↦
          (![0, Real.log 2] : Fin 2 → ℝ) z - 1 * ε z} = 1 / 3 := by
  rw [measureReal_pi_eq_inf'_sub_mul_of_gumbel 1 one_pos (![0, Real.log 2] : Fin 2 → ℝ),
    Finset.softmax_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero, div_one, Real.exp_zero,
    Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

end Witnesses

end ProbabilityTheory
