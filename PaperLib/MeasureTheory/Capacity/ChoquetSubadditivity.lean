module

public import PaperLib.MeasureTheory.Capacity.ChoquetIntegrability

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dyadic Step Approximation and Choquet Subadditivity

This module develops dyadic step representations and upper/lower dyadic approximations for the
extended Choquet integral, together with Choquet's subadditivity theorem for submodular normalized
capacities in extended-nonnegative (`ℝ≥0∞`) and real-valued (`ℝ`) forms and the uniform modulus
difference bound `|(C)∫_A f dμ - (C)∫_A g dμ| ≤ (C)∫_A |f - g| dμ`, all proved in Lean with standard
Lean axioms.

## Main declarations

* `MeasureTheory.choquetIntegralE_dyadicStep_eq_sum`: exact finite tail-sum formula for
  `choquetIntegralE` on bounded `ℕ`-valued measurable step functions.
* `MeasureTheory.choquetIntegralE_add_const_le`: nonnegative constant-shift upper bound for
  `choquetIntegralE`.
* `MeasureTheory.choquetIntegralE_add_le`: Choquet subadditivity for extended nonnegative
  measurable functions under a submodular normalized capacity.
* `MeasureTheory.choquetSetIntegral_add_le_of_nonneg`,
  `MeasureTheory.choquetSetIntegral_add_le_of_bddBelow`,
  `MeasureTheory.choquetSetIntegral_add_le_of_integrable`,
  `MeasureTheory.choquetSetIntegral_add_le_of_abs`: Choquet subadditivity for nonnegative,
  bounded-below, integrable-sum, and absolute-integrable real-valued functions.
* `MeasureTheory.choquetIntegrable_of_abs`: Choquet integrability of `f` from `|f|` under a
  subadditive capacity.
* `MeasureTheory.abs_choquetSetIntegral_sub_le_of_integrable`: uniform Choquet integral difference
  bound.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

open ProbabilityTheory

section DyadicApproximation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Tail-sum formula for `choquetIntegralE` on bounded `ℕ`-valued measurable step functions:
`(C)∫_A h dμ = ∑ k ∈ range M, ENNReal.ofReal (μ ({k + 1 ≤ h} ∩ A))`. -/
theorem choquetIntegralE_dyadicStep_eq_sum {μ : Set Ω → ℝ} (hμ : IsCapacity μ)
    {A : Set Ω} (_hA : MeasurableSet A) {h : Ω → ℕ} (_hh : Measurable h) (M : ℕ)
    (hM : ∀ ω ∈ A, h ω ≤ M) :
    choquetIntegralE μ A (fun ω ↦ (h ω : ℝ≥0∞)) =
      ∑ k ∈ Finset.range M, ENNReal.ofReal (μ ({ω | k + 1 ≤ h ω} ∩ A)) := by
  have hunion : Set.Ioi (0 : ℝ) = (⋃ k ∈ Finset.range M, Set.Ioc (k : ℝ) (k + 1 : ℝ)) ∪
      Set.Ioi (M : ℝ) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_iUnion, Finset.mem_range, Set.mem_Ioc]
    constructor
    · intro ht
      by_cases htM : (M : ℝ) < t
      · exact Or.inr htM
      · have hle : t ≤ M := not_lt.mp htM
        let k : ℕ := Nat.ceil t - 1
        have hk_lt : k < M := by
          have hc : Nat.ceil t ≤ M := Nat.ceil_le.mpr hle
          have hc_pos : 0 < Nat.ceil t := Nat.ceil_pos.mpr ht
          omega
        refine Or.inl ⟨k, hk_lt, ?_, ?_⟩
        · have hc_pos : 1 ≤ Nat.ceil t := Nat.succ_le_of_lt (Nat.ceil_pos.mpr ht)
          have hk_lt_ceil : k < Nat.ceil t := by omega
          have hlt := Nat.lt_ceil.mp hk_lt_ceil
          dsimp only [k] at hlt ⊢
          exact hlt
        · have hk1 : k + 1 = Nat.ceil t := by
            have hc_pos : 1 ≤ Nat.ceil t := Nat.succ_le_of_lt (Nat.ceil_pos.mpr ht)
            omega
          rw [← Nat.cast_add_one, hk1]
          exact Nat.le_ceil t
    · rintro (⟨k, _, h1, _⟩ | hM')
      · exact lt_of_le_of_lt (Nat.cast_nonneg k) h1
      · exact lt_of_le_of_lt (Nat.cast_nonneg M) hM'
  have hpiece : ∀ k ∈ Finset.range M,
      ∫⁻ t in Set.Ioc (k : ℝ) (k + 1 : ℝ),
        ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < (h ω : ℝ≥0∞)} ∩ A)) =
        ENNReal.ofReal (μ ({ω | k + 1 ≤ h ω} ∩ A)) := fun k _ ↦ by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hcongr : Set.EqOn
        (fun t ↦ ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < (h ω : ℝ≥0∞)} ∩ A)))
        (fun _ ↦ ENNReal.ofReal (μ ({ω | k + 1 ≤ h ω} ∩ A))) (Set.Ioo (k : ℝ) (k + 1 : ℝ)) := by
      intro t ht
      have hset : {ω | ENNReal.ofReal t < (h ω : ℝ≥0∞)} ∩ A = {ω | k + 1 ≤ h ω} ∩ A := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        apply and_congr_left; intro _
        have ht0 : 0 ≤ t := (Nat.cast_nonneg k).trans ht.1.le
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0]
        constructor
        · intro hlt
          by_contra hnot
          have hle : h ω ≤ k := Nat.lt_succ_iff.mp (not_le.mp hnot)
          exact hlt.not_ge ((Nat.cast_le (α := ℝ)).mpr hle |>.trans ht.1.le)
        · intro hle
          have hle' : (k : ℝ) + 1 ≤ h ω := by exact_mod_cast hle
          exact ht.2.trans_le hle'
      dsimp only; rw [hset]
    rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, setLIntegral_const,
      Real.volume_Ioo, show (k : ℝ) + 1 - k = 1 by ring, ENNReal.ofReal_one, mul_one]
  have htail : ∫⁻ t in Set.Ioi (M : ℝ),
      ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < (h ω : ℝ≥0∞)} ∩ A)) = 0 := by
    have hcongr : Set.EqOn
        (fun t ↦ ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < (h ω : ℝ≥0∞)} ∩ A)))
        (fun _ ↦ 0) (Set.Ioi (M : ℝ)) := fun t ht ↦ by
      have hs : {ω | ENNReal.ofReal t < (h ω : ℝ≥0∞)} ∩ A = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hlt ha
        have ht0 : 0 ≤ t := (Nat.cast_nonneg M).trans ht.le
        rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht0] at hlt
        exact ht.not_ge (hlt.le.trans (Nat.cast_le.mpr (hM ω ha)))
      dsimp only; rw [hs, hμ.map_empty, ENNReal.ofReal_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_zero]
  have hdisj_union : Disjoint (⋃ k ∈ Finset.range M, Set.Ioc (k : ℝ) (k + 1 : ℝ))
      (Set.Ioi (M : ℝ)) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_Ioc] at ht1
    rcases ht1 with ⟨k, hk, _, hle⟩
    have hM' : t ≤ M := hle.trans (by exact_mod_cast hk)
    exact ht2.not_ge hM'
  have hm_union : MeasurableSet (Set.Ioi (M : ℝ)) := measurableSet_Ioi
  have hpw_disj : Set.PairwiseDisjoint (Finset.range M : Set ℕ)
      (fun k : ℕ ↦ Set.Ioc (k : ℝ) (k + 1 : ℝ)) := by
    intro a _ b _ hab
    rw [Function.onFun, Set.disjoint_left]
    intro t ha hb
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hlt
      exact ha.2.not_gt (this.trans_lt hb.1)
    · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast hlt
      exact hb.2.not_gt (this.trans_lt ha.1)
  rw [choquetIntegralE_def, hunion, lintegral_union hm_union hdisj_union, htail, add_zero,
    lintegral_biUnion_finset hpw_disj (fun _ _ ↦ measurableSet_Ioc)]
  exact Finset.sum_congr rfl hpiece

/-- Dyadic grid index `⌊x · 2^m⌋`, truncated at `2^(2m)`. -/
noncomputable def dyadicFloor (m : ℕ) (x : ℝ≥0∞) : ℕ :=
  if x = ⊤ then 2 ^ (2 * m) else min (Nat.floor (x.toReal * 2 ^ m)) (2 ^ (2 * m))

/-- Measurability of `dyadicFloor m`. -/
theorem measurable_dyadicFloor (m : ℕ) : Measurable (dyadicFloor m) := by
  have hm1 : Measurable (fun x : ℝ≥0∞ ↦ Nat.floor (x.toReal * 2 ^ m)) :=
    Nat.measurable_floor.comp (ENNReal.measurable_toReal.mul_const _)
  have hm2 : Measurable (fun x : ℝ≥0∞ ↦ min (Nat.floor (x.toReal * 2 ^ m)) (2 ^ (2 * m))) :=
    hm1.min measurable_const
  exact Measurable.ite (measurableSet_singleton ⊤) measurable_const hm2

/-- Monotonicity of `dyadicFloor m`. -/
theorem monotone_dyadicFloor (m : ℕ) : Monotone (dyadicFloor m) := by
  intro x y hxy
  unfold dyadicFloor
  by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤
  · simp [hx, hy]
  · exact absurd (hx ▸ hxy : ⊤ ≤ y) (not_le_of_gt (lt_top_iff_ne_top.mpr hy))
  · simp [hx, hy]
  · simp only [hx, hy, ↓reduceIte]
    refine min_le_min ?_ le_rfl
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hy hxy) (by positivity))

/-- Upper bound `dyadicFloor m x ≤ 2 ^ (2 * m)`. -/
theorem dyadicFloor_le (m : ℕ) (x : ℝ≥0∞) : dyadicFloor m x ≤ 2 ^ (2 * m) := by
  unfold dyadicFloor
  split_ifs
  · exact le_rfl
  · exact min_le_right _ _

/-- Lower dyadic approximation `(dyadicFloor m x : ℝ≥0∞) * (2⁻¹)^m ≤ x`. -/
theorem dyadicApprox_le (m : ℕ) (x : ℝ≥0∞) :
    ((dyadicFloor m x : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ m) ≤ x := by
  unfold dyadicFloor
  split_ifs with hx
  · subst hx; exact le_top
  · have hfl :
        ((min (Nat.floor (x.toReal * 2 ^ m)) (2 ^ (2 * m)) : ℕ) : ℝ) ≤ x.toReal * 2 ^ m :=
      (Nat.cast_le.mpr (min_le_left _ _)).trans
        (Nat.floor_le (by positivity : (0 : ℝ) ≤ x.toReal * 2 ^ m))
    have hreal :
        ((min (Nat.floor (x.toReal * 2 ^ m)) (2 ^ (2 * m)) : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ m ≤
          x.toReal := by
      have h1 := mul_le_mul_of_nonneg_right hfl (by positivity : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ m)
      rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ (two_ne_zero (α := ℝ)), one_pow, mul_one] at h1
    have hcast : ((min (Nat.floor (x.toReal * 2 ^ m)) (2 ^ (2 * m)) : ℕ) : ℝ≥0∞) *
        ((2 : ℝ≥0∞)⁻¹) ^ m =
        ENNReal.ofReal (((min (Nat.floor (x.toReal * 2 ^ m)) (2 ^ (2 * m)) : ℕ) : ℝ) *
          (2⁻¹ : ℝ) ^ m) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat]
    rw [hcast]
    have hle' : ENNReal.ofReal (((min (Nat.floor (x.toReal * 2 ^ m)) (2 ^ (2 * m)) : ℕ) : ℝ) *
        (2⁻¹ : ℝ) ^ m) ≤ ENNReal.ofReal x.toReal := ENNReal.ofReal_le_ofReal hreal
    simpa [ENNReal.ofReal_toReal hx] using hle'

/-- Upper dyadic approximation `x ≤ (dyadicFloor m x : ℝ≥0∞) * (2⁻¹)^m + (2⁻¹)^m` when
`x ≤ 2^m`. -/
theorem le_dyadicApprox_add (m : ℕ) {x : ℝ≥0∞} (hx : x ≤ (2 : ℝ≥0∞) ^ m) :
    x ≤ ((dyadicFloor m x : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ m) + ((2 : ℝ≥0∞)⁻¹) ^ m := by
  have hx_top : x ≠ ⊤ := (lt_of_le_of_lt hx (ENNReal.pow_lt_top (by simp))).ne
  have hx_real : x.toReal ≤ 2 ^ m := by
    have h := ENNReal.toReal_mono (ENNReal.pow_lt_top (by simp : (2 : ℝ≥0∞) < ⊤)).ne hx
    simpa [ENNReal.toReal_pow] using h
  have hfl_le : Nat.floor (x.toReal * 2 ^ m) ≤ 2 ^ (2 * m) := by
    refine Nat.floor_le_of_le ?_
    have hmul : x.toReal * 2 ^ m ≤ (2 : ℝ) ^ m * 2 ^ m :=
      mul_le_mul_of_nonneg_right hx_real (by positivity)
    rw [← pow_add, ← two_mul] at hmul
    exact_mod_cast hmul
  have hfl_eq : dyadicFloor m x = Nat.floor (x.toReal * 2 ^ m) := by
    simp [dyadicFloor, hx_top, min_eq_left hfl_le]
  rw [hfl_eq]
  have hlt : x.toReal * 2 ^ m < (Nat.floor (x.toReal * 2 ^ m) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hreal : x.toReal ≤ ((Nat.floor (x.toReal * 2 ^ m) : ℝ) + 1) * (2⁻¹ : ℝ) ^ m := by
    have h1 := mul_le_mul_of_nonneg_right hlt.le (by positivity : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ m)
    rwa [mul_assoc, ← mul_pow, mul_inv_cancel₀ (two_ne_zero (α := ℝ)), one_pow, mul_one] at h1
  have hcast : ((Nat.floor (x.toReal * 2 ^ m) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ m) +
      ((2 : ℝ≥0∞)⁻¹) ^ m =
      ENNReal.ofReal (((Nat.floor (x.toReal * 2 ^ m) : ℝ) + 1) * (2⁻¹ : ℝ) ^ m) := by
    rw [← add_one_mul ((Nat.floor (x.toReal * 2 ^ m) : ℝ≥0∞)) _,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg _)
      zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat]
  rw [hcast]
  have hle' : ENNReal.ofReal x.toReal ≤
      ENNReal.ofReal (((Nat.floor (x.toReal * 2 ^ m) : ℝ) + 1) * (2⁻¹ : ℝ) ^ m) :=
    ENNReal.ofReal_le_ofReal hreal
  simpa [ENNReal.ofReal_toReal hx_top] using hle'

/-- Nonnegative constant-shift upper bound for `choquetIntegralE`. -/
theorem choquetIntegralE_add_const_le {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f : Ω → ℝ≥0∞} (hf : Measurable f) {c : ℝ} (hc : 0 ≤ c) :
    choquetIntegralE μ A (fun ω ↦ f ω + ENNReal.ofReal c) ≤
      choquetIntegralE μ A f + ENNReal.ofReal c * ENNReal.ofReal (μ A) := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 c ∪ Set.Ioi c := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun ht ↦ (le_or_gt t c).imp (fun htc ↦ ⟨ht, htc⟩) id,
      fun ht ↦ ht.elim (fun h ↦ h.1) fun h ↦ hc.trans_lt h⟩
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) c) (Set.Ioi c) := Set.Ioc_disjoint_Ioi_same
  rw [choquetIntegralE_def, hunion, lintegral_union measurableSet_Ioi hdisj, add_comm]
  refine add_le_add ?_ ?_
  · let e : ℝ ≃ᵐ ℝ := (Homeomorph.addRight c).toMeasurableEquiv
    have he_mp : MeasurePreserving e volume volume := measurePreserving_add_right volume c
    have he_apply : ∀ t : ℝ, e t = t + c := fun _ ↦ rfl
    have he_pre : e ⁻¹' Set.Ioi c = Set.Ioi 0 := by ext t; simp [e]
    have hset : ∀ t ∈ Set.Ioi (0 : ℝ),
        {ω | ENNReal.ofReal (e t) < f ω + ENNReal.ofReal c} ∩ A =
          {ω | ENNReal.ofReal t < f ω} ∩ A := fun t ht ↦ by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; apply and_congr_left; intro _
      rw [he_apply, ENNReal.ofReal_add ht.le hc]
      exact ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top
    have heq : ∫⁻ t in Set.Ioi c,
          ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < f ω + ENNReal.ofReal c} ∩ A)) =
        choquetIntegralE μ A f := by
      calc ∫⁻ t in Set.Ioi c,
            ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < f ω + ENNReal.ofReal c} ∩ A))
          = ∫⁻ t in e ⁻¹' Set.Ioi c,
              ENNReal.ofReal (μ ({ω | ENNReal.ofReal (e t) < f ω + ENNReal.ofReal c} ∩ A)) := by
            exact (he_mp.setLIntegral_comp_preimage_emb e.measurableEmbedding
              (fun s ↦ ENNReal.ofReal (μ ({ω | ENNReal.ofReal s < f ω + ENNReal.ofReal c} ∩ A)))
              (Set.Ioi c)).symm
        _ = ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < f ω} ∩ A)) := by
            rw [he_pre]
            exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hset t ht]
        _ = choquetIntegralE μ A f := (choquetIntegralE_def μ A f).symm
    exact heq.le
  · calc ∫⁻ t in Set.Ioc (0 : ℝ) c,
          ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < f ω + ENNReal.ofReal c} ∩ A))
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) c, ENNReal.ofReal (μ A) := by
          refine setLIntegral_mono' measurableSet_Ioc fun t _ ↦ ENNReal.ofReal_le_ofReal ?_
          have hm : MeasurableSet ({ω | ENNReal.ofReal t < f ω + ENNReal.ofReal c} ∩ A) :=
            ((hf.add_const _ measurableSet_Ioi)).inter hA
          exact hμ.mono hm hA Set.inter_subset_right
      _ = ENNReal.ofReal c * ENNReal.ofReal (μ A) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]

end DyadicApproximation

section ChoquetSubadditivity

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma sum_range_tail_add_indicator {μ : Set Ω → ℝ}
    (hμ : ProbabilityTheory.IsSubmodularCapacity μ)
    {A E : Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E) {h : Ω → ℕ}
    (hh : Measurable h) (M : ℕ) (hM : ∀ ω ∈ A, h ω ≤ M) :
    ∑ k ∈ Finset.range (M + 1), μ ({ω | k + 1 ≤ h ω + E.indicator 1 ω} ∩ A) ≤
      ∑ k ∈ Finset.range M, μ ({ω | k + 1 ≤ h ω} ∩ A) + μ (E ∩ A) := by
  let B : ℕ → Set Ω := fun k ↦ {ω | k + 1 ≤ h ω} ∩ A
  let C : ℕ → Set Ω := fun k ↦ {ω | k ≤ h ω} ∩ (E ∩ A)
  have hBm : ∀ k, MeasurableSet (B k) := fun k ↦ (hh measurableSet_Ici).inter hA
  have hCm : ∀ k, MeasurableSet (C k) := fun k ↦ (hh measurableSet_Ici).inter (hE.inter hA)
  have hsub : ∀ k, μ ({ω | k + 1 ≤ h ω + E.indicator 1 ω} ∩ A) ≤
      μ (B k) + (μ (C k) - μ (C (k + 1))) := fun k ↦ by
    have hunion : {ω | k + 1 ≤ h ω + E.indicator 1 ω} ∩ A = B k ∪ C k := by
      ext ω
      by_cases hωE : ω ∈ E
      · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, B, C,
          Set.indicator_of_mem hωE, Pi.one_apply]
        refine ⟨fun ⟨hle, ha⟩ ↦ ?_, ?_⟩
        · rcases lt_or_ge (h ω) (k + 1) with _ | hge
          · exact Or.inr ⟨by omega, hωE, ha⟩
          · exact Or.inl ⟨hge, ha⟩
        · rintro (⟨h1, ha⟩ | ⟨h1, _, ha⟩)
          · exact ⟨h1.trans (Nat.le_add_right _ _), ha⟩
          · exact ⟨by omega, ha⟩
      · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, B, C,
          Set.indicator_of_notMem hωE, add_zero, hωE, false_and, and_false, or_false]
    have hinter : B k ∩ C k = C (k + 1) := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, B, C]
      exact ⟨fun ⟨⟨h1, _⟩, ⟨_, he, ha⟩⟩ ↦ ⟨h1, he, ha⟩,
        fun ⟨h1, he, ha⟩ ↦ ⟨⟨h1, ha⟩, ⟨(Nat.le_succ k).trans h1, he, ha⟩⟩⟩
    rw [hunion]
    have hsm := hμ.union_add_inter_le (hBm k) (hCm k)
    rw [hinter] at hsm
    linarith
  have hsum : ∑ k ∈ Finset.range (M + 1), μ ({ω | k + 1 ≤ h ω + E.indicator 1 ω} ∩ A) ≤
      ∑ k ∈ Finset.range (M + 1), (μ (B k) + (μ (C k) - μ (C (k + 1)))) :=
    Finset.sum_le_sum fun k _ ↦ hsub k
  have htele : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (μ (C k) - μ (C (k + 1))) =
      μ (C 0) - μ (C (n + 1)) := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hBM : B M = ∅ := by
    ext ω; simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hle ha
    exact (Nat.lt_succ_of_le (hM ω ha)).not_ge hle
  have hCM : C (M + 1) = ∅ := by
    ext ω; simp only [C, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hle _ ha
    exact (Nat.lt_succ_of_le (hM ω ha)).not_ge hle
  have hC0 : C 0 = E ∩ A := by
    ext ω; simp only [C, Set.mem_inter_iff, Set.mem_ofPred_eq, Nat.zero_le, true_and]
  rw [Finset.sum_add_distrib, Finset.sum_range_succ (fun k ↦ μ (B k)) M, hBM, hμ.map_empty,
    add_zero, htele M, hCM, hμ.map_empty, sub_zero, hC0] at hsum
  exact hsum

private lemma sum_range_tail_add_nat {μ : Set Ω → ℝ}
    (hμ : ProbabilityTheory.IsSubmodularCapacity μ)
    {A : Set Ω} (hA : MeasurableSet A) {h₁ h₂ : Ω → ℕ} (hh₁ : Measurable h₁)
    (hh₂ : Measurable h₂) (M₁ M₂ : ℕ) (hM₁ : ∀ ω ∈ A, h₁ ω ≤ M₁)
    (hM₂ : ∀ ω ∈ A, h₂ ω ≤ M₂) :
    ∑ k ∈ Finset.range (M₁ + M₂), μ ({ω | k + 1 ≤ h₁ ω + h₂ ω} ∩ A) ≤
      ∑ k ∈ Finset.range M₁, μ ({ω | k + 1 ≤ h₁ ω} ∩ A) +
        ∑ j ∈ Finset.range M₂, μ ({ω | j + 1 ≤ h₂ ω} ∩ A) := by
  induction M₂ generalizing h₂ with
  | zero =>
    have hz : ∀ ω ∈ A, h₂ ω = 0 := fun ω ha ↦ Nat.eq_zero_of_le_zero (hM₂ ω ha)
    have hpt : ∀ k, μ ({ω | k + 1 ≤ h₁ ω + h₂ ω} ∩ A) = μ ({ω | k + 1 ≤ h₁ ω} ∩ A) := fun k ↦ by
      congr 1; ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact and_congr_left fun ha ↦ by rw [hz ω ha, add_zero]
    simp_rw [add_zero, hpt, Finset.range_zero, Finset.sum_empty, add_zero, le_rfl]
  | succ n ih =>
    let E : Set Ω := {ω | n + 1 ≤ h₂ ω}
    let h₂' : Ω → ℕ := fun ω ↦ min (h₂ ω) n
    have hE : MeasurableSet E := hh₂ measurableSet_Ici
    have hh₂' : Measurable h₂' := hh₂.min measurable_const
    have hM₂' : ∀ ω ∈ A, h₂' ω ≤ n := fun _ _ ↦ min_le_right _ _
    have hsplit : ∀ ω ∈ A, h₂ ω = h₂' ω + E.indicator 1 ω := fun ω ha ↦ by
      by_cases hωE : ω ∈ E
      · have hle : n + 1 ≤ h₂ ω := hωE
        have heq : h₂ ω = n + 1 := le_antisymm (hM₂ ω ha) hle
        simp only [h₂', Set.indicator_of_mem hωE, Pi.one_apply,
          min_eq_right (Nat.le_of_succ_le hle)]
        exact heq
      · have hlt : h₂ ω ≤ n := Nat.lt_succ_iff.mp (not_le.mp hωE)
        simp only [h₂', Set.indicator_of_notMem hωE, min_eq_left hlt, add_zero]
    have hsum_eq : ∀ ω ∈ A, h₁ ω + h₂ ω = (h₁ ω + h₂' ω) + E.indicator 1 ω := fun ω ha ↦ by
      rw [hsplit ω ha, add_assoc]
    have htail_eq : ∀ k, {ω | k + 1 ≤ h₁ ω + h₂ ω} ∩ A =
        {ω | k + 1 ≤ (h₁ ω + h₂' ω) + E.indicator 1 ω} ∩ A := fun k ↦ by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact and_congr_left fun ha ↦ by rw [hsum_eq ω ha]
    have hbd1 : ∀ ω ∈ A, h₁ ω + h₂' ω ≤ M₁ + n := fun ω ha ↦ add_le_add (hM₁ ω ha) (hM₂' ω ha)
    have hstep1 := sum_range_tail_add_indicator hμ hA hE (hh₁.add hh₂') (M₁ + n) hbd1
    change ∑ k ∈ Finset.range (M₁ + n + 1),
        μ ({ω | k + 1 ≤ (h₁ ω + h₂' ω) + E.indicator 1 ω} ∩ A) ≤
      ∑ k ∈ Finset.range (M₁ + n), μ ({ω | k + 1 ≤ h₁ ω + h₂' ω} ∩ A) + μ (E ∩ A) at hstep1
    have hstep2 := ih hh₂' hM₂'
    have htail2 : ∀ j ∈ Finset.range n,
        {ω | j + 1 ≤ h₂' ω} ∩ A = {ω | j + 1 ≤ h₂ ω} ∩ A := fun j hj ↦ by
      have hj' : j + 1 ≤ n := Finset.mem_range.mp hj
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, h₂', le_min_iff]
      exact ⟨fun ⟨⟨h, _⟩, ha⟩ ↦ ⟨h, ha⟩, fun ⟨h, ha⟩ ↦ ⟨⟨h, hj'⟩, ha⟩⟩
    have h_ih_sum : ∑ j ∈ Finset.range n, μ ({ω | j + 1 ≤ h₂' ω} ∩ A) =
        ∑ j ∈ Finset.range n, μ ({ω | j + 1 ≤ h₂ ω} ∩ A) :=
      Finset.sum_congr rfl fun j hj ↦ congrArg μ (htail2 j hj)
    have hlast : E ∩ A = {ω | n + 1 ≤ h₂ ω} ∩ A := rfl
    have hrange_eq : M₁ + (n + 1) = (M₁ + n) + 1 := by omega
    calc ∑ k ∈ Finset.range (M₁ + (n + 1)), μ ({ω | k + 1 ≤ h₁ ω + h₂ ω} ∩ A)
        = ∑ k ∈ Finset.range ((M₁ + n) + 1),
            μ ({ω | k + 1 ≤ (h₁ ω + h₂' ω) + E.indicator 1 ω} ∩ A) := by
          rw [hrange_eq]; exact Finset.sum_congr rfl fun k _ ↦ congrArg μ (htail_eq k)
      _ ≤ ∑ k ∈ Finset.range (M₁ + n), μ ({ω | k + 1 ≤ h₁ ω + h₂' ω} ∩ A) + μ (E ∩ A) := hstep1
      _ ≤ (∑ k ∈ Finset.range M₁, μ ({ω | k + 1 ≤ h₁ ω} ∩ A) +
            ∑ j ∈ Finset.range n, μ ({ω | j + 1 ≤ h₂' ω} ∩ A)) + μ (E ∩ A) :=
          add_le_add hstep2 le_rfl
      _ = ∑ k ∈ Finset.range M₁, μ ({ω | k + 1 ≤ h₁ ω} ∩ A) +
            (∑ j ∈ Finset.range n, μ ({ω | j + 1 ≤ h₂ ω} ∩ A) +
              μ ({ω | n + 1 ≤ h₂ ω} ∩ A)) := by rw [h_ih_sum, hlast]; ring
      _ = ∑ k ∈ Finset.range M₁, μ ({ω | k + 1 ≤ h₁ ω} ∩ A) +
            ∑ j ∈ Finset.range (n + 1), μ ({ω | j + 1 ≤ h₂ ω} ∩ A) := by
          rw [Finset.sum_range_succ]

private lemma choquetIntegralE_add_le_dyadic {μ : Set Ω → ℝ}
    (hμ : ProbabilityTheory.IsSubmodularCapacity μ)
    {A : Set Ω} (hA : MeasurableSet A) {h₁ h₂ : Ω → ℕ} (hh₁ : Measurable h₁)
    (hh₂ : Measurable h₂) (M₁ M₂ : ℕ) (hM₁ : ∀ ω ∈ A, h₁ ω ≤ M₁)
    (hM₂ : ∀ ω ∈ A, h₂ ω ≤ M₂) :
    choquetIntegralE μ A (fun ω ↦ (h₁ ω : ℝ≥0∞) + h₂ ω) ≤
      choquetIntegralE μ A (fun ω ↦ (h₁ ω : ℝ≥0∞)) +
        choquetIntegralE μ A (fun ω ↦ (h₂ ω : ℝ≥0∞)) := by
  have h12 : ∀ ω ∈ A, h₁ ω + h₂ ω ≤ M₁ + M₂ := fun ω ha ↦ add_le_add (hM₁ ω ha) (hM₂ ω ha)
  have hcast_eq : (fun ω ↦ (h₁ ω : ℝ≥0∞) + h₂ ω) = fun ω ↦ ((h₁ ω + h₂ ω : ℕ) : ℝ≥0∞) := by
    ext ω; push_cast; rfl
  rw [hcast_eq]
  change choquetIntegralE μ A (fun ω ↦ ((h₁ ω + h₂ ω : ℕ) : ℝ≥0∞)) ≤
    choquetIntegralE μ A (fun ω ↦ (h₁ ω : ℝ≥0∞)) + choquetIntegralE μ A (fun ω ↦ (h₂ ω : ℝ≥0∞))
  have hh12 : Measurable (fun ω ↦ h₁ ω + h₂ ω) := hh₁.add hh₂
  rw [choquetIntegralE_dyadicStep_eq_sum hμ.toIsCapacity hA hh12 (M₁ + M₂) h12,
    choquetIntegralE_dyadicStep_eq_sum hμ.toIsCapacity hA hh₁ M₁ hM₁,
    choquetIntegralE_dyadicStep_eq_sum hμ.toIsCapacity hA hh₂ M₂ hM₂]
  have hnn1 : ∀ k ∈ Finset.range (M₁ + M₂), 0 ≤ μ ({ω | k + 1 ≤ h₁ ω + h₂ ω} ∩ A) := fun k _ ↦
    hμ.nonneg ((hh₁.add hh₂ measurableSet_Ici).inter hA)
  have hnn2 : ∀ k ∈ Finset.range M₁, 0 ≤ μ ({ω | k + 1 ≤ h₁ ω} ∩ A) := fun k _ ↦
    hμ.nonneg ((hh₁ measurableSet_Ici).inter hA)
  have hnn3 : ∀ j ∈ Finset.range M₂, 0 ≤ μ ({ω | j + 1 ≤ h₂ ω} ∩ A) := fun j _ ↦
    hμ.nonneg ((hh₂ measurableSet_Ici).inter hA)
  rw [← ENNReal.ofReal_sum_of_nonneg hnn1, ← ENNReal.ofReal_sum_of_nonneg hnn2,
    ← ENNReal.ofReal_sum_of_nonneg hnn3, ← ENNReal.ofReal_add
      (Finset.sum_nonneg hnn2) (Finset.sum_nonneg hnn3)]
  exact ENNReal.ofReal_le_ofReal (sum_range_tail_add_nat hμ hA hh₁ hh₂ M₁ M₂ hM₁ hM₂)

private lemma choquetIntegralE_add_le_bounded {μ : Set Ω → ℝ}
    (hμ : ProbabilityTheory.IsSubmodularCapacity μ)
    {A : Set Ω} (hA : MeasurableSet A) {f g : Ω → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (K : ℝ≥0∞) (hKf : ∀ ω ∈ A, f ω ≤ K) (hKg : ∀ ω ∈ A, g ω ≤ K)
    (hK : K ≠ ⊤) :
    choquetIntegralE μ A (fun ω ↦ f ω + g ω) ≤
      choquetIntegralE μ A f + choquetIntegralE μ A g := by
  have hfinite : ∀ ε > (0 : ℝ),
      choquetIntegralE μ A (fun ω ↦ f ω + g ω) ≤
        choquetIntegralE μ A f + choquetIntegralE μ A g + ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, K ≤ (2 : ℝ≥0∞) ^ m ∧ 2 * ((2 : ℝ) ^ m)⁻¹ ≤ ε := by
      obtain ⟨m₁, hm₁⟩ := exists_nat_ge K.toReal
      obtain ⟨m₂, hm₂⟩ := exists_nat_gt (2 / ε)
      let m : ℕ := max m₁ m₂
      refine ⟨m, ?_, ?_⟩
      · have hKr : K ≤ ENNReal.ofReal ((2 ^ m : ℕ) : ℝ) := by
          rw [← ENNReal.ofReal_toReal hK]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : K.toReal ≤ m := hm₁.trans (Nat.cast_le.mpr (le_max_left _ _))
          have h2 : (m : ℝ) ≤ (2 ^ m : ℕ) := by
            have hlt : m < 2 ^ m := Nat.lt_two_pow_self
            exact Nat.cast_le.mpr hlt.le
          exact h1.trans h2
        simpa [ENNReal.ofReal_natCast, Nat.cast_pow] using hKr
      · have hm2_lt : 2 / ε < (2 : ℝ) ^ m := by
          have h1 : 2 / ε < m := hm₂.trans_le (Nat.cast_le.mpr (le_max_right _ _))
          have h2 : (m : ℝ) ≤ (2 : ℝ) ^ m := by
            have hlt : m < 2 ^ m := Nat.lt_two_pow_self
            exact_mod_cast hlt.le
          exact h1.trans_le h2
        have hpos : (0 : ℝ) < 2 ^ m := by positivity
        rw [mul_comm, ← div_eq_inv_mul, div_le_iff₀ hpos]
        rw [div_lt_iff₀ hε] at hm2_lt
        linarith
    let δ : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹) ^ m
    let h₁ : Ω → ℕ := fun ω ↦ dyadicFloor m (f ω)
    let h₂ : Ω → ℕ := fun ω ↦ dyadicFloor m (g ω)
    have hh₁ : Measurable h₁ := (measurable_dyadicFloor m).comp hf
    have hh₂ : Measurable h₂ := (measurable_dyadicFloor m).comp hg
    have hM₁ : ∀ ω ∈ A, h₁ ω ≤ 2 ^ (2 * m) := fun ω _ ↦ dyadicFloor_le m (f ω)
    have hM₂ : ∀ ω ∈ A, h₂ ω ≤ 2 ^ (2 * m) := fun ω _ ↦ dyadicFloor_le m (g ω)
    have hfg_le : ∀ ω ∈ A, f ω + g ω ≤ (δ * (h₁ ω + h₂ ω)) + (2 * δ) := fun ω ha ↦ by
      have hf' := le_dyadicApprox_add m ((hKf ω ha).trans hm1)
      have hg' := le_dyadicApprox_add m ((hKg ω ha).trans hm1)
      calc f ω + g ω
          ≤ ((h₁ ω : ℝ≥0∞) * δ + δ) + ((h₂ ω : ℝ≥0∞) * δ + δ) := add_le_add hf' hg'
        _ = δ * (h₁ ω + h₂ ω) + 2 * δ := by ring
    have h2δ : 2 * δ = ENNReal.ofReal (2 * ((2 : ℝ) ^ m)⁻¹) := by
      simp only [δ, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < 2 ^ m),
        ENNReal.ofReal_pow zero_le_two, ENNReal.inv_pow]
    have h2δ_le : ENNReal.ofReal (2 * ((2 : ℝ) ^ m)⁻¹) * ENNReal.ofReal (μ A) ≤
        ENNReal.ofReal ε := by
      calc ENNReal.ofReal (2 * ((2 : ℝ) ^ m)⁻¹) * ENNReal.ofReal (μ A)
          ≤ ENNReal.ofReal ε * 1 := by
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal hm2) ?_
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (hμ.le_one hA)
        _ = ENNReal.ofReal ε := mul_one _
    have hm1' : Measurable (fun ω ↦ (h₁ ω : ℝ≥0∞)) := measurable_from_top.comp hh₁
    have hm2' : Measurable (fun ω ↦ (h₂ ω : ℝ≥0∞)) := measurable_from_top.comp hh₂
    have hm_sum : Measurable (fun ω ↦ δ * (h₁ ω + h₂ ω)) :=
      measurable_const.mul (hm1'.add hm2')
    have h_mono := choquetIntegralE_mono hμ.toIsCapacity hA (hf.add hg)
      (hm_sum.add measurable_const) hfg_le
    have h_const := choquetIntegralE_add_const_le hμ.toIsCapacity hA hm_sum
      (by positivity : 0 ≤ 2 * ((2 : ℝ) ^ m)⁻¹)
    rw [← h2δ] at h_const
    have hδ_ne : δ ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero)
    have h_dyadic := choquetIntegralE_add_le_dyadic hμ hA hh₁ hh₂ (2 ^ (2 * m)) (2 ^ (2 * m))
      hM₁ hM₂
    have h_mul := choquetIntegralE_const_mul hμ.toIsCapacity A hδ_ne (fun ω ↦ (h₁ ω : ℝ≥0∞) + h₂ ω)
    have h_mul1 := choquetIntegralE_const_mul hμ.toIsCapacity A hδ_ne (fun ω ↦ (h₁ ω : ℝ≥0∞))
    have h_mul2 := choquetIntegralE_const_mul hμ.toIsCapacity A hδ_ne (fun ω ↦ (h₂ ω : ℝ≥0∞))
    have h_mono1 := choquetIntegralE_mono hμ.toIsCapacity hA (measurable_const.mul hm1') hf
      fun ω _ ↦ (mul_comm δ (h₁ ω : ℝ≥0∞)).symm ▸ dyadicApprox_le m (f ω)
    have h_mono2 := choquetIntegralE_mono hμ.toIsCapacity hA (measurable_const.mul hm2') hg
      fun ω _ ↦ (mul_comm δ (h₂ ω : ℝ≥0∞)).symm ▸ dyadicApprox_le m (g ω)
    calc choquetIntegralE μ A (fun ω ↦ f ω + g ω)
        ≤ choquetIntegralE μ A (fun ω ↦ δ * (h₁ ω + h₂ ω) + 2 * δ) := h_mono
      _ ≤ choquetIntegralE μ A (fun ω ↦ δ * (h₁ ω + h₂ ω)) + 2 * δ * ENNReal.ofReal (μ A) :=
          h_const
      _ = δ * choquetIntegralE μ A (fun ω ↦ (h₁ ω : ℝ≥0∞) + h₂ ω) +
            ENNReal.ofReal (2 * ((2 : ℝ) ^ m)⁻¹) * ENNReal.ofReal (μ A) := by rw [h_mul, h2δ]
      _ ≤ δ * (choquetIntegralE μ A (fun ω ↦ (h₁ ω : ℝ≥0∞)) +
            choquetIntegralE μ A (fun ω ↦ (h₂ ω : ℝ≥0∞))) + ENNReal.ofReal ε :=
          add_le_add (mul_le_mul' le_rfl h_dyadic) h2δ_le
      _ = choquetIntegralE μ A (fun ω ↦ δ * h₁ ω) + choquetIntegralE μ A (fun ω ↦ δ * h₂ ω) +
            ENNReal.ofReal ε := by rw [mul_add, h_mul1, h_mul2]
      _ ≤ choquetIntegralE μ A f + choquetIntegralE μ A g + ENNReal.ofReal ε :=
          add_le_add (add_le_add h_mono1 h_mono2) le_rfl
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  simpa only [ENNReal.ofReal_coe_nnreal] using hfinite (ε : ℝ) hε

/-- **Choquet subadditivity theorem (extended nonnegative form)**: for any submodular normalized
capacity `μ` and measurable nonnegative functions `f, g : Ω → ℝ≥0∞`,
`(C)∫_A (f + g) dμ ≤ (C)∫_A f dμ + (C)∫_A g dμ`. -/
theorem choquetIntegralE_add_le {μ : Set Ω → ℝ}
    (hμ : ProbabilityTheory.IsSubmodularCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    choquetIntegralE μ A (fun ω ↦ f ω + g ω) ≤
      choquetIntegralE μ A f + choquetIntegralE μ A g := by
  have htrunc : ∀ M : ℕ,
      ∫⁻ t in Set.Ioc (0 : ℝ) (M : ℝ),
        ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < f ω + g ω} ∩ A)) ≤
      choquetIntegralE μ A f + choquetIntegralE μ A g := by
    intro M
    let K : ℝ≥0∞ := ((M + 1 : ℕ) : ℝ≥0∞)
    let fM : Ω → ℝ≥0∞ := fun ω ↦ min (f ω) K
    let gM : Ω → ℝ≥0∞ := fun ω ↦ min (g ω) K
    have hfM : Measurable fM := hf.min measurable_const
    have hgM : Measurable gM := hg.min measurable_const
    have hbd : choquetIntegralE μ A (fun ω ↦ fM ω + gM ω) ≤
        choquetIntegralE μ A fM + choquetIntegralE μ A gM :=
      choquetIntegralE_add_le_bounded hμ hA hfM hgM K
        (fun _ _ ↦ min_le_right _ _) (fun _ _ ↦ min_le_right _ _) (ENNReal.natCast_ne_top (M + 1))
    have hmono1 : choquetIntegralE μ A fM ≤ choquetIntegralE μ A f :=
      choquetIntegralE_mono hμ.toIsCapacity hA hfM hf fun _ _ ↦ min_le_left _ _
    have hmono2 : choquetIntegralE μ A gM ≤ choquetIntegralE μ A g :=
      choquetIntegralE_mono hμ.toIsCapacity hA hgM hg fun _ _ ↦ min_le_left _ _
    have hIoc_le : ∀ t ∈ Set.Ioc (0 : ℝ) (M : ℝ),
        {ω | ENNReal.ofReal t < f ω + g ω} ∩ A ⊆
          {ω | ENNReal.ofReal t < fM ω + gM ω} ∩ A := by
      intro t ht ω ⟨hlt, ha⟩
      refine ⟨?_, ha⟩
      have ht_lt_K : ENNReal.ofReal t < K := by
        rw [show K = ENNReal.ofReal ((M + 1 : ℕ) : ℝ) from (ENNReal.ofReal_natCast (M + 1)).symm]
        exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.1.le |>.mpr (by push_cast; linarith [ht.2])
      by_cases hft : K ≤ f ω
      · exact ht_lt_K.trans_le (le_trans (by simp [fM, min_eq_right hft]) le_self_add)
      · by_cases hgt : K ≤ g ω
        · exact ht_lt_K.trans_le (le_trans (by simp [gM, min_eq_right hgt]) le_add_self)
        · change ENNReal.ofReal t < fM ω + gM ω
          dsimp only [fM, gM]
          rwa [min_eq_left (not_le.mp hft).le, min_eq_left (not_le.mp hgt).le]
    have hIoc_mono : ∫⁻ t in Set.Ioc (0 : ℝ) (M : ℝ),
          ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < f ω + g ω} ∩ A)) ≤
        choquetIntegralE μ A (fun ω ↦ fM ω + gM ω) := by
      calc ∫⁻ t in Set.Ioc (0 : ℝ) (M : ℝ),
            ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < f ω + g ω} ∩ A))
          ≤ ∫⁻ t in Set.Ioc (0 : ℝ) (M : ℝ),
              ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < fM ω + gM ω} ∩ A)) := by
            refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
            exact hμ.mono ((hf.add hg measurableSet_Ioi).inter hA)
              ((hfM.add hgM measurableSet_Ioi).inter hA) (hIoc_le t ht)
        _ ≤ choquetIntegralE μ A (fun ω ↦ fM ω + gM ω) := by
            rw [choquetIntegralE_def]
            exact lintegral_mono_set Set.Ioc_subset_Ioi_self
    exact hIoc_mono.trans (hbd.trans (add_le_add hmono1 hmono2))
  have hIoi_eq : Set.Ioi (0 : ℝ) = ⋃ M : ℕ, Set.Ioc (0 : ℝ) (M : ℝ) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    exact ⟨fun ht ↦ let ⟨M, hM⟩ := exists_nat_ge t; ⟨M, ht, hM⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
  have hmon_set : Monotone (fun M : ℕ ↦ Set.Ioc (0 : ℝ) (M : ℝ)) :=
    fun _ _ hmn _ hx ↦ ⟨hx.1, hx.2.trans (Nat.cast_le.mpr hmn)⟩
  rw [choquetIntegralE_def, hIoi_eq,
    setLIntegral_iUnion_of_directed
      (fun t ↦ ENNReal.ofReal (μ ({ω | ENNReal.ofReal t < f ω + g ω} ∩ A)))
      hmon_set.directed_le]
  exact iSup_le htrunc

/-- Subadditivity of `ChoquetIntegrable` and `choquetSetIntegral` for nonnegative functions under a
submodular capacity. -/
theorem choquetSetIntegral_add_le_of_nonneg {μ : Set Ω → ℝ}
    (hμ : ProbabilityTheory.IsSubmodularCapacity μ)
    {A : Set Ω} (hA : MeasurableSet A) {f g : Ω → ℝ} (hf0 : ∀ ω ∈ A, 0 ≤ f ω)
    (hg0 : ∀ ω ∈ A, 0 ≤ g ω) (hf : ChoquetIntegrable μ A f) (hg : ChoquetIntegrable μ A g) :
    ChoquetIntegrable μ A (fun ω ↦ f ω + g ω) ∧
      choquetSetIntegral μ A (fun ω ↦ f ω + g ω) ≤
        choquetSetIntegral μ A f + choquetSetIntegral μ A g := by
  have hfg0 : ∀ ω ∈ A, 0 ≤ f ω + g ω := fun ω ha ↦ add_nonneg (hf0 ω ha) (hg0 ω ha)
  have hsubE := choquetIntegralE_add_le hμ hA (ENNReal.measurable_ofReal.comp hf.1)
    (ENNReal.measurable_ofReal.comp hg.1)
  have hle_sum : choquetIntegralE μ A (fun ω ↦ ENNReal.ofReal (f ω + g ω)) ≤
      choquetIntegralE μ A (fun ω ↦ ENNReal.ofReal (f ω)) +
        choquetIntegralE μ A (fun ω ↦ ENNReal.ofReal (g ω)) := by
    have h_mono : choquetIntegralE μ A (fun ω ↦ ENNReal.ofReal (f ω + g ω)) ≤
        choquetIntegralE μ A (fun ω ↦ ENNReal.ofReal (f ω) + ENNReal.ofReal (g ω)) :=
      choquetIntegralE_mono hμ.toIsCapacity hA (ENNReal.measurable_ofReal.comp (hf.1.add hg.1))
        ((ENNReal.measurable_ofReal.comp hf.1).add (ENNReal.measurable_ofReal.comp hg.1))
        fun ω ha ↦ by rw [ENNReal.ofReal_add (hf0 ω ha) (hg0 ω ha)]
    exact h_mono.trans hsubE
  have hlt : choquetIntegralE μ A (fun ω ↦ ENNReal.ofReal (f ω + g ω)) < ⊤ := by
    rw [choquetIntegralE_ofReal hμ.toIsCapacity hA hf hf0,
      choquetIntegralE_ofReal hμ.toIsCapacity hA hg hg0] at hle_sum
    exact lt_of_le_of_lt hle_sum
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
  have hci : ChoquetIntegrable μ A (fun ω ↦ f ω + g ω) :=
    (choquetIntegralE_ofReal_lt_top_iff hμ.toIsCapacity hA (hf.1.add hg.1) hfg0).mp hlt
  refine ⟨hci, ?_⟩
  rw [choquetIntegralE_ofReal hμ.toIsCapacity hA hci hfg0,
    choquetIntegralE_ofReal hμ.toIsCapacity hA hf hf0,
    choquetIntegralE_ofReal hμ.toIsCapacity hA hg hg0,
    ← ENNReal.ofReal_add (choquetSetIntegral_nonneg_of_isCapacity hμ.toIsCapacity hA hf.1 hf0)
      (choquetSetIntegral_nonneg_of_isCapacity hμ.toIsCapacity hA hg.1 hg0)] at hle_sum
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (choquetSetIntegral_nonneg_of_isCapacity hμ.toIsCapacity hA hf.1 hf0)
    (choquetSetIntegral_nonneg_of_isCapacity hμ.toIsCapacity hA hg.1 hg0))).mp hle_sum

/-- **Choquet subadditivity theorem (bounded-below signed form)**: if `f, g` are bounded below on
`A` and Choquet integrable on `A`, then `f + g` is Choquet integrable on `A` and
`(C)∫_A (f + g) dμ ≤ (C)∫_A f dμ + (C)∫_A g dμ`. -/
theorem choquetSetIntegral_add_le_of_bddBelow {μ : Set Ω → ℝ}
    (hμ : ProbabilityTheory.IsSubmodularCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f g : Ω → ℝ} (hf : ChoquetIntegrable μ A f)
    (hg : ChoquetIntegrable μ A g) (M₁ M₂ : ℝ) (hM₁ : ∀ ω ∈ A, M₁ ≤ f ω)
    (hM₂ : ∀ ω ∈ A, M₂ ≤ g ω) :
    ChoquetIntegrable μ A (fun ω ↦ f ω + g ω) ∧
      choquetSetIntegral μ A (fun ω ↦ f ω + g ω) ≤
        choquetSetIntegral μ A f + choquetSetIntegral μ A g := by
  let f' : Ω → ℝ := fun ω ↦ f ω + (-M₁)
  let g' : Ω → ℝ := fun ω ↦ g ω + (-M₂)
  have hf'0 : ∀ ω ∈ A, 0 ≤ f' ω := fun ω ha ↦ by simp [f']; linarith [hM₁ ω ha]
  have hg'0 : ∀ ω ∈ A, 0 ≤ g' ω := fun ω ha ↦ by simp [g']; linarith [hM₂ ω ha]
  have hf' : ChoquetIntegrable μ A f' :=
    (choquetIntegrable_add_const_iff hμ.toIsCapacity hA hf.1 (-M₁)).mpr hf
  have hg' : ChoquetIntegrable μ A g' :=
    (choquetIntegrable_add_const_iff hμ.toIsCapacity hA hg.1 (-M₂)).mpr hg
  obtain ⟨hsum', hle'⟩ := choquetSetIntegral_add_le_of_nonneg hμ hA hf'0 hg'0 hf' hg'
  have hsum_eq : (fun ω ↦ f' ω + g' ω) = fun ω ↦ (f ω + g ω) + (-(M₁ + M₂)) :=
    funext fun ω ↦ by simp [f', g']; ring
  rw [hsum_eq] at hsum' hle'
  have hci : ChoquetIntegrable μ A (fun ω ↦ f ω + g ω) :=
    (choquetIntegrable_add_const_iff hμ.toIsCapacity hA (hf.1.add hg.1) (-(M₁ + M₂))).mp hsum'
  rw [choquetSetIntegral_add_const_of_integrable hμ.toIsCapacity hA hci (-(M₁ + M₂)),
    choquetSetIntegral_add_const_of_integrable hμ.toIsCapacity hA hf (-M₁),
    choquetSetIntegral_add_const_of_integrable hμ.toIsCapacity hA hg (-M₂)] at hle'
  refine ⟨hci, by linarith⟩

private lemma measurableSet_gt_interS {A : Set Ω} (hA : MeasurableSet A) {f : Ω → ℝ}
    (hf : Measurable f) (t : ℝ) : MeasurableSet ({ω | t < f ω} ∩ A) :=
  (hf measurableSet_Ioi).inter hA

private lemma antitone_tailS {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω} (hA : MeasurableSet A)
    {f : Ω → ℝ} (hf : Measurable f) : Antitone (fun t : ℝ ↦ μ ({ω | t < f ω} ∩ A)) :=
  fun _ _ hst ↦ hμ.mono (measurableSet_gt_interS hA hf _) (measurableSet_gt_interS hA hf _)
    fun _ ⟨h, ha⟩ ↦ ⟨hst.trans_lt h, ha⟩

private lemma measurable_tailS {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f : Ω → ℝ} (hf : Measurable f) :
    Measurable (fun t : ℝ ↦ μ ({ω | t < f ω} ∩ A)) :=
  (antitone_tailS hμ hA hf).measurable

/-- Lower truncation `max f (-n)` preserves Choquet integrability. -/
theorem ChoquetIntegrable.max_neg_nat {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f : Ω → ℝ} (hf : ChoquetIntegrable μ A f) (n : ℕ) :
    ChoquetIntegrable μ A (fun ω ↦ max (f ω) (-(n : ℝ))) := by
  refine ⟨hf.1.max measurable_const, ?_, ?_⟩
  · have heq : Set.EqOn (fun t ↦ μ ({ω | t < max (f ω) (-(n : ℝ))} ∩ A))
        (fun t ↦ μ ({ω | t < f ω} ∩ A)) (Set.Ioi 0) := fun t ht ↦ by
      have ht0 : (0 : ℝ) < t := Set.mem_Ioi.mp ht
      have hs : {ω | t < max (f ω) (-(n : ℝ))} ∩ A = {ω | t < f ω} ∩ A := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, lt_max_iff]
        exact ⟨fun ⟨h, ha⟩ ↦ ⟨h.elim id fun hn ↦
          absurd (ht0.trans hn) (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n))), ha⟩,
          fun ⟨h, ha⟩ ↦ ⟨Or.inl h, ha⟩⟩
      dsimp only; rw [hs]
    exact hf.2.1.congr_fun (fun t ht ↦ (heq ht).symm) measurableSet_Ioi
  · refine hf.2.2.neg.mono'
      ((measurable_tailS hμ hA (hf.1.max measurable_const)).sub_const (μ A)).aestronglyMeasurable
      ?_
    filter_upwards with t
    have h1 : μ ({ω | t < max (f ω) (-(n : ℝ))} ∩ A) ≤ μ A :=
      hμ.mono (measurableSet_gt_interS hA (hf.1.max measurable_const) t) hA
        Set.inter_subset_right
    have h3 : μ ({ω | t < f ω} ∩ A) ≤ μ ({ω | t < max (f ω) (-(n : ℝ))} ∩ A) :=
      hμ.mono (measurableSet_gt_interS hA hf.1 t)
        (measurableSet_gt_interS hA (hf.1.max measurable_const) t)
        fun ω ⟨ht, ha⟩ ↦ by
          change t < f ω at ht
          refine ⟨?_, ha⟩
          change t < max (f ω) (-(n : ℝ))
          exact lt_of_lt_of_le ht (le_max_left _ _)
    rw [Real.norm_of_nonpos (sub_nonpos.mpr h1)]
    change -(μ ({ω | t < max (f ω) (-(n : ℝ))} ∩ A) - μ A) ≤ -(μ ({ω | t < f ω} ∩ A) - μ A)
    linarith

/-- Lower truncations `max f (-n)` converge in Choquet integral to `choquetSetIntegral μ A f`. -/
theorem tendsto_choquetSetIntegral_max_neg_nat {μ : Set Ω → ℝ} (hμ : IsCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f : Ω → ℝ} (hf : ChoquetIntegrable μ A f) :
    Tendsto (fun n : ℕ ↦ choquetSetIntegral μ A (fun ω ↦ max (f ω) (-(n : ℝ))))
      atTop (𝓝 (choquetSetIntegral μ A f)) := by
  have hIoi : ∀ n : ℕ, ∫ t in Set.Ioi (0 : ℝ), μ ({ω | t < max (f ω) (-(n : ℝ))} ∩ A) =
      ∫ t in Set.Ioi (0 : ℝ), μ ({ω | t < f ω} ∩ A) := fun n ↦ by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : (0 : ℝ) < t := Set.mem_Ioi.mp ht
    have hs : {ω | t < max (f ω) (-(n : ℝ))} ∩ A = {ω | t < f ω} ∩ A := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, lt_max_iff]
      exact ⟨fun ⟨h, ha⟩ ↦ ⟨h.elim id fun hn ↦
        absurd (ht0.trans hn) (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n))), ha⟩,
        fun ⟨h, ha⟩ ↦ ⟨Or.inl h, ha⟩⟩
    rw [hs]
  have hIio : Tendsto
      (fun n : ℕ ↦ ∫ t in Set.Iio (0 : ℝ), (μ ({ω | t < max (f ω) (-(n : ℝ))} ∩ A) - μ A))
      atTop (𝓝 (∫ t in Set.Iio (0 : ℝ), (μ ({ω | t < f ω} ∩ A) - μ A))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun t ↦ -(μ ({ω | t < f ω} ∩ A) - μ A)) ?_ hf.2.2.neg ?_ ?_
    · exact fun n ↦
        ((measurable_tailS hμ hA (hf.1.max measurable_const)).sub_const (μ A)).aestronglyMeasurable
    · intro n
      filter_upwards with t
      have h1 : μ ({ω | t < max (f ω) (-(n : ℝ))} ∩ A) ≤ μ A :=
        hμ.mono (measurableSet_gt_interS hA (hf.1.max measurable_const) t) hA
          Set.inter_subset_right
      have h3 : μ ({ω | t < f ω} ∩ A) ≤ μ ({ω | t < max (f ω) (-(n : ℝ))} ∩ A) :=
        hμ.mono (measurableSet_gt_interS hA hf.1 t)
          (measurableSet_gt_interS hA (hf.1.max measurable_const) t)
          fun ω ⟨ht, ha⟩ ↦ by
            change t < f ω at ht
            refine ⟨?_, ha⟩
            change t < max (f ω) (-(n : ℝ))
            exact lt_of_lt_of_le ht (le_max_left _ _)
      rw [Real.norm_of_nonpos (sub_nonpos.mpr h1)]
      change -(μ ({ω | t < max (f ω) (-(n : ℝ))} ∩ A) - μ A) ≤ -(μ ({ω | t < f ω} ∩ A) - μ A)
      linarith
    · filter_upwards [ae_restrict_mem measurableSet_Iio] with t _
      obtain ⟨N, hN⟩ := exists_nat_gt (-t)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have htn : -(n : ℝ) < t := by
        have : -t < n := hN.trans_le (Nat.cast_le.mpr hn)
        linarith
      have hs : {ω | t < max (f ω) (-(n : ℝ))} ∩ A = {ω | t < f ω} ∩ A := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, lt_max_iff]
        exact ⟨fun ⟨h, ha⟩ ↦ ⟨h.elim id fun hn' ↦ absurd htn hn'.not_gt, ha⟩,
          fun ⟨h, ha⟩ ↦ ⟨Or.inl h, ha⟩⟩
      rw [hs]
  simpa only [fun n : ℕ ↦ choquetSetIntegral_eq_strict_tail hμ hA
    (hf.1.max (measurable_const : Measurable fun _ : Ω ↦ -(n : ℝ))),
    choquetSetIntegral_eq_strict_tail hμ hA hf.1, hIoi] using tendsto_const_nhds.add hIio

/-- Under a subadditive capacity, Choquet integrability of `|f|` implies Choquet integrability
of `f`. -/
theorem choquetIntegrable_of_abs {μ : Set Ω → ℝ} (hμ : IsSubadditiveCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f : Ω → ℝ} (hf : Measurable f)
    (habs : ChoquetIntegrable μ A (fun ω ↦ |f ω|)) : ChoquetIntegrable μ A f := by
  refine ⟨hf, ?_, ?_⟩
  · refine habs.2.1.mono' (measurable_tailS hμ.toIsCapacity hA hf).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (hμ.nonneg (measurableSet_gt_interS hA hf t))]
    exact hμ.mono (measurableSet_gt_interS hA hf t) (measurableSet_gt_interS hA habs.1 t)
      fun ω ⟨ht, ha⟩ ↦ by
        change t < f ω at ht
        exact ⟨by change t < |f ω|; exact ht.trans_le (le_abs_self _), ha⟩
  · have hscale : IntegrableOn (fun t ↦ μ ({ω | (-2⁻¹ : ℝ) * t < |f ω|} ∩ A))
        (Set.Iio 0) volume := by
      have hpre : (fun t : ℝ ↦ (-2⁻¹ : ℝ) * t) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      have hcomp := (integrable_comp_mul_left_iff
        (Set.indicator (Set.Ioi 0) (fun s ↦ μ ({ω | s < |f ω|} ∩ A)))
        (by norm_num : (-2⁻¹ : ℝ) ≠ 0)).mpr
        ((integrable_indicator_iff measurableSet_Ioi).mpr habs.2.1)
      have hind : (fun t ↦ Set.indicator (Set.Ioi 0)
            (fun s ↦ μ ({ω | s < |f ω|} ∩ A)) ((-2⁻¹ : ℝ) * t)) =
          Set.indicator (Set.Iio 0) (fun t ↦ μ ({ω | (-2⁻¹ : ℝ) * t < |f ω|} ∩ A)) := by
        ext t
        by_cases ht : t ∈ Set.Iio (0 : ℝ)
        · have hm : (-2⁻¹ : ℝ) * t ∈ Set.Ioi (0 : ℝ) := by rwa [← hpre] at ht
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem ht]
        · have hm : (-2⁻¹ : ℝ) * t ∉ Set.Ioi (0 : ℝ) := fun h ↦ ht (by rwa [← hpre])
          rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem ht]
      rwa [hind, integrable_indicator_iff measurableSet_Iio] at hcomp
    refine hscale.mono'
      ((measurable_tailS hμ.toIsCapacity hA hf).sub_const (μ A)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht
    have ht0 : t < 0 := Set.mem_Iio.mp ht
    have hleA : μ ({ω | t < f ω} ∩ A) ≤ μ A :=
      hμ.mono (measurableSet_gt_interS hA hf t) hA Set.inter_subset_right
    rw [Real.norm_of_nonpos (sub_nonpos.mpr hleA)]
    have hunion : A ⊆ ({ω | t < f ω} ∩ A) ∪ ({ω | (-2⁻¹ : ℝ) * t < |f ω|} ∩ A) := fun ω ha ↦ by
      rcases lt_or_ge t (f ω) with hlt | hle
      · exact Or.inl ⟨hlt, ha⟩
      · right
        refine ⟨?_, ha⟩
        change (-2⁻¹ : ℝ) * t < |f ω|
        have hneg : -t ≤ |f ω| := neg_le_abs (f ω) |>.trans' (neg_le_neg hle)
        linarith
    have h1 := hμ.mono hA
      ((measurableSet_gt_interS hA hf t).union
        (measurableSet_gt_interS hA habs.1 ((-2⁻¹ : ℝ) * t))) hunion
    have h2 := hμ.union_le (measurableSet_gt_interS hA hf t)
      (measurableSet_gt_interS hA habs.1 ((-2⁻¹ : ℝ) * t))
    linarith

/-- **Choquet subadditivity theorem (unbounded signed form)**: for a submodular normalized
capacity `μ` and measurable Choquet-integrable functions `f, g : Ω → ℝ` whose sum `f + g` is also
Choquet integrable on `A`, `(C)∫_A (f + g) dμ ≤ (C)∫_A f dμ + (C)∫_A g dμ`. -/
theorem choquetSetIntegral_add_le_of_integrable {μ : Set Ω → ℝ}
    (hμ : ProbabilityTheory.IsSubmodularCapacity μ)
    {A : Set Ω} (hA : MeasurableSet A) {f g : Ω → ℝ} (hf : ChoquetIntegrable μ A f)
    (hg : ChoquetIntegrable μ A g) (hfg : ChoquetIntegrable μ A (fun ω ↦ f ω + g ω)) :
    choquetSetIntegral μ A (fun ω ↦ f ω + g ω) ≤
      choquetSetIntegral μ A f + choquetSetIntegral μ A g := by
  have hle_n : ∀ n : ℕ, choquetSetIntegral μ A (fun ω ↦ f ω + g ω) ≤
      choquetSetIntegral μ A (fun ω ↦ max (f ω) (-(n : ℝ))) +
        choquetSetIntegral μ A (fun ω ↦ max (g ω) (-(n : ℝ))) := fun n ↦ by
    obtain ⟨hsum_n, hadd_n⟩ := choquetSetIntegral_add_le_of_bddBelow hμ hA
      (hf.max_neg_nat hμ.toIsCapacity hA n) (hg.max_neg_nat hμ.toIsCapacity hA n)
      (-(n : ℝ)) (-(n : ℝ)) (fun _ _ ↦ le_max_right _ _) (fun _ _ ↦ le_max_right _ _)
    have hmono := choquetSetIntegral_mono_of_integrable hμ.toIsCapacity hA hfg hsum_n fun ω _ ↦
      add_le_add (le_max_left _ _) (le_max_left _ _)
    exact hmono.trans hadd_n
  have htend : Tendsto
      (fun n : ℕ ↦ choquetSetIntegral μ A (fun ω ↦ max (f ω) (-(n : ℝ))) +
        choquetSetIntegral μ A (fun ω ↦ max (g ω) (-(n : ℝ))))
      atTop (𝓝 (choquetSetIntegral μ A f + choquetSetIntegral μ A g)) :=
    (tendsto_choquetSetIntegral_max_neg_nat hμ.toIsCapacity hA hf).add
      (tendsto_choquetSetIntegral_max_neg_nat hμ.toIsCapacity hA hg)
  exact ge_of_tendsto htend (Eventually.of_forall hle_n)

/-- **Choquet subadditivity theorem (absolute-integrable signed form)**: if `|f|` and `|g|` are
Choquet integrable on `A`, then `f + g` is Choquet integrable on `A` and
`(C)∫_A (f + g) dμ ≤ (C)∫_A f dμ + (C)∫_A g dμ`. -/
theorem choquetSetIntegral_add_le_of_abs {μ : Set Ω → ℝ}
    (hμ : ProbabilityTheory.IsSubmodularCapacity μ)
    {A : Set Ω} (hA : MeasurableSet A) {f g : Ω → ℝ} (hf_m : Measurable f) (hg_m : Measurable g)
    (hf_abs : ChoquetIntegrable μ A (fun ω ↦ |f ω|))
    (hg_abs : ChoquetIntegrable μ A (fun ω ↦ |g ω|)) :
    ChoquetIntegrable μ A (fun ω ↦ f ω + g ω) ∧
      choquetSetIntegral μ A (fun ω ↦ f ω + g ω) ≤
        choquetSetIntegral μ A f + choquetSetIntegral μ A g := by
  have hf := choquetIntegrable_of_abs hμ.toIsSubadditiveCapacity hA hf_m hf_abs
  have hg := choquetIntegrable_of_abs hμ.toIsSubadditiveCapacity hA hg_m hg_abs
  obtain ⟨hsum_abs, _⟩ := choquetSetIntegral_add_le_of_nonneg hμ hA
    (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _) hf_abs hg_abs
  have habs_fg : ChoquetIntegrable μ A (fun ω ↦ |f ω + g ω|) :=
    ChoquetIntegrable.of_nonneg_le hμ.toIsCapacity hA
      (continuous_abs.measurable.comp (hf_m.add hg_m)) (fun _ _ ↦ abs_nonneg _)
      (fun ω _ ↦ abs_add_le _ _) hsum_abs
  have hfg := choquetIntegrable_of_abs hμ.toIsSubadditiveCapacity hA (hf_m.add hg_m) habs_fg
  exact ⟨hfg, choquetSetIntegral_add_le_of_integrable hμ hA hf hg hfg⟩

private lemma choquetIntegrable_add_abs_diff {μ : Set Ω → ℝ}
    (hμ : ProbabilityTheory.IsSubmodularCapacity μ)
    {A : Set Ω} (hA : MeasurableSet A) {g d : Ω → ℝ} (hg : ChoquetIntegrable μ A g)
    (hd : ChoquetIntegrable μ A d) (hd0 : ∀ ω ∈ A, 0 ≤ d ω) :
    ChoquetIntegrable μ A (fun ω ↦ g ω + d ω) := by
  have hgd_m : Measurable (fun ω ↦ g ω + d ω) := hg.1.add hd.1
  refine ⟨hgd_m, ?_, ?_⟩
  · have hscale : IntegrableOn
        (fun t ↦ μ ({ω | (2⁻¹ : ℝ) * t < g ω} ∩ A) + μ ({ω | (2⁻¹ : ℝ) * t < d ω} ∩ A))
        (Set.Ioi 0) volume := by
      have hpre : (fun t : ℝ ↦ (2⁻¹ : ℝ) * t) ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
        ext t; simp
      have hg' := (integrable_comp_mul_left_iff
        (Set.indicator (Set.Ioi 0) (fun s ↦ μ ({ω | s < g ω} ∩ A)))
        (by norm_num : (2⁻¹ : ℝ) ≠ 0)).mpr ((integrable_indicator_iff measurableSet_Ioi).mpr hg.2.1)
      have hd' := (integrable_comp_mul_left_iff
        (Set.indicator (Set.Ioi 0) (fun s ↦ μ ({ω | s < d ω} ∩ A)))
        (by norm_num : (2⁻¹ : ℝ) ≠ 0)).mpr ((integrable_indicator_iff measurableSet_Ioi).mpr hd.2.1)
      have hind : ∀ (φ : Ω → ℝ),
          (fun t ↦ Set.indicator (Set.Ioi 0) (fun s ↦ μ ({ω | s < φ ω} ∩ A)) ((2⁻¹ : ℝ) * t)) =
          Set.indicator (Set.Ioi 0) (fun t ↦ μ ({ω | (2⁻¹ : ℝ) * t < φ ω} ∩ A)) := by
        intro φ; ext t
        by_cases ht : t ∈ Set.Ioi (0 : ℝ)
        · have hm : (2⁻¹ : ℝ) * t ∈ Set.Ioi (0 : ℝ) := by rwa [← hpre] at ht
          simp [ht, hm]
        · have hm : (2⁻¹ : ℝ) * t ∉ Set.Ioi (0 : ℝ) := fun h ↦ ht (by rwa [← hpre])
          simp [ht, hm]
      rw [hind g, integrable_indicator_iff measurableSet_Ioi] at hg'
      rw [hind d, integrable_indicator_iff measurableSet_Ioi] at hd'
      exact hg'.add hd'
    refine hscale.mono' (measurable_tailS hμ.toIsCapacity hA hgd_m).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (hμ.nonneg (measurableSet_gt_interS hA hgd_m t))]
    have hunion : {ω | t < g ω + d ω} ∩ A ⊆
        ({ω | (2⁻¹ : ℝ) * t < g ω} ∩ A) ∪ ({ω | (2⁻¹ : ℝ) * t < d ω} ∩ A) := fun ω ⟨hlt, ha⟩ ↦ by
      change t < g ω + d ω at hlt
      by_cases h1 : (2⁻¹ : ℝ) * t < g ω
      · exact Or.inl ⟨h1, ha⟩
      · right; refine ⟨?_, ha⟩; change (2⁻¹ : ℝ) * t < d ω; linarith
    have h1 := hμ.mono (measurableSet_gt_interS hA hgd_m t)
      ((measurableSet_gt_interS hA hg.1 ((2⁻¹ : ℝ) * t)).union
        (measurableSet_gt_interS hA hd.1 ((2⁻¹ : ℝ) * t))) hunion
    have h2 := hμ.toIsSubadditiveCapacity.union_le
      (measurableSet_gt_interS hA hg.1 ((2⁻¹ : ℝ) * t))
      (measurableSet_gt_interS hA hd.1 ((2⁻¹ : ℝ) * t))
    exact h1.trans h2
  · refine hg.2.2.neg.mono'
      ((measurable_tailS hμ.toIsCapacity hA hgd_m).sub_const (μ A)).aestronglyMeasurable ?_
    filter_upwards with t
    have h1 : μ ({ω | t < g ω + d ω} ∩ A) ≤ μ A :=
      hμ.mono (measurableSet_gt_interS hA hgd_m t) hA Set.inter_subset_right
    have h3 : μ ({ω | t < g ω} ∩ A) ≤ μ ({ω | t < g ω + d ω} ∩ A) :=
      hμ.mono (measurableSet_gt_interS hA hg.1 t) (measurableSet_gt_interS hA hgd_m t)
        fun ω ⟨ht, ha⟩ ↦ by
          change t < g ω at ht
          refine ⟨?_, ha⟩
          change t < g ω + d ω
          linarith [hd0 ω ha]
    rw [Real.norm_of_nonpos (sub_nonpos.mpr h1)]
    change -(μ ({ω | t < g ω + d ω} ∩ A) - μ A) ≤ -(μ ({ω | t < g ω} ∩ A) - μ A)
    linarith

/-- Uniform Choquet integral difference bound under a submodular capacity:
`|(C)∫_A f dμ - (C)∫_A g dμ| ≤ (C)∫_A |f - g| dμ`. -/
theorem abs_choquetSetIntegral_sub_le_of_integrable {μ : Set Ω → ℝ}
    (hμ : ProbabilityTheory.IsSubmodularCapacity μ) {A : Set Ω}
    (hA : MeasurableSet A) {f g : Ω → ℝ} (hf : ChoquetIntegrable μ A f)
    (hg : ChoquetIntegrable μ A g) (hd : ChoquetIntegrable μ A (fun ω ↦ |f ω - g ω|)) :
    |choquetSetIntegral μ A f - choquetSetIntegral μ A g| ≤
      choquetSetIntegral μ A (fun ω ↦ |f ω - g ω|) := by
  have hd0 : ∀ ω ∈ A, 0 ≤ |f ω - g ω| := fun _ _ ↦ abs_nonneg _
  have h1 : choquetSetIntegral μ A f ≤ choquetSetIntegral μ A g +
      choquetSetIntegral μ A (fun ω ↦ |f ω - g ω|) := by
    have hsum := choquetIntegrable_add_abs_diff hμ hA hg hd hd0
    have hle := choquetSetIntegral_add_le_of_integrable hμ hA hg hd hsum
    have hpt : ∀ ω ∈ A, f ω ≤ g ω + |f ω - g ω| := fun ω _ ↦ by
      linarith [le_abs_self (f ω - g ω)]
    exact (choquetSetIntegral_mono_of_integrable hμ.toIsCapacity hA hf hsum hpt).trans hle
  have h2 : choquetSetIntegral μ A g ≤ choquetSetIntegral μ A f +
      choquetSetIntegral μ A (fun ω ↦ |f ω - g ω|) := by
    have hsum := choquetIntegrable_add_abs_diff hμ hA hf hd hd0
    have hle := choquetSetIntegral_add_le_of_integrable hμ hA hf hd hsum
    have hpt : ∀ ω ∈ A, g ω ≤ f ω + |f ω - g ω| := fun ω _ ↦ by
      linarith [neg_le_abs (f ω - g ω)]
    exact (choquetSetIntegral_mono_of_integrable hμ.toIsCapacity hA hg hsum hpt).trans hle
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end ChoquetSubadditivity

end MeasureTheory

end
