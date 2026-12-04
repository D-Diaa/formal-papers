module

public import PaperLib.Probability.RandomAssignment.Wastlund.WeibullMatrix

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.CDF

/-!
# Weibull Distribution Identities and Matrix Splitting Laws

This module collects reusable distribution identities for `TauCeti.Probability.weibullMeasure` and
product measures on finite arrays:
1. `continuous_finset_sup'`: continuity of finite nonempty suprema.
2. `eq_weibullMeasure_of_Ioi`: uniqueness of `weibullMeasure k s` from survival probabilities.
3. `map_const_mul_weibullMeasure`, `map_rpow_inv_weibullMeasure_one`, `map_min_weibullMeasure`,
   `map_inf_weibullMeasure`, and `integral_weibullMeasure_le_two_mul`.
4. `map_pi_prod_pointwise` and `measurePreserving_transpose_pi`: generic product-measure lifting
   and transpose invariance.
5. `split3` and `measurePreserving_split3`: three-way independent Weibull matrix splitting for the
   Birkhoff upper bound.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped ENNReal

namespace ProbabilityTheory

public section

/-- Continuity of finite nonempty suprema of continuous real-valued functions. -/
lemma continuous_finset_sup' {ι α : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : α → ι → ℝ}
    (hf : ∀ j ∈ s, Continuous (fun a ↦ f a j)) :
    Continuous (fun a ↦ s.sup' hs (f a)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j =>
    simpa using hf j (Finset.mem_singleton_self j)
  | cons j t hjt ht ih =>
    have heq : (fun a ↦ (Finset.cons j t hjt).sup' (Finset.cons_nonempty hjt) (f a)) =
        fun a ↦ max (f a j) (t.sup' ht (f a)) := by
      ext a; exact Finset.sup'_cons ht (f a)
    rw [heq]
    exact (hf j (Finset.mem_cons_self j t)).max
      (ih fun k hk ↦ hf k (Finset.mem_cons_of_mem hk))

/-- Characterization of `TauCeti.Probability.weibullMeasure k s` by its upper tails on `(0, ∞)`
and vanishing mass on `(-∞, 0]`. -/
lemma eq_weibullMeasure_of_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ] {k s : ℝ}
    (hk : 0 < k) (hs : 0 < s) (hzero : μ (Iic 0) = 0)
    (hIoi : ∀ x : ℝ, 0 < x → μ.real (Ioi x) = exp (-(x / s) ^ k)) :
    μ = TauCeti.Probability.weibullMeasure k s := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure k s) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hk hs
  apply Measure.eq_of_cdf
  ext x
  rw [cdf_eq_real, TauCeti.Probability.cdf_weibullMeasure_eq hk hs]
  split_ifs with hx
  · have hsub : Iic x ⊆ Iic 0 := Iic_subset_Iic.mpr hx
    rw [measureReal_def, measure_mono_null hsub hzero, ENNReal.toReal_zero]
  · rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
      hIoi x (not_le.mp hx)]

/-- Scaling a `Weibull(d, 1)` variable by `c > 0` yields `Weibull(d, c)`. -/
lemma map_const_mul_weibullMeasure {d c : ℝ} (hd : 0 < d) (hc : 0 < c) :
    (TauCeti.Probability.weibullMeasure d 1).map (fun x : ℝ ↦ c * x) =
      TauCeti.Probability.weibullMeasure d c := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd one_pos
  have hm : Measurable (fun x : ℝ ↦ c * x) := measurable_const.mul measurable_id
  let _ : IsProbabilityMeasure
      ((TauCeti.Probability.weibullMeasure d 1).map (fun x : ℝ ↦ c * x)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine eq_weibullMeasure_of_Ioi hd hc ?_ ?_
  · rw [Measure.map_apply hm measurableSet_Iic]
    have hpre : (fun x : ℝ ↦ c * x) ⁻¹' Iic 0 = Iic 0 := by
      ext x
      simp only [mem_preimage, mem_Iic]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hc.le h⟩
    rw [hpre, TauCeti.Probability.weibullMeasure_Iic_zero]
  · intro x hx
    rw [map_measureReal_apply hm measurableSet_Ioi]
    have hpre : (fun y : ℝ ↦ c * y) ⁻¹' Ioi x = Ioi (x / c) := by
      ext y
      simp only [mem_preimage, mem_Ioi, div_lt_iff₀ hc, mul_comm y c]
    rw [hpre, TauCeti.Probability.measureReal_Ioi_weibullMeasure hd one_pos (div_pos hx hc),
      div_one]

/-- Raising a `Weibull(1, 1)` variable to the power `1 / d` yields `Weibull(d, 1)`. -/
lemma map_rpow_inv_weibullMeasure_one {d : ℝ} (hd : 0 < d) :
    (TauCeti.Probability.weibullMeasure 1 1).map (fun x : ℝ ↦ x ^ (1 / d)) =
      TauCeti.Probability.weibullMeasure d 1 := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure 1 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure one_pos one_pos
  have hm : Measurable (fun x : ℝ ↦ x ^ (1 / d)) := measurable_id.pow_const _
  let _ : IsProbabilityMeasure
      ((TauCeti.Probability.weibullMeasure 1 1).map (fun x : ℝ ↦ x ^ (1 / d))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine eq_weibullMeasure_of_Ioi hd one_pos ?_ ?_
  · rw [Measure.map_apply hm measurableSet_Iic]
    refine measure_mono_null (fun y hy ↦ ?_) (TauCeti.Probability.weibullMeasure_Iic_zero 1 1)
    simp only [mem_preimage, mem_Iic] at hy ⊢
    by_contra hpos
    exact absurd (rpow_pos_of_pos (not_le.mp hpos) (1 / d)) (not_lt.mpr hy)
  · intro x hx
    rw [map_measureReal_apply hm measurableSet_Ioi]
    have hae : ((fun y : ℝ ↦ y ^ (1 / d)) ⁻¹' Ioi x : Set ℝ) =ᵐ[
        TauCeti.Probability.weibullMeasure 1 1] Ioi (x ^ d) := by
      filter_upwards [TauCeti.Probability.ae_pos_weibullMeasure 1 1] with y hy
      simp only [mem_preimage, mem_Ioi]
      constructor
      · intro h
        have h1 := rpow_lt_rpow hx.le h hd
        rwa [← rpow_mul hy.le, one_div_mul_cancel hd.ne', rpow_one] at h1
      · intro h
        have h1 := rpow_lt_rpow (rpow_nonneg hx.le d) h (one_div_pos.mpr hd)
        rwa [← rpow_mul hx.le, mul_one_div_cancel hd.ne', rpow_one] at h1
    rw [measureReal_congr hae,
      TauCeti.Probability.measureReal_Ioi_weibullMeasure one_pos one_pos (rpow_pos_of_pos hx d),
      div_one, div_one, rpow_one]

/-- Minimum of two independent `Weibull(d, s₁)` and `Weibull(d, s₂)` variables is `Weibull(d, s)`
when `s₁ ^ (-d) + s₂ ^ (-d) = s ^ (-d)`. -/
lemma map_min_weibullMeasure {d s₁ s₂ s : ℝ} (hd : 0 < d) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hs : 0 < s) (hsum : s₁ ^ (-d) + s₂ ^ (-d) = s ^ (-d)) :
    ((TauCeti.Probability.weibullMeasure d s₁).prod
        (TauCeti.Probability.weibullMeasure d s₂)).map (fun p : ℝ × ℝ ↦ min p.1 p.2) =
      TauCeti.Probability.weibullMeasure d s := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d s₁) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd hs₁
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d s₂) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd hs₂
  have hm : Measurable (fun p : ℝ × ℝ ↦ min p.1 p.2) := measurable_fst.min measurable_snd
  let _ : IsProbabilityMeasure (((TauCeti.Probability.weibullMeasure d s₁).prod
      (TauCeti.Probability.weibullMeasure d s₂)).map (fun p : ℝ × ℝ ↦ min p.1 p.2)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine eq_weibullMeasure_of_Ioi hd hs ?_ ?_
  · rw [Measure.map_apply hm measurableSet_Iic]
    have hsub : (fun p : ℝ × ℝ ↦ min p.1 p.2) ⁻¹' Iic 0 ⊆
        (Iic 0 ×ˢ univ) ∪ (univ ×ˢ Iic 0) := by
      rintro ⟨a, b⟩ hab
      simp only [mem_preimage, mem_Iic, min_le_iff] at hab
      rcases hab with ha | hb
      · exact Or.inl ⟨ha, trivial⟩
      · exact Or.inr ⟨trivial, hb⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod, TauCeti.Probability.weibullMeasure_Iic_zero, zero_mul]
    · rw [Measure.prod_prod, TauCeti.Probability.weibullMeasure_Iic_zero, mul_zero]
  · intro x hx
    rw [map_measureReal_apply hm measurableSet_Ioi]
    have hpre : (fun p : ℝ × ℝ ↦ min p.1 p.2) ⁻¹' Ioi x = Ioi x ×ˢ Ioi x := by
      ext ⟨a, b⟩
      simp only [mem_preimage, mem_Ioi, lt_min_iff, mem_prod]
    rw [hpre, measureReal_prod_prod,
      TauCeti.Probability.measureReal_Ioi_weibullMeasure hd hs₁ hx,
      TauCeti.Probability.measureReal_Ioi_weibullMeasure hd hs₂ hx, ← Real.exp_add]
    congr 1
    have hpow : ∀ t : ℝ, 0 < t → (x / t) ^ d = x ^ d * t ^ (-d) := fun t ht ↦ by
      rw [div_rpow hx.le ht.le, rpow_neg ht.le, div_eq_mul_inv]
    rw [hpow s₁ hs₁, hpow s₂ hs₂, hpow s hs]
    linarith [congrArg (fun u ↦ x ^ d * u) hsum]

/-- Minimum over a nonempty subset `S` of i.i.d. `Weibull(d, s)` variables has law
`Weibull(d, s / |S| ^ (1 / d))`. -/
lemma map_inf_weibullMeasure {ι : Type*} [Fintype ι]
    {d s : ℝ} (hd : 0 < d) (hs : 0 < s) {S : Finset ι} (hS : S.Nonempty) :
    (Measure.pi fun _ : ι ↦ TauCeti.Probability.weibullMeasure d s).map
        (fun v : ι → ℝ ↦ S.inf' hS v) =
      TauCeti.Probability.weibullMeasure d (s / (S.card : ℝ) ^ (1 / d)) := by
  classical
  let _ : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d s) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd hs
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hs'_pos : 0 < s / (S.card : ℝ) ^ (1 / d) :=
    div_pos hs (rpow_pos_of_pos hcard_pos _)
  have hm : Measurable (fun v : ι → ℝ ↦ S.inf' hS v) :=
    (continuous_finset_inf' hS (f := fun (v : ι → ℝ) (i : ι) ↦ v i)
      fun i _ ↦ continuous_apply i).measurable
  let _ : IsProbabilityMeasure
      ((Measure.pi fun _ : ι ↦ TauCeti.Probability.weibullMeasure d s).map
        (fun v : ι → ℝ ↦ S.inf' hS v)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine eq_weibullMeasure_of_Ioi hd hs'_pos ?_ ?_
  · rw [Measure.map_apply hm measurableSet_Iic]
    have hsub : (fun v : ι → ℝ ↦ S.inf' hS v) ⁻¹' Iic 0 ⊆ ⋃ i ∈ S, {v : ι → ℝ | v i ≤ 0} := by
      intro v hv
      simp only [mem_preimage, mem_Iic, Finset.inf'_le_iff] at hv
      obtain ⟨i, hi, hvi⟩ := hv
      exact mem_biUnion hi hvi
    refine measure_mono_null hsub ((measure_biUnion_null_iff S.countable_toSet).mpr fun i _ ↦ ?_)
    have hev := measurePreserving_eval (fun _ : ι ↦ TauCeti.Probability.weibullMeasure d s) i
    have hpre : {v : ι → ℝ | v i ≤ 0} = (fun v : ι → ℝ ↦ v i) ⁻¹' Iic 0 := rfl
    rw [hpre, hev.measure_preimage measurableSet_Iic.nullMeasurableSet,
      TauCeti.Probability.weibullMeasure_Iic_zero]
  · intro x hx
    rw [map_measureReal_apply hm measurableSet_Ioi]
    have hpre : (fun v : ι → ℝ ↦ S.inf' hS v) ⁻¹' Ioi x =
        Set.univ.pi (fun i : ι ↦ if i ∈ S then Ioi x else Set.univ) := by
      ext v
      simp only [mem_preimage, mem_Ioi, Finset.lt_inf'_iff, Set.mem_univ_pi]
      constructor
      · intro h i
        split_ifs with hi
        · exact h i hi
        · trivial
      · intro h i hi
        have := h i
        rwa [ite_eq_left hi] at this
    rw [hpre, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    have hprod : ∏ i : ι, ((TauCeti.Probability.weibullMeasure d s)
        (if i ∈ S then Ioi x else Set.univ)).toReal =
        (exp (-(x / s) ^ d)) ^ S.card := by
      have hite : ∀ i : ι, ((TauCeti.Probability.weibullMeasure d s)
          (if i ∈ S then Ioi x else Set.univ)).toReal =
          if i ∈ S then exp (-(x / s) ^ d) else 1 := fun i ↦ by
        split_ifs with hi
        · rw [← measureReal_def, TauCeti.Probability.measureReal_Ioi_weibullMeasure hd hs hx]
        · rw [measure_univ, ENNReal.toReal_one]
      simp_rw [hite, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    rw [hprod, ← Real.exp_nat_mul]
    congr 1
    have hdenom : (s / (S.card : ℝ) ^ (1 / d)) ^ d = s ^ d / (S.card : ℝ) := by
      rw [div_rpow hs.le (rpow_nonneg hcard_pos.le _), ← rpow_mul hcard_pos.le,
        one_div_mul_cancel hd.ne', rpow_one]
    rw [div_rpow hx.le hs'_pos.le, div_rpow hx.le hs.le, hdenom]
    field_simp [hcard_pos.ne', (rpow_pos_of_pos hs d).ne']

/-- Elementary bound `∫ y, y ∂weibullMeasure d s ≤ 2 * s` for `d ≥ 1` and `s > 0`,
avoiding any upper estimate on `Real.Gamma (1 + 1 / d)`. -/
lemma integral_weibullMeasure_le_two_mul {d s : ℝ} (hd : 1 ≤ d) (hs : 0 < s) :
    ∫ y : ℝ, y ∂TauCeti.Probability.weibullMeasure d s ≤ 2 * s := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  let μ := TauCeti.Probability.weibullMeasure d s
  let _ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd_pos hs
  have hint1 : Integrable (fun y : ℝ ↦ y) μ := by
    simpa only [pow_one] using TauCeti.Probability.integrable_pow_weibullMeasure d s 1
  have hintd : Integrable (fun y : ℝ ↦ y ^ d) μ :=
    (TauCeti.Probability.integrable_rpow_weibullMeasure_iff hd_pos hs d).mpr (by linarith)
  have hint_rhs : Integrable (fun y : ℝ ↦ s + s ^ (1 - d) * y ^ d) μ :=
    (integrable_const s).add (hintd.const_mul _)
  have hpt : ∀ᵐ y ∂μ, y ≤ s + s ^ (1 - d) * y ^ d := by
    filter_upwards [TauCeti.Probability.ae_pos_weibullMeasure d s] with y hy
    by_cases hys : y ≤ s
    · have hnonneg : 0 ≤ s ^ (1 - d) * y ^ d :=
        mul_nonneg (rpow_nonneg hs.le _) (rpow_nonneg hy.le _)
      linarith
    · push Not at hys
      have hu1 : 1 ≤ y / s := (one_le_div hs).mpr hys.le
      have hpow : y / s ≤ (y / s) ^ d := by
        simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hu1 hd
      have hmul := mul_le_mul_of_nonneg_left hpow hs.le
      have hlhs : s * (y / s) = y := mul_div_cancel₀ y hs.ne'
      have hrhs : s * (y / s) ^ d = s ^ (1 - d) * y ^ d := by
        rw [div_rpow hy.le hs.le, rpow_sub hs, rpow_one]
        ring
      rw [hlhs, hrhs] at hmul
      linarith
  have hle := integral_mono_ae hint1 hint_rhs hpt
  rw [integral_add (integrable_const s) (hintd.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul,
    TauCeti.Probability.integral_rpow_weibullMeasure hd_pos hs (by linarith)] at hle
  have hg : Real.Gamma (1 + d / d) = 1 := by
    rw [div_self hd_pos.ne', show (1 : ℝ) + 1 = 1 + 1 from rfl,
      Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hspow : s ^ (1 - d) * (s ^ d * 1) = s := by
    rw [mul_one, ← rpow_add hs, sub_add_cancel, rpow_one]
  rw [hg, hspow] at hle
  linarith

/-- Pointwise lifting of a binary map `(a, b) ↦ g (a, b)` to product measures on `ι → _`. -/
lemma map_pi_prod_pointwise {ι α β γ : Type*} [Fintype ι] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    {g : α × β → γ} (hg_meas : Measurable g) (hg_map : (μ.prod ν).map g = ρ) :
    ((Measure.pi fun _ : ι ↦ μ).prod (Measure.pi fun _ : ι ↦ ν)).map
      (fun p i ↦ g (p.1 i, p.2 i)) = Measure.pi fun _ : ι ↦ ρ := by
  have h1 := (measurePreserving_arrowProdEquivProdArrow α β ι
    (fun _ ↦ μ) (fun _ ↦ ν)).symm
  have h2 := measurePreserving_pi (fun _ : ι ↦ μ.prod ν) (fun _ : ι ↦ ρ)
    (fun _ ↦ ⟨hg_meas, hg_map⟩)
  exact (h2.comp h1).map_eq

/-- Matrix transposition preserves any i.i.d. product matrix measure on `Fin N → Fin N → ℝ`. -/
lemma measurePreserving_transpose_pi (μ : Measure ℝ) [IsProbabilityMeasure μ] (N : ℕ) :
    MeasurePreserving (fun (E : Fin N → Fin N → ℝ) i j ↦ E j i)
      (Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin N ↦ μ)
      (Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin N ↦ μ) := by
  have hunc : MeasurePreserving (fun (E : Fin N → Fin N → ℝ) (p : Fin N × Fin N) ↦ E p.1 p.2)
      (Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin N ↦ μ)
      (Measure.pi fun _ : Fin N × Fin N ↦ μ) := by
    have hm : Measurable (fun (E : Fin N → Fin N → ℝ) (p : Fin N × Fin N) ↦ E p.1 p.2) :=
      Measurable.of_eval fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
    refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    have hpre : (fun (E : Fin N → Fin N → ℝ) (p : Fin N × Fin N) ↦ E p.1 p.2) ⁻¹'
        Set.univ.pi s = Set.univ.pi (fun i ↦ Set.univ.pi fun j ↦ s (i, j)) := by
      ext E
      simp only [mem_preimage, mem_univ_pi, Prod.forall]
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : Fin N × Fin N ↦ μ (s p))).symm
  set u : (Fin N → Fin N → ℝ) ≃ᵐ (Fin N × Fin N → ℝ) :=
    { toFun := fun E p ↦ E p.1 p.2
      invFun := fun Y i j ↦ Y (i, j)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := hunc.measurable
      measurable_invFun := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
        measurable_pi_apply (i, j) }
  have hswap := measurePreserving_piCongrLeft (fun _ : Fin N × Fin N ↦ μ)
    (Equiv.prodComm (Fin N) (Fin N))
  have hsymm : MeasurePreserving u.symm (Measure.pi fun _ : Fin N × Fin N ↦ μ)
      (Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin N ↦ μ) := hunc.symm u
  exact (hsymm.comp hswap).comp hunc

/-- Three-way scaled-minimum combination of independent `Weibull(d, 1)` matrices with rates
`(1 - 2ρ, ρ, ρ)`. -/
noncomputable def split3 (d ρ : ℝ) (n : ℕ)
    (q : (Fin n → Fin n → ℝ) × ((Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)))
    (i j : Fin n) : ℝ :=
  min ((1 - 2 * ρ) ^ (-(1 / d)) * q.1 i j)
    (min (ρ ^ (-(1 / d)) * q.2.1 i j) (ρ ^ (-(1 / d)) * q.2.2 i j))

@[simp] lemma split3_apply (d ρ : ℝ) (n : ℕ)
    (q : (Fin n → Fin n → ℝ) × ((Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ)))
    (i j : Fin n) :
    split3 d ρ n q i j =
      min ((1 - 2 * ρ) ^ (-(1 / d)) * q.1 i j)
        (min (ρ ^ (-(1 / d)) * q.2.1 i j) (ρ ^ (-(1 / d)) * q.2.2 i j)) := by
  unfold split3; rfl

/-- Three-way independent Weibull splitting preserves `weibullMatrixMeasure d n`. -/
lemma measurePreserving_split3 {d ρ : ℝ} (hd : 0 < d) (hρ0 : 0 < ρ) (hρ4 : ρ < 1 / 4) (n : ℕ) :
    MeasurePreserving (split3 d ρ n)
      ((weibullMatrixMeasure d n).prod
        ((weibullMatrixMeasure d n).prod (weibullMatrixMeasure d n)))
      (weibullMatrixMeasure d n) := by
  have h12ρ : 0 < 1 - 2 * ρ := by linarith
  set c₁ : ℝ := (1 - 2 * ρ) ^ (-(1 / d))
  set c₂ : ℝ := ρ ^ (-(1 / d))
  set c₂₃ : ℝ := (2 * ρ) ^ (-(1 / d))
  have hc₁ : 0 < c₁ := rpow_pos_of_pos h12ρ _
  have hc₂ : 0 < c₂ := rpow_pos_of_pos hρ0 _
  have hc₂₃ : 0 < c₂₃ := rpow_pos_of_pos (by positivity) _
  let μ₁ := TauCeti.Probability.weibullMeasure d 1
  let μ₂₃ := TauCeti.Probability.weibullMeasure d c₂₃
  let _ : IsProbabilityMeasure μ₁ :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd one_pos
  let _ : IsProbabilityMeasure μ₂₃ :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd hc₂₃
  let _ : IsProbabilityMeasure (weibullRowMeasure d n) :=
    isProbabilityMeasure_weibullRowMeasure hd n
  let _ : IsProbabilityMeasure (weibullMatrixMeasure d n) :=
    isProbabilityMeasure_weibullMatrixMeasure hd n
  let _ : IsProbabilityMeasure (Measure.pi fun _ : Fin n ↦ μ₂₃) := inferInstance
  have hpow_neg : ∀ {r : ℝ}, 0 < r → (r ^ (-(1 / d))) ^ (-d) = r := fun {r} hr ↦ by
    rw [← rpow_mul hr.le, neg_mul_neg, one_div_mul_cancel hd.ne', rpow_one]
  have hsc23 : (μ₁.prod μ₁).map (fun p : ℝ × ℝ ↦ min (c₂ * p.1) (c₂ * p.2)) = μ₂₃ := by
    have hm1 : MeasurePreserving (fun x : ℝ ↦ c₂ * x) μ₁
        (TauCeti.Probability.weibullMeasure d c₂) :=
      ⟨measurable_const.mul measurable_id, map_const_mul_weibullMeasure hd hc₂⟩
    have hmin : MeasurePreserving (fun p : ℝ × ℝ ↦ min p.1 p.2)
        ((TauCeti.Probability.weibullMeasure d c₂).prod
          (TauCeti.Probability.weibullMeasure d c₂)) μ₂₃ :=
      ⟨measurable_fst.min measurable_snd, map_min_weibullMeasure hd hc₂ hc₂ hc₂₃
        (by rw [hpow_neg hρ0, hpow_neg (by positivity : 0 < 2 * ρ)]; ring)⟩
    exact (hmin.comp (hm1.prod hm1)).map_eq
  have hsc1 : (μ₁.prod μ₂₃).map (fun p : ℝ × ℝ ↦ min (c₁ * p.1) p.2) = μ₁ := by
    have hm1 : MeasurePreserving (fun x : ℝ ↦ c₁ * x) μ₁
        (TauCeti.Probability.weibullMeasure d c₁) :=
      ⟨measurable_const.mul measurable_id, map_const_mul_weibullMeasure hd hc₁⟩
    have hmin : MeasurePreserving (fun p : ℝ × ℝ ↦ min p.1 p.2)
        ((TauCeti.Probability.weibullMeasure d c₁).prod μ₂₃) μ₁ :=
      ⟨measurable_fst.min measurable_snd, map_min_weibullMeasure hd hc₁ hc₂₃ one_pos
        (by rw [hpow_neg h12ρ, hpow_neg (by positivity : 0 < 2 * ρ), one_rpow]; ring)⟩
    exact (hmin.comp (hm1.prod (MeasurePreserving.id μ₂₃))).map_eq
  have hrow23_meas : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ fun j : Fin n ↦
      min (c₂ * p.1 j) (c₂ * p.2 j)) :=
    Measurable.of_eval fun j ↦
      (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).min
        (measurable_const.mul ((measurable_pi_apply j).comp measurable_snd))
  have hrow23 := map_pi_prod_pointwise (ι := Fin n) μ₁ μ₁ μ₂₃
    ((measurable_const.mul measurable_fst).min (measurable_const.mul measurable_snd)) hsc23
  have hmat23_meas : Measurable (fun p : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) ↦
      fun i j : Fin n ↦ min (c₂ * p.1 i j) (c₂ * p.2 i j)) := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    have h1 : Measurable (fun p : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) ↦ p.1 i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)
    have h2 : Measurable (fun p : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) ↦ p.2 i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
    exact (measurable_const.mul h1).min (measurable_const.mul h2)
  have hmat23 : MeasurePreserving
      (fun p : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) ↦
        fun i j : Fin n ↦ min (c₂ * p.1 i j) (c₂ * p.2 i j))
      ((weibullMatrixMeasure d n).prod (weibullMatrixMeasure d n))
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ μ₂₃) :=
    ⟨hmat23_meas, map_pi_prod_pointwise (ι := Fin n) (weibullRowMeasure d n) (weibullRowMeasure d n)
      (Measure.pi fun _ : Fin n ↦ μ₂₃) hrow23_meas hrow23⟩
  have hrow1_meas : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ fun j : Fin n ↦
      min (c₁ * p.1 j) (p.2 j)) :=
    Measurable.of_eval fun j ↦
      (measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).min
        ((measurable_pi_apply j).comp measurable_snd)
  have hrow1 := map_pi_prod_pointwise (ι := Fin n) μ₁ μ₂₃ μ₁
    ((measurable_const.mul measurable_fst).min measurable_snd) hsc1
  have hmat1_meas : Measurable (fun p : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) ↦
      fun i j : Fin n ↦ min (c₁ * p.1 i j) (p.2 i j)) := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    have h1 : Measurable (fun p : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) ↦ p.1 i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)
    have h2 : Measurable (fun p : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) ↦ p.2 i j) :=
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
    exact (measurable_const.mul h1).min h2
  have hmat1 : MeasurePreserving
      (fun p : (Fin n → Fin n → ℝ) × (Fin n → Fin n → ℝ) ↦
        fun i j : Fin n ↦ min (c₁ * p.1 i j) (p.2 i j))
      ((weibullMatrixMeasure d n).prod
        (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin n ↦ μ₂₃))
      (weibullMatrixMeasure d n) :=
    ⟨hmat1_meas, map_pi_prod_pointwise (ι := Fin n) (weibullRowMeasure d n)
      (Measure.pi fun _ : Fin n ↦ μ₂₃) (weibullRowMeasure d n) hrow1_meas hrow1⟩
  exact hmat1.comp ((MeasurePreserving.id (weibullMatrixMeasure d n)).prod hmat23)

end

end ProbabilityTheory
