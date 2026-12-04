module

public import PaperLib.Probability.ConvexOrder.IntegratedSurvival

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv

/-!
# Constructive Separation Theorems for Increasing Convex Stochastic Order

Constructive measure-level separation theorems characterizing the one-dimensional increasing convex
stochastic order `IsIncreasingConvexOrder` via intermediate probability laws combining first-order
stochastic dominance `IsStochasticallyDominated` and the convex order `ConvexOrder` in both orders:
`μ ≼_st η ≼_cx ν` and `μ ≼_cx η ≼_st ν`. Both necessity directions are proved constructively by
building an explicit stop-loss transform `Ψ` and applying `IsStopLossTransform.measure` from
`PaperLib.Probability.ConvexOrder.IntegratedSurvival`.

## Main declarations

* `ProbabilityTheory.exists_isStochasticallyDominated_convexOrder_iff_isIncreasingConvexOrder`:
  characterization of `IsIncreasingConvexOrder μ ν` via an intermediate probability measure `η`
  satisfying `IsStochasticallyDominated μ η ∧ ConvexOrder η ν`.
* `ProbabilityTheory.exists_convexOrder_isStochasticallyDominated_iff_isIncreasingConvexOrder`:
  characterization of `IsIncreasingConvexOrder μ ν` via an intermediate probability measure `η`
  satisfying `ConvexOrder μ η ∧ IsStochasticallyDominated η ν`, constructed via finite essential
  infimum tangent interpolation (including the boundary case `callPriceMeasure μ x₀ = 0`) and
  infinite essential infimum positive-part integral smoothing.
* `ProbabilityTheory.tfae_isIncreasingConvexOrder_separation`: three-way equivalence combining
  `IsIncreasingConvexOrder` with both `st`/`cx` and `cx`/`st` separations.
* `ProbabilityTheory.exists_strict_isIncreasingConvexOrder_separation`,
  `ProbabilityTheory.exists_not_isIncreasingConvexOrder_separation`: non-vacuity witness where
  neither `IsStochasticallyDominated` nor `ConvexOrder` holds directly (forcing `η ≠ μ` and
  `η ≠ ν`), together with a non-tautology witness.
-/

public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Private convex-analytic gluing and stop-loss helpers -/

section Helpers

private lemma antitone_ite_lt {f₁ f₂ : ℝ → ℝ} {a : ℝ} (h₁ : Antitone f₁) (h₂ : Antitone f₂)
    (heq : f₁ a = f₂ a) : Antitone (fun x ↦ if x < a then f₁ x else f₂ x) := by
  intro x y hxy
  dsimp only
  by_cases hx : x < a <;> by_cases hy : y < a <;> simp only [hx, hy, ↓reduceIte]
  · exact h₁ hxy
  · have h₁x : f₁ a ≤ f₁ x := h₁ hx.le
    have h₂y : f₂ y ≤ f₂ a := h₂ (not_lt.mp hy)
    linarith
  · linarith [not_lt.mp hx]
  · exact h₂ hxy

private lemma convexOn_ite_lt {f₁ f₂ : ℝ → ℝ} {a s : ℝ}
    (h₁ : ConvexOn ℝ Set.univ f₁) (h₂ : ConvexOn ℝ Set.univ f₂) (heq : f₁ a = f₂ a)
    (hs₁ : ∀ x ≤ a, f₁ a + s * (x - a) ≤ f₁ x)
    (hs₂ : ∀ y ≥ a, f₂ a + s * (y - a) ≤ f₂ y) :
    ConvexOn ℝ Set.univ (fun x ↦ if x < a then f₁ x else f₂ x) := by
  set f : ℝ → ℝ := fun x ↦ if x < a then f₁ x else f₂ x
  have hfeq₁ : ∀ x ≤ a, f x = f₁ x := fun x hx ↦ by
    rcases hx.lt_or_eq with hlt | rfl
    · simp [f, hlt]
    · simp [f, heq]
  have hfeq₂ : ∀ x ≥ a, f x = f₂ x := fun x hx ↦ by simp [f, not_lt.mpr hx]
  have hsl₁ : ∀ {x y : ℝ}, x < y → y ≤ a → (f₁ y - f₁ x) / (y - x) ≤ s := fun {x y} hxy hya ↦ by
    rcases hya.lt_or_eq with hlt | rfl
    · have hsec := h₁.secant_mono (a := y) (x := x) (y := a) trivial trivial trivial
        hxy.ne hlt.ne' (hxy.trans hlt).le
      have hya' : (f₁ a - f₁ y) / (a - y) ≤ s := by
        rw [div_le_iff₀ (sub_pos.mpr hlt)]
        linarith [hs₁ y hya]
      have hxy_eq : (f₁ x - f₁ y) / (x - y) = (f₁ y - f₁ x) / (y - x) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
      linarith
    · rw [div_le_iff₀ (sub_pos.mpr hxy)]
      linarith [hs₁ x hxy.le]
  have hsl₂ : ∀ {y z : ℝ}, a ≤ y → y < z → s ≤ (f₂ z - f₂ y) / (z - y) := fun {y z} hay hyz ↦ by
    rcases hay.lt_or_eq with hlt | rfl
    · have hsec := h₂.secant_mono (a := y) (x := a) (y := z) trivial trivial trivial
        hlt.ne hyz.ne' (hlt.trans hyz).le
      have hay' : s ≤ (f₂ y - f₂ a) / (y - a) := by
        rw [le_div_iff₀ (sub_pos.mpr hlt)]
        linarith [hs₂ y hay]
      have hay_eq : (f₂ a - f₂ y) / (a - y) = (f₂ y - f₂ a) / (y - a) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
      linarith
    · rw [le_div_iff₀ (sub_pos.mpr hyz)]
      linarith [hs₂ z hyz.le]
  refine convexOn_of_slope_mono_adjacent convex_univ fun {x y z} _ _ hxy hyz ↦ ?_
  rcases le_or_gt z a with hza | haz
  · rw [hfeq₁ x (hxy.le.trans (hyz.le.trans hza)), hfeq₁ y (hyz.le.trans hza), hfeq₁ z hza]
    have hsec := h₁.secant_mono (a := y) (x := x) (y := z) trivial trivial trivial
      hxy.ne hyz.ne' (hxy.trans hyz).le
    rwa [show (f₁ x - f₁ y) / (x - y) = (f₁ y - f₁ x) / (y - x) by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]] at hsec
  · rcases le_or_gt a x with hax | hxa
    · rw [hfeq₂ x hax, hfeq₂ y (hax.trans hxy.le), hfeq₂ z (hax.trans (hxy.trans hyz).le)]
      have hsec := h₂.secant_mono (a := y) (x := x) (y := z) trivial trivial trivial
        hxy.ne hyz.ne' (hxy.trans hyz).le
      rwa [show (f₂ x - f₂ y) / (x - y) = (f₂ y - f₂ x) / (y - x) by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]] at hsec
    · rcases le_or_gt y a with hya | hay
      · rw [hfeq₁ x (hxy.le.trans hya), hfeq₁ y hya, hfeq₂ z haz.le]
        set m := (f₁ y - f₁ x) / (y - x)
        have hms : m ≤ s := hsl₁ hxy hya
        have h1 : f₂ z - f₁ a ≥ s * (z - a) := by linarith [hs₂ z haz.le, heq]
        have h2 : f₁ a - f₁ y ≥ m * (a - y) := by
          rcases hya.lt_or_eq with hlt | rfl
          · have hsec := h₁.secant_mono (a := y) (x := x) (y := a) trivial trivial trivial
              hxy.ne hlt.ne' (hxy.trans hlt).le
            rw [show (f₁ x - f₁ y) / (x - y) = m by
              simp only [m]; rw [← neg_div_neg_eq, neg_sub, neg_sub]] at hsec
            exact (le_div_iff₀ (sub_pos.mpr hlt)).mp hsec
          · simp
        rw [le_div_iff₀ (sub_pos.mpr hyz)]
        nlinarith [sub_pos.mpr haz, sub_nonneg.mpr hya]
      · rw [hfeq₁ x hxa.le, hfeq₂ y hay.le, hfeq₂ z (hay.trans hyz).le]
        set m := (f₂ z - f₂ y) / (z - y)
        have hsm : s ≤ m := hsl₂ hay.le hyz
        have h1 : f₁ a - f₁ x ≤ s * (a - x) := by linarith [hs₁ x hxa.le]
        have h2 : f₂ y - f₂ a ≤ m * (y - a) := by
          have hsec := h₂.secant_mono (a := y) (x := a) (y := z) trivial trivial trivial
            hay.ne hyz.ne' (hay.trans hyz).le
          rw [show (f₂ a - f₂ y) / (a - y) = (f₂ y - f₂ a) / (y - a) by
            rw [← neg_div_neg_eq, neg_sub, neg_sub]] at hsec
          exact (div_le_iff₀ (sub_pos.mpr hay)).mp hsec
        rw [div_le_iff₀ (sub_pos.mpr hxy)]
        nlinarith [sub_pos.mpr hxa, sub_pos.mpr hay, heq]

private lemma hasDerivWithinAt_ite_lt_Ioi {f₁ f₂ : ℝ → ℝ} {a x d₁ d₂ : ℝ}
    (h₁ : x < a → HasDerivWithinAt f₁ d₁ (Set.Ioi x) x)
    (h₂ : a ≤ x → HasDerivWithinAt f₂ d₂ (Set.Ioi x) x) :
    HasDerivWithinAt (fun z ↦ if z < a then f₁ z else f₂ z)
      (if x < a then d₁ else d₂) (Set.Ioi x) x := by
  split_ifs with hxa
  · refine (h₁ hxa).congr_of_eventuallyEq ?_ (by simp [hxa])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hxa)] with z (hz : z < a)
    simp [hz]
  · have hax : a ≤ x := not_lt.mp hxa
    refine (h₂ hax).congr_of_eventuallyEq ?_ (by simp [hxa])
    filter_upwards [self_mem_nhdsWithin] with z (hz : x < z)
    simp [not_lt.mpr (hax.trans hz.le)]

private lemma convexOn_support_le_of_hasDerivWithinAt_Ioi {f : ℝ → ℝ} {a d : ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hd : HasDerivWithinAt f d (Set.Ioi a) a) :
    ∀ y : ℝ, f a + d * (y - a) ≤ f y := by
  have hd_eq : derivWithin f (Set.Ioi a) a = d := hd.derivWithin (uniqueDiffWithinAt_Ioi a)
  intro y
  rcases lt_trichotomy y a with hya | rfl | hay
  · have hsl := (hf.slope_le_leftDeriv_of_mem_interior trivial (by simp) hya).trans
      (hf.leftDeriv_le_rightDeriv_of_mem_interior (by simp))
    rw [hd_eq, slope_def_field, div_le_iff₀ (sub_pos.mpr hya)] at hsl
    linarith
  · simp
  · have hsl := hf.rightDeriv_le_slope_of_mem_interior (x := a) (y := y) (by simp) trivial hay
    rw [hd_eq, slope_def_field, le_div_iff₀ (sub_pos.mpr hay)] at hsl
    linarith

private lemma isStochasticallyDominated_of_survivalFun_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ x : ℝ, survivalFun μ x ≤ survivalFun ν x) : IsStochasticallyDominated μ ν :=
  (isStochasticallyDominated_iff_cdf_le μ ν).mpr fun x ↦ by
    have hx := h x
    rw [survivalFun_def, survivalFun_def] at hx
    linarith

private lemma callPriceMeasure_sub_eq_setIntegral_survivalFun {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {a b : ℝ} (hab : a ≤ b) :
    callPriceMeasure μ a - callPriceMeasure μ b = ∫ t in Set.Ioc a b, survivalFun μ t := by
  rw [callPriceMeasure_eq_setIntegral_survivalFun hμ a,
    callPriceMeasure_eq_setIntegral_survivalFun hμ b, ← Set.Ioc_union_Ioi_eq_Ioi hab,
    setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (integrableOn_survivalFun_Ioc μ a b) (integrableOn_survivalFun_Ioi hμ b),
    add_sub_cancel_right]

private lemma monotone_add_callPriceMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) : Monotone (fun x : ℝ ↦ x + callPriceMeasure μ x) := by
  intro a b hab
  dsimp only
  have hsub := callPriceMeasure_sub_eq_setIntegral_survivalFun hμ hab
  have hle : ∫ t in Set.Ioc a b, survivalFun μ t ≤ ∫ _ in Set.Ioc a b, (1 : ℝ) :=
    setIntegral_mono_on (integrableOn_survivalFun_Ioc μ a b)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
      fun t _ ↦ survivalFun_le_one μ t
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab, mul_one] at hle
  linarith

private lemma sub_le_callPriceMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (x : ℝ) : (∫ y, y ∂μ) - x ≤ callPriceMeasure μ x :=
  (sub_le_callPayoff x _).trans (callPayoff_integral_le_callPriceMeasure hμ x)

private lemma callPriceMeasure_le_of_isIncreasingConvexOrder {μ ν : Measure ℝ}
    (h : IsIncreasingConvexOrder μ ν) (x : ℝ) :
    callPriceMeasure μ x ≤ callPriceMeasure ν x := by
  have := h.hasFiniteFirstMoment_left.isProbabilityMeasure
  have := h.hasFiniteFirstMoment_right.isProbabilityMeasure
  rw [callPriceMeasure_apply, callPriceMeasure_apply]
  exact h.integral_le
    (fun _ _ hle ↦ by
      simp only [callPayoff_apply]; exact max_le_max_right 0 (sub_le_sub_right hle x))
    (convexOn_callPayoff_right x)
    (integrable_callPayoff_of_integrable_id h.hasFiniteFirstMoment_left.integrable_id x)
    (integrable_callPayoff_of_integrable_id h.hasFiniteFirstMoment_right.integrable_id x)

private lemma convexOn_affine (c m : ℝ) : ConvexOn ℝ Set.univ (fun x : ℝ ↦ c + m * x) :=
  ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
    simp only [smul_eq_mul]
    have h1 : (a + b) * c = c := by rw [hab, one_mul]
    linarith⟩

end Helpers

/-! ### Lower-tail truncation separation (`μ ≼_st η ≼_cx ν`) -/

section StThenCx

private lemma exists_isStochasticallyDominated_convexOrder_of_isIncreasingConvexOrder
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) (h_icx : IsIncreasingConvexOrder μ ν) :
    ∃ η : Measure ℝ, IsProbabilityMeasure η ∧ IsStochasticallyDominated μ η ∧ ConvexOrder η ν := by
  set mν : ℝ := ∫ y, y ∂ν
  set Ψ : ℝ → ℝ := fun x ↦ max (callPriceMeasure μ x) (mν - x)
  have hmean : ∫ y, y ∂μ ≤ mν := h_icx.integral_id_le
  have hcall : ∀ x : ℝ, callPriceMeasure μ x ≤ callPriceMeasure ν x :=
    callPriceMeasure_le_of_isIncreasingConvexOrder h_icx
  have hcont_μ : Continuous (callPriceMeasure μ) :=
    continuousOn_univ.mp ((convexOn_callPriceMeasure hμ).continuousOn isOpen_univ)
  have hderiv : ∀ x : ℝ, HasDerivWithinAt Ψ
      (if mν - x ≤ callPriceMeasure μ x then -survivalFun μ x else -1) (Set.Ioi x) x := by
    intro x; split_ifs with hx
    · refine (hasDerivWithinAt_callPriceMeasure_Ioi hμ x).congr_of_eventuallyEq ?_
        (by dsimp only [Ψ]; rw [max_eq_left hx])
      filter_upwards [self_mem_nhdsWithin] with z (hz : x < z)
      have hmz := monotone_add_callPriceMeasure hμ hz.le
      dsimp only [Ψ]; rw [max_eq_left (by linarith : mν - z ≤ callPriceMeasure μ z)]
    · have hlt : callPriceMeasure μ x < mν - x := not_le.mp hx
      have hopen : IsOpen {z : ℝ | callPriceMeasure μ z < mν - z} :=
        isOpen_lt hcont_μ (continuous_const.sub continuous_id)
      have hd_aff : HasDerivWithinAt (fun z : ℝ ↦ mν - z) (-1) (Set.Ioi x) x :=
        (((hasDerivAt_const x mν).sub (hasDerivAt_id x)).hasDerivWithinAt).congr_deriv (by simp)
      refine hd_aff.congr_of_eventuallyEq ?_ (by dsimp only [Ψ]; rw [max_eq_right hlt.le])
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hlt)] with z
        (hz : callPriceMeasure μ z < mν - z)
      dsimp only [Ψ]; rw [max_eq_right hz.le]
  have hΨ_add_bot : Tendsto (fun x ↦ x + Ψ x) atBot (𝓝 mν) := by
    have hmax := (tendsto_add_callPriceMeasure_atBot hμ).max
      (tendsto_const_nhds (x := mν) (f := atBot))
    rw [max_eq_right hmean] at hmax
    exact hmax.congr fun x ↦ by dsimp only [Ψ]; rw [add_max, add_sub_cancel]
  have hΨ_slt : IsStopLossTransform Ψ := by
    refine ⟨fun a b hab ↦ max_le_max (antitone_callPriceMeasure hμ hab) (sub_le_sub_left hab mν),
      (convexOn_callPriceMeasure hμ).sup ((convexOn_affine mν (-1)).congr fun _ _ ↦ by ring),
      fun x ↦ ?_, fun x ↦ ?_, ?_, ⟨mν, hΨ_add_bot⟩⟩
    · rw [(hderiv x).derivWithin (uniqueDiffWithinAt_Ioi x)]
      split_ifs <;> linarith [survivalFun_le_one μ x]
    · rw [(hderiv x).derivWithin (uniqueDiffWithinAt_Ioi x)]
      split_ifs <;> linarith [survivalFun_nonneg μ x]
    · refine (tendsto_callPriceMeasure_atTop hμ).congr' ?_
      filter_upwards [Ici_mem_atTop mν] with x (hx : mν ≤ x)
      exact (max_eq_left ((sub_nonpos.mpr hx).trans (callPriceMeasure_nonneg μ x))).symm
  refine ⟨hΨ_slt.measure, inferInstance, ?_, ?_⟩
  · refine isStochasticallyDominated_of_survivalFun_le fun x ↦ ?_
    rw [hΨ_slt.survivalFun_measure x, (hderiv x).derivWithin (uniqueDiffWithinAt_Ioi x)]
    split_ifs
    · linarith
    · linarith [survivalFun_le_one μ x]
  · rw [convexOrder_iff_callPriceMeasure_le_and_tendsto_sub_atBot
      hΨ_slt.integrable_id_measure hν]
    simp_rw [hΨ_slt.callPriceMeasure_measure]
    refine ⟨fun x ↦ max_le (hcall x) (sub_le_callPriceMeasure hν x), ?_⟩
    have htend : Tendsto (fun x ↦ (x + callPriceMeasure ν x) - (x + Ψ x))
        atBot (𝓝 (mν - mν)) :=
      (tendsto_add_callPriceMeasure_atBot hν).sub hΨ_add_bot
    rw [sub_self] at htend
    exact htend.congr fun x ↦ by ring

/-- **Increasing convex order separation (`st` then `cx`)**: for Borel probability measures `μ, ν`
on `ℝ` with integrable identities, `IsIncreasingConvexOrder μ ν` holds if and only if there exists a
Borel probability measure `η` on `ℝ` with `IsStochasticallyDominated μ η` and `ConvexOrder η ν`. -/
theorem exists_isStochasticallyDominated_convexOrder_iff_isIncreasingConvexOrder
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    (∃ η : Measure ℝ, IsProbabilityMeasure η ∧ IsStochasticallyDominated μ η ∧
      ConvexOrder η ν) ↔ IsIncreasingConvexOrder μ ν := by
  refine ⟨fun ⟨_, _, hst, hcx⟩ ↦ ?_,
    exists_isStochasticallyDominated_convexOrder_of_isIncreasingConvexOrder hμ hν⟩
  exact (hst.isIncreasingConvexOrder (hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hμ⟩)
    hcx.hasFiniteFirstMoment_left).trans hcx.isIncreasingConvexOrder

end StThenCx

/-! ### Constructive upper-tail separation (`μ ≼_cx η ≼_st ν`) -/

section CxThenSt

/-! #### Case 1: finite essential infimum of `ν` -/

private lemma essInf_survivalFun_eq_one_of_lt {ν : Measure ℝ}
    (hne : {x : ℝ | survivalFun ν x = 1}.Nonempty) :
    ∀ x < sSup {z : ℝ | survivalFun ν z = 1}, survivalFun ν x = 1 := fun x hx ↦ by
  obtain ⟨s, hs, hxs⟩ := exists_lt_of_lt_csSup hne hx
  exact le_antisymm (survivalFun_le_one ν x) (hs ▸ antitone_survivalFun ν hxs.le)

private lemma exists_convexOrder_st_case1_zero {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : Integrable id μ)
    {x₀ : ℝ} (hS : ∀ x < x₀, survivalFun ν x = 1) (hzero : callPriceMeasure μ x₀ = 0) :
    ∃ η : Measure ℝ, IsProbabilityMeasure η ∧ ConvexOrder μ η ∧ IsStochasticallyDominated η ν := by
  refine ⟨μ, inferInstance, ConvexOrder.refl (hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hμ⟩),
    isStochasticallyDominated_of_survivalFun_le fun x ↦ ?_⟩
  rcases lt_or_ge x x₀ with hx | hx
  · rw [hS x hx]; exact survivalFun_le_one μ x
  · have hμ0 : ∀ z ≥ x₀, callPriceMeasure μ z = 0 := fun z hz ↦
      le_antisymm ((antitone_callPriceMeasure hμ hz).trans hzero.le) (callPriceMeasure_nonneg μ z)
    have hderiv0 : HasDerivWithinAt (callPriceMeasure μ) 0 (Set.Ioi x) x :=
      (hasDerivWithinAt_const x (Set.Ioi x) (0 : ℝ)).congr_of_eventuallyEq
        (eventually_mem_nhdsWithin.mono fun z (hz : x < z) ↦ hμ0 z (hx.trans hz.le)) (hμ0 x hx)
    have hSμ0 : survivalFun μ x = 0 := by
      have heq : -survivalFun μ x = 0 :=
        ((hasDerivWithinAt_callPriceMeasure_Ioi hμ x).derivWithin
          (uniqueDiffWithinAt_Ioi x)).symm.trans (hderiv0.derivWithin (uniqueDiffWithinAt_Ioi x))
      linarith
    rw [hSμ0]; exact survivalFun_nonneg ν x

private lemma exists_convexOrder_st_case1_eq {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν)
    (hcall : ∀ x : ℝ, callPriceMeasure μ x ≤ callPriceMeasure ν x)
    {x₀ : ℝ} (hS : ∀ x < x₀, survivalFun ν x = 1)
    (heq : callPriceMeasure μ x₀ = callPriceMeasure ν x₀) :
    ∃ η : Measure ℝ, IsProbabilityMeasure η ∧ ConvexOrder μ η ∧ IsStochasticallyDominated η ν := by
  set Ψ : ℝ → ℝ := fun x ↦ if x < x₀ then callPriceMeasure μ x else callPriceMeasure ν x
  have hderiv : ∀ x : ℝ, HasDerivWithinAt Ψ
      (if x < x₀ then -survivalFun μ x else -survivalFun ν x) (Set.Ioi x) x := fun x ↦
    hasDerivWithinAt_ite_lt_Ioi
      (fun _ ↦ hasDerivWithinAt_callPriceMeasure_Ioi hμ x)
      (fun _ ↦ hasDerivWithinAt_callPriceMeasure_Ioi hν x)
  have hsup := convexOn_support_le_of_hasDerivWithinAt_Ioi (convexOn_callPriceMeasure hμ)
    (hasDerivWithinAt_callPriceMeasure_Ioi hμ x₀)
  have hΨ_slt : IsStopLossTransform Ψ := by
    refine ⟨antitone_ite_lt (antitone_callPriceMeasure hμ) (antitone_callPriceMeasure hν) heq,
      convexOn_ite_lt (s := -survivalFun μ x₀) (convexOn_callPriceMeasure hμ)
        (convexOn_callPriceMeasure hν) heq
        (fun x _ ↦ hsup x) (fun y _ ↦ (heq ▸ hsup y).trans (hcall y)), ?_, ?_, ?_, ?_⟩
    · intro x
      rw [(hderiv x).derivWithin (uniqueDiffWithinAt_Ioi x)]
      split_ifs <;> linarith [survivalFun_le_one μ x, survivalFun_le_one ν x]
    · intro x
      rw [(hderiv x).derivWithin (uniqueDiffWithinAt_Ioi x)]
      split_ifs <;> linarith [survivalFun_nonneg μ x, survivalFun_nonneg ν x]
    · refine (tendsto_callPriceMeasure_atTop hν).congr' ?_
      filter_upwards [Ici_mem_atTop x₀] with x (hx : x₀ ≤ x)
      simp [Ψ, not_lt.mpr hx]
    · refine ⟨∫ y, y ∂μ, (tendsto_add_callPriceMeasure_atBot hμ).congr' ?_⟩
      filter_upwards [Iio_mem_atBot x₀] with x (hx : x < x₀)
      simp [Ψ, hx]
  refine ⟨hΨ_slt.measure, inferInstance, ?_, ?_⟩
  · rw [convexOrder_iff_callPriceMeasure_le_and_tendsto_sub_atBot hμ hΨ_slt.integrable_id_measure]
    simp_rw [hΨ_slt.callPriceMeasure_measure]
    refine ⟨fun x ↦ ?_, tendsto_const_nhds.congr' ?_⟩
    · dsimp only [Ψ]; split_ifs; exacts [le_rfl, hcall x]
    · filter_upwards [Iio_mem_atBot x₀] with x (hx : x < x₀)
      simp [Ψ, hx]
  · refine isStochasticallyDominated_of_survivalFun_le fun x ↦ ?_
    rw [hΨ_slt.survivalFun_measure x, (hderiv x).derivWithin (uniqueDiffWithinAt_Ioi x)]
    split_ifs with hx
    · rw [hS x hx]; linarith [survivalFun_le_one μ x]
    · linarith

private lemma exists_tangent_slope_case1_lt {μ ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : Integrable id ν)
    {x₀ : ℝ} (hpos : 0 < callPriceMeasure μ x₀)
    (hlt : callPriceMeasure μ x₀ < callPriceMeasure ν x₀) :
    ∃ x₁ : ℝ, x₀ < x₁ ∧
      let α : ℝ := (callPriceMeasure ν x₁ - callPriceMeasure μ x₀) / (x₁ - x₀)
      α < 0 ∧ -1 ≤ α ∧
      ∀ x : ℝ, x₀ < x → callPriceMeasure μ x₀ + α * (x - x₀) ≤ callPriceMeasure ν x := by
  set c : ℝ := callPriceMeasure μ x₀
  set q : ℝ → ℝ := fun x ↦ (callPriceMeasure ν x - c) / (x - x₀)
  have hcont_ν : Continuous (callPriceMeasure ν) :=
    continuousOn_univ.mp ((convexOn_callPriceMeasure hν).continuousOn isOpen_univ)
  have hq_cont : ContinuousOn q (Set.Ioi x₀) :=
    ((hcont_ν.sub continuous_const).continuousOn).div
      ((continuous_id.sub continuous_const).continuousOn)
      fun x (hx : x₀ < x) ↦ sub_ne_zero.mpr hx.ne'
  obtain ⟨x_star, hx_star_gt, hx_star_lt⟩ :
      ∃ x_star : ℝ, x₀ < x_star ∧ callPriceMeasure ν x_star < c := by
    have hev := (tendsto_callPriceMeasure_atTop hν).eventually (gt_mem_nhds hpos)
    obtain ⟨M, hM⟩ := eventually_atTop.mp hev
    exact ⟨max M (x₀ + 1), by linarith [le_max_right M (x₀ + 1)], hM _ (le_max_left M (x₀ + 1))⟩
  set m : ℝ := q x_star
  have hm_neg : m < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hx_star_lt) (sub_pos.mpr hx_star_gt)
  have hδ_pos : 0 < (callPriceMeasure ν x₀ - c) / 2 := half_pos (sub_pos.mpr hlt)
  have hnear : ∀ᶠ x in 𝓝[>] x₀, (callPriceMeasure ν x₀ - c) / 2 < callPriceMeasure ν x - c := by
    have hcont_sub : ContinuousAt (fun x ↦ callPriceMeasure ν x - c) x₀ :=
      hcont_ν.continuousAt.sub continuousAt_const
    exact nhdsWithin_le_nhds (hcont_sub.eventually (lt_mem_nhds (by linarith)))
  obtain ⟨a, ha_gt, ha_le, ha_ge⟩ : ∃ a : ℝ, x₀ < a ∧ a ≤ x_star ∧ ∀ x ∈ Set.Ioc x₀ a, m ≤ q x := by
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnear
    obtain ⟨ε, hε, hball⟩ := hnear
    refine ⟨min (x₀ + ε / 2) x_star, lt_min (by linarith) hx_star_gt, min_le_right _ _,
      fun x hx ↦ ?_⟩
    have hdist : dist x x₀ < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
      linarith [hx.2.trans (min_le_left (x₀ + ε / 2) x_star)]
    have hnum : 0 < callPriceMeasure ν x - c := hδ_pos.trans (hball hdist hx.1)
    exact hm_neg.le.trans (div_nonneg hnum.le (sub_nonneg.mpr hx.1.le))
  obtain ⟨b, hb_ge, hb_ge_m⟩ : ∃ b : ℝ, x_star ≤ b ∧ ∀ x ≥ b, m ≤ q x := by
    have hq_top : Tendsto q atTop (𝓝 0) := by
      have hnum : Tendsto (fun x : ℝ ↦ callPriceMeasure ν x - c) atTop (𝓝 (-c)) := by
        simpa using (tendsto_callPriceMeasure_atTop hν).sub tendsto_const_nhds
      have hden : Tendsto (fun x : ℝ ↦ x - x₀) atTop atTop :=
        tendsto_atTop_add_const_right _ (-x₀) tendsto_id
      exact hnum.div_atTop hden
    obtain ⟨B, hB⟩ := eventually_atTop.mp (hq_top.eventually (lt_mem_nhds hm_neg))
    exact ⟨max B x_star, le_max_right B x_star,
      fun x hx ↦ (hB x ((le_max_left B x_star).trans hx)).le⟩
  have hsub : Set.Icc a b ⊆ Set.Ioi x₀ := fun x hx ↦ ha_gt.trans_le hx.1
  have hab : a ≤ b := ha_le.trans hb_ge
  obtain ⟨x₁, hx₁_mem, hx₁_min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab)
    (hq_cont.mono hsub)
  have hx₀₁ : x₀ < x₁ := ha_gt.trans_le hx₁_mem.1
  set α : ℝ := q x₁
  have hα_le_m : α ≤ m := hx₁_min ⟨ha_le, hb_ge⟩
  have hα_neg : α < 0 := hα_le_m.trans_lt hm_neg
  have hα_ge_neg1 : -1 ≤ α := by
    have hmono := monotone_add_callPriceMeasure hν hx₀₁.le
    rw [le_div_iff₀ (sub_pos.mpr hx₀₁)]
    linarith
  refine ⟨x₁, hx₀₁, hα_neg, hα_ge_neg1, fun x hx ↦ ?_⟩
  have hq_ge : α ≤ q x := by
    rcases le_or_gt x a with hxa | hax
    · exact hα_le_m.trans (ha_ge x ⟨hx, hxa⟩)
    · rcases le_or_gt x b with hxb | hbx
      · exact hx₁_min ⟨hax.le, hxb⟩
      · exact hα_le_m.trans (hb_ge_m x hbx.le)
  have hmul := (le_div_iff₀ (sub_pos.mpr hx)).mp hq_ge
  linarith

private lemma exists_convexOrder_st_case1_lt {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν)
    (hcall : ∀ x : ℝ, callPriceMeasure μ x ≤ callPriceMeasure ν x)
    {x₀ : ℝ} (hS : ∀ x < x₀, survivalFun ν x = 1)
    (hpos : 0 < callPriceMeasure μ x₀)
    (hlt : callPriceMeasure μ x₀ < callPriceMeasure ν x₀) :
    ∃ η : Measure ℝ, IsProbabilityMeasure η ∧ ConvexOrder μ η ∧ IsStochasticallyDominated η ν := by
  obtain ⟨x₁, hx₀₁, hα_neg, hα_ge_neg1, hmin⟩ := exists_tangent_slope_case1_lt hν hpos hlt
  set α : ℝ := (callPriceMeasure ν x₁ - callPriceMeasure μ x₀) / (x₁ - x₀)
  set L : ℝ → ℝ := fun x ↦ callPriceMeasure μ x₀ + α * (x - x₀)
  set g : ℝ → ℝ := fun x ↦ if x < x₁ then L x else callPriceMeasure ν x
  set Ψ : ℝ → ℝ := fun x ↦ if x < x₀ then callPriceMeasure μ x else g x
  have hL_x₀ : L x₀ = callPriceMeasure μ x₀ := by simp [L]
  have hL_x₁ : L x₁ = callPriceMeasure ν x₁ := by
    simp only [L, α]; field_simp [sub_ne_zero.mpr hx₀₁.ne']; ring
  have hL_anti : Antitone L := fun a b hab ↦ by dsimp only [L]; nlinarith
  have hL_conv : ConvexOn ℝ Set.univ L :=
    (convexOn_affine (callPriceMeasure μ x₀ - α * x₀) α).congr fun _ _ ↦ by dsimp only [L]; ring
  have hL_deriv : ∀ x : ℝ, HasDerivWithinAt L α (Set.Ioi x) x := fun x ↦
    (((hasDerivAt_const x (callPriceMeasure μ x₀)).add
      (((hasDerivAt_id x).sub (hasDerivAt_const x x₀)).const_mul α)).hasDerivWithinAt).congr_deriv
      (by ring)
  have hg_conv : ConvexOn ℝ Set.univ g :=
    convexOn_ite_lt (s := α) hL_conv (convexOn_callPriceMeasure hν) hL_x₁
      (fun x (_ : x ≤ x₁) ↦ by dsimp only [L]; linarith)
      (fun y (hy : x₁ ≤ y) ↦ by
        have hLy := hmin y (hx₀₁.trans_le hy)
        have : callPriceMeasure ν x₁ + α * (y - x₁) = L y := by
          rw [← hL_x₁]; dsimp only [L]; ring
        linarith)
  have hα_ge_mu_slope :
      ∀ x < x₀, (callPriceMeasure μ x₀ - callPriceMeasure μ x) / (x₀ - x) ≤ α := by
    intro x hx
    have hsec := (convexOn_callPriceMeasure hμ).secant_mono (a := x₀) (x := x) (y := x₁)
      trivial trivial trivial hx.ne hx₀₁.ne' (hx.trans hx₀₁).le
    rw [show (callPriceMeasure μ x - callPriceMeasure μ x₀) / (x - x₀) =
        (callPriceMeasure μ x₀ - callPriceMeasure μ x) / (x₀ - x) by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]] at hsec
    have hμν : (callPriceMeasure μ x₁ - callPriceMeasure μ x₀) / (x₁ - x₀) ≤ α :=
      div_le_div_of_nonneg_right (sub_le_sub_right (hcall x₁) _) (sub_pos.mpr hx₀₁).le
    exact hsec.trans hμν
  have hg_ge_L : ∀ y ≥ x₀, L y ≤ g y := fun y hy ↦ by
    dsimp only [g]
    split_ifs with hy₁
    · exact le_rfl
    · exact hmin y (hx₀₁.trans_le (not_lt.mp hy₁))
  have hg_x₀ : g x₀ = callPriceMeasure μ x₀ := by simp [g, hx₀₁, hL_x₀]
  have hΨ_conv : ConvexOn ℝ Set.univ Ψ :=
    convexOn_ite_lt (s := α) (convexOn_callPriceMeasure hμ) hg_conv hg_x₀.symm
      (fun x hx ↦ by
        rcases hx.lt_or_eq with hlt' | rfl
        · have hle := (div_le_iff₀ (sub_pos.mpr hlt')).mp (hα_ge_mu_slope x hlt')
          linarith
        · simp)
      (fun y hy ↦ by rw [hg_x₀]; exact hg_ge_L y hy)
  have hΨ_anti : Antitone Ψ :=
    antitone_ite_lt (antitone_callPriceMeasure hμ)
      (antitone_ite_lt hL_anti (antitone_callPriceMeasure hν) hL_x₁) hg_x₀.symm
  have hg_deriv : ∀ x : ℝ, HasDerivWithinAt g
      (if x < x₁ then α else -survivalFun ν x) (Set.Ioi x) x := fun x ↦
    hasDerivWithinAt_ite_lt_Ioi (fun _ ↦ hL_deriv x)
      (fun _ ↦ hasDerivWithinAt_callPriceMeasure_Ioi hν x)
  have hΨ_deriv : ∀ x : ℝ, HasDerivWithinAt Ψ
      (if x < x₀ then -survivalFun μ x else if x < x₁ then α else -survivalFun ν x)
      (Set.Ioi x) x := fun x ↦
    hasDerivWithinAt_ite_lt_Ioi (fun _ ↦ hasDerivWithinAt_callPriceMeasure_Ioi hμ x)
      (fun _ ↦ hg_deriv x)
  have hΨ_slt : IsStopLossTransform Ψ := by
    refine ⟨hΨ_anti, hΨ_conv, ?_, ?_, ?_, ?_⟩
    · intro x
      rw [(hΨ_deriv x).derivWithin (uniqueDiffWithinAt_Ioi x)]
      split_ifs <;> linarith [survivalFun_le_one μ x, survivalFun_le_one ν x]
    · intro x
      rw [(hΨ_deriv x).derivWithin (uniqueDiffWithinAt_Ioi x)]
      split_ifs <;> linarith [survivalFun_nonneg μ x, survivalFun_nonneg ν x]
    · refine (tendsto_callPriceMeasure_atTop hν).congr' ?_
      filter_upwards [Ici_mem_atTop x₁] with x (hx : x₁ ≤ x)
      simp [Ψ, g, not_lt.mpr (hx₀₁.le.trans hx), not_lt.mpr hx]
    · refine ⟨∫ y, y ∂μ, (tendsto_add_callPriceMeasure_atBot hμ).congr' ?_⟩
      filter_upwards [Iio_mem_atBot x₀] with x (hx : x < x₀)
      simp [Ψ, hx]
  refine ⟨hΨ_slt.measure, inferInstance, ?_, ?_⟩
  · rw [convexOrder_iff_callPriceMeasure_le_and_tendsto_sub_atBot hμ hΨ_slt.integrable_id_measure]
    simp_rw [hΨ_slt.callPriceMeasure_measure]
    refine ⟨fun x ↦ ?_, tendsto_const_nhds.congr' ?_⟩
    · dsimp only [Ψ, g]
      split_ifs with hx₀ hx₁
      · exact le_rfl
      · have hax : x₀ ≤ x := not_lt.mp hx₀
        set t : ℝ := (x - x₀) / (x₁ - x₀)
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hax) (sub_pos.mpr hx₀₁).le
        have ht1 : 0 ≤ 1 - t := by
          rw [sub_nonneg, div_le_one (sub_pos.mpr hx₀₁)]; exact sub_le_sub_right hx₁.le x₀
        have hx_eq : (1 - t) • x₀ + t • x₁ = x := by
          simp only [smul_eq_mul, t]; field_simp [sub_ne_zero.mpr hx₀₁.ne']; ring
        have hcv := (convexOn_callPriceMeasure hμ).2 (mem_univ x₀) (mem_univ x₁) ht1 ht0 (by ring)
        rw [hx_eq, smul_eq_mul, smul_eq_mul] at hcv
        have hL_comb : (1 - t) * callPriceMeasure μ x₀ + t * callPriceMeasure ν x₁ = L x := by
          simp only [t, L, α]; field_simp [sub_ne_zero.mpr hx₀₁.ne']; ring
        nlinarith [hcall x₁]
      · exact hcall x
    · filter_upwards [Iio_mem_atBot x₀] with x (hx : x < x₀)
      simp [Ψ, hx]
  · refine isStochasticallyDominated_of_survivalFun_le fun x ↦ ?_
    rw [hΨ_slt.survivalFun_measure x, (hΨ_deriv x).derivWithin (uniqueDiffWithinAt_Ioi x)]
    split_ifs with hx₀ hx₁
    · rw [hS x hx₀]; linarith [survivalFun_le_one μ x]
    · have hslope : -survivalFun ν x ≤ α := by
        have hrd := (convexOn_callPriceMeasure hν).rightDeriv_le_slope_of_mem_interior
          (x := x) (y := x₁) (by simp) trivial hx₁
        rw [derivWithin_callPriceMeasure_Ioi hν x, slope_def_field] at hrd
        have hax : x₀ ≤ x := not_lt.mp hx₀
        rcases hax.lt_or_eq with hlt' | rfl
        · have hLx := hmin x hlt'
          have hLx_eq : L x = callPriceMeasure ν x₁ + α * (x - x₁) := by
            rw [← hL_x₁]; dsimp only [L]; ring
          have hle : (callPriceMeasure ν x₁ - callPriceMeasure ν x) / (x₁ - x) ≤ α := by
            rw [div_le_iff₀ (sub_pos.mpr hx₁)]; linarith
          exact hrd.trans hle
        · have hle : (callPriceMeasure ν x₁ - callPriceMeasure ν x₀) / (x₁ - x₀) ≤ α :=
            div_le_div_of_nonneg_right (sub_le_sub_left hlt.le _) (sub_pos.mpr hx₀₁).le
          exact hrd.trans hle
      linarith
    · linarith

/-! #### Case 2: infinite essential infimum of `ν` (`∀ x, survivalFun ν x < 1`) -/

private lemma integrableOn_cdf_Iic {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : Integrable id ν) (x : ℝ) : IntegrableOn (cdf ν) (Set.Iic x) := by
  have hIic0 : IntegrableOn (cdf ν) (Set.Iic 0) := by
    have hrem := integrableOn_Iic_zero_integratedSurvival_sub_asymptote (μ := ν) (n := 2) le_rfl
      (by simpa using hν.norm)
    exact hrem.neg.congr_fun (fun u _ ↦ by
      dsimp only [Pi.neg_apply]; simp [survivalFun_def]) measurableSet_Iic
  have hIoc : IntegrableOn (cdf ν) (Set.Ioc 0 (max x 0)) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
      (monotone_cdf ν).measurable.aestronglyMeasurable
      (ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (cdf_nonneg ν t)]; exact cdf_le_one ν t)
  refine (hIic0.union hIoc).mono_set fun t (ht : t ≤ x) ↦ ?_
  rcases le_or_gt t 0 with ht0 | ht0
  · exact Or.inl ht0
  · exact Or.inr ⟨ht0, ht.trans (le_max_left x 0)⟩

private lemma integrableOn_posPart_survivalFun_sub_Iic {μ ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : Integrable id ν) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ max (survivalFun μ t - survivalFun ν t) 0) (Set.Iic x) := by
  refine (integrableOn_cdf_Iic hν x).mono'
    (((antitone_survivalFun μ).measurable.sub (antitone_survivalFun ν).measurable).max
      measurable_const).aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
  have hSν := survivalFun_def ν t
  have hSμ := survivalFun_le_one μ t
  rw [Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith) (cdf_nonneg ν t)

private lemma tendsto_setIntegral_Iic_posPart_atBot {μ ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : Integrable id ν) :
    Tendsto (fun x : ℝ ↦ ∫ t in Set.Iic x, max (survivalFun μ t - survivalFun ν t) 0)
      atBot (𝓝 0) := by
  set h : ℝ → ℝ := fun t ↦ max (survivalFun μ t - survivalFun ν t) 0
  have hint0 : IntegrableOn h (Set.Iic 0) := integrableOn_posPart_survivalFun_sub_Iic hν 0
  have heq : ∀ x ≤ (0 : ℝ), ∫ t in Set.Iic x, h t =
      ∫ t in Set.Iic (0 : ℝ), (Set.Iic x).indicator h t := fun x hx ↦ by
    rw [setIntegral_indicator measurableSet_Iic, Set.inter_eq_right.mpr (Set.Iic_subset_Iic.mpr hx)]
  have hlim : Tendsto (fun x : ℝ ↦ ∫ t in Set.Iic (0 : ℝ), (Set.Iic x).indicator h t)
      atBot (𝓝 (∫ _ in Set.Iic (0 : ℝ), (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence h
      (Eventually.of_forall fun _ ↦ hint0.aestronglyMeasurable.indicator measurableSet_Iic)
      (Eventually.of_forall fun _ ↦ ae_of_all _ fun t ↦
        (norm_indicator_le_norm_self _ _).trans_eq (Real.norm_of_nonneg (le_max_right _ _)))
      hint0 (ae_of_all _ fun t ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [Iio_mem_atBot t] with x (hx : x < t)
    exact (Set.indicator_of_notMem (not_le.mpr hx) _).symm
  rw [integral_zero] at hlim
  exact hlim.congr' (by filter_upwards [Iic_mem_atBot (0 : ℝ)] with x hx; exact (heq x hx).symm)

private lemma smoothedPhi_props {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    let φ : ℝ → ℝ := fun x ↦
      callPriceMeasure μ x + ∫ t in Set.Iic x, max (survivalFun μ t - survivalFun ν t) 0
    Antitone φ ∧ ConvexOn ℝ Set.univ φ ∧
    (∀ x : ℝ, HasDerivWithinAt φ (-min (survivalFun μ x) (survivalFun ν x)) (Set.Ioi x) x) ∧
    Tendsto (fun x ↦ x + φ x) atBot (𝓝 (∫ y, y ∂μ)) := by
  set h : ℝ → ℝ := fun t ↦ max (survivalFun μ t - survivalFun ν t) 0
  set Smin : ℝ → ℝ := fun t ↦ min (survivalFun μ t) (survivalFun ν t)
  set φ : ℝ → ℝ := fun x ↦ callPriceMeasure μ x + ∫ t in Set.Iic x, h t
  have hSmin_anti : Antitone Smin := fun a b hab ↦
    min_le_min (antitone_survivalFun μ hab) (antitone_survivalFun ν hab)
  have hSmin_nn : ∀ t, 0 ≤ Smin t := fun t ↦
    le_min (survivalFun_nonneg μ t) (survivalFun_nonneg ν t)
  have hSmin_le1 : ∀ t, Smin t ≤ 1 := fun t ↦ (min_le_left _ _).trans (survivalFun_le_one μ t)
  have hSmin_rc : ∀ x, ContinuousWithinAt Smin (Set.Ici x) x := fun x ↦
    (rightContinuous_survivalFun μ x).min (rightContinuous_survivalFun ν x)
  have hSmin_int : ∀ a b : ℝ, IntegrableOn Smin (Set.Ioc a b) := fun a b ↦
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono'
      hSmin_anti.measurable.aestronglyMeasurable
      (ae_of_all _ fun t ↦ by rw [Real.norm_of_nonneg (hSmin_nn t)]; exact hSmin_le1 t)
  have hφ_sub : ∀ {a b : ℝ}, a ≤ b → φ a - φ b = ∫ t in Set.Ioc a b, Smin t := fun {a b} hab ↦ by
    have hsplit_h :
        (∫ t in Set.Iic b, h t) - (∫ t in Set.Iic a, h t) = ∫ t in Set.Ioc a b, h t := by
      rw [← Set.Iic_union_Ioc_eq_Iic hab,
        setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          (integrableOn_posPart_survivalFun_sub_Iic hν a)
          ((integrableOn_posPart_survivalFun_sub_Iic hν b).mono_set Set.Ioc_subset_Iic_self),
        add_sub_cancel_left]
    have hsplit_μ := callPriceMeasure_sub_eq_setIntegral_survivalFun hμ hab
    have hcomb : φ a - φ b = ∫ t in Set.Ioc a b, (survivalFun μ t - h t) := by
      rw [integral_sub (integrableOn_survivalFun_Ioc μ a b)
        ((integrableOn_posPart_survivalFun_sub_Iic hν b).mono_set Set.Ioc_subset_Iic_self)]
      dsimp only [φ]; linarith
    rw [hcomb]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    dsimp only [h, Smin]
    rcases le_total (survivalFun μ t) (survivalFun ν t) with hle | hge
    · rw [max_eq_right (sub_nonpos.mpr hle), min_eq_left hle, sub_zero]
    · rw [max_eq_left (sub_nonneg.mpr hge), min_eq_right hge]; ring
  refine ⟨fun a b hab ↦ ?_, ?_, fun x ↦ ?_, ?_⟩
  · have hnn : 0 ≤ ∫ t in Set.Ioc a b, Smin t :=
      setIntegral_nonneg measurableSet_Ioc fun t _ ↦ hSmin_nn t
    linarith [hφ_sub hab]
  · refine convexOn_of_slope_mono_adjacent convex_univ fun {a b c} _ _ hab hbc ↦ ?_
    have h1 : φ a - φ b ≥ Smin b * (b - a) := by
      rw [hφ_sub hab.le]
      have hle := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hSmin_int a b) measurableSet_Ioc fun t ht ↦ hSmin_anti ht.2
      rwa [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab.le, mul_comm] at hle
    have h2 : φ b - φ c ≤ Smin b * (c - b) := by
      rw [hφ_sub hbc.le]
      have hle := setIntegral_mono_on (hSmin_int b c)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
        fun t ht ↦ hSmin_anti ht.1.le
      rwa [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hbc.le, mul_comm] at hle
    rw [div_le_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hbc)]
    nlinarith [sub_pos.mpr hab, sub_pos.mpr hbc]
  · rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
    have hadd : Tendsto (fun z : ℝ ↦ z) (𝓝[>] x) (𝓝[≥] x) :=
      tendsto_id.mono_left (nhdsWithin_mono x Set.Ioi_subset_Ici_self)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (((hSmin_rc x).tendsto.comp hadd).neg) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z (hz : x < z)
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hz)]
      have hle := setIntegral_mono_on (hSmin_int x z)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
        fun t ht ↦ hSmin_anti ht.1.le
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hz.le, mul_comm] at hle
      linarith [hφ_sub hz.le]
    · filter_upwards [self_mem_nhdsWithin] with z (hz : x < z)
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hz)]
      have hle := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (hSmin_int x z) measurableSet_Ioc fun t ht ↦ hSmin_anti ht.2
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hz.le, mul_comm] at hle
      dsimp only [Function.comp_apply]; linarith [hφ_sub hz.le]
  · have hsum := (tendsto_add_callPriceMeasure_atBot hμ).add
      (tendsto_setIntegral_Iic_posPart_atBot (μ := μ) hν)
    rw [add_zero] at hsum
    exact hsum.congr fun x ↦ by dsimp only [φ, h]; ring

private lemma exists_convexOrder_st_case2 {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν)
    (hcall : ∀ x : ℝ, callPriceMeasure μ x ≤ callPriceMeasure ν x)
    (hmean_lt : ∫ y, y ∂μ < ∫ y, y ∂ν)
    (hinf : ∀ x : ℝ, survivalFun ν x < 1) :
    ∃ η : Measure ℝ, IsProbabilityMeasure η ∧ ConvexOrder μ η ∧ IsStochasticallyDominated η ν := by
  set h : ℝ → ℝ := fun t ↦ max (survivalFun μ t - survivalFun ν t) 0
  set Smin : ℝ → ℝ := fun t ↦ min (survivalFun μ t) (survivalFun ν t)
  set φ : ℝ → ℝ := fun x ↦ callPriceMeasure μ x + ∫ t in Set.Iic x, h t
  obtain ⟨hφ_anti, hφ_conv, hφ_deriv, hφ_add_bot⟩ := smoothedPhi_props (μ := μ) hμ hν
  have hSmin_nn : ∀ t, 0 ≤ Smin t := fun t ↦
    le_min (survivalFun_nonneg μ t) (survivalFun_nonneg ν t)
  have hSmin_le1 : ∀ t, Smin t ≤ 1 := fun t ↦ (min_le_left _ _).trans (survivalFun_le_one μ t)
  have hdiff_bot : Tendsto (fun x ↦ callPriceMeasure ν x - φ x) atBot
      (𝓝 ((∫ y, y ∂ν) - (∫ y, y ∂μ))) :=
    ((tendsto_add_callPriceMeasure_atBot hν).sub hφ_add_bot).congr fun x ↦ by ring
  obtain ⟨y₁, hy₁_lt⟩ : ∃ y₁ : ℝ, φ y₁ < callPriceMeasure ν y₁ := by
    have hev := hdiff_bot.eventually (lt_mem_nhds (sub_pos.mpr hmean_lt))
    obtain ⟨M, hM⟩ := eventually_atBot.mp hev
    exact ⟨M, by linarith [hM M le_rfl]⟩
  set β : ℝ := survivalFun ν y₁
  set ℓ : ℝ → ℝ := fun x ↦ callPriceMeasure ν y₁ - β * (x - y₁)
  have hβ_lt1 : β < 1 := hinf y₁
  have hℓ_sub_φ_bot : Tendsto (fun x ↦ ℓ x - φ x) atBot atBot := by
    have h1 : Tendsto (fun x : ℝ ↦ (1 - β) * x) atBot atBot :=
      Tendsto.const_mul_atBot (sub_pos.mpr hβ_lt1) tendsto_id
    have h2 : Tendsto (fun x : ℝ ↦ (callPriceMeasure ν y₁ + β * y₁) - (x + φ x)) atBot
        (𝓝 ((callPriceMeasure ν y₁ + β * y₁) - ∫ y, y ∂μ)) :=
      tendsto_const_nhds.sub hφ_add_bot
    exact (h2.add_atBot h1).congr fun x ↦ by dsimp only [ℓ]; ring
  obtain ⟨a, ha_lt, ha_pos⟩ : ∃ a : ℝ, a < y₁ ∧ ℓ a < φ a := by
    obtain ⟨M, hM⟩ := eventually_atBot.mp (hℓ_sub_φ_bot.eventually (Iio_mem_atBot (0 : ℝ)))
    exact ⟨min M (y₁ - 1), by linarith [min_le_right M (y₁ - 1)],
      by linarith [hM _ (min_le_left M (y₁ - 1))]⟩
  have hφ_cont : Continuous φ := continuousOn_univ.mp (hφ_conv.continuousOn isOpen_univ)
  have hd_cont : Continuous (fun x ↦ φ x - ℓ x) :=
    hφ_cont.sub (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const)))
  have hd_conv : ConvexOn ℝ Set.univ (fun x ↦ φ x - ℓ x) :=
    hφ_conv.add ((convexOn_affine (-(callPriceMeasure ν y₁ + β * y₁)) β).congr fun _ _ ↦ by
      dsimp only [ℓ]; ring)
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ : ∃ y₀ ∈ Set.Icc a y₁, φ y₀ - ℓ y₀ = 0 :=
    intermediate_value_Icc' ha_lt.le hd_cont.continuousOn
      ⟨by dsimp only [ℓ]; linarith, by linarith⟩
  have hy₀_lt_y₁ : y₀ < y₁ := lt_of_le_of_ne hy₀_mem.2 fun h_eq ↦ by
    rw [h_eq] at hy₀_eq; dsimp only [ℓ] at hy₀_eq; linarith
  have hlt_left : ∀ x < y₀, ℓ x < φ x := fun x hx ↦ by
    set t : ℝ := (y₀ - x) / (y₁ - x)
    have hxy₁ : x < y₁ := hx.trans hy₀_lt_y₁
    have ht0 : 0 < t := div_pos (sub_pos.mpr hx) (sub_pos.mpr hxy₁)
    have ht1 : 0 < 1 - t := by
      rw [sub_pos, div_lt_one (sub_pos.mpr hxy₁)]; exact sub_lt_sub_right hy₀_lt_y₁ x
    have hy₀_comb : (1 - t) • x + t • y₁ = y₀ := by
      simp only [smul_eq_mul, t]; field_simp [sub_ne_zero.mpr hxy₁.ne']; ring
    have hcv := hd_conv.2 (mem_univ x) (mem_univ y₁) ht1.le ht0.le (by ring)
    dsimp only at hcv
    rw [hy₀_comb, smul_eq_mul, smul_eq_mul, hy₀_eq] at hcv
    have hy₁_neg : φ y₁ - ℓ y₁ < 0 := by dsimp only [ℓ]; linarith
    nlinarith
  have hlt_mid : ∀ x ∈ Set.Ioc y₀ y₁, φ x < ℓ x := fun x hx ↦ by
    set t : ℝ := (x - y₀) / (y₁ - y₀)
    have ht0 : 0 < t := div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hy₀_lt_y₁)
    have ht1 : 0 ≤ 1 - t := by
      rw [sub_nonneg, div_le_one (sub_pos.mpr hy₀_lt_y₁)]; exact sub_le_sub_right hx.2 y₀
    have hx_comb : (1 - t) • y₀ + t • y₁ = x := by
      simp only [smul_eq_mul, t]; field_simp [sub_ne_zero.mpr hy₀_lt_y₁.ne']; ring
    have hcv := hd_conv.2 (mem_univ y₀) (mem_univ y₁) ht1 ht0.le (by ring)
    dsimp only at hcv
    rw [hx_comb, smul_eq_mul, smul_eq_mul, hy₀_eq, mul_zero, zero_add] at hcv
    have hy₁_neg : φ y₁ - ℓ y₁ < 0 := by dsimp only [ℓ]; linarith
    nlinarith
  set M : ℝ → ℝ := fun x ↦ max (φ x) (ℓ x)
  set Ψ : ℝ → ℝ := fun x ↦ if x < y₁ then M x else callPriceMeasure ν x
  have hℓ_anti : Antitone ℓ := fun x₁ x₂ hle ↦ by
    dsimp only [ℓ]; nlinarith [survivalFun_nonneg ν y₁]
  have hℓ_conv : ConvexOn ℝ Set.univ ℓ :=
    (convexOn_affine (callPriceMeasure ν y₁ + β * y₁) (-β)).congr fun _ _ ↦ by dsimp only [ℓ]; ring
  have hℓ_deriv : ∀ x : ℝ, HasDerivWithinAt ℓ (-β) (Set.Ioi x) x := fun x ↦
    (((hasDerivAt_const x (callPriceMeasure ν y₁)).sub
      (((hasDerivAt_id x).sub (hasDerivAt_const x y₁)).const_mul β)).hasDerivWithinAt).congr_deriv
      (by ring)
  have hM_y₁ : M y₁ = callPriceMeasure ν y₁ := by
    simp only [M, ℓ, sub_self, mul_zero, sub_zero, max_eq_right hy₁_lt.le]
  have hν_sup := convexOn_support_le_of_hasDerivWithinAt_Ioi (convexOn_callPriceMeasure hν)
    (hasDerivWithinAt_callPriceMeasure_Ioi hν y₁)
  have hΨ_conv : ConvexOn ℝ Set.univ Ψ :=
    convexOn_ite_lt (s := -β) (hφ_conv.sup hℓ_conv) (convexOn_callPriceMeasure hν) hM_y₁
      (fun x _ ↦ by
        rw [hM_y₁]; exact (le_of_eq (by dsimp only [ℓ]; ring)).trans (le_max_right (φ x) (ℓ x)))
      (fun y _ ↦ hν_sup y)
  have hΨ_anti : Antitone Ψ :=
    antitone_ite_lt (fun _ _ hle ↦ max_le_max (hφ_anti hle) (hℓ_anti hle))
      (antitone_callPriceMeasure hν) hM_y₁
  have hM_deriv : ∀ x < y₁, HasDerivWithinAt M (if x < y₀ then -Smin x else -β) (Set.Ioi x) x := by
    intro x hx₁; split_ifs with hx₀
    · refine (hφ_deriv x).congr_of_eventuallyEq ?_
        (by dsimp only [M]; rw [max_eq_left (hlt_left x hx₀).le])
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx₀)] with z (hz : z < y₀)
      dsimp only [M]; rw [max_eq_left (hlt_left z hz).le]
    · have hy₀x : y₀ ≤ x := not_lt.mp hx₀
      have hMx : M x = ℓ x := by
        rcases hy₀x.lt_or_eq with hlt' | rfl
        · dsimp only [M]; rw [max_eq_right (hlt_mid x ⟨hlt', hx₁.le⟩).le]
        · dsimp only [M]; rw [max_eq_right (by linarith : φ y₀ ≤ ℓ y₀)]
      refine (hℓ_deriv x).congr_of_eventuallyEq ?_ hMx
      filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hx₁))]
        with z ⟨(hxz : x < z), (hz₁ : z < y₁)⟩
      dsimp only [M]; rw [max_eq_right (hlt_mid z ⟨hy₀x.trans_lt hxz, hz₁.le⟩).le]
  have hΨ_deriv : ∀ x : ℝ, HasDerivWithinAt Ψ
      (if x < y₁ then (if x < y₀ then -Smin x else -β) else -survivalFun ν x) (Set.Ioi x) x :=
    fun x ↦ hasDerivWithinAt_ite_lt_Ioi (hM_deriv x)
      (fun _ ↦ hasDerivWithinAt_callPriceMeasure_Ioi hν x)
  have hΨ_eq_left : ∀ x < y₀, Ψ x = φ x := fun x hx ↦ by
    have hx₁ : x < y₁ := hx.trans hy₀_lt_y₁
    dsimp only [Ψ, M]
    simp only [hx₁, ↓reduceIte, max_eq_left (hlt_left x hx).le]
  have hΨ_slt : IsStopLossTransform Ψ := by
    refine ⟨hΨ_anti, hΨ_conv, ?_, ?_, ?_, ?_⟩
    · intro x
      rw [(hΨ_deriv x).derivWithin (uniqueDiffWithinAt_Ioi x)]
      split_ifs <;> linarith [hSmin_le1 x, survivalFun_le_one ν y₁, survivalFun_le_one ν x]
    · intro x
      rw [(hΨ_deriv x).derivWithin (uniqueDiffWithinAt_Ioi x)]
      split_ifs <;> linarith [hSmin_nn x, survivalFun_nonneg ν y₁, survivalFun_nonneg ν x]
    · refine (tendsto_callPriceMeasure_atTop hν).congr' ?_
      filter_upwards [Ici_mem_atTop y₁] with x (hx : y₁ ≤ x)
      simp [Ψ, not_lt.mpr hx]
    · refine ⟨∫ y, y ∂μ, hφ_add_bot.congr' ?_⟩
      filter_upwards [Iio_mem_atBot y₀] with x (hx : x < y₀)
      rw [hΨ_eq_left x hx]
  refine ⟨hΨ_slt.measure, inferInstance, ?_, ?_⟩
  · rw [convexOrder_iff_callPriceMeasure_le_and_tendsto_sub_atBot hμ hΨ_slt.integrable_id_measure]
    simp_rw [hΨ_slt.callPriceMeasure_measure]
    refine ⟨fun x ↦ ?_, (tendsto_setIntegral_Iic_posPart_atBot (μ := μ) hν).congr' ?_⟩
    · dsimp only [Ψ, M]
      split_ifs
      · have hnn : 0 ≤ ∫ t in Set.Iic x, h t :=
          setIntegral_nonneg measurableSet_Iic fun t _ ↦ le_max_right _ _
        exact (by dsimp only [φ]; linarith : callPriceMeasure μ x ≤ φ x).trans (le_max_left _ _)
      · exact hcall x
    · filter_upwards [Iio_mem_atBot y₀] with x (hx : x < y₀)
      rw [hΨ_eq_left x hx]
      dsimp only [φ, h]; ring
  · refine isStochasticallyDominated_of_survivalFun_le fun x ↦ ?_
    rw [hΨ_slt.survivalFun_measure x, (hΨ_deriv x).derivWithin (uniqueDiffWithinAt_Ioi x)]
    split_ifs with hx₁ hx₀
    · linarith [min_le_right (survivalFun μ x) (survivalFun ν x)]
    · linarith [antitone_survivalFun ν hx₁.le]
    · linarith

/-- **Increasing convex order separation (`cx` then `st`)**: for Borel probability measures `μ, ν`
on `ℝ` with integrable identities, `IsIncreasingConvexOrder μ ν` holds if and only if there exists a
Borel probability measure `η` on `ℝ` with `ConvexOrder μ η` and `IsStochasticallyDominated η ν`. -/
theorem exists_convexOrder_isStochasticallyDominated_iff_isIncreasingConvexOrder
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    (∃ η : Measure ℝ, IsProbabilityMeasure η ∧ ConvexOrder μ η ∧
      IsStochasticallyDominated η ν) ↔ IsIncreasingConvexOrder μ ν := by
  refine ⟨fun ⟨_, _, hcx, hst⟩ ↦
    hcx.isIncreasingConvexOrder.trans (hst.isIncreasingConvexOrder hcx.hasFiniteFirstMoment_right
      (hasFiniteFirstMoment_iff.mpr ⟨inferInstance, hν⟩)), fun h_icx ↦ ?_⟩
  rcases h_icx.integral_id_le.eq_or_lt with hmean_eq | hmean_lt
  · exact ⟨ν, inferInstance,
      isIncreasingConvexOrder_and_integral_eq_iff_convexOrder.mp ⟨h_icx, hmean_eq⟩,
      IsStochasticallyDominated.refl ν⟩
  · have hcall : ∀ x : ℝ, callPriceMeasure μ x ≤ callPriceMeasure ν x :=
      callPriceMeasure_le_of_isIncreasingConvexOrder h_icx
    by_cases hne : {x : ℝ | survivalFun ν x = 1}.Nonempty
    · have hS := essInf_survivalFun_eq_one_of_lt hne
      set x₀ : ℝ := sSup {x : ℝ | survivalFun ν x = 1}
      rcases (hcall x₀).eq_or_lt with heq | hlt
      · exact exists_convexOrder_st_case1_eq hμ hν hcall hS heq
      · rcases (callPriceMeasure_nonneg μ x₀).eq_or_lt with hzero | hpos
        · exact exists_convexOrder_st_case1_zero hμ hS hzero.symm
        · exact exists_convexOrder_st_case1_lt hμ hν hcall hS hpos hlt
    · have hinf : ∀ x : ℝ, survivalFun ν x < 1 := fun x ↦
        (survivalFun_le_one ν x).lt_of_ne fun h1 ↦ hne ⟨x, h1⟩
      exact exists_convexOrder_st_case2 hμ hν hcall hmean_lt hinf

/-- **Three-way separation equivalence for `IsIncreasingConvexOrder`**: for Borel probability
measures `μ, ν` on `ℝ` with integrable identities, `IsIncreasingConvexOrder μ ν`, existence of a
`st`/`cx` separating probability measure `η`, and existence of a `cx`/`st` separating probability
measure `η` are equivalent. -/
theorem tfae_isIncreasingConvexOrder_separation {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable id μ) (hν : Integrable id ν) :
    List.TFAE [
      IsIncreasingConvexOrder μ ν,
      ∃ η : Measure ℝ, IsProbabilityMeasure η ∧
        IsStochasticallyDominated μ η ∧ ConvexOrder η ν,
      ∃ η : Measure ℝ, IsProbabilityMeasure η ∧
        ConvexOrder μ η ∧ IsStochasticallyDominated η ν] := by
  tfae_have 1 ↔ 2 :=
    (exists_isStochasticallyDominated_convexOrder_iff_isIncreasingConvexOrder hμ hν).symm
  tfae_have 1 ↔ 3 :=
    (exists_convexOrder_isStochasticallyDominated_iff_isIncreasingConvexOrder hμ hν).symm
  tfae_finish

end CxThenSt

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- Non-vacuity witness showing that increasing convex order separation is strictly nontrivial:
there exist Borel probability measures `μ, ν` on `ℝ` with integrable identities satisfying
`IsIncreasingConvexOrder μ ν`, neither `IsStochasticallyDominated μ ν` nor `ConvexOrder μ ν`, and
separating probability measures `η₁, η₂` (both distinct from `μ` and `ν`) witnessing
`μ ≼_st η₁ ≼_cx ν` and `μ ≼_cx η₂ ≼_st ν`. -/
theorem exists_strict_isIncreasingConvexOrder_separation :
    ∃ μ ν η₁ η₂ : Measure ℝ,
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      IsProbabilityMeasure η₁ ∧ IsProbabilityMeasure η₂ ∧
      Integrable id μ ∧ Integrable id ν ∧
      IsIncreasingConvexOrder μ ν ∧
      ¬ IsStochasticallyDominated μ ν ∧ ¬ ConvexOrder μ ν ∧
      η₁ ≠ μ ∧ η₁ ≠ ν ∧ IsStochasticallyDominated μ η₁ ∧ ConvexOrder η₁ ν ∧
      η₂ ≠ μ ∧ η₂ ≠ ν ∧ ConvexOrder μ η₂ ∧ IsStochasticallyDominated η₂ ν := by
  set μ : Measure ℝ := Measure.dirac 0
  set ν : Measure ℝ := barycentricBalayageMeasure (-1) 1 3
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num)
  have hμ_int : Integrable id μ := (hasFiniteFirstMoment_dirac (0 : ℝ)).integrable_id
  have hν_int : Integrable id ν :=
    (hasFiniteFirstMoment_barycentricBalayageMeasure (by norm_num) (by norm_num)
      (by norm_num)).integrable_id
  have hmean_ν : ∫ y, y ∂ν = 1 :=
    integral_id_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num)
  have h_icx : IsIncreasingConvexOrder μ ν :=
    (isIncreasingConvexOrder_dirac_of_le zero_le_one).trans
      (convexOrder_dirac_barycentricBalayageMeasure (by norm_num) (by norm_num)
        (by norm_num)).isIncreasingConvexOrder
  have h_not_cx : ¬ ConvexOrder μ ν := fun hcx ↦ by
    have hmean := hcx.integral_id_eq; rw [integral_dirac, hmean_ν] at hmean; norm_num at hmean
  have h_not_st : ¬ IsStochasticallyDominated μ ν := fun hst ↦ by
    have hcdf := (isStochasticallyDominated_iff_cdf_le μ ν).mp hst (-1 / 2)
    have hμ_cdf : cdf μ (-1 / 2) = 0 := by
      rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
      simp [show ¬ ((0 : ℝ) ≤ -1 / 2) by norm_num]
    have hν_cdf : cdf ν (-1 / 2) = 1 / 2 := by
      rw [cdf_eq_real, measureReal_def,
        barycentricBalayageMeasure_apply (-1) 1 3 measurableSet_Iic]
      have h1 : (-1 : ℝ) ∈ Set.Iic (-1 / 2 : ℝ) := by norm_num
      have h3 : ¬ ((3 : ℝ) ∈ Set.Iic (-1 / 2 : ℝ)) := by norm_num
      simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h3, Pi.one_apply, mul_one,
        mul_zero, add_zero, baryWeightLeft_apply]; norm_num
    linarith
  obtain ⟨η₁, hη₁_prob, hst₁, hcx₁⟩ :=
    (exists_isStochasticallyDominated_convexOrder_iff_isIncreasingConvexOrder hμ_int hν_int).mpr
      h_icx
  obtain ⟨η₂, hη₂_prob, hcx₂, hst₂⟩ :=
    (exists_convexOrder_isStochasticallyDominated_iff_isIncreasingConvexOrder hμ_int hν_int).mpr
      h_icx
  exact ⟨μ, ν, η₁, η₂, inferInstance, hν_prob, hη₁_prob, hη₂_prob, hμ_int, hν_int,
    h_icx, h_not_st, h_not_cx, fun h ↦ h_not_cx (h ▸ hcx₁), fun h ↦ h_not_st (h ▸ hst₁),
    hst₁, hcx₁, fun h ↦ h_not_st (h ▸ hst₂), fun h ↦ h_not_cx (h ▸ hcx₂), hcx₂, hst₂⟩

/-- Non-tautology witness for both increasing convex order separation theorems: `δ_1` and `δ_0`
admit neither a `st`/`cx` nor a `cx`/`st` separating probability measure. -/
theorem exists_not_isIncreasingConvexOrder_separation :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Integrable id μ ∧ Integrable id ν ∧
      (¬ ∃ η : Measure ℝ, IsProbabilityMeasure η ∧ IsStochasticallyDominated μ η ∧
        ConvexOrder η ν) ∧
      (¬ ∃ η : Measure ℝ, IsProbabilityMeasure η ∧ ConvexOrder μ η ∧
        IsStochasticallyDominated η ν) := by
  have h1 : Integrable id (Measure.dirac (1 : ℝ)) := (hasFiniteFirstMoment_dirac 1).integrable_id
  have h0 : Integrable id (Measure.dirac (0 : ℝ)) := (hasFiniteFirstMoment_dirac 0).integrable_id
  have hnot := not_isIncreasingConvexOrder_dirac_of_lt zero_lt_one
  exact ⟨Measure.dirac 1, Measure.dirac 0, inferInstance, inferInstance, h1, h0,
    fun h ↦ hnot ((exists_isStochasticallyDominated_convexOrder_iff_isIncreasingConvexOrder
      h1 h0).mp h),
    fun h ↦ hnot ((exists_convexOrder_isStochasticallyDominated_iff_isIncreasingConvexOrder
      h1 h0).mp h)⟩

end Witnesses

end ProbabilityTheory
