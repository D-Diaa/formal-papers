module

public import PaperLib.Analysis.PDE.OrliczElliptic.DomainSpace

/-!
# Stampacchia Truncations, Compact Support, and Essential Boundary Limits in `W1Phi`

This module develops Stampacchia truncations `PaperLib.MeasureTheory.W1Phi.posPartAbove`,
`PaperLib.MeasureTheory.W1Phi.posPart`, and `PaperLib.MeasureTheory.W1Phi.negPart` on
`PaperLib.MeasureTheory.W1Phi E Φ μ Ω`, gradient vanishing on level sets, compact-support and
continuity criteria for membership in `PaperLib.MeasureTheory.W1Phi0 E Φ μ Ω`, and the essential
boundary limit predicates `PaperLib.MeasureTheory.HasEssBoundaryUpperLimitOn`,
`PaperLib.MeasureTheory.HasEssBoundaryLowerLimitOn`, and
`PaperLib.MeasureTheory.HasEssBoundaryLimitOn` bridging to `PaperLib.MeasureTheory.W1Phi0`.

## Main declarations
* `PaperLib.MeasureTheory.W1Phi.hasWeakFDerivOn_posPartAbove`,
  `PaperLib.MeasureTheory.W1Phi.posPartAbove`, `PaperLib.MeasureTheory.W1Phi.posPart`,
  `PaperLib.MeasureTheory.W1Phi.negPart`, `PaperLib.MeasureTheory.W1Phi.value_posPartAbove_ae`,
  `PaperLib.MeasureTheory.W1Phi.gradient_posPartAbove_ae`,
  `PaperLib.MeasureTheory.W1Phi.value_posPart_ae`,
  `PaperLib.MeasureTheory.W1Phi.gradient_posPart_ae`,
  `PaperLib.MeasureTheory.W1Phi.gradient_ae_eq_zero_on_level_set`.
* `PaperLib.MeasureTheory.W1Phi.mem_w1Phi0Submodule_of_isCompact`,
  `PaperLib.MeasureTheory.W1Phi.continuous_posPartAbove`,
  `PaperLib.MeasureTheory.W1Phi.posPartAbove_mem_w1Phi0Submodule`,
  `PaperLib.MeasureTheory.W1Phi.posPart_mem_w1Phi0Submodule`.
* `PaperLib.MeasureTheory.HasEssBoundaryUpperLimitOn`,
  `PaperLib.MeasureTheory.HasEssBoundaryLowerLimitOn`,
  `PaperLib.MeasureTheory.HasEssBoundaryLimitOn`,
  `PaperLib.MeasureTheory.HasEssBoundaryLimitOn.upper`,
  `PaperLib.MeasureTheory.HasEssBoundaryLimitOn.lower`,
  `PaperLib.MeasureTheory.HasEssBoundaryLimitOn.neg`,
  `PaperLib.MeasureTheory.HasEssBoundaryLimitOn.sub_const`,
  `PaperLib.MeasureTheory.W1Phi.posPartAbove_mem_w1Phi0Submodule_of_essBoundaryUpperLimit`.
-/

public noncomputable section
open Filter MeasureTheory Set Topology TopologicalSpace
open scoped Convolution Distributions ENNReal Gradient InnerProductSpace NNReal
  RealInnerProductSpace

namespace PaperLib.MeasureTheory

/-! ### 1. Stampacchia Truncations and Level-Set Vanishing -/

section TruncationAndBoundary
variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {Φ : ℝ → ℝ} [hΦ : Fact (IsNFunction Φ)]
  {μ : Measure E} [μ.IsAddHaarMeasure]

private def W1Phi.toW1pOneOn {Ω V : Opens E} (hV : V ≤ Ω) (hμV : μ (V : Set E) ≠ ∞)
    (u : W1Phi E Φ μ Ω) : TauCeti.W1p μ V 1 :=
  have hres : (μ.restrict (Ω : Set E)).restrict (V : Set E) = μ.restrict (V : Set E) :=
    Measure.restrict_restrict_of_subset (SetLike.coe_subset_coe.2 hV)
  have hμV' : (μ.restrict (Ω : Set E)) (V : Set E) ≠ ∞ := by
    rw [Measure.restrict_apply V.isOpen.measurableSet,
      inter_eq_left.2 (SetLike.coe_subset_coe.2 hV)]
    exact hμV
  have hv1 : MemLp u.value 1 (μ.restrict (V : Set E)) := hres ▸ memLp_one_iff_integrable.2
    (OrliczSpace.integrableOn_of_measure_ne_top u.value V.isOpen.measurableSet hμV')
  have hg1 : MemLp u.gradient 1 (μ.restrict (V : Set E)) := hres ▸ memLp_one_iff_integrable.2
    (OrliczSpace.integrableOn_of_measure_ne_top u.gradient V.isOpen.measurableSet hμV')
  TauCeti.W1p.mk (hv1.toLp u.value) (hg1.toLp u.gradient) <| by
    refine ((u.hasWeakFDerivOn_prop.mono hV).congr_ae hv1.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [hg1.coeFn_toLp] with x hx; rw [hx]

/-- Weak Fréchet derivative of the Stampacchia truncation `(u - k)⁺` on `Ω` for any `k : ℝ`. -/
theorem W1Phi.hasWeakFDerivOn_posPartAbove {Ω : Opens E} (k : ℝ) (u : W1Phi E Φ μ Ω) :
    TauCeti.HasWeakFDerivOn μ Ω (fun x ↦ max (u.value x - k) 0)
      (fun x ↦ innerSL ℝ ({y | k < u.value y}.indicator u.gradient x)) := by
  rw [TauCeti.hasWeakFDerivOn_iff_forall_isCompact_closure]
  intro V hVc hVΩ
  let w := W1Phi.toW1pOneOn (SetLike.coe_subset_coe.1 (subset_closure.trans hVΩ))
    ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne u
  have hv_ae : TauCeti.W1p.value w =ᵐ[μ.restrict V] u.value := by
    dsimp only [w, W1Phi.toW1pOneOn]; rw [TauCeti.W1p.value_mk]; exact MemLp.coeFn_toLp _
  have hg_ae : TauCeti.W1p.gradient w =ᵐ[μ.restrict V] u.gradient := by
    dsimp only [w, W1Phi.toW1pOneOn]; rw [TauCeti.W1p.gradient_mk]; exact MemLp.coeFn_toLp _
  refine ((TauCeti.W1p.hasWeakFDerivOn_posPartAbove ENNReal.one_ne_top k w).congr_ae
    (hv_ae.mono fun _ hx ↦ by dsimp only; rw [hx])).congr_ae_deriv ?_
  filter_upwards [hv_ae, hg_ae] with x hvx hgx
  congr 1; by_cases hku : k < u.value x
  · simp [hku, (by rwa [hvx] : k < TauCeti.W1p.value w x), hgx]
  · simp [hku, (by rwa [hvx] : ¬ k < TauCeti.W1p.value w x)]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
lemma memOrlicz_posPartAbove_value {Ω : Opens E} {k : ℝ} (hk : 0 ≤ k)
    (u : W1Phi E Φ μ Ω) :
    MemOrlicz (toYoungFunction Φ) (fun x ↦ max (u.value x - k) 0) (μ.restrict Ω) :=
  memOrlicz_iff.2 ⟨((continuous_id.sub continuous_const).max continuous_const)
      |>.comp_aestronglyMeasurable (OrliczSpace.aestronglyMeasurable u.value),
    (eLuxemburgNorm_mono_ae hΦ.out.isYoungFunction.monotone (Eventually.of_forall fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm,
        Real.norm_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
      exact max_le ((sub_le_self _ hk).trans (le_abs_self _)) (abs_nonneg _))).trans_lt
      (OrliczSpace.eLuxemburgNorm_lt_top u.value)⟩

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
lemma memOrlicz_posPartAbove_gradient {Ω : Opens E} (k : ℝ) (u : W1Phi E Φ μ Ω) :
    MemOrlicz (toYoungFunction Φ) ({x : E | k < u.value x}.indicator u.gradient) (μ.restrict Ω) :=
  memOrlicz_iff.2 ⟨(OrliczSpace.aestronglyMeasurable u.gradient).indicator
      (measurableSet_lt measurable_const (OrliczSpace.stronglyMeasurable u.value).measurable),
    (eLuxemburgNorm_mono_ae hΦ.out.isYoungFunction.monotone (Eventually.of_forall fun x ↦ by
      by_cases hx : k < u.value x <;> simp [hx])).trans_lt
      (OrliczSpace.eLuxemburgNorm_lt_top u.gradient)⟩

/-- **Stampacchia truncation `(u - k)⁺` (`0 ≤ k`) in `W1Phi E Φ μ Ω`**, with weak gradient
`{x | k < u.value x}.indicator u.gradient`. -/
def W1Phi.posPartAbove {Ω : Opens E} {k : ℝ} (hk : 0 ≤ k) (u : W1Phi E Φ μ Ω) :
    W1Phi E Φ μ Ω where
  value := (memOrlicz_posPartAbove_value hk u).toOrliczSpace _
  gradient := (memOrlicz_posPartAbove_gradient k u).toOrliczSpace _
  hasWeakFDerivOn_prop := by
    refine ((W1Phi.hasWeakFDerivOn_posPartAbove k u).congr_ae
      (OrliczSpace.coeFn_toOrliczSpace _).symm).congr_ae_deriv ?_
    filter_upwards [OrliczSpace.coeFn_toOrliczSpace (memOrlicz_posPartAbove_gradient k u)]
      with x hx; rw [hx]

/-- Positive part `u⁺ = (u - 0)⁺` in `W1Phi E Φ μ Ω`. -/
def W1Phi.posPart {Ω : Opens E} (u : W1Phi E Φ μ Ω) : W1Phi E Φ μ Ω :=
  W1Phi.posPartAbove le_rfl u

/-- Negative part `u⁻ = (-u)⁺` in `W1Phi E Φ μ Ω`. -/
def W1Phi.negPart {Ω : Opens E} (u : W1Phi E Φ μ Ω) : W1Phi E Φ μ Ω :=
  W1Phi.posPart (-u)

theorem W1Phi.value_posPartAbove_ae {Ω : Opens E} {k : ℝ} (hk : 0 ≤ k) (u : W1Phi E Φ μ Ω) :
    ⇑(W1Phi.posPartAbove hk u).value =ᵐ[μ.restrict Ω] fun x ↦ max (u.value x - k) 0 :=
  OrliczSpace.coeFn_toOrliczSpace (memOrlicz_posPartAbove_value hk u)

theorem W1Phi.gradient_posPartAbove_ae {Ω : Opens E} {k : ℝ} (hk : 0 ≤ k) (u : W1Phi E Φ μ Ω) :
    ⇑(W1Phi.posPartAbove hk u).gradient =ᵐ[μ.restrict Ω]
      {x : E | k < u.value x}.indicator u.gradient :=
  OrliczSpace.coeFn_toOrliczSpace (memOrlicz_posPartAbove_gradient k u)

theorem W1Phi.value_posPart_ae {Ω : Opens E} (u : W1Phi E Φ μ Ω) :
    ⇑(W1Phi.posPart u).value =ᵐ[μ.restrict Ω] fun x ↦ max (u.value x) 0 := by
  filter_upwards [W1Phi.value_posPartAbove_ae le_rfl u] with x hx
  simpa only [W1Phi.posPart, sub_zero] using hx

theorem W1Phi.gradient_posPart_ae {Ω : Opens E} (u : W1Phi E Φ μ Ω) :
    ⇑(W1Phi.posPart u).gradient =ᵐ[μ.restrict Ω]
      {x : E | 0 < u.value x}.indicator u.gradient :=
  W1Phi.gradient_posPartAbove_ae le_rfl u

/-- The weak gradient of `u ∈ W1Phi E Φ μ Ω` vanishes a.e. on every level set `{x | u.value x = k}`.
-/
theorem W1Phi.gradient_ae_eq_zero_on_level_set {Ω : Opens E} (u : W1Phi E Φ μ Ω) (k : ℝ) :
    ∀ᵐ x ∂μ.restrict Ω, u.value x = k → u.gradient x = 0 := by
  have hconst : TauCeti.HasWeakFDerivOn μ Ω (fun _ : E ↦ k) 0 :=
    TauCeti.hasWeakFDerivOn_iff.2 fun _ ↦ TauCeti.hasWeakLineDerivOn_const k
  have hneg := OrliczSpace.coeFn_neg u.value
  have hsplit := (W1Phi.hasWeakFDerivOn_posPartAbove k u).sub
    (W1Phi.hasWeakFDerivOn_posPartAbove (-k) (-u))
  have hval : (fun x ↦ max (u.value x - k) 0) -
      (fun x ↦ max ((-u).value x - -k) 0) =ᵐ[μ.restrict Ω] fun x ↦ u.value x - k := by
    filter_upwards [hneg] with x hx
    change max (u.value x - k) 0 - max ((-u).value x - -k) 0 = u.value x - k
    rw [show (-u).value x = (-u.value) x from rfl, hx, Pi.neg_apply]
    rcases le_total (u.value x) k with hle | hle
    · rw [max_eq_right (sub_nonpos.2 hle), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (sub_nonneg.2 hle), max_eq_right (by linarith)]; ring
  filter_upwards [hneg, (u.hasWeakFDerivOn_prop.sub hconst).ae_eq (hsplit.congr_ae hval)]
    with x hnegx hx hlevel
  have hpos : {y | k < u.value y}.indicator (⇑u.gradient) x = 0 :=
    indicator_of_notMem (by simp [hlevel]) _
  have hneg_ind : {y | -k < (-u).value y}.indicator (⇑(-u).gradient) x = 0 := by
    refine indicator_of_notMem ?_ _
    change ¬ -k < ((-u).value : E → ℝ) x
    rw [show (-u).value = -u.value from rfl, hnegx, Pi.neg_apply, hlevel]
    exact lt_irrefl (-k)
  have hz : innerSL ℝ (u.gradient x) = 0 := by
    simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero, hpos, hneg_ind, map_zero] using hx
  exact innerSL_inj.mp (hz.trans (map_zero _).symm)

/-! ### 2. Compact Support and Continuity of Truncation in `W1Phi0` -/

omit [μ.IsAddHaarMeasure] in
private theorem W1Phi.gradient_ae_eq_zero_of_isClosed {Ω : Opens E} {K : Set E} (hK : IsClosed K)
    {u : W1Phi E Φ μ Ω} (hu : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → u.value x = 0) :
    ∀ᵐ x ∂μ.restrict Ω, x ∉ K → u.gradient x = 0 := by
  set V : Opens E := ⟨(Ω : Set E) \ K, Ω.isOpen.sdiff hK⟩
  have hvalV : ∀ᵐ x ∂μ.restrict (V : Set E), u.value x = 0 := by
    rw [ae_restrict_iff' V.isOpen.measurableSet]
    exact ((ae_restrict_iff' Ω.isOpen.measurableSet).1 hu).mono fun _ hx hxV ↦ hx hxV.1 hxV.2
  have hgradV : ∀ᵐ x ∂μ.restrict (V : Set E), u.gradient x = 0 := by
    refine ((u.hasWeakFDerivOn_prop.mono Set.sdiff_subset).ae_eq
      (TauCeti.hasWeakFDerivOn_zero.congr_ae (hvalV.mono fun _ hx ↦ hx.symm))).mono
      fun x hx ↦ ?_
    have hz : innerSL ℝ (u.gradient x) = 0 := by simpa only [Pi.zero_apply] using hx
    exact innerSL_inj.1 (hz.trans (map_zero _).symm)
  rw [ae_restrict_iff' Ω.isOpen.measurableSet]
  exact ((ae_restrict_iff' V.isOpen.measurableSet).1 hgradV).mono fun _ hx hxΩ hxK ↦
    hx ⟨hxΩ, hxK⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
private lemma memOrlicz_extendByZero {F : Type*} [NormedAddCommGroup F] {Ω : Opens E}
    (f : OrliczSpace F Φ (μ.restrict Ω)) :
    MemOrlicz (toYoungFunction Φ) ((Ω : Set E).indicator f) μ := by
  refine memOrlicz_iff.2 ⟨(OrliczSpace.stronglyMeasurable f).indicator Ω.isOpen.measurableSet
      |>.aestronglyMeasurable, ?_⟩
  have hnorm : eLuxemburgNorm (toYoungFunction Φ) ((Ω : Set E).indicator f) μ =
      eLuxemburgNorm (toYoungFunction Φ) f (μ.restrict Ω) := by
    rw [eLuxemburgNorm_def, eLuxemburgNorm_def]
    simp_rw [fun c : ℝ≥0 ↦ show ∫⁻ x, toYoungFunction Φ (‖(Ω : Set E).indicator f x‖₊ / c) ∂μ =
        ∫⁻ x, toYoungFunction Φ (‖f x‖₊ / c) ∂μ.restrict Ω by
      rw [← lintegral_indicator Ω.isOpen.measurableSet]
      refine lintegral_congr fun x ↦ by
        by_cases hx : x ∈ (Ω : Set E) <;> simp [hx, hΦ.out.map_zero]]
  rw [hnorm]; exact OrliczSpace.eLuxemburgNorm_lt_top f

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private lemma norm_le_of_ae_restrict {F : Type*} [NormedAddCommGroup F] {Ω : Opens E}
    (f : OrliczSpace F Φ μ) (g : OrliczSpace F Φ (μ.restrict Ω))
    (hae : (g : E → F) =ᵐ[μ.restrict Ω] f) : ‖g‖ ≤ ‖f‖ := by
  rw [OrliczSpace.norm_def, OrliczSpace.norm_def, luxemburgNorm_def, luxemburgNorm_def,
    eLuxemburgNorm_congr_ae hae]
  refine ENNReal.toReal_mono (OrliczSpace.eLuxemburgNorm_ne_top f) ?_
  rw [eLuxemburgNorm_def, eLuxemburgNorm_def]
  exact le_iInf₂ fun c hc ↦ le_iInf fun hint ↦
    iInf₂_le_of_le c hc (iInf_le _ ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hint))

/-- **Compact support implies membership in `w1Phi0Submodule`** under global `Δ₂`: if `K ⊆ Ω` is
compact and `u.value` vanishes a.e. outside `K`, then `u ∈ w1Phi0Submodule E Φ μ Ω`. -/
theorem W1Phi.mem_w1Phi0Submodule_of_isCompact {Ω : Opens E}
    (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ)) {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ (Ω : Set E)) {u : W1Phi E Φ μ Ω}
    (hu : ∀ᵐ x ∂μ.restrict Ω, x ∉ K → u.value x = 0) :
    u ∈ w1Phi0Submodule E Φ μ Ω := by
  classical
  have hgK := W1Phi.gradient_ae_eq_zero_of_isClosed hK.isClosed hu
  have huExt_mem := memOrlicz_extendByZero u.value
  have hgExt_mem := memOrlicz_extendByZero u.gradient
  let U : OrliczSpace ℝ Φ μ := huExt_mem.toOrliczSpace _
  let G : OrliczSpace E Φ μ := hgExt_mem.toOrliczSpace _
  have hU_ae : ∀ᵐ x ∂μ, x ∉ K → U x = 0 := by
    filter_upwards [OrliczSpace.coeFn_toOrliczSpace huExt_mem,
      (ae_restrict_iff' Ω.isOpen.measurableSet).1 hu] with x h1 h2 hxK
    rw [h1]; by_cases hxΩ : x ∈ (Ω : Set E)
    · rw [indicator_of_mem hxΩ]; exact h2 hxΩ hxK
    · rw [indicator_of_notMem hxΩ]
  have hG_ae : ∀ᵐ x ∂μ, x ∉ K → G x = 0 := by
    filter_upwards [OrliczSpace.coeFn_toOrliczSpace hgExt_mem,
      (ae_restrict_iff' Ω.isOpen.measurableSet).1 hgK] with x h1 h2 hxK
    rw [h1]; by_cases hxΩ : x ∈ (Ω : Set E)
    · rw [indicator_of_mem hxΩ]; exact h2 hxΩ hxK
    · rw [indicator_of_notMem hxΩ]
  have hU_int : Integrable U μ :=
    ((integrable_indicator_iff hK.measurableSet).2
      (OrliczSpace.integrableOn_of_measure_ne_top U hK.measurableSet hK.measure_lt_top.ne)).congr
      (hU_ae.mono fun x hx ↦ by by_cases hxK : x ∈ K <;> simp [hxK, hx])
  have hG_int : Integrable G μ :=
    ((integrable_indicator_iff hK.measurableSet).2
      (OrliczSpace.integrableOn_of_measure_ne_top G hK.measurableSet hK.measure_lt_top.ne)).congr
      (hG_ae.mono fun x hx ↦ by by_cases hxK : x ∈ K <;> simp [hxK, hx])
  have hwk_top : TauCeti.HasWeakFDerivOn μ ⊤ U (fun x ↦ innerSL ℝ (G x)) := by
    have h0 := u.hasWeakFDerivOn_prop.indicator_of_isCompact hK hKΩ hu
      (hgK.mono fun _ hx hxK ↦ by rw [hx hxK, map_zero])
    refine (h0.congr_ae ?_).congr_ae_deriv ?_
    · rw [Opens.coe_top, Measure.restrict_univ]
      exact (OrliczSpace.coeFn_toOrliczSpace huExt_mem).symm
    · rw [Opens.coe_top, Measure.restrict_univ]
      exact (OrliczSpace.coeFn_toOrliczSpace hgExt_mem).mono fun x hx ↦ by
        dsimp only; rw [hx]; by_cases hxΩ : x ∈ (Ω : Set E) <;> simp [hxΩ]
  obtain ⟨δ, hδ_pos, hthick⟩ := hK.exists_thickening_subset_open Ω.isOpen hKΩ
  let rSeq : ℕ → ℝ := fun k ↦ min (δ / 2) (1 / ((k : ℝ) + 1))
  have hr_pos : ∀ k, 0 < rSeq k := fun k ↦ lt_min (half_pos hδ_pos) (by positivity)
  let φ_seq : ℕ → ContDiffBump (0 : E) := fun k ↦
    ⟨rSeq k / 2, rSeq k, half_pos (hr_pos k), half_lt_self (hr_pos k)⟩
  have hrOut : Tendsto (fun k ↦ (φ_seq k).rOut) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (hr_pos k).le) (fun _ ↦ min_le_right _ _)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hU_lp : MemLp U 1 (μ.restrict (⊤ : Opens E)) := by
    rw [Opens.coe_top, Measure.restrict_univ]; exact memLp_one_iff_integrable.2 hU_int
  have hG_lp : MemLp G 1 (μ.restrict (⊤ : Opens E)) := by
    rw [Opens.coe_top, Measure.restrict_univ]; exact memLp_one_iff_integrable.2 hG_int
  let w : TauCeti.W1p μ ⊤ 1 := TauCeti.W1p.mk (hU_lp.toLp U) (hG_lp.toLp G) <|
    (hwk_top.congr_ae hU_lp.coeFn_toLp.symm).congr_ae_deriv
      (hG_lp.coeFn_toLp.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hwK : ∀ᵐ x ∂μ.restrict ((⊤ : Opens E) : Set E), x ∉ K →
      (w : TauCeti.Sobolev1JetLp μ ⊤ 1) x = 0 := by
    have hv : TauCeti.W1p.value w =ᵐ[μ.restrict ((⊤ : Opens E) : Set E)] K.indicator U := by
      rw [TauCeti.W1p.value_mk]
      filter_upwards [hU_lp.coeFn_toLp, ae_restrict_of_ae hU_ae] with x h1 h2
      rw [h1]; by_cases hxK : x ∈ K <;> simp [hxK, h2]
    exact (TauCeti.W1p.coe_ae_eq_zero_of_not_mem_tsupport hv).mono fun _ hx hxK ↦
      hx fun hts ↦ hxK (closure_minimal Set.support_indicator_subset hK.isClosed hts)
  have happrox : ∀ k, ∃ Ψk : 𝓓(Ω, ℝ),
      ⇑(W1Phi.ofTestFunctionₗ E Φ μ Ω Ψk).value =ᵐ[μ.restrict Ω]
        OrliczSpace.normedBumpL hΔ2 (φ_seq k) U ∧
      ⇑(W1Phi.ofTestFunctionₗ E Φ μ Ω Ψk).gradient =ᵐ[μ.restrict Ω]
        OrliczSpace.normedBumpL hΔ2 (φ_seq k) G := fun k ↦ by
    obtain ⟨Φk, hΦk⟩ := TauCeti.W1p.normedBumpL_mem_range_of_ae_eq_zero ENNReal.one_ne_top
      (φ_seq k) hK hwK
    have hval_eq : TauCeti.testFunctionLp (mu := μ) (Omega := ⊤) 1 Φk =
        TauCeti.normedBumpLp ENNReal.one_ne_top (φ_seq k) (μ.restrict ((⊤ : Opens E) : Set E))
          (hU_lp.toLp U) := by
      have h := congrArg TauCeti.W1p.value hΦk
      rwa [TauCeti.W1p.value_ofTestFunctionₗ, TauCeti.W1p.value_normedBumpL,
        TauCeti.W1p.value_mk] at h
    have hgrad_eq : TauCeti.gradientTestFunctionLp (mu := μ) (Omega := ⊤) 1 Φk =
        TauCeti.normedBumpLp ENNReal.one_ne_top (φ_seq k) (μ.restrict ((⊤ : Opens E) : Set E))
          (hG_lp.toLp G) := by
      have h := congrArg TauCeti.W1p.gradient hΦk
      rwa [TauCeti.W1p.gradient_ofTestFunctionₗ, TauCeti.W1p.gradient_normedBumpL,
        TauCeti.W1p.gradient_mk] at h
    have hΦk_ae : (Φk : E → ℝ) =ᵐ[μ] (φ_seq k).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U := by
      have h1 : ⇑(TauCeti.testFunctionLp (mu := μ) (Omega := ⊤) 1 Φk) =ᵐ[μ]
          (Φk : E → ℝ) := by
        let f1 : E → ℝ := TauCeti.testFunctionLp (mu := μ) (Omega := ⊤) 1 Φk
        have h : f1 =ᵐ[μ.restrict ((⊤ : Opens E) : Set E)] (Φk : E → ℝ) :=
          TauCeti.testFunctionLp_apply_ae (mu := μ) (Omega := ⊤) 1 Φk
        rwa [Opens.coe_top, Measure.restrict_univ] at h
      have h2 : ⇑(TauCeti.normedBumpLp ENNReal.one_ne_top (φ_seq k)
          (μ.restrict ((⊤ : Opens E) : Set E)) (hU_lp.toLp U)) =ᵐ[μ]
          (φ_seq k).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U := by
        have h := TauCeti.normedBumpLp_ae_eq_convolution ENNReal.one_ne_top (φ_seq k) hU_lp
        simpa only [Opens.coe_top, Measure.restrict_univ] using h
      exact h1.symm.trans ((EventuallyEq.of_eq (congrArg (fun z : Lp ℝ 1 _ ↦ (z : E → ℝ))
        hval_eq)).trans h2)
    have hgradΦk_ae : (fun x ↦ ∇ (Φk : E → ℝ) x) =ᵐ[μ]
        (φ_seq k).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] G := by
      have h1 : ⇑(TauCeti.gradientTestFunctionLp (mu := μ) (Omega := ⊤) 1 Φk) =ᵐ[μ]
          fun x ↦ ∇ (Φk : E → ℝ) x := by
        let f1 : E → E := TauCeti.gradientTestFunctionLp (mu := μ) (Omega := ⊤) 1 Φk
        have h : f1 =ᵐ[μ.restrict ((⊤ : Opens E) : Set E)] fun x ↦ ∇ (Φk : E → ℝ) x :=
          TauCeti.gradientTestFunctionLp_apply_ae (mu := μ) (Omega := ⊤) 1 Φk
        rwa [Opens.coe_top, Measure.restrict_univ] at h
      have h2 : ⇑(TauCeti.normedBumpLp ENNReal.one_ne_top (φ_seq k)
          (μ.restrict ((⊤ : Opens E) : Set E)) (hG_lp.toLp G)) =ᵐ[μ]
          (φ_seq k).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] G := by
        have h := TauCeti.normedBumpLp_ae_eq_convolution ENNReal.one_ne_top (φ_seq k) hG_lp
        simpa only [Opens.coe_top, Measure.restrict_univ] using h
      exact h1.symm.trans ((EventuallyEq.of_eq (congrArg (fun z : Lp E 1 _ ↦ (z : E → E))
        hgrad_eq)).trans h2)
    have hΦk_supp : tsupport (Φk : E → ℝ) ⊆ (Ω : Set E) := by
      have hconv_zero : ∀ x ∉ Metric.cthickening (δ / 2) K,
          ((φ_seq k).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] U) x = 0 := by
        intro x hx; rw [convolution_def]
        have hU_sub : ∀ᵐ y ∂μ, x - y ∉ K → U (x - y) = 0 :=
          ((μ.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp
            (show (fun z ↦ if z ∉ K then U z else 0) =ᵐ[μ] 0 from
              hU_ae.mono fun z hz ↦ by by_cases hzK : z ∈ K <;> simp [hzK, hz])).mono
            fun y hy hnot ↦ by simpa [Function.comp_apply, hnot] using hy
        refine integral_eq_zero_of_ae (hU_sub.mono fun y hy ↦ ?_)
        by_cases hyK : x - y ∈ K
        · have hdist : δ / 2 < ‖y‖ := by
            by_contra hle; push Not at hle
            have hed : edist x (x - y) ≤ ENNReal.ofReal (δ / 2) := by
              rw [edist_dist, dist_eq_norm, show x - (x - y) = y by abel]
              exact ENNReal.ofReal_le_ofReal hle
            exact hx (Metric.mem_cthickening_iff.2
              ((Metric.infEDist_le_edist_of_mem hyK).trans hed))
          have hφ0 : (φ_seq k).normed μ y = 0 := Function.notMem_support.1 fun hs ↦ by
            have hball : y ∈ Metric.ball (0 : E) (φ_seq k).rOut := by
              simpa [ContDiffBump.support_normed_eq] using hs
            rw [Metric.mem_ball, dist_zero_right] at hball
            linarith [hball, min_le_left (δ / 2) (1 / ((k : ℝ) + 1))]
          simp [hφ0]
        · simp [hy hyK]
      have hopen : IsOpen (Metric.cthickening (δ / 2) K)ᶜ :=
        Metric.isClosed_cthickening.isOpen_compl
      have heq_out : EqOn (Φk : E → ℝ) 0 (Metric.cthickening (δ / 2) K)ᶜ :=
        Measure.eqOn_open_of_ae_eq (by
          filter_upwards [ae_restrict_of_ae hΦk_ae, ae_restrict_mem hopen.measurableSet]
            with x h1 h2
          rw [h1, hconv_zero x h2]; rfl) hopen Φk.continuous.continuousOn continuousOn_const
      exact (closure_minimal (fun x hx ↦ by_contra fun hnot ↦ absurd (heq_out hnot) hx)
        Metric.isClosed_cthickening).trans ((Metric.cthickening_subset_thickening' hδ_pos
          (half_lt_self hδ_pos) K).trans hthick)
    let Ψk : 𝓓(Ω, ℝ) := ⟨(Φk : E → ℝ), Φk.contDiff, Φk.hasCompactSupport, hΦk_supp⟩
    refine ⟨Ψk, (W1Phi.value_ofTestFunctionₗ_ae Ψk).trans (ae_restrict_of_ae (hΦk_ae.trans
      (OrliczSpace.normedBumpL_ae_eq_convolution hΔ2 (φ_seq k) U
        (memLp_one_iff_integrable.2 hU_int)).symm)),
      (W1Phi.gradient_ofTestFunctionₗ_ae Ψk).trans (ae_restrict_of_ae (hgradΦk_ae.trans
      (OrliczSpace.normedBumpL_ae_eq_convolution hΔ2 (φ_seq k) G
        (memLp_one_iff_integrable.2 hG_int)).symm))⟩
  choose Ψ hΨv hΨg using happrox
  have htend_v :
      Tendsto (fun k ↦ (W1Phi.ofTestFunctionₗ E Φ μ Ω (Ψ k)).value) atTop (𝓝 u.value) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ norm_le_of_ae_restrict _ _ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.1 (OrliczSpace.tendsto_normedBumpL hΔ2 hrOut U))
    filter_upwards [OrliczSpace.coeFn_sub (W1Phi.ofTestFunctionₗ E Φ μ Ω (Ψ k)).value u.value,
      hΨv k, ae_restrict_of_ae (OrliczSpace.coeFn_sub (OrliczSpace.normedBumpL hΔ2 (φ_seq k) U) U),
      ae_restrict_of_ae (OrliczSpace.coeFn_toOrliczSpace huExt_mem),
      ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 h3 h4 hxΩ
    rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply, h4, indicator_of_mem hxΩ]
  have htend_g : Tendsto (fun k ↦ (W1Phi.ofTestFunctionₗ E Φ μ Ω (Ψ k)).gradient) atTop
      (𝓝 u.gradient) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ norm_le_of_ae_restrict _ _ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.1 (OrliczSpace.tendsto_normedBumpL hΔ2 hrOut G))
    filter_upwards [OrliczSpace.coeFn_sub (W1Phi.ofTestFunctionₗ E Φ μ Ω (Ψ k)).gradient u.gradient,
      hΨg k, ae_restrict_of_ae (OrliczSpace.coeFn_sub (OrliczSpace.normedBumpL hΔ2 (φ_seq k) G) G),
      ae_restrict_of_ae (OrliczSpace.coeFn_toOrliczSpace hgExt_mem),
      ae_restrict_mem Ω.isOpen.measurableSet] with x h1 h2 h3 h4 hxΩ
    rw [h1, Pi.sub_apply, h2, h3, Pi.sub_apply, h4, indicator_of_mem hxΩ]
  exact (w1Phi0Submodule E Φ μ Ω).isClosed.mem_of_tendsto
    (W1Phi.tendsto_iff.2 ⟨htend_v, htend_g⟩)
    (Eventually.of_forall fun k ↦ W1Phi.ofTestFunctionₗ_mem_w1Phi0Submodule (Ψ k))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private lemma memOrlicz_norm_coe {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {ν : Measure α} (f : OrliczSpace F Φ ν) :
    MemOrlicz (toYoungFunction Φ) (fun x ↦ ‖f x‖) ν :=
  memOrlicz_iff.2 ⟨(OrliczSpace.aestronglyMeasurable f).norm, by
    rw [eLuxemburgNorm_congr_nnnorm_ae (g := f) (Eventually.of_forall fun _ ↦ by simp)]
    exact OrliczSpace.eLuxemburgNorm_lt_top f⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem tendsto_orliczSpace_of_ae_dom {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {ν : Measure α} (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ))
    {g : ℕ → OrliczSpace F Φ ν} {g₀ : OrliczSpace F Φ ν} {H : OrliczSpace ℝ Φ ν}
    (hdom : ∀ n, ∀ᵐ x ∂ν, ‖g n x‖ ≤ H x) (hnn : ∀ᵐ x ∂ν, 0 ≤ H x)
    (hae : ∀ᵐ x ∂ν, Tendsto (fun n ↦ g n x) atTop (𝓝 (g₀ x))) :
    Tendsto g atTop (𝓝 g₀) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  let c : ℝ≥0 := ⟨ε / 2, (half_pos hε).le⟩; have hc : 0 < c := half_pos hε
  have hdom_mem : MemOrlicz (toYoungFunction Φ) (fun x ↦ H x + ‖g₀ x‖) ν :=
    (OrliczSpace.memOrlicz H).add hΦ.out.isYoungFunction (memOrlicz_norm_coe g₀)
  have hdom_fin : ∫⁻ x, toYoungFunction Φ (‖H x + ‖g₀ x‖‖₊ / c) ∂ν ≠ (∞ : ℝ≥0∞) :=
    ((eLuxemburgNorm_lt_top_iff_forall_lintegral_div_lt_top hΦ.out.isYoungFunction hΔ2
      hdom_mem.aestronglyMeasurable).1 hdom_mem.eLuxemburgNorm_lt_top c hc).ne
  have hlim : Tendsto (fun n ↦ ∫⁻ x, toYoungFunction Φ (‖g n x - g₀ x‖₊ / c) ∂ν) atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = ∫⁻ _ : α, (0 : ℝ≥0∞) ∂ν by simp]
    refine tendsto_lintegral_of_dominated_convergence
      (fun x ↦ toYoungFunction Φ (‖H x + ‖g₀ x‖‖₊ / c))
      (fun n ↦ hΦ.out.isYoungFunction.measurable.comp
        ((((OrliczSpace.stronglyMeasurable (g n)).sub
          (OrliczSpace.stronglyMeasurable g₀)).nnNorm).measurable.div_const c))
      (fun n ↦ ?_) hdom_fin ?_
    · filter_upwards [hdom n, hnn] with x h1 h2
      refine hΦ.out.isYoungFunction.monotone (div_le_div_of_nonneg_right ?_ zero_le)
      rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm,
        Real.norm_of_nonneg (add_nonneg h2 (norm_nonneg _))]
      exact (norm_sub_le _ _).trans (add_le_add h1 le_rfl)
    · filter_upwards [hae] with x hx
      have ht : Tendsto (fun n ↦ g n x - g₀ x) atTop (𝓝 0) := by
        simpa only [sub_self] using hx.sub (tendsto_const_nhds (x := g₀ x))
      have h3 := ((ENNReal.continuous_ofReal.comp
        (hΦ.out.continuous.comp NNReal.continuous_coe)).tendsto 0).comp
        (by simpa using ht.nnNorm.div_const c)
      simpa only [Function.comp_def, toYoungFunction_apply, NNReal.coe_div, coe_nnNorm,
        NNReal.coe_zero, zero_div, hΦ.out.map_zero, ENNReal.ofReal_zero] using h3
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds zero_lt_one))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm, OrliczSpace.norm_def, luxemburgNorm_def]
  have hle : eLuxemburgNorm (toYoungFunction Φ) (g n - g₀) ν ≤ (c : ℝ≥0∞) := by
    refine (eLuxemburgNorm_le_coe_iff hΦ.out.isYoungFunction (OrliczSpace.aestronglyMeasurable _)
      hc).2 ?_
    rw [lintegral_congr_ae ((OrliczSpace.coeFn_sub (g n) g₀).mono fun x hx ↦ by
      rw [hx, Pi.sub_apply])]
    exact (hN n hn).le
  exact (ENNReal.toReal_mono ENNReal.coe_ne_top hle).trans_lt (half_lt_self hε)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem exists_subseq_ae_and_dom_of_tendsto_orliczSpace {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {ν : Measure α} {f : ℕ → OrliczSpace F Φ ν} {f₀ : OrliczSpace F Φ ν}
    (hf : Tendsto f atTop (𝓝 f₀)) :
    ∃ (ψ : ℕ → ℕ) (H : OrliczSpace ℝ Φ ν), StrictMono ψ ∧
      (∀ᵐ x ∂ν, Tendsto (fun n ↦ f (ψ n) x) atTop (𝓝 (f₀ x))) ∧
      (∀ n, ∀ᵐ x ∂ν, ‖f (ψ n) x‖ ≤ H x) ∧ (∀ᵐ x ∂ν, 0 ≤ H x) := by
  have hnorm_zero := tendsto_iff_norm_sub_tendsto_zero.1 hf
  choose N hN using fun k : ℕ ↦
    eventually_atTop.1
      (hnorm_zero.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (1 / 2) ^ (k + 2))))
  let ψ : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  let d : ℕ → OrliczSpace ℝ Φ ν := fun k ↦
    (memOrlicz_norm_coe (f (ψ k) - f₀)).toOrliczSpace (fun x ↦ ‖(f (ψ k) - f₀) x‖)
  have hd_norm : ∀ k, ‖d k‖ ≤ (1 / 2 : ℝ) ^ (k + 2) := fun k ↦ by
    rw [OrliczSpace.norm_toOrliczSpace, luxemburgNorm_def,
      eLuxemburgNorm_congr_nnnorm_ae (g := (f (ψ k) - f₀ : OrliczSpace F Φ ν))
        (Eventually.of_forall fun _ ↦ by simp),
      ← luxemburgNorm_def, ← OrliczSpace.norm_def]
    cases k with
    | zero => exact (hN 0 (N 0) le_rfl).le
    | succ k => exact (hN (k + 1) _ (le_max_right _ _)).le
  have hpart : ∀ K : ℕ, ∫⁻ x, toYoungFunction Φ (∑ k ∈ Finset.range K, ‖f (ψ k) x - f₀ x‖₊) ∂ν ≤
      1 := fun K ↦ by
    let SK : OrliczSpace ℝ Φ ν := ∑ k ∈ Finset.range K, d k
    have hSK_norm : ‖SK‖ ≤ 1 := by
      calc ‖SK‖ ≤ ∑ k ∈ Finset.range K, ‖d k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 2) := Finset.sum_le_sum fun k _ ↦ hd_norm k
        _ = (1 / 4 : ℝ) * ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
        _ ≤ (1 / 4 : ℝ) * 2 := mul_le_mul_of_nonneg_left
            (by simpa [one_div] using sum_geometric_two_le K) (by norm_num)
        _ ≤ 1 := by norm_num
    have hSK_le : ∫⁻ x, toYoungFunction Φ ‖SK x‖₊ ∂ν ≤ 1 := by
      rw [← orliczModular_def, ← eLuxemburgNorm_le_one_iff hΦ.out.isYoungFunction
        (OrliczSpace.aestronglyMeasurable SK), ← OrliczSpace.enorm_def, ← ofReal_norm]
      exact ENNReal.ofReal_le_one.2 hSK_norm
    refine (lintegral_congr_ae ?_).symm.trans_le hSK_le
    filter_upwards [OrliczSpace.coeFn_finsetSum (Finset.range K) d,
      ae_all_iff.2 fun k ↦ OrliczSpace.coeFn_toOrliczSpace (memOrlicz_norm_coe (f (ψ k) - f₀)),
      ae_all_iff.2 fun k ↦ OrliczSpace.coeFn_sub (f (ψ k)) f₀] with x h1 h2 h3
    have hSKx : SK x = ∑ k ∈ Finset.range K, ‖f (ψ k) x - f₀ x‖ := by
      change (∑ k ∈ Finset.range K, d k) x = _
      rw [h1, Finset.sum_apply, Finset.sum_congr rfl fun k _ ↦ h2 k]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [show (f (ψ k) - f₀) x = f (ψ k) x - f₀ x from h3 k]
    rw [hSKx, Real.nnNorm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    congr 1; ext; simp
  have hmeas_part : ∀ K : ℕ, Measurable fun x ↦
      toYoungFunction Φ (∑ k ∈ Finset.range K, ‖f (ψ k) x - f₀ x‖₊) := fun K ↦
    hΦ.out.isYoungFunction.measurable.comp (Finset.measurable_sum _ fun k _ ↦
      (((OrliczSpace.stronglyMeasurable (f (ψ k))).sub
        (OrliczSpace.stronglyMeasurable f₀)).nnNorm).measurable)
  have hsup_le : ∫⁻ x, (⨆ K, toYoungFunction Φ (∑ k ∈ Finset.range K, ‖f (ψ k) x - f₀ x‖₊)) ∂ν ≤
      1 := by
    rw [lintegral_iSup hmeas_part fun K₁ K₂ hK x ↦ hΦ.out.isYoungFunction.monotone
      (Finset.sum_le_sum_of_subset (Finset.range_mono hK))]
    exact iSup_le hpart
  have hae_summ : ∀ᵐ x ∂ν, Summable (fun k ↦ ‖f (ψ k) x - f₀ x‖) := by
    filter_upwards [ae_lt_top (Measurable.iSup hmeas_part) (hsup_le.trans_lt ENNReal.one_lt_top).ne]
      with x hx
    lift (⨆ K, toYoungFunction Φ (∑ k ∈ Finset.range K, ‖f (ψ k) x - f₀ x‖₊)) to ℝ≥0 using hx.ne
      with B hB
    obtain ⟨M, hM⟩ := eventually_atTop.1
      (ENNReal.tendsto_nhds_top_iff_nnreal.1 hΦ.out.isYoungFunction.tendsto_atTop B)
    refine summable_of_sum_range_le (c := (M : ℝ)) (fun _ ↦ norm_nonneg _) fun K ↦ ?_
    have hKle : ∑ k ∈ Finset.range K, ‖f (ψ k) x - f₀ x‖₊ ≤ M := by
      by_contra hgt; push Not at hgt
      have h2 : toYoungFunction Φ (∑ k ∈ Finset.range K, ‖f (ψ k) x - f₀ x‖₊) ≤ (B : ℝ≥0∞) := by
        rw [hB]
        exact le_iSup (fun K ↦ toYoungFunction Φ (∑ k ∈ Finset.range K, ‖f (ψ k) x - f₀ x‖₊)) K
      exact ((hM _ hgt.le).trans_le h2).false
    simpa only [NNReal.coe_sum, coe_nnNorm] using NNReal.coe_le_coe.2 hKle
  let S : α → ℝ := fun x ↦ ∑' k, ‖f (ψ k) x - f₀ x‖
  have hS_meas : AEStronglyMeasurable S ν := aestronglyMeasurable_of_tendsto_ae atTop
    (fun K ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
      ((OrliczSpace.stronglyMeasurable (f (ψ k))).sub
        (OrliczSpace.stronglyMeasurable f₀)).norm.aestronglyMeasurable)
    (hae_summ.mono fun x hx ↦ hx.hasSum.tendsto_sum_nat)
  have hS_mem : MemOrlicz (toYoungFunction Φ) S ν := by
    refine memOrlicz_iff.2 ⟨hS_meas, (eLuxemburgNorm_le_one_iff hΦ.out.isYoungFunction
      hS_meas |>.2 ?_).trans_lt ENNReal.one_lt_top⟩
    rw [orliczModular_def]
    refine (lintegral_mono_ae (hae_summ.mono fun x hx ↦ ?_)).trans hsup_le
    let Sx : ℝ≥0 := ⟨S x, tsum_nonneg fun _ ↦ norm_nonneg _⟩
    have h1 : Tendsto (fun K ↦ ∑ k ∈ Finset.range K, ‖f (ψ k) x - f₀ x‖₊) atTop (𝓝 Sx) := by
      rw [← NNReal.tendsto_coe]; exact hx.hasSum.tendsto_sum_nat.congr fun K ↦ by simp
    have h2 : Tendsto (fun K ↦ toYoungFunction Φ (∑ k ∈ Finset.range K, ‖f (ψ k) x - f₀ x‖₊))
        atTop (𝓝 (toYoungFunction Φ Sx)) := by
      have hc := ((ENNReal.continuous_ofReal.comp
        (hΦ.out.continuous.comp NNReal.continuous_coe)).tendsto Sx).comp h1
      simpa [Function.comp_def, toYoungFunction_apply] using hc
    change toYoungFunction Φ ‖S x‖₊ ≤ _
    rw [show ‖S x‖₊ = Sx from NNReal.eq (Real.norm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _))]
    exact le_of_tendsto' h2 fun K ↦ le_iSup
      (fun K ↦ toYoungFunction Φ (∑ k ∈ Finset.range K, ‖f (ψ k) x - f₀ x‖₊)) K
  let H : OrliczSpace ℝ Φ ν := (memOrlicz_norm_coe f₀).toOrliczSpace _ + hS_mem.toOrliczSpace S
  refine ⟨ψ, H, hψ_mono, hae_summ.mono fun x hx ↦ tendsto_iff_norm_sub_tendsto_zero.2
    (hx.tendsto_cofinite_zero.mono_left Filter.atTop_le_cofinite), fun n ↦ ?_, ?_⟩
  · filter_upwards [OrliczSpace.coeFn_add ((memOrlicz_norm_coe f₀).toOrliczSpace _)
        (hS_mem.toOrliczSpace S),
      OrliczSpace.coeFn_toOrliczSpace (memOrlicz_norm_coe f₀),
      OrliczSpace.coeFn_toOrliczSpace hS_mem, hae_summ] with x hH hf0 hS hx
    rw [hH, Pi.add_apply, hf0, hS]
    calc ‖f (ψ n) x‖ = ‖f₀ x + (f (ψ n) x - f₀ x)‖ := by rw [add_sub_cancel]
      _ ≤ ‖f₀ x‖ + ‖f (ψ n) x - f₀ x‖ := norm_add_le _ _
      _ ≤ ‖f₀ x‖ + S x := add_le_add le_rfl (hx.le_tsum n fun _ _ ↦ norm_nonneg _)
  · filter_upwards [OrliczSpace.coeFn_add ((memOrlicz_norm_coe f₀).toOrliczSpace _)
        (hS_mem.toOrliczSpace S),
      OrliczSpace.coeFn_toOrliczSpace (memOrlicz_norm_coe f₀),
      OrliczSpace.coeFn_toOrliczSpace hS_mem] with x hH hf0 hS
    rw [hH, Pi.add_apply, hf0, hS]
    exact add_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)

/-- **Continuity of Stampacchia truncation `u ↦ (u - k)⁺`** (`0 ≤ k`) on `W1Phi E Φ μ Ω` under
global `Δ₂`. -/
theorem W1Phi.continuous_posPartAbove {Ω : Opens E} (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ))
    {k : ℝ} (hk : 0 ≤ k) :
    Continuous (W1Phi.posPartAbove (E := E) (Φ := Φ) (μ := μ) (Ω := Ω) hk) := by
  rw [continuous_iff_seqContinuous]; intro a u ha
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have ⟨hv_tend, hg_tend⟩ := W1Phi.tendsto_iff.1 (ha.comp hns)
  obtain ⟨ψ₁, Hv, hψ₁, hv_ae, hv_dom, hv_nn⟩ :=
    exists_subseq_ae_and_dom_of_tendsto_orliczSpace hv_tend
  obtain ⟨ψ₂, Hg, hψ₂, hg_ae, hg_dom, hg_nn⟩ :=
    exists_subseq_ae_and_dom_of_tendsto_orliczSpace (hg_tend.comp hψ₁.tendsto_atTop)
  let ms : ℕ → ℕ := ψ₁ ∘ ψ₂
  refine ⟨ms, W1Phi.tendsto_iff.2
    ⟨tendsto_orliczSpace_of_ae_dom hΔ2 (H := Hv) (fun n ↦ ?_) hv_nn ?_,
     tendsto_orliczSpace_of_ae_dom hΔ2 (H := Hg) (fun n ↦ ?_) hg_nn ?_⟩⟩
  · filter_upwards [W1Phi.value_posPartAbove_ae hk (a (ns (ms n))), hv_dom (ψ₂ n)] with x hx h3
    dsimp only [Function.comp_def]
    rw [hx, Real.norm_of_nonneg (le_max_right _ _)]
    exact (max_le ((sub_le_self _ hk).trans (le_abs_self _)) (abs_nonneg _)).trans
      (by simpa [ms] using h3)
  · filter_upwards [hv_ae, ae_all_iff.2 fun n ↦ W1Phi.value_posPartAbove_ae hk (a (ns (ms n))),
      W1Phi.value_posPartAbove_ae hk u] with x hlim h1 h2
    have hcont_m : Continuous fun t : ℝ ↦ max (t - k) 0 :=
      (continuous_id.sub (continuous_const (y := k))).max (continuous_const (y := 0))
    rw [h2]
    exact ((hcont_m.tendsto (u.value x)).comp (hlim.comp hψ₂.tendsto_atTop)).congr fun n ↦ by
      dsimp only [Function.comp_def]; exact (h1 n).symm
  · filter_upwards [W1Phi.gradient_posPartAbove_ae hk (a (ns (ms n))), hg_dom n] with x hx h3
    dsimp only [Function.comp_def]
    rw [hx]
    have h3' : ‖(a (ns (ms n))).gradient x‖ ≤ Hg x := by
      simpa only [Function.comp_def, ms] using h3
    by_cases hlt : k < (a (ns (ms n))).value x
    · simpa only [Set.mem_ofPred_eq, hlt, indicator_of_mem] using h3'
    · simp only [Set.mem_ofPred_eq, hlt, not_false_eq_true, indicator_of_notMem, norm_zero]
      exact (norm_nonneg _).trans h3'
  · filter_upwards [hv_ae, hg_ae, W1Phi.gradient_ae_eq_zero_on_level_set u k,
      ae_all_iff.2 fun n ↦ W1Phi.gradient_posPartAbove_ae hk (a (ns (ms n))),
      W1Phi.gradient_posPartAbove_ae hk u] with x hlv hlg hlev h1 h2
    have hlv' : Tendsto (fun n ↦ (a (ns (ms n))).value x) atTop (𝓝 (u.value x)) :=
      hlv.comp hψ₂.tendsto_atTop
    rcases lt_trichotomy k (u.value x) with hlt | heq | hgt
    · rw [h2, indicator_of_mem hlt]
      refine hlg.congr' ((hlv'.eventually (eventually_gt_nhds hlt)).mono fun n hn ↦ ?_)
      change (a (ns (ms n))).gradient x = (W1Phi.posPartAbove hk (a (ns (ms n)))).gradient x
      rw [h1 n, indicator_of_mem hn]
    · have hu0 : u.gradient x = 0 := hlev heq.symm
      rw [h2, indicator_of_notMem (by simp [heq])]
      refine tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero_norm (fun n ↦ ?_) (by simpa [hu0] using hlg.norm))
      dsimp only [Function.comp_def]; rw [h1 n, sub_zero, norm_norm]
      change ‖{x_1 | k < (a (ns (ms n))).value x_1}.indicator (a (ns (ms n))).gradient x‖ ≤
        ‖(a (ns (ms n))).gradient x‖
      by_cases hx : k < (a (ns (ms n))).value x <;> simp [hx]
    · exact tendsto_const_nhds.congr' ((hlv'.eventually (eventually_lt_nhds hgt)).mono fun n hn ↦ by
        dsimp only [Function.comp_def]
        rw [h1 n, h2, indicator_of_notMem (not_lt.2 hgt.le),
          indicator_of_notMem (not_lt.2 hn.le)])

/-- **Truncation above `k ≥ 0` preserves `w1Phi0Submodule E Φ μ Ω`** under global `Δ₂`. -/
theorem W1Phi.posPartAbove_mem_w1Phi0Submodule {Ω : Opens E}
    (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ)) {k : ℝ} (hk : 0 ≤ k) {u : W1Phi E Φ μ Ω}
    (hu : u ∈ w1Phi0Submodule E Φ μ Ω) :
    W1Phi.posPartAbove hk u ∈ w1Phi0Submodule E Φ μ Ω := by
  refine w1Phi0Submodule_subset_of_isClosed
    ((w1Phi0Submodule E Φ μ Ω).isClosed.preimage (W1Phi.continuous_posPartAbove hΔ2 hk)) ?_ hu
  intro φ
  refine W1Phi.mem_w1Phi0Submodule_of_isCompact hΔ2 φ.hasCompactSupport φ.tsupport_subset ?_
  filter_upwards [W1Phi.value_posPartAbove_ae hk (W1Phi.ofTestFunctionₗ E Φ μ Ω φ),
    W1Phi.value_ofTestFunctionₗ_ae (Φ := Φ) φ] with x hx hφ hxK
  rw [hx, hφ, image_eq_zero_of_notMem_tsupport hxK, max_eq_right (sub_nonpos.2 hk)]

/-- **Positive part preserves `w1Phi0Submodule E Φ μ Ω`** under global `Δ₂`. -/
theorem W1Phi.posPart_mem_w1Phi0Submodule {Ω : Opens E}
    (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ)) {u : W1Phi E Φ μ Ω}
    (hu : u ∈ w1Phi0Submodule E Φ μ Ω) :
    W1Phi.posPart u ∈ w1Phi0Submodule E Φ μ Ω :=
  W1Phi.posPartAbove_mem_w1Phi0Submodule hΔ2 le_rfl hu

/-! ### 3. Essential Boundary Limit Predicates and Boundary Bridge -/

section EssBoundaryLimits
variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]

/-- Essential upper boundary limit `ess limsup_{x → y, x ∈ Ω} u(x) ≤ ψ(y)` at every
`y ∈ frontier Ω ∩ S`. -/
def HasEssBoundaryUpperLimitOn (ν : Measure X) (Ω : Set X) (u ψ : X → ℝ) (S : Set X) : Prop :=
  ∀ y ∈ frontier Ω ∩ S, ∀ ε > 0, ∃ r > 0,
    ∀ᵐ x ∂ν.restrict (Ω ∩ Metric.ball y r), u x ≤ ψ y + ε

theorem hasEssBoundaryUpperLimitOn_def (ν : Measure X) (Ω : Set X) (u ψ : X → ℝ) (S : Set X) :
    HasEssBoundaryUpperLimitOn ν Ω u ψ S ↔
      ∀ y ∈ frontier Ω ∩ S, ∀ ε > 0, ∃ r > 0,
        ∀ᵐ x ∂ν.restrict (Ω ∩ Metric.ball y r), u x ≤ ψ y + ε := Iff.rfl

@[grind =]
theorem hasEssBoundaryUpperLimitOn_iff {ν : Measure X} {Ω : Set X} {u ψ : X → ℝ} {S : Set X} :
    HasEssBoundaryUpperLimitOn ν Ω u ψ S ↔
      ∀ y ∈ frontier Ω ∩ S, ∀ ε > 0, ∃ r > 0,
        ∀ᵐ x ∂ν.restrict (Ω ∩ Metric.ball y r), u x ≤ ψ y + ε := Iff.rfl

/-- Essential lower boundary limit `ess liminf_{x → y, x ∈ Ω} u(x) ≥ ψ(y)` at every
`y ∈ frontier Ω ∩ S`. -/
def HasEssBoundaryLowerLimitOn (ν : Measure X) (Ω : Set X) (u ψ : X → ℝ) (S : Set X) : Prop :=
  ∀ y ∈ frontier Ω ∩ S, ∀ ε > 0, ∃ r > 0,
    ∀ᵐ x ∂ν.restrict (Ω ∩ Metric.ball y r), ψ y - ε ≤ u x

theorem hasEssBoundaryLowerLimitOn_def (ν : Measure X) (Ω : Set X) (u ψ : X → ℝ) (S : Set X) :
    HasEssBoundaryLowerLimitOn ν Ω u ψ S ↔
      ∀ y ∈ frontier Ω ∩ S, ∀ ε > 0, ∃ r > 0,
        ∀ᵐ x ∂ν.restrict (Ω ∩ Metric.ball y r), ψ y - ε ≤ u x := Iff.rfl

@[grind =]
theorem hasEssBoundaryLowerLimitOn_iff {ν : Measure X} {Ω : Set X} {u ψ : X → ℝ} {S : Set X} :
    HasEssBoundaryLowerLimitOn ν Ω u ψ S ↔
      ∀ y ∈ frontier Ω ∩ S, ∀ ε > 0, ∃ r > 0,
        ∀ᵐ x ∂ν.restrict (Ω ∩ Metric.ball y r), ψ y - ε ≤ u x := Iff.rfl

/-- Two-sided essential boundary limit `ess lim_{x → y, x ∈ Ω} u(x) = ψ(y)` at every
`y ∈ frontier Ω ∩ S`. -/
def HasEssBoundaryLimitOn (ν : Measure X) (Ω : Set X) (u ψ : X → ℝ) (S : Set X) : Prop :=
  ∀ y ∈ frontier Ω ∩ S, ∀ ε > 0, ∃ r > 0,
    ∀ᵐ x ∂ν.restrict (Ω ∩ Metric.ball y r), |u x - ψ y| ≤ ε

theorem hasEssBoundaryLimitOn_def (ν : Measure X) (Ω : Set X) (u ψ : X → ℝ) (S : Set X) :
    HasEssBoundaryLimitOn ν Ω u ψ S ↔
      ∀ y ∈ frontier Ω ∩ S, ∀ ε > 0, ∃ r > 0,
        ∀ᵐ x ∂ν.restrict (Ω ∩ Metric.ball y r), |u x - ψ y| ≤ ε := Iff.rfl

@[grind =]
theorem hasEssBoundaryLimitOn_iff {ν : Measure X} {Ω : Set X} {u ψ : X → ℝ} {S : Set X} :
    HasEssBoundaryLimitOn ν Ω u ψ S ↔
      ∀ y ∈ frontier Ω ∩ S, ∀ ε > 0, ∃ r > 0,
        ∀ᵐ x ∂ν.restrict (Ω ∩ Metric.ball y r), |u x - ψ y| ≤ ε := Iff.rfl

theorem HasEssBoundaryLimitOn.upper {ν : Measure X} {Ω : Set X} {u ψ : X → ℝ} {S : Set X}
    (h : HasEssBoundaryLimitOn ν Ω u ψ S) : HasEssBoundaryUpperLimitOn ν Ω u ψ S :=
  fun y hy ε hε ↦ let ⟨r, hr, hae⟩ := h y hy ε hε; ⟨r, hr, hae.mono fun _ hx ↦ by
    linarith [(abs_le.1 hx).2]⟩

theorem HasEssBoundaryLimitOn.lower {ν : Measure X} {Ω : Set X} {u ψ : X → ℝ} {S : Set X}
    (h : HasEssBoundaryLimitOn ν Ω u ψ S) : HasEssBoundaryLowerLimitOn ν Ω u ψ S :=
  fun y hy ε hε ↦ let ⟨r, hr, hae⟩ := h y hy ε hε; ⟨r, hr, hae.mono fun _ hx ↦ by
    linarith [(abs_le.1 hx).1]⟩

theorem HasEssBoundaryLimitOn.neg {ν : Measure X} {Ω : Set X} {u ψ : X → ℝ} {S : Set X}
    (h : HasEssBoundaryLimitOn ν Ω u ψ S) : HasEssBoundaryLimitOn ν Ω (-u) (-ψ) S :=
  fun y hy ε hε ↦ let ⟨r, hr, hae⟩ := h y hy ε hε; ⟨r, hr, hae.mono fun _ hx ↦ by
    simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hx⟩

theorem HasEssBoundaryLimitOn.sub_const {ν : Measure X} {Ω : Set X} {u ψ : X → ℝ} {S : Set X}
    (h : HasEssBoundaryLimitOn ν Ω u ψ S) (c : ℝ) :
    HasEssBoundaryLimitOn ν Ω (fun x ↦ u x - c) (fun x ↦ ψ x - c) S :=
  fun y hy ε hε ↦ let ⟨r, hr, hae⟩ := h y hy ε hε; ⟨r, hr, hae.mono fun _ hx ↦ by
    simpa only [sub_sub_sub_cancel_right] using hx⟩

end EssBoundaryLimits

/-- **Essential boundary upper limit implies `(u - M)⁺ ∈ W^{1,\Phi}_0(\Omega)`**: on a bounded open
set `Ω`, under global `Δ₂`, if `M ≥ 0` and `ess limsup_{x → y, x ∈ Ω} u(x) ≤ M` at every boundary
point `y ∈ frontier Ω`, then `W1Phi.posPartAbove hM u ∈ w1Phi0Submodule E Φ μ Ω`. -/
theorem W1Phi.posPartAbove_mem_w1Phi0Submodule_of_essBoundaryUpperLimit {Ω : Opens E}
    (hΩ : Bornology.IsBounded (Ω : Set E)) (hΔ2 : SatisfiesDelta2 (toYoungFunction Φ))
    {u : W1Phi E Φ μ Ω} {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ y ∈ frontier (Ω : Set E), ∀ ε > 0, ∃ r > 0,
      ∀ᵐ x ∂μ.restrict ((Ω : Set E) ∩ Metric.ball y r), u.value x ≤ M + ε) :
    W1Phi.posPartAbove hM u ∈ w1Phi0Submodule E Φ μ Ω := by
  have hμΩ : μ (Ω : Set E) ≠ ∞ := hΩ.measure_lt_top.ne
  have hmem_eps : ∀ ε : ℝ, ∀ hε : 0 < ε,
      W1Phi.posPartAbove (add_nonneg hM hε.le) u ∈ w1Phi0Submodule E Φ μ Ω := by
    intro ε hε
    have hfront_cpt : IsCompact (frontier (Ω : Set E)) :=
      hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    choose r hr hrae using fun y : frontier (Ω : Set E) ↦ hbd y.1 y.2 ε hε
    obtain ⟨t, ht⟩ := hfront_cpt.elim_finite_subcover
      (fun y : frontier (Ω : Set E) ↦ Metric.ball y.1 (r y)) (fun _ ↦ Metric.isOpen_ball)
      (fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball_self (hr ⟨y, hy⟩)⟩)
    let U : Set E := ⋃ y ∈ t, Metric.ball y.1 (r y)
    have hK_cpt : IsCompact (closure (Ω : Set E) \ U) :=
      hΩ.isCompact_closure.diff (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
    have hKΩ : closure (Ω : Set E) \ U ⊆ (Ω : Set E) := fun x ⟨hxc, hxU⟩ ↦
      by_contra fun hxΩ ↦ hxU (ht ⟨hxc, fun hxi ↦ hxΩ (interior_subset hxi)⟩)
    have hae_U : ∀ᵐ x ∂μ.restrict Ω, x ∈ U → u.value x ≤ M + ε := by
      have hall : ∀ y : t, ∀ᵐ x ∂μ.restrict Ω, x ∈ Metric.ball y.1.1 (r y.1) → u.value x ≤ M + ε :=
        fun y ↦ by
          have h1 := (ae_restrict_iff' (Ω.isOpen.measurableSet.inter
            Metric.isOpen_ball.measurableSet)).1 (hrae y.1)
          rw [ae_restrict_iff' Ω.isOpen.measurableSet]
          exact h1.mono fun x hx hxΩ hxb ↦ hx ⟨hxΩ, hxb⟩
      filter_upwards [ae_all_iff.2 hall] with x hx hxU
      rcases mem_iUnion₂.1 hxU with ⟨y, hyt, hxb⟩; exact hx ⟨y, hyt⟩ hxb
    refine W1Phi.mem_w1Phi0Submodule_of_isCompact hΔ2 hK_cpt hKΩ ?_
    filter_upwards [W1Phi.value_posPartAbove_ae (add_nonneg hM hε.le) u,
      ae_restrict_mem Ω.isOpen.measurableSet, hae_U] with x hval hxΩ hU_le hxK
    have hxU : x ∈ U := by_contra fun hnot ↦ hxK ⟨subset_closure hxΩ, hnot⟩
    rw [hval, max_eq_right (sub_nonpos.2 (hU_le hxU))]
  let one : W1Phi E Φ μ Ω := W1Phi.const hμΩ 1
  have hshift : ∀ {k : ℝ} (hk : 0 ≤ k),
      W1Phi.posPart (u - k • one) = W1Phi.posPartAbove hk u := fun {k} hk ↦ by
    refine W1Phi.ext (OrliczSpace.ext ?_)
    filter_upwards [W1Phi.value_posPart_ae (u - k • one), W1Phi.value_posPartAbove_ae hk u,
      OrliczSpace.coeFn_sub u.value (k • one.value), OrliczSpace.coeFn_smul k one.value,
      W1Phi.value_const_ae (Φ := Φ) (μ := μ) hμΩ 1] with x h1 h2 h3 h4 h5
    rw [h1, h2]; change max ((u.value - k • one.value) x) 0 = max (u.value x - k) 0
    rw [h3, Pi.sub_apply, h4, Pi.smul_apply, h5, smul_eq_mul, mul_one]
  have hcont : Continuous fun ε : ℝ ↦ W1Phi.posPart (u - (M + ε) • one) :=
    (W1Phi.continuous_posPartAbove hΔ2 le_rfl).comp
      (continuous_const.sub ((continuous_const.add continuous_id).smul continuous_const))
  rw [← hshift hM]
  refine (w1Phi0Submodule E Φ μ Ω).isClosed.mem_of_tendsto
    (by simpa only [add_zero] using
      (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [hshift (add_nonneg hM hε.le)]; exact hmem_eps ε hε

end TruncationAndBoundary

end PaperLib.MeasureTheory
