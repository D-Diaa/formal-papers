module

public import PaperLib.Probability.RoughPath.Sewing

/-!
# Quantitative Dyadic Gubinelli Sewing and L. C. Young Integration

Develops quantitative dyadic Gubinelli sewing and L. C. Young integration in
`namespace PaperLib.ProbabilityTheory.RoughPathSewing` using standard Lean axioms on top of
`RoughPath.sewingMap` and `RoughPath.youngIntegral`.

## Main definitions

This module introduces no new data definitions; it states quantitative bounds, uniqueness
theorems, and integration laws for `RoughPath.sewingMap`, `RoughPath.youngIntegral`,
`RoughPath.germCoboundary`, `RoughPath.IsOrderedAdditiveOn`, `RoughPath.IsChaslesAdditiveOn`,
and `HolderOnWith`.

## Main results

- `PaperLib.ProbabilityTheory.RoughPathSewing.sewingMap_unique_of_isOrderedAdditiveOn`,
  `PaperLib.ProbabilityTheory.RoughPathSewing.sewingMap_unique_of_isChaslesAdditiveOn`,
  `PaperLib.ProbabilityTheory.RoughPathSewing.gubinelliSewingLemma_holderGtOne_uniqueAdd`:
  ordered- and Chasles-additive uniqueness and the quantitative dyadic Gubinelli sewing lemma
  (together with internal quadratic and critical `μ = 1` divergence witnesses).
- `PaperLib.ProbabilityTheory.RoughPathSewing.youngIntegral_unique_of_isChaslesAdditiveOn`:
  Young–Love Chasles-additive uniqueness characterization for `RoughPath.youngIntegral`.
- `PaperLib.ProbabilityTheory.RoughPathSewing.holderOnWith_youngIntegral`,
  `PaperLib.ProbabilityTheory.RoughPathSewing.youngIntegral_mul_ibp`,
  `PaperLib.ProbabilityTheory.RoughPathSewing.youngIntegral_comp_youngIntegral`: Hölder regularity
  of the indefinite Young integral, Young integration by parts, and the Young substitution law.

## References

- M. Gubinelli, *Controlling rough paths*, J. Funct. Anal. **216** (2004), no. 1, 86–140,
  DOI `10.1016/j.jfa.2004.01.002`.
- L. C. Young, *An inequality of the Hölder type, connected with Stieltjes integration*,
  Acta Math. **67** (1936), 251–282, DOI `10.1007/bf02401743`.
- P. K. Friz and M. Hairer, *A Course on Rough Paths*, Springer, 2014,
  DOI `10.1007/978-3-319-08332-2`.
-/

public section

open scoped NNReal Topology

namespace PaperLib.ProbabilityTheory.RoughPathSewing

/-! ### 1. Quantitative Dyadic Gubinelli Sewing Lemma -/

section GubinelliSewing

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- Uniqueness of ordered-additive functionals close to a sewing germ `Ξ` at exponent `μ > 1`. -/
theorem sewingMap_unique_of_isOrderedAdditiveOn {a b C C' μ : ℝ} {Ξ I : ℝ × ℝ → E}
    (hμ : 1 < μ) (hC : 0 ≤ C)
    (hcob : ∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
      s ≤ u → u ≤ t → ‖RoughPath.germCoboundary Ξ (s, u, t)‖ ≤ C * (t - s) ^ μ)
    (hI : RoughPath.IsOrderedAdditiveOn I (Set.Icc a b))
    (hb : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
      ‖I (s, t) - Ξ (s, t)‖ ≤ C' * (t - s) ^ μ) :
    ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
      I (s, t) = RoughPath.sewingMap Ξ (s, t) :=
  RoughPath.eq_sewingMap_of_isOrderedAdditiveOn_of_continuousOn_control (C := C')
    (RoughPath.isControlOn_timeControl (Set.Icc a b))
    RoughPath.continuous_timeControl.continuousOn hμ hC
    (fun s u t hs hu ht hsu hut ↦ by
      rw [RoughPath.timeControl_of_le (hsu.trans hut)]; exact hcob hs hu ht hsu hut)
    hI (fun s t hs ht hst ↦ by rw [RoughPath.timeControl_of_le hst]; exact hb hs ht hst)

/-- Uniqueness of Chasles-additive functionals on `[a, b]` close to `Ξ` at exponent `μ > 1`. -/
theorem sewingMap_unique_of_isChaslesAdditiveOn {a b C C' μ : ℝ} {Ξ I : ℝ × ℝ → E}
    (hμ : 1 < μ) (hC : 0 ≤ C)
    (hcob : ∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
      s ≤ u → u ≤ t → ‖RoughPath.germCoboundary Ξ (s, u, t)‖ ≤ C * (t - s) ^ μ)
    (hI : RoughPath.IsChaslesAdditiveOn I (Set.Icc a b))
    (hb : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
      ‖I (s, t) - Ξ (s, t)‖ ≤ C' * |t - s| ^ μ) :
    ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b →
      I (s, t) = RoughPath.sewingMap Ξ (s, t) := by
  have hcob' : ∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
      s ≤ u → u ≤ t → ‖RoughPath.germCoboundary Ξ (s, u, t)‖ ≤
        C * (RoughPath.timeControl (s, t) : ℝ) ^ μ := fun s u t hs hu ht hsu hut ↦ by
    rw [RoughPath.timeControl_of_le (hsu.trans hut)]; exact hcob hs hu ht hsu hut
  have hsew := RoughPath.isChaslesAdditiveOn_sewingMap (RoughPath.isControlOn_timeControl _)
    RoughPath.continuous_timeControl.continuousOn hμ hC hcob'
  have hord := sewingMap_unique_of_isOrderedAdditiveOn hμ hC hcob hI.isOrderedAdditiveOn
    fun s t hs ht hst ↦ by simpa [abs_of_nonneg (sub_nonneg.mpr hst)] using hb hs ht hst
  intro s t hs ht
  rcases le_or_gt s t with hst | hts
  · exact hord hs ht hst
  · rw [hI.swap_eq_neg ht hs, hsew.swap_eq_neg ht hs, hord ht hs hts.le]

/-- **Quantitative dyadic Gubinelli sewing lemma**: `RoughPath.sewingMap Ξ` is Chasles-additive,
the dyadic limit of `RoughPath.dyadicGermSum n Ξ`, satisfies the sharp Friz–Hairer bound
`C / (1 - 2 ^ (1 - μ)) * (t - s) ^ μ`, and is unique among ordered- and Chasles-additive maps. -/
theorem gubinelliSewingLemma_holderGtOne_uniqueAdd {a b C μ : ℝ} {Ξ : ℝ × ℝ → E}
    (hμ : 1 < μ) (hC : 0 ≤ C)
    (hcob : ∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
      s ≤ u → u ≤ t → ‖RoughPath.germCoboundary Ξ (s, u, t)‖ ≤ C * (t - s) ^ μ) :
    RoughPath.IsChaslesAdditiveOn (RoughPath.sewingMap Ξ) (Set.Icc a b) ∧
    (∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
      Filter.Tendsto (fun n ↦ RoughPath.dyadicGermSum n Ξ (s, t)) Filter.atTop
        (𝓝 (RoughPath.sewingMap Ξ (s, t)))) ∧
    (∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
      ‖RoughPath.sewingMap Ξ (s, t) - Ξ (s, t)‖ ≤
        (C / (1 - (2 : ℝ) ^ (1 - μ))) * (t - s) ^ μ) ∧
    (∀ ⦃I : ℝ × ℝ → E⦄ ⦃C' : ℝ⦄, RoughPath.IsOrderedAdditiveOn I (Set.Icc a b) →
      (∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
        ‖I (s, t) - Ξ (s, t)‖ ≤ C' * (t - s) ^ μ) →
      ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
        I (s, t) = RoughPath.sewingMap Ξ (s, t)) ∧
    (∀ ⦃I : ℝ × ℝ → E⦄ ⦃C' : ℝ⦄, RoughPath.IsChaslesAdditiveOn I (Set.Icc a b) →
      (∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
        ‖I (s, t) - Ξ (s, t)‖ ≤ C' * |t - s| ^ μ) →
      ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b →
        I (s, t) = RoughPath.sewingMap Ξ (s, t)) := by
  have hcob' : ∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
      s ≤ u → u ≤ t → ‖RoughPath.germCoboundary Ξ (s, u, t)‖ ≤
        C * (RoughPath.timeControl (s, t) : ℝ) ^ μ := fun s u t hs hu ht hsu hut ↦ by
    rw [RoughPath.timeControl_of_le (hsu.trans hut)]; exact hcob hs hu ht hsu hut
  exact ⟨RoughPath.isChaslesAdditiveOn_sewingMap (RoughPath.isControlOn_timeControl _)
      RoughPath.continuous_timeControl.continuousOn hμ hC hcob',
    fun s t hs ht hst ↦ RoughPath.tendsto_dyadicGermSum_sewingMap
      (RoughPath.isControlOn_timeControl _)
      RoughPath.continuous_timeControl.continuousOn hμ hC hcob' hs ht hst,
    fun s t hs ht hst ↦ RoughPath.norm_sewingMap_sub_le hμ hC hcob hs ht hst,
    fun I C' hI hb ↦ sewingMap_unique_of_isOrderedAdditiveOn hμ hC hcob hI hb,
    fun I C' hI hb ↦ sewingMap_unique_of_isChaslesAdditiveOn hμ hC hcob hI hb⟩

/-- Nontrivial scalar witness on `[0, 1]`: `Ξ(s, t) = s * (t - s)` sews to `(t ^ 2 - s ^ 2) / 2`
with `sewingMap Ξ (0, 1) = 1 / 2 ≠ 0`. -/
private theorem gubinelliSewingLemma_nontrivial_witness :
    let Ξ : ℝ × ℝ → ℝ := fun st ↦ st.1 * (st.2 - st.1)
    (∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc (0 : ℝ) 1 → u ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      s ≤ u → u ≤ t → ‖RoughPath.germCoboundary Ξ (s, u, t)‖ ≤ 1 * (t - s) ^ (2 : ℝ)) ∧
    (∀ ⦃s t : ℝ⦄, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      RoughPath.sewingMap Ξ (s, t) = (t ^ 2 - s ^ 2) / 2) ∧
    RoughPath.sewingMap Ξ (0, 1) = (1 / 2 : ℝ) := by
  intro Ξ
  have hcob : ∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc (0 : ℝ) 1 → u ∈ Set.Icc (0 : ℝ) 1 →
      t ∈ Set.Icc (0 : ℝ) 1 → s ≤ u → u ≤ t →
      ‖RoughPath.germCoboundary Ξ (s, u, t)‖ ≤ 1 * (t - s) ^ (2 : ℝ) := fun s u t _ _ _ hsu hut ↦ by
    have hid : RoughPath.germCoboundary Ξ (s, u, t) = -(u - s) * (t - u) := by
      simp only [RoughPath.germCoboundary_apply, Ξ]; ring
    rw [hid, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hsu),
      abs_of_nonneg (sub_nonneg.mpr hut), one_mul, Real.rpow_two]; nlinarith
  have huniq := sewingMap_unique_of_isChaslesAdditiveOn (a := 0) (b := 1) (C := 1) (C' := 1)
    (μ := 2) (I := fun st : ℝ × ℝ ↦ (st.2 ^ 2 - st.1 ^ 2) / 2)
    one_lt_two zero_le_one hcob (fun _ _ _ _ _ _ ↦ by ring) fun s t _ _ hst ↦ by
      have hdiff : (t ^ 2 - s ^ 2) / 2 - Ξ (s, t) = (t - s) ^ 2 / 2 := by dsimp only [Ξ]; ring
      rw [hdiff, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        abs_of_nonneg (sub_nonneg.mpr hst), Real.rpow_two, one_mul]; nlinarith [sq_nonneg (t - s)]
  refine ⟨hcob, fun s t hs ht ↦ (huniq hs ht).symm, ?_⟩
  have h01 := (huniq ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).symm; norm_num at h01; exact h01

/-- Critical exponent `μ = 1` divergence witness: `RoughPath.criticalLogGerm` satisfies the
`μ = 1` coboundary bound `0 ≤ δΞ(s, u, t) ≤ t - s`, yet its dyadic sums diverge to `-∞` at
`(0, 1)`. -/
private theorem sewing_criticalExponent_divergence_witness :
    (∀ ⦃s u t : ℝ⦄, s ≤ u → u ≤ t →
      ‖RoughPath.germCoboundary RoughPath.criticalLogGerm (s, u, t)‖ ≤ 1 * (t - s) ^ (1 : ℝ)) ∧
    Filter.Tendsto (fun n ↦ RoughPath.dyadicGermSum n RoughPath.criticalLogGerm (0, 1))
      Filter.atTop Filter.atBot ∧
    ¬ ∃ L : ℝ, Filter.Tendsto (fun n ↦ RoughPath.dyadicGermSum n RoughPath.criticalLogGerm (0, 1))
      Filter.atTop (𝓝 L) :=
  ⟨fun s u t hsu hut ↦ by
    obtain ⟨h0, h1⟩ := RoughPath.germCoboundary_criticalLogGerm_bounds hsu hut
    rwa [Real.norm_eq_abs, abs_of_nonneg h0, one_mul, Real.rpow_one],
    RoughPath.tendsto_dyadicGermSum_criticalLogGerm_atBot,
    RoughPath.not_exists_tendsto_dyadicGermSum_criticalLogGerm⟩

end GubinelliSewing

/-! ### 2. L. C. Young Integral, Young–Love Uniqueness, Regularity, and Integration by Parts -/

section YoungIntegration

/-- Extract the explicit norm increment bound from a `HolderOnWith` estimate on a subset of `ℝ`. -/
lemma norm_sub_le_of_holderOnWith {E' : Type*} [SeminormedAddCommGroup E']
    {C r : ℝ≥0} {f : ℝ → E'} {S : Set ℝ} (hf : HolderOnWith C r f S) :
    ∀ ⦃s t : ℝ⦄, s ∈ S → t ∈ S → ‖f t - f s‖ ≤ (C : ℝ) * |t - s| ^ (r : ℝ) := by
  intro s t hs ht
  have h := hf.dist_le ht hs
  rwa [dist_eq_norm, Real.dist_eq] at h

/-- Construct a `HolderOnWith` certificate on a subset of `ℝ` from a norm increment bound. -/
lemma holderOnWith_of_norm_sub_le {E' : Type*} [SeminormedAddCommGroup E']
    {C r : ℝ≥0} {f : ℝ → E'} {S : Set ℝ}
    (hf : ∀ ⦃s t : ℝ⦄, s ∈ S → t ∈ S → ‖f t - f s‖ ≤ (C : ℝ) * |t - s| ^ (r : ℝ)) :
    HolderOnWith C r f S := by
  intro x hx y hy
  rw [edist_dist, dist_eq_norm, edist_dist, Real.dist_eq]
  refine (ENNReal.ofReal_le_ofReal (hf hy hx)).trans_eq ?_
  rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) r.coe_nonneg]

/-- Lift a scalar `HolderOnWith` function to a scalar-multiple operator valued in `ℝ →L[ℝ] ℝ`. -/
lemma holderOnWith_smul_id {C α : ℝ≥0} {f : ℝ → ℝ} {S : Set ℝ}
    (hf : HolderOnWith C α f S) :
    HolderOnWith C α (fun r ↦ f r • ContinuousLinearMap.id ℝ ℝ) S := by
  refine holderOnWith_of_norm_sub_le fun s t hs ht ↦ ?_
  have hsub : f t • ContinuousLinearMap.id ℝ ℝ - f s • ContinuousLinearMap.id ℝ ℝ =
      (f t - f s) • ContinuousLinearMap.id ℝ ℝ := by ext; simp
  rw [hsub]
  refine (ContinuousLinearMap.opNorm_smul_le (f t - f s) (ContinuousLinearMap.id ℝ ℝ)).trans ?_
  rw [ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
  simpa only [Real.norm_eq_abs] using norm_sub_le_of_holderOnWith hf hs ht

/-- Pointwise sum of two `α`-Hölder functions on `S` is `α`-Hölder with constant `C₁ + C₂`. -/
lemma holderOnWith_add_fun {E' : Type*} [SeminormedAddCommGroup E']
    {C₁ C₂ α : ℝ≥0} {f g : ℝ → E'} {S : Set ℝ}
    (hf : HolderOnWith C₁ α f S) (hg : HolderOnWith C₂ α g S) :
    HolderOnWith (C₁ + C₂) α (fun r ↦ f r + g r) S := by
  refine holderOnWith_of_norm_sub_le fun s t hs ht ↦ ?_
  have h1 := norm_sub_le_of_holderOnWith hf hs ht
  have h2 := norm_sub_le_of_holderOnWith hg hs ht
  calc ‖(f t + g t) - (f s + g s)‖ = ‖(f t - f s) + (g t - g s)‖ := by congr 1; abel
    _ ≤ ‖f t - f s‖ + ‖g t - g s‖ := norm_add_le _ _
    _ ≤ ((C₁ + C₂ : ℝ≥0) : ℝ) * |t - s| ^ (α : ℝ) := by
        push_cast; linarith

private lemma norm_le_of_holderOnWith {E' : Type*} [SeminormedAddCommGroup E']
    {a b : ℝ} {C α : ℝ≥0} {f : ℝ → E'} (hf : HolderOnWith C α f (Set.Icc a b))
    {u : ℝ} (hu : u ∈ Set.Icc a b) :
    ‖f u‖ ≤ ‖f a‖ + (C : ℝ) * (b - a) ^ (α : ℝ) := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hu.1.trans hu.2⟩
  have h1 := norm_sub_le_of_holderOnWith hf ha hu
  rw [abs_of_nonneg (sub_nonneg.mpr hu.1)] at h1
  have hp := Real.rpow_le_rpow (sub_nonneg.mpr hu.1) (sub_le_sub_right hu.2 a) α.coe_nonneg
  have hfa : ‖f u‖ ≤ ‖f a‖ + ‖f u - f a‖ := (norm_add_le _ _).trans_eq' (by congr 1; abel)
  linarith [mul_le_mul_of_nonneg_left hp C.coe_nonneg]

/-- Pointwise product of two real-valued `α`-Hölder functions on `[a, b]` is `α`-Hölder. -/
lemma holderOnWith_mul_Icc {a b : ℝ} {C₁ C₂ α : ℝ≥0} {f g : ℝ → ℝ}
    (hf : HolderOnWith C₁ α f (Set.Icc a b)) (hg : HolderOnWith C₂ α g (Set.Icc a b))
    (hab : a ≤ b) : ∃ C : ℝ≥0, HolderOnWith C α (fun r ↦ f r * g r) (Set.Icc a b) := by
  let Mf : ℝ := |f a| + (C₁ : ℝ) * (b - a) ^ (α : ℝ)
  let Mg : ℝ := |g a| + (C₂ : ℝ) * (b - a) ^ (α : ℝ)
  let Ctot : ℝ := Mf * (C₂ : ℝ) + Mg * (C₁ : ℝ)
  have hMf0 : 0 ≤ Mf :=
    add_nonneg (abs_nonneg _) (mul_nonneg C₁.coe_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab) _))
  have hMg0 : 0 ≤ Mg :=
    add_nonneg (abs_nonneg _) (mul_nonneg C₂.coe_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab) _))
  have hCtot0 : 0 ≤ Ctot :=
    add_nonneg (mul_nonneg hMf0 C₂.coe_nonneg) (mul_nonneg hMg0 C₁.coe_nonneg)
  refine ⟨Real.toNNReal Ctot, holderOnWith_of_norm_sub_le fun s t hs ht ↦ ?_⟩
  have hfs := norm_sub_le_of_holderOnWith hf hs ht
  have hgs := norm_sub_le_of_holderOnWith hg hs ht
  have hft : |f t| ≤ Mf := by simpa only [Real.norm_eq_abs] using norm_le_of_holderOnWith hf ht
  have hgs' : |g s| ≤ Mg := by simpa only [Real.norm_eq_abs] using norm_le_of_holderOnWith hg hs
  rw [Real.norm_eq_abs] at hfs hgs ⊢
  calc |f t * g t - f s * g s| = |f t * (g t - g s) + (f t - f s) * g s| := by congr 1; ring
    _ ≤ |f t| * |g t - g s| + |f t - f s| * |g s| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ Mf * ((C₂ : ℝ) * |t - s| ^ (α : ℝ)) + ((C₁ : ℝ) * |t - s| ^ (α : ℝ)) * Mg := by gcongr
    _ = (Real.toNNReal Ctot : ℝ) * |t - s| ^ (α : ℝ) := by
      rw [Real.coe_toNNReal _ hCtot0]; dsimp only [Ctot]; ring

/-- Finite pointwise sum of `α`-Hölder functions on `S` is `α`-Hölder on `S`. -/
lemma holderOnWith_finset_sum_fun {E' ι' : Type*} [SeminormedAddCommGroup E']
    {α : ℝ≥0} {S_ind : Finset ι'} {f : ι' → ℝ → E'} {S : Set ℝ}
    (hf : ∀ i ∈ S_ind, ∃ C_i : ℝ≥0, HolderOnWith C_i α (f i) S) :
    ∃ C : ℝ≥0, HolderOnWith C α (fun r ↦ ∑ i ∈ S_ind, f i r) S := by
  classical
  induction S_ind using Finset.induction_on with
  | empty => exact ⟨0, holderOnWith_of_norm_sub_le fun _ _ _ _ ↦ by simp⟩
  | insert i s hi ih =>
    obtain ⟨Ci, hCi⟩ := hf i (Finset.mem_insert_self i s)
    obtain ⟨Cs, hCs⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    exact ⟨Ci + Cs, by simpa only [Finset.sum_insert hi] using holderOnWith_add_fun hCi hCs⟩

section YoungCore

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Young–Love Chasles-additive uniqueness**: for `p, q > 0` with `1 / p + 1 / q > 1`, if
`X : ℝ → V` is `(1 / p)`-Hölder with constant `C_X` and `Y : ℝ → V →L[ℝ] F` is `(1 / q)`-Hölder
with constant `C_Y` on `[a, b]`, then `RoughPath.youngIntegral Y X` is uniquely characterized among
Chasles-additive maps on `[a, b]` within `O(|t - s| ^ (1 / p + 1 / q))` of `Y s (X t - X s)`. -/
theorem youngIntegral_unique_of_isChaslesAdditiveOn {a b p q C_X C_Y : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hpq : 1 < 1 / p + 1 / q) (hCX : 0 ≤ C_X) (hCY : 0 ≤ C_Y)
    {X : ℝ → V} {Y : ℝ → V →L[ℝ] F}
    (hX : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → ‖X t - X s‖ ≤ C_X * |t - s| ^ (1 / p))
    (hY : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → ‖Y t - Y s‖ ≤ C_Y * |t - s| ^ (1 / q)) :
    ∀ ⦃I : ℝ × ℝ → F⦄ ⦃C' : ℝ⦄, RoughPath.IsChaslesAdditiveOn I (Set.Icc a b) →
      (∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
        ‖I (s, t) - Y s (X t - X s)‖ ≤ C' * |t - s| ^ (1 / p + 1 / q)) →
      ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b →
        I (s, t) = RoughPath.youngIntegral Y X (s, t) := by
  have hcob : ∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
      s ≤ u → u ≤ t → ‖RoughPath.germCoboundary (RoughPath.youngGerm Y X) (s, u, t)‖ ≤
        (C_Y * C_X) * (t - s) ^ (1 / p + 1 / q) := fun s u t hs hu ht hsu hut ↦
    RoughPath.norm_germCoboundary_youngGerm_le (one_div_pos.mpr hp).le (one_div_pos.mpr hq).le
      hCX hCY hX hY hs hu ht hsu hut
  intro I C' hI hb s t hs ht
  simpa only [RoughPath.youngIntegral_apply, RoughPath.youngGerm_apply] using
    sewingMap_unique_of_isChaslesAdditiveOn hpq (mul_nonneg hCY hCX) hcob hI
      (fun u v hu hv huv ↦ by simpa only [RoughPath.youngGerm_apply] using hb hu hv huv) hs ht

omit [CompleteSpace F] in
/-- Congruence of `RoughPath.youngIntegral` for integrands and paths agreeing on `[a, b]`. -/
theorem youngIntegral_congr_Icc {a b : ℝ} {Y₁ Y₂ : ℝ → V →L[ℝ] F} {X₁ X₂ : ℝ → V}
    (hY : ∀ r ∈ Set.Icc a b, Y₁ r = Y₂ r) (hX : ∀ r ∈ Set.Icc a b, X₁ r = X₂ r) :
    ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b →
      RoughPath.youngIntegral Y₁ X₁ (s, t) = RoughPath.youngIntegral Y₂ X₂ (s, t) := by
  have hle : ∀ ⦃u v : ℝ⦄, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v →
      RoughPath.youngIntegral Y₁ X₁ (u, v) = RoughPath.youngIntegral Y₂ X₂ (u, v) := by
    intro u v hu hv huv
    have hsub : Set.Icc u v ⊆ Set.Icc a b := (convex_Icc a b).ordConnected.out hu hv
    have hd : (fun n ↦ RoughPath.dyadicGermSum n (RoughPath.youngGerm Y₁ X₁) (u, v)) =
        (fun n ↦ RoughPath.dyadicGermSum n (RoughPath.youngGerm Y₂ X₂) (u, v)) := funext fun n ↦ by
      simp only [RoughPath.dyadicGermSum_apply, RoughPath.partitionGermSum_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk1 := hsub (RoughPath.dyadicInterpNode_mem_Icc n huv k.castSucc)
      have hk2 := hsub (RoughPath.dyadicInterpNode_mem_Icc n huv k.succ)
      simp only [RoughPath.youngGerm_apply, hY _ hk1, hX _ hk1, hX _ hk2]
    simp only [RoughPath.youngIntegral_apply, RoughPath.sewingMap_def, huv, ↓reduceIte]
    rw [hd]
  intro s t hs ht
  rcases le_or_gt s t with hst | hts
  · exact hle hs ht hst
  · rw [RoughPath.youngIntegral_apply, RoughPath.youngIntegral_apply,
      RoughPath.sewingMap_swap_of_lt _ hts, RoughPath.sewingMap_swap_of_lt _ hts,
      ← RoughPath.youngIntegral_apply, ← RoughPath.youngIntegral_apply, hle ht hs hts.le]

omit [CompleteSpace F] in
/-- Evaluating `RoughPath.youngIntegral` against a constant linear map `L : V →L[ℝ] F`. -/
theorem youngIntegral_const_left (L : V →L[ℝ] F) (X : ℝ → V) (s t : ℝ) :
    RoughPath.youngIntegral (fun _ ↦ L) X (s, t) = L (X t - X s) := by
  have hg : RoughPath.youngGerm (fun _ ↦ L) X = RoughPath.chordalIncrement (fun r ↦ L (X r)) := by
    ext ⟨u, v⟩; simp [map_sub]
  rw [RoughPath.youngIntegral_apply, hg, RoughPath.sewingMap_chordalIncrement, ← map_sub]

omit [CompleteSpace F] in
/-- Evaluating `RoughPath.youngIntegral` with zero integrand vanishes. -/
theorem youngIntegral_zero_left (X : ℝ → V) (s t : ℝ) :
    RoughPath.youngIntegral (fun _ ↦ (0 : V →L[ℝ] F)) X (s, t) = 0 := by
  simpa using youngIntegral_const_left (0 : V →L[ℝ] F) X s t

omit [CompleteSpace F] in
/-- Evaluating `RoughPath.youngIntegral` against the zero path vanishes. -/
theorem youngIntegral_zero_right (Y : ℝ → V →L[ℝ] F) (s t : ℝ) :
    RoughPath.youngIntegral Y (fun _ ↦ (0 : V)) (s, t) = 0 := by
  have hg : RoughPath.youngGerm Y (fun _ ↦ (0 : V)) =
    RoughPath.chordalIncrement (fun _ ↦ (0 : F)) := by
    ext ⟨u, v⟩; simp
  rw [RoughPath.youngIntegral_apply, hg, RoughPath.sewingMap_chordalIncrement, sub_self]

omit [CompleteSpace F] in
private lemma youngGerm_coboundary_of_holder {a b : ℝ} {α β C_X C_Y : ℝ≥0}
    {X : ℝ → V} {Y : ℝ → V →L[ℝ] F}
    (hX : HolderOnWith C_X α X (Set.Icc a b)) (hY : HolderOnWith C_Y β Y (Set.Icc a b)) :
    ∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ u → u ≤ t →
      ‖RoughPath.germCoboundary (RoughPath.youngGerm Y X) (s, u, t)‖ ≤
        ((C_Y : ℝ) * (C_X : ℝ)) * (RoughPath.timeControl (s, t) : ℝ) ^ ((α : ℝ) + (β : ℝ)) := by
  intro s u t hs hu ht hsu hut
  rw [RoughPath.timeControl_of_le (hsu.trans hut)]
  exact RoughPath.norm_germCoboundary_youngGerm_le α.coe_nonneg β.coe_nonneg C_X.coe_nonneg
    C_Y.coe_nonneg (norm_sub_le_of_holderOnWith hX) (norm_sub_le_of_holderOnWith hY)
    hs hu ht hsu hut

/-- Left additivity of `RoughPath.youngIntegral` on `[a, b]`. -/
theorem youngIntegral_add_left {a b : ℝ} {α β C_X C₁ C₂ : ℝ≥0}
    (hαβ : 1 < (α : ℝ) + (β : ℝ)) {X : ℝ → V} {Y₁ Y₂ : ℝ → V →L[ℝ] F}
    (hX : HolderOnWith C_X α X (Set.Icc a b))
    (hY₁ : HolderOnWith C₁ β Y₁ (Set.Icc a b)) (hY₂ : HolderOnWith C₂ β Y₂ (Set.Icc a b)) :
    ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b →
      RoughPath.youngIntegral (fun r ↦ Y₁ r + Y₂ r) X (s, t) =
        RoughPath.youngIntegral Y₁ X (s, t) + RoughPath.youngIntegral Y₂ X (s, t) := by
  have hg : RoughPath.youngGerm (fun r ↦ Y₁ r + Y₂ r) X =
      RoughPath.youngGerm Y₁ X + RoughPath.youngGerm Y₂ X := by ext ⟨u, v⟩; simp
  intro s t hs ht
  simp only [RoughPath.youngIntegral_apply, hg]
  exact RoughPath.sewingMap_add (RoughPath.isControlOn_timeControl _)
    RoughPath.continuous_timeControl.continuousOn hαβ (by positivity) (by positivity)
    (youngGerm_coboundary_of_holder hX hY₁) (youngGerm_coboundary_of_holder hX hY₂) hs ht

/-- Left scalar linearity of `RoughPath.youngIntegral` on `[a, b]`. -/
theorem youngIntegral_smul_left {a b : ℝ} {α β C_X C_Y : ℝ≥0}
    (hαβ : 1 < (α : ℝ) + (β : ℝ)) (c : ℝ) {X : ℝ → V} {Y : ℝ → V →L[ℝ] F}
    (hX : HolderOnWith C_X α X (Set.Icc a b)) (hY : HolderOnWith C_Y β Y (Set.Icc a b)) :
    ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b →
      RoughPath.youngIntegral (fun r ↦ c • Y r) X (s, t) =
        c • RoughPath.youngIntegral Y X (s, t) := by
  have hg : RoughPath.youngGerm (fun r ↦ c • Y r) X = c • RoughPath.youngGerm Y X := by
    ext ⟨u, v⟩; simp
  intro s t hs ht
  simp only [RoughPath.youngIntegral_apply, hg]
  exact RoughPath.sewingMap_smul (RoughPath.isControlOn_timeControl _)
    RoughPath.continuous_timeControl.continuousOn hαβ (by positivity)
    (youngGerm_coboundary_of_holder hX hY) c hs ht

/-- Finite-sum left linearity of `RoughPath.youngIntegral` on `[a, b]`. -/
theorem youngIntegral_finset_sum_left {ι' : Type*} {a b : ℝ} {α β C_X : ℝ≥0}
    (hαβ : 1 < (α : ℝ) + (β : ℝ)) (S_ind : Finset ι')
    {X : ℝ → V} {Y : ι' → ℝ → V →L[ℝ] F}
    (hX : HolderOnWith C_X α X (Set.Icc a b))
    (hY : ∀ i ∈ S_ind, ∃ C_i : ℝ≥0, HolderOnWith C_i β (Y i) (Set.Icc a b)) :
    ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b →
      RoughPath.youngIntegral (fun r ↦ ∑ i ∈ S_ind, Y i r) X (s, t) =
        ∑ i ∈ S_ind, RoughPath.youngIntegral (Y i) X (s, t) := by
  classical
  induction S_ind using Finset.induction_on with
  | empty =>
    intro s t _ _
    have h0 : (fun r ↦ ∑ i ∈ (∅ : Finset ι'), Y i r) = fun _ ↦ (0 : V →L[ℝ] F) := by ext r; simp
    rw [Finset.sum_empty, h0, youngIntegral_zero_left]
  | insert i s hi ih =>
    intro s₀ t₀ hs₀ ht₀
    obtain ⟨Ci, hCi⟩ := hY i (Finset.mem_insert_self i s)
    obtain ⟨Cs, hCs⟩ := holderOnWith_finset_sum_fun fun j hj ↦ hY j (Finset.mem_insert_of_mem hj)
    have hcongr : RoughPath.youngIntegral (fun r ↦ ∑ j ∈ insert i s, Y j r) X (s₀, t₀) =
        RoughPath.youngIntegral (fun r ↦ Y i r + ∑ j ∈ s, Y j r) X (s₀, t₀) :=
      youngIntegral_congr_Icc (fun r _ ↦ Finset.sum_insert hi) (fun _ _ ↦ rfl) hs₀ ht₀
    rw [hcongr, youngIntegral_add_left hαβ hX hCi hCs hs₀ ht₀,
      Finset.sum_insert hi, ih (fun j hj ↦ hY j (Finset.mem_insert_of_mem hj)) hs₀ ht₀]

/-- `α`-Hölder regularity of the indefinite Young integral `t ↦ youngIntegral Y X (s₀, t)`
on `[a, b]`. -/
theorem holderOnWith_youngIntegral {a b : ℝ} {α β C_X C_Y : ℝ≥0}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : 1 < (α : ℝ) + (β : ℝ))
    {X : ℝ → V} {Y : ℝ → V →L[ℝ] F}
    (hX : HolderOnWith C_X α X (Set.Icc a b)) (hY : HolderOnWith C_Y β Y (Set.Icc a b))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc a b) :
    ∃ C_Z : ℝ≥0,
      HolderOnWith C_Z α (fun t ↦ RoughPath.youngIntegral Y X (s₀, t)) (Set.Icc a b) := by
  have hab : a ≤ b := hs₀.1.trans hs₀.2
  have hchasles := RoughPath.isChaslesAdditiveOn_youngIntegral_of_holderOnWith hα hβ hαβ hX hY
  let M_Y : ℝ := ‖Y a‖ + (C_Y : ℝ) * (b - a) ^ (β : ℝ)
  let K_rem : ℝ := (C_Y : ℝ) * (C_X : ℝ) / (1 - (2 : ℝ) ^ (1 - (α : ℝ) - (β : ℝ)))
  let C_Z : ℝ := M_Y * (C_X : ℝ) + K_rem * (b - a) ^ (β : ℝ)
  have h1mr : 0 < 1 - (2 : ℝ) ^ (1 - (α : ℝ) - (β : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have hK0 : 0 ≤ K_rem := div_nonneg (mul_nonneg C_Y.coe_nonneg C_X.coe_nonneg) h1mr.le
  have hMY0 : 0 ≤ M_Y :=
    add_nonneg (norm_nonneg _) (mul_nonneg C_Y.coe_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab) _))
  have hCZ0 : 0 ≤ C_Z :=
    add_nonneg (mul_nonneg hMY0 C_X.coe_nonneg)
      (mul_nonneg hK0 (Real.rpow_nonneg (sub_nonneg.mpr hab) _))
  have hord : ∀ ⦃u v : ℝ⦄, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v →
      ‖RoughPath.youngIntegral Y X (s₀, v) - RoughPath.youngIntegral Y X (s₀, u)‖ ≤
        (Real.toNNReal C_Z : ℝ) * (v - u) ^ (α : ℝ) := fun u v hu hv huv ↦ by
    rw [(hchasles.eq_sub_of_basepoint hs₀ hu hv).symm]
    have hpow : (v - u) ^ ((α : ℝ) + (β : ℝ)) ≤ (b - a) ^ (β : ℝ) * (v - u) ^ (α : ℝ) := by
      rcases eq_or_lt_of_le (sub_nonneg.mpr huv) with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (NNReal.coe_pos.mpr hα).ne',
        mul_zero]
      · rw [Real.rpow_add hpos]
        have hβ_le := Real.rpow_le_rpow hpos.le (sub_le_sub hv.2 hu.1) β.coe_nonneg
        exact (mul_le_mul_of_nonneg_left hβ_le (Real.rpow_nonneg hpos.le _)).trans_eq (by ring)
    have hYu := norm_le_of_holderOnWith hY hu
    calc ‖RoughPath.youngIntegral Y X (u, v)‖
        ≤ ‖Y u‖ * (C_X : ℝ) * (v - u) ^ (α : ℝ) + K_rem * (v - u) ^ ((α : ℝ) + (β : ℝ)) :=
          RoughPath.norm_youngIntegral_le_of_holderOnWith hα hβ hαβ hX hY hu hv huv
      _ ≤ M_Y * (C_X : ℝ) * (v - u) ^ (α : ℝ) +
          K_rem * ((b - a) ^ (β : ℝ) * (v - u) ^ (α : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hYu C_X.coe_nonneg)
            (Real.rpow_nonneg (sub_nonneg.mpr huv) _)) (mul_le_mul_of_nonneg_left hpow hK0)
      _ = (Real.toNNReal C_Z : ℝ) * (v - u) ^ (α : ℝ) := by
          rw [Real.coe_toNNReal _ hCZ0]; dsimp only [C_Z]; ring
  refine ⟨Real.toNNReal C_Z, holderOnWith_of_norm_sub_le fun u v hu hv ↦ ?_⟩
  rcases le_or_gt u v with huv | hvu
  · simpa [abs_of_nonneg (sub_nonneg.mpr huv)] using hord hu hv huv
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hvu.le)]; exact hord hv hu hvu.le

/-- Scalar Young integration by parts on `[a, b]`. -/
theorem youngIntegral_mul_ibp {a b : ℝ} {α β C_f C_g : ℝ≥0}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : 1 < (α : ℝ) + (β : ℝ))
    {f g : ℝ → ℝ} (hf : HolderOnWith C_f α f (Set.Icc a b))
    (hg : HolderOnWith C_g β g (Set.Icc a b)) :
    ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b →
      f t * g t - f s * g s =
        RoughPath.youngIntegral (fun r ↦ f r • ContinuousLinearMap.id ℝ ℝ) g (s, t) +
          RoughPath.youngIntegral (fun r ↦ g r • ContinuousLinearMap.id ℝ ℝ) f (s, t) := by
  have h1c := RoughPath.isChaslesAdditiveOn_youngIntegral_of_holderOnWith
    hβ hα (by linarith) hg (holderOnWith_smul_id hf)
  have h2c := RoughPath.isChaslesAdditiveOn_youngIntegral_of_holderOnWith
    hα hβ hαβ hf (holderOnWith_smul_id hg)
  let den : ℝ := 1 - (2 : ℝ) ^ (1 - (α : ℝ) - (β : ℝ))
  have hden : 0 < den := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  let K : ℝ := (C_f : ℝ) * (C_g : ℝ) + 2 * ((C_f : ℝ) * (C_g : ℝ) / den)
  have hK0 : 0 ≤ K := by positivity
  let I₁ := RoughPath.youngIntegral (fun r ↦ f r • ContinuousLinearMap.id ℝ ℝ) g
  let I₂ := RoughPath.youngIntegral (fun r ↦ g r • ContinuousLinearMap.id ℝ ℝ) f
  let Δ : ℝ × ℝ → ℝ := fun st ↦ (f st.2 * g st.2 - f st.1 * g st.1) - (I₁ st + I₂ st)
  have hzero := RoughPath.eq_zero_of_additive_of_rpow_sub_le (Ξ := Δ) (C := Real.toNNReal K)
    (fun s u t hs hu ht _ _ ↦ by dsimp only [Δ, I₁, I₂]; linarith [h1c hs hu ht, h2c hs hu ht])
    (fun s t hs ht hst ↦ by
      have hfs := norm_sub_le_of_holderOnWith hf hs ht
      have hgs := norm_sub_le_of_holderOnWith hg hs ht
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at hfs hgs
      have hrpow : (t - s) ^ (α : ℝ) * (t - s) ^ (β : ℝ) = (t - s) ^ ((α : ℝ) + (β : ℝ)) := by
        rcases eq_or_lt_of_le (sub_nonneg.mpr hst) with h0 | hpos
        · have hne : (α : ℝ) + (β : ℝ) ≠ 0 := by
            linarith [NNReal.coe_pos.mpr hα, NNReal.coe_pos.mpr hβ]
          rw [← h0, Real.zero_rpow (NNReal.coe_pos.mpr hα).ne', Real.zero_rpow hne, zero_mul]
        · exact (Real.rpow_add hpos _ _).symm
      have hfg : |f t * g t - f s * g s - (f s * (g t - g s) + g s * (f t - f s))| ≤
          (C_f : ℝ) * (C_g : ℝ) * (t - s) ^ ((α : ℝ) + (β : ℝ)) := by
        rw [show f t * g t - f s * g s - (f s * (g t - g s) + g s * (f t - f s)) =
            (f t - f s) * (g t - g s) by ring, abs_mul]
        exact (mul_le_mul hfs hgs (abs_nonneg _) (by positivity)).trans_eq
          (by rw [← hrpow]; ring)
      have hb₁ := RoughPath.norm_youngIntegral_sub_youngGerm_le_of_holderOnWith
        hβ hα (by linarith) hg (holderOnWith_smul_id hf) hs ht hst
      have hb₂ := RoughPath.norm_youngIntegral_sub_youngGerm_le_of_holderOnWith
        hα hβ hαβ hf (holderOnWith_smul_id hg) hs ht hst
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        Real.norm_eq_abs] at hb₁ hb₂
      rw [add_comm (β : ℝ) (α : ℝ), sub_right_comm (1 : ℝ) (β : ℝ) (α : ℝ)] at hb₁
      have hsp : Δ (s, t) = (f t * g t - f s * g s - (f s * (g t - g s) + g s * (f t - f s))) -
          (I₁ (s, t) - f s * (g t - g s)) - (I₂ (s, t) - g s * (f t - f s)) := by
        dsimp only [Δ, I₁, I₂]; ring
      rw [Real.norm_eq_abs, Real.coe_toNNReal _ hK0, hsp]
      refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
      dsimp only [I₁, I₂]
      calc _ ≤ ((C_f : ℝ) * (C_g : ℝ) * (t - s) ^ ((α : ℝ) + (β : ℝ)) +
            (C_f : ℝ) * (C_g : ℝ) / den * (t - s) ^ ((α : ℝ) + (β : ℝ))) +
          (C_g : ℝ) * (C_f : ℝ) / den * (t - s) ^ ((α : ℝ) + (β : ℝ)) := by gcongr
        _ = K * (t - s) ^ ((α : ℝ) + (β : ℝ)) := by dsimp only [K, den]; ring)
    hαβ
  intro s t hs ht
  rcases le_or_gt s t with hst | hts
  · exact sub_eq_zero.mp (hzero hs ht hst)
  · have hswap := sub_eq_zero.mp (hzero ht hs hts.le)
    rw [h1c.swap_eq_neg ht hs, h2c.swap_eq_neg ht hs]; linarith

/-- Young substitution (associativity) law for `(1 / 2) < α`-Hölder functions. -/
theorem youngIntegral_comp_youngIntegral {a b : ℝ} {α C_H C_F C_G : ℝ≥0}
    (hα : (1 / 2 : ℝ) < α) {H F G : ℝ → ℝ}
    (hH : HolderOnWith C_H α H (Set.Icc a b)) (hF : HolderOnWith C_F α F (Set.Icc a b))
    (hG : HolderOnWith C_G α G (Set.Icc a b)) {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc a b) :
    ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b →
      RoughPath.youngIntegral (fun r ↦ H r • ContinuousLinearMap.id ℝ ℝ)
          (fun r ↦ RoughPath.youngIntegral (fun q ↦ F q • ContinuousLinearMap.id ℝ ℝ) G (s₀, r))
          (s, t) =
        RoughPath.youngIntegral (fun r ↦ (H r * F r) • ContinuousLinearMap.id ℝ ℝ) G (s, t) := by
  have hab : a ≤ b := hs₀.1.trans hs₀.2
  have hα_pos : 0 < α := by exact_mod_cast (by linarith : (0 : ℝ) < α)
  have h2α : 1 < (α : ℝ) + (α : ℝ) := by linarith
  let I_FG := RoughPath.youngIntegral (fun q ↦ F q • ContinuousLinearMap.id ℝ ℝ) G
  let Z : ℝ → ℝ := fun r ↦ I_FG (s₀, r)
  let I_HZ := RoughPath.youngIntegral (fun r ↦ H r • ContinuousLinearMap.id ℝ ℝ) Z
  let I_HF := RoughPath.youngIntegral (fun r ↦ (H r * F r) • ContinuousLinearMap.id ℝ ℝ) G
  obtain ⟨C_Z, hZ⟩ := holderOnWith_youngIntegral hα_pos hα_pos h2α hG (holderOnWith_smul_id hF) hs₀
  obtain ⟨C_HF, hHF⟩ := holderOnWith_mul_Icc hH hF hab
  have hFGc := RoughPath.isChaslesAdditiveOn_youngIntegral_of_holderOnWith
    hα_pos hα_pos h2α hG (holderOnWith_smul_id hF)
  have hLc := RoughPath.isChaslesAdditiveOn_youngIntegral_of_holderOnWith
    hα_pos hα_pos h2α hZ (holderOnWith_smul_id hH)
  have hRc := RoughPath.isChaslesAdditiveOn_youngIntegral_of_holderOnWith
    hα_pos hα_pos h2α hG (holderOnWith_smul_id hHF)
  let M_H : ℝ := |H a| + (C_H : ℝ) * (b - a) ^ (α : ℝ)
  let den : ℝ := 1 - (2 : ℝ) ^ (1 - (α : ℝ) - (α : ℝ))
  have hden : 0 < den := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  let K : ℝ := (C_H : ℝ) * (C_Z : ℝ) / den + M_H * ((C_F : ℝ) * (C_G : ℝ) / den) +
    (C_HF : ℝ) * (C_G : ℝ) / den
  have hMH0 : 0 ≤ M_H := by have := sub_nonneg.mpr hab; positivity
  have hK0 : 0 ≤ K := by positivity
  let Δ : ℝ × ℝ → ℝ := fun st ↦ I_HZ st - I_HF st
  have hzero := RoughPath.eq_zero_of_additive_of_rpow_sub_le (Ξ := Δ) (C := Real.toNNReal K)
    (fun s u t hs hu ht _ _ ↦ by
      dsimp only [Δ, I_HZ, I_HF, Z]; linarith [hLc hs hu ht, hRc hs hu ht])
    (fun s t hs ht hst ↦ by
      have hZst : Z t - Z s = I_FG (s, t) := (hFGc.eq_sub_of_basepoint hs₀ hs ht).symm
      have hbL := RoughPath.norm_youngIntegral_sub_youngGerm_le_of_holderOnWith
        hα_pos hα_pos h2α hZ (holderOnWith_smul_id hH) hs ht hst
      have hbFG := RoughPath.norm_youngIntegral_sub_youngGerm_le_of_holderOnWith
        hα_pos hα_pos h2α hG (holderOnWith_smul_id hF) hs ht hst
      have hbR := RoughPath.norm_youngIntegral_sub_youngGerm_le_of_holderOnWith
        hα_pos hα_pos h2α hG (holderOnWith_smul_id hHF) hs ht hst
      simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        Real.norm_eq_abs] at hbL hbFG hbR
      rw [show Z t - Z s = I_FG (s, t) from hZst] at hbL
      have hMH : |H s| ≤ M_H := by simpa only [Real.norm_eq_abs] using norm_le_of_holderOnWith hH hs
      have hgerm : |H s * I_FG (s, t) - (H s * F s) * (G t - G s)| ≤
          M_H * ((C_F : ℝ) * (C_G : ℝ) / den) * (t - s) ^ ((α : ℝ) + (α : ℝ)) := by
        rw [show H s * I_FG (s, t) - (H s * F s) * (G t - G s) =
            H s * (I_FG (s, t) - F s * (G t - G s)) by ring, abs_mul]
        exact (mul_le_mul hMH hbFG (abs_nonneg _) hMH0).trans_eq (by ring)
      have hsp : Δ (s, t) = (I_HZ (s, t) - H s * I_FG (s, t)) +
          (H s * I_FG (s, t) - (H s * F s) * (G t - G s)) -
          (I_HF (s, t) - (H s * F s) * (G t - G s)) := by dsimp only [Δ, I_HZ, I_HF, I_FG, Z]; ring
      rw [Real.norm_eq_abs, Real.coe_toNNReal _ hK0, hsp]
      refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
      dsimp only [I_HZ, I_HF, Z]
      calc _ ≤ ((C_H : ℝ) * (C_Z : ℝ) / den * (t - s) ^ ((α : ℝ) + (α : ℝ)) +
            M_H * ((C_F : ℝ) * (C_G : ℝ) / den) * (t - s) ^ ((α : ℝ) + (α : ℝ))) +
          (C_HF : ℝ) * (C_G : ℝ) / den * (t - s) ^ ((α : ℝ) + (α : ℝ)) := by gcongr
        _ = K * (t - s) ^ ((α : ℝ) + (α : ℝ)) := by dsimp only [K, den]; ring)
    h2α
  intro s t hs ht
  rcases le_or_gt s t with hst | hts
  · exact sub_eq_zero.mp (hzero hs ht hst)
  · have hswap := sub_eq_zero.mp (hzero ht hs hts.le)
    rw [hLc.swap_eq_neg ht hs, hRc.swap_eq_neg ht hs]; linarith

/-- Exact evaluation witness: `youngIntegral (fun t ↦ t • id) id (0, 1) = 1 / 2`. -/
theorem youngIntegral_id_zero_one :
    RoughPath.youngIntegral (fun t ↦ t • ContinuousLinearMap.id ℝ ℝ) id (0, 1) = (1 / 2 : ℝ) := by
  have hid : HolderOnWith 1 1 (id : ℝ → ℝ) (Set.Icc 0 1) :=
    holderOnWith_of_norm_sub_le fun s t _ _ ↦ by simp
  have hibp := youngIntegral_mul_ibp zero_lt_one zero_lt_one (by norm_num) hid hid
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
  simp only [id_eq, one_mul, zero_mul, sub_zero] at hibp
  linarith

end YoungCore

end YoungIntegration

end PaperLib.ProbabilityTheory.RoughPathSewing
