module

public import PaperLib.Probability.Martingale.StieltjesPowerBound
public import PaperLib.Probability.StochasticCalculus.ItoFormula.CadlagRiemannIto

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Probability.Process.AccumulatedEnergy
import TauCeti.Probability.Process.Progressive

/-!
# Stieltjes Measures, Discount Factors, and Pathwise Jump Splitting for Càdlàg Processes

Paper-independent Stieltjes, exponential-discount, jump-summability, chain-rule, and simultaneous
pathwise extension infrastructure for nondecreasing càdlàg integrators and continuous–càdlàg
decompositions over raw filtrations `ℱ` (reusing `MeasureTheory.stieltjesOfCadlagMono` from
`PaperLib.Probability.Martingale.StieltjesPowerBound`):

1. **Exponential discount factors**: `ProbabilityTheory.disc`,
   `ProbabilityTheory.continuousOn_disc`, `ProbabilityTheory.isStronglyPredictable_disc`.
2. **Jump summability and Stieltjes atom splitting**:
   `ProbabilityTheory.summable_jump_of_monotone`,
   `ProbabilityTheory.summable_discounted_ito_jump_correction`,
   `ProbabilityTheory.summable_mul_jump_of_monotone_of_bdd`,
   `ProbabilityTheory.summable_mul_jump_of_integrableOn`,
   `ProbabilityTheory.integral_stieltjes_sub_jump_tsum`.
3. **Chain-rule local Brownian integrability & simultaneous pathwise extension**:
   `ProbabilityTheory.locallyBrownianIntegrable_disc_mul_predictableLeftSample_comp`,
   `ProbabilityTheory.locallyBrownianIntegrable_disc_mul_leftLim_comp`,
   `ProbabilityTheory.ae_forall_Iic_discounted_ito`.

## Main declarations

* `ProbabilityTheory.disc`, `ProbabilityTheory.disc_def`, `ProbabilityTheory.disc_apply`,
  `ProbabilityTheory.disc_zero`, `ProbabilityTheory.disc_pos`, `ProbabilityTheory.continuousOn_disc`
* `ProbabilityTheory.isStronglyPredictable_integral_Iic_of_isStronglyProgressive`,
  `ProbabilityTheory.isStronglyPredictable_disc`
* `ProbabilityTheory.summable_jump_of_monotone`,
  `ProbabilityTheory.summable_discounted_ito_jump_correction`,
  `ProbabilityTheory.summable_mul_jump_of_monotone_of_bdd`,
  `ProbabilityTheory.summable_mul_jump_of_integrableOn`,
  `ProbabilityTheory.integral_stieltjes_sub_jump_tsum`
* `ProbabilityTheory.locallyBrownianIntegrable_disc_mul_predictableLeftSample_comp`,
  `ProbabilityTheory.locallyBrownianIntegrable_disc_mul_leftLim_comp`,
  `ProbabilityTheory.ae_forall_Iic_discounted_ito`

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Section 1: Discount Factors and Jump Summability -/

section StieltjesDiscountAndJumps

private abbrev ll (f : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ := Function.leftLim f s

private abbrev stM (d : ℝ≥0 → ℝ) (hm : Monotone d) (hc : IsCadlag d) : Measure ℝ≥0 :=
  (stieltjesOfCadlagMono d hm hc).measure

/-- Cumulative discount factor `disc r t ω = exp (- ∫ s in Iic t, r s ω ∂nnvolume)`. -/
@[expose]
def ProbabilityTheory.disc {Ω : Type*} (r : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (- ∫ s in Iic t, r s ω ∂nnvolume)

/-- Definitional unfolding of `ProbabilityTheory.disc`. -/
theorem ProbabilityTheory.disc_def {Ω : Type*} (r : ℝ≥0 → Ω → ℝ) :
    disc r = fun t ω ↦ Real.exp (- ∫ s in Iic t, r s ω ∂nnvolume) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.disc`. -/
@[grind =]
theorem ProbabilityTheory.disc_apply {Ω : Type*} (r : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    disc r t ω = Real.exp (- ∫ s in Iic t, r s ω ∂nnvolume) := rfl

private lemma nnvIic (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma intIic {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Set.Ioc 0 t, f s ∂nnvolume := by rw [nnvIic]

private lemma intOnIic {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Set.Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvIic]

/-- At `t = 0`, `disc r 0 ω = 1`. -/
@[simp]
theorem ProbabilityTheory.disc_zero {Ω : Type*} (r : ℝ≥0 → Ω → ℝ) (ω : Ω) : disc r 0 ω = 1 := by
  rw [disc_apply, intIic, Set.Ioc_self, Measure.restrict_empty, integral_zero_measure,
    neg_zero, Real.exp_zero]

/-- `disc r t ω` is strictly positive everywhere. -/
theorem ProbabilityTheory.disc_pos {Ω : Type*} (r : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < disc r t ω := Real.exp_pos _

/-- Sample paths of `disc r · ω` are continuous on `[0, T]` whenever `r · ω` is integrable on
`Iic T`. -/
theorem ProbabilityTheory.continuousOn_disc {Ω : Type*} {r : ℝ≥0 → Ω → ℝ} {ω : Ω} {T : ℝ≥0}
    (hr : IntegrableOn (fun s ↦ r s ω) (Iic T) nnvolume) :
    ContinuousOn (fun t ↦ disc r t ω) (Icc 0 T) :=
  (Real.continuous_exp.comp_continuousOn (continuousOn_and_boundedVariationOn_integral_Ioc
    ((intOnIic T).mp hr)).1.neg).congr fun t ht ↦ by
    change Real.exp (-∫ s in Iic t, r s ω ∂nnvolume) =
      Real.exp (-∫ u in Set.Ioc 0 (min t T), r u ω ∂nnvolume)
    rw [min_eq_left ht.2, intIic]

/-- Cumulative `Iic` Bochner integral of any `IsStronglyProgressive ℱ H` process is strongly
predictable on the raw filtration `ℱ`. -/
theorem ProbabilityTheory.isStronglyPredictable_integral_Iic_of_isStronglyProgressive
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyProgressive ℱ H) :
    IsStronglyPredictable ℱ (fun t ω ↦ ∫ s in Iic t, H s ω ∂nnvolume) := by
  classical
  let Lp t ω := ∫⁻ s in Iic t, ENNReal.ofReal (H s ω) ∂nnvolume
  let Ln t ω := ∫⁻ s in Iic t, ENNReal.ofReal (-H s ω) ∂nnvolume
  have hLp : IsStronglyPredictable ℱ Lp := IsProgressive.isStronglyPredictable_setLIntegral_Iic
    (F := fun t ω ↦ ENNReal.ofReal (H t ω))
    (fun t ↦ let : MeasurableSpace Ω := ℱ t; (hH t).measurable.ennreal_ofReal) nnvolume
  have hLn : IsStronglyPredictable ℱ Ln := IsProgressive.isStronglyPredictable_setLIntegral_Iic
    (F := fun t ω ↦ ENNReal.ofReal (-H t ω))
    (fun t ↦ let : MeasurableSpace Ω := ℱ t; (hH t).neg.measurable.ennreal_ofReal) nnvolume
  rw [show (fun t ω ↦ ∫ s in Iic t, H s ω ∂nnvolume) = fun t ω ↦
      if Lp t ω < ∞ ∧ Ln t ω < ∞ then (Lp t ω).toReal - (Ln t ω).toReal else 0 by
    ext t ω; let H0 := Function.extend Subtype.val (fun s : Iic t ↦ H s.1 ω) (fun _ ↦ 0)
    have hH0_m : Measurable H0 := (MeasurableEmbedding.subtype_coe
      measurableSet_Iic).measurable_extend ((hH t).measurable.comp (measurable_id.prodMk
      measurable_const)) measurable_const
    have hH0_eq s (hs : s ∈ Iic t) : H s ω = H0 s :=
      (Subtype.coe_injective.extend_apply (fun u : Iic t ↦ H u.1 ω) (fun _ ↦ 0) ⟨s, hs⟩).symm
    have hp := setLIntegral_congr_fun (μ := nnvolume) measurableSet_Iic
      fun s hs ↦ congrArg ENNReal.ofReal (hH0_eq s hs)
    have hn := setLIntegral_congr_fun (μ := nnvolume) measurableSet_Iic
      fun s hs ↦ congrArg (fun x ↦ ENNReal.ofReal (-x)) (hH0_eq s hs)
    have henorm : ∫⁻ s in Iic t, ‖H0 s‖ₑ ∂nnvolume = Lp t ω + Ln t ω := by
      dsimp only [Lp, Ln]; rw [hp, hn, ← lintegral_add_left hH0_m.ennreal_ofReal]
      refine setLIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs]; rcases le_total 0 (H0 s) with h0 | h0
      · rw [abs_of_nonneg h0, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h0), add_zero]
      · rw [abs_of_nonpos h0, ENNReal.ofReal_of_nonpos h0, zero_add]
    rw [setIntegral_congr_fun measurableSet_Iic hH0_eq]; by_cases hfin : Lp t ω < ∞ ∧ Ln t ω < ∞
    · rw [ite_eq_left hfin, integral_eq_lintegral_pos_part_sub_lintegral_neg_part
        ⟨hH0_m.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr
          (henorm ▸ ENNReal.add_lt_top.mpr hfin)⟩, ← hp, ← hn]
    · rw [ite_eq_right hfin, integral_undef]
      exact fun hi ↦ hfin (ENNReal.add_lt_top.mp (henorm ▸ hasFiniteIntegral_iff_eNorm.mp hi.2))]
  exact ((ENNReal.measurable_toReal.comp hLp.measurable).sub (ENNReal.measurable_toReal.comp
    hLn.measurable)).stronglyMeasurable.ite ((measurableSet_lt hLp.measurable
      measurable_const).inter (measurableSet_lt hLn.measurable measurable_const))
    stronglyMeasurable_zero

/-- The cumulative discount factor `disc r` is `IsStronglyPredictable ℱ` on any raw filtration
`ℱ` whenever `r` is `IsStronglyProgressive ℱ`. -/
theorem ProbabilityTheory.isStronglyPredictable_disc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {r : ℝ≥0 → Ω → ℝ} (hr : IsStronglyProgressive ℱ r) :
    IsStronglyPredictable ℱ (disc r) :=
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  Real.continuous_exp.stronglyMeasurable.comp_measurable
    (isStronglyPredictable_integral_Iic_of_isStronglyProgressive hr).neg.measurable

private lemma llLe {d : ℝ≥0 → ℝ} (hd : Monotone d) {s : ℝ≥0} (hs : 0 < s) : ll d s ≤ d s :=
  let : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩; hd.leftLim_le le_rfl

private lemma llSub {x d : ℝ≥0 → ℝ} (hx : Continuous x) (hd : IsCadlag d) {s : ℝ≥0}
    (hs : 0 < s) : ll (fun u ↦ x u - d u) s = x s - ll d s :=
  let : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  leftLim_eq_of_tendsto ((hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub
    (hd.tendsto_nhdsLT_leftLim s))

private lemma sumJumpIocLe {d : ℝ≥0 → ℝ} (hmono : Monotone d) :
    ∀ n (a b : ℝ≥0), a ≤ b → ∀ F : Finset ℝ≥0, F.card ≤ n → (∀ s ∈ F, s ∈ Set.Ioc a b) →
      ∑ s ∈ F, (d s - ll d s) ≤ d b - d a
  | 0, _, _, hab, F, hc, _ => by
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hc), Finset.sum_empty]
      exact sub_nonneg.mpr (hmono hab)
  | n + 1, a, b, hab, F, hc, hF => by
      classical
      rcases F.eq_empty_or_nonempty with rfl | hne; · simp [sub_nonneg.mpr (hmono hab)]
      let m := F.max' hne; have hmF := F.max'_mem hne; have hm := hF m hmF
      have hsum := (Finset.add_sum_erase F (fun s ↦ d s - ll d s) hmF).symm
      have her : ∑ s ∈ F.erase m, (d s - ll d s) ≤ ll d m - d a := by
        rcases (F.erase m).eq_empty_or_nonempty with hem | hne'
        · rw [hem, Finset.sum_empty]; exact sub_nonneg.mpr (hmono.le_leftLim hm.1)
        · let p := (F.erase m).max' hne'; have hpF := (F.erase m).max'_mem hne'
          exact (sumJumpIocLe hmono n a p (hF p (Finset.mem_of_mem_erase hpF)).1.le
            (F.erase m) (Nat.lt_succ_iff.mp ((Finset.card_erase_lt_of_mem hmF).trans_le hc))
            fun s hs ↦ ⟨(hF s (Finset.mem_of_mem_erase hs)).1, (F.erase m).le_max' s hs⟩).trans
            (sub_le_sub_right (hmono.le_leftLim (lt_of_le_of_ne
              (F.le_max' p (Finset.mem_of_mem_erase hpF)) (Finset.ne_of_mem_erase hpF))) _)
      linarith [hmono hm.2]

/-- For a nondecreasing path `d : ℝ≥0 → ℝ` and any horizon `t : ℝ≥0`, the jump series
`∑' s : Ioc (0 : ℝ≥0) t, (d s.1 - Function.leftLim d s.1)` is summable (with nonnegative terms). -/
theorem ProbabilityTheory.summable_jump_of_monotone {d : ℝ≥0 → ℝ} (hmono : Monotone d) (t : ℝ≥0) :
    Summable (fun s : Set.Ioc (0 : ℝ≥0) t ↦ d s.1 - Function.leftLim d s.1) := by
  classical
  refine summable_of_sum_le (c := d t - d 0) (fun s ↦ sub_nonneg.mpr
    (llLe hmono (zero_le.trans_lt s.2.1))) fun F ↦ ?_
  simpa only [Finset.sum_image (Subtype.val_injective.injOn (s := (F : Set (Set.Ioc 0 t))))] using
    sumJumpIocLe hmono F.card 0 t zero_le (F.image Subtype.val)
      (Finset.card_image_le (f := Subtype.val) (s := F))
      (fun s hs ↦ by obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hs; exact u.2)

private lemma jumpBound {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f) {M C₂ r : ℝ} (hC20 : 0 ≤ C₂)
    (hlip : ∀ u ∈ Icc (-M) M, ∀ v ∈ Icc (-M) M, |deriv f u - deriv f v| ≤ C₂ * |u - v|)
    {a b c : ℝ} (hab : a ≤ b) (ha : a ∈ Icc (-M) M) (hb : b ∈ Icc (-M) M) (hc : c ∈ Icc (-M) M)
    (hca : |c - a| ≤ r) (hcb : |c - b| ≤ r) :
    |f a - f b + deriv f c * (b - a)| ≤ C₂ * r * (b - a) := by
  have hdf := hf1.continuous_deriv le_rfl
  rw [show f a - f b + deriv f c * (b - a) = ∫ u in a..b, (deriv f c - deriv f u) by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hdf.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ (hf1.differentiable one_ne_zero u).hasDerivAt) (hdf.intervalIntegrable _ _)]
    ring, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C₂ * r) fun u hu ↦ ?_).trans
    (by rw [abs_of_nonneg (sub_nonneg.mpr hab)])
  rw [Set.uIoc_of_le hab] at hu; rw [Real.norm_eq_abs]
  exact (hlip c hc u ⟨ha.1.trans hu.1.le, hu.2.trans hb.2⟩).trans (mul_le_mul_of_nonneg_left
    (abs_sub_le_iff.mpr ⟨by linarith [(abs_sub_le_iff.mp hca).1, hu.1],
      by linarith [(abs_sub_le_iff.mp hcb).2, hu.2]⟩) hC20)

private lemma derivLip {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (M : ℝ) :
    ∃ C ≥ 0, ∀ u ∈ Icc (-M) M, ∀ v ∈ Icc (-M) M, |deriv f u - deriv f v| ≤ C * |u - v| := by
  have hf' : ContDiff ℝ 1 (deriv f) := (hf : ContDiff ℝ ((1 : ℕ) + 1) f).deriv'
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-M) M)
    (hf'.continuous_deriv le_rfl).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun u hu v hv ↦ by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦
      hf'.differentiable one_ne_zero z) (fun z hz ↦ (hC z hz).trans (le_max_left _ _))
      (convex_Icc _ _) hv hu⟩

private lemma summableDiscJump {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f) {M C₂ : ℝ} (hC20 : 0 ≤ C₂)
    {r_path x d : ℝ≥0 → ℝ} {t : ℝ≥0} (hr_cont : ContinuousOn r_path (Icc 0 t)) (hx : Continuous x)
    (hd_mono : Monotone d) (hd_cad : IsCadlag d) (hR_bdd : ∀ s ∈ Icc 0 t, |x s - d s| ≤ M)
    (hRll_bdd : ∀ s ∈ Set.Ioc 0 t, |ll (fun u ↦ x u - d u) s| ≤ M)
    (hlip : ∀ u ∈ Icc (-M) M, ∀ v ∈ Icc (-M) M, |deriv f u - deriv f v| ≤ C₂ * |u - v|) :
    Summable (fun s : Set.Ioc (0 : ℝ≥0) t ↦ ‖r_path s.1 * (f (x s.1 - d s.1) -
      f (x s.1 - ll d s.1) + deriv f (x s.1 - ll d s.1) * (d s.1 - ll d s.1))‖) := by
  obtain ⟨Cd, hCd⟩ := isCompact_Icc.exists_bound_of_continuousOn hr_cont
  have hCd0 : 0 ≤ Cd := (norm_nonneg _).trans (hCd 0 ⟨zero_le, zero_le⟩)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun s ↦ ?_)
    ((summable_jump_of_monotone hd_mono t).mul_left (Cd * C₂ * (d t - d 0)))
  have hll := llSub hx hd_cad s.2.1
  let y := x s.1 - ll d s.1; let Δ := d s.1 - ll d s.1
  have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr (llLe hd_mono s.2.1)
  have hΔB : Δ ≤ d t - d 0 := sub_le_sub (hd_mono s.2.2) (hd_mono.le_leftLim s.2.1)
  have hyΔ : y - Δ = x s.1 - d s.1 := by dsimp [y, Δ]; ring
  have hrem := jumpBound hf1 hC20 hlip (r := d t - d 0) (a := y - Δ) (b := y) (c := y)
    (sub_le_self _ hΔ0) (abs_le.mp (hyΔ ▸ hR_bdd s.1 ⟨s.2.1.le, s.2.2⟩))
    (abs_le.mp (by simpa only [y, ← hll] using hRll_bdd s.1 s.2))
    (abs_le.mp (by simpa only [y, ← hll] using hRll_bdd s.1 s.2))
    (by rw [show y - (y - Δ) = Δ by ring, abs_of_nonneg hΔ0]; exact hΔB)
    (by rw [sub_self, abs_zero]; exact hΔ0.trans hΔB)
  rw [show y - (y - Δ) = Δ by ring, hyΔ] at hrem; rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (by simpa [Real.norm_eq_abs] using hCd s.1 ⟨s.2.1.le, s.2.2⟩) hrem
    (abs_nonneg _) hCd0).trans_eq (by ring)

/-- Summability of the discounted `C²` Itô jump-correction series on `Ioc 0 t`. -/
theorem ProbabilityTheory.summable_discounted_ito_jump_correction
    {Ω : Type*} {r X D : ℝ≥0 → Ω → ℝ} {ω : Ω} {t : ℝ≥0} {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hr : IntegrableOn (fun s ↦ r s ω) (Iic t) nnvolume)
    (hX : Continuous (fun s ↦ X s ω))
    (hD_mono : Monotone (fun s ↦ D s ω)) (hD_cad : IsCadlag (fun s ↦ D s ω)) :
    Summable (fun s : Set.Ioc (0 : ℝ≥0) t ↦ disc r s.1 ω *
      (f (X s.1 ω - D s.1 ω) - f (leftLimProcess (fun u ω' ↦ X u ω' - D u ω') s.1 ω) +
        deriv f (leftLimProcess (fun u ω' ↦ X u ω' - D u ω') s.1 ω) * jumpProcess D s.1 ω)) := by
  obtain ⟨M, _, hR_bdd, hRll_bdd⟩ :=
    exists_abs_le_leftLim_on_Ioc_of_isCadlag (hX.isCadlag.sub hD_cad) t
  obtain ⟨L, hL0, hlip⟩ := derivLip hf M
  refine (summableDiscJump (hf.of_le (by norm_num)) hL0 (continuousOn_disc hr) hX hD_mono hD_cad
    hR_bdd hRll_bdd hlip).of_norm.congr fun s ↦ ?_
  have h1 := llSub hX hD_cad s.2.1
  dsimp only [ll] at h1
  simp only [leftLimProcess_apply, jumpProcess_apply, h1]

/-- For a nondecreasing path `d : ℝ≥0 → ℝ` and a function `φ : ℝ≥0 → ℝ` bounded on `Set.Ioc 0 t`,
the jump-weighted series `∑' s : Ioc 0 t, φ s.1 * (d s.1 - Function.leftLim d s.1)` is summable. -/
theorem ProbabilityTheory.summable_mul_jump_of_monotone_of_bdd
    {d : ℝ≥0 → ℝ} (hmono : Monotone d) (t : ℝ≥0) {φ : ℝ≥0 → ℝ}
    {C : ℝ} (hφ : ∀ s ∈ Set.Ioc 0 t, |φ s| ≤ C) :
    Summable (fun s : Set.Ioc (0 : ℝ≥0) t ↦ φ s.1 * (d s.1 - Function.leftLim d s.1)) := by
  refine Summable.of_norm_bounded (g := fun s : Set.Ioc (0 : ℝ≥0) t ↦
    max C 0 * (d s.1 - ll d s.1)) ((summable_jump_of_monotone hmono t).mul_left (max C 0))
    fun s ↦ ?_
  have hnn := sub_nonneg.mpr (llLe hmono (zero_le.trans_lt s.2.1))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_right ((hφ s.1 s.2).trans (le_max_left _ _)) hnn

private lemma injJumpIoc (d : ℝ≥0 → ℝ) (t : ℝ≥0) :
    Function.Injective fun s : {s ∈ Set.Ioc 0 t | d s ≠ ll d s} ↦
      (⟨s.1, s.2.1⟩ : Set.Ioc (0 : ℝ≥0) t) := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

/-- For any nondecreasing càdlàg path `d : ℝ≥0 → ℝ` and any `φ : ℝ≥0 → ℝ` integrable on
`Set.Ioc 0 t` under the Stieltjes measure of `d`, the jump-weighted series
`∑' s : Ioc 0 t, φ s.1 * (d s.1 - Function.leftLim d s.1)` is summable. -/
theorem ProbabilityTheory.summable_mul_jump_of_integrableOn
    {d : ℝ≥0 → ℝ} (hd_mono : Monotone d) (hd_cad : IsCadlag d) (t : ℝ≥0) {φ : ℝ≥0 → ℝ}
    (hφ : IntegrableOn φ (Set.Ioc 0 t) (stieltjesOfCadlagMono d hd_mono hd_cad).measure) :
    Summable (fun s : Set.Ioc (0 : ℝ≥0) t ↦ φ s.1 * (d s.1 - Function.leftLim d s.1)) := by
  let g := stieltjesOfCadlagMono d hd_mono hd_cad
  let J : Set ℝ≥0 := {s ∈ Set.Ioc 0 t | d s ≠ ll d s}
  have hJ_cnt : J.Countable := by
    have hgc := g.countable_leftLim_ne
    rw [stieltjesOfCadlagMono_def] at hgc
    exact hgc.mono fun _ hs ↦ hs.2.symm
  have hJ_sub : J ⊆ Set.Ioc 0 t := fun _ hs ↦ hs.1
  have hfin : ∑' s : J, ‖φ s.1 * (d s.1 - ll d s.1)‖ₑ ≠ ∞ := by
    have hlt : ∫⁻ s in J, ‖φ s‖ₑ ∂g.measure < ∞ := (hφ.mono_set hJ_sub).hasFiniteIntegral
    rw [lintegral_countable (fun s ↦ ‖φ s‖ₑ) hJ_cnt] at hlt
    refine (lt_of_eq_of_lt (tsum_congr fun s ↦ ?_) hlt).ne
    have hnn := sub_nonneg.mpr (llLe hd_mono (zero_le.trans_lt s.2.1.1))
    rw [g.measure_singleton s.1, stieltjesOfCadlagMono_def, Real.eNorm_eq_ofReal_abs,
      Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _), abs_mul, abs_of_nonneg hnn]
  refine (Function.Injective.summable_iff (f := fun s : Set.Ioc (0 : ℝ≥0) t ↦
      φ s.1 * (d s.1 - ll d s.1)) (injJumpIoc d t) fun s hs ↦ by
    simp [show d s.1 = ll d s.1 from by_contra fun h ↦ hs ⟨⟨s.1, s.2, h⟩, rfl⟩]).mp
    (tsum_eNorm_ne_top_iff_summable_norm.mp hfin).of_norm

/-- Splitting a Lebesgue–Stieltjes integral on `(0, t]` for a monotone càdlàg integrator `d` into
the integral over the continuity points of `d` plus the countable jump sum. -/
theorem ProbabilityTheory.integral_stieltjes_sub_jump_tsum
    {d : ℝ≥0 → ℝ} (hd_mono : Monotone d) (hd_cad : IsCadlag d) (t : ℝ≥0) {φ : ℝ≥0 → ℝ}
    (hφ : IntegrableOn φ (Set.Ioc 0 t) (stieltjesOfCadlagMono d hd_mono hd_cad).measure) :
    ∫ s in Set.Ioc 0 t, φ s ∂(stieltjesOfCadlagMono d hd_mono hd_cad).measure =
      ∫ s in {s ∈ Set.Ioc 0 t | d s = Function.leftLim d s}, φ s
        ∂(stieltjesOfCadlagMono d hd_mono hd_cad).measure +
      ∑' s : Set.Ioc (0 : ℝ≥0) t, φ s.1 * (d s.1 - Function.leftLim d s.1) := by
  let g := stieltjesOfCadlagMono d hd_mono hd_cad
  let C_set : Set ℝ≥0 := {s ∈ Set.Ioc 0 t | d s = ll d s}
  let J : Set ℝ≥0 := {s ∈ Set.Ioc 0 t | d s ≠ ll d s}
  have hJ_cnt : J.Countable := by
    have hgc := g.countable_leftLim_ne
    rw [stieltjesOfCadlagMono_def] at hgc
    exact hgc.mono fun _ hs ↦ hs.2.symm
  have hunion : Set.Ioc 0 t = C_set ∪ J := by
    ext s; simp only [C_set, J, Set.mem_union, Set.mem_ofPred_eq]; tauto
  have hJ_eq : ∫ s in J, φ s ∂g.measure =
      ∑' s : Set.Ioc (0 : ℝ≥0) t, φ s.1 * (d s.1 - ll d s.1) := by
    rw [setIntegral_countable φ hJ_cnt (hφ.mono_set fun _ hs ↦ hs.1),
      ← Function.Injective.tsum_eq (injJumpIoc d t)
        (fun s hs ↦ ⟨⟨s.1, s.2, fun h ↦ hs (by simp [h])⟩, rfl⟩)]
    refine tsum_congr fun s ↦ ?_
    have hnn := sub_nonneg.mpr (llLe hd_mono (zero_le.trans_lt s.2.1.1))
    rw [measureReal_def, g.measure_singleton s.1, stieltjesOfCadlagMono_def,
      ENNReal.toReal_ofReal hnn, smul_eq_mul, mul_comm]
  have hdisj : Disjoint C_set J := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  conv_lhs => rw [hunion, setIntegral_union hdisj hJ_cnt.measurableSet
    (hφ.mono_set fun _ hs ↦ hs.1) (hφ.mono_set fun _ hs ↦ hs.1)]
  rw [hJ_eq]

end StieltjesDiscountAndJumps

/-! ### Section 2: Chain-Rule Local Integrability & Simultaneous Pathwise Extension -/

section ChainRuleAndPathwiseExtension

/-- Chain-rule local Brownian integrability for `disc r * deriv f (predictableLeftSample R)` on
the raw filtration `ℱ`. -/
theorem ProbabilityTheory.locallyBrownianIntegrable_disc_mul_predictableLeftSample_comp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {r R σ : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    (hr_prog : IsStronglyProgressive ℱ r)
    (hr_int : ∀ᵐ ω ∂P, ∀ S : ℝ≥0, IntegrableOn (fun s ↦ r s ω) (Iic S) nnvolume)
    (hR_sa : StronglyAdapted ℱ R) (hR_cad : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ R t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ disc r s ω * deriv f (predictableLeftSample R s ω) * σ s ω) := by
  have hdf := hf1.continuous_deriv le_rfl
  have hprod : IsStronglyPredictable ℱ
      (fun s ω ↦ disc r s ω * deriv f (predictableLeftSample R s ω)) :=
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    (isStronglyPredictable_disc hr_prog).mul (hdf.stronglyMeasurable.comp_measurable
      (isStronglyPredictable_predictableLeftSample hR_sa).measurable)
  refine ⟨hprod.mul hσ.isStronglyPredictable, ?_⟩
  filter_upwards [hr_int, hR_cad, hσ.ae_memLp] with ω hrω hcR hmem S
  obtain ⟨Cd, hCd⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_disc (hrω S))
  obtain ⟨M, hM0, -, hMll⟩ := exists_abs_le_leftLim_on_Ioc_of_isCadlag hcR S
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-M) M) hdf.continuousOn
  have hCd0 : 0 ≤ Cd := (norm_nonneg _).trans (hCd 0 ⟨zero_le, zero_le⟩)
  have hCf0 : 0 ≤ Cf := (norm_nonneg _).trans (hCf 0 ⟨by linarith, hM0⟩)
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hmem' : MemLp (fun s ↦ σ s ω) 2 (nnvolume.restrict (Set.Ioc 0 S)) := by
    simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hmem S
  refine (hmem'.const_mul (Cd * Cf)).mono
    ((((hprod.mul hσ.isStronglyPredictable).mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (mul_nonneg hCd0 hCf0)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul
    (by simpa [Real.norm_eq_abs] using hCd s ⟨hs.1.le, hs.2⟩)
    (by rw [predictableLeftSample_eq_leftLimProcess_of_isCadlag hcR s, leftLimProcess_apply]
        simpa [Real.norm_eq_abs] using hCf _ (abs_le.mp (hMll s hs)))
    (abs_nonneg _) hCd0) (abs_nonneg _)

/-- Chain-rule local Brownian integrability for `disc r * deriv f (leftLimProcess R)` on the raw
filtration `ℱ` when every path of `R` is càdlàg. -/
theorem ProbabilityTheory.locallyBrownianIntegrable_disc_mul_leftLim_comp
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {r R σ : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    (hr_prog : IsStronglyProgressive ℱ r)
    (hr_int : ∀ᵐ ω ∂P, ∀ S : ℝ≥0, IntegrableOn (fun s ↦ r s ω) (Iic S) nnvolume)
    (hR_sa : StronglyAdapted ℱ R) (hR_cad : ∀ ω, IsCadlag (fun t ↦ R t ω))
    (hσ : LocallyBrownianIntegrable ℱ P σ) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ disc r s ω * deriv f (leftLimProcess R s ω) * σ s ω) := by
  simpa only [fun s ω ↦ (predictableLeftSample_eq_leftLimProcess_of_isCadlag (hR_cad ω) s).symm]
    using locallyBrownianIntegrable_disc_mul_predictableLeftSample_comp hf1 hr_prog hr_int
      hR_sa (.of_forall hR_cad) hσ

private lemma aeForallRatT {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L R : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hL : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun s ↦ L s ω) (Ici t) t)
    (hR : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun s ↦ R s ω) (Ici t) t)
    (hT : L T =ᵐ[P] R T)
    (hrat : ∀ (q : ℚ) (hq : (q : ℝ) ∈ Icc 0 (T : ℝ)), L ⟨q, hq.1⟩ =ᵐ[P] R ⟨q, hq.1⟩) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, L t ω = R t ω := by
  let Q := {q : ℚ // (q : ℝ) ∈ Icc 0 (T : ℝ)}
  filter_upwards [hL, hR, hT, ae_all_iff.mpr fun q : Q ↦ hrat q.1 q.2] with ω hLω hRω hTω hqω t ht
  rcases ht.eq_or_lt with rfl | htT; · exact hTω
  have hseq (n : ℕ) : ∃ q : Q, (t : ℝ) < (q.1 : ℝ) ∧
      (q.1 : ℝ) < min (T : ℝ) ((t : ℝ) + 1 / ((n : ℝ) + 1)) := by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (NNReal.coe_lt_coe.mpr htT)
      (lt_add_of_pos_right (t : ℝ) (one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))))
    exact ⟨⟨q, t.coe_nonneg.trans hq1.le, hq2.le.trans (min_le_left _ _)⟩, hq1, hq2⟩
  choose q hq using hseq
  have hnhds : Tendsto (fun n ↦ (⟨(q n).1, (q n).2.1⟩ : ℝ≥0)) atTop (𝓝[Ici t] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun n ↦ (hq n).1.le) fun n ↦ (hq n).2.le.trans (min_le_right _ _)),
      .of_forall fun n ↦ NNReal.coe_le_coe.mp (hq n).1.le⟩
  exact tendsto_nhds_unique ((hLω t htT).tendsto.comp hnhds)
    (((hRω t htT).tendsto.comp hnhds).congr fun n ↦ (hqω (q n)).symm)

/-- Simultaneous `P`-almost-sure extension from rational times and `T` to all `t ≤ T` for a
right-continuous left-hand side and a discounted semimartingale–Stieltjes–jump decomposition. -/
theorem ProbabilityTheory.ae_forall_Iic_discounted_ito {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L M g_leb g_st j D : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hL_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun s ↦ L s ω) (Ici t) t)
    (hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hg_leb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ g_leb s ω) (Iic T) nnvolume)
    (hD_mono : ∀ ω, Monotone (fun t ↦ D t ω)) (hD_cad : ∀ ω, IsCadlag (fun t ↦ D t ω))
    (hg_st : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ g_st s ω) (Set.Ioc 0 T)
      (stieltjesOfCadlagMono _ (hD_mono ω) (hD_cad ω)).measure)
    (hj_sum : ∀ᵐ ω ∂P, Summable (fun s : Set.Ioc (0 : ℝ≥0) T ↦ ‖j s.1 ω‖))
    (h_fixed : ∀ t ≤ T, L t =ᵐ[P] fun ω ↦ M t ω + ∫ s in Iic t, g_leb s ω ∂nnvolume -
      ∫ s in Set.Ioc 0 t, g_st s ω ∂(stieltjesOfCadlagMono _ (hD_mono ω) (hD_cad ω)).measure +
      ∑' s : Set.Ioc (0 : ℝ≥0) t, j s.1 ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, L t ω = M t ω + ∫ s in Iic t, g_leb s ω ∂nnvolume -
      ∫ s in Set.Ioc 0 t, g_st s ω ∂(stieltjesOfCadlagMono _ (hD_mono ω) (hD_cad ω)).measure +
      ∑' s : Set.Ioc (0 : ℝ≥0) t, j s.1 ω := by
  refine aeForallRatT hL_rc ?_ (h_fixed T le_rfl)
    fun q hq ↦ h_fixed ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)
  filter_upwards [hM_cont, hg_leb, hg_st, hj_sum] with ω hMω hlebω hstω hjω t htT
  let μ := stM _ (hD_mono ω) (hD_cad ω)
  have hev : ∀ᶠ s in 𝓝[Ici t] t, s ∈ Icc t T :=
    mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, htT, fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
  have hI_rc : ContinuousWithinAt (fun s ↦ ∫ u in Iic s, g_leb u ω ∂nnvolume) (Ici t) t :=
    ((continuousOn_and_boundedVariationOn_integral_Ioc ((intOnIic T).mp
      hlebω)).1.congr (fun s hs ↦ by simp [min_eq_left hs.2, intIic])
      t ⟨zero_le, htT.le⟩).mono_of_mem_nhdsWithin (hev.mono fun s hs ↦ ⟨zero_le.trans hs.1, hs.2⟩)
  have hst_rc : ContinuousWithinAt (fun s ↦ ∫ u in Set.Ioc 0 s, g_st u ω ∂μ) (Ici t) t := by
    let F (s u : ℝ≥0) : ℝ := (Iic s).indicator (fun v ↦ g_st v ω) u
    have hF_eq {s : ℝ≥0} (hs : s ≤ T) :
        ∫ u in Set.Ioc 0 s, g_st u ω ∂μ = ∫ u in Set.Ioc 0 T, F s u ∂μ := by
      rw [show Set.Ioc 0 s = Set.Ioc 0 T ∩ Iic s by
        ext u; exact ⟨fun h ↦ ⟨⟨h.1, h.2.trans hs⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩,
        setIntegral_indicator measurableSet_Iic]
    have hlim := tendsto_integral_filter_of_dominated_convergence (F := fun s u ↦ F s u) (f := F t)
      (bound := fun u ↦ ‖g_st u ω‖) (l := 𝓝[Ici t] t)
      (.of_forall fun _ ↦ hstω.aestronglyMeasurable.indicator measurableSet_Iic)
      (.of_forall fun _ ↦ .of_forall fun _ ↦ norm_indicator_le_norm_self _ _) hstω.norm
      (.of_forall fun u ↦ by
        by_cases hu : u ≤ t
        · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ by
            dsimp only [F]; rw [indicator_of_mem (show u ∈ Iic t from hu),
              indicator_of_mem (show u ∈ Iic s from hu.trans hs)])
        · exact tendsto_const_nhds.congr' (Eventually.mono
            (nhdsWithin_le_nhds (Iio_mem_nhds (lt_of_not_ge hu))) fun s hs ↦ by
              dsimp only [F]; rw [indicator_of_notMem (show u ∉ Iic t from hu),
                indicator_of_notMem (show u ∉ Iic s from not_le_of_gt hs)]))
    rw [ContinuousWithinAt, hF_eq htT.le]; exact hlim.congr' (hev.mono fun s hs ↦ (hF_eq hs.2).symm)
  have hj_rc : ContinuousWithinAt (fun s ↦ ∑' u : Set.Ioc (0 : ℝ≥0) s, j u.1 ω) (Ici t) t := by
    let G (s : ℝ≥0) (u : Set.Ioc (0 : ℝ≥0) T) : ℝ := if u.1 ≤ s then j u.1 ω else 0
    have hG_eq {s : ℝ≥0} (hs : s ≤ T) :
        ∑' u : Set.Ioc (0 : ℝ≥0) s, j u.1 ω = ∑' u : Set.Ioc (0 : ℝ≥0) T, G s u := by
      rw [_root_.tsum_subtype (Set.Ioc 0 s) (fun v ↦ j v ω),
        _root_.tsum_subtype (Set.Ioc 0 T) (fun v ↦ if v ≤ s then j v ω else 0)]
      exact tsum_congr fun v ↦ by
        rw [indicator_apply, indicator_apply]
        by_cases hv1 : 0 < v <;> by_cases hv2 : v ≤ s <;>
          simp [hv1, hv2, (fun h : v ≤ s ↦ h.trans hs)]
    have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[Ici t] t) (f := G) (g := G t) hjω
      (fun u ↦ by
        by_cases hu : u.1 ≤ t
        · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ by
            dsimp only [G]; rw [ite_eq_left hu, ite_eq_left (hu.trans hs)])
        · exact tendsto_const_nhds.congr' (Eventually.mono
            (nhdsWithin_le_nhds (Iio_mem_nhds (lt_of_not_ge hu))) fun s hs ↦ by
              dsimp only [G]; rw [ite_eq_right (show ¬ u.1 ≤ t from hu),
                ite_eq_right (show ¬ u.1 ≤ s from not_le_of_gt hs)]))
      (.of_forall fun s u ↦ by dsimp only [G]; split_ifs <;> simp)
    rw [ContinuousWithinAt, hG_eq htT.le]; exact hlim.congr' (hev.mono fun s hs ↦ (hG_eq hs.2).symm)
  exact ((hMω.continuousAt.continuousWithinAt.add hI_rc).sub hst_rc).add hj_rc

end ChainRuleAndPathwiseExtension

end
end
