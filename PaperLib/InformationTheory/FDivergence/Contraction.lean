module

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.Probability.Coupling.DoeblinMinorization

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Hellinger-$p$, Hockey-Stick Divergences, Strong Data Processing, and Contraction

Hellinger-$p$ divergences ($p > 1$), generalized hockey-stick divergences $E_{\gamma,\zeta}$,
SDPI contraction coefficients $\eta_\varphi(\mu, \kappa)$ and $\eta_\varphi(\kappa)$, and
Dobrushin's contraction theorem $\eta_\varphi(\kappa) \le \vartheta(\kappa)$.

## Main declarations

* Hellinger-$p$: `InformationTheory.hellingerDiv`,
  `InformationTheory.mul_hellingerDiv_add_one_eq_hellingerIntegral`,
  `InformationTheory.hellingerDiv_eq_div_sub_one_hellingerIntegral`,
  `InformationTheory.hellingerDiv_two_eq_chiSqDiv`, `InformationTheory.hellingerDiv_comp_right_le`,
  `InformationTheory.renyiDiv_ofReal_eq_log_hellingerDiv`.
* Hockey-stick: `InformationTheory.genHockeyStickDiv`,
  `InformationTheory.genHockeyStickDiv_eq_iSup`, `InformationTheory.genHockeyStickDiv_le_min`,
  `InformationTheory.genHockeyStickDiv_one_one_eq_tvDist`,
  `InformationTheory.genHockeyStickDiv_one_eq_tvDist_sub`,
  `InformationTheory.genHockeyStickDiv_comp_right_le`.
* SDPI & Dobrushin: `InformationTheory.fDivSDPIAt`, `InformationTheory.fDivSDPI`,
  `InformationTheory.fDiv_comp_right_le_mul_fDivSDPIAt`,
  `InformationTheory.fDiv_comp_right_le_mul_fDivSDPI`,
  `InformationTheory.fDiv_comp_right_le_dobrushinCoeff`,
  `InformationTheory.fDivSDPI_le_dobrushinCoeff`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Hellinger-$p$ divergence ($p > 1$) -/

section HellingerDiv

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The **Hellinger-$p$ divergence** $\mathcal{H}_p(\mu \Vert \nu)$ of order $p$,
defined as `fDiv (fun t ↦ (t ^ p - 1) / (p - 1)) μ ν`. -/
noncomputable def hellingerDiv (p : ℝ) (μ ν : Measure α) : ℝ≥0∞ :=
  fDiv (fun t : ℝ ↦ (t ^ p - 1) / (p - 1)) μ ν

/-- Definitional unfolding of `hellingerDiv`. -/
theorem hellingerDiv_def (p : ℝ) (μ ν : Measure α) :
    hellingerDiv p μ ν = fDiv (fun t : ℝ ↦ (t ^ p - 1) / (p - 1)) μ ν := by rfl

/-- When `¬ μ ≪ ν`, `hellingerDiv p μ ν = ⊤`. -/
@[simp, grind =]
theorem hellingerDiv_of_not_ac (p : ℝ) {μ ν : Measure α} (h : ¬ μ ≪ ν) :
    hellingerDiv p μ ν = ⊤ := fDiv_of_not_ac _ h

/-- For any $\sigma$-finite measure `μ`, `hellingerDiv p μ μ = 0`. -/
@[simp, grind =]
theorem hellingerDiv_self (p : ℝ) (μ : Measure α) [SigmaFinite μ] :
    hellingerDiv p μ μ = 0 := fDiv_self (by simp) μ

/-- Lebesgue integral representation of `hellingerDiv p μ ν` when `μ ≪ ν`. -/
theorem hellingerDiv_of_ac (p : ℝ) {μ ν : Measure α} (h : μ ≪ ν) :
    hellingerDiv p μ ν =
      ∫⁻ x, fDivIntegrand (fun t : ℝ ↦ (t ^ p - 1) / (p - 1)) (μ.rnDeriv ν x).toReal ∂ν :=
  fDiv_of_ac _ h

private lemma convexOn_hellingerDiv {p : ℝ} (hp : 1 < p) :
    ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ (t ^ p - 1) / (p - 1)) := by
  have h := (convexOn_rpow hp.le).subset (Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  refine ⟨convex_Ioi 0, fun x hx y hy u v hu hv huv ↦ ?_⟩
  have hxy := h.2 hx hy hu hv huv; simp only [smul_eq_mul] at hxy ⊢
  exact (div_le_div_of_nonneg_right (by linarith :
    (u * x + v * y) ^ p - 1 ≤ u * (x ^ p - 1) + v * (y ^ p - 1)) (sub_pos.mpr hp).le).trans_eq
    (by ring)

private lemma rpow_sub_one_ge_mul {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    p * (t - 1) ≤ t ^ p - 1 := by
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ p) p 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := p) (Or.inl one_ne_zero)
  rcases lt_trichotomy t 1 with h | rfl | h
  · have hsl := (convexOn_rpow hp.le).slope_le_leftDeriv_of_mem_interior ht.le (by simp) h
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 1), slope_def_field,
      Real.one_rpow] at hsl
    nlinarith [mul_le_mul_of_nonneg_right hsl (sub_pos.mpr h).le,
      div_mul_cancel₀ (1 - t ^ p) (sub_pos.mpr h).ne']
  · simp
  · have hsl := (convexOn_rpow hp.le).rightDeriv_le_slope_of_mem_interior (by simp) ht.le h
    rw [hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 1), slope_def_field,
      Real.one_rpow] at hsl
    nlinarith [mul_le_mul_of_nonneg_right hsl (sub_pos.mpr h).le,
      div_mul_cancel₀ (t ^ p - 1) (sub_pos.mpr h).ne']

private lemma fDivShifted_eq_ofReal_of_sub {φ ψ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ioi 0) φ)
    (hφ1 : φ 1 = 0) {a : ℝ} (hsub : ∀ t > 0, φ t - a * (t - 1) = ψ t) (hψ0 : ∀ t > 0, 0 ≤ ψ t)
    (hcont : ContinuousOn ψ (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    fDivShifted φ a t = ENNReal.ofReal (ψ t) := by
  have ha : ∀ s > 0, a * (s - 1) ≤ φ s := fun s hs ↦ sub_nonneg.mp (hsub s hs ▸ hψ0 s hs)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact tendsto_nhds_unique
      ((continuousOn_fDivShifted hcvx hφ1 ha 0 le_rfl).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self))
      (((ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt (hcont 0 le_rfl)).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)).congr'
        (eventually_nhdsWithin_of_forall fun s hs ↦ by
          simp only [Function.comp_apply]; rw [fDivShifted_of_pos φ a hs, hsub s hs]))
  · rw [fDivShifted_of_pos φ a ht_pos, hsub t ht_pos]

/-- **Hellinger-$p$ reconstruction**: for $p > 1$ and probability measures `μ, ν`,
`ENNReal.ofReal (p - 1) * hellingerDiv p μ ν + 1 = hellingerIntegral p μ ν`. -/
theorem mul_hellingerDiv_add_one_eq_hellingerIntegral {p : ℝ} (hp : 1 < p)
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ENNReal.ofReal (p - 1) * hellingerDiv p μ ν + 1 = hellingerIntegral p μ ν := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp; have hp0 : 0 < p := zero_lt_one.trans hp
  by_cases hμν : μ ≪ ν; swap
  · rw [hellingerDiv_of_not_ac p hμν, hellingerIntegral_of_one_lt_of_not_ac hp hμν,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp1).ne', top_add]
  let φ : ℝ → ℝ := fun t ↦ (t ^ p - 1) / (p - 1); let a : ℝ := p / (p - 1)
  let ψ : ℝ → ℝ := fun t ↦ (t ^ p - 1 - p * (t - 1)) / (p - 1)
  have hcvx := convexOn_hellingerDiv hp
  have hsub : ∀ t > 0, φ t - a * (t - 1) = ψ t := fun t _ ↦ by dsimp [φ, ψ, a]; field_simp
  have hψ0 : ∀ t > 0, 0 ≤ ψ t := fun t ht ↦
    div_nonneg (sub_nonneg.mpr (rpow_sub_one_ge_mul hp ht)) hp1.le
  have hcont : ContinuousOn ψ (Ici 0) :=
    (((Real.continuous_rpow_const hp0.le).continuousOn.sub continuousOn_const).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).div_const _
  have ha : ∀ t > 0, a * (t - 1) ≤ φ t := fun t ht ↦ sub_nonneg.mp (hsub t ht ▸ hψ0 t ht)
  have hpt : ∀ {t : ℝ}, 0 ≤ t → ENNReal.ofReal (p - 1) * fDivShifted φ a t +
      ENNReal.ofReal p * ENNReal.ofReal t + 1 = ENNReal.ofReal (t ^ p) + ENNReal.ofReal p := by
    intro t ht
    have hnn : 0 ≤ ψ t := ht.eq_or_lt.elim (fun h ↦ by
      dsimp [ψ]; rw [← h, Real.zero_rpow hp0.ne']; exact div_nonneg (by linarith) hp1.le) (hψ0 t)
    rw [fDivShifted_eq_ofReal_of_sub hcvx (by simp) hsub hψ0 hcont ht, ← ENNReal.ofReal_mul hp1.le,
      ← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_add (mul_nonneg hp1.le hnn)
        (mul_nonneg hp0.le ht), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by positivity) zero_le_one,
      ← ENNReal.ofReal_add (Real.rpow_nonneg ht p) hp0.le]
    congr 1; dsimp [ψ]; field_simp [hp1.ne']; ring
  have hm0 : Measurable (fun x ↦ fDivShifted φ a (μ.rnDeriv ν x).toReal) :=
    (measurable_fDivShifted hcvx a).comp (μ.measurable_rnDeriv ν).ennreal_toReal
  have hm1 : Measurable (fun x ↦ ENNReal.ofReal (μ.rnDeriv ν x).toReal) :=
    ENNReal.measurable_ofReal.comp (μ.measurable_rnDeriv ν).ennreal_toReal
  have hL : ENNReal.ofReal (p - 1) * hellingerDiv p μ ν + ENNReal.ofReal p + 1 =
      ∫⁻ x, (ENNReal.ofReal (p - 1) * fDivShifted φ a (μ.rnDeriv ν x).toReal +
        ENNReal.ofReal p * ENNReal.ofReal (μ.rnDeriv ν x).toReal + 1) ∂ν := by
    rw [lintegral_add_right _ measurable_const, lintegral_add_left (hm0.const_mul _),
      lintegral_const_mul _ hm0, lintegral_const_mul _ hm1, lintegral_congr_ae
        ((μ.rnDeriv_ne_top ν).mono fun _ hx ↦ ENNReal.ofReal_toReal hx),
      Measure.lintegral_rnDeriv hμν, measure_univ, mul_one, lintegral_const, measure_univ,
      one_mul, ← fDiv_eq_lintegral_of_subgrad hcvx (by simp) ha hμν, hellingerDiv_def]
  have hR : ∫⁻ x, (ENNReal.ofReal (p - 1) * fDivShifted φ a (μ.rnDeriv ν x).toReal +
      ENNReal.ofReal p * ENNReal.ofReal (μ.rnDeriv ν x).toReal + 1) ∂ν =
      hellingerIntegral p μ ν + ENNReal.ofReal p := by
    rw [lintegral_congr fun _ ↦ hpt ENNReal.toReal_nonneg, lintegral_add_right _ measurable_const,
      hellingerIntegral_of_one_lt_of_ac hp hμν, lintegral_const, measure_univ, mul_one]
    congr 1; exact lintegral_congr_ae ((μ.rnDeriv_ne_top ν).mono fun _ hx ↦ by
      dsimp only; rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp0.le,
        ENNReal.ofReal_toReal hx])
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp
    (show ENNReal.ofReal (p - 1) * hellingerDiv p μ ν + 1 + ENNReal.ofReal p =
        hellingerIntegral p μ ν + ENNReal.ofReal p by rw [add_right_comm _ 1, hL, hR])

/-- **Quotient formula via Hellinger integral**: for $p > 1$ and probability measures `μ, ν`,
`hellingerDiv p μ ν = (hellingerIntegral p μ ν - 1) / ENNReal.ofReal (p - 1)`. -/
theorem hellingerDiv_eq_div_sub_one_hellingerIntegral {p : ℝ} (hp : 1 < p)
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hellingerDiv p μ ν = (hellingerIntegral p μ ν - 1) / ENNReal.ofReal (p - 1) := by
  have hp1 : (0 : ℝ≥0∞) < ENNReal.ofReal (p - 1) := ENNReal.ofReal_pos.mpr (sub_pos.mpr hp)
  rw [← mul_hellingerDiv_add_one_eq_hellingerIntegral hp μ ν,
    ENNReal.add_sub_cancel_right ENNReal.one_ne_top, mul_comm (ENNReal.ofReal (p - 1)) _,
    ENNReal.mul_div_cancel_right hp1.ne' ENNReal.ofReal_ne_top]

/-- **Pearson $\chi^2$ specialization**: unconditionally, `hellingerDiv 2 μ ν = chiSqDiv μ ν`. -/
@[simp, grind =]
theorem hellingerDiv_two_eq_chiSqDiv (μ ν : Measure α) : hellingerDiv 2 μ ν = chiSqDiv μ ν := by
  by_cases hμν : μ ≪ ν; swap; · rw [hellingerDiv_of_not_ac 2 hμν, chiSqDiv_of_not_ac hμν]
  have hsub : ∀ t : ℝ, (t ^ (2 : ℝ) - 1) / (2 - 1) - 2 * (t - 1) = (t - 1) ^ 2 := fun t ↦ by
    rw [Real.rpow_two]; ring
  have hsubgrad : fDivSubgrad (fun t : ℝ ↦ (t ^ (2 : ℝ) - 1) / (2 - 1)) = 2 := by
    rw [fDivSubgrad_def]
    have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (((1 : ℝ) ^ (2 : ℝ) - 1) / (2 - 1) - (t ^ (2 : ℝ) - 1) / (2 - 1)) / (1 - t) = 1 + t :=
      fun t ht ↦ by
        rw [Real.one_rpow, Real.rpow_two]
        have ht1 : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
        field_simp [ht1]; ring
    let S : Set ℝ := (fun t : ℝ ↦
      (((1 : ℝ) ^ (2 : ℝ) - 1) / (2 - 1) - (t ^ (2 : ℝ) - 1) / (2 - 1)) / (1 - t)) ''
      Set.Ioo (0 : ℝ) 1
    change sSup S = 2
    apply le_antisymm
    · refine csSup_le ⟨3 / 2, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩⟩ ?_
      · dsimp only; rw [hpt (1 / 2) ⟨by norm_num, by norm_num⟩]; norm_num
      · rintro y ⟨t, ht, rfl⟩; dsimp only; rw [hpt t ht]; linarith [ht.2]
    · have hbd : BddAbove S := ⟨2, by
        rintro y ⟨t, ht, rfl⟩; dsimp only; rw [hpt t ht]; linarith [ht.2]⟩
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      let δ := min (1 / 2 : ℝ) (ε / 2)
      have hmem : 1 - δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [min_le_left (1 / 2 : ℝ) (ε / 2)],
        by linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hε)]⟩
      have hle : 1 + (1 - δ) ≤ sSup S := by
        rw [← hpt (1 - δ) hmem]; exact le_csSup hbd ⟨1 - δ, hmem, rfl⟩
      linarith [min_le_right (1 / 2 : ℝ) (ε / 2)]
  rw [hellingerDiv_def, fDiv_of_ac _ hμν, chiSqDiv_of_ac hμν]
  refine lintegral_congr fun x ↦ ?_
  rw [fDivIntegrand_def, hsubgrad]
  exact fDivShifted_eq_ofReal_of_sub (convexOn_hellingerDiv one_lt_two) (by simp)
    (fun s _ ↦ hsub s) (fun _ _ ↦ sq_nonneg _)
    (by fun_prop : Continuous fun s : ℝ ↦ (s - 1) ^ 2).continuousOn ENNReal.toReal_nonneg

/-- **Data-processing inequality for Hellinger-$p$ divergence ($p > 1$)**: for probability measures
`μ, ν` and Markov kernel `κ`, `hellingerDiv p (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ hellingerDiv p μ ν`. -/
theorem hellingerDiv_comp_right_le {p : ℝ} (hp : 1 < p) (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (κ : Kernel α β) [IsMarkovKernel κ] :
    hellingerDiv p (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ hellingerDiv p μ ν :=
  fDiv_comp_right_le (convexOn_hellingerDiv hp) (by simp) μ ν κ

/-- **Bridge between Rényi divergence and Hellinger-$p$ divergence**: for $p > 1$ and probability
measures `μ, ν`, `renyiDiv (ENNReal.ofReal p) μ ν` equals
`(((p - 1)⁻¹ : ℝ) * ENNReal.log (ENNReal.ofReal (p - 1) * hellingerDiv p μ ν + 1)).toENNReal`. -/
theorem renyiDiv_ofReal_eq_log_hellingerDiv {p : ℝ} (hp : 1 < p)
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    renyiDiv (ENNReal.ofReal p) μ ν = (((p - 1)⁻¹ : ℝ) *
      ENNReal.log (ENNReal.ofReal (p - 1) * hellingerDiv p μ ν + 1)).toENNReal := by
  rw [renyiDiv_ofReal (zero_lt_one.trans hp) hp.ne',
    mul_hellingerDiv_add_one_eq_hellingerIntegral hp μ ν]

end HellingerDiv

/-! ### Generalized and standard hockey-stick divergences ($E_{\gamma,\zeta}$, $E_\gamma$) -/

section HockeyStickDiv

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The **generalized hockey-stick divergence** $E_{\gamma,\zeta}(\mu \Vert \nu)$ for $\gamma \ge 0$
and $\zeta > 0$, defined via `t ↦ max 0 (ζ * t - γ) - max 0 (ζ - γ)`. -/
noncomputable def genHockeyStickDiv (γ ζ : ℝ) (μ ν : Measure α) : ℝ≥0∞ :=
  fDiv (fun t : ℝ ↦ max 0 (ζ * t - γ) - max 0 (ζ - γ)) μ ν

/-- Definitional unfolding of `genHockeyStickDiv`. -/
theorem genHockeyStickDiv_def (γ ζ : ℝ) (μ ν : Measure α) :
    genHockeyStickDiv γ ζ μ ν = fDiv (fun t : ℝ ↦ max 0 (ζ * t - γ) - max 0 (ζ - γ)) μ ν := by
  rfl

/-- When `¬ μ ≪ ν`, `genHockeyStickDiv γ ζ μ ν = ⊤`. -/
@[simp, grind =]
theorem genHockeyStickDiv_of_not_ac (γ ζ : ℝ) {μ ν : Measure α} (h : ¬ μ ≪ ν) :
    genHockeyStickDiv γ ζ μ ν = ⊤ := fDiv_of_not_ac _ h

/-- For any $\sigma$-finite measure `μ`, `genHockeyStickDiv γ ζ μ μ = 0`. -/
@[simp, grind =]
theorem genHockeyStickDiv_self (γ ζ : ℝ) (μ : Measure α) [SigmaFinite μ] :
    genHockeyStickDiv γ ζ μ μ = 0 := fDiv_self (by simp) μ

private lemma convexOn_genHockeyStick (γ ζ : ℝ) :
    ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ max 0 (ζ * t - γ) - max 0 (ζ - γ)) := by
  refine ⟨convex_Ioi 0, fun x _ y _ u v hu hv huv ↦ ?_⟩; simp only [smul_eq_mul]
  have hle : max 0 (ζ * (u * x + v * y) - γ) ≤ u * max 0 (ζ * x - γ) + v * max 0 (ζ * y - γ) :=
    max_le (by positivity) (by
      rw [show ζ * (u * x + v * y) - γ = u * (ζ * x - γ) + v * (ζ * y - γ) by
        linear_combination γ * huv]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hu)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hv))
  linarith [show (u + v) * max 0 (ζ - γ) = max 0 (ζ - γ) by rw [huv, one_mul]]

private lemma fDivShifted_genHockeyStick_of_le {γ ζ t : ℝ} (hγζ : γ ≤ ζ) (ht : 0 ≤ t) :
    fDivShifted (fun s : ℝ ↦ max 0 (ζ * s - γ) - max 0 (ζ - γ)) ζ t =
      ENNReal.ofReal (max 0 (γ - ζ * t)) :=
  fDivShifted_eq_ofReal_of_sub (convexOn_genHockeyStick γ ζ) (by simp) (fun s _ ↦ by
    rw [max_eq_right (sub_nonneg.mpr hγζ)]; rcases le_total (ζ * s) γ with h | h <;>
      [rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)];
       rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]] <;> ring)
    (fun _ _ ↦ le_max_left _ _)
    (by fun_prop : Continuous fun s : ℝ ↦ max 0 (γ - ζ * s)).continuousOn ht

private lemma integral_max_zero_sub_eq_set {δ : Type*} [MeasurableSpace δ] {ν : Measure δ}
    [IsFiniteMeasure ν] {f : δ → ℝ} (hf : Integrable f ν) {E : Set δ} (hE : MeasurableSet E)
    (hpos : ∀ x ∈ E, 0 ≤ f x) (hneg : ∀ x ∉ E, f x ≤ 0) :
    ∫ x, max 0 (f x) ∂ν = ∫ x in E, f x ∂ν ∧
      ∀ {A : Set δ}, MeasurableSet A → ∫ x in A, f x ∂ν ≤ ∫ x, max 0 (f x) ∂ν := by
  have hint : Integrable (fun x ↦ max 0 (f x)) ν := (integrable_const 0).sup hf
  refine ⟨?_, fun {A} hA ↦ (setIntegral_mono_on hf.integrableOn hint.integrableOn hA fun _ _ ↦
    le_max_right _ _).trans (setIntegral_le_integral hint (ae_of_all _ fun _ ↦ le_max_left _ _))⟩
  rw [← integral_add_compl hE hint, setIntegral_congr_fun hE (fun _ hx ↦ max_eq_right (hpos _ hx)),
    (setIntegral_congr_fun (g := fun _ ↦ 0) hE.compl fun _ hx ↦
      max_eq_left (hneg _ hx)).trans (integral_zero _ _), add_zero]

/-- **Variational event formula for generalized hockey-stick divergence**: for `0 ≤ γ`, `0 < ζ`,
and probability measures `μ ≪ ν`, `genHockeyStickDiv γ ζ μ ν` equals the `ENNReal.ofReal` of the
supremum of `ζ * μ.real A - γ * ν.real A - max 0 (ζ - γ)` over measurable sets `A`. -/
theorem genHockeyStickDiv_eq_iSup {γ ζ : ℝ} (hγ : 0 ≤ γ) (hζ : 0 < ζ)
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    genHockeyStickDiv γ ζ μ ν = ENNReal.ofReal (⨆ A : {A : Set α // MeasurableSet A},
      (ζ * μ.real A.1 - γ * ν.real A.1 - max 0 (ζ - γ))) := by
  let φ : ℝ → ℝ := fun t ↦ max 0 (ζ * t - γ) - max 0 (ζ - γ)
  let r : α → ℝ := fun x ↦ (μ.rnDeriv ν x).toReal
  have hrm : Measurable r := (μ.measurable_rnDeriv ν).ennreal_toReal
  have hri : Integrable r ν := Measure.integrable_toReal_rnDeriv
  have hbdd : BddAbove (Set.range fun A : {A : Set α // MeasurableSet A} ↦
      ζ * μ.real A.1 - γ * ν.real A.1 - max 0 (ζ - γ)) := ⟨ζ, by
    rintro _ ⟨A, rfl⟩; have := measureReal_le_one (μ := μ) (s := A.1)
    have := measureReal_nonneg (μ := ν) (s := A.1); nlinarith [le_max_left (0 : ℝ) (ζ - γ)]⟩
  have hset : ∀ E : Set α, ∫ x in E, (ζ * r x - γ) ∂ν = ζ * μ.real E - γ * ν.real E := fun E ↦ by
    rw [integral_sub (hri.const_mul ζ).integrableOn (integrable_const γ).integrableOn,
      integral_const_mul, Measure.setIntegral_toReal_rnDeriv hμν E, setIntegral_const, smul_eq_mul,
      mul_comm (ν.real E) γ]
  rcases le_or_gt ζ γ with hζγ | hγζ
  · have hmax0 : max 0 (ζ - γ) = 0 := max_eq_left (sub_nonpos.mpr hζγ)
    let ψ : α → ℝ := fun x ↦ max 0 (ζ * r x - γ)
    have hψ_int : Integrable ψ ν :=
      ((integrable_const (0 : ℝ)).sup ((hri.const_mul ζ).sub (integrable_const γ))).congr
        (ae_of_all _ fun _ ↦ rfl)
    have hm := integral_max_zero_sub_eq_set ((hri.const_mul ζ).sub (integrable_const γ))
      (measurableSet_lt measurable_const (hrm.const_mul ζ))
      (fun _ hx ↦ sub_nonneg.mpr (le_of_lt hx)) (fun _ hx ↦ sub_nonpos.mpr (not_lt.mp hx))
    rw [genHockeyStickDiv_def, fDiv_eq_lintegral_of_nonneg (convexOn_genHockeyStick γ ζ) (by simp)
        (fun t _ ↦ by rw [hmax0, sub_zero]; exact le_max_left _ _)
        (((by fun_prop : Continuous φ).continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0))) hμν]
    simp_rw [hmax0, sub_zero]
    change ∫⁻ x, ENNReal.ofReal (ψ x) ∂ν = _
    rw [← ofReal_integral_eq_lintegral_ofReal hψ_int (ae_of_all _ fun _ ↦ le_max_left _ _),
      show ∫ x, ψ x ∂ν = ∫ x in {a | γ < ζ * r a}, (ζ * r x - γ) ∂ν from hm.1, hset]; congr 1
    refine le_antisymm ?_
      (ciSup_le fun A ↦ by rw [← hset A.1]; exact (hm.2 A.2).trans_eq (hm.1.trans (hset _)))
    simpa [hmax0] using le_ciSup hbdd ⟨_, measurableSet_lt measurable_const (hrm.const_mul ζ)⟩
  · have hmax0 : max 0 (ζ - γ) = ζ - γ := max_eq_right (sub_pos.mpr hγζ).le
    have ha : ∀ t > 0, ζ * (t - 1) ≤ φ t := fun t _ ↦ by
      dsimp [φ]; rw [hmax0]; rcases le_total (ζ * t) γ with h | h <;>
        [rw [max_eq_left (sub_nonpos.mpr h)]; rw [max_eq_right (sub_nonneg.mpr h)]] <;> linarith
    let ψ : α → ℝ := fun x ↦ max 0 (γ - ζ * r x)
    have hψ_int : Integrable ψ ν :=
      ((integrable_const (0 : ℝ)).sup ((integrable_const γ).sub (hri.const_mul ζ))).congr
        (ae_of_all _ fun _ ↦ rfl)
    have hm := integral_max_zero_sub_eq_set ((integrable_const γ).sub (hri.const_mul ζ))
      (measurableSet_lt (hrm.const_mul ζ) measurable_const)
      (fun _ hx ↦ sub_nonneg.mpr (le_of_lt hx)) (fun _ hx ↦ sub_nonpos.mpr (not_lt.mp hx))
    have hcompl : ∀ {A : Set α}, MeasurableSet A →
        ζ * μ.real A - γ * ν.real A - max 0 (ζ - γ) = ∫ x in Aᶜ, (γ - ζ * r x) ∂ν :=
      fun {A} hA ↦ by
        rw [show ∫ x in Aᶜ, (γ - ζ * r x) ∂ν = -(∫ x in Aᶜ, (ζ * r x - γ) ∂ν) by
            rw [← integral_neg]; congr 1 with x; ring, hmax0, hset Aᶜ, measureReal_compl hA,
          measureReal_compl hA, probReal_univ, probReal_univ]; ring
    rw [genHockeyStickDiv_def, fDiv_eq_lintegral_of_subgrad (convexOn_genHockeyStick γ ζ) (by simp)
        ha hμν, lintegral_congr (fun _ ↦ fDivShifted_genHockeyStick_of_le hγζ.le
        ENNReal.toReal_nonneg)]
    change ∫⁻ x, ENNReal.ofReal (ψ x) ∂ν = _
    rw [← ofReal_integral_eq_lintegral_ofReal hψ_int (ae_of_all _ fun _ ↦ le_max_left _ _),
      show ∫ x, ψ x ∂ν = ∫ x in {a | ζ * r a < γ}, (γ - ζ * r x) ∂ν from hm.1]
    congr 1; refine le_antisymm ?_
      (ciSup_le fun A ↦ (hcompl A.2).symm ▸ (hm.2 A.2.compl).trans_eq hm.1)
    have hE : MeasurableSet {a | ζ * r a < γ}ᶜ :=
      (measurableSet_lt (hrm.const_mul ζ) measurable_const).compl
    simpa [hcompl hE] using le_ciSup hbdd ⟨_, hE⟩

/-- **Upper bound by `min ζ γ`**: for `0 ≤ γ`, `0 < ζ`, and probability measures `μ ≪ ν`,
`genHockeyStickDiv γ ζ μ ν ≤ ENNReal.ofReal (min ζ γ)`. -/
theorem genHockeyStickDiv_le_min {γ ζ : ℝ} (hγ : 0 ≤ γ) (hζ : 0 < ζ)
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    genHockeyStickDiv γ ζ μ ν ≤ ENNReal.ofReal (min ζ γ) := by
  rw [genHockeyStickDiv_eq_iSup hγ hζ hμν]; refine ENNReal.ofReal_le_ofReal (ciSup_le fun A ↦ ?_)
  have := measureReal_le_one (μ := μ) (s := A.1); have := measureReal_nonneg (μ := ν) (s := A.1)
  rcases le_or_gt ζ γ with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), sub_zero]; nlinarith
  · rw [min_eq_right h.le, max_eq_right (sub_nonneg.mpr h.le)]; nlinarith

/-- **Total-variation bridge**: for probability measures `μ ≪ ν`,
`genHockeyStickDiv 1 1 μ ν = ENNReal.ofReal (tvDist μ ν / 2)`. -/
theorem genHockeyStickDiv_one_one_eq_tvDist {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    genHockeyStickDiv 1 1 μ ν = ENNReal.ofReal (tvDist μ ν / 2) := by
  have hsub : ∀ t : ℝ, (max 0 (1 * t - 1) - max 0 (1 - 1)) - (1 / 2 : ℝ) * (t - 1) =
      |t - 1| / 2 := fun t ↦ by
    rw [sub_self, max_self, sub_zero, one_mul]; rcases le_total 1 t with h | h <;>
      [rw [max_eq_right (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr h)];
       rw [max_eq_left (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr h)]] <;> ring
  have hcvx_abs : ConvexOn ℝ (Set.Ioi 0) (fun t : ℝ ↦ |t - 1| / 2) :=
    ⟨convex_Ioi 0, fun x _ y _ u v hu hv huv ↦ by
      simp only [smul_eq_mul]; have h := abs_add_le (u * (x - 1)) (v * (y - 1))
      rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv] at h
      rw [show u * x + v * y - 1 = u * (x - 1) + v * (y - 1) by linear_combination huv]; linarith⟩
  rw [genHockeyStickDiv_def, fDiv_eq_lintegral_of_subgrad (convexOn_genHockeyStick 1 1) (by simp)
      (fun t _ ↦ sub_nonneg.mp (by rw [hsub]; positivity)) hμν, ← fDiv_abs_sub_one_div_two hμν,
    fDiv_eq_lintegral_of_nonneg hcvx_abs (by simp) (fun _ _ ↦ by positivity)
      ((by fun_prop : Continuous fun t : ℝ ↦ |t - 1| / 2).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))) hμν]
  exact lintegral_congr fun _ ↦ fDivShifted_eq_ofReal_of_sub (convexOn_genHockeyStick 1 1)
    (by simp) (fun s _ ↦ hsub s) (fun _ _ ↦ by positivity)
    (by fun_prop : Continuous fun s : ℝ ↦ |s - 1| / 2).continuousOn ENNReal.toReal_nonneg

/-- **Centered hockey-stick total-variation identity**: for `0 ≤ γ` and probability measures
`μ ≪ ν`, `genHockeyStickDiv γ 1 μ ν` equals
`ENNReal.ofReal ((tvDist μ (ENNReal.ofReal γ • ν) - |1 - γ|) / 2)`. -/
theorem genHockeyStickDiv_one_eq_tvDist_sub {γ : ℝ} (hγ : 0 ≤ γ) {μ ν : Measure α}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμν : μ ≪ ν) :
    genHockeyStickDiv γ 1 μ ν =
      ENNReal.ofReal ((tvDist μ (ENNReal.ofReal γ • ν) - |1 - γ|) / 2) := by
  let ν' : Measure α := ENNReal.ofReal γ • ν
  have : IsFiniteMeasure ν' := ν.smul_finite ENNReal.ofReal_ne_top
  let f : {A : Set α // MeasurableSet A} → ℝ := fun A ↦
    1 * μ.real A.1 - γ * ν.real A.1 - max 0 (1 - γ)
  let S : ℝ := ⨆ A, f A
  have hbdd : BddAbove (Set.range f) := ⟨1, by
    rintro _ ⟨A, rfl⟩; have := measureReal_le_one (μ := μ) (s := A.1)
    have := measureReal_nonneg (μ := ν) (s := A.1)
    nlinarith [le_max_left (0 : ℝ) (1 - γ)]⟩
  have hS0 : 0 ≤ S := by
    rcases le_or_gt γ 1 with hγ1 | h1γ
    · have h0 : f ⟨Set.univ, .univ⟩ ≤ S := le_ciSup hbdd ⟨Set.univ, .univ⟩
      have hf0 : f ⟨Set.univ, .univ⟩ = 0 := by
        dsimp [f]; rw [probReal_univ, probReal_univ, max_eq_right (sub_nonneg.mpr hγ1)]; ring
      linarith
    · have h0 : f ⟨∅, .empty⟩ ≤ S := le_ciSup hbdd ⟨∅, .empty⟩
      have hf0 : f ⟨∅, .empty⟩ = 0 := by
        dsimp [f]; rw [measureReal_empty, measureReal_empty,
          max_eq_left (sub_nonpos.mpr h1γ.le)]; ring
      linarith
  let E₁ : ℝ≥0∞ := ⨆ (A : Set α) (_ : MeasurableSet A), μ A - ν' A
  let E₂ : ℝ≥0∞ := ⨆ (A : Set α) (_ : MeasurableSet A), ν' A - μ A
  have hν'_apply : ∀ A : Set α, ν' A = ENNReal.ofReal (γ * ν.real A) := fun A ↦ by
    rw [show ν' A = ENNReal.ofReal γ * ν A by rfl, ← ENNReal.ofReal_toReal (measure_ne_top ν A),
      ← ENNReal.ofReal_mul hγ]; rfl
  have hμ_apply : ∀ A : Set α, μ A = ENNReal.ofReal (μ.real A) := fun A ↦
    (ENNReal.ofReal_toReal (measure_ne_top μ A)).symm
  have hE₁_nt : E₁ ≠ ⊤ := ((iSup₂_le fun A _ ↦ tsub_le_self.trans (prob_le_one (μ := μ)
    (s := A))).trans_lt ENNReal.one_lt_top).ne
  have hE₂_nt : E₂ ≠ ⊤ := ((iSup₂_le fun A _ ↦ tsub_le_self.trans ((measure_mono
    (Set.subset_univ A)).trans_eq (by rw [hν'_apply, probReal_univ, mul_one]))).trans_lt
    ENNReal.ofReal_lt_top).ne
  have hE₁ : E₁ = ENNReal.ofReal (S + max 0 (1 - γ)) := by
    refine le_antisymm (iSup₂_le fun A hA ↦ ?_) ?_
    · rw [hμ_apply, hν'_apply, ← ENNReal.ofReal_sub _ (mul_nonneg hγ measureReal_nonneg)]
      exact ENNReal.ofReal_le_ofReal (by
        have hle := le_ciSup hbdd ⟨A, hA⟩; dsimp [f] at hle; linarith)
    · rw [ENNReal.ofReal_le_iff_le_toReal hE₁_nt]
      have hle : S ≤ E₁.toReal - max 0 (1 - γ) := ciSup_le fun A ↦ by
        have h1 : ENNReal.ofReal (1 * μ.real A.1 - γ * ν.real A.1) ≤ E₁ := by
          rw [one_mul, ENNReal.ofReal_sub _ (mul_nonneg hγ measureReal_nonneg), ← hμ_apply,
            ← hν'_apply]
          exact le_iSup₂ (f := fun (B : Set α) (_ : MeasurableSet B) ↦ μ B - ν' B) A.1 A.2
        linarith [(ENNReal.ofReal_le_iff_le_toReal hE₁_nt).mp h1]
      linarith
  have hE₂ : E₂ = ENNReal.ofReal (S + max 0 (γ - 1)) := by
    have hcomp_id : ∀ {A : Set α} (hA : MeasurableSet A),
        γ * ν.real A - μ.real A = f ⟨Aᶜ, hA.compl⟩ + max 0 (γ - 1) := fun {A} hA ↦ by
      dsimp [f]; rw [measureReal_compl hA, measureReal_compl hA, probReal_univ, probReal_univ]
      rcases le_or_gt γ 1 with h | h
      · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr (by linarith))]; ring
      · rw [max_eq_left (sub_nonpos.mpr h.le), max_eq_right (sub_nonneg.mpr (by linarith))]; ring
    refine le_antisymm (iSup₂_le fun A hA ↦ ?_) ?_
    · rw [hν'_apply, hμ_apply, ← ENNReal.ofReal_sub _ measureReal_nonneg, hcomp_id hA]
      exact ENNReal.ofReal_le_ofReal (by gcongr; exact le_ciSup hbdd ⟨Aᶜ, hA.compl⟩)
    · rw [ENNReal.ofReal_le_iff_le_toReal hE₂_nt]
      have hle : S ≤ E₂.toReal - max 0 (γ - 1) := ciSup_le fun A ↦ by
        have h1 : ENNReal.ofReal (γ * ν.real A.1ᶜ - μ.real A.1ᶜ) ≤ E₂ := by
          rw [ENNReal.ofReal_sub _ measureReal_nonneg, ← hν'_apply, ← hμ_apply]
          exact le_iSup₂ (f := fun (B : Set α) (_ : MeasurableSet B) ↦ ν' B - μ B) A.1ᶜ A.2.compl
        have h2 := (ENNReal.ofReal_le_iff_le_toReal hE₂_nt).mp h1
        rw [hcomp_id A.2.compl] at h2
        have hcc : f ⟨A.1ᶜᶜ, A.2.compl.compl⟩ = f A := by
          congr 1; exact Subtype.ext (compl_compl A.1)
        rw [hcc] at h2; linarith
      linarith
  have htv : tvDist μ ν' = 2 * S + |1 - γ| := by
    have hetv : etvDist μ ν' = ENNReal.ofReal (2 * S + |1 - γ|) := by
      rw [etvDist_eq_iSup_sub_add_iSup_sub]
      change E₁ + E₂ = _
      rw [hE₁, hE₂, ← ENNReal.ofReal_add (add_nonneg hS0 (le_max_left _ _))
        (add_nonneg hS0 (le_max_left _ _))]
      congr 1; rcases le_or_gt γ 1 with h | h
      · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr (by linarith)),
          abs_of_nonneg (sub_nonneg.mpr h)]; ring
      · rw [max_eq_left (sub_nonpos.mpr h.le), max_eq_right (sub_nonneg.mpr (by linarith)),
          abs_of_nonpos (sub_nonpos.mpr h.le)]; ring
    rw [tvDist, hetv,
      ENNReal.toReal_ofReal (add_nonneg (mul_nonneg zero_le_two hS0) (abs_nonneg _))]
  rw [genHockeyStickDiv_eq_iSup hγ zero_lt_one hμν]
  change ENNReal.ofReal S = _
  rw [show tvDist μ (ENNReal.ofReal γ • ν) = tvDist μ ν' from rfl, htv]
  congr 1; ring

/-- **Data-processing inequality for generalized hockey-stick divergence**: for probability
measures `μ, ν` and Markov kernel `κ`,
`genHockeyStickDiv γ ζ (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ genHockeyStickDiv γ ζ μ ν`. -/
theorem genHockeyStickDiv_comp_right_le (γ ζ : ℝ) (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (κ : Kernel α β) [IsMarkovKernel κ] :
    genHockeyStickDiv γ ζ (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ genHockeyStickDiv γ ζ μ ν :=
  fDiv_comp_right_le (convexOn_genHockeyStick γ ζ) (by simp) μ ν κ

end HockeyStickDiv

/-! ### Strong data-processing coefficients and Dobrushin contraction -/

section SDPIDobrushin

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- The **SDPI contraction coefficient at reference measure** `μ` for `fDiv φ` and `κ`. -/
noncomputable def fDivSDPIAt (φ : ℝ → ℝ) (μ : Measure α) (κ : Kernel α β) : ℝ≥0∞ :=
  ⨆ (ν : Measure α) (_ : IsProbabilityMeasure ν) (_ : ν ≠ μ) (_ : fDiv φ ν μ ≠ 0),
    fDiv φ (κ ∘ₘ ν) (κ ∘ₘ μ) / fDiv φ ν μ

/-- Definitional unfolding of `fDivSDPIAt`. -/
theorem fDivSDPIAt_def (φ : ℝ → ℝ) (μ : Measure α) (κ : Kernel α β) :
    fDivSDPIAt φ μ κ = ⨆ (ν : Measure α) (_ : IsProbabilityMeasure ν) (_ : ν ≠ μ)
      (_ : fDiv φ ν μ ≠ 0), fDiv φ (κ ∘ₘ ν) (κ ∘ₘ μ) / fDiv φ ν μ := by rfl

/-- The **global SDPI contraction coefficient** of kernel `κ` for `fDiv φ`. -/
noncomputable def fDivSDPI (φ : ℝ → ℝ) (κ : Kernel α β) : ℝ≥0∞ :=
  ⨆ (μ : Measure α) (_ : IsProbabilityMeasure μ), fDivSDPIAt φ μ κ

/-- Definitional unfolding of `fDivSDPI`. -/
theorem fDivSDPI_def (φ : ℝ → ℝ) (κ : Kernel α β) :
    fDivSDPI φ κ = ⨆ (μ : Measure α) (_ : IsProbabilityMeasure μ), fDivSDPIAt φ μ κ := by rfl

/-- **Pointwise SDPI bound**: for convex `φ` on `(0, ∞)` with `φ 1 = 0`, probability measures
`μ, ν` with `fDiv φ ν μ ≠ ⊤`, and Markov kernel `κ`,
`fDiv φ (κ ∘ₘ ν) (κ ∘ₘ μ) ≤ fDivSDPIAt φ μ κ * fDiv φ ν μ`. -/
theorem fDiv_comp_right_le_mul_fDivSDPIAt {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ioi 0) φ)
    (hφ1 : φ 1 = 0) {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : fDiv φ ν μ ≠ ⊤) (κ : Kernel α β) [IsMarkovKernel κ] :
    fDiv φ (κ ∘ₘ ν) (κ ∘ₘ μ) ≤ fDivSDPIAt φ μ κ * fDiv φ ν μ := by
  by_cases h0 : fDiv φ ν μ = 0
  · exact (fDiv_comp_right_le hcvx hφ1 ν μ κ).trans (by simp [h0])
  have hne : ν ≠ μ := fun h ↦ h0 (h ▸ fDiv_self hφ1 μ)
  have hdiv : fDiv φ (κ ∘ₘ ν) (κ ∘ₘ μ) / fDiv φ ν μ ≤ fDivSDPIAt φ μ κ :=
    le_iSup_of_le ν (le_iSup_of_le ‹_› (le_iSup_of_le hne (le_iSup_of_le h0 le_rfl)))
  exact (ENNReal.div_mul_cancel h0 hfin).symm.trans_le (mul_le_mul_of_nonneg_right hdiv bot_le)

/-- **Global SDPI bound**: `fDiv φ (κ ∘ₘ ν) (κ ∘ₘ μ) ≤ fDivSDPI φ κ * fDiv φ ν μ`. -/
theorem fDiv_comp_right_le_mul_fDivSDPI {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ioi 0) φ)
    (hφ1 : φ 1 = 0) {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : fDiv φ ν μ ≠ ⊤) (κ : Kernel α β) [IsMarkovKernel κ] :
    fDiv φ (κ ∘ₘ ν) (κ ∘ₘ μ) ≤ fDivSDPI φ κ * fDiv φ ν μ :=
  (fDiv_comp_right_le_mul_fDivSDPIAt hcvx hφ1 hfin κ).trans
    (by gcongr; exact le_iSup₂ (f := fun μ _ ↦ fDivSDPIAt φ μ κ) μ ‹_›)

/-- Every local SDPI contraction coefficient is bounded above by `1`. -/
theorem fDivSDPIAt_le_one {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ioi 0) φ) (hφ1 : φ 1 = 0)
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ] :
    fDivSDPIAt φ μ κ ≤ 1 :=
  iSup₂_le fun ν _ ↦ iSup₂_le fun _ _ ↦ ENNReal.div_le_of_le_mul'
    (by rw [mul_one]; exact fDiv_comp_right_le hcvx hφ1 ν μ κ)

/-- Every global SDPI contraction coefficient is bounded above by `1`. -/
theorem fDivSDPI_le_one {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ioi 0) φ) (hφ1 : φ 1 = 0)
    (κ : Kernel α β) [IsMarkovKernel κ] : fDivSDPI φ κ ≤ 1 :=
  iSup₂_le fun μ _ ↦ fDivSDPIAt_le_one hcvx hφ1 μ κ

/-- Post-processing decreases the global SDPI contraction coefficient. -/
theorem fDivSDPI_map_le {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ioi 0) φ) (hφ1 : φ 1 = 0)
    (κ : Kernel α β) [IsMarkovKernel κ] {g : β → γ} (hg : Measurable g) :
    fDivSDPI φ (κ.map g) ≤ fDivSDPI φ κ := by
  refine iSup₂_le fun μ _ ↦ iSup₂_le fun ν _ ↦ iSup₂_le fun _ _ ↦ ?_
  by_cases hfin : fDiv φ ν μ = ⊤; · rw [hfin, ENNReal.div_top]; exact bot_le
  refine ENNReal.div_le_of_le_mul' ?_
  rw [← Measure.map_comp ν κ hg, ← Measure.map_comp μ κ hg, mul_comm]
  exact (fDiv_map_le hcvx hφ1 (κ ∘ₘ ν) (κ ∘ₘ μ) hg).trans
    (fDiv_comp_right_le_mul_fDivSDPI hcvx hφ1 hfin κ)

/-- Pre-processing decreases the global SDPI contraction coefficient. -/
theorem fDivSDPI_comap_le {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ioi 0) φ) (hφ1 : φ 1 = 0)
    (κ : Kernel β γ) [IsMarkovKernel κ] {g : α → β} (hg : Measurable g) :
    fDivSDPI φ (κ.comap g hg) ≤ fDivSDPI φ κ := by
  refine iSup₂_le fun μ _ ↦ iSup₂_le fun ν _ ↦ iSup₂_le fun _ _ ↦ ?_
  by_cases hfin : fDiv φ ν μ = ⊤; · rw [hfin, ENNReal.div_top]; exact bot_le
  have hcomp : ∀ ρ : Measure α, (κ.comap g hg) ∘ₘ ρ = κ ∘ₘ (ρ.map g) := fun ρ ↦ by
    ext s hs; rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      Measure.bind_apply hs κ.aemeasurable, MeasureTheory.lintegral_map (κ.measurable_coe hs) hg]
    rfl
  refine ENNReal.div_le_of_le_mul' ?_; rw [hcomp ν, hcomp μ, mul_comm]
  exact (fDiv_comp_right_le_mul_fDivSDPI hcvx hφ1 ((fDiv_map_le hcvx hφ1 ν μ hg).trans_lt
    (Ne.lt_top hfin)).ne κ).trans (by gcongr; exact fDiv_map_le hcvx hφ1 ν μ hg)

private lemma fDiv_comp_right_le_dobrushinCoeff_of_not_ac {φ : ℝ → ℝ} (hφ1 : φ 1 = 0)
    {ν μ : Measure α} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hνμ : ¬ ν ≪ μ) (κ : Kernel α β) [IsMarkovKernel κ] :
    fDiv φ (κ ∘ₘ ν) (κ ∘ₘ μ) ≤ ENNReal.ofReal (dobrushinCoeff κ) * fDiv φ ν μ := by
  rw [fDiv_of_not_ac φ hνμ]; by_cases hd : dobrushinCoeff κ = 0
  · have htv : tvDist (κ ∘ₘ ν) (κ ∘ₘ μ) ≤ 0 := by
      simpa [hd] using tvDist_comp_le_mul_dobrushinCoeff κ (by simp : ν univ = μ univ)
    rw [tvDist_eq_zero_iff.mp (le_antisymm htv tvDist_nonneg), fDiv_self hφ1]; simp
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (dobrushinCoeff_nonneg κ)
      (Ne.symm hd))).ne']; exact le_top

private lemma genHockeyStickDiv_one_eq_lintegral_of_le_one {γ : ℝ} (hγ1 : γ ≤ 1)
    {ν μ : Measure α} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hνμ : ν ≪ μ) :
    genHockeyStickDiv γ 1 ν μ =
      ∫⁻ x, ENNReal.ofReal (max 0 (γ - (ν.rnDeriv μ x).toReal)) ∂μ := by
  have ha : ∀ t > 0, (1 : ℝ) * (t - 1) ≤ max 0 (1 * t - γ) - max 0 (1 - γ) := fun t _ ↦ by
    rw [max_eq_right (sub_nonneg.mpr hγ1)]; rcases le_total (1 * t) γ with h | h <;>
      [rw [max_eq_left (sub_nonpos.mpr h)]; rw [max_eq_right (sub_nonneg.mpr h)]] <;> linarith
  rw [genHockeyStickDiv_def,
    fDiv_eq_lintegral_of_subgrad (convexOn_genHockeyStick γ 1) (by simp) ha hνμ]
  exact lintegral_congr fun _ ↦ by
    simpa using fDivShifted_genHockeyStick_of_le (γ := γ) (ζ := 1) hγ1 ENNReal.toReal_nonneg

private lemma genHockeyStickDiv_one_eq_lintegral_of_one_le {γ : ℝ} (h1γ : 1 ≤ γ)
    {ν μ : Measure α} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hνμ : ν ≪ μ) :
    genHockeyStickDiv γ 1 ν μ =
      ∫⁻ x, ENNReal.ofReal (max 0 ((ν.rnDeriv μ x).toReal - γ)) ∂μ := by
  have hφ : (fun t : ℝ ↦ max 0 (1 * t - γ) - max 0 (1 - γ)) = fun t ↦ max 0 (t - γ) := by
    ext t; rw [one_mul, max_eq_left (sub_nonpos.mpr h1γ), sub_zero]
  rw [genHockeyStickDiv_def, hφ, fDiv_eq_lintegral_of_nonneg
    (hφ ▸ convexOn_genHockeyStick γ 1) (by simp [max_eq_left (sub_nonpos.mpr h1γ)])
    (fun _ _ ↦ le_max_left _ _) ((by fun_prop : Continuous fun t : ℝ ↦
      max 0 (t - γ)).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) hνμ]

private lemma genHockeyStickDiv_eq_ofReal_mul_genHockeyStickDiv_one {γ ζ : ℝ} (hγ : 0 ≤ γ)
    (hζ : 0 < ζ) {ν μ : Measure α} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hνμ : ν ≪ μ) :
    genHockeyStickDiv γ ζ ν μ = ENNReal.ofReal ζ * genHockeyStickDiv (γ / ζ) 1 ν μ := by
  rw [genHockeyStickDiv_eq_iSup hγ hζ hνμ,
    genHockeyStickDiv_eq_iSup (div_nonneg hγ hζ.le) zero_lt_one hνμ, ← ENNReal.ofReal_mul hζ.le]
  congr 1; rw [Real.mul_iSup_of_nonneg hζ.le]; congr 1 with A
  rcases le_or_gt ζ γ with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_left (sub_nonpos.mpr ((one_le_div hζ).mpr h))]
    field_simp [hζ.ne']; ring
  · rw [max_eq_right (sub_nonneg.mpr h.le),
      max_eq_right (sub_nonneg.mpr ((div_le_one hζ).mpr h.le))]; field_simp [hζ.ne']

private lemma genHockeyStickDiv_one_comp_right_le_dobrushinCoeff {γ : ℝ} (hγ : 0 ≤ γ)
    {ν μ : Measure α} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] (hνμ : ν ≪ μ)
    (κ : Kernel α β) [IsMarkovKernel κ] :
    genHockeyStickDiv γ 1 (κ ∘ₘ ν) (κ ∘ₘ μ) ≤
      ENNReal.ofReal (dobrushinCoeff κ) * genHockeyStickDiv γ 1 ν μ := by
  rcases eq_or_lt_of_le hγ with rfl | _
  · exact (genHockeyStickDiv_le_min le_rfl one_pos (hνμ.comp_right κ)).trans (by simp)
  let Eγ : ℝ := (genHockeyStickDiv γ 1 ν μ).toReal
  have hEγ_ofReal : ENNReal.ofReal Eγ = genHockeyStickDiv γ 1 ν μ := ENNReal.ofReal_toReal
    (((genHockeyStickDiv_le_min hγ one_pos hνμ).trans (ENNReal.ofReal_le_one.mpr
      (min_le_left _ _))).trans_lt ENNReal.one_lt_top).ne
  have hEγ_bound : ∀ A, MeasurableSet A → ν.real A - γ * μ.real A ≤ Eγ + max 0 (1 - γ) := by
    intro A hA
    have hbd : BddAbove (Set.range fun S : {S : Set α // MeasurableSet S} ↦
        1 * ν.real S.1 - γ * μ.real S.1 - max 0 (1 - γ)) := ⟨1, by
      rintro _ ⟨S, rfl⟩; have := measureReal_le_one (μ := ν) (s := S.1)
      linarith [le_max_left (0 : ℝ) (1 - γ),
        mul_nonneg hγ (measureReal_nonneg (μ := μ) (s := S.1))]⟩
    have hle : ENNReal.ofReal (1 * ν.real A - γ * μ.real A - max 0 (1 - γ)) ≤
        ENNReal.ofReal Eγ := by
      rw [hEγ_ofReal, genHockeyStickDiv_eq_iSup hγ one_pos hνμ]
      exact ENNReal.ofReal_le_ofReal (le_ciSup hbd ⟨A, hA⟩)
    linarith [(ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle]
  have hne : Nonempty α := ⟨(nonempty_of_measure_ne_zero (by simp : ν Set.univ ≠ 0)).some⟩
  rw [genHockeyStickDiv_eq_iSup hγ zero_lt_one (hνμ.comp_right κ), ← hEγ_ofReal,
    ← ENNReal.ofReal_mul (dobrushinCoeff_nonneg κ)]
  refine ENNReal.ofReal_le_ofReal (ciSup_le fun B ↦ ?_)
  let h : α → ℝ := fun x ↦ (κ x B.1).toReal
  have hh_meas : Measurable h := (κ.measurable_coe B.2).ennreal_toReal
  have hh_le_one : ∀ x, h x ≤ 1 := fun x ↦
    (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := κ x) (s := B.1))).trans_eq (by simp)
  let a : ℝ := ⨅ x, h x; let b : ℝ := ⨆ x, h x
  have hbd_b : BddAbove (Set.range h) := ⟨1, by rintro _ ⟨x, rfl⟩; exact hh_le_one x⟩
  have hbd_a : BddBelow (Set.range h) := ⟨0, by rintro _ ⟨x, rfl⟩; exact ENNReal.toReal_nonneg⟩
  have hab : a ≤ b :=
    (ciInf_le hbd_a (Classical.arbitrary α)).trans (le_ciSup hbd_b (Classical.arbitrary α))
  have hba_le : b - a ≤ dobrushinCoeff κ := by
    have hdiff : ∀ x x' : α, h x - dobrushinCoeff κ ≤ h x' := fun x x' ↦ by
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
        ennrealDobrushinCoeff_ne_top κ⟩) (apply_le_add_ennrealDobrushinCoeff κ x x' B.2)
      rw [ENNReal.toReal_add (measure_ne_top _ _) (ennrealDobrushinCoeff_ne_top κ),
        ← dobrushinCoeff_def] at h1; dsimp [h]; linarith
    linarith [ciSup_le fun x ↦ show h x ≤ a + dobrushinCoeff κ by linarith [le_ciInf (hdiff x)]]
  let g : α → ℝ := fun x ↦ h x - a
  have hg_meas : Measurable g := hh_meas.sub measurable_const
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ sub_nonneg.mpr (ciInf_le hbd_a x)
  have hg_le : ∀ x, g x ≤ b - a := fun x ↦ sub_le_sub_right (le_ciSup hbd_b x) a
  have hg_int : ∀ (ρ : Measure α), [IsProbabilityMeasure ρ] → Integrable g ρ := fun ρ _ ↦
    (integrable_const (b - a)).mono' hg_meas.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hg_nn x)]; exact hg_le x)
  have hcomp_real : ∀ (ρ : Measure α), [IsProbabilityMeasure ρ] →
      (κ ∘ₘ ρ).real B.1 = a + ∫ x, g x ∂ρ := fun ρ _ ↦ by
    have hρ : (κ ∘ₘ ρ).real B.1 = ∫ x, h x ∂ρ := by
      rw [measureReal_def, Measure.bind_apply B.2 κ.aemeasurable, integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) hh_meas.aestronglyMeasurable]
      exact congrArg ENNReal.toReal (lintegral_congr fun x ↦
        (ENNReal.ofReal_toReal (measure_ne_top (κ x) B.1)).symm)
    rw [hρ, show (∫ x, h x ∂ρ) = ∫ x, (a + g x) ∂ρ by congr 1 with x; dsimp [g]; ring,
      integral_add (integrable_const a) (hg_int ρ), integral_const, probReal_univ, smul_eq_mul,
      one_mul]
  have hint_slice : ∀ (ρ : Measure α), [IsProbabilityMeasure ρ] →
      IntegrableOn (fun t : ℝ ↦ ρ.real {x | t ≤ g x}) (Set.Ioc 0 (b - a)) := fun ρ _ ↦
    (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (1 : ℝ))).mono' ((Antitone.measurable
      fun _ _ hst ↦ measureReal_mono fun _ hx ↦ hst.trans hx).aestronglyMeasurable.restrict)
      (ae_of_all _ fun _ ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hdiff_layer : ∫ x, g x ∂ν - γ * ∫ x, g x ∂μ ≤ (b - a) * (Eγ + max 0 (1 - γ)) := by
    rw [(hg_int ν).integral_eq_integral_Ioc_meas_le (ae_of_all _ hg_nn) (ae_of_all _ hg_le),
      (hg_int μ).integral_eq_integral_Ioc_meas_le (ae_of_all _ hg_nn) (ae_of_all _ hg_le),
      ← integral_const_mul, ← integral_sub (hint_slice ν) ((hint_slice μ).const_mul γ)]
    refine (setIntegral_mono_on ((hint_slice ν).sub ((hint_slice μ).const_mul γ))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t _ ↦
        hEγ_bound _ (measurableSet_le measurable_const hg_meas)).trans_eq ?_
    rw [setIntegral_const, Real.volume_real_Ioc_of_le (sub_nonneg.mpr hab), sub_zero, smul_eq_mul]
  have hquad : a * (1 - γ) + (b - a - 1) * max 0 (1 - γ) ≤ 0 := by
    rcases le_or_gt 1 γ with h1γ | hγ1
    · rw [max_eq_left (sub_nonpos.mpr h1γ), mul_zero, add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (le_ciInf fun _ ↦ ENNReal.toReal_nonneg)
        (sub_nonpos.mpr h1γ)
    · rw [max_eq_right (sub_nonneg.mpr hγ1.le),
        show a * (1 - γ) + (b - a - 1) * (1 - γ) = (b - 1) * (1 - γ) by ring]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ciSup_le hh_le_one))
        (sub_pos.mpr hγ1).le
  rw [hcomp_real ν, hcomp_real μ]
  calc 1 * (a + ∫ x, g x ∂ν) - γ * (a + ∫ x, g x ∂μ) - max 0 (1 - γ)
      = a * (1 - γ) + (∫ x, g x ∂ν - γ * ∫ x, g x ∂μ) - max 0 (1 - γ) := by ring
    _ ≤ (b - a) * Eγ + (a * (1 - γ) + (b - a - 1) * max 0 (1 - γ)) := by linarith
    _ ≤ dobrushinCoeff κ * Eγ :=
        (by linarith : _ ≤ (b - a) * Eγ).trans (mul_le_mul_of_nonneg_right hba_le
          ENNReal.toReal_nonneg)

/-- **Dobrushin contraction for generalized hockey-stick divergence**: unconditionally for `0 ≤ γ`,
`0 < ζ`, probability measures `ν, μ`, and Markov kernel `κ`,
`genHockeyStickDiv γ ζ (κ ∘ₘ ν) (κ ∘ₘ μ) ≤
  ENNReal.ofReal (dobrushinCoeff κ) * genHockeyStickDiv γ ζ ν μ`. -/
theorem genHockeyStickDiv_comp_right_le_dobrushinCoeff {γ ζ : ℝ} (hγ : 0 ≤ γ) (hζ : 0 < ζ)
    (ν μ : Measure α) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    genHockeyStickDiv γ ζ (κ ∘ₘ ν) (κ ∘ₘ μ) ≤
      ENNReal.ofReal (dobrushinCoeff κ) * genHockeyStickDiv γ ζ ν μ := by
  by_cases hνμ : ν ≪ μ; swap; · exact fDiv_comp_right_le_dobrushinCoeff_of_not_ac (by simp) hνμ κ
  rw [genHockeyStickDiv_eq_ofReal_mul_genHockeyStickDiv_one hγ hζ (hνμ.comp_right κ),
    genHockeyStickDiv_eq_ofReal_mul_genHockeyStickDiv_one hγ hζ hνμ, mul_left_comm]
  gcongr; exact genHockeyStickDiv_one_comp_right_le_dobrushinCoeff (div_nonneg hγ hζ.le) hνμ κ

private lemma riemannSlope_support {h : ℝ → ℝ} {B : ℝ} (hcvx : ConvexOn ℝ (Set.Ioo 0 B) h)
    {x y : ℝ} (hx : x ∈ Set.Ioo 0 B) (hy : y ∈ Set.Ioo 0 B) :
    h x + derivWithin h (Set.Ioi x) x * (y - x) ≤ h y := by
  have hx' : x ∈ interior (Set.Ioo 0 B) := by simpa [interior_Ioo] using hx
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · have hle := (hcvx.slope_le_leftDeriv_of_mem_interior hy hx' hlt).trans
      (hcvx.leftDeriv_le_rightDeriv_of_mem_interior hx')
    rw [slope_def_field] at hle; nlinarith [mul_le_mul_of_nonneg_right hle (sub_pos.mpr hlt).le,
      div_mul_cancel₀ (h x - h y) (sub_pos.mpr hlt).ne']
  · simp
  · have hsl := hcvx.rightDeriv_le_slope_of_mem_interior hx' hy hgt; rw [slope_def_field] at hsl
    nlinarith [mul_le_mul_of_nonneg_right hsl (sub_pos.mpr hgt).le,
      div_mul_cancel₀ (h y - h x) (sub_pos.mpr hgt).ne']

private lemma riemannSlope_one_nonneg {h : ℝ → ℝ} {B : ℝ} (hB : 1 < B)
    (hcvx : ConvexOn ℝ (Set.Ioo 0 B) h) (h1 : h 1 = 0) (hnn : ∀ u ∈ Set.Ioo 0 B, 0 ≤ h u) :
    0 ≤ derivWithin h (Set.Ioi 1) 1 := by
  have ht := hcvx.hasDerivWithinAt_rightDeriv_of_mem_interior
    (by rw [interior_Ioo]; exact ⟨zero_lt_one, hB⟩)
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self (not_lt.mpr le_rfl)] at ht
  have : (𝓝[>] (1 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht (by
    filter_upwards [Ioo_mem_nhdsGT hB] with t ht1; rw [slope_def_field, h1, sub_zero]
    exact div_nonneg (hnn t ⟨zero_lt_one.trans ht1.1, ht1.2⟩) (sub_pos.mpr ht1.1).le)

private noncomputable def riemannCoef (h : ℝ → ℝ) (N k : ℕ) : ℝ :=
  let s : ℝ → ℝ := fun u ↦ derivWithin h (Set.Ioi u) u
  match k with | 0 => s 1 | j + 1 => s (1 + ((j + 1 : ℕ) : ℝ) / N) - s (1 + (j : ℝ) / N)

private noncomputable def riemannGrid (h : ℝ → ℝ) (N M : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (M + 1), riemannCoef h N k * max 0 (t - (1 + (k : ℝ) / N))

private lemma riemannGrid_eval_interval (h : ℝ → ℝ) (N : ℕ) (hN : 1 ≤ N) {M K : ℕ}
    (hK : K ≤ M) {t : ℝ} (ht1 : 1 + (K : ℝ) / N ≤ t)
    (ht2 : K < M → t ≤ 1 + ((K + 1 : ℕ) : ℝ) / N) :
    let s : ℝ → ℝ := fun u ↦ derivWithin h (Set.Ioi u) u
    let x : ℕ → ℝ := fun k ↦ 1 + (k : ℝ) / N
    riemannGrid h N M t = s (x K) * (t - x K) + ∑ k ∈ Finset.range K, s (x k) * (1 / N) := by
  intro s x; have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hx_mono : StrictMono x := fun _ _ hij ↦ by dsimp [x]; gcongr
  have hsum : ∀ j : ℕ, ∑ k ∈ Finset.range (j + 1), riemannCoef h N k * (t - x k) =
      s (x j) * (t - x j) + ∑ k ∈ Finset.range j, s (x k) * (1 / N) := fun j ↦ by
    induction j with
    | zero => simp [riemannCoef, x, s]
    | succ j ih => rw [Finset.sum_range_succ (n := j + 1), ih, Finset.sum_range_succ (n := j),
        riemannCoef]; dsimp only [s, x]; push_cast; ring
  rw [riemannGrid, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hK),
    Finset.sum_congr rfl fun k hk ↦ by rw [max_eq_right (sub_nonneg.mpr
      ((hx_mono.monotone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans ht1))],
    Finset.sum_eq_zero (s := Finset.Ico (K + 1) (M + 1)) fun k hk ↦ by
      rw [max_eq_left (sub_nonpos.mpr ((ht2 (by have := Finset.mem_Ico.mp hk; omega)).trans
        (hx_mono.monotone (Finset.mem_Ico.mp hk).1))), mul_zero], add_zero, hsum K]

private lemma riemannGrid_spec {h : ℝ → ℝ} {B : ℝ} (hB : 1 < B)
    (hcvx : ConvexOn ℝ (Set.Ioo 0 B) h) (h1 : h 1 = 0) (hnn : ∀ u ∈ Set.Ioo 0 B, 0 ≤ h u)
    {N M : ℕ} (hN : 1 ≤ N) (hMB : 1 + (M : ℝ) / N < B) :
    let s : ℝ → ℝ := fun u ↦ derivWithin h (Set.Ioi u) u
    (∀ k ≤ M, 0 ≤ riemannCoef h N k) ∧ (∀ t, 0 ≤ riemannGrid h N M t) ∧
      (∀ t ≤ 1, riemannGrid h N M t = 0) ∧ (∀ t, 1 ≤ t → t < B → riemannGrid h N M t ≤ h t) ∧
      (∀ t, 1 ≤ t → t ≤ 1 + (M : ℝ) / N → h t - riemannGrid h N M t ≤ (s t - s 1) / N) := by
  intro s; let x : ℕ → ℝ := fun k ↦ 1 + (k : ℝ) / N; have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hx_mem : ∀ k ≤ M, x k ∈ Set.Ioo 0 B := fun k hk ↦ ⟨by dsimp [x]; positivity, by
    have : (k : ℝ) / N ≤ (M : ℝ) / N := div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) hN0.le
    dsimp [x]; linarith⟩
  have hx_step : ∀ k, x (k + 1) - x k = 1 / N := fun k ↦ by dsimp [x]; push_cast; ring
  have hs_mono : MonotoneOn s (Set.Ioo 0 B) := fun u hu v hv huv ↦ hcvx.monotoneOn_rightDeriv
    (by simpa [interior_Ioo] using hu) (by simpa [interior_Ioo] using hv) huv
  have hcoef : ∀ k ≤ M, 0 ≤ riemannCoef h N k := fun k hk ↦ match k with
    | 0 => riemannSlope_one_nonneg hB hcvx h1 hnn
    | j + 1 => sub_nonneg.mpr (hs_mono (hx_mem j (by omega)) (hx_mem (j + 1) hk)
        (by dsimp [x]; gcongr; exact Nat.le_succ j))
  have hstep : ∀ u v, u ∈ Set.Ioo 0 B → v ∈ Set.Ioo 0 B →
      h v - h u - s u * (v - u) ≤ (s v - s u) * (v - u) := fun u v hu hv ↦ by
    have := riemannSlope_support hcvx hv hu; dsimp only [s]; linarith
  have hK_eval : ∀ {t : ℝ} {K : ℕ}, 1 ≤ t → K = min M ⌊(N : ℝ) * (t - 1)⌋₊ →
      (K < M → t - x K < 1 / N) → x K ≤ t ∧
      riemannGrid h N M t = s (x K) * (t - x K) + ∑ k ∈ Finset.range K, s (x k) * (1 / N) := by
    intro t K h1t hK hlt
    have hxK : x K ≤ t := by
      have := ((Nat.cast_le (α := ℝ)).mpr (hK ▸ min_le_right M _)).trans
        (Nat.floor_le (mul_nonneg hN0.le (sub_nonneg.mpr h1t)))
      have := (div_le_iff₀ hN0).mpr (by linarith : (K : ℝ) ≤ (t - 1) * N); dsimp [x]; linarith
    refine ⟨hxK, riemannGrid_eval_interval h N hN (hK ▸ min_le_left _ _) hxK fun hk ↦ ?_⟩
    have := hlt hk; push_cast; rw [add_div]; dsimp [x] at this; linarith
  have hlt_floor : ∀ {t : ℝ} {K : ℕ}, K = ⌊(N : ℝ) * (t - 1)⌋₊ → t - x K < 1 / N := by
    intro t K hK
    have hlt_mul : (t - 1) * N < (K : ℝ) + 1 := by
      simpa [hK, mul_comm] using Nat.lt_floor_add_one ((N : ℝ) * (t - 1))
    have := (lt_div_iff₀ hN0).mpr hlt_mul
    dsimp [x]; rw [add_div] at this; linarith
  refine ⟨hcoef, fun t ↦ Finset.sum_nonneg fun k hk ↦ mul_nonneg (hcoef k
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (le_max_left _ _),
    fun t ht1 ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [max_eq_left (sub_nonpos.mpr
        (by linarith [show (0 : ℝ) ≤ (k : ℝ) / N by positivity] : t ≤ 1 + (k : ℝ) / N)), mul_zero],
    fun t h1t htB ↦ ?_, fun t h1t htM ↦ ?_⟩
  · let K := min M ⌊(N : ℝ) * (t - 1)⌋₊
    obtain ⟨_, hev⟩ := hK_eval h1t rfl (fun hk ↦ hlt_floor (by omega))
    have hsum_le : ∑ k ∈ Finset.range K, s (x k) * (1 / N) ≤ h (x K) :=
      calc ∑ k ∈ Finset.range K, s (x k) * (1 / N)
          ≤ ∑ k ∈ Finset.range K, (h (x (k + 1)) - h (x k)) := Finset.sum_le_sum fun k hk ↦ by
            have hk' := (Finset.mem_range.mp hk).trans_le (min_le_left M _)
            have := riemannSlope_support hcvx (hx_mem k hk'.le) (hx_mem (k + 1) hk')
            rw [hx_step k] at this; dsimp only [s] at this ⊢; linarith
        _ = h (x K) := by rw [Finset.sum_range_sub (fun k ↦ h (x k)) K]; simp [x, h1]
    have := riemannSlope_support hcvx (hx_mem K (min_le_left _ _)) ⟨zero_lt_one.trans_le h1t, htB⟩
    rw [hev]; dsimp only [s]; linarith
  · let K := ⌊(N : ℝ) * (t - 1)⌋₊
    have hK : K ≤ M := Nat.floor_le_of_le (by
      have := mul_le_of_le_div₀ (by positivity) hN0.le (by linarith : t - 1 ≤ (M : ℝ) / N)
      linarith)
    have htK := hlt_floor (t := t) rfl
    obtain ⟨hxK, hev⟩ := hK_eval h1t (by omega : K = min M ⌊(N : ℝ) * (t - 1)⌋₊) (fun _ ↦ htK)
    have htm : t ∈ Set.Ioo 0 B := ⟨zero_lt_one.trans_le h1t, htM.trans_lt hMB⟩
    have h1top : h t - h (x K) - s (x K) * (t - x K) ≤ (s t - s (x K)) / N :=
      (hstep (x K) t (hx_mem K hK) htm).trans ((mul_le_mul_of_nonneg_left htK.le
        (sub_nonneg.mpr (hs_mono (hx_mem K hK) htm hxK))).trans_eq (by ring))
    have hsum : h (x K) - ∑ k ∈ Finset.range K, s (x k) * (1 / N) ≤ (s (x K) - s 1) / N :=
      calc h (x K) - ∑ k ∈ Finset.range K, s (x k) * (1 / N)
          = ∑ k ∈ Finset.range K, (h (x (k + 1)) - h (x k) - s (x k) * (1 / N)) := by
            rw [show h (x K) = ∑ k ∈ Finset.range K, (h (x (k + 1)) - h (x k)) by
              rw [Finset.sum_range_sub (fun k ↦ h (x k)) K]; simp [x, h1], ← Finset.sum_sub_distrib]
        _ ≤ ∑ k ∈ Finset.range K, (s (x (k + 1)) - s (x k)) / N := Finset.sum_le_sum fun k hk ↦ by
            have hk' := (Finset.mem_range.mp hk).trans_le hK
            have := hstep (x k) (x (k + 1)) (hx_mem k hk'.le) (hx_mem (k + 1) hk')
            rw [hx_step k] at this; exact this.trans_eq (by ring)
        _ = (s (x K) - s 1) / N := by
            rw [← Finset.sum_div, Finset.sum_range_sub (fun k ↦ s (x k)) K]; simp [x]
    rw [hev]; dsimp only [s, x] at h1top hsum ⊢; rw [sub_div] at h1top hsum ⊢; linarith

private lemma ofReal_tendsto_of_bounds {f : ℕ → ℝ} {y c : ℝ}
    (hlo : ∀ᶠ N in atTop, y - f N ≤ c / N) (hhi : ∀ᶠ N in atTop, f N ≤ y) :
    Tendsto (fun N ↦ ENNReal.ofReal (f N)) atTop (𝓝 (ENNReal.ofReal y)) := by
  have hlim : Tendsto (fun N : ℕ ↦ y - c / N) atTop (𝓝 y) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := c)).div_atTop tendsto_natCast_atTop_atTop)
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
      (hlo.mono fun _ h ↦ by linarith) hhi)

private lemma hockeyStick_sum_eval {δ : Type*} [MeasurableSpace δ] {M₁ M₂ : ℕ}
    {c₁ γ₁ c₂ γ₂ : ℕ → ℝ} (hc₁ : ∀ k ∈ Finset.range M₁, 0 ≤ c₁ k)
    (hγ₁ : ∀ k ∈ Finset.range M₁, 1 ≤ γ₁ k) (hc₂ : ∀ k ∈ Finset.range M₂, 0 ≤ c₂ k)
    (hγ₂ : ∀ k ∈ Finset.range M₂, 0 ≤ γ₂ k ∧ γ₂ k ≤ 1)
    {ρ₁ ρ₂ : Measure δ} [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] (hρ : ρ₁ ≪ ρ₂) :
    ∫⁻ z, ENNReal.ofReal
      (∑ k ∈ Finset.range M₁, c₁ k * max 0 ((ρ₁.rnDeriv ρ₂ z).toReal - γ₁ k) +
       ∑ k ∈ Finset.range M₂, c₂ k * max 0 (γ₂ k - (ρ₁.rnDeriv ρ₂ z).toReal)) ∂ρ₂ =
    ∑ k ∈ Finset.range M₁, ENNReal.ofReal (c₁ k) * genHockeyStickDiv (γ₁ k) 1 ρ₁ ρ₂ +
    ∑ k ∈ Finset.range M₂, ENNReal.ofReal (c₂ k) * genHockeyStickDiv (γ₂ k) 1 ρ₁ ρ₂ := by
  let r : δ → ℝ := fun z ↦ (ρ₁.rnDeriv ρ₂ z).toReal
  have hr : Measurable r := (ρ₁.measurable_rnDeriv ρ₂).ennreal_toReal
  have hpt : ∀ z, ENNReal.ofReal (∑ k ∈ Finset.range M₁, c₁ k * max 0 (r z - γ₁ k) +
        ∑ k ∈ Finset.range M₂, c₂ k * max 0 (γ₂ k - r z)) =
      ∑ k ∈ Finset.range M₁, ENNReal.ofReal (c₁ k * max 0 (r z - γ₁ k)) +
      ∑ k ∈ Finset.range M₂, ENNReal.ofReal (c₂ k * max 0 (γ₂ k - r z)) := fun z ↦ by
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun k hk ↦ mul_nonneg (hc₁ k hk) (le_max_left _ _))
        (Finset.sum_nonneg fun k hk ↦ mul_nonneg (hc₂ k hk) (le_max_left _ _)),
      ENNReal.ofReal_sum_of_nonneg (fun k hk ↦ mul_nonneg (hc₁ k hk) (le_max_left _ _)),
      ENNReal.ofReal_sum_of_nonneg (fun k hk ↦ mul_nonneg (hc₂ k hk) (le_max_left _ _))]
  rw [lintegral_congr hpt, lintegral_add_right _ (by fun_prop),
    lintegral_finsetSum _ (fun _ _ ↦ by fun_prop), lintegral_finsetSum _ (fun _ _ ↦ by fun_prop)]
  congr 1 <;> refine Finset.sum_congr rfl fun k hk ↦ ?_
  · simp_rw [ENNReal.ofReal_mul (hc₁ k hk)]
    rw [lintegral_const_mul _ (f := fun z ↦ ENNReal.ofReal (max 0 (r z - γ₁ k))) (by fun_prop),
      ← genHockeyStickDiv_one_eq_lintegral_of_one_le (hγ₁ k hk) hρ]
  · simp_rw [ENNReal.ofReal_mul (hc₂ k hk)]
    rw [lintegral_const_mul _ (f := fun z ↦ ENNReal.ofReal (max 0 (γ₂ k - r z))) (by fun_prop),
      ← genHockeyStickDiv_one_eq_lintegral_of_le_one (hγ₂ k hk).2 hρ]

/-- **Cohen–Iwasa–Răutu–Ruskai–Seneta–Zbăganu Dobrushin contraction theorem**: for any convex
generator `φ : ℝ → ℝ` on `(0, ∞)` with `φ 1 = 0`, probability measures `ν, μ`, and Markov kernel
`κ`, `fDiv φ (κ ∘ₘ ν) (κ ∘ₘ μ) ≤ ENNReal.ofReal (dobrushinCoeff κ) * fDiv φ ν μ`. -/
theorem fDiv_comp_right_le_dobrushinCoeff {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ioi 0) φ)
    (hφ1 : φ 1 = 0) (ν μ : Measure α) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ] :
    fDiv φ (κ ∘ₘ ν) (κ ∘ₘ μ) ≤ ENNReal.ofReal (dobrushinCoeff κ) * fDiv φ ν μ := by
  by_cases hνμ : ν ≪ μ; swap; · exact fDiv_comp_right_le_dobrushinCoeff_of_not_ac hφ1 hνμ κ
  let a := fDivSubgrad φ
  have ha : ∀ t > 0, a * (t - 1) ≤ φ t := fun _ ht ↦ fDivSubgrad_spec hcvx hφ1 ht
  let g : ℝ → ℝ := fun u ↦ φ u - a * (u - 1); let h₂ : ℝ → ℝ := fun u ↦ g (2 - u)
  have hg_cvx : ∀ B, ConvexOn ℝ (Set.Ioo 0 B) g := fun B ↦ ⟨convex_Ioo 0 B,
    fun x hx y hy u v hu hv huv ↦ by
      have h := hcvx.2 hx.1 hy.1 hu hv huv; simp only [smul_eq_mul] at h ⊢; dsimp [g]
      linarith [show a * (u * x + v * y - 1) = a * (u * x + v * y - (u + v)) by rw [huv]]⟩
  have hh₂_cvx : ConvexOn ℝ (Set.Ioo 0 2) h₂ := ⟨convex_Ioo 0 2, fun x hx y hy u v hu hv huv ↦ by
    have h := (hg_cvx 2).2 (⟨by linarith [hx.2], by linarith [hx.1]⟩ : 2 - x ∈ Set.Ioo 0 2)
      (⟨by linarith [hy.2], by linarith [hy.1]⟩ : 2 - y ∈ Set.Ioo 0 2) hu hv huv
    simp only [smul_eq_mul, h₂] at h ⊢
    rwa [show 2 - (u * x + v * y) = u * (2 - x) + v * (2 - y) by linear_combination -2 * huv]⟩
  have hg1 : g 1 = 0 := by simp [g, hφ1]
  have hh₂1 : h₂ 1 = 0 := by dsimp [h₂]; norm_num; exact hg1
  let hsp₁ (N : ℕ) (hN : 2 ≤ N) (B : ℝ) (hNB : (N : ℝ) + 2 ≤ B) :=
    riemannGrid_spec (N := N) (M := N ^ 2)
      (by linarith [show (2 : ℝ) ≤ N by exact_mod_cast hN] : 1 < B) (hg_cvx B) hg1
      (fun u hu ↦ sub_nonneg.mpr (ha u hu.1)) (by omega) (by
        have hN0 : (N : ℝ) ≠ 0 := by positivity
        rw [Nat.cast_pow, sq, mul_div_cancel_right₀ _ hN0]; linarith)
  let hsp₂ (N : ℕ) (hN : 2 ≤ N) :=
    riemannGrid_spec (N := N) (M := N - 1) one_lt_two hh₂_cvx hh₂1
      (fun u hu ↦ sub_nonneg.mpr (ha (2 - u) (by linarith [hu.2]))) (by omega : 1 ≤ N) (by
        have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        linarith [(div_lt_one hN0).mpr (by linarith : (N : ℝ) - 1 < N)])
  let G : ℕ → ℝ → ℝ := fun N t ↦ riemannGrid g N (N ^ 2) t + riemannGrid h₂ N (N - 1) (2 - t)
  have hpos_le : ∀ N : ℕ, 2 ≤ N → ∀ {u : ℝ}, 0 < u → ENNReal.ofReal (G N u) ≤ fDivShifted φ a u :=
    fun N hN u hu ↦ by
      obtain ⟨_, _, p3, p4, _⟩ := hsp₁ N hN (max ((N : ℝ) + 2) (u + 1)) (le_max_left _ _)
      obtain ⟨_, _, q3, q4, _⟩ := hsp₂ N hN; rw [fDivShifted_of_pos φ a hu]; dsimp [G]
      rcases lt_or_ge u 1 with hu1 | h1u
      · rw [p3 u hu1.le, zero_add]
        exact ENNReal.ofReal_le_ofReal ((q4 (2 - u) (by linarith) (by linarith)).trans_eq
          (by simp [h₂, g]))
      · rw [q3 (2 - u) (by linarith), add_zero]
        exact ENNReal.ofReal_le_ofReal (p4 u h1u (lt_of_lt_of_le (lt_add_one u) (le_max_right _ _)))
  have happrox_le : ∀ N : ℕ, 2 ≤ N → ∀ {t : ℝ}, 0 ≤ t →
      ENNReal.ofReal (G N t) ≤ fDivShifted φ a t := fun N hN t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos; swap; · exact hpos_le N hN ht_pos
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hcontG : Continuous fun u : ℝ ↦ ENNReal.ofReal (G N u) := ENNReal.continuous_ofReal.comp
      (by dsimp [G, riemannGrid]; fun_prop)
    exact le_of_tendsto_of_tendsto ((hcontG.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))) ((continuousOn_fDivShifted hcvx hφ1 ha 0
      le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
      (eventually_nhdsWithin_of_forall fun _ hu ↦ hpos_le N hN hu)
  have hliminf : ∀ {t : ℝ}, 0 ≤ t →
      fDivShifted φ a t ≤ liminf (fun N ↦ ENNReal.ofReal (G N t)) atTop := fun {t} ht ↦ by
    have htend₁ : ∀ u, 1 ≤ u → Tendsto (fun N ↦ ENNReal.ofReal (riemannGrid g N (N ^ 2) u))
        atTop (𝓝 (fDivShifted φ a u)) := fun u h1u ↦ by
      rw [fDivShifted_of_pos φ a (zero_lt_one.trans_le h1u)]
      refine ofReal_tendsto_of_bounds
        (c := derivWithin g (Set.Ioi u) u - derivWithin g (Set.Ioi 1) 1)
        ((eventually_ge_atTop (max 2 ⌈u⌉₊)).mono fun N hN ↦ ?_)
        ((eventually_ge_atTop (max 2 ⌈u⌉₊)).mono fun N hN ↦ ?_)
      · have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        have : (⌈u⌉₊ : ℝ) ≤ N := Nat.cast_le.mpr ((le_max_right _ _).trans hN)
        exact (hsp₁ N ((le_max_left _ _).trans hN) ((N : ℝ) + 2) le_rfl).2.2.2.2 u h1u
          (by rw [Nat.cast_pow, sq, mul_div_cancel_right₀ _ hN0.ne']; linarith [Nat.le_ceil u])
      · have : (⌈u⌉₊ : ℝ) ≤ N := Nat.cast_le.mpr ((le_max_right _ _).trans hN)
        exact (hsp₁ N ((le_max_left _ _).trans hN) ((N : ℝ) + 2) le_rfl).2.2.2.1 u h1u
          (by linarith [Nat.le_ceil u])
    have htend₂ : ∀ u, 0 < u → u < 1 → Tendsto
        (fun N ↦ ENNReal.ofReal (riemannGrid h₂ N (N - 1) (2 - u))) atTop
        (𝓝 (fDivShifted φ a u)) := fun u hu0 hu1 ↦ by
      rw [fDivShifted_of_pos φ a hu0,
        show ENNReal.ofReal (φ u - a * (u - 1)) = ENNReal.ofReal (h₂ (2 - u)) by simp [h₂, g]]
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hu0
      refine ofReal_tendsto_of_bounds
        (c := derivWithin h₂ (Set.Ioi (2 - u)) (2 - u) - derivWithin h₂ (Set.Ioi 1) 1)
        ((eventually_ge_atTop (max 2 (M + 1))).mono fun N hN ↦ ?_)
        ((eventually_ge_atTop 2).mono fun N hN ↦
          (hsp₂ N hN).2.2.2.1 (2 - u) (by linarith) (by linarith))
      have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hNM : (1 : ℝ) / N < u := lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
        (Nat.cast_le.mpr ((le_max_right _ _).trans hN))) (by exact_mod_cast hM)
      have htM : 2 - u ≤ 1 + ((N : ℝ) - 1) / N := by
        have : 1 + ((N : ℝ) - 1) / N = 2 - 1 / N := by field_simp [hN0.ne']; ring
        linarith
      exact (hsp₂ N ((le_max_left _ _).trans hN)).2.2.2.2 (2 - u) (by linarith)
        (by rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; exact htM)
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [fDivShifted_of_nonpos φ a le_rfl]; refine iSup_le fun ⟨u, hu0, hu1⟩ ↦ ?_
      rw [← fDivShifted_of_pos φ a hu0, ← (htend₂ u hu0 hu1).liminf_eq]
      refine liminf_le_liminf ((eventually_ge_atTop 2).mono fun N hN ↦ ENNReal.ofReal_le_ofReal ?_)
      have h1 := (hsp₁ N hN ((N : ℝ) + 2) le_rfl).2.1 0
      have hmono : riemannGrid h₂ N (N - 1) (2 - u) ≤ riemannGrid h₂ N (N - 1) 2 :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (max_le_max_left 0 (by linarith))
          ((hsp₂ N hN).1 k (by have := Finset.mem_range.mp hk; omega))
      dsimp [G]; rw [sub_zero]; linarith
    · rcases lt_or_ge t 1 with ht1 | h1t
      · rw [← (htend₂ t ht_pos ht1).liminf_eq]
        exact liminf_le_liminf ((eventually_ge_atTop 2).mono fun N hN ↦ ENNReal.ofReal_le_ofReal (by
          have := (hsp₁ N hN ((N : ℝ) + 2) le_rfl).2.1 t; dsimp [G]; linarith))
      · rw [← (htend₁ t h1t).liminf_eq]
        exact liminf_le_liminf ((eventually_ge_atTop 2).mono fun N hN ↦ ENNReal.ofReal_le_ofReal (by
          have := (hsp₂ N hN).2.1 (2 - t); dsimp [G]; linarith))
  have hN_bound : ∀ N : ℕ, 2 ≤ N →
      ∫⁻ y, ENNReal.ofReal (G N (((κ ∘ₘ ν).rnDeriv (κ ∘ₘ μ) y).toReal)) ∂(κ ∘ₘ μ) ≤
        ENNReal.ofReal (dobrushinCoeff κ) * fDiv φ ν μ := fun N hN ↦ by
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    let γ₁ : ℕ → ℝ := fun k ↦ 1 + (k : ℝ) / N; let γ₂ : ℕ → ℝ := fun k ↦ 1 - (k : ℝ) / N
    have hG_eq : ∀ t, G N t = ∑ k ∈ Finset.range (N ^ 2 + 1), riemannCoef g N k * max 0 (t - γ₁ k) +
        ∑ k ∈ Finset.range N, riemannCoef h₂ N k * max 0 (γ₂ k - t) := fun t ↦ by
      dsimp [G, riemannGrid]; rw [show (N - 1) + 1 = N by omega]
      congr 2; ext k; rw [show (2 - t) - (1 + (k : ℝ) / N) = (1 - (k : ℝ) / N) - t by ring]
    have hc₁ : ∀ k ∈ Finset.range (N ^ 2 + 1), 0 ≤ riemannCoef g N k := fun k hk ↦
      (hsp₁ N hN ((N : ℝ) + 2) le_rfl).1 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hc₂ : ∀ k ∈ Finset.range N, 0 ≤ riemannCoef h₂ N k := fun k hk ↦
      (hsp₂ N hN).1 k (by have := Finset.mem_range.mp hk; omega)
    have hγ₁ : ∀ k ∈ Finset.range (N ^ 2 + 1), 1 ≤ γ₁ k :=
      fun k _ ↦ by dsimp [γ₁]; linarith [show (0 : ℝ) ≤ (k : ℝ) / N by positivity]
    have hγ₂ : ∀ k ∈ Finset.range N, 0 ≤ γ₂ k ∧ γ₂ k ≤ 1 := fun k hk ↦
      ⟨sub_nonneg.mpr ((div_le_one hN0).mpr (by exact_mod_cast (Finset.mem_range.mp hk).le)),
       by dsimp [γ₂]; linarith [show (0 : ℝ) ≤ (k : ℝ) / N by positivity]⟩
    simp_rw [hG_eq]; rw [hockeyStick_sum_eval hc₁ hγ₁ hc₂ hγ₂ (hνμ.comp_right κ)]
    calc ∑ k ∈ Finset.range (N ^ 2 + 1),
            ENNReal.ofReal (riemannCoef g N k) *
              genHockeyStickDiv (γ₁ k) 1 (κ ∘ₘ ν) (κ ∘ₘ μ) +
          ∑ k ∈ Finset.range N,
            ENNReal.ofReal (riemannCoef h₂ N k) *
              genHockeyStickDiv (γ₂ k) 1 (κ ∘ₘ ν) (κ ∘ₘ μ)
        ≤ ∑ k ∈ Finset.range (N ^ 2 + 1), ENNReal.ofReal (riemannCoef g N k) *
            (ENNReal.ofReal (dobrushinCoeff κ) * genHockeyStickDiv (γ₁ k) 1 ν μ) +
          ∑ k ∈ Finset.range N, ENNReal.ofReal (riemannCoef h₂ N k) *
            (ENNReal.ofReal (dobrushinCoeff κ) * genHockeyStickDiv (γ₂ k) 1 ν μ) :=
          add_le_add (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
              (genHockeyStickDiv_one_comp_right_le_dobrushinCoeff
                (zero_le_one.trans (hγ₁ k hk)) hνμ κ)
              bot_le)
            (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
              (genHockeyStickDiv_one_comp_right_le_dobrushinCoeff (hγ₂ k hk).1 hνμ κ) bot_le)
      _ = ENNReal.ofReal (dobrushinCoeff κ) *
            ∫⁻ z, ENNReal.ofReal (G N ((ν.rnDeriv μ z).toReal)) ∂μ := by
          simp_rw [mul_left_comm, ← Finset.mul_sum, ← mul_add]
          rw [← hockeyStick_sum_eval hc₁ hγ₁ hc₂ hγ₂ hνμ]; simp_rw [← hG_eq]
      _ ≤ ENNReal.ofReal (dobrushinCoeff κ) * fDiv φ ν μ := by
          gcongr; rw [fDiv_eq_lintegral_of_subgrad hcvx hφ1 ha hνμ]
          exact lintegral_mono fun _ ↦ happrox_le N hN ENNReal.toReal_nonneg
  have hm : ∀ N : ℕ, AEMeasurable (fun y ↦ ENNReal.ofReal
      (G N ((κ ∘ₘ ν).rnDeriv (κ ∘ₘ μ) y).toReal)) (κ ∘ₘ μ) := fun N ↦
    (ENNReal.measurable_ofReal.comp ((show Continuous (G N) by
      dsimp [G, riemannGrid]; fun_prop).measurable.comp
        ((κ ∘ₘ ν).measurable_rnDeriv (κ ∘ₘ μ)).ennreal_toReal)).aemeasurable
  calc fDiv φ (κ ∘ₘ ν) (κ ∘ₘ μ)
      = ∫⁻ y, fDivShifted φ a ((κ ∘ₘ ν).rnDeriv (κ ∘ₘ μ) y).toReal ∂(κ ∘ₘ μ) :=
        fDiv_eq_lintegral_of_subgrad hcvx hφ1 ha (hνμ.comp_right κ)
    _ ≤ ∫⁻ y, liminf (fun N ↦ ENNReal.ofReal (G N ((κ ∘ₘ ν).rnDeriv (κ ∘ₘ μ) y).toReal)) atTop
          ∂(κ ∘ₘ μ) := lintegral_mono fun _ ↦ hliminf ENNReal.toReal_nonneg
    _ ≤ liminf (fun N ↦ ∫⁻ y, ENNReal.ofReal
          (G N ((κ ∘ₘ ν).rnDeriv (κ ∘ₘ μ) y).toReal) ∂(κ ∘ₘ μ)) atTop := lintegral_liminf_le' hm
    _ ≤ ENNReal.ofReal (dobrushinCoeff κ) * fDiv φ ν μ := Filter.liminf_le_of_frequently_le'
          ((eventually_ge_atTop 2).frequently.mono fun N hN ↦ hN_bound N hN)

/-- **Universal Dobrushin bound on `fDivSDPI`**: for every convex generator `φ : ℝ → ℝ` on
`(0, ∞)` with `φ 1 = 0` and every Markov kernel `κ`,
`fDivSDPI φ κ ≤ ENNReal.ofReal (dobrushinCoeff κ)`. -/
theorem fDivSDPI_le_dobrushinCoeff {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ioi 0) φ) (hφ1 : φ 1 = 0)
    (κ : Kernel α β) [IsMarkovKernel κ] :
    fDivSDPI φ κ ≤ ENNReal.ofReal (dobrushinCoeff κ) :=
  iSup₂_le fun μ _ ↦ iSup₂_le fun ν _ ↦ iSup₂_le fun _ _ ↦ ENNReal.div_le_of_le_mul'
    (by rw [mul_comm]; exact fDiv_comp_right_le_dobrushinCoeff hcvx hφ1 ν μ κ)

end SDPIDobrushin

end InformationTheory
