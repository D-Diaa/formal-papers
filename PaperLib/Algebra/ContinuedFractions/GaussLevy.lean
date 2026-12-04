module

public import PaperLib.Algebra.GeneralisedGaussKuzmin.PsiMixing
public import PaperLib.Dynamics.Circle.ConvergentError

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Algebra.ContinuedFractions.BorelBernstein

/-!
# The Real Khinchin–Lévy Theorem for Regular Continued Fractions

This module proves Lévy's 1936 pointwise almost-everywhere strengthening of Khinchin's growth law
for the denominators of regular continued-fraction convergents in `[0, 1)`:

1. **Lévy's constant (`GenContFract.levyConstant`)**: defines
   $\pi^2 / (12 \log 2)$ and identifies it with the Gauss–measure logarithmic moment
   $\int (-\log x)\,d\mu_{\mathrm{G}}(x)$ from `GenContFract.integral_neg_log_gaussMeasure`,
   establishing strict positivity and $1 < \exp(\pi^2 / (12 \log 2))$.
2. **Almost-everywhere logarithmic and root growth (`GenContFract.ae_tendsto_div_log_convDen`,
   `GenContFract.ae_tendsto_rpow_inv_convDen`, `GenContFract.ae_tendsto_rpow_inv_den_convergent`)**:
   combines Birkhoff's pointwise ergodic theorem (`Ergodic.ae_tendsto_birkhoffAverage_integral`)
   for `GenContFract.ergodic_gaussMap` with the uniform $\log 2$ orbit-denominator discrepancy
   bound `GenContFract.abs_log_convDen_sub_sum_neg_log_le` and mutual absolute continuity
   `volume.restrict (Icc 0 1) ≪ gaussMeasure` to conclude that for Lebesgue-almost every
   $x \in [0, 1)$,
   $$\lim_{n \to \infty} \frac{\log q_n(x)}{n} = \frac{\pi^2}{12 \log 2},
     \qquad
     \lim_{n \to \infty} q_n(x)^{1/n} = \exp\!\left(\frac{\pi^2}{12 \log 2}\right).$$
3. **Non-vacuity and sharpness witnesses**: exhibits the existence of an irrational
   $x \in [0, 1)$ achieving Lévy's limit and proves failure of the limit at the rational points
   $0$ and $1 / 2$ in $[0, 1)$.

## Main declarations

- `GenContFract.levyConstant`, `GenContFract.levyConstant_def`,
  `GenContFract.levyConstant_eq_integral`, `GenContFract.levyConstant_pos`,
  `GenContFract.one_lt_exp_levyConstant`.
- `GenContFract.ae_tendsto_birkhoffAverage_neg_log_gaussMeasure`,
  `GenContFract.ae_tendsto_div_log_convDen_gaussMeasure`,
  `GenContFract.ae_tendsto_div_log_convDen`, `GenContFract.ae_tendsto_rpow_inv_convDen`,
  `GenContFract.ae_tendsto_rpow_inv_den_convergent`,
  `GenContFract.ae_tendsto_rpow_inv_cfDenSeq`.
- `GenContFract.exists_irrational_mem_Ico_tendsto_div_log_convDen`,
  `GenContFract.not_tendsto_rpow_inv_convDen_zero`,
  `GenContFract.not_tendsto_rpow_inv_convDen_one_half`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace GenContFract

/-! ### 1. Lévy's Constant -/

section LevyConstant

/-- Lévy's constant $\frac{\pi^2}{12 \log 2}$ governing the almost-everywhere exponential growth
rate of regular continued-fraction convergent denominators. -/
noncomputable def levyConstant : ℝ :=
  Real.pi ^ 2 / (12 * Real.log 2)

/-- Definitional unfolding of `GenContFract.levyConstant`. -/
theorem levyConstant_def : levyConstant = Real.pi ^ 2 / (12 * Real.log 2) :=
  rfl

/-- Identification of `GenContFract.levyConstant` with the Gauss-measure integral
`∫ x, (-Real.log x) ∂gaussMeasure`. -/
theorem levyConstant_eq_integral :
    levyConstant = ∫ x : ℝ, (-Real.log x) ∂gaussMeasure :=
  integral_neg_log_gaussMeasure.symm

/-- Strict positivity `0 < levyConstant`. -/
theorem levyConstant_pos : 0 < levyConstant := by
  rw [levyConstant_def]
  exact div_pos (sq_pos_of_pos Real.pi_pos) (mul_pos (by norm_num) (Real.log_pos (by norm_num)))

/-- Strict inequality `1 < Real.exp levyConstant`. -/
theorem one_lt_exp_levyConstant : 1 < Real.exp levyConstant :=
  Real.one_lt_exp_iff.mpr levyConstant_pos

end LevyConstant

/-! ### 2. Pointwise Almost-Everywhere Khinchin–Lévy Theorem -/

section KhinchinLevyTheorem

private lemma ae_mem_Ico_and_irrational_gaussMeasure :
    ∀ᵐ x ∂gaussMeasure, x ∈ Ico (0 : ℝ) 1 ∧ Irrational x := by
  have hIcc : ∀ᵐ x ∂gaussMeasure, x ∈ Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    exact gaussMeasure_compl_Icc
  have hne1 : ∀ᵐ x ∂gaussMeasure, x ≠ (1 : ℝ) := by
    rw [ae_iff]
    convert gaussMeasure_singleton (1 : ℝ) using 2
    ext x; simp
  have hrat0 : gaussMeasure (Set.range (Rat.cast : ℚ → ℝ)) = 0 := by
    apply gaussMeasure_absolutelyContinuous_volume_restrict_Icc
    rw [Measure.restrict_apply' measurableSet_Icc]
    exact measure_mono_null inter_subset_left ((countable_range _).measure_zero volume)
  have hirr : ∀ᵐ x ∂gaussMeasure, Irrational x := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hrat0
    simpa [Irrational] using hx
  filter_upwards [hIcc, hne1, hirr] with x hxIcc hx1 hxirr
  exact ⟨⟨hxIcc.1, lt_of_le_of_ne hxIcc.2 hx1⟩, hxirr⟩

/-- Pointwise `gaussMeasure`-almost-everywhere Birkhoff ergodic convergence for `-Real.log` under
the classical Gauss map `gaussMap`. -/
theorem ae_tendsto_birkhoffAverage_neg_log_gaussMeasure :
    ∀ᵐ x ∂gaussMeasure,
      Tendsto (fun n : ℕ ↦
        birkhoffAverage ℝ (gaussMap : ℝ → ℝ) (fun t : ℝ ↦ -Real.log t) n x)
        atTop (𝓝 levyConstant) := by
  rw [levyConstant_eq_integral]
  exact ergodic_gaussMap.ae_tendsto_birkhoffAverage_integral integrable_neg_log_gaussMeasure

/-- Pointwise `gaussMeasure`-almost-everywhere convergence of
`Real.log (Dynamics.convDen x n) / n` to `levyConstant`. -/
theorem ae_tendsto_div_log_convDen_gaussMeasure :
    ∀ᵐ x ∂gaussMeasure,
      Tendsto (fun n : ℕ ↦ Real.log (Dynamics.convDen x n : ℝ) / (n : ℝ))
        atTop (𝓝 levyConstant) := by
  filter_upwards [ae_tendsto_birkhoffAverage_neg_log_gaussMeasure,
    ae_mem_Ico_and_irrational_gaussMeasure] with x hbirk ⟨hxIco, hxirr⟩
  have hdiff : Tendsto (fun n : ℕ ↦
      Real.log (Dynamics.convDen x n : ℝ) / (n : ℝ) -
        birkhoffAverage ℝ (gaussMap : ℝ → ℝ) (fun t : ℝ ↦ -Real.log t) n x)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ ↦ Real.log 2 / (n : ℝ)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hdisc := abs_log_convDen_sub_sum_neg_log_le hxIco hxirr n
      have hsub : Real.log (Dynamics.convDen x n : ℝ) / (n : ℝ) -
          birkhoffAverage ℝ (gaussMap : ℝ → ℝ) (fun t : ℝ ↦ -Real.log t) n x =
          (Real.log (Dynamics.convDen x n : ℝ) -
            ∑ j ∈ Finset.range n, (-Real.log ((gaussMap : ℝ → ℝ)^[j] x))) / (n : ℝ) := by
        rw [birkhoffAverage, birkhoffSum, smul_eq_mul, inv_mul_eq_div, sub_div]
      rw [Real.norm_eq_abs, hsub, abs_div, abs_of_pos hn_pos]
      exact div_le_div_of_nonneg_right hdisc hn_pos.le
    · simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := Real.log 2)).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  simpa using hdiff.add hbirk

/-- **Khinchin–Lévy Theorem (logarithmic form)**: for Lebesgue-almost every $x \in [0, 1)$,
`Real.log (Dynamics.convDen x n) / n → levyConstant`. -/
theorem ae_tendsto_div_log_convDen :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1),
      Tendsto (fun n : ℕ ↦ Real.log (Dynamics.convDen x n : ℝ) / (n : ℝ))
        atTop (𝓝 levyConstant) := by
  have hac_sub : volume.restrict (Ico (0 : ℝ) 1) ≪ volume.restrict (Icc (0 : ℝ) 1) :=
    Measure.AbsolutelyContinuous.mk fun s _ hs ↦
      le_antisymm ((Measure.restrict_mono Ico_subset_Icc_self le_rfl s).trans_eq hs) zero_le
  have hac : volume.restrict (Ico (0 : ℝ) 1) ≪ gaussMeasure :=
    hac_sub.trans volume_restrict_Icc_absolutelyContinuous_gaussMeasure
  exact hac.ae_le ae_tendsto_div_log_convDen_gaussMeasure

private lemma ae_mem_Ico_and_irrational_volume :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), x ∈ Ico (0 : ℝ) 1 ∧ Irrational x := by
  have hIco : ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), x ∈ Ico (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ico
  have hirr : ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1), Irrational x := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) ((countable_range (Rat.cast : ℚ → ℝ)).measure_zero
      (volume.restrict (Ico (0 : ℝ) 1)))
    simpa [Irrational] using hx
  exact hIco.and hirr

/-- **Khinchin–Lévy Theorem (exponential root form for `Dynamics.convDen`)**: for Lebesgue-almost
every $x \in [0, 1)$, `(Dynamics.convDen x n : ℝ) ^ ((n : ℝ)⁻¹) → Real.exp levyConstant`. -/
theorem ae_tendsto_rpow_inv_convDen :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1),
      Tendsto (fun n : ℕ ↦ (Dynamics.convDen x n : ℝ) ^ ((n : ℝ)⁻¹))
        atTop (𝓝 (Real.exp levyConstant)) := by
  filter_upwards [ae_tendsto_div_log_convDen, ae_mem_Ico_and_irrational_volume] with x hlim
    ⟨_, hxirr⟩
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (Real.log (Dynamics.convDen x n : ℝ) / (n : ℝ)))
      atTop (𝓝 (Real.exp levyConstant)) :=
    (Real.continuous_exp.tendsto levyConstant).comp hlim
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n _
  have hq_pos : (0 : ℝ) < Dynamics.convDen x n := by
    exact_mod_cast Dynamics.one_le_convDen hxirr n
  rw [Real.rpow_def_of_pos hq_pos, div_eq_mul_inv]

/-- **Khinchin–Lévy Theorem (exponential root form for `Real.convergent`)**: for Lebesgue-almost
every $x \in [0, 1)$, `((x.convergent n).den : ℝ) ^ ((n : ℝ)⁻¹) → Real.exp levyConstant`. -/
theorem ae_tendsto_rpow_inv_den_convergent :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1),
      Tendsto (fun n : ℕ ↦ ((x.convergent n).den : ℝ) ^ ((n : ℝ)⁻¹))
        atTop (𝓝 (Real.exp levyConstant)) := by
  filter_upwards [ae_tendsto_rpow_inv_convDen, ae_mem_Ico_and_irrational_volume] with x hlim
    ⟨_, hxirr⟩
  refine hlim.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [Dynamics.den_convergent_eq_convDen hxirr n]

/-- **Khinchin–Lévy Theorem (exponential root form for `cfDenSeq (cfDigit x)`)**: for
Lebesgue-almost every $x \in [0, 1)$,
`(cfDenSeq (cfDigit x) n : ℝ) ^ ((n : ℝ)⁻¹) → Real.exp levyConstant`. -/
theorem ae_tendsto_rpow_inv_cfDenSeq :
    ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1),
      Tendsto (fun n : ℕ ↦ (cfDenSeq (cfDigit x) n : ℝ) ^ ((n : ℝ)⁻¹))
        atTop (𝓝 (Real.exp levyConstant)) := by
  filter_upwards [ae_tendsto_rpow_inv_convDen, ae_mem_Ico_and_irrational_volume] with x hlim
    ⟨hxIco, _⟩
  refine hlim.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [cfDenSeq_cfDigit_eq_convDen hxIco n]

end KhinchinLevyTheorem

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness: there exists an irrational number $x \in [0, 1)$ satisfying Lévy's
logarithmic denominator growth limit `Real.log (Dynamics.convDen x n) / n → levyConstant`. -/
theorem exists_irrational_mem_Ico_tendsto_div_log_convDen :
    ∃ x ∈ Ico (0 : ℝ) 1, Irrational x ∧
      Tendsto (fun n : ℕ ↦ Real.log (Dynamics.convDen x n : ℝ) / (n : ℝ))
        atTop (𝓝 levyConstant) := by
  have hae : ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1),
      x ∈ Ico (0 : ℝ) 1 ∧ Irrational x ∧
        Tendsto (fun n : ℕ ↦ Real.log (Dynamics.convDen x n : ℝ) / (n : ℝ))
          atTop (𝓝 levyConstant) := by
    filter_upwards [ae_mem_Ico_and_irrational_volume, ae_tendsto_div_log_convDen] with x h1 h2
    exact ⟨h1.1, h1.2, h2⟩
  have hne0 : (volume.restrict (Ico (0 : ℝ) 1) : Measure ℝ) ≠ 0 := by
    intro h0
    have hv := congrFun (congrArg (fun μ : Measure ℝ ↦ (μ : Set ℝ → ℝ≥0∞)) h0) (Ico (0 : ℝ) 1)
    simp only [Measure.restrict_apply_self, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
      FunLike.coe_zero, Pi.zero_apply] at hv
    exact one_ne_zero hv
  have : NeZero (volume.restrict (Ico (0 : ℝ) 1)) := ⟨hne0⟩
  exact hae.exists

private lemma convDen_zero_two_mul (k : ℕ) : Dynamics.convDen (0 : ℝ) (2 * k) = 1 := by
  have hzero : ∀ j : ℕ, Dynamics.cfPartQuotNat (0 : ℝ) (j + 1) = 0 := fun j ↦ by
    rw [Dynamics.cfPartQuotNat_succ, Int.fract_zero]
    have hgm : ∀ m : ℕ, (gaussMap : ℝ → ℝ)^[m] 0 = 0 := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, gaussMap_zero]
    rw [hgm j, gaussDigit_zero]
    rfl
  induction k with
  | zero => exact Dynamics.convDen_zero 0
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, Dynamics.convDen_add_two, hzero (2 * k + 1),
      zero_mul, zero_add, ih]

/-- Sharpness of the almost-everywhere quantifier in `ae_tendsto_rpow_inv_convDen`: at
$0 \in [0, 1)$, `(Dynamics.convDen 0 n : ℝ) ^ ((n : ℝ)⁻¹)` does not converge to
`Real.exp levyConstant`. -/
theorem not_tendsto_rpow_inv_convDen_zero :
    ¬ Tendsto (fun n : ℕ ↦ (Dynamics.convDen (0 : ℝ) n : ℝ) ^ ((n : ℝ)⁻¹))
        atTop (𝓝 (Real.exp levyConstant)) := by
  intro ht
  have heven : Tendsto (fun k : ℕ ↦
      (Dynamics.convDen (0 : ℝ) (2 * k) : ℝ) ^ (((2 * k : ℕ) : ℝ)⁻¹))
      atTop (𝓝 (Real.exp levyConstant)) :=
    ht.comp (tendsto_atTop_mono (fun k ↦ by change k ≤ 2 * k; omega) tendsto_id)
  have hconst : (fun k : ℕ ↦ (Dynamics.convDen (0 : ℝ) (2 * k) : ℝ) ^ (((2 * k : ℕ) : ℝ)⁻¹)) =
      fun _ ↦ 1 := by
    ext k
    rw [convDen_zero_two_mul k, Nat.cast_one, Real.one_rpow]
  rw [hconst] at heven
  exact one_lt_exp_levyConstant.ne (tendsto_nhds_unique tendsto_const_nhds heven)

private lemma convDen_one_half_two_mul (k : ℕ) :
    Dynamics.convDen (1 / 2 : ℝ) (2 * k) = 1 ∨ Dynamics.convDen (1 / 2 : ℝ) (2 * k) = 2 := by
  have hgm1 : (gaussMap : ℝ → ℝ) (1 / 2) = 0 := by
    rw [gaussMap_eq_fract_inv]
    norm_num
  have hgm_ge : ∀ m : ℕ, 1 ≤ m → (gaussMap : ℝ → ℝ)^[m] (1 / 2) = 0 := fun m hm ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    induction j with
    | zero => simpa using hgm1
    | succ j ih =>
      rw [show j + 1 + 1 = (j + 1) + 1 by omega, Function.iterate_succ_apply', ih (by omega),
        gaussMap_zero]
  have hpq : ∀ j : ℕ, 1 ≤ j → Dynamics.cfPartQuotNat (1 / 2 : ℝ) (j + 1) = 0 := fun j hj ↦ by
    rw [Dynamics.cfPartQuotNat_succ, Int.fract_eq_self.mpr (by constructor <;> norm_num),
      hgm_ge j hj, gaussDigit_zero]
    rfl
  have h1 : Dynamics.convDen (1 / 2 : ℝ) 1 = 2 := by
    rw [Dynamics.convDen_one, Dynamics.cfPartQuotNat_succ,
      Int.fract_eq_self.mpr (by constructor <;> norm_num), Function.iterate_zero_apply,
      gaussDigit_eq_floor_inv]
    norm_num
  have hstep : ∀ m : ℕ, Dynamics.convDen (1 / 2 : ℝ) (m + 2) = Dynamics.convDen (1 / 2 : ℝ) m :=
    fun m ↦ by
      rw [Dynamics.convDen_add_two, hpq (m + 1) (by omega), zero_mul, zero_add]
  have hall : ∀ m : ℕ, Dynamics.convDen (1 / 2 : ℝ) m = 1 ∨
      Dynamics.convDen (1 / 2 : ℝ) m = 2 := fun m ↦ by
    induction m using Nat.strong_induction_on with | ind m ih =>
      rcases m with _ | _ | r
      · exact Or.inl (Dynamics.convDen_zero _)
      · exact Or.inr h1
      · rw [hstep r]; exact ih r (by omega)
  exact hall (2 * k)

/-- Nonzero rational sharpness witness: at $1 / 2 \in [0, 1)$,
`(Dynamics.convDen (1 / 2) n : ℝ) ^ ((n : ℝ)⁻¹)` does not converge to
`Real.exp levyConstant`. -/
theorem not_tendsto_rpow_inv_convDen_one_half :
    ¬ Tendsto (fun n : ℕ ↦ (Dynamics.convDen (1 / 2 : ℝ) n : ℝ) ^ ((n : ℝ)⁻¹))
        atTop (𝓝 (Real.exp levyConstant)) := by
  intro ht
  have heven : Tendsto (fun k : ℕ ↦
      (Dynamics.convDen (1 / 2 : ℝ) (2 * k) : ℝ) ^ (((2 * k : ℕ) : ℝ)⁻¹))
      atTop (𝓝 (Real.exp levyConstant)) :=
    ht.comp (tendsto_atTop_mono (fun k ↦ by change k ≤ 2 * k; omega) tendsto_id)
  have hlim1 : Tendsto (fun k : ℕ ↦
      (Dynamics.convDen (1 / 2 : ℝ) (2 * k) : ℝ) ^ (((2 * k : ℕ) : ℝ)⁻¹))
      atTop (𝓝 1) := by
    have hhi : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (((2 * k : ℕ) : ℝ)⁻¹)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun k : ℕ ↦ (((2 * k : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_mono (fun k ↦ by change k ≤ 2 * k; omega) tendsto_id))
      have h2 : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ x) (𝓝 0) (𝓝 1) := by
        simpa using (Real.continuousAt_const_rpow (a := (2 : ℝ)) (b := (0 : ℝ))
          (by norm_num)).tendsto
      exact h2.comp hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi (fun k ↦ ?_)
      (fun k ↦ ?_)
    · rcases convDen_one_half_two_mul k with h | h
      · rw [h, Nat.cast_one, Real.one_rpow]
      · rw [h, Nat.cast_ofNat]; exact Real.one_le_rpow (by norm_num) (by positivity)
    · rcases convDen_one_half_two_mul k with h | h
      · rw [h, Nat.cast_one, Real.one_rpow]
        exact Real.one_le_rpow (by norm_num) (by positivity)
      · rw [h, Nat.cast_ofNat]
  exact one_lt_exp_levyConstant.ne (tendsto_nhds_unique hlim1 heven)

end Witnesses

end GenContFract
