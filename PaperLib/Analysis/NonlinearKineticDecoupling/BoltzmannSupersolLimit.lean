module

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannDissipLimit

import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannLossHelpers
import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannSubsolWeak

/-!
# Exponential Integrating-Factor Weights and Good-Set Supersolution Limit

Establishes the exponential integrating-factor weights along free-streaming characteristics,
local integrability of the unregularized collision loss frequency, and the localized good-set
weak $L^1$ DiPerna–Lions (1989) supersolution inequality for any weak $L^1$ Boltzmann limit
`W : WeakBoltzmannLimit B f₀`. These ingredients feed into `weakBoltzmannLimit_ae_supersol` in
`BoltzmannSupersol`.

## Main declarations

- **Subsequence extraction**: `MeasureTheory.exists_subseq_ae_tendsto_of_L1`.
- **Characteristic exponential factor**: `MeasureTheory.charExpFactor`,
  `MeasureTheory.charExpFactor_apply`, `MeasureTheory.charExpFactor_self`,
  `MeasureTheory.charExpFactor_pos`, `MeasureTheory.charExpFactor_le_one`,
  `MeasureTheory.measurable_charExpFactor`.
- **Time-integrated exponential test weight**: `MeasureTheory.charExpTestWeight`,
  `MeasureTheory.charExpTestWeight_apply`, `MeasureTheory.charExpTestWeight_of_nonpos`,
  `MeasureTheory.charExpTestWeight_of_gt`, `MeasureTheory.charExpTestWeight_bounds`,
  `MeasureTheory.measurable_charExpTestWeight`,
  `MeasureTheory.lintegral_gain_mul_charExpTestWeight_eq`.
- **Loss-frequency integrability & good-set supersolution bound**:
  `MeasureTheory.weakBoltzmannLimit_lossFreq_locallyIntegrableOn`,
  `MeasureTheory.supersol_goodSet_le`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Section 1: Elementary Exponential, Running-Infimum, and Tonelli Helpers -/

section SupersolHelpers

private lemma exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  suffices h : ∀ x y : ℝ, 0 ≤ x → x ≤ y → |Real.exp (-x) - Real.exp (-y)| ≤ |x - y| by
    rcases le_total a b with hle | hle
    · exact h a b ha hle
    · rw [abs_sub_comm (Real.exp (-a)), abs_sub_comm a]; exact h b a hb hle
  intro x y hx hxy
  have hle : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (neg_le_neg hxy)
  rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
  have hfac : Real.exp (-x) - Real.exp (-y) = Real.exp (-x) * (1 - Real.exp (-(y - x))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have h1 : 1 - Real.exp (-(y - x)) ≤ y - x := by
    have h2 := Real.add_one_le_exp (-(y - x)); linarith
  have h2 : 0 ≤ 1 - Real.exp (-(y - x)) := by
    have := Real.exp_le_one_iff.mpr (by linarith : -(y - x) ≤ 0); linarith
  have h3 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [hfac]
  exact (mul_le_mul_of_nonneg_right h3 h2).trans (by linarith)

private noncomputable def runningInf {α : Type*} (w : ℕ → α → ℝ) (j : ℕ) (x : α) : ℝ :=
  (⨅ i : ℕ, ENNReal.ofReal (w (j + i) x)).toReal

private lemma runningInf_props {α : Type*} [MeasurableSpace α] {w : ℕ → α → ℝ} {M : ℝ}
    (hw_meas : ∀ n, Measurable (w n))
    (hw_nn : ∀ n x, 0 ≤ w n x) (hw_le : ∀ n x, w n x ≤ M) :
    (∀ j, Measurable (runningInf w j)) ∧
    (∀ j x, 0 ≤ runningInf w j x ∧ runningInf w j x ≤ M) ∧
    (∀ j n x, j ≤ n → runningInf w j x ≤ w n x) ∧
    (∀ x L, 0 ≤ L → Tendsto (fun n ↦ w n x) atTop (𝓝 L) →
      Tendsto (fun j ↦ runningInf w j x) atTop (𝓝 L)) := by
  have hfin : ∀ j x, (⨅ i : ℕ, ENNReal.ofReal (w (j + i) x)) ≠ ⊤ := fun j x ↦
    ((iInf_le (fun i : ℕ ↦ ENNReal.ofReal (w (j + i) x)) 0).trans_lt ENNReal.ofReal_lt_top).ne
  have hle_n : ∀ j n x, j ≤ n → runningInf w j x ≤ w n x := fun j n x hjn ↦ by
    have h0 : (⨅ i : ℕ, ENNReal.ofReal (w (j + i) x)) ≤ ENNReal.ofReal (w n x) := by
      have hrew : j + (n - j) = n := by omega
      rw [← hrew]; exact iInf_le (fun i : ℕ ↦ ENNReal.ofReal (w (j + i) x)) (n - j)
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h0
    rwa [ENNReal.toReal_ofReal (hw_nn n x)] at h1
  refine ⟨fun j ↦ ENNReal.measurable_toReal.comp
      (Measurable.iInf fun i ↦ ENNReal.continuous_ofReal.measurable.comp (hw_meas (j + i))),
    fun j x ↦ ⟨ENNReal.toReal_nonneg, (hle_n j j x le_rfl).trans (hw_le j x)⟩,
    hle_n, fun x L hL hlim ↦ ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (half_pos hε)
  refine ⟨N, fun j hj ↦ ?_⟩
  have hup : runningInf w j x < L + ε / 2 := by
    have h1 := hN j hj; rw [Real.dist_eq] at h1
    exact (hle_n j j x le_rfl).trans_lt (by linarith [(abs_lt.mp h1).2])
  have hlo : L - ε / 2 ≤ runningInf w j x := by
    have hle_i : ENNReal.ofReal (max 0 (L - ε / 2)) ≤
        ⨅ i : ℕ, ENNReal.ofReal (w (j + i) x) := le_iInf fun i ↦ ENNReal.ofReal_le_ofReal (by
      have h1 := hN (j + i) (hj.trans (Nat.le_add_right j i)); rw [Real.dist_eq] at h1
      exact max_le (hw_nn (j + i) x) (by linarith [(abs_lt.mp h1).1]))
    have h2 := ENNReal.toReal_mono (hfin j x) hle_i
    rw [ENNReal.toReal_ofReal (le_max_left _ _)] at h2
    exact (le_max_right _ _).trans h2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Extract an almost-everywhere convergent subsequence from $L^1$ convergence. -/
lemma exists_subseq_ae_tendsto_of_L1 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : ℕ → α → ℝ} {f : α → ℝ}
    (hu : ∀ n, Integrable (u n) μ) (hf : Integrable f μ)
    (hL1 : Tendsto (fun n ↦ ∫ x, |u n x - f x| ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂μ, Tendsto (fun n ↦ u (φ n) x) atTop (𝓝 (f x)) := by
  refine (tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_).exists_seq_tendsto_ae
  have heq : ∀ n, eLpNorm (u n - f) 1 μ = ENNReal.ofReal (∫ x, |u n x - f x| ∂μ) := fun n ↦ by
    rw [eLpNorm_one_eq_lintegral_eNorm ((hu n).aestronglyMeasurable.sub hf.aestronglyMeasurable),
      ofReal_integral_eq_lintegral_ofReal (f := fun x ↦ |u n x - f x|)
        ((hu n).sub hf).abs (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    exact lintegral_congr fun x ↦ by rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs]
  have hcomp : Tendsto (fun n ↦ ENNReal.ofReal (∫ x, |u n x - f x| ∂μ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL1
  exact hcomp.congr fun n ↦ (heq n).symm

/-- Exponential integrating factor $\exp(-\int_{(s, t]} L(r, y + r v, v)\,dr)$ along the
free-streaming characteristic starting at $(y, v)$. -/
noncomputable def charExpFactor {d : ℕ}
    (L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (s t : ℝ) (y v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(∫ r in Set.Ioc s t, L r (y + r • v) v))

/-- Definitional unfolding lemma for `charExpFactor`. -/
lemma charExpFactor_apply {d : ℕ}
    (L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (s t : ℝ) (y v : EuclideanSpace ℝ (Fin d)) :
    charExpFactor L s t y v = Real.exp (-(∫ r in Set.Ioc s t, L r (y + r • v) v)) := rfl

/-- Evaluating `charExpFactor` on an empty time interval $(s, s]$ gives $1$. -/
@[simp] lemma charExpFactor_self {d : ℕ}
    (L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (s : ℝ) (y v : EuclideanSpace ℝ (Fin d)) :
    charExpFactor L s s y v = 1 := by
  simp [charExpFactor]

/-- Strict positivity of `charExpFactor`. -/
lemma charExpFactor_pos {d : ℕ}
    (L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (s t : ℝ) (y v : EuclideanSpace ℝ (Fin d)) :
    0 < charExpFactor L s t y v := Real.exp_pos _

/-- Upper bound `charExpFactor ≤ 1` for nonnegative `L`. -/
lemma charExpFactor_le_one {d : ℕ}
    {L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_nn : ∀ r x v, 0 ≤ L r x v) (s t : ℝ) (y v : EuclideanSpace ℝ (Fin d)) :
    charExpFactor L s t y v ≤ 1 := by
  dsimp only [charExpFactor]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (setIntegral_nonneg measurableSet_Ioc fun r _ ↦ hL_nn r (y + r • v) v))

/-- Joint measurability of `charExpFactor`. -/
lemma measurable_charExpFactor {d : ℕ}
    {L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      L q.1 q.2.1 q.2.2)) :
    Measurable (fun q : (ℝ × ℝ) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      charExpFactor L q.1.1 q.1.2 q.2.1 q.2.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hcond : MeasurableSet {p : ((ℝ × ℝ) × (E × E)) × ℝ | p.1.1.1 < p.2 ∧ p.2 ≤ p.1.1.2} :=
    (measurableSet_lt (measurable_fst.comp (measurable_fst.comp measurable_fst))
      measurable_snd).inter
      (measurableSet_le measurable_snd
        (measurable_snd.comp (measurable_fst.comp measurable_fst)))
  have hval : Measurable (fun p : ((ℝ × ℝ) × (E × E)) × ℝ ↦
      L p.2 (p.1.2.1 + p.2 • p.1.2.2) p.1.2.2) :=
    hL.comp (by fun_prop : Continuous fun p : ((ℝ × ℝ) × (E × E)) × ℝ ↦
      (p.2, (p.1.2.1 + p.2 • p.1.2.2, p.1.2.2))).measurable
  have hint : Measurable (fun q : (ℝ × ℝ) × (E × E) ↦
      ∫ r : ℝ, if q.1.1 < r ∧ r ≤ q.1.2 then L r (q.2.1 + r • q.2.2) q.2.2 else 0) :=
    (Measurable.ite hcond hval measurable_const).stronglyMeasurable.integral_prod_right.measurable
  have heq : (fun q : (ℝ × ℝ) × (E × E) ↦
        ∫ r in Set.Ioc q.1.1 q.1.2, L r (q.2.1 + r • q.2.2) q.2.2) =
      fun q : (ℝ × ℝ) × (E × E) ↦
        ∫ r : ℝ, if q.1.1 < r ∧ r ≤ q.1.2 then L r (q.2.1 + r • q.2.2) q.2.2 else 0 :=
    funext fun q ↦ by
      rw [← integral_indicator measurableSet_Ioc]
      exact integral_congr_ae (Eventually.of_forall fun r ↦ by
        by_cases hr : q.1.1 < r ∧ r ≤ q.1.2 <;> simp [Set.mem_Ioc, hr])
  exact Real.continuous_exp.measurable.comp (heq ▸ hint).neg

private lemma abs_charExpFactor_sub_le {d : ℕ}
    {L₁ L₂ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hL₁_nn : ∀ r x v, 0 ≤ L₁ r x v) (hL₂_nn : ∀ r x v, 0 ≤ L₂ r x v)
    {T s t : ℝ} (hs : 0 ≤ s) (htT : t ≤ T)
    {y v : EuclideanSpace ℝ (Fin d)}
    (hi₁ : IntegrableOn (fun r ↦ L₁ r (y + r • v) v) (Set.Ioc 0 T) volume)
    (hi₂ : IntegrableOn (fun r ↦ L₂ r (y + r • v) v) (Set.Ioc 0 T) volume) :
    |charExpFactor L₁ s t y v - charExpFactor L₂ s t y v| ≤
      ∫ r in Set.Ioc 0 T, |L₁ r (y + r • v) v - L₂ r (y + r • v) v| := by
  have hsub : Set.Ioc s t ⊆ Set.Ioc 0 T := fun r hr ↦ ⟨lt_of_le_of_lt hs hr.1, hr.2.trans htT⟩
  have h1 : 0 ≤ ∫ r in Set.Ioc s t, L₁ r (y + r • v) v :=
    setIntegral_nonneg measurableSet_Ioc fun r _ ↦ hL₁_nn r (y + r • v) v
  have h2 : 0 ≤ ∫ r in Set.Ioc s t, L₂ r (y + r • v) v :=
    setIntegral_nonneg measurableSet_Ioc fun r _ ↦ hL₂_nn r (y + r • v) v
  have hstep := exp_neg_sub_exp_neg_le h1 h2
  rw [← integral_sub (hi₁.mono_set hsub) (hi₂.mono_set hsub)] at hstep
  exact hstep.trans (abs_integral_le_integral_abs.trans
    (setIntegral_mono_set (hi₁.sub hi₂).abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall hsub)))

/-- Time-integrated exponential weight $\Phi_L(s, x, v) =
\mathbf{1}_{(0, T]}(s) \int_s^T \mathbf{1}_S(t, x - s v, v) E_L(s, t; x - s v, v)\,dt$. -/
noncomputable def charExpTestWeight {d : ℕ}
    (L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (S : Set (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
    (s : ℝ) (x v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < s ∧ s ≤ T then
    ∫ t in Set.Ioc s T, S.indicator (fun _ ↦ (1 : ℝ)) (t, (x - s • v, v)) *
      charExpFactor L s t (x - s • v) v
  else 0

/-- Definitional unfolding lemma for `charExpTestWeight`. -/
lemma charExpTestWeight_apply {d : ℕ}
    (L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (S : Set (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
    (s : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    charExpTestWeight L T S s x v =
      if 0 < s ∧ s ≤ T then
        ∫ t in Set.Ioc s T, S.indicator (fun _ ↦ (1 : ℝ)) (t, (x - s • v, v)) *
          charExpFactor L s t (x - s • v) v
      else 0 := rfl

/-- `charExpTestWeight` vanishes for nonpositive times $s \le 0$. -/
@[simp] lemma charExpTestWeight_of_nonpos {d : ℕ}
    (L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ)
    (S : Set (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
    {s : ℝ} (x v : EuclideanSpace ℝ (Fin d)) (hs : s ≤ 0) :
    charExpTestWeight L T S s x v = 0 := by
  simp [charExpTestWeight, not_lt.mpr hs]

/-- `charExpTestWeight` vanishes for times $s > T$ beyond the horizon $T$. -/
@[simp] lemma charExpTestWeight_of_gt {d : ℕ}
    (L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) {T : ℝ}
    (S : Set (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
    {s : ℝ} (x v : EuclideanSpace ℝ (Fin d)) (hs : T < s) :
    charExpTestWeight L T S s x v = 0 := by
  simp [charExpTestWeight, not_le.mpr hs]

private lemma integrableOn_ind_mul_charExpFactor {d : ℕ}
    {L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      L q.1 q.2.1 q.2.2)) (hL_nn : ∀ r x v, 0 ≤ L r x v)
    {S : Set (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))} (hS : MeasurableSet S)
    (s T : ℝ) (y v : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun t : ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (t, (y, v)) *
      charExpFactor L s t y v) (Set.Ioc s T) volume := by
  have hfin : volume (Set.Ioc s T) ≠ ∞ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  refine (integrableOn_const (C := (1 : ℝ)) hfin).mono'
    (((measurable_const.indicator hS).comp (by fun_prop : Continuous fun t : ℝ ↦
      (t, (y, v))).measurable).mul ((measurable_charExpFactor hL_meas).comp
      (by fun_prop : Continuous fun t : ℝ ↦ ((s, t), (y, v))).measurable)).aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (charExpFactor_pos L s t y v).le)]
  exact (mul_le_mul (by by_cases hm : (t, (y, v)) ∈ S <;> simp [hm])
    (charExpFactor_le_one hL_nn s t y v) (charExpFactor_pos L s t y v).le zero_le_one).trans_eq
    (mul_one 1)

/-- Pointwise bounds $0 \le \Phi_L \le T$ for `charExpTestWeight`. -/
lemma charExpTestWeight_bounds {d : ℕ}
    {L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_nn : ∀ r x v, 0 ≤ L r x v) {T : ℝ} (hT : 0 < T)
    (S : Set (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))) (hS : MeasurableSet S)
    (hL_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      L q.1 q.2.1 q.2.2)) (s : ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ charExpTestWeight L T S s x v ∧ charExpTestWeight L T S s x v ≤ T := by
  dsimp only [charExpTestWeight]; split_ifs with hs
  · refine ⟨setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ mul_nonneg
        (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (charExpFactor_pos L _ _ _ _).le, ?_⟩
    have hint1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc s T) volume :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    calc (∫ t in Set.Ioc s T, S.indicator (fun _ ↦ (1 : ℝ)) (t, (x - s • v, v)) *
            charExpFactor L s t (x - s • v) v)
        ≤ ∫ _t in Set.Ioc s T, (1 : ℝ) :=
          integral_mono (integrableOn_ind_mul_charExpFactor hL_meas hL_nn hS s T _ v) hint1
            fun t ↦ (mul_le_mul (by by_cases h : (t, (x - s • v, v)) ∈ S <;> simp [h])
              (charExpFactor_le_one hL_nn _ _ _ _) (charExpFactor_pos L _ _ _ _).le
              zero_le_one).trans_eq (mul_one 1)
      _ = T - s := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hs.2)]
      _ ≤ T := by linarith [hs.1]
  · exact ⟨le_rfl, hT.le⟩

/-- Joint measurability of `charExpTestWeight`. -/
lemma measurable_charExpTestWeight {d : ℕ}
    {L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hL_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      L q.1 q.2.1 q.2.2))
    (T : ℝ) {S : Set (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))}
    (hS : MeasurableSet S) :
    Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      charExpTestWeight L T S q.1 q.2.1 q.2.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hint : Measurable (fun q : ℝ × (E × E) ↦ ∫ t : ℝ, if q.1 < t ∧ t ≤ T then
      S.indicator (fun _ ↦ (1 : ℝ)) (t, (q.2.1 - q.1 • q.2.2, q.2.2)) *
        charExpFactor L q.1 t (q.2.1 - q.1 • q.2.2) q.2.2 else 0) :=
    (Measurable.ite ((measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
      (((measurable_const.indicator hS).comp (by fun_prop : Continuous fun p : (ℝ × (E × E)) × ℝ ↦
          (p.2, (p.1.2.1 - p.1.1 • p.1.2.2, p.1.2.2))).measurable).mul
        ((measurable_charExpFactor hL_meas).comp (by fun_prop :
          Continuous fun p : (ℝ × (E × E)) × ℝ ↦
            ((p.1.1, p.2), (p.1.2.1 - p.1.1 • p.1.2.2, p.1.2.2))).measurable))
      measurable_const).stronglyMeasurable.integral_prod_right.measurable
  have heq : (fun q : ℝ × (E × E) ↦ ∫ t in Set.Ioc q.1 T,
      S.indicator (fun _ ↦ (1 : ℝ)) (t, (q.2.1 - q.1 • q.2.2, q.2.2)) *
        charExpFactor L q.1 t (q.2.1 - q.1 • q.2.2) q.2.2) =
      fun q : ℝ × (E × E) ↦ ∫ t : ℝ, if q.1 < t ∧ t ≤ T then
        S.indicator (fun _ ↦ (1 : ℝ)) (t, (q.2.1 - q.1 • q.2.2, q.2.2)) *
          charExpFactor L q.1 t (q.2.1 - q.1 • q.2.2) q.2.2 else 0 := funext fun q ↦ by
    rw [← integral_indicator measurableSet_Ioc]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by
      by_cases ht : q.1 < t ∧ t ≤ T <;> simp [Set.mem_Ioc, ht])
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_le measurable_fst measurable_const)) (heq ▸ hint) measurable_const

private lemma abs_charExpTestWeight_sub_le {d : ℕ}
    {L₁ L₂ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hL₁_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      L₁ q.1 q.2.1 q.2.2))
    (hL₂_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      L₂ q.1 q.2.1 q.2.2))
    (hL₁_nn : ∀ r x v, 0 ≤ L₁ r x v) (hL₂_nn : ∀ r x v, 0 ≤ L₂ r x v)
    {T : ℝ} (hT : 0 < T)
    {S : Set (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))}
    (hS : MeasurableSet S) {s : ℝ} {x v : EuclideanSpace ℝ (Fin d)}
    (hi₁ : IntegrableOn (fun r ↦ L₁ r ((x - s • v) + r • v) v) (Set.Ioc 0 T) volume)
    (hi₂ : IntegrableOn (fun r ↦ L₂ r ((x - s • v) + r • v) v) (Set.Ioc 0 T) volume) :
    |charExpTestWeight L₁ T S s x v - charExpTestWeight L₂ T S s x v| ≤
      T * ∫ r in Set.Ioc 0 T,
        |L₁ r ((x - s • v) + r • v) v - L₂ r ((x - s • v) + r • v) v| := by
  dsimp only [charExpTestWeight]; split_ifs with hs
  · let y := x - s • v
    let Δ := ∫ r in Set.Ioc 0 T, |L₁ r (y + r • v) v - L₂ r (y + r • v) v|
    have hI1 := integrableOn_ind_mul_charExpFactor hL₁_meas hL₁_nn hS s T y v
    have hI2 := integrableOn_ind_mul_charExpFactor hL₂_meas hL₂_nn hS s T y v
    have hΔ_int : IntegrableOn (fun _ : ℝ ↦ Δ) (Set.Ioc s T) volume :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    rw [← integral_sub hI1 hI2]
    calc |∫ t in Set.Ioc s T, _|
        ≤ ∫ t in Set.Ioc s T, |S.indicator (fun _ ↦ (1 : ℝ)) (t, (y, v)) *
            charExpFactor L₁ s t y v -
          S.indicator (fun _ ↦ (1 : ℝ)) (t, (y, v)) * charExpFactor L₂ s t y v| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _t in Set.Ioc s T, Δ := setIntegral_mono_on (hI1.sub hI2).abs hΔ_int
          measurableSet_Ioc fun t ht ↦ by
            rw [← mul_sub, abs_mul]
            exact (mul_le_mul (by by_cases hm : (t, (y, v)) ∈ S <;> simp [hm])
              (abs_charExpFactor_sub_le hL₁_nn hL₂_nn hs.1.le ht.2 hi₁ hi₂)
              (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      _ = (T - s) * Δ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hs.2)]
      _ ≤ T * Δ := mul_le_mul_of_nonneg_right (by linarith [hs.1])
          (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _)
  · rw [sub_self, abs_zero]
    exact mul_nonneg hT.le (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _)

/-- Master Tonelli identity relating the spacetime pairing of a gain rate $Q$ with
`charExpTestWeight` to the iterated characteristic integral over `S`. -/
lemma lintegral_gain_mul_charExpTestWeight_eq {d : ℕ}
    {Q L : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hQ_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      Q q.1 q.2.1 q.2.2))
    (hL_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      L q.1 q.2.1 q.2.2))
    (hQ_nn : ∀ s x v, 0 ≤ Q s x v) (hL_nn : ∀ s x v, 0 ≤ L s x v)
    {T : ℝ} {S : Set (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))}
    (hS : MeasurableSet S) (hS_sub : S ⊆ Set.Ioc 0 T ×ˢ Set.univ) :
    (∫⁻ q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) in Set.Ioc 0 T ×ˢ Set.univ,
      ENNReal.ofReal (Q q.1 q.2.1 q.2.2 * charExpTestWeight L T S q.1 q.2.1 q.2.2)) =
    ∫⁻ q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) in S,
      ∫⁻ s in Set.Ioc 0 q.1,
        ENNReal.ofReal (Q s (q.2.1 + s • q.2.2) q.2.2 *
          charExpFactor L s q.1 q.2.1 q.2.2) := by
  let E := EuclideanSpace ℝ (Fin d)
  let e := galileanSpacetimeEquiv d
  have hmp_res : MeasurePreserving e
      (volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E))))
      (volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)))) := by
    have h0 := (measurePreserving_galileanSpacetime d).restrict_preimage_emb e.measurableEmbedding
      (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)))
    have hpre : e ⁻¹' (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E))) = Set.Ioc 0 T ×ˢ Set.univ := by
      ext ⟨_, _, _⟩; simp [e]
    rwa [hpre] at h0
  rw [← hmp_res.lintegral_comp_emb e.measurableEmbedding]
  let F : ℝ → ℝ → E × E → ℝ≥0∞ := fun s t p ↦
    if s < t then ENNReal.ofReal (Q s (p.1 + s • p.2) p.2 *
      (S.indicator (fun _ ↦ (1 : ℝ)) (t, p) * charExpFactor L s t p.1 p.2)) else 0
  have hF_meas : Measurable (fun r : (ℝ × ℝ) × (E × E) ↦ F r.1.1 r.1.2 r.2) :=
    Measurable.ite (measurableSet_lt (measurable_fst.comp measurable_fst)
      (measurable_snd.comp measurable_fst)) (ENNReal.continuous_ofReal.measurable.comp
      ((hQ_meas.comp (by fun_prop : Continuous fun r : (ℝ × ℝ) × (E × E) ↦
          (r.1.1, (r.2.1 + r.1.1 • r.2.2, r.2.2))).measurable).mul
        (((measurable_const.indicator hS).comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
          (measurable_charExpFactor hL_meas)))) measurable_const
  have hinner_s : ∀ q ∈ Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)),
      ENNReal.ofReal (Q (e q).1 (e q).2.1 (e q).2.2 *
        charExpTestWeight L T S (e q).1 (e q).2.1 (e q).2.2) =
      ∫⁻ t in Set.Ioc 0 T, F q.1 t q.2 := fun ⟨s, y, v⟩ hq ↦ by
    have hs : 0 < s ∧ s ≤ T := hq.1
    simp only [e, galileanSpacetimeEquiv_apply, charExpTestWeight, hs, and_self, ↓reduceIte,
      add_sub_cancel_right]
    rw [ENNReal.ofReal_mul (hQ_nn s (y + s • v) v),
      ofReal_integral_eq_lintegral_ofReal
        (integrableOn_ind_mul_charExpFactor hL_meas hL_nn hS s T y v)
        (Eventually.of_forall fun _ ↦ mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          (charExpFactor_pos L _ _ _ _).le),
      ← lintegral_const_mul' (ENNReal.ofReal (Q s (y + s • v) v)) _ ENNReal.ofReal_ne_top]
    have hIoc_eq : Set.Ioi s ∩ Set.Ioc 0 T = Set.Ioc s T := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi]
      exact ⟨fun ⟨hst, _, htT⟩ ↦ ⟨hst, htT⟩, fun ⟨hst, htT⟩ ↦ ⟨hst, lt_trans hs.1 hst, htT⟩⟩
    rw [← hIoc_eq, ← Measure.restrict_restrict measurableSet_Ioi,
      ← lintegral_indicator measurableSet_Ioi]
    refine setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    dsimp only [F]; by_cases hst : s < t
    · simp only [Set.mem_Ioi, hst, ↓reduceIte, indicator_of_mem,
        ← ENNReal.ofReal_mul (hQ_nn s (y + s • v) v)]
    · simp [Set.mem_Ioi, hst]
  have hprod_eq : (volume : Measure (ℝ × (E × E))).restrict (Set.Ioc 0 T ×ˢ Set.univ) =
      (volume.restrict (Set.Ioc 0 T)).prod (volume : Measure (E × E)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [setLIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) hinner_s, hprod_eq,
    lintegral_prod_symm (fun q : ℝ × (E × E) ↦ ∫⁻ t in Set.Ioc 0 T, F q.1 t q.2)
      ((hF_meas.comp (by fun_prop : Continuous fun r : (ℝ × (E × E)) × ℝ ↦
        ((r.1.1, r.2), r.1.2)).measurable).lintegral_prod_right').aemeasurable]
  have hswap : ∀ p : E × E, (∫⁻ s in Set.Ioc 0 T, ∫⁻ t in Set.Ioc 0 T, F s t p) =
      ∫⁻ t in Set.Ioc 0 T, ∫⁻ s in Set.Ioc 0 T, F s t p := fun p ↦
    lintegral_lintegral_swap (f := fun s t ↦ F s t p)
      (hF_meas.comp (measurable_id.prodMk measurable_const)).aemeasurable
  simp_rw [hswap]
  rw [← lintegral_prod_symm (fun q : ℝ × (E × E) ↦ ∫⁻ s in Set.Ioc 0 T, F s q.1 q.2)
      ((hF_meas.comp (by fun_prop : Continuous fun r : (ℝ × (E × E)) × ℝ ↦
        ((r.2, r.1.1), r.1.2)).measurable).lintegral_prod_right').aemeasurable, ← hprod_eq]
  have hinner_t : ∀ q ∈ Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)),
      (∫⁻ s in Set.Ioc 0 T, F s q.1 q.2) =
      S.indicator (fun q ↦ ∫⁻ s in Set.Ioc 0 q.1,
        ENNReal.ofReal (Q s (q.2.1 + s • q.2.2) q.2.2 *
          charExpFactor L s q.1 q.2.1 q.2.2)) q := fun ⟨t, p⟩ hq ↦ by
    by_cases hmem : (t, p) ∈ S
    · rw [indicator_of_mem hmem]
      have hIoo_eq : Set.Ioc 0 T ∩ Set.Iio t = Set.Ioo 0 t := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
        exact ⟨fun ⟨⟨hs0, _⟩, hst⟩ ↦ ⟨hs0, hst⟩, fun ⟨hs0, hst⟩ ↦ ⟨⟨hs0, hst.le.trans hq.1.2⟩, hst⟩⟩
      rw [setLIntegral_congr_fun measurableSet_Ioc (f := fun s ↦ F s t p)
          (g := (Set.Iio t).indicator fun s ↦ ENNReal.ofReal
            (Q s (p.1 + s • p.2) p.2 * charExpFactor L s t p.1 p.2))
          (fun s _ ↦ by dsimp only [F]; by_cases hst : s < t <;> simp [Set.mem_Iio, hst,
            indicator_of_mem hmem]),
        lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        Set.inter_comm, hIoo_eq, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    · rw [indicator_of_notMem hmem]
      have h0 : ∀ s, F s t p = 0 := fun s ↦ by
        dsimp only [F]; split_ifs <;> simp [indicator_of_notMem hmem]
      simp [h0]
  rw [setLIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) hinner_t,
    lintegral_indicator hS, Measure.restrict_restrict_of_subset hS_sub]

end SupersolHelpers

/-! ### Section 2: Loss-Frequency Local Integrability and Damped Integrating-Factor Bounds -/

section LossIntegrabilityAndDampedIdentity

/-- The unregularized collision loss frequency $L(f_{\mathrm{st}})$ of any weak $L^1$ Boltzmann
limit is locally integrable on $[0, \infty) \times \mathbb{R}^{2d}$. -/
theorem weakBoltzmannLimit_lossFreq_locallyIntegrableOn {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀) :
    LocallyIntegrableOn
      (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        boltzmannLossFreq B (W.fSt q.1 q.2.1) q.2.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.univ) volume :=
  locallyIntegrableOn_Ici_univ_of_subsolBox
    (weakBoltzmannLimit_integrableOn_lossFreq_subsolBox hB W)

private lemma measurePreserving_slab_prodAssoc {d : ℕ} (T : ℝ) :
    MeasurePreserving (MeasurableEquiv.prodAssoc :
        (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ≃ᵐ
          ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      ((volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))))).prod volume)
      (volume.restrict (Set.Ioc 0 T ×ˢ
        (Set.univ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let e : (ℝ × E) × E ≃ᵐ ℝ × (E × E) := MeasurableEquiv.prodAssoc
  have h1 : MeasurePreserving e
      ((volume : Measure (ℝ × E)).prod (volume : Measure E)) (volume : Measure (ℝ × (E × E))) := by
    simpa only [Measure.volume_eq_prod] using
      measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure E) (volume : Measure E)
  have h2 := h1.restrict_preimage_emb e.measurableEmbedding
    (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)))
  have hpre : e ⁻¹' (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E))) =
      (Set.Ioc 0 T ×ˢ (Set.univ : Set E)) ×ˢ (Set.univ : Set E) := by
    ext ⟨⟨_, _⟩, _⟩; simp [e, MeasurableEquiv.prodAssoc]
  rwa [hpre, ← Measure.prod_restrict, Measure.restrict_univ] at h2

private lemma measurable_dampedCollisionDenom_box {d : ℕ} (m : ℕ)
    {g : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      g q.1 q.2.1 q.2.2)) :
    Measurable (fun r : ((ℝ × EuclideanSpace ℝ (Fin d)) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) × EuclideanSpace ℝ (Fin d) ↦
      dampedCollisionDenom m (g r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2))
        (g r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2))
        (g r.1.1.1 r.1.1.2 r.1.2.1) (g r.1.1.1 r.1.1.2 r.1.2.2)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let T0 := ((ℝ × E) × (E × E)) × E
  have hm1 := hg.comp (by simp only [elasticPostVel_apply]; fun_prop :
    Continuous fun r : T0 ↦ (r.1.1.1, (r.1.1.2, elasticPostVel r.1.2.1 r.1.2.2 r.2))).measurable
  have hm2 := hg.comp (by simp only [elasticPostVelStar_apply]; fun_prop :
    Continuous fun r : T0 ↦ (r.1.1.1, (r.1.1.2, elasticPostVelStar r.1.2.1 r.1.2.2 r.2))).measurable
  have hm3 := hg.comp (by fun_prop : Continuous fun r : T0 ↦
    (r.1.1.1, (r.1.1.2, r.1.2.1))).measurable
  have hm4 := hg.comp (by fun_prop : Continuous fun r : T0 ↦
    (r.1.1.1, (r.1.1.2, r.1.2.2))).measurable
  simp only [dampedCollisionDenom_apply]
  exact measurable_const.add (measurable_const.mul
    (((((hm1.add hm2).add hm3).add hm4).add (hm1.mul hm2)).add (hm3.mul hm4)))

private noncomputable def dampedLossPos {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (r : ℝ) (x w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 ≤ r then dampedCollisionLossFreq B m (f r x) w else 0

private noncomputable def dampedGainPos {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (m : ℕ) (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (r : ℝ) (x w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 ≤ r then dampedCollisionGainOp B m (f r x) w else 0

private lemma dampedPos_props {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (S : DampedApproxSeq B f₀) (n : ℕ) :
    Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      dampedGainPos B (S.idx n) (S.f n) q.1 q.2.1 q.2.2) ∧
    Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      dampedLossPos B (S.idx n) (S.f n) q.1 q.2.1 q.2.2) ∧
    (∀ r x w, 0 ≤ dampedGainPos B (S.idx n) (S.f n) r x w) ∧
    (∀ r x w, 0 ≤ dampedLossPos B (S.idx n) (S.f n) r x w) := by
  have hm := measurable_dampedCollisionOp_param hB.measurable (S.idx n) (S.meas n)
  exact ⟨Measurable.ite (measurableSet_le measurable_const measurable_fst) hm.1 measurable_const,
    Measurable.ite (measurableSet_le measurable_const measurable_fst) hm.2.1 measurable_const,
    fun r x w ↦ by
      dsimp only [dampedGainPos]; split_ifs with h
      · exact dampedCollisionGainOp_nonneg hB.nonneg _ (S.nonneg n h x) w
      · exact le_rfl,
    fun r x w ↦ by
      dsimp only [dampedLossPos]; split_ifs with h
      · exact dampedCollisionLossFreq_nonneg hB.nonneg _ (S.nonneg n h x) w
      · exact le_rfl⟩

private lemma dampedLossPos_char_integrableOn {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (S : DampedApproxSeq B f₀) (n : ℕ)
    (T : ℝ) (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun r ↦ dampedLossPos B (S.idx n) (S.f n) r (p.1 + r • p.2) p.2)
      (Set.Ioc 0 T) volume := by
  have hfin : volume (Set.Ioc (0 : ℝ) T) ≠ ∞ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  refine (integrableOn_const (C := dampedRateConst d (S.idx n)) hfin).mono'
    ((dampedPos_props hB S n).2.1.comp (by fun_prop : Continuous fun r : ℝ ↦
      (r, (p.1 + r • p.2, p.2))).measurable).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ ?_)
  rw [Real.norm_of_nonneg ((dampedPos_props hB S n).2.2.2 r _ _)]
  simp only [dampedLossPos, hr.1.le, ↓reduceIte]
  exact dampedCollisionLossFreq_le hB (S.idx n) ((S.meas n).comp
    (by fun_prop : Continuous fun w : EuclideanSpace ℝ (Fin d) ↦
      (r, (p.1 + r • p.2, w))).measurable) (S.nonneg n hr.1.le _) p.2

private lemma dampedApprox_char_intervalIntegrable {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (S : DampedApproxSeq B f₀) (n : ℕ)
    (y v : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable
      (fun s : ℝ ↦ dampedCollisionGainOp B (S.idx n) (S.f n s (y + s • v)) v) volume 0 t ∧
    IntervalIntegrable
      (fun s : ℝ ↦ dampedCollisionLossFreq B (S.idx n) (S.f n s (y + s • v)) v) volume 0 t ∧
    IntervalIntegrable
      (fun s : ℝ ↦ S.f n s (y + s • v) v *
        dampedCollisionLossFreq B (S.idx n) (S.f n s (y + s • v)) v) volume 0 t := by
  let E := EuclideanSpace ℝ (Fin d)
  have hchar : Measurable (fun s : ℝ ↦ (s, (y + s • v, v))) :=
    (by fun_prop : Continuous fun s : ℝ ↦ (s, (y + s • v, v))).measurable
  have hm_all := measurable_dampedCollisionOp_param hB.measurable (S.idx n) (S.meas n)
  have hm_u : Measurable (fun s : ℝ ↦ S.f n s (y + s • v) v) := (S.meas n).comp hchar
  have hm_g : Measurable (fun s : ℝ ↦
      dampedCollisionGainOp B (S.idx n) (S.f n s (y + s • v)) v) := by
    have h1 := hm_all.1.comp hchar; exact h1
  have hm_ℓ : Measurable (fun s : ℝ ↦
      dampedCollisionLossFreq B (S.idx n) (S.f n s (y + s • v)) v) := by
    have h1 := hm_all.2.1.comp hchar; exact h1
  have hfin : volume (Set.Ioc (0 : ℝ) t) ≠ ∞ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hslice_m : ∀ s : ℝ, Measurable (S.f n s (y + s • v)) := fun s ↦
    (S.meas n).comp (by fun_prop : Continuous fun w : E ↦ (s, (y + s • v, w))).measurable
  have hC_int : IntegrableOn (fun _ : ℝ ↦ dampedRateConst d (S.idx n)) (Set.Ioc 0 t) volume :=
    integrableOn_const hfin
  refine ⟨?_, ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine hC_int.mono' hm_g.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (dampedCollisionGainOp_nonneg hB.nonneg _ (S.nonneg n hs.1.le _) v)]
    exact dampedCollisionGainOp_le hB (S.idx n) (hslice_m s) (S.nonneg n hs.1.le _) v
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine hC_int.mono' hm_ℓ.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (dampedCollisionLossFreq_nonneg hB.nonneg _ (S.nonneg n hs.1.le _) v)]
    exact dampedCollisionLossFreq_le hB (S.idx n) (hslice_m s) (S.nonneg n hs.1.le _) v
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine hC_int.mono' (hm_u.mul hm_ℓ).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    have heq : S.f n s (y + s • v) v *
        dampedCollisionLossFreq B (S.idx n) (S.f n s (y + s • v)) v =
        dampedCollisionLossOp B (S.idx n) (S.f n s (y + s • v)) v :=
      (dampedCollisionLossOp_apply B (S.idx n) _ v).symm
    rw [Real.norm_of_nonneg (mul_nonneg (S.nonneg n hs.1.le _ _)
      (dampedCollisionLossFreq_nonneg hB.nonneg _ (S.nonneg n hs.1.le _) v)), heq]
    exact dampedCollisionLossOp_le hB (S.idx n) (hslice_m s) (S.nonneg n hs.1.le _) v

private lemma dampedApprox_exp_mild_eq {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (S : DampedApproxSeq B f₀) (n : ℕ)
    (y v : EuclideanSpace ℝ (Fin d)) {t : ℝ} (ht : 0 ≤ t) :
    S.f n t (y + t • v) v =
      S.f n 0 y v * charExpFactor (dampedLossPos B (S.idx n) (S.f n)) 0 t y v +
        ∫ s in Set.Ioc 0 t, dampedGainPos B (S.idx n) (S.f n) s (y + s • v) v *
          charExpFactor (dampedLossPos B (S.idx n) (S.f n)) s t y v := by
  obtain ⟨hg_int, hℓ_int, huℓ_int⟩ := dampedApprox_char_intervalIntegrable hB S n y v ht
  have hmild : ∀ r ∈ Set.Icc (0 : ℝ) t,
      S.f n r (y + r • v) v = S.f n 0 (y + (0 : ℝ) • v) v +
        ∫ s in (0 : ℝ)..r,
          (dampedCollisionGainOp B (S.idx n) (S.f n s (y + s • v)) v -
            S.f n s (y + s • v) v *
              dampedCollisionLossFreq B (S.idx n) (S.f n s (y + s • v)) v) := by
    intro r hr
    have h1 := (S.mild n y v 0 r le_rfl hr.1).2
    have h2 : (fun s ↦ dampedCollisionOp B (S.idx n) (S.f n s (y + s • v)) v) =
        fun s ↦ dampedCollisionGainOp B (S.idx n) (S.f n s (y + s • v)) v -
          S.f n s (y + s • v) v *
            dampedCollisionLossFreq B (S.idx n) (S.f n s (y + s • v)) v := funext fun s ↦ by
      rw [dampedCollisionOp_apply, dampedCollisionLossOp_apply]
    rwa [h2] at h1
  have hmain := exp_neg_integral_mild_eq
    (u := fun s : ℝ ↦ S.f n s (y + s • v) v)
    (g := fun s : ℝ ↦ dampedCollisionGainOp B (S.idx n) (S.f n s (y + s • v)) v)
    (ℓ := fun s : ℝ ↦ dampedCollisionLossFreq B (S.idx n) (S.f n s (y + s • v)) v)
    ht hg_int hℓ_int huℓ_int hmild
  rw [zero_smul, add_zero] at hmain
  refine hmain.trans (congrArg₂ (· + ·) ?_ ?_)
  · congr 1; dsimp only [charExpFactor]; rw [intervalIntegral.integral_of_le ht]; congr 2
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      simp only [dampedLossPos, hr.1.le, ↓reduceIte]
  · rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp only [dampedGainPos, hs.1.le, ↓reduceIte]; congr 1
    dsimp only [charExpFactor]; rw [intervalIntegral.integral_of_le hs.2]; congr 2
    exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
      simp only [dampedLossPos, hs.1.le.trans hr.1.le, ↓reduceIte]

private lemma integrable_dampedGain_inner {d : ℕ}
    {B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (m : ℕ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) (hg_nn : ∀ w, 0 ≤ g w)
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        truncBoltzmannKernel B m (v - p.1) p.2 *
          (g (elasticPostVel v p.1 p.2) * g (elasticPostVelStar v p.1 p.2)) /
          dampedCollisionDenom m (g (elasticPostVel v p.1 p.2))
            (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1))
      (volume.prod (sphereSurfaceMeasure d)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hm1 := hg.comp (by simp only [elasticPostVel_apply]; fun_prop :
    Continuous fun p : E × E ↦ elasticPostVel v p.1 p.2).measurable
  have hm2 := hg.comp (by simp only [elasticPostVelStar_apply]; fun_prop :
    Continuous fun p : E × E ↦ elasticPostVelStar v p.1 p.2).measurable
  have hm3 : Measurable (fun _ : E × E ↦ g v) := measurable_const
  have hm4 : Measurable (fun p : E × E ↦ g p.1) := hg.comp measurable_fst
  have hden : Measurable (fun p : E × E ↦ dampedCollisionDenom m
      (g (elasticPostVel v p.1 p.2)) (g (elasticPostVelStar v p.1 p.2)) (g v) (g p.1)) := by
    simp only [dampedCollisionDenom_apply]
    exact measurable_const.add (measurable_const.mul
      (((((hm1.add hm2).add hm3).add hm4).add (hm1.mul hm2)).add (hm3.mul hm4)))
  let K : Set (E × E) := Metric.closedBall v ((m : ℝ) + 1) ×ˢ Set.univ
  have hK_fin : (volume.prod (sphereSurfaceMeasure d)) K < ∞ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_lt_top measure_closedBall_lt_top (measure_lt_top _ _)
  refine ((integrableOn_const (C := ((m : ℝ) + 1) ^ 2) hK_fin.ne).integrable_indicator
      (measurableSet_closedBall.prod MeasurableSet.univ)).mono'
    (((measurable_truncBoltzmannKernel_comp hB.measurable m
      (measurable_const.sub measurable_fst) measurable_snd).mul (hm1.mul hm2)).div
      hden).aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  have hpos := dampedCollisionDenom_pos m (hg_nn (elasticPostVel v p.1 p.2))
    (hg_nn (elasticPostVelStar v p.1 p.2)) (hg_nn v) (hg_nn p.1)
  rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg m _ _)
    (mul_nonneg (hg_nn _) (hg_nn _))) hpos.le)]
  by_cases hp : p ∈ K
  · rw [indicator_of_mem hp, mul_div_assoc, sq]
    exact mul_le_mul (truncBoltzmannKernel_le_cast m _ _)
      (prod_div_dampedCollisionDenom_le m (hg_nn _) (hg_nn _) (hg_nn _) (hg_nn _))
      (div_nonneg (mul_nonneg (hg_nn _) (hg_nn _)) hpos.le) (by positivity)
  · rw [indicator_of_notMem hp]
    have hgt : (m : ℝ) + 1 < ‖v - p.1‖ := by
      have hnot : p.1 ∉ Metric.closedBall v ((m : ℝ) + 1) := fun h ↦ hp ⟨h, trivial⟩
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hnot; exact hnot
    rw [truncBoltzmannKernel_eq_zero_of_gt hgt, zero_mul, zero_div]

end LossIntegrabilityAndDampedIdentity

/-! ### Section 3: Good-Set Weak Limit and Exhaustion over Density, Kernel, and Energy Cutoffs -/

section SupersolWeakLimit

/-- Finite-$n$ lower bound comparing initial data plus truncated good-set gain pairing to the
integrated damped approximation over `S`. -/
private lemma dampedApprox_goodSet_le {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {T Ry Rv R : ℝ} (hT : 0 < T)
    {E_M : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hEM_meas : MeasurableSet E_M)
    (hEM_sub : E_M ⊆ Set.Ioc 0 T ×ˢ Metric.closedBall 0 (Ry + T * Rv))
    {S : Set (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))}
    (hS : MeasurableSet S)
    (hS_sub : S ⊆ Set.Ioc 0 T ×ˢ (Metric.closedBall 0 Ry ×ˢ Metric.closedBall 0 Rv))
    {k n : ℕ} (hkn : k ≤ n)
    {h : (((ℝ × EuclideanSpace ℝ (Fin d)) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) ×
      EuclideanSpace ℝ (Fin d)) → ℝ}
    (hh_nn : ∀ r, 0 ≤ h r)
    (hh_le : ∀ r, r.1.1 ∈ E_M → h r ≤
      (dampedCollisionDenom (W.S.idx n)
        (W.S.f n r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2))
        (W.S.f n r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2))
        (W.S.f n r.1.1.1 r.1.1.2 r.1.2.1) (W.S.f n r.1.1.1 r.1.1.2 r.1.2.2))⁻¹ *
      charExpTestWeight (dampedLossPos B (W.S.idx n) (W.S.f n)) T S r.1.1.1 r.1.1.2 r.1.2.1) :
    let E := EuclideanSpace ℝ (Fin d)
    let Ω : Set (E × E) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2}
    let μBox : Measure (((ℝ × E) × (E × E)) × E) :=
      ((volume.restrict E_M).prod ((volume.prod volume).restrict Ω)).prod (sphereSurfaceMeasure d)
    (∫ q in S, W.S.f n 0 q.2.1 q.2.2 *
      charExpFactor (dampedLossPos B (W.S.idx n) (W.S.f n)) 0 q.1 q.2.1 q.2.2) +
    (∫ r, (if 0 ≤ r.1.1.1 then W.S.f n r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2)
          else 0) *
        (if 0 ≤ r.1.1.1 then
          W.S.f n r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2) else 0) *
        (truncBoltzmannKernel B k (r.1.2.1 - r.1.2.2) r.2 * h r) ∂μBox) ≤
    ∫ q in S, W.S.f n q.1 (q.2.1 + q.1 • q.2.2) q.2.2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let m := W.S.idx n
  let Ω : Set (E × E) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2}
  let μBox : Measure (((ℝ × E) × (E × E)) × E) :=
    ((volume.restrict E_M).prod ((volume.prod volume).restrict Ω)).prod (sphereSurfaceMeasure d)
  let L_n := dampedLossPos B m (W.S.f n)
  let Q_n := dampedGainPos B m (W.S.f n)
  obtain ⟨hQn_meas, hLn_meas, hQn_nn, hLn_nn⟩ := dampedPos_props hB W.S n
  have hS_slab : S ⊆ Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)) :=
    hS_sub.trans (Set.prod_mono Subset.rfl (Set.subset_univ _))
  rw [← ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg hS fun q hq ↦
    W.S.nonneg n (hS_sub hq).1.1.le _ _)]
  have hLHS1_nn : 0 ≤ ∫ q in S, W.S.f n 0 q.2.1 q.2.2 * charExpFactor L_n 0 q.1 q.2.1 q.2.2 :=
    setIntegral_nonneg hS fun _ _ ↦ mul_nonneg (W.S.nonneg n le_rfl _ _)
      (charExpFactor_pos _ _ _ _ _).le
  have hLHS2_pt : ∀ r : ((ℝ × E) × (E × E)) × E, 0 ≤
      (if 0 ≤ r.1.1.1 then W.S.f n r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) else 0) *
      (if 0 ≤ r.1.1.1 then
        W.S.f n r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2) else 0) *
      (truncBoltzmannKernel B k (r.1.2.1 - r.1.2.2) r.2 * h r) := fun r ↦
    mul_nonneg (mul_nonneg
      (by by_cases h0 : 0 ≤ r.1.1.1 <;> simp [h0, W.S.nonneg n])
      (by by_cases h0 : 0 ≤ r.1.1.1 <;> simp [h0, W.S.nonneg n]))
      (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg k _ _) (hh_nn r))
  rw [ENNReal.ofReal_add hLHS1_nn (integral_nonneg hLHS2_pt)]
  let G_full : (((ℝ × E) × (E × E)) × E) → ℝ≥0∞ := fun r ↦
    ENNReal.ofReal (truncBoltzmannKernel B m (r.1.2.1 - r.1.2.2) r.2 *
      (W.S.f n r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
        W.S.f n r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) /
      dampedCollisionDenom m
        (W.S.f n r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2))
        (W.S.f n r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2))
        (W.S.f n r.1.1.1 r.1.1.2 r.1.2.1) (W.S.f n r.1.1.1 r.1.1.2 r.1.2.2) *
      charExpTestWeight L_n T S r.1.1.1 r.1.1.2 r.1.2.1)
  have hG_meas : Measurable G_full := ENNReal.continuous_ofReal.measurable.comp
    ((((measurable_truncBoltzmannKernel_comp hB.measurable m
        (by fun_prop : Continuous fun r : ((ℝ × E) × (E × E)) × E ↦ r.1.2.1 - r.1.2.2).measurable
        measurable_snd).mul
      (((W.S.meas n).comp (by simp only [elasticPostVel_apply]; fun_prop :
          Continuous fun r : ((ℝ × E) × (E × E)) × E ↦
            (r.1.1.1, (r.1.1.2, elasticPostVel r.1.2.1 r.1.2.2 r.2))).measurable).mul
        ((W.S.meas n).comp (by simp only [elasticPostVelStar_apply]; fun_prop :
          Continuous fun r : ((ℝ × E) × (E × E)) × E ↦
            (r.1.1.1, (r.1.1.2, elasticPostVelStar r.1.2.1 r.1.2.2 r.2))).measurable))).div
      (measurable_dampedCollisionDenom_box m (W.S.meas n))).mul
      ((measurable_charExpTestWeight hLn_meas T hS).comp
        (by fun_prop : Continuous fun r : ((ℝ × E) × (E × E)) × E ↦
          (r.1.1.1, (r.1.1.2, r.1.2.1))).measurable))
  have hgain_le : ENNReal.ofReal (∫ r,
        (if 0 ≤ r.1.1.1 then W.S.f n r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) else 0) *
        (if 0 ≤ r.1.1.1 then
          W.S.f n r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2) else 0) *
        (truncBoltzmannKernel B k (r.1.2.1 - r.1.2.2) r.2 * h r) ∂μBox) ≤
      ∫⁻ q in S, ∫⁻ s in Set.Ioc 0 q.1,
        ENNReal.ofReal (Q_n s (q.2.1 + s • q.2.2) q.2.2 * charExpFactor L_n s q.1 q.2.1 q.2.2) := by
    have hpt_ae : ∀ᵐ r ∂μBox, ENNReal.ofReal (
        (if 0 ≤ r.1.1.1 then W.S.f n r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) else 0) *
        (if 0 ≤ r.1.1.1 then
          W.S.f n r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2) else 0) *
        (truncBoltzmannKernel B k (r.1.2.1 - r.1.2.2) r.2 * h r)) ≤ G_full r := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hEM_meas))] with r hrEM
      have hs_pos : 0 < r.1.1.1 := (hEM_sub hrEM).1.1
      dsimp only [G_full, m, L_n]
      refine ENNReal.ofReal_le_ofReal ?_; simp only [hs_pos.le, ↓reduceIte]
      have h1 := mul_le_mul (truncBoltzmannKernel_mono hB.nonneg (hkn.trans (W.S.idx_mono.id_le n))
          (r.1.2.1 - r.1.2.2) r.2) (hh_le r hrEM) (hh_nn r)
        (truncBoltzmannKernel_nonneg hB.nonneg _ _ _)
      exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg (W.S.nonneg n hs_pos.le _ _)
        (W.S.nonneg n hs_pos.le _ _))).trans_eq (by ring)
    have hmid : (∫⁻ r, G_full r ∂((volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set E))).prod
          (volume.prod volume)).prod (sphereSurfaceMeasure d)) =
        ∫⁻ q in Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)),
          ENNReal.ofReal (Q_n q.1 q.2.1 q.2.2 * charExpTestWeight L_n T S q.1 q.2.1 q.2.2) := by
      rw [lintegral_prod _ hG_meas.aemeasurable]
      have hG_inn : Measurable (fun p : (ℝ × E) × (E × E) ↦
          ∫⁻ ω, G_full (p, ω) ∂sphereSurfaceMeasure d) := hG_meas.lintegral_prod_right'
      rw [lintegral_prod _ hG_inn.aemeasurable]
      have hslice : ∀ z ∈ Set.Ioc 0 T ×ˢ (Set.univ : Set E),
          (∫⁻ p : E × E, ∫⁻ ω, G_full ((z, p), ω) ∂sphereSurfaceMeasure d ∂volume.prod volume) =
          ∫⁻ v : E, ENNReal.ofReal (Q_n z.1 z.2 v * charExpTestWeight L_n T S z.1 z.2 v) :=
        fun z hz ↦ by
          rw [lintegral_prod (fun p : E × E ↦ ∫⁻ ω, G_full ((z, p), ω) ∂sphereSurfaceMeasure d)
            (hG_inn.comp (by fun_prop : Continuous fun p : E × E ↦ (z, p)).measurable).aemeasurable]
          refine lintegral_congr fun v ↦ ?_
          have hfz_meas : Measurable (W.S.f n z.1 z.2) :=
            (W.S.meas n).comp (by fun_prop : Continuous fun w : E ↦ (z.1, (z.2, w))).measurable
          have hinner := integrable_dampedGain_inner hB m hfz_meas (W.S.nonneg n hz.1.1.le z.2) v
          have hpull : ∀ vStar ω, G_full ((z, (v, vStar)), ω) =
              ENNReal.ofReal (truncBoltzmannKernel B m (v - vStar) ω *
                (W.S.f n z.1 z.2 (elasticPostVel v vStar ω) *
                  W.S.f n z.1 z.2 (elasticPostVelStar v vStar ω)) /
                dampedCollisionDenom m (W.S.f n z.1 z.2 (elasticPostVel v vStar ω))
                  (W.S.f n z.1 z.2 (elasticPostVelStar v vStar ω))
                  (W.S.f n z.1 z.2 v) (W.S.f n z.1 z.2 vStar)) *
              ENNReal.ofReal (charExpTestWeight L_n T S z.1 z.2 v) := fun vStar ω ↦ by
            dsimp only [G_full]
            rw [ENNReal.ofReal_mul (div_nonneg
              (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg m _ _)
              (mul_nonneg (W.S.nonneg n hz.1.1.le _ _) (W.S.nonneg n hz.1.1.le _ _)))
              (dampedCollisionDenom_pos m (W.S.nonneg n hz.1.1.le _ _) (W.S.nonneg n hz.1.1.le _ _)
                (W.S.nonneg n hz.1.1.le _ _) (W.S.nonneg n hz.1.1.le _ _)).le)]
          simp_rw [hpull, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          rw [← lintegral_prod
                (fun p : E × E ↦ ENNReal.ofReal (truncBoltzmannKernel B m (v - p.1) p.2 *
                  (W.S.f n z.1 z.2 (elasticPostVel v p.1 p.2) *
                    W.S.f n z.1 z.2 (elasticPostVelStar v p.1 p.2)) /
                  dampedCollisionDenom m (W.S.f n z.1 z.2 (elasticPostVel v p.1 p.2))
                    (W.S.f n z.1 z.2 (elasticPostVelStar v p.1 p.2))
                    (W.S.f n z.1 z.2 v) (W.S.f n z.1 z.2 p.1)))
                (ENNReal.continuous_ofReal.measurable.comp_aemeasurable hinner.aemeasurable),
            ← ofReal_integral_eq_lintegral_ofReal hinner (Eventually.of_forall fun p ↦
              div_nonneg (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg m _ _)
                (mul_nonneg (W.S.nonneg n hz.1.1.le _ _) (W.S.nonneg n hz.1.1.le _ _)))
                (dampedCollisionDenom_pos m (W.S.nonneg n hz.1.1.le _ _)
                  (W.S.nonneg n hz.1.1.le _ _) (W.S.nonneg n hz.1.1.le _ _)
                  (W.S.nonneg n hz.1.1.le _ _)).le),
            integral_prod _ hinner]
          have hQ_eq : (∫ x : E, ∫ y : E, truncBoltzmannKernel B m (v - x) y *
                (W.S.f n z.1 z.2 (elasticPostVel v x y) *
                  W.S.f n z.1 z.2 (elasticPostVelStar v x y)) /
                dampedCollisionDenom m (W.S.f n z.1 z.2 (elasticPostVel v x y))
                  (W.S.f n z.1 z.2 (elasticPostVelStar v x y))
                  (W.S.f n z.1 z.2 v) (W.S.f n z.1 z.2 x) ∂sphereSurfaceMeasure d) =
              Q_n z.1 z.2 v := by
            simp only [Q_n, dampedGainPos, hz.1.1.le, ↓reduceIte, dampedCollisionGainOp_apply]
            rfl
          rw [hQ_eq, ← ENNReal.ofReal_mul (hQn_nn z.1 z.2 v)]
      rw [setLIntegral_congr_fun (measurableSet_Ioc.prod MeasurableSet.univ) hslice]
      let eA : (ℝ × E) × E ≃ᵐ ℝ × (E × E) := MeasurableEquiv.prodAssoc
      rw [← lintegral_prod
          (fun p : (ℝ × E) × E ↦ ENNReal.ofReal (Q_n p.1.1 p.1.2 p.2 *
            charExpTestWeight L_n T S p.1.1 p.1.2 p.2))
          ((ENNReal.continuous_ofReal.measurable.comp
            (hQn_meas.mul (measurable_charExpTestWeight hLn_meas T hS))).comp
              eA.measurable).aemeasurable,
        ← (measurePreserving_slab_prodAssoc (d := d) T).lintegral_comp_emb eA.measurableEmbedding]
      rfl
    calc ENNReal.ofReal _
        ≤ ∫⁻ r, ENNReal.ofReal _ ∂μBox :=
          ofReal_integral_le_lintegral_ofReal (Eventually.of_forall hLHS2_pt)
      _ ≤ ∫⁻ r, G_full r ∂μBox := lintegral_mono_ae hpt_ae
      _ ≤ ∫⁻ r, G_full r ∂((volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set E))).prod
            (volume.prod volume)).prod (sphereSurfaceMeasure d) :=
          lintegral_mono' (Measure.prod_mono (Measure.prod_mono (Measure.restrict_mono
            (hEM_sub.trans (Set.prod_mono Subset.rfl (Set.subset_univ _))) le_rfl)
            Measure.restrict_le_self) le_rfl) le_rfl
      _ = _ := by
          rw [hmid, lintegral_gain_mul_charExpTestWeight_eq hQn_meas hLn_meas hQn_nn hLn_nn hS
            hS_slab]
  have hRHS_int : IntegrableOn (fun q : ℝ × (E × E) ↦
      W.S.f n q.1 (q.2.1 + q.1 • q.2.2) q.2.2) S volume := by
    let e := galileanSpacetimeEquiv d
    have hpre : e ⁻¹' (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E))) = Set.Ioc 0 T ×ˢ Set.univ := by
      ext ⟨_, _, _⟩; simp [e]
    have hmp := (measurePreserving_galileanSpacetime d).restrict_preimage_emb e.measurableEmbedding
      (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)))
    rw [hpre] at hmp
    have hi0 : IntegrableOn (fun q : ℝ × (E × E) ↦ W.S.f n q.1 (q.2.1 + q.1 • q.2.2) q.2.2)
        (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E))) volume :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr ((W.weak_spacetime T hT).1 n)
    exact hi0.mono_set hS_slab
  have hRHS_split : ENNReal.ofReal (∫ q in S, W.S.f n q.1 (q.2.1 + q.1 • q.2.2) q.2.2) =
      (∫⁻ q in S, ENNReal.ofReal (W.S.f n 0 q.2.1 q.2.2 * charExpFactor L_n 0 q.1 q.2.1 q.2.2)) +
      (∫⁻ q in S, ∫⁻ s in Set.Ioc 0 q.1, ENNReal.ofReal
        (Q_n s (q.2.1 + s • q.2.2) q.2.2 * charExpFactor L_n s q.1 q.2.1 q.2.2)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hRHS_int
      ((ae_restrict_mem hS).mono fun q hq ↦ W.S.nonneg n (hS_sub hq).1.1.le _ _)]
    have hm0 : Measurable (fun q : ℝ × (E × E) ↦ W.S.f n 0 q.2.1 q.2.2) :=
      (W.S.meas n).comp (by fun_prop : Continuous fun q : ℝ × (E × E) ↦
        ((0 : ℝ), (q.2.1, q.2.2))).measurable
    have hmE : Measurable (fun q : ℝ × (E × E) ↦ charExpFactor L_n 0 q.1 q.2.1 q.2.2) :=
      (measurable_charExpFactor hLn_meas).comp (by fun_prop : Continuous fun q : ℝ × (E × E) ↦
        (((0 : ℝ), q.1), (q.2.1, q.2.2))).measurable
    rw [← lintegral_add_left (f := fun q : ℝ × (E × E) ↦
        ENNReal.ofReal (W.S.f n 0 q.2.1 q.2.2 * charExpFactor L_n 0 q.1 q.2.1 q.2.2))
        (ENNReal.continuous_ofReal.measurable.comp (hm0.mul hmE))]
    refine setLIntegral_congr_fun hS fun q hq ↦ ?_
    have hq0 : 0 ≤ q.1 := (hS_sub hq).1.1.le
    rw [dampedApprox_exp_mild_eq hB W.S n q.2.1 q.2.2 hq0, ENNReal.ofReal_add
      (mul_nonneg (W.S.nonneg n le_rfl _ _) (charExpFactor_pos _ _ _ _ _).le)
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
        mul_nonneg (hQn_nn _ _ _) (charExpFactor_pos _ _ _ _ _).le)]
    congr 1
    have hinner : IntegrableOn (fun s : ℝ ↦
        Q_n s (q.2.1 + s • q.2.2) q.2.2 * charExpFactor L_n s q.1 q.2.1 q.2.2)
        (Set.Ioc 0 q.1) volume := by
      have hfin : volume (Set.Ioc (0 : ℝ) q.1) ≠ ∞ := by
        rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
      refine (integrableOn_const (C := dampedRateConst d m) hfin).mono'
        ((hQn_meas.comp (by fun_prop : Continuous fun s : ℝ ↦
            (s, (q.2.1 + s • q.2.2, q.2.2))).measurable).mul
          ((measurable_charExpFactor hLn_meas).comp
            (by fun_prop : Continuous fun s : ℝ ↦ ((s, q.1), q.2)).measurable)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hQn_nn _ _ _) (charExpFactor_pos _ _ _ _ _).le)]
      simp only [dampedGainPos, hs.1.le, ↓reduceIte]
      exact (mul_le_mul (dampedCollisionGainOp_le hB m ((W.S.meas n).comp
          (by fun_prop : Continuous fun w : E ↦ (s, (q.2.1 + s • q.2.2, w))).measurable)
          (W.S.nonneg n hs.1.le _) q.2.2) (charExpFactor_le_one hLn_nn s q.1 q.2.1 q.2.2)
        (charExpFactor_pos _ _ _ _ _).le (dampedRateConst_nonneg d m)).trans_eq (mul_one _)
    exact ofReal_integral_eq_lintegral_ofReal hinner
      (Eventually.of_forall fun _ ↦ mul_nonneg (hQn_nn _ _ _) (charExpFactor_pos _ _ _ _ _).le)
  rw [hRHS_split]
  exact add_le_add (ofReal_integral_le_lintegral_ofReal (Eventually.of_forall fun _ ↦
    mul_nonneg (W.S.nonneg n le_rfl _ _) (charExpFactor_pos _ _ _ _ _).le)) hgain_le

private lemma tendsto_galilean_setIntegral {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (W : WeakBoltzmannLimit B f₀) {T : ℝ} (hT : 0 < T)
    {S : Set (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))}
    (hS : MeasurableSet S) (hS_slab : S ⊆ Set.Ioc 0 T ×ˢ Set.univ) :
    Tendsto (fun n ↦ ∫ q in S, W.S.f n q.1 (q.2.1 + q.1 • q.2.2) q.2.2) atTop
      (𝓝 (∫ q in S, W.fSt q.1 (q.2.1 + q.1 • q.2.2) q.2.2)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let e := galileanSpacetimeEquiv d
  let S' : Set (ℝ × (E × E)) := e '' S
  have hS'_meas : MeasurableSet S' := e.measurableEmbedding.measurableSet_image.mpr hS
  have hS'_sub : S' ⊆ Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)) := by
    rintro _ ⟨q, hq, rfl⟩; exact ⟨(hS_slab hq).1, trivial⟩
  have hmp_S : MeasurePreserving e (volume.restrict S) (volume.restrict S') := by
    have h0 := (measurePreserving_galileanSpacetime d).restrict_preimage_emb
      e.measurableEmbedding S'
    rwa [Set.preimage_image_eq S e.injective] at h0
  have hconv : ∀ (g : ℝ × (E × E) → ℝ),
      (∫ q in S', g q ∂volume.restrict (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)))) =
      ∫ q in S, g (e q) := fun g ↦ by
    rw [Measure.restrict_restrict_of_subset hS'_sub, ← hmp_S.integral_comp' (g := g)]
  have hlim := ((W.weak_spacetime T hT).tendsto_setIntegral hS'_meas).congr
    fun n ↦ hconv (fun q ↦ W.S.f n q.1 q.2.1 q.2.2)
  rw [hconv (fun q ↦ W.fSt q.1 q.2.1 q.2.2)] at hlim
  exact hlim

private lemma tendsto_init_charExpFactor {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {T Ry Rv : ℝ} (hT : 0 < T)
    (hL_char_int : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
        ∂volume.restrict (Metric.closedBall 0 Ry ×ˢ Metric.closedBall 0 Rv),
      IntegrableOn (fun r ↦ boltzmannLossFreq B (W.fSt r (p.1 + r • p.2)) p.2)
        (Set.Ioc 0 T) volume)
    (hDelta_ae : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
        ∂volume.restrict (Metric.closedBall 0 Ry ×ˢ Metric.closedBall 0 Rv),
      Tendsto (fun n ↦ ∫ r in Set.Ioc 0 T,
          |dampedCollisionLossFreq B (W.S.idx n) (W.S.f n r (p.1 + r • p.2)) p.2 -
            boltzmannLossFreq B (W.fSt r (p.1 + r • p.2)) p.2|) atTop (𝓝 0))
    {S : Set (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))}
    (hS : MeasurableSet S)
    (hS_sub : S ⊆ Set.Ioc 0 T ×ˢ (Metric.closedBall 0 Ry ×ˢ Metric.closedBall 0 Rv)) :
    let L_st := fun r x w ↦ boltzmannLossFreq B (W.fSt r x) w
    Tendsto (fun n ↦ ∫ q in S, W.S.f n 0 q.2.1 q.2.2 *
        charExpFactor (dampedLossPos B (W.S.idx n) (W.S.f n)) 0 q.1 q.2.1 q.2.2) atTop
      (𝓝 (∫ q in S, f₀ q.2.1 q.2.2 * charExpFactor L_st 0 q.1 q.2.1 q.2.2)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let L_st : ℝ → E → E → ℝ := fun r x w ↦ boltzmannLossFreq B (W.fSt r x) w
  let L_n : ℕ → ℝ → E → E → ℝ := fun n ↦ dampedLossPos B (W.S.idx n) (W.S.f n)
  have hfinT : volume (Set.Ioc (0 : ℝ) T) ≠ ∞ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hS_slab : S ⊆ Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)) :=
    hS_sub.trans (Set.prod_mono Subset.rfl (Set.subset_univ _))
  have hmk_S : ∀ {g : E → E → ℝ}, Integrable (fun p : E × E ↦ g p.1 p.2) volume →
      IntegrableOn (fun q : ℝ × (E × E) ↦ g q.2.1 q.2.2) S volume := fun {g} hg ↦ by
    have hslab : IntegrableOn (fun q : ℝ × (E × E) ↦ g q.2.1 q.2.2)
        (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E))) volume := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      simpa only [one_mul] using (integrableOn_const (C := (1 : ℝ)) hfinT).mul_prod hg
    exact hslab.mono_set hS_slab
  have hf0_int_E : Integrable (fun p : E × E ↦ f₀ p.1 p.2) volume := by
    simpa only [W.fT_zero] using (W.weak_time 0 le_rfl).2.1
  have hf0_nn : ∀ x v, 0 ≤ f₀ x v := fun x v ↦ by rw [← W.fT_zero]; exact W.fT_nn 0 le_rfl x v
  have hmEn : ∀ n, Measurable (fun q : ℝ × (E × E) ↦ charExpFactor (L_n n) 0 q.1 q.2.1 q.2.2) :=
    fun n ↦ (measurable_charExpFactor (dampedPos_props hB W.S n).2.1).comp
      (by fun_prop : Continuous fun q : ℝ × (E × E) ↦
        (((0 : ℝ), q.1), (q.2.1, q.2.2))).measurable
  have hT1b : Tendsto (fun n ↦ ∫ q in S, f₀ q.2.1 q.2.2 * charExpFactor (L_n n) 0 q.1 q.2.1 q.2.2)
      atTop (𝓝 (∫ q in S, f₀ q.2.1 q.2.2 * charExpFactor L_st 0 q.1 q.2.1 q.2.2)) := by
    refine tendsto_integral_of_dominated_convergence (bound := fun q ↦ f₀ q.2.1 q.2.2)
      (fun n ↦ (hmk_S hf0_int_E).aestronglyMeasurable.mul (hmEn n).aestronglyMeasurable)
      (hmk_S hf0_int_E) (fun n ↦ Eventually.of_forall fun q ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hf0_nn _ _) (charExpFactor_pos _ _ _ _ _).le)]
        exact (mul_le_mul_of_nonneg_left (charExpFactor_le_one (dampedPos_props hB W.S n).2.2.2
          0 q.1 q.2.1 q.2.2) (hf0_nn _ _)).trans_eq (mul_one _)) ?_
    have hprod_ae : ∀ᵐ q : ℝ × (E × E) ∂volume.restrict
        (Set.Ioc 0 T ×ˢ (Metric.closedBall 0 Ry ×ˢ Metric.closedBall 0 Rv)),
        IntegrableOn (fun r' ↦ L_st r' (q.2.1 + r' • q.2.2) q.2.2) (Set.Ioc 0 T) volume ∧
        Tendsto (fun n ↦ ∫ r' in Set.Ioc 0 T, |dampedCollisionLossFreq B (W.S.idx n)
          (W.S.f n r' (q.2.1 + r' • q.2.2)) q.2.2 - L_st r' (q.2.1 + r' • q.2.2) q.2.2|)
          atTop (𝓝 0) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact Measure.quasiMeasurePreserving_snd.ae (hL_char_int.and hDelta_ae)
    filter_upwards [(Measure.absolutelyContinuous_of_le
        (Measure.restrict_mono hS_sub le_rfl)).ae_le hprod_ae,
      ae_restrict_mem hS] with q hq hqS
    refine (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_charExpFactor_sub_le (dampedPos_props hB W.S n).2.2.2
          (fun _ _ _ ↦ boltzmannLossFreq_nonneg hB (W.fSt_nn _ _) _) le_rfl (hS_sub hqS).1.2
          (dampedLossPos_char_integrableOn hB W.S n T q.2) hq.1).trans_eq
          (setIntegral_congr_fun measurableSet_Ioc fun r' hr' ↦ by
            simp only [dampedLossPos, hr'.1.le, ↓reduceIte]; rfl))
      hq.2)).const_mul (f₀ q.2.1 q.2.2)
  have hdiff0 : Tendsto (fun n ↦ |(∫ q in S, W.S.f n 0 q.2.1 q.2.2 *
        charExpFactor (L_n n) 0 q.1 q.2.1 q.2.2) -
      (∫ q in S, f₀ q.2.1 q.2.2 * charExpFactor (L_n n) 0 q.1 q.2.1 q.2.2)|) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      (by simpa only [mul_zero] using W.S.init_L1.const_mul T)
    have hmul_int : ∀ {g : E → E → ℝ}, Integrable (fun p : E × E ↦ g p.1 p.2) volume →
        (∀ x v, 0 ≤ g x v) → IntegrableOn (fun q : ℝ × (E × E) ↦
          g q.2.1 q.2.2 * charExpFactor (L_n n) 0 q.1 q.2.1 q.2.2) S volume := fun hg hnn ↦
      (hmk_S hg).mono' ((hmk_S hg).aestronglyMeasurable.mul (hmEn n).aestronglyMeasurable)
        (Eventually.of_forall fun q ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hnn _ _) (charExpFactor_pos _ _ _ _ _).le)]
          exact (mul_le_mul_of_nonneg_left (charExpFactor_le_one (dampedPos_props hB W.S n).2.2.2
            0 q.1 q.2.1 q.2.2) (hnn _ _)).trans_eq (mul_one _))
    have hi1 := hmul_int ((W.weak_time 0 le_rfl).1 n) (W.S.nonneg n le_rfl)
    have hi2 := hmul_int hf0_int_E hf0_nn
    have habs_slab : IntegrableOn (fun q : ℝ × (E × E) ↦ |W.S.f n 0 q.2.1 q.2.2 - f₀ q.2.1 q.2.2|)
        (Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E))) volume := by
      have hsub : Integrable (fun p : E × E ↦ |W.S.f n 0 p.1 p.2 - f₀ p.1 p.2|) volume :=
        (((W.weak_time 0 le_rfl).1 n).sub hf0_int_E).abs
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      simpa only [one_mul] using (integrableOn_const (C := (1 : ℝ)) hfinT).mul_prod hsub
    rw [← integral_sub hi1 hi2]
    calc |∫ q in S, _|
        ≤ ∫ q in S, |W.S.f n 0 q.2.1 q.2.2 * charExpFactor (L_n n) 0 q.1 q.2.1 q.2.2 -
            f₀ q.2.1 q.2.2 * charExpFactor (L_n n) 0 q.1 q.2.1 q.2.2| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ q in S, |W.S.f n 0 q.2.1 q.2.2 - f₀ q.2.1 q.2.2| :=
          setIntegral_mono_on (hi1.sub hi2).abs (habs_slab.mono_set hS_slab) hS fun q _ ↦ by
            rw [← sub_mul, abs_mul, abs_of_pos (charExpFactor_pos _ _ _ _ _)]
            exact (mul_le_mul_of_nonneg_left (charExpFactor_le_one (dampedPos_props hB W.S n).2.2.2
              0 q.1 q.2.1 q.2.2) (abs_nonneg _)).trans_eq (mul_one _)
      _ ≤ ∫ q in Set.Ioc 0 T ×ˢ (Set.univ : Set (E × E)),
            |W.S.f n 0 q.2.1 q.2.2 - f₀ q.2.1 q.2.2| :=
          setIntegral_mono_set habs_slab (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Eventually.of_forall hS_slab)
      _ = T * ∫ p : E × E, |W.S.f n 0 p.1 p.2 - f₀ p.1 p.2| := by
          have habs_p : Integrable (fun q : ℝ × (E × E) ↦ |W.S.f n 0 q.2.1 q.2.2 - f₀ q.2.1 q.2.2|)
              ((volume.restrict (Set.Ioc (0 : ℝ) T)).prod volume) := by
            simpa only [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
              Measure.restrict_univ] using habs_slab
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
            integral_prod _ habs_p]
          dsimp only
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hT.le]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa only [add_zero] using hdiff0.add (tendsto_iff_norm_sub_tendsto_zero.mp hT1b))
  rw [Real.norm_eq_abs]
  exact (abs_sub_le _ _ _).trans_eq (by rw [Real.norm_eq_abs])

private lemma ae_tendsto_dampedTestWeight {d : ℕ}
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {T Ry Rv R : ℝ} (hT : 0 < T) (hR : 0 < R)
    {E_M : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hEM_meas : MeasurableSet E_M)
    (hEM_sub : E_M ⊆ Set.Ioc 0 T ×ˢ Metric.closedBall 0 (Ry + T * Rv))
    (hDenom_ae : ∀ᵐ r ∂(volume.prod (volume.prod
        ((volume.prod volume).prod (sphereSurfaceMeasure d)))).restrict
        (Set.Ioc 0 T ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (Ry + T * Rv) ×ˢ
          ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) ×ˢ Set.univ))),
      Tendsto (fun n ↦ (dampedCollisionDenom (W.S.idx n)
          (W.S.f n r.1 r.2.1 r.2.2.1.1) (W.S.f n r.1 r.2.1 r.2.2.1.2)
          (W.S.f n r.1 r.2.1 (elasticPostVel r.2.2.1.1 r.2.2.1.2 r.2.2.2))
          (W.S.f n r.1 r.2.1 (elasticPostVelStar r.2.2.1.1 r.2.2.1.2 r.2.2.2)))⁻¹)
        atTop (𝓝 1))
    (hL_char_int : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
        ∂volume.restrict (Metric.closedBall 0 Ry ×ˢ Metric.closedBall 0 Rv),
      IntegrableOn (fun r ↦ boltzmannLossFreq B (W.fSt r (p.1 + r • p.2)) p.2)
        (Set.Ioc 0 T) volume)
    (hDelta_ae : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
        ∂volume.restrict (Metric.closedBall 0 Ry ×ˢ Metric.closedBall 0 Rv),
      Tendsto (fun n ↦ ∫ r in Set.Ioc 0 T,
          |dampedCollisionLossFreq B (W.S.idx n) (W.S.f n r (p.1 + r • p.2)) p.2 -
            boltzmannLossFreq B (W.fSt r (p.1 + r • p.2)) p.2|) atTop (𝓝 0))
    {S : Set (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))}
    (hS : MeasurableSet S)
    (hS_sub : S ⊆ Set.Ioc 0 T ×ˢ (Metric.closedBall 0 Ry ×ˢ Metric.closedBall 0 Rv)) :
    let E := EuclideanSpace ℝ (Fin d)
    let Ω : Set (E × E) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2}
    let μBox : Measure (((ℝ × E) × (E × E)) × E) :=
      ((volume.restrict E_M).prod ((volume.prod volume).restrict Ω)).prod (sphereSurfaceMeasure d)
    let L_st : ℝ → E → E → ℝ := fun r x w ↦ boltzmannLossFreq B (W.fSt r x) w
    ∀ᵐ r ∂μBox, Tendsto (fun n ↦ if 0 ≤ r.1.1.1 then
        (dampedCollisionDenom (W.S.idx n)
          (W.S.f n r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2))
          (W.S.f n r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2))
          (W.S.f n r.1.1.1 r.1.1.2 r.1.2.1) (W.S.f n r.1.1.1 r.1.1.2 r.1.2.2))⁻¹ *
        charExpTestWeight (dampedLossPos B (W.S.idx n) (W.S.f n)) T S r.1.1.1 r.1.1.2 r.1.2.1
      else 0) atTop (𝓝 (charExpTestWeight L_st T S r.1.1.1 r.1.1.2 r.1.2.1)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Rx := Ry + T * Rv
  let Ω : Set (E × E) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2}
  let T0 := ((ℝ × E) × (E × E)) × E
  let μ0 : Measure T0 :=
    ((volume.prod volume).prod (volume.prod volume)).prod (sphereSurfaceMeasure d)
  let μBox : Measure T0 :=
    ((volume.restrict E_M).prod ((volume.prod volume).restrict Ω)).prod (sphereSurfaceMeasure d)
  let L_st : ℝ → E → E → ℝ := fun r x w ↦ boltzmannLossFreq B (W.fSt r x) w
  let L_n : ℕ → ℝ → E → E → ℝ := fun n ↦ dampedLossPos B (W.S.idx n) (W.S.f n)
  have hμBox_eq : μBox = μ0.restrict ((E_M ×ˢ Ω) ×ˢ Set.univ) := by
    dsimp only [μBox, μ0]
    rw [Measure.volume_eq_prod (α := ℝ) (β := E), Measure.prod_restrict,
      ← Measure.restrict_univ (μ := sphereSurfaceMeasure d), Measure.prod_restrict,
      Measure.restrict_univ]
  have hΩ_sub : Ω ⊆ Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R := fun p hp ↦ by
    have hp' : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2 := hp
    have h1 : ‖p.1‖ ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg ‖p.2‖]
    have h2 : ‖p.2‖ ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg ‖p.1‖]
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg p.1, hR],
      by rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg p.2, hR]⟩
  have hLst_meas : Measurable (fun q : ℝ × (E × E) ↦ L_st q.1 q.2.1 q.2.2) :=
    measurable_boltzmannLossFreq_spacetime hB W.fSt_meas
  have hd_ae : ∀ᵐ r ∂μBox, Tendsto (fun n ↦ (dampedCollisionDenom (W.S.idx n)
      (W.S.f n r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2))
      (W.S.f n r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2))
      (W.S.f n r.1.1.1 r.1.1.2 r.1.2.1) (W.S.f n r.1.1.1 r.1.1.2 r.1.2.2))⁻¹) atTop (𝓝 1) := by
    let eBox : T0 ≃ᵐ ℝ × (E × ((E × E) × E)) :=
      MeasurableEquiv.prodAssoc.trans MeasurableEquiv.prodAssoc
    have heBox_mp : MeasurePreserving eBox μ0
        (volume.prod (volume.prod ((volume.prod volume).prod (sphereSurfaceMeasure d)))) :=
      (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure E) _).comp
        (measurePreserving_prodAssoc (volume.prod volume) (volume.prod volume) _)
    let DomBox : Set (ℝ × (E × ((E × E) × E))) :=
      Set.Ioc 0 T ×ˢ (Metric.closedBall 0 Rx ×ˢ
        ((Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R) ×ˢ Set.univ))
    have hsub : ((E_M ×ˢ Ω) ×ˢ Set.univ : Set T0) ⊆ eBox ⁻¹' DomBox :=
      fun _ hr ↦ ⟨(hEM_sub hr.1.1).1, (hEM_sub hr.1.1).2, hΩ_sub hr.1.2, trivial⟩
    filter_upwards [(Measure.absolutelyContinuous_of_le
        (hμBox_eq ▸ Measure.restrict_mono hsub le_rfl)).ae_le
      ((heBox_mp.restrict_preimage_emb eBox.measurableEmbedding DomBox).quasiMeasurePreserving.ae
        hDenom_ae)] with r hr
    exact hr.congr fun n ↦ by dsimp only [eBox]; rw [dampedCollisionDenom_swap_pairs]; rfl
  let Bad : Set (E × E) := {p ∈ Metric.closedBall 0 Ry ×ˢ Metric.closedBall 0 Rv |
    ¬ (IntegrableOn (fun r' ↦ L_st r' (p.1 + r' • p.2) p.2) (Set.Ioc 0 T) volume ∧
      Tendsto (fun n ↦ ∫ r' in Set.Ioc 0 T,
        |dampedCollisionLossFreq B (W.S.idx n) (W.S.f n r' (p.1 + r' • p.2)) p.2 -
          L_st r' (p.1 + r' • p.2) p.2|) atTop (𝓝 0))}
  have hnotBad_ae : ∀ᵐ r ∂μBox, (r.1.1.2 - r.1.1.1 • r.1.2.1, r.1.2.1) ∉ Bad := by
    have hBad_null : volume Bad = 0 := by
      have hcomb := hL_char_int.and hDelta_ae
      rw [ae_restrict_iff' (measurableSet_closedBall.prod measurableSet_closedBall),
        ae_iff] at hcomb
      exact measure_mono_null (fun p hp ↦ by dsimp only [Bad] at hp; exact fun h ↦ hp.2 (h hp.1))
        hcomb
    let eQV : T0 ≃ᵐ (ℝ × (E × E)) × (E × E) :=
      ((MeasurableEquiv.prodAssoc.symm.trans (MeasurableEquiv.prodAssoc.prodCongr
        (MeasurableEquiv.refl E))).prodCongr (MeasurableEquiv.refl E)).trans
        MeasurableEquiv.prodAssoc
    have heQV_mp : MeasurePreserving eQV μ0
        (volume.prod (volume.prod (sphereSurfaceMeasure d))) := by
      have h1 := (measurePreserving_prodAssoc ((volume : Measure ℝ).prod (volume : Measure E))
        (volume : Measure E) (volume : Measure E)).symm
      have h2 : MeasurePreserving (MeasurableEquiv.prodAssoc.prodCongr (MeasurableEquiv.refl E))
          ((((volume : Measure ℝ).prod (volume : Measure E)).prod (volume : Measure E)).prod
            (volume : Measure E))
          ((volume : Measure (ℝ × (E × E))).prod (volume : Measure E)) := by
        have h2' := (measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure E)
            (volume : Measure E)).prod (MeasurePreserving.id (volume : Measure E))
        have hfn : (⇑(MeasurableEquiv.prodAssoc.prodCongr (MeasurableEquiv.refl E)) :
            (((ℝ × E) × E) × E) → ((ℝ × (E × E)) × E)) =
            Prod.map (⇑(MeasurableEquiv.prodAssoc : (ℝ × E) × E ≃ᵐ ℝ × (E × E))) id := by
          ext ⟨⟨⟨t, x⟩, v⟩, w⟩ <;> rfl
        rw [hfn]
        simpa only [Measure.volume_eq_prod] using h2'
      exact (measurePreserving_prodAssoc (volume : Measure (ℝ × (E × E))) (volume : Measure E)
        (sphereSurfaceMeasure d)).comp
        ((h2.comp h1).prod (MeasurePreserving.id (sphereSurfaceMeasure d)))
    have hBadQ : volume ((galileanSpacetimeEquiv d).symm ⁻¹' (Set.univ ×ˢ Bad)) = 0 := by
      rw [(measurePreserving_galileanSpacetime d).symm.measure_preimage_emb
        (galileanSpacetimeEquiv d).symm.measurableEmbedding, Measure.volume_eq_prod,
        Measure.prod_prod, hBad_null, mul_zero]
    have h0 : ∀ᵐ q : ℝ × (E × E) ∂volume, q ∉ (galileanSpacetimeEquiv d).symm ⁻¹'
        (Set.univ ×ˢ Bad) := by
      rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hBadQ
    rw [hμBox_eq]
    exact (ae_restrict_of_ae (heQV_mp.quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.ae h0))).mono fun r hr hmem ↦ hr ⟨trivial, hmem⟩
  filter_upwards [hd_ae, hnotBad_ae, Measure.quasiMeasurePreserving_fst.ae
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hEM_meas))] with r hrd hnb hrEM
  have hs_pos : 0 < r.1.1.1 := (hEM_sub hrEM).1.1
  have hΦ_lim : Tendsto (fun n ↦ charExpTestWeight (L_n n) T S r.1.1.1 r.1.1.2 r.1.2.1) atTop
      (𝓝 (charExpTestWeight L_st T S r.1.1.1 r.1.1.2 r.1.2.1)) := by
    let y0 : E := r.1.1.2 - r.1.1.1 • r.1.2.1
    by_cases hp : (y0, r.1.2.1) ∈ Metric.closedBall (0 : E) Ry ×ˢ Metric.closedBall (0 : E) Rv
    · have hgood : IntegrableOn (fun r' ↦ L_st r' (y0 + r' • r.1.2.1) r.1.2.1) (Set.Ioc 0 T)
            volume ∧
          Tendsto (fun n ↦ ∫ r' in Set.Ioc 0 T, |dampedCollisionLossFreq B (W.S.idx n)
            (W.S.f n r' (y0 + r' • r.1.2.1)) r.1.2.1 -
            L_st r' (y0 + r' • r.1.2.1) r.1.2.1|) atTop (𝓝 0) :=
        by_contra fun hnot ↦ hnb ⟨hp, hnot⟩
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa only [mul_zero] using hgood.2.const_mul T)
      rw [Real.norm_eq_abs]
      have hstep := abs_charExpTestWeight_sub_le (L₁ := L_n n) (L₂ := L_st)
        (dampedPos_props hB W.S n).2.1 hLst_meas (dampedPos_props hB W.S n).2.2.2
        (fun _ _ _ ↦ boltzmannLossFreq_nonneg hB (W.fSt_nn _ _) _) hT hS
        (dampedLossPos_char_integrableOn hB W.S n T (y0, r.1.2.1)) hgood.1
      exact hstep.trans_eq (congrArg (T * ·) (setIntegral_congr_fun measurableSet_Ioc
        fun r' hr' ↦ by simp only [L_n, dampedLossPos, hr'.1.le, ↓reduceIte]; rfl))
    · have hzero : ∀ (L : ℝ → E → E → ℝ),
          charExpTestWeight L T S r.1.1.1 r.1.1.2 r.1.2.1 = 0 := fun L ↦ by
        dsimp only [charExpTestWeight]; split_ifs
        · have h0 : ∀ t : ℝ, S.indicator (fun _ ↦ (1 : ℝ)) (t, (y0, r.1.2.1)) = 0 := fun t ↦ by
            have hnot : (t, (y0, r.1.2.1)) ∉ S := fun hm ↦ hp (hS_sub hm).2
            exact indicator_of_notMem hnot (fun _ ↦ (1 : ℝ))
          rw [setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by rw [h0 t, zero_mul],
            integral_zero]
        · rfl
      rw [show (fun n ↦ charExpTestWeight (L_n n) T S r.1.1.1 r.1.1.2 r.1.2.1) = fun _ ↦ 0 from
          funext fun n ↦ hzero (L_n n), hzero L_st]
      exact tendsto_const_nhds
  have hmul := hrd.mul hΦ_lim; rw [one_mul] at hmul
  exact hmul.congr fun n ↦ by simp only [hs_pos.le, ↓reduceIte]; rfl

/-- Weak $L^1$ good-set supersolution inequality on `E_M × Ω` with truncated kernel `B_k`. -/
theorem supersol_goodSet_le {d : ℕ} (hd : 1 ≤ d)
    {B f₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hB : IsBoltzmannCollisionKernel B) (W : WeakBoltzmannLimit B f₀)
    {T Ry Rv R M : ℝ} (hT : 0 < T) (hRy : 0 < Ry) (hRv : 0 < Rv) (hR : 0 < R) (hM : 0 ≤ M)
    {E_M : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hEM_meas : MeasurableSet E_M)
    (hEM_sub : E_M ⊆ Set.Ioc 0 T ×ˢ Metric.closedBall 0 (Ry + T * Rv))
    (hρ_n_le : ∀ n, ∀ z ∈ E_M, (∫ v, W.S.f n z.1 z.2 v) ≤ M)
    (hρ_st_le : ∀ z ∈ E_M, (∫ v, W.fSt z.1 z.2 v) ≤ M)
    (hDenom_ae : ∀ᵐ r ∂(volume.prod (volume.prod
        ((volume.prod volume).prod (sphereSurfaceMeasure d)))).restrict
        (Set.Ioc 0 T ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (Ry + T * Rv) ×ˢ
          ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) ×ˢ Set.univ))),
      Tendsto (fun n ↦ (dampedCollisionDenom (W.S.idx n)
          (W.S.f n r.1 r.2.1 r.2.2.1.1) (W.S.f n r.1 r.2.1 r.2.2.1.2)
          (W.S.f n r.1 r.2.1 (elasticPostVel r.2.2.1.1 r.2.2.1.2 r.2.2.2))
          (W.S.f n r.1 r.2.1 (elasticPostVelStar r.2.2.1.1 r.2.2.1.2 r.2.2.2)))⁻¹)
        atTop (𝓝 1))
    (hDelta_ae : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
        ∂volume.restrict (Metric.closedBall 0 Ry ×ˢ Metric.closedBall 0 Rv),
      Tendsto (fun n ↦ ∫ r in Set.Ioc 0 T,
          |dampedCollisionLossFreq B (W.S.idx n) (W.S.f n r (p.1 + r • p.2)) p.2 -
            boltzmannLossFreq B (W.fSt r (p.1 + r • p.2)) p.2|) atTop (𝓝 0))
    {S : Set (ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))}
    (hS : MeasurableSet S)
    (hS_sub : S ⊆ Set.Ioc 0 T ×ˢ (Metric.closedBall 0 Ry ×ˢ Metric.closedBall 0 Rv))
    (k : ℕ) :
    let E := EuclideanSpace ℝ (Fin d)
    let Ω : Set (E × E) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2}
    let μBox : Measure (((ℝ × E) × (E × E)) × E) :=
      ((volume.restrict E_M).prod ((volume.prod volume).restrict Ω)).prod (sphereSurfaceMeasure d)
    let L_st : ℝ → E → E → ℝ := fun r x w ↦ boltzmannLossFreq B (W.fSt r x) w
    (∫ q in S, f₀ q.2.1 q.2.2 * charExpFactor L_st 0 q.1 q.2.1 q.2.2) +
    (∫ r, (W.fSt r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
        W.fSt r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) *
        (truncBoltzmannKernel B k (r.1.2.1 - r.1.2.2) r.2 *
          charExpTestWeight L_st T S r.1.1.1 r.1.1.2 r.1.2.1) ∂μBox) ≤
    ∫ q in S, W.fSt q.1 (q.2.1 + q.1 • q.2.2) q.2.2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let Rx := Ry + T * Rv
  let Ω : Set (E × E) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≤ R ^ 2}
  let T0 := ((ℝ × E) × (E × E)) × E
  let μBox : Measure T0 :=
    ((volume.restrict E_M).prod ((volume.prod volume).restrict Ω)).prod (sphereSurfaceMeasure d)
  let L_st : ℝ → E → E → ℝ := fun r x w ↦ boltzmannLossFreq B (W.fSt r x) w
  let L_n : ℕ → ℝ → E → E → ℝ := fun n ↦ dampedLossPos B (W.S.idx n) (W.S.f n)
  have hRx : 0 < Rx := by dsimp only [Rx]; nlinarith
  have hLst_meas : Measurable (fun q : ℝ × (E × E) ↦ L_st q.1 q.2.1 q.2.2) :=
    measurable_boltzmannLossFreq_spacetime hB W.fSt_meas
  have hL_char_int : ∀ᵐ p : E × E ∂volume.restrict
      (Metric.closedBall 0 Ry ×ˢ Metric.closedBall 0 Rv),
      IntegrableOn (fun r ↦ L_st r (p.1 + r • p.2) p.2) (Set.Ioc 0 T) volume :=
    (ae_restrict_of_ae (ae_locallyIntegrableOn_char_Ici
      (weakBoltzmannLimit_lossFreq_locallyIntegrableOn hB W))).mono fun p hp ↦
      (hp.integrableOn_compact_subset Set.Icc_subset_Ici_self isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self
  obtain ⟨_, hw_post⟩ := weakBoltzmannLimit_goodSet_tensor_weakL1 hd hB W hT hRx hR hM
    hEM_meas hEM_sub hρ_n_le hρ_st_le
  let w : ℕ → T0 → ℝ := fun n r ↦ if 0 ≤ r.1.1.1 then
    (dampedCollisionDenom (W.S.idx n)
      (W.S.f n r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2))
      (W.S.f n r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2))
      (W.S.f n r.1.1.1 r.1.1.2 r.1.2.1) (W.S.f n r.1.1.1 r.1.1.2 r.1.2.2))⁻¹ *
    charExpTestWeight (L_n n) T S r.1.1.1 r.1.1.2 r.1.2.1 else 0
  have hw_meas : ∀ n, Measurable (w n) := fun n ↦ Measurable.ite
    (measurableSet_le measurable_const (measurable_fst.comp (measurable_fst.comp measurable_fst)))
    ((measurable_dampedCollisionDenom_box (W.S.idx n) (W.S.meas n)).inv.mul
      ((measurable_charExpTestWeight (dampedPos_props hB W.S n).2.1 T hS).comp
        (by fun_prop : Continuous fun r : T0 ↦ (r.1.1.1, (r.1.1.2, r.1.2.1))).measurable))
    measurable_const
  have hw_bds : (∀ n r, 0 ≤ w n r) ∧ (∀ n r, w n r ≤ T) := ⟨fun n r ↦ by
    dsimp only [w]; split_ifs with h
    · exact mul_nonneg (inv_nonneg.mpr (dampedCollisionDenom_pos _ (W.S.nonneg n h _ _)
        (W.S.nonneg n h _ _) (W.S.nonneg n h _ _) (W.S.nonneg n h _ _)).le)
        (charExpTestWeight_bounds (dampedPos_props hB W.S n).2.2.2 hT S hS
          (dampedPos_props hB W.S n).2.1 _ _ _).1
    · exact le_rfl, fun n r ↦ by
    dsimp only [w]; split_ifs with h
    · have h2 := charExpTestWeight_bounds (dampedPos_props hB W.S n).2.2.2 hT S hS
        (dampedPos_props hB W.S n).2.1 r.1.1.1 r.1.1.2 r.1.2.1
      exact (mul_le_mul (inv_le_one_of_one_le₀ (one_le_dampedCollisionDenom (W.S.idx n)
        (W.S.nonneg n h _ _) (W.S.nonneg n h _ _) (W.S.nonneg n h _ _) (W.S.nonneg n h _ _)))
        h2.2 h2.1 zero_le_one).trans_eq (one_mul T)
    · exact hT.le⟩
  obtain ⟨hh_meas, hh_bds, hh_le, hh_lim⟩ := runningInf_props hw_meas hw_bds.1 hw_bds.2
  have hw_ae := ae_tendsto_dampedTestWeight hB W hT hR hEM_meas hEM_sub hDenom_ae hL_char_int
    hDelta_ae hS hS_sub
  have hT1_lim := tendsto_init_charExpFactor hB W hT hL_char_int hDelta_ae hS hS_sub
  have hRHS_lim := tendsto_galilean_setIntegral W hT hS
    (hS_sub.trans (Set.prod_mono Subset.rfl (Set.subset_univ _)))
  have hstep_j : ∀ j : ℕ,
      (∫ q in S, f₀ q.2.1 q.2.2 * charExpFactor L_st 0 q.1 q.2.1 q.2.2) +
      (∫ r, (W.fSt r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
          W.fSt r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) *
          (truncBoltzmannKernel B k (r.1.2.1 - r.1.2.2) r.2 * runningInf w j r) ∂μBox) ≤
      ∫ q in S, W.fSt q.1 (q.2.1 + q.1 • q.2.2) q.2.2 := fun j ↦ by
    have hT2_lim := hw_post.2.2
      (fun r : T0 ↦ truncBoltzmannKernel B k (r.1.2.1 - r.1.2.2) r.2 * runningInf w j r)
      ((measurable_truncBoltzmannKernel_comp hB.measurable k
        (by fun_prop : Continuous fun r : T0 ↦ r.1.2.1 - r.1.2.2).measurable measurable_snd).mul
        (hh_meas j)).aestronglyMeasurable
      ⟨((k : ℝ) + 1) * T, Eventually.of_forall fun r ↦ by
        rw [abs_of_nonneg (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg k _ _) (hh_bds j r).1)]
        exact mul_le_mul (truncBoltzmannKernel_le_cast k _ _) (hh_bds j r).2 (hh_bds j r).1
          (by positivity)⟩
    refine le_of_tendsto_of_tendsto (hT1_lim.add hT2_lim) hRHS_lim
      (eventually_atTop.mpr ⟨max k j, fun n hn ↦ dampedApprox_goodSet_le hB W hT hEM_meas hEM_sub
        hS hS_sub ((le_max_left k j).trans hn) (fun r ↦ (hh_bds j r).1) (fun r hrEM ↦ by
          have h1 := hh_le j n r ((le_max_right k j).trans hn)
          dsimp only [w] at h1; simpa only [(hEM_sub hrEM).1.1.le, ↓reduceIte] using h1)⟩)
  have hT2_j : Tendsto (fun j ↦ ∫ r,
      (W.fSt r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
        W.fSt r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) *
        (truncBoltzmannKernel B k (r.1.2.1 - r.1.2.2) r.2 * runningInf w j r) ∂μBox) atTop
      (𝓝 (∫ r, (W.fSt r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
        W.fSt r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)) *
        (truncBoltzmannKernel B k (r.1.2.1 - r.1.2.2) r.2 *
          charExpTestWeight L_st T S r.1.1.1 r.1.1.2 r.1.2.1) ∂μBox)) :=
    tendsto_integral_of_dominated_convergence
      (bound := fun r : T0 ↦ (((k : ℝ) + 1) * T) *
        (W.fSt r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
          W.fSt r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2)))
      (fun j ↦ hw_post.2.1.aestronglyMeasurable.mul
        ((measurable_truncBoltzmannKernel_comp hB.measurable k
          (by fun_prop : Continuous fun r : T0 ↦ r.1.2.1 - r.1.2.2).measurable measurable_snd).mul
          (hh_meas j)).aestronglyMeasurable)
      (hw_post.2.1.const_mul (((k : ℝ) + 1) * T))
      (fun j ↦ Eventually.of_forall fun r ↦ by
        have h1_nn : 0 ≤ W.fSt r.1.1.1 r.1.1.2 (elasticPostVel r.1.2.1 r.1.2.2 r.2) *
            W.fSt r.1.1.1 r.1.1.2 (elasticPostVelStar r.1.2.1 r.1.2.2 r.2) :=
          mul_nonneg (W.fSt_nn r.1.1.1 r.1.1.2 _) (W.fSt_nn r.1.1.1 r.1.1.2 _)
        rw [Real.norm_of_nonneg (mul_nonneg h1_nn
          (mul_nonneg (truncBoltzmannKernel_nonneg hB.nonneg k _ _) (hh_bds j r).1)),
          mul_comm (((k : ℝ) + 1) * T)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (truncBoltzmannKernel_le_cast k _ _)
          (hh_bds j r).2 (hh_bds j r).1 (by positivity)) h1_nn)
      (hw_ae.mono fun r hr ↦
        ((hh_lim r _ (charExpTestWeight_bounds (fun _ _ _ ↦ boltzmannLossFreq_nonneg hB
          (W.fSt_nn _ _) _) hT S hS hLst_meas _ _ _).1 hr).const_mul _).const_mul _)
  exact le_of_tendsto (tendsto_const_nhds.add hT2_j) (Eventually.of_forall hstep_j)

end SupersolWeakLimit

end MeasureTheory
