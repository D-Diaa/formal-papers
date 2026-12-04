module

public import PaperLib.Probability.SpinGlassConformalKPZ.ParisiCDF

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Strict Convexity of the Parisi Functional and Minimizer Uniqueness

Establishes Auffinger–Chen strict convexity of `parisiFunctional β h` via a two-shift
Cameron–Martin argument on the optimal dyadic control representation when
`0 < pSpinCovSeries β 1`, and deduces existence and uniqueness under standard Lean axioms
(`existsUnique_parisiMinimizer_pure`).
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section StrictConvexity

private lemma continuous_parisiCtrlPathState {β : ℕ → ℝ} (ζ : ParisiMeasure) (n : ℕ)
    {U : (k : ℕ) → (Fin k → ℝ) → ℝ} (hUc : ∀ k, Continuous (U k)) :
    ∀ (m r : ℕ), Continuous (fun p : (Fin r → ℝ) × ℝ × (Fin m → ℝ) ↦
      parisiCtrlPathState β ζ n U m r p.1 p.2.1 p.2.2) := by
  intro m
  induction m with
  | zero => intro r; exact continuous_fst.comp continuous_snd
  | succ m ih =>
    intro r
    have hsnoc : Continuous (fun p : (Fin r → ℝ) × ℝ × (Fin (m + 1) → ℝ) ↦
        Fin.snoc (α := fun _ ↦ ℝ) p.1 (p.2.2 0)) := by
      refine continuous_pi fun i ↦ ?_
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]
        exact (continuous_apply 0).comp (continuous_snd.comp continuous_snd)
      · simp only [Fin.snoc_castSucc]
        exact (continuous_apply j).comp continuous_fst
    have htail : Continuous (fun p : (Fin r → ℝ) × ℝ × (Fin (m + 1) → ℝ) ↦
        Fin.tail p.2.2) :=
      continuous_pi fun i ↦ (continuous_apply i.succ).comp (continuous_snd.comp continuous_snd)
    let qR : ℝ := (r : ℝ) / (2 : ℝ) ^ n
    let qNext : ℝ := ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
    let v : ℝ := pSpinCovDeriv β qNext - pSpinCovDeriv β qR
    have h1 : Continuous (fun p : (Fin r → ℝ) × ℝ × (Fin (m + 1) → ℝ) ↦ p.2.1) :=
      continuous_fst.comp continuous_snd
    have h2 : Continuous (fun p : (Fin r → ℝ) × ℝ × (Fin (m + 1) → ℝ) ↦ p.2.2 0) :=
      (continuous_apply (0 : Fin (m + 1))).comp (continuous_snd.comp continuous_snd)
    have h3 : Continuous (fun p : (Fin r → ℝ) × ℝ × (Fin (m + 1) → ℝ) ↦ U r p.1) :=
      (hUc r).comp continuous_fst
    have hx' : Continuous (fun p : (Fin r → ℝ) × ℝ × (Fin (m + 1) → ℝ) ↦
        p.2.1 + p.2.2 0 * Real.sqrt v + parisiCDF ζ qR * v * U r p.1) :=
      (h1.add (h2.mul continuous_const)).add (continuous_const.mul h3)
    exact (ih (r + 1)).comp (hsnoc.prodMk (hx'.prodMk htail))

private lemma parisiPenalty_convexComb {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    {a b : ℝ≥0∞} (hab : a + b = 1) (ζ₀ ζ₁ : ParisiMeasure) :
    (∫ t in Set.Icc (0 : ℝ) 1, t * pSpinCovSecondDeriv β t *
        parisiCDF (ProbabilityMeasure.convexComb hab ζ₀ ζ₁) t) =
      a.toReal * (∫ t in Set.Icc (0 : ℝ) 1,
          t * pSpinCovSecondDeriv β t * parisiCDF ζ₀ t) +
        b.toReal * (∫ t in Set.Icc (0 : ℝ) 1,
          t * pSpinCovSecondDeriv β t * parisiCDF ζ₁ t) := by
  have ha_top : a ≠ ⊤ := by intro h0; rw [h0, top_add] at hab; exact ENNReal.top_ne_one hab
  have hb_top : b ≠ ⊤ := by intro h0; rw [h0, add_top] at hab; exact ENNReal.top_ne_one hab
  let ζ := ProbabilityMeasure.convexComb hab ζ₀ ζ₁
  rw [integral_Icc_mul_parisiCDF_eq hβ ζ, integral_Icc_mul_parisiCDF_eq hβ ζ₀,
    integral_Icc_mul_parisiCDF_eq hβ ζ₁]
  have hθ_on : ContinuousOn (pSpinCovTheta β) (Set.Icc (-1 : ℝ) 1) :=
    (continuousOn_id.mul (continuousOn_pSpinCovDeriv hβ)).sub (continuousOn_pSpinCovSeries hβ)
  have hcont : Continuous (fun q : Set.Icc (0 : ℝ) 1 ↦
      pSpinCovTheta β 1 - pSpinCovTheta β (q : ℝ)) :=
    continuous_const.sub (continuousOn_iff_continuous_domRestrict.mp
      (hθ_on.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)))
  let g : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨_, hcont⟩
  have hg_eq : (fun q : Set.Icc (0 : ℝ) 1 ↦ pSpinCovTheta β 1 - pSpinCovTheta β (q : ℝ)) =
      (⇑g : Set.Icc (0 : ℝ) 1 → ℝ) :=
    (funext (BoundedContinuousFunction.mkOfCompact_apply ⟨_, hcont⟩)).symm
  have hi0 : Integrable (⇑g) (ζ₀ : Measure (Set.Icc (0 : ℝ) 1)) :=
    g.integrable (μ := (ζ₀ : Measure (Set.Icc (0 : ℝ) 1)))
  have hi1 : Integrable (⇑g) (ζ₁ : Measure (Set.Icc (0 : ℝ) 1)) :=
    g.integrable (μ := (ζ₁ : Measure (Set.Icc (0 : ℝ) 1)))
  rw [hg_eq, ProbabilityMeasure.toMeasure_convexComb,
    integral_add_measure (hi0.smul_measure ha_top) (hi1.smul_measure hb_top),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul]

private lemma tendsto_measureReal_gap_event {β : ℕ → ℝ} (hβ : IsAdmissiblePSpinWeights β)
    (h : ℝ) {a b : ℝ≥0∞} (hab : a + b = 1) (ha : 0 < a) (hb : 0 < b)
    (ζ₀ ζ₁ : ParisiMeasure)
    (hle : a.toReal * parisiFunctional β h ζ₀ + b.toReal * parisiFunctional β h ζ₁ ≤
      parisiFunctional β h (ProbabilityMeasure.convexComb hab ζ₀ ζ₁))
    {R κ : ℝ} (hR : 0 ≤ R) (hκ : 0 < κ) :
    Tendsto (fun n : ℕ ↦
      let ζ := ProbabilityMeasure.convexComb hab ζ₀ ζ₁
      let U := parisiOptCtrl β ζ n h
      let X₀ : (Fin (2 ^ n) → ℝ) → ℝ := fun w ↦
        parisiCtrlPathState β ζ₀ n U (2 ^ n) 0 Fin.elim0 h w
      let X₁ : (Fin (2 ^ n) → ℝ) → ℝ := fun w ↦
        parisiCtrlPathState β ζ₁ n U (2 ^ n) 0 Fin.elim0 h w
      (Measure.pi fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1).real
        {w | |X₀ w| ≤ R ∧ |X₁ w| ≤ R ∧ κ ≤ |X₀ w - X₁ w|}) atTop (𝓝 0) := by
  have ha_top : a ≠ ⊤ := by intro h0; rw [h0, top_add] at hab; exact ENNReal.top_ne_one hab
  have hb_top : b ≠ ⊤ := by intro h0; rw [h0, add_top] at hab; exact ENNReal.top_ne_one hab
  have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha.ne' ha_top
  have hb_pos : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hb_top
  have hab_real : a.toReal + b.toReal = 1 := by
    rw [← ENNReal.toReal_add ha_top hb_top, hab, ENNReal.toReal_one]
  let ζ := ProbabilityMeasure.convexComb hab ζ₀ ζ₁
  have hinit_le : a.toReal * parisiInit β ζ₀ h + b.toReal * parisiInit β ζ₁ h -
      parisiInit β ζ h ≤ 0 := by
    have hpen := parisiPenalty_convexComb hβ hab ζ₀ ζ₁
    simp only [parisiFunctional_def] at hle
    change a.toReal * (parisiInit β ζ₀ h - (1 / 2 : ℝ) * _) +
        b.toReal * (parisiInit β ζ₁ h - (1 / 2 : ℝ) * _) ≤
      parisiInit β ζ h - (1 / 2 : ℝ) * _ at hle
    rw [hpen] at hle
    linarith
  let c₀ : ℝ := (1 / 2 : ℝ) * a.toReal * b.toReal * (1 / Real.cosh R ^ 2) * κ ^ 2
  have hc₀ : 0 < c₀ := by positivity
  let err : ℕ → ℝ := fun n ↦
    a.toReal * parisiDyadicInit β ζ₀ n h + b.toReal * parisiDyadicInit β ζ₁ n h -
      parisiDyadicInit β ζ n h +
      parisiControlErrConst * (pSpinCovSecondDeriv β 1 * pSpinCovDeriv β 1) * (1 / 2 : ℝ) ^ n
  have herr_lim : Tendsto err atTop (𝓝 (a.toReal * parisiInit β ζ₀ h +
      b.toReal * parisiInit β ζ₁ h - parisiInit β ζ h)) := by
    have hlim₀ := tendsto_parisiDyadicInitGen hβ ζ₀ h
    have hlim₁ := tendsto_parisiDyadicInitGen hβ ζ₁ h
    have hlim := tendsto_parisiDyadicInitGen hβ ζ h
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    simpa only [err, mul_zero, add_zero] using
      (((hlim₀.const_mul a.toReal).add (hlim₁.const_mul b.toReal)).sub hlim).add
        (hpow.const_mul (parisiControlErrConst * (pSpinCovSecondDeriv β 1 * pSpinCovDeriv β 1)))
  have hle_bound : ∀ᶠ n : ℕ in atTop,
      c₀ * (Measure.pi fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1).real
        {w |
          |parisiCtrlPathState β ζ₀ n (parisiOptCtrl β ζ n h)
              (2 ^ n) 0 Fin.elim0 h w| ≤ R ∧
          |parisiCtrlPathState β ζ₁ n (parisiOptCtrl β ζ n h)
              (2 ^ n) 0 Fin.elim0 h w| ≤ R ∧
          κ ≤ |parisiCtrlPathState β ζ₀ n (parisiOptCtrl β ζ n h) (2 ^ n) 0 Fin.elim0 h w -
            parisiCtrlPathState β ζ₁ n (parisiOptCtrl β ζ n h) (2 ^ n) 0 Fin.elim0 h w|} ≤
        err n := by
    refine ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop
      (8 * pSpinCovSecondDeriv β 1)).mono fun n hn ↦ ?_
    let U := parisiOptCtrl β ζ n h
    let μn : Measure (Fin (2 ^ n) → ℝ) := Measure.pi fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1
    have hUc := continuous_parisiOptCtrl hβ ζ n h
    have hUb := abs_parisiOptCtrl_le_one hβ ζ n h
    have hopt := parisiDyadicInit_le_parisiCtrlValue_opt hβ ζ hn h
    have hle₀ := parisiCtrlValue_le_parisiDyadicInit hβ ζ₀ n hUc hUb h
    have hle₁ := parisiCtrlValue_le_parisiDyadicInit hβ ζ₁ n hUc hUb h
    have hpi := parisiCtrlValue_eq_integral_pi hβ ζ n hUc hUb (2 ^ n) 0 (by omega) Fin.elim0 h
    have hpi₀ :=
      parisiCtrlValue_eq_integral_pi hβ ζ₀ n hUc hUb (2 ^ n) 0 (by omega) Fin.elim0 h
    have hpi₁ :=
      parisiCtrlValue_eq_integral_pi hβ ζ₁ n hUc hUb (2 ^ n) 0 (by omega) Fin.elim0 h
    have hint := integrable_parisiCtrlPayoff hβ ζ n hUc hUb (r := 0) (m := 2 ^ n) (by omega)
      Fin.elim0 h
    have hint₀ := integrable_parisiCtrlPayoff hβ ζ₀ n hUc hUb (r := 0) (m := 2 ^ n) (by omega)
      Fin.elim0 h
    have hint₁ := integrable_parisiCtrlPayoff hβ ζ₁ n hUc hUb (r := 0) (m := 2 ^ n) (by omega)
      Fin.elim0 h
    let X₀ : (Fin (2 ^ n) → ℝ) → ℝ :=
      fun w ↦ parisiCtrlPathState β ζ₀ n U (2 ^ n) 0 Fin.elim0 h w
    let X₁ : (Fin (2 ^ n) → ℝ) → ℝ :=
      fun w ↦ parisiCtrlPathState β ζ₁ n U (2 ^ n) 0 Fin.elim0 h w
    have hX₀c : Continuous X₀ :=
      (continuous_parisiCtrlPathState ζ₀ n hUc (2 ^ n) 0).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hX₁c : Continuous X₁ :=
      (continuous_parisiCtrlPathState ζ₁ n hUc (2 ^ n) 0).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    let E : Set (Fin (2 ^ n) → ℝ) :=
      {w | |X₀ w| ≤ R ∧ |X₁ w| ≤ R ∧ κ ≤ |X₀ w - X₁ w|}
    have hEm : MeasurableSet E :=
      ((isClosed_le hX₀c.abs continuous_const).inter
        ((isClosed_le hX₁c.abs continuous_const).inter
          (isClosed_le continuous_const (hX₀c.sub hX₁c).abs))).measurableSet
    let gap : (Fin (2 ^ n) → ℝ) → ℝ := fun w ↦
      a.toReal * parisiCtrlPayoff β ζ₀ n U (2 ^ n) 0 Fin.elim0 h w +
        b.toReal * parisiCtrlPayoff β ζ₁ n U (2 ^ n) 0 Fin.elim0 h w -
        parisiCtrlPayoff β ζ n U (2 ^ n) 0 Fin.elim0 h w
    have hgap_eq : ∀ w, gap w = a.toReal * parisiTerminal (X₀ w) +
        b.toReal * parisiTerminal (X₁ w) -
        parisiTerminal (a.toReal * X₀ w + b.toReal * X₁ w) := by
      intro w
      dsimp only [gap]; simp_rw [parisiCtrlPayoff_def]
      rw [parisiCtrlPathState_convexComb hab ζ₀ ζ₁ n U (2 ^ n) 0 Fin.elim0 h w,
        parisiCtrlPenalty_convexComb hab ζ₀ ζ₁ n U (2 ^ n) 0 Fin.elim0 w]
      change a.toReal * (parisiTerminal (X₀ w) - _) + b.toReal * (parisiTerminal (X₁ w) - _) -
        (parisiTerminal (a.toReal * X₀ w + b.toReal * X₁ w) - (a.toReal * _ + b.toReal * _)) = _
      ring
    have hgap_nn : ∀ w, 0 ≤ gap w := fun w ↦ by
      rw [hgap_eq w]
      have hTc := convexOn_parisiTerminal.2 (Set.mem_univ (X₀ w)) (Set.mem_univ (X₁ w))
        ha_pos.le hb_pos.le hab_real
      simp only [smul_eq_mul] at hTc
      linarith
    have hgap_ind : ∀ w, Set.indicator E (fun _ ↦ c₀) w ≤ gap w := fun w ↦ by
      dsimp only [Set.indicator]
      split_ifs with hw
      · rw [hgap_eq w]
        have hlow := parisiTerminal_convex_gap_lower hR ha_pos.le hb_pos.le hab_real hw.1 hw.2.1
        have hsq : κ ^ 2 ≤ (X₀ w - X₁ w) ^ 2 := by
          rw [← sq_abs (X₀ w - X₁ w)]
          exact pow_le_pow_left₀ hκ.le hw.2.2 2
        calc c₀ = (1 / 2 : ℝ) * a.toReal * b.toReal * (1 / Real.cosh R ^ 2) * κ ^ 2 := rfl
          _ ≤ (1 / 2 : ℝ) * a.toReal * b.toReal * (1 / Real.cosh R ^ 2) *
              (X₀ w - X₁ w) ^ 2 := by gcongr
          _ ≤ _ := hlow
      · exact hgap_nn w
    have hgap_int : Integrable gap μn :=
      ((hint₀.const_mul a.toReal).add (hint₁.const_mul b.toReal)).sub hint
    have hind_int : Integrable (Set.indicator E (fun _ ↦ c₀)) μn :=
      (integrable_const c₀).indicator hEm
    have hmono := integral_mono hind_int hgap_int hgap_ind
    rw [integral_indicator hEm, setIntegral_const, smul_eq_mul, mul_comm] at hmono
    have hgap_val : ∫ w, gap w ∂μn =
        a.toReal * parisiCtrlValue β ζ₀ n U (2 ^ n) 0 Fin.elim0 h +
          b.toReal * parisiCtrlValue β ζ₁ n U (2 ^ n) 0 Fin.elim0 h -
          parisiCtrlValue β ζ n U (2 ^ n) 0 Fin.elim0 h := by
      dsimp only [gap]
      rw [integral_sub
          (f := fun w ↦
            a.toReal * parisiCtrlPayoff β ζ₀ n U (2 ^ n) 0 Fin.elim0 h w +
            b.toReal * parisiCtrlPayoff β ζ₁ n U (2 ^ n) 0 Fin.elim0 h w)
          (g := fun w ↦ parisiCtrlPayoff β ζ n U (2 ^ n) 0 Fin.elim0 h w)
          ((hint₀.const_mul a.toReal).add (hint₁.const_mul b.toReal)) hint,
        integral_add
          (f := fun w ↦ a.toReal * parisiCtrlPayoff β ζ₀ n U (2 ^ n) 0 Fin.elim0 h w)
          (g := fun w ↦ b.toReal * parisiCtrlPayoff β ζ₁ n U (2 ^ n) 0 Fin.elim0 h w)
          (hint₀.const_mul a.toReal) (hint₁.const_mul b.toReal),
        integral_const_mul, integral_const_mul, ← hpi, ← hpi₀, ← hpi₁]
    rw [hgap_val] at hmono
    have hm₀ := mul_le_mul_of_nonneg_left hle₀ ha_pos.le
    have hm₁ := mul_le_mul_of_nonneg_left hle₁ hb_pos.le
    dsimp only [err, U]
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.1 herr_lim).2 (c₀ * ε)
    (by linarith [mul_pos hc₀ hε]))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hle_bound
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
  have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
  have hlt : c₀ * (Measure.pi fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1).real _ < c₀ * ε :=
    h2.trans_lt h1
  have hdiv : (Measure.pi fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1).real _ < ε :=
    lt_of_mul_lt_mul_left hlt hc₀.le
  simpa [Real.dist_eq, abs_of_nonneg MeasureTheory.measureReal_nonneg] using hdiv

private lemma sum_ite_v_eq {β : ℕ → ℝ} (n : ℕ) (k_lo k_hi : ℕ)
    (hle : k_lo ≤ k_hi) (hhi : k_hi ≤ 2 ^ n) :
    (∑ i : Fin (2 ^ n), if k_lo ≤ (i : ℕ) ∧ (i : ℕ) < k_hi then
        pSpinCovDeriv β (((i + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) -
          pSpinCovDeriv β ((i : ℝ) / ((2 ^ n : ℕ) : ℝ)) else 0) =
      pSpinCovDeriv β ((k_hi : ℝ) / ((2 ^ n : ℕ) : ℝ)) -
        pSpinCovDeriv β ((k_lo : ℝ) / ((2 ^ n : ℕ) : ℝ)) := by
  induction k_hi with
  | zero =>
    have hk0 : k_lo = 0 := by omega
    subst hk0
    simp
  | succ k ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp only [sub_self]
      exact Finset.sum_eq_zero fun i _ ↦ by
        have hnot : ¬ (k + 1 ≤ (i : ℕ) ∧ (i : ℕ) < k + 1) := fun h ↦ by omega
        simp only [hnot, ↓reduceIte]
    · have ihk := ih (by omega) (Nat.le_of_lt hhi)
      have hsplit : (∑ i : Fin (2 ^ n), if k_lo ≤ (i : ℕ) ∧ (i : ℕ) < k + 1 then
            pSpinCovDeriv β (((i + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) -
              pSpinCovDeriv β ((i : ℝ) / ((2 ^ n : ℕ) : ℝ)) else 0) =
          (∑ i : Fin (2 ^ n), if k_lo ≤ (i : ℕ) ∧ (i : ℕ) < k then
            pSpinCovDeriv β (((i + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) -
              pSpinCovDeriv β ((i : ℝ) / ((2 ^ n : ℕ) : ℝ)) else 0) +
          (pSpinCovDeriv β (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) -
            pSpinCovDeriv β ((k : ℝ) / ((2 ^ n : ℕ) : ℝ))) := by
        let idx : Fin (2 ^ n) := ⟨k, hhi⟩
        have hterm : ∀ i : Fin (2 ^ n),
            (if k_lo ≤ (i : ℕ) ∧ (i : ℕ) < k + 1 then
              pSpinCovDeriv β (((i + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) -
                pSpinCovDeriv β ((i : ℝ) / ((2 ^ n : ℕ) : ℝ)) else 0) =
            (if k_lo ≤ (i : ℕ) ∧ (i : ℕ) < k then
              pSpinCovDeriv β (((i + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) -
                pSpinCovDeriv β ((i : ℝ) / ((2 ^ n : ℕ) : ℝ)) else 0) +
            (if i = idx then
              pSpinCovDeriv β (((k + 1 : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)) -
                pSpinCovDeriv β ((k : ℝ) / ((2 ^ n : ℕ) : ℝ)) else 0) := fun i ↦ by
          by_cases heq : i = idx
          · subst heq
            have hklo : k_lo ≤ k := by omega
            simp [idx, hklo]
          · have hne : (i : ℕ) ≠ k := fun h ↦ heq (Fin.ext h)
            by_cases h1 : k_lo ≤ (i : ℕ) ∧ (i : ℕ) < k
            · have h2 : k_lo ≤ (i : ℕ) ∧ (i : ℕ) < k + 1 :=
                ⟨h1.1, Nat.lt_succ_of_lt h1.2⟩
              simp only [h2, h1, heq, ↓reduceIte, add_zero]
            · have h2 : ¬ (k_lo ≤ (i : ℕ) ∧ (i : ℕ) < k + 1) := fun h ↦
                h1 ⟨h.1, by omega⟩
              simp only [h2, h1, heq, ↓reduceIte, add_zero]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsplit, ihk]
      ring

private lemma not_le_parisiFunctional_convexComb_dyadic {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (h : ℝ) (ζ₀ ζ₁ ζm : ParisiMeasure)
    {qₐ q_b δ Δv_ab V₀ V₁ v_L v_R C_d M₀ B₀ A₁ A₂ A₃ K R κ ρ : ℝ}
    (hV₀ : 0 < V₀) (hΔv : 0 < Δv_ab) (_hv_L : 0 < v_L) (_hv_R : 0 < v_R)
    (hM₀_pos : 0 < M₀) (hCM₀ : C_d / M₀ ≤ 1 / 4)
    (hV₁_CM₀ : V₁ * (C_d / M₀) ≤ (δ * Δv_ab) / 64)
    (hB₀ : 0 < B₀) (hB₀_sq : 16 * (pSpinCovDeriv β 1 + 1) ≤ B₀ ^ 2)
    (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂) (hA₃ : 0 ≤ A₃)
    (hA₁_eq : A₁ * V₀ = M₀ + B₀ + pSpinCovDeriv β 1 + |h|)
    (hA₂_eq : A₂ * v_L = A₁ * pSpinCovDeriv β 1 + M₀ + B₀ + pSpinCovDeriv β 1 + |h|)
    (hA₃_eq : A₃ * v_R = A₂ * pSpinCovDeriv β 1 + M₀ + B₀ + pSpinCovDeriv β 1 + |h|)
    (hK_def : K = (A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2) * pSpinCovDeriv β 1)
    (hR_def : R = |h| + B₀ + (A₁ + A₂ + A₃) * pSpinCovDeriv β 1 + pSpinCovDeriv β 1)
    (hκ_def : κ = (3 / 32 : ℝ) * δ * Δv_ab)
    (hρ_pos : 0 < ρ) (hρ_def : ρ = (1 / (8 * Real.exp (K / 2))) ^ 2)
    (hC_d_def : C_d = Real.log 2 + (1 / 2 : ℝ) * pSpinCovDeriv β 1)
    (hδ : 0 < δ) (_hqab : qₐ < q_b)
    (_hqa_mem : qₐ ∈ Set.Icc (0 : ℝ) 1) (hqb_mem : q_b ∈ Set.Icc (0 : ℝ) 1)
    (hdiff : ∀ t ∈ Set.Icc qₐ q_b, δ ≤ parisiCDF ζ₀ t - parisiCDF ζ₁ t)
    (n k_a k_1 k_2 k_b : ℕ)
    (hk_ord : 0 < k_a ∧ k_a < k_1 ∧ k_1 < k_2 ∧ k_2 < k_b ∧ k_b < 2 ^ n)
    (hk1_lb_qa : qₐ ≤ (k_1 : ℝ) / (2 : ℝ) ^ n)
    (hk2_ub_qb : (k_2 : ℝ) / (2 : ℝ) ^ n ≤ q_b)
    (hkb_ub_qb : (k_b : ℝ) / (2 : ℝ) ^ n ≤ q_b)
    (hVka_ge : V₀ ≤ pSpinCovDeriv β ((k_a : ℝ) / (2 : ℝ) ^ n))
    (hV₁_eq : V₁ = pSpinCovDeriv β 1 - pSpinCovDeriv β q_b)
    (hvL_ge : v_L ≤ pSpinCovDeriv β ((k_1 : ℝ) / (2 : ℝ) ^ n) -
      pSpinCovDeriv β ((k_a : ℝ) / (2 : ℝ) ^ n))
    (hvR_ge : v_R ≤ pSpinCovDeriv β ((k_b : ℝ) / (2 : ℝ) ^ n) -
      pSpinCovDeriv β ((k_2 : ℝ) / (2 : ℝ) ^ n))
    (h_err_ka1 : pSpinCovDeriv β ((k_1 : ℝ) / (2 : ℝ) ^ n) -
      pSpinCovDeriv β ((k_a : ℝ) / (2 : ℝ) ^ n) < (δ * Δv_ab) / 32)
    (h_err_k2b : pSpinCovDeriv β q_b -
      pSpinCovDeriv β ((k_2 : ℝ) / (2 : ℝ) ^ n) < (δ * Δv_ab) / 32)
    (h_mid_ge : Δv_ab / 4 ≤ pSpinCovDeriv β ((k_2 : ℝ) / (2 : ℝ) ^ n) -
      pSpinCovDeriv β ((k_1 : ℝ) / (2 : ℝ) ^ n))
    (hE_lt : (Measure.pi fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1).real
      {w |
        |parisiCtrlPathState β ζ₀ n (parisiOptCtrl β ζm n h)
            (2 ^ n) 0 Fin.elim0 h w| ≤ R ∧
        |parisiCtrlPathState β ζ₁ n (parisiOptCtrl β ζm n h)
            (2 ^ n) 0 Fin.elim0 h w| ≤ R ∧
        κ ≤ |parisiCtrlPathState β ζ₀ n (parisiOptCtrl β ζm n h) (2 ^ n) 0 Fin.elim0 h w -
          parisiCtrlPathState β ζ₁ n (parisiOptCtrl β ζm n h) (2 ^ n) 0
            Fin.elim0 h w|} < ρ) :
    False := by
  let N : ℕ := 2 ^ n
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let Vmax : ℝ := pSpinCovDeriv β 1
  have hVmax : 0 ≤ Vmax := pSpinCovDeriv_one_nonneg β
  let v : Fin N → ℝ := fun i ↦
    pSpinCovDeriv β (((i + 1 : ℕ) : ℝ) / (N : ℝ)) - pSpinCovDeriv β ((i : ℝ) / (N : ℝ))
  have hv_nn : ∀ i : Fin N, 0 ≤ v i := fun i ↦ by
    have h0 : 0 ≤ (i : ℝ) / (N : ℝ) := by positivity
    have hle_i : (i : ℝ) / (N : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / (N : ℝ) := by
      gcongr; exact_mod_cast Nat.le_succ (i : ℕ)
    have h1 : ((i + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN_pos]; exact_mod_cast i.isLt
    exact sub_nonneg.mpr
      (monotoneOn_pSpinCovDeriv hβ ⟨h0, hle_i.trans h1⟩ ⟨h0.trans hle_i, h1⟩ hle_i)
  have hv_sum : ∑ i : Fin N, v i = Vmax := by
    have heq := sum_ite_v_eq (β := β) n 0 N (Nat.zero_le N) le_rfl
    have hsimp : (∑ i : Fin N, if 0 ≤ (i : ℕ) ∧ (i : ℕ) < N then v i else 0) =
        ∑ i : Fin N, v i :=
      Finset.sum_congr rfl fun i _ ↦ by simp [v, N, i.isLt]
    rw [← hsimp, heq, Nat.cast_zero, zero_div, pSpinCovDeriv_zero_right, sub_zero,
      div_self hN_pos.ne']
  let c_g : Fin N → ℝ := fun i ↦ Real.sqrt (v i)
  let s₁ : Fin N → ℝ := fun i ↦ if (i : ℕ) < k_a then A₁ * Real.sqrt (v i) else 0
  let s₂ : Fin N → ℝ := fun i ↦
    if (i : ℕ) < k_a then A₁ * Real.sqrt (v i)
    else if (i : ℕ) < k_1 then -A₂ * Real.sqrt (v i)
    else if (i : ℕ) < k_2 then 0
    else if (i : ℕ) < k_b then A₃ * Real.sqrt (v i)
    else 0
  have hs₁_norm : ∑ i : Fin N, (s₁ i) ^ 2 ≤ K := by
    have hpt : ∀ i : Fin N, (s₁ i) ^ 2 ≤ (A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2) * v i :=
      fun i ↦ by
      dsimp only [s₁]; split_ifs
      · rw [mul_pow, Real.sq_sqrt (hv_nn i)]
        exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg A₂, sq_nonneg A₃]) (hv_nn i)
      · rw [zero_pow (by decide)]; exact mul_nonneg (by positivity) (hv_nn i)
    calc ∑ i : Fin N, (s₁ i) ^ 2 ≤ ∑ i : Fin N, (A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2) * v i :=
          Finset.sum_le_sum fun i _ ↦ hpt i
      _ = (A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2) * ∑ i : Fin N, v i := (Finset.mul_sum _ _ _).symm
      _ = K := by rw [hv_sum, hK_def]
  have hs₂_norm : ∑ i : Fin N, (s₂ i) ^ 2 ≤ K := by
    have hpt : ∀ i : Fin N, (s₂ i) ^ 2 ≤ (A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2) * v i :=
      fun i ↦ by
      dsimp only [s₂]; split_ifs
      · rw [mul_pow, Real.sq_sqrt (hv_nn i)]
        exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg A₂, sq_nonneg A₃]) (hv_nn i)
      · rw [mul_pow, neg_sq, Real.sq_sqrt (hv_nn i)]
        exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg A₁, sq_nonneg A₃]) (hv_nn i)
      · rw [zero_pow (by decide)]; exact mul_nonneg (by positivity) (hv_nn i)
      · rw [mul_pow, Real.sq_sqrt (hv_nn i)]
        exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg A₁, sq_nonneg A₂]) (hv_nn i)
      · rw [zero_pow (by decide)]; exact mul_nonneg (by positivity) (hv_nn i)
    calc ∑ i : Fin N, (s₂ i) ^ 2 ≤ ∑ i : Fin N, (A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2) * v i :=
          Finset.sum_le_sum fun i _ ↦ hpt i
      _ = (A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2) * ∑ i : Fin N, v i := (Finset.mul_sum _ _ _).symm
      _ = K := by rw [hv_sum, hK_def]
  let μn : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 1
  let G_bad : Set (Fin N → ℝ) := {w | ∃ j : Fin (N + 1),
    B₀ ≤ |0 + ∑ i : Fin N, if (i : ℕ) < (j : ℕ) then c_g i * w i else 0|}
  let G : Set (Fin N → ℝ) := G_badᶜ
  have hGm_bad : MeasurableSet G_bad := by
    have hset : G_bad = ⋃ j : Fin (N + 1), {w : Fin N → ℝ |
        B₀ ≤ |0 + ∑ i : Fin N, if (i : ℕ) < (j : ℕ) then c_g i * w i else 0|} := by
      ext w; simp [G_bad]
    rw [hset]
    refine MeasurableSet.iUnion fun j ↦
      measurableSet_le measurable_const (Continuous.measurable ?_)
    have hsum_cont : Continuous (fun w : Fin N → ℝ ↦
        ∑ i : Fin N, if (i : ℕ) < (j : ℕ) then c_g i * w i else 0) := by
      have heq : (fun w : Fin N → ℝ ↦
          ∑ i : Fin N, if (i : ℕ) < (j : ℕ) then c_g i * w i else 0) =
          ∑ i : Fin N, fun w ↦ if (i : ℕ) < (j : ℕ) then c_g i * w i else 0 := by
        ext w; simp
      rw [heq]
      exact Finset.sum_induction _ (fun f ↦ Continuous f) (fun _ _ hf hg ↦ hf.add hg)
        continuous_const fun i _ ↦ by
          by_cases hij : (i : ℕ) < (j : ℕ)
          · have hf :
                (fun w : Fin N → ℝ ↦ if (i : ℕ) < (j : ℕ) then c_g i * w i else 0) =
                fun w ↦ c_g i * w i := by ext w; exact ite_eq_left_iff.mpr fun h ↦ (h hij).elim
            rw [hf]; exact continuous_const.mul (continuous_apply i)
          · have hf :
                (fun w : Fin N → ℝ ↦ if (i : ℕ) < (j : ℕ) then c_g i * w i else 0) =
                fun _ ↦ 0 := by ext w; exact ite_eq_right_iff.mpr fun h ↦ (hij h).elim
            rw [hf]; exact continuous_const
    exact (continuous_const.add hsum_cont).abs
  have hdoob := doob_maximal_pi_gaussian N B₀ hB₀ 0 c_g
  have hbad_le : μn.real G_bad ≤ 1 / 4 := by
    have hsum_c : (0 : ℝ) ^ 2 + ∑ i : Fin N, (c_g i) ^ 2 = Vmax := by
      rw [zero_pow (by decide), zero_add]
      have hsq : ∑ i : Fin N, (c_g i) ^ 2 = ∑ i : Fin N, v i :=
        Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hv_nn i)
      rw [hsq, hv_sum]
    have hint_eq : ∫ w : Fin N → ℝ,
        (if ∃ j : Fin (N + 1),
          B₀ ≤ |0 + ∑ i : Fin N, if (i : ℕ) < (j : ℕ) then c_g i * w i else 0|
          then (1 : ℝ) else 0) ∂μn = μn.real G_bad := by
      have hfun : (fun w : Fin N → ℝ ↦
          if ∃ j : Fin (N + 1),
            B₀ ≤ |0 + ∑ i : Fin N, if (i : ℕ) < (j : ℕ) then c_g i * w i else 0|
            then (1 : ℝ) else 0) = Set.indicator G_bad (fun _ ↦ (1 : ℝ)) := by
        ext w; simp [Set.indicator, G_bad]
      rw [hfun, integral_indicator hGm_bad, setIntegral_const, smul_eq_mul, mul_one]
    have hle_b : B₀ ^ 2 * μn.real G_bad ≤ Vmax := by
      rw [← hint_eq, ← hsum_c]; exact hdoob
    have hle_div : μn.real G_bad ≤ Vmax / B₀ ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hB₀)).mpr (by linarith only [hle_b])
    have hfrac : Vmax / B₀ ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hB₀) (by norm_num)]
      linarith only [hB₀_sq, hVmax]
    exact hle_div.trans hfrac
  have hG_ge : 3 / 4 ≤ μn.real G := by
    rw [show G = G_badᶜ from rfl, measureReal_compl hGm_bad]
    have huniv : μn.real Set.univ = 1 := probReal_univ
    linarith
  let U := parisiOptCtrl β ζm n h
  have hUc := continuous_parisiOptCtrl hβ ζm n h
  have hUb := abs_parisiOptCtrl_le_one hβ ζm n h
  let X₀ : (Fin N → ℝ) → ℝ := fun w ↦ parisiCtrlPathState β ζ₀ n U N 0 Fin.elim0 h w
  let X₁ : (Fin N → ℝ) → ℝ := fun w ↦ parisiCtrlPathState β ζ₁ n U N 0 Fin.elim0 h w
  let E : Set (Fin N → ℝ) :=
    {w | |X₀ w| ≤ R ∧ |X₁ w| ≤ R ∧ κ ≤ |X₀ w - X₁ w|}
  have hEm : MeasurableSet E := by
    have hX₀c : Continuous X₀ :=
      (continuous_parisiCtrlPathState ζ₀ n hUc N 0).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hX₁c : Continuous X₁ :=
      (continuous_parisiCtrlPathState ζ₁ n hUc N 0).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    exact ((isClosed_le hX₀c.abs continuous_const).inter
      ((isClosed_le hX₁c.abs continuous_const).inter
        (isClosed_le continuous_const (hX₀c.sub hX₁c).abs))).measurableSet
  have hs₁_bd : ∀ i : Fin N, |s₁ i| ≤ (A₁ + A₂ + A₃) * Real.sqrt (v i) := fun i ↦ by
    dsimp only [s₁]; split_ifs
    · rw [abs_mul, abs_of_nonneg hA₁, abs_of_nonneg (Real.sqrt_nonneg _)]; gcongr; linarith
    · rw [abs_zero]; positivity
  have hs₂_bd : ∀ i : Fin N, |s₂ i| ≤ (A₁ + A₂ + A₃) * Real.sqrt (v i) := fun i ↦ by
    dsimp only [s₂]; split_ifs
    · rw [abs_mul, abs_of_nonneg hA₁, abs_of_nonneg (Real.sqrt_nonneg _)]; gcongr; linarith
    · rw [abs_mul, abs_neg, abs_of_nonneg hA₂, abs_of_nonneg (Real.sqrt_nonneg _)]
      gcongr; linarith
    · rw [abs_zero]; positivity
    · rw [abs_mul, abs_of_nonneg hA₃, abs_of_nonneg (Real.sqrt_nonneg _)]; gcongr; linarith
    · rw [abs_zero]; positivity
  have hcover : G ⊆ {w | w + s₁ ∈ E} ∪ {w | w + s₂ ∈ E} := fun w hwG ↦ by
    have hG_bd : ∀ k : ℕ, k ≤ N →
        |∑ i : Fin N, if (i : ℕ) < k then c_g i * w i else 0| < B₀ := by
      intro k hk; by_contra hge; push Not at hge; apply hwG
      exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, by simpa only [zero_add] using hge⟩
    have hX_le_R : ∀ (ζ' : ParisiMeasure) (s : Fin N → ℝ),
        (∀ i : Fin N, |s i| ≤ (A₁ + A₂ + A₃) * Real.sqrt (v i)) →
        |parisiCtrlPathState β ζ' n U N 0 Fin.elim0 h (w + s)| ≤ R := by
      intro ζ' s hs
      have hdr := parisiCtrlPathState_add_drift hβ ζ' n hUb N 0 (by simp [N]) Fin.elim0 h (w + s)
      have hdr' : |parisiCtrlPathState β ζ' n U N 0 Fin.elim0 h (w + s) -
          (h + ∑ i : Fin N, (w i + s i) * Real.sqrt (v i))| ≤ Vmax := by
        simpa [N, v, Vmax, pSpinCovDeriv_zero_right] using hdr
      have hw_sum : |∑ i : Fin N, w i * Real.sqrt (v i)| < B₀ := by
        have h0 := hG_bd N le_rfl
        have heq : (∑ i : Fin N, if (i : ℕ) < N then c_g i * w i else 0) =
            ∑ i : Fin N, w i * Real.sqrt (v i) :=
          Finset.sum_congr rfl fun i _ ↦ by simp [c_g, i.isLt, mul_comm]
        rwa [← heq]
      have hs_sum : |∑ i : Fin N, s i * Real.sqrt (v i)| ≤ (A₁ + A₂ + A₃) * Vmax := by
        calc |∑ i : Fin N, s i * Real.sqrt (v i)|
            ≤ ∑ i : Fin N, |s i * Real.sqrt (v i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin N, (A₁ + A₂ + A₃) * v i := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
              calc |s i| * Real.sqrt (v i)
                  ≤ ((A₁ + A₂ + A₃) * Real.sqrt (v i)) * Real.sqrt (v i) := by
                    gcongr; exact hs i
                _ = (A₁ + A₂ + A₃) * (Real.sqrt (v i) * Real.sqrt (v i)) := by ring
                _ = (A₁ + A₂ + A₃) * v i := by rw [Real.mul_self_sqrt (hv_nn i)]
          _ = (A₁ + A₂ + A₃) * Vmax := by rw [← Finset.mul_sum, hv_sum]
      have htri1 := abs_add_le
        (parisiCtrlPathState β ζ' n U N 0 Fin.elim0 h (w + s) -
          (h + ∑ i : Fin N, (w i + s i) * Real.sqrt (v i)))
        (h + ∑ i : Fin N, (w i + s i) * Real.sqrt (v i))
      rw [sub_add_cancel] at htri1
      have hsplit : h + ∑ i : Fin N, (w i + s i) * Real.sqrt (v i) =
          h + (∑ i : Fin N, w i * Real.sqrt (v i)) +
            ∑ i : Fin N, s i * Real.sqrt (v i) := by
        simp_rw [add_mul, Finset.sum_add_distrib]; ring
      have htri2 := abs_add_le h (∑ i : Fin N, w i * Real.sqrt (v i))
      have htri3 := abs_add_le (h + ∑ i : Fin N, w i * Real.sqrt (v i))
        (∑ i : Fin N, s i * Real.sqrt (v i))
      rw [← hsplit] at htri3
      rw [hR_def]
      change _ ≤ |h| + B₀ + (A₁ + A₂ + A₃) * Vmax + Vmax
      linarith only [htri1, hdr', htri3, htri2, hw_sum, hs_sum]
    have hY_err : ∀ (k : ℕ) (hk : k ≤ N) (s : Fin N → ℝ),
        |parisiOptState β ζm n k (finPrefix k hk (w + s)) h -
          (h + ∑ i : Fin N, if (i : ℕ) < k then s i * Real.sqrt (v i) else 0)| ≤
          B₀ + Vmax := by
      intro k hk s
      have hopt : |parisiOptState β ζm n k (finPrefix k hk (w + s)) h -
          (h + ∑ i : Fin N, if (i : ℕ) < k then (w i + s i) * Real.sqrt (v i) else 0)| ≤
          pSpinCovDeriv β ((k : ℝ) / (N : ℝ)) := by
        have h0 := parisiOptState_sub_sum_le hβ ζm n h k hk (w + s)
        simpa only [N, v, Nat.cast_pow, Nat.cast_ofNat, Pi.add_apply] using h0
      have hw_k : |∑ i : Fin N, if (i : ℕ) < k then w i * Real.sqrt (v i) else 0| < B₀ := by
        have h0 := hG_bd k hk
        have heq : (∑ i : Fin N, if (i : ℕ) < k then c_g i * w i else 0) =
            ∑ i : Fin N, if (i : ℕ) < k then w i * Real.sqrt (v i) else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp [c_g, mul_comm]
        rwa [← heq]
      have hVk_le : pSpinCovDeriv β ((k : ℝ) / (N : ℝ)) ≤ Vmax := by
        have hk0 : 0 ≤ (k : ℝ) / (N : ℝ) := by positivity
        have hk1 : (k : ℝ) / (N : ℝ) ≤ 1 := by rw [div_le_one hN_pos]; exact_mod_cast hk
        exact monotoneOn_pSpinCovDeriv hβ ⟨hk0, hk1⟩ ⟨zero_le_one, le_rfl⟩ hk1
      have hsum_split :
          (∑ i : Fin N, if (i : ℕ) < k then (w i + s i) * Real.sqrt (v i) else 0) =
          (∑ i : Fin N, if (i : ℕ) < k then w i * Real.sqrt (v i) else 0) +
            ∑ i : Fin N, if (i : ℕ) < k then s i * Real.sqrt (v i) else 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      have hid : parisiOptState β ζm n k (finPrefix k hk (w + s)) h -
            (h + ∑ i : Fin N, if (i : ℕ) < k then s i * Real.sqrt (v i) else 0) =
          (parisiOptState β ζm n k (finPrefix k hk (w + s)) h -
            (h + ∑ i : Fin N, if (i : ℕ) < k then (w i + s i) * Real.sqrt (v i) else 0)) +
            ∑ i : Fin N, if (i : ℕ) < k then w i * Real.sqrt (v i) else 0 := by
        rw [hsum_split]; ring
      rw [hid]
      have htr := abs_add_le
        (parisiOptState β ζm n k (finPrefix k hk (w + s)) h -
          (h + ∑ i : Fin N, if (i : ℕ) < k then (w i + s i) * Real.sqrt (v i) else 0))
        (∑ i : Fin N, if (i : ℕ) < k then w i * Real.sqrt (v i) else 0)
      calc _ ≤ _ := htr
        _ ≤ pSpinCovDeriv β ((k : ℝ) / (N : ℝ)) + B₀ := add_le_add hopt hw_k.le
        _ ≤ B₀ + Vmax := by linarith only [hVk_le]
    have hU_pos_bd : ∀ (i : Fin N) (s : Fin N → ℝ),
        (M₀ + B₀ + Vmax + |h| ≤
          (∑ j : Fin N, if (j : ℕ) < (i : ℕ) then s j * Real.sqrt (v j) else 0)) →
        1 - C_d / M₀ ≤ U i (finPrefix i i.isLt.le (w + s)) ∧
          U i (finPrefix i i.isLt.le (w + s)) ≤ 1 := by
      intro i s hdrift
      have herr := hY_err i i.isLt.le s
      have hY_ge : M₀ ≤ parisiOptState β ζm n i (finPrefix i i.isLt.le (w + s)) h := by
        have hlo := (abs_le.mp herr).1
        linarith [le_abs_self h, neg_le_abs h]
      have hY_pos : 0 < parisiOptState β ζm n i (finPrefix i i.isLt.le (w + s)) h :=
        lt_of_lt_of_le hM₀_pos hY_ge
      have hd_ge := deriv_parisiDyadicBackward_ge_one_sub_div hβ ζm n (N - (i + 1))
        (by omega) hY_pos
      have hCd_nn : 0 ≤ C_d := by
        rw [hC_d_def]
        exact add_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
      have hd_div : C_d / parisiOptState β ζm n i (finPrefix i i.isLt.le (w + s)) h ≤
          C_d / M₀ := div_le_div_of_nonneg_left hCd_nn hM₀_pos hY_ge
      have hU_def : U i (finPrefix i i.isLt.le (w + s)) =
          deriv (parisiDyadicBackward β ζm n (N - (i + 1)))
            (parisiOptState β ζm n i (finPrefix i i.isLt.le (w + s)) h) := by
        simp [U, parisiOptCtrl_def, i.isLt, N]
      rw [hU_def]
      refine ⟨by rw [← hC_d_def] at hd_ge; linarith only [hd_ge, hd_div], ?_⟩
      exact (le_abs_self _).trans
        ((hasParisiBounds_parisiDyadicBackward hβ ζm n (N - (i + 1))
          (by omega)).abs_deriv_le_one _)
    have hU_neg_bd : ∀ (i : Fin N) (s : Fin N → ℝ),
        (∑ j : Fin N, if (j : ℕ) < (i : ℕ) then s j * Real.sqrt (v j) else 0) ≤
          -(M₀ + B₀ + Vmax + |h|) →
        -1 ≤ U i (finPrefix i i.isLt.le (w + s)) ∧
          U i (finPrefix i i.isLt.le (w + s)) ≤ -1 + C_d / M₀ := by
      intro i s hdrift
      have herr := hY_err i i.isLt.le s
      have hY_le : parisiOptState β ζm n i (finPrefix i i.isLt.le (w + s)) h ≤ -M₀ := by
        have hhi := (abs_le.mp herr).2
        linarith [le_abs_self h, neg_le_abs h]
      have hY_neg : parisiOptState β ζm n i (finPrefix i i.isLt.le (w + s)) h < 0 :=
        lt_of_le_of_lt hY_le (neg_lt_zero.mpr hM₀_pos)
      have hd_le := deriv_parisiDyadicBackward_le_neg_one_add_div hβ ζm n (N - (i + 1))
        (by omega) hY_neg
      have hd_div : C_d / (-parisiOptState β ζm n i (finPrefix i i.isLt.le (w + s)) h) ≤
          C_d / M₀ := by
        rw [hC_d_def]
        exact div_le_div_of_nonneg_left
          (add_nonneg (Real.log_nonneg (by norm_num)) (by positivity)) hM₀_pos (by linarith)
      have hU_def : U i (finPrefix i i.isLt.le (w + s)) =
          deriv (parisiDyadicBackward β ζm n (N - (i + 1)))
            (parisiOptState β ζm n i (finPrefix i i.isLt.le (w + s)) h) := by
        simp [U, parisiOptCtrl_def, i.isLt, N]
      rw [hU_def]
      refine ⟨?_, by rw [← hC_d_def] at hd_le; linarith only [hd_le, hd_div]⟩
      exact neg_le_of_abs_le
        ((hasParisiBounds_parisiDyadicBackward hβ ζm n (N - (i + 1))
          (by omega)).abs_deriv_le_one _)
    have hs₁_drift : ∀ (k : ℕ), k_a ≤ k → k ≤ N → M₀ + B₀ + Vmax + |h| ≤
        (∑ j : Fin N, if (j : ℕ) < k then s₁ j * Real.sqrt (v j) else 0) := by
      intro k hka hk
      have heq : (∑ j : Fin N, if (j : ℕ) < k then s₁ j * Real.sqrt (v j) else 0) =
          A₁ * ∑ j : Fin N, if 0 ≤ (j : ℕ) ∧ (j : ℕ) < k_a then v j else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [s₁]
        by_cases h1 : (j : ℕ) < k_a
        · have hjk : (j : ℕ) < k := lt_of_lt_of_le h1 hka
          have hj0 : 0 ≤ (j : ℕ) ∧ (j : ℕ) < k_a := ⟨Nat.zero_le _, h1⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hjk),
            ite_eq_left_of_eq_true _ _ (eq_true h1),
            ite_eq_left_of_eq_true _ _ (eq_true hj0), mul_assoc, Real.mul_self_sqrt (hv_nn j)]
        · have hj0 : ¬ (0 ≤ (j : ℕ) ∧ (j : ℕ) < k_a) := fun h ↦ h1 h.2
          rw [ite_eq_right_of_eq_false _ _ (eq_false hj0), mul_zero]
          by_cases hjk : (j : ℕ) < k
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hjk),
              ite_eq_right_of_eq_false _ _ (eq_false h1), zero_mul]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hjk)]
      rw [heq, sum_ite_v_eq n 0 k_a (Nat.zero_le _) (by omega), Nat.cast_zero, zero_div,
        pSpinCovDeriv_zero_right, sub_zero]
      have hVka_ge' : V₀ ≤ pSpinCovDeriv β ((k_a : ℝ) / (N : ℝ)) := by
        simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using hVka_ge
      calc M₀ + B₀ + Vmax + |h| = A₁ * V₀ := hA₁_eq.symm
        _ ≤ A₁ * pSpinCovDeriv β ((k_a : ℝ) / (N : ℝ)) := by gcongr
    have hs₂_mid_drift : ∀ (k : ℕ), k_1 ≤ k → k < k_2 →
        (∑ j : Fin N, if (j : ℕ) < k then s₂ j * Real.sqrt (v j) else 0) ≤
          -(M₀ + B₀ + Vmax + |h|) := by
      intro k hk1 hk2
      have hsplit : (∑ j : Fin N, if (j : ℕ) < k then s₂ j * Real.sqrt (v j) else 0) =
          A₁ * (∑ j : Fin N, if 0 ≤ (j : ℕ) ∧ (j : ℕ) < k_a then v j else 0) -
          A₂ * (∑ j : Fin N, if k_a ≤ (j : ℕ) ∧ (j : ℕ) < k_1 then v j else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [s₂]
        by_cases h1 : (j : ℕ) < k_a
        · have hj1 : ¬ (k_a ≤ (j : ℕ) ∧ (j : ℕ) < k_1) := fun h ↦ by omega
          have hjk : (j : ℕ) < k := lt_of_lt_of_le (lt_trans h1 hk_ord.2.1) hk1
          have hj0 : 0 ≤ (j : ℕ) ∧ (j : ℕ) < k_a := ⟨Nat.zero_le _, h1⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hjk),
            ite_eq_left_of_eq_true _ _ (eq_true h1),
            ite_eq_left_of_eq_true _ _ (eq_true hj0),
            ite_eq_right_of_eq_false _ _ (eq_false hj1),
            mul_assoc, Real.mul_self_sqrt (hv_nn j)]
          ring
        · by_cases h2 : (j : ℕ) < k_1
          · have hjk : (j : ℕ) < k := lt_of_lt_of_le h2 hk1
            have hj0 : ¬ (0 ≤ (j : ℕ) ∧ (j : ℕ) < k_a) := fun h ↦ h1 h.2
            have hj1 : k_a ≤ (j : ℕ) ∧ (j : ℕ) < k_1 := ⟨Nat.le_of_not_lt h1, h2⟩
            rw [ite_eq_left_of_eq_true _ _ (eq_true hjk),
              ite_eq_right_of_eq_false _ _ (eq_false h1),
              ite_eq_left_of_eq_true _ _ (eq_true h2),
              ite_eq_right_of_eq_false _ _ (eq_false hj0),
              ite_eq_left_of_eq_true _ _ (eq_true hj1), mul_assoc, Real.mul_self_sqrt (hv_nn j)]
            ring
          · have hj0 : ¬ (0 ≤ (j : ℕ) ∧ (j : ℕ) < k_a) := fun h ↦ h1 h.2
            have hj1 : ¬ (k_a ≤ (j : ℕ) ∧ (j : ℕ) < k_1) := fun h ↦ h2 h.2
            rw [ite_eq_right_of_eq_false _ _ (eq_false hj0),
              ite_eq_right_of_eq_false _ _ (eq_false hj1)]
            by_cases hjk : (j : ℕ) < k
            · have h3 : (j : ℕ) < k_2 := lt_trans hjk hk2
              rw [ite_eq_left_of_eq_true _ _ (eq_true hjk),
                ite_eq_right_of_eq_false _ _ (eq_false h1),
                ite_eq_right_of_eq_false _ _ (eq_false h2),
                ite_eq_left_of_eq_true _ _ (eq_true h3)]
              ring
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hjk)]
              ring
      rw [hsplit, sum_ite_v_eq n 0 k_a (Nat.zero_le _) (by omega),
        sum_ite_v_eq n k_a k_1 hk_ord.2.1.le (by omega), Nat.cast_zero, zero_div,
        pSpinCovDeriv_zero_right, sub_zero]
      have hVka_le : pSpinCovDeriv β ((k_a : ℝ) / (N : ℝ)) ≤ Vmax :=
        monotoneOn_pSpinCovDeriv hβ
          ⟨by positivity, by rw [div_le_one hN_pos]; exact_mod_cast (by omega : k_a ≤ N)⟩
          ⟨zero_le_one, le_rfl⟩
          (by rw [div_le_one hN_pos]; exact_mod_cast (by omega : k_a ≤ N))
      have hvL_ge' : v_L ≤ pSpinCovDeriv β ((k_1 : ℝ) / (N : ℝ)) -
          pSpinCovDeriv β ((k_a : ℝ) / (N : ℝ)) := by
        simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using hvL_ge
      have hm1 : A₁ * pSpinCovDeriv β ((k_a : ℝ) / (N : ℝ)) ≤ A₁ * Vmax := by gcongr
      have hm2 : A₂ * v_L ≤ A₂ * (pSpinCovDeriv β ((k_1 : ℝ) / (N : ℝ)) -
          pSpinCovDeriv β ((k_a : ℝ) / (N : ℝ))) := by gcongr
      linarith
    have hs₂_top_drift : ∀ (k : ℕ), k_b ≤ k → k ≤ N → M₀ + B₀ + Vmax + |h| ≤
        (∑ j : Fin N, if (j : ℕ) < k then s₂ j * Real.sqrt (v j) else 0) := by
      intro k hkb hk
      have hsplit : (∑ j : Fin N, if (j : ℕ) < k then s₂ j * Real.sqrt (v j) else 0) =
          A₁ * (∑ j : Fin N, if 0 ≤ (j : ℕ) ∧ (j : ℕ) < k_a then v j else 0) -
          A₂ * (∑ j : Fin N, if k_a ≤ (j : ℕ) ∧ (j : ℕ) < k_1 then v j else 0) +
          A₃ * (∑ j : Fin N, if k_2 ≤ (j : ℕ) ∧ (j : ℕ) < k_b then v j else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [s₂]
        by_cases h1 : (j : ℕ) < k_a
        · have hjk : (j : ℕ) < k := by omega
          have hj0 : 0 ≤ (j : ℕ) ∧ (j : ℕ) < k_a := ⟨Nat.zero_le _, h1⟩
          have hj1 : ¬ (k_a ≤ (j : ℕ) ∧ (j : ℕ) < k_1) := fun h ↦ by omega
          have hj2 : ¬ (k_2 ≤ (j : ℕ) ∧ (j : ℕ) < k_b) := fun h ↦ by omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true hjk),
            ite_eq_left_of_eq_true _ _ (eq_true h1),
            ite_eq_left_of_eq_true _ _ (eq_true hj0),
            ite_eq_right_of_eq_false _ _ (eq_false hj1),
            ite_eq_right_of_eq_false _ _ (eq_false hj2),
            mul_assoc, Real.mul_self_sqrt (hv_nn j)]
          ring
        · by_cases h2 : (j : ℕ) < k_1
          · have hjk : (j : ℕ) < k := by omega
            have hj0 : ¬ (0 ≤ (j : ℕ) ∧ (j : ℕ) < k_a) := fun h ↦ h1 h.2
            have hj1 : k_a ≤ (j : ℕ) ∧ (j : ℕ) < k_1 := ⟨Nat.le_of_not_lt h1, h2⟩
            have hj2 : ¬ (k_2 ≤ (j : ℕ) ∧ (j : ℕ) < k_b) := fun h ↦ by omega
            rw [ite_eq_left_of_eq_true _ _ (eq_true hjk),
              ite_eq_right_of_eq_false _ _ (eq_false h1),
              ite_eq_left_of_eq_true _ _ (eq_true h2),
              ite_eq_right_of_eq_false _ _ (eq_false hj0),
              ite_eq_left_of_eq_true _ _ (eq_true hj1),
              ite_eq_right_of_eq_false _ _ (eq_false hj2),
              mul_assoc, Real.mul_self_sqrt (hv_nn j)]
            ring
          · by_cases h3 : (j : ℕ) < k_2
            · have hj0 : ¬ (0 ≤ (j : ℕ) ∧ (j : ℕ) < k_a) := fun h ↦ h1 h.2
              have hj1 : ¬ (k_a ≤ (j : ℕ) ∧ (j : ℕ) < k_1) := fun h ↦ h2 h.2
              have hj2 : ¬ (k_2 ≤ (j : ℕ) ∧ (j : ℕ) < k_b) := fun h ↦ by omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false hj0),
                ite_eq_right_of_eq_false _ _ (eq_false hj1),
                ite_eq_right_of_eq_false _ _ (eq_false hj2)]
              by_cases hjk : (j : ℕ) < k
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hjk),
                  ite_eq_right_of_eq_false _ _ (eq_false h1),
                  ite_eq_right_of_eq_false _ _ (eq_false h2),
                  ite_eq_left_of_eq_true _ _ (eq_true h3)]
                ring
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hjk)]
                ring
            · by_cases h4 : (j : ℕ) < k_b
              · have hjk : (j : ℕ) < k := lt_of_lt_of_le h4 hkb
                have hj0 : ¬ (0 ≤ (j : ℕ) ∧ (j : ℕ) < k_a) := fun h ↦ h1 h.2
                have hj1 : ¬ (k_a ≤ (j : ℕ) ∧ (j : ℕ) < k_1) := fun h ↦ h2 h.2
                have hj2 : k_2 ≤ (j : ℕ) ∧ (j : ℕ) < k_b := ⟨Nat.le_of_not_lt h3, h4⟩
                rw [ite_eq_left_of_eq_true _ _ (eq_true hjk),
                  ite_eq_right_of_eq_false _ _ (eq_false h1),
                  ite_eq_right_of_eq_false _ _ (eq_false h2),
                  ite_eq_right_of_eq_false _ _ (eq_false h3),
                  ite_eq_left_of_eq_true _ _ (eq_true h4),
                  ite_eq_right_of_eq_false _ _ (eq_false hj0),
                  ite_eq_right_of_eq_false _ _ (eq_false hj1),
                  ite_eq_left_of_eq_true _ _ (eq_true hj2),
                  mul_assoc, Real.mul_self_sqrt (hv_nn j)]
                ring
              · have hj0 : ¬ (0 ≤ (j : ℕ) ∧ (j : ℕ) < k_a) := fun h ↦ h1 h.2
                have hj1 : ¬ (k_a ≤ (j : ℕ) ∧ (j : ℕ) < k_1) := fun h ↦ h2 h.2
                have hj2 : ¬ (k_2 ≤ (j : ℕ) ∧ (j : ℕ) < k_b) := fun h ↦ h4 h.2
                rw [ite_eq_right_of_eq_false _ _ (eq_false hj0),
                  ite_eq_right_of_eq_false _ _ (eq_false hj1),
                  ite_eq_right_of_eq_false _ _ (eq_false hj2)]
                by_cases hjk : (j : ℕ) < k
                · rw [ite_eq_left_of_eq_true _ _ (eq_true hjk),
                    ite_eq_right_of_eq_false _ _ (eq_false h1),
                    ite_eq_right_of_eq_false _ _ (eq_false h2),
                    ite_eq_right_of_eq_false _ _ (eq_false h3),
                    ite_eq_right_of_eq_false _ _ (eq_false h4)]
                  ring
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hjk)]
                  ring
      rw [hsplit, sum_ite_v_eq n 0 k_a (Nat.zero_le _) (by omega),
        sum_ite_v_eq n k_a k_1 hk_ord.2.1.le (by omega),
        sum_ite_v_eq n k_2 k_b hk_ord.2.2.2.1.le (by omega),
        Nat.cast_zero, zero_div, pSpinCovDeriv_zero_right, sub_zero]
      have hVka_nn : 0 ≤ pSpinCovDeriv β ((k_a : ℝ) / (N : ℝ)) := by
        have hVka_ge' : V₀ ≤ pSpinCovDeriv β ((k_a : ℝ) / (N : ℝ)) := by
          simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using hVka_ge
        exact le_trans hV₀.le hVka_ge'
      have hV1a_le : pSpinCovDeriv β ((k_1 : ℝ) / (N : ℝ)) -
          pSpinCovDeriv β ((k_a : ℝ) / (N : ℝ)) ≤ Vmax := by
        have h1 : pSpinCovDeriv β ((k_1 : ℝ) / (N : ℝ)) ≤ Vmax :=
          monotoneOn_pSpinCovDeriv hβ
            ⟨by positivity, by rw [div_le_one hN_pos]; exact_mod_cast (by omega : k_1 ≤ N)⟩
            ⟨zero_le_one, le_rfl⟩
            (by rw [div_le_one hN_pos]; exact_mod_cast (by omega : k_1 ≤ N))
        linarith only [h1, hVka_nn]
      have hvR_ge' : v_R ≤ pSpinCovDeriv β ((k_b : ℝ) / (N : ℝ)) -
          pSpinCovDeriv β ((k_2 : ℝ) / (N : ℝ)) := by
        simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using hvR_ge
      have hm1 : 0 ≤ A₁ * pSpinCovDeriv β ((k_a : ℝ) / (N : ℝ)) := mul_nonneg hA₁ hVka_nn
      have hm2 : A₂ * (pSpinCovDeriv β ((k_1 : ℝ) / (N : ℝ)) -
          pSpinCovDeriv β ((k_a : ℝ) / (N : ℝ))) ≤ A₂ * Vmax := by gcongr
      have hm3 : A₃ * v_R ≤ A₃ * (pSpinCovDeriv β ((k_b : ℝ) / (N : ℝ)) -
          pSpinCovDeriv β ((k_2 : ℝ) / (N : ℝ))) := by gcongr
      linarith only [hm1, hm2, hm3, hA₃_eq]
    have hU_eq : ∀ (i : Fin N) (z : Fin N → ℝ),
        U (0 + (i : ℕ)) (Fin.append Fin.elim0 (finPrefix (i : ℕ) i.isLt.le z)) =
          U (i : ℕ) (finPrefix (i : ℕ) i.isLt.le z) := fun i z ↦
      apply_zero_add_append U (i : ℕ) (finPrefix (i : ℕ) i.isLt.le z)
    let Δζ : Fin N → ℝ := fun i ↦
      parisiCDF ζ₀ ((i : ℝ) / (N : ℝ)) - parisiCDF ζ₁ ((i : ℝ) / (N : ℝ))
    let u₁ : Fin N → ℝ := fun i ↦ U (i : ℕ) (finPrefix (i : ℕ) i.isLt.le (w + s₁))
    let u₂ : Fin N → ℝ := fun i ↦ U (i : ℕ) (finPrefix (i : ℕ) i.isLt.le (w + s₂))
    have hdiff₁ := parisiCtrlPathState_sub_eq_sum β ζ₀ ζ₁ n U N 0 (by simp [N]) Fin.elim0
      h h (w + s₁)
    have hdiff₂ := parisiCtrlPathState_sub_eq_sum β ζ₀ ζ₁ n U N 0 (by simp [N]) Fin.elim0
      h h (w + s₂)
    have h2N : (2 : ℝ) ^ n = (N : ℝ) := by simp [N]
    have hD₁ : X₀ (w + s₁) - X₁ (w + s₁) = ∑ i : Fin N, Δζ i * v i * u₁ i := by
      dsimp only [X₀, X₁]
      rw [hdiff₁, sub_self, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [Δζ, v, u₁]
      rw [hU_eq i (w + s₁), zero_add, h2N]
    have hD₂ : X₀ (w + s₂) - X₁ (w + s₂) = ∑ i : Fin N, Δζ i * v i * u₂ i := by
      dsimp only [X₀, X₁]
      rw [hdiff₂, sub_self, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [Δζ, v, u₂]
      rw [hU_eq i (w + s₂), zero_add, h2N]
    have h_ka_cancel : ∀ i : Fin N, (i : ℕ) < k_a → u₁ i = u₂ i := fun i hi ↦ by
      have hpre : finPrefix (i : ℕ) i.isLt.le (w + s₁) =
          finPrefix (i : ℕ) i.isLt.le (w + s₂) := by
        ext j; have hj : (j : ℕ) < k_a := lt_trans j.isLt hi; simp [finPrefix_def, s₁, s₂, hj]
      simp [u₁, u₂, hpre]
    have hΔ_bd : ∀ i : Fin N, |Δζ i| ≤ 1 := fun i ↦
      abs_le.mpr ⟨by linarith [parisiCDF_nonnegGen ζ₀ ((i : ℝ) / (N : ℝ)),
          parisiCDF_le_oneGen ζ₁ ((i : ℝ) / (N : ℝ))],
        by linarith [parisiCDF_le_oneGen ζ₀ ((i : ℝ) / (N : ℝ)),
          parisiCDF_nonnegGen ζ₁ ((i : ℝ) / (N : ℝ))]⟩
    have hu_bd : ∀ (z : Fin N → ℝ) (i : Fin N),
        |U (i : ℕ) (finPrefix (i : ℕ) i.isLt.le z)| ≤ 1 := fun z i ↦ hUb (i : ℕ) _
    have hk1_lb_qa' : qₐ ≤ (k_1 : ℝ) / (N : ℝ) := by
      simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using hk1_lb_qa
    have hk2_ub_qb' : (k_2 : ℝ) / (N : ℝ) ≤ q_b := by
      simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using hk2_ub_qb
    have hterm_ge : ∀ i : Fin N,
        (if (i : ℕ) < k_a then (0 : ℝ)
          else if (i : ℕ) < k_1 then -(2 * v i)
          else if (i : ℕ) < k_2 then ((3 / 2 : ℝ) * δ) * v i
          else if (i : ℕ) < k_b then -(2 * v i)
          else -(C_d / M₀) * v i) ≤
        Δζ i * v i * (u₁ i - u₂ i) := by
      intro i
      by_cases h1 : (i : ℕ) < k_a
      · simp only [h1, ↓reduceIte, h_ka_cancel i h1, sub_self, mul_zero, le_refl]
      · simp only [h1, ↓reduceIte]
        have hka_i : k_a ≤ (i : ℕ) := Nat.le_of_not_lt h1
        have hu1 := hU_pos_bd i s₁ (hs₁_drift i hka_i i.isLt.le)
        by_cases h2 : (i : ℕ) < k_1
        · simp only [h2, ↓reduceIte]
          have hmag : |Δζ i * v i * (u₁ i - u₂ i)| ≤ 2 * v i := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hv_nn i)]
            have hu12 : |u₁ i - u₂ i| ≤ 2 :=
              (abs_sub _ _).trans (by linarith [hu_bd (w + s₁) i, hu_bd (w + s₂) i])
            calc |Δζ i| * v i * |u₁ i - u₂ i|
                ≤ (1 * v i) * 2 :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (hΔ_bd i) (hv_nn i))
                    hu12 (abs_nonneg _) (mul_nonneg zero_le_one (hv_nn i))
              _ = 2 * v i := by ring
          exact neg_le_of_abs_le hmag
        · simp only [h2, ↓reduceIte]
          have hk1_i : k_1 ≤ (i : ℕ) := Nat.le_of_not_lt h2
          by_cases h3 : (i : ℕ) < k_2
          · simp only [h3, ↓reduceIte]
            have hq_mem : (i : ℝ) / (N : ℝ) ∈ Set.Icc qₐ q_b := by
              have hlo : qₐ ≤ (i : ℝ) / (N : ℝ) := by
                have hk_le : (k_1 : ℝ) / (N : ℝ) ≤ (i : ℝ) / (N : ℝ) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hk1_i) hN_pos.le
                linarith [hk1_lb_qa']
              have hhi : (i : ℝ) / (N : ℝ) ≤ q_b := by
                have hi_lt : (i : ℝ) / (N : ℝ) ≤ (k_2 : ℝ) / (N : ℝ) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast h3.le) hN_pos.le
                linarith [hk2_ub_qb']
              exact ⟨hlo, hhi⟩
            have hΔ_ge : δ ≤ Δζ i := hdiff _ hq_mem
            have hu2 := hU_neg_bd i s₂ (hs₂_mid_drift i hk1_i h3)
            have hudiff : (3 / 2 : ℝ) ≤ u₁ i - u₂ i := by linarith
            calc ((3 / 2 : ℝ) * δ) * v i = δ * v i * (3 / 2) := by ring
              _ ≤ Δζ i * v i * (u₁ i - u₂ i) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_right hΔ_ge (hv_nn i))
                  hudiff (by norm_num) (mul_nonneg (hδ.le.trans hΔ_ge) (hv_nn i))
          · simp only [h3, ↓reduceIte]
            by_cases h4 : (i : ℕ) < k_b
            · simp only [h4, ↓reduceIte]
              have hmag : |Δζ i * v i * (u₁ i - u₂ i)| ≤ 2 * v i := by
                rw [abs_mul, abs_mul, abs_of_nonneg (hv_nn i)]
                have hu12 : |u₁ i - u₂ i| ≤ 2 :=
                  (abs_sub _ _).trans (by linarith [hu_bd (w + s₁) i, hu_bd (w + s₂) i])
                calc |Δζ i| * v i * |u₁ i - u₂ i|
                    ≤ (1 * v i) * 2 :=
                      mul_le_mul (mul_le_mul_of_nonneg_right (hΔ_bd i) (hv_nn i))
                        hu12 (abs_nonneg _) (mul_nonneg zero_le_one (hv_nn i))
                  _ = 2 * v i := by ring
              exact neg_le_of_abs_le hmag
            · simp only [h4, ↓reduceIte]
              have hkb_i : k_b ≤ (i : ℕ) := Nat.le_of_not_lt h4
              have hu2 := hU_pos_bd i s₂ (hs₂_top_drift i hkb_i i.isLt.le)
              have hu12 : |u₁ i - u₂ i| ≤ C_d / M₀ :=
                abs_le.mpr ⟨by linarith, by linarith⟩
              have hmag : |Δζ i * v i * (u₁ i - u₂ i)| ≤ (C_d / M₀) * v i := by
                rw [abs_mul, abs_mul, abs_of_nonneg (hv_nn i)]
                calc |Δζ i| * v i * |u₁ i - u₂ i|
                    ≤ (1 * v i) * (C_d / M₀) :=
                      mul_le_mul (mul_le_mul_of_nonneg_right (hΔ_bd i) (hv_nn i))
                        hu12 (abs_nonneg _) (mul_nonneg zero_le_one (hv_nn i))
                  _ = (C_d / M₀) * v i := by ring
              calc -(C_d / M₀) * v i = -((C_d / M₀) * v i) := by ring
                _ ≤ _ := neg_le_of_abs_le hmag
    have hsum_lower : (29 / 128 : ℝ) * δ * Δv_ab ≤
        (X₀ (w + s₁) - X₁ (w + s₁)) - (X₀ (w + s₂) - X₁ (w + s₂)) := by
      rw [hD₁, hD₂, ← Finset.sum_sub_distrib]
      have hfac : ∀ i : Fin N,
          Δζ i * v i * u₁ i - Δζ i * v i * u₂ i =
            Δζ i * v i * (u₁ i - u₂ i) := fun i ↦ by ring
      simp_rw [hfac]
      have hite_split :
          (∑ i : Fin N, if (i : ℕ) < k_a then (0 : ℝ)
            else if (i : ℕ) < k_1 then -(2 * v i)
            else if (i : ℕ) < k_2 then ((3 / 2 : ℝ) * δ) * v i
            else if (i : ℕ) < k_b then -(2 * v i)
            else -(C_d / M₀) * v i) =
          -(2 * ∑ i : Fin N, if k_a ≤ (i : ℕ) ∧ (i : ℕ) < k_1 then v i else 0) +
          ((3 / 2 : ℝ) * δ) *
            (∑ i : Fin N, if k_1 ≤ (i : ℕ) ∧ (i : ℕ) < k_2 then v i else 0) -
          2 * (∑ i : Fin N, if k_2 ≤ (i : ℕ) ∧ (i : ℕ) < k_b then v i else 0) -
          (C_d / M₀) *
            (∑ i : Fin N, if k_b ≤ (i : ℕ) ∧ (i : ℕ) < N then v i else 0) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases h1 : (i : ℕ) < k_a
        · have h1a : ¬ (k_a ≤ (i : ℕ) ∧ (i : ℕ) < k_1) := fun h ↦ by omega
          have h1b : ¬ (k_1 ≤ (i : ℕ) ∧ (i : ℕ) < k_2) := fun h ↦ by omega
          have h1c : ¬ (k_2 ≤ (i : ℕ) ∧ (i : ℕ) < k_b) := fun h ↦ by omega
          have h1d : ¬ (k_b ≤ (i : ℕ) ∧ (i : ℕ) < N) := fun h ↦ by omega
          rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
            ite_eq_right_of_eq_false _ _ (eq_false h1a),
            ite_eq_right_of_eq_false _ _ (eq_false h1b),
            ite_eq_right_of_eq_false _ _ (eq_false h1c),
            ite_eq_right_of_eq_false _ _ (eq_false h1d)]; ring
        · by_cases h2 : (i : ℕ) < k_1
          · have h2a : k_a ≤ (i : ℕ) ∧ (i : ℕ) < k_1 := ⟨by omega, h2⟩
            have h2b : ¬ (k_1 ≤ (i : ℕ) ∧ (i : ℕ) < k_2) := fun h ↦ by omega
            have h2c : ¬ (k_2 ≤ (i : ℕ) ∧ (i : ℕ) < k_b) := fun h ↦ by omega
            have h2d : ¬ (k_b ≤ (i : ℕ) ∧ (i : ℕ) < N) := fun h ↦ by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
              ite_eq_left_of_eq_true _ _ (eq_true h2),
              ite_eq_left_of_eq_true _ _ (eq_true h2a),
              ite_eq_right_of_eq_false _ _ (eq_false h2b),
              ite_eq_right_of_eq_false _ _ (eq_false h2c),
              ite_eq_right_of_eq_false _ _ (eq_false h2d)]; ring
          · by_cases h3 : (i : ℕ) < k_2
            · have h3a : ¬ (k_a ≤ (i : ℕ) ∧ (i : ℕ) < k_1) := fun h ↦ h2 h.2
              have h3b : k_1 ≤ (i : ℕ) ∧ (i : ℕ) < k_2 := ⟨by omega, h3⟩
              have h3c : ¬ (k_2 ≤ (i : ℕ) ∧ (i : ℕ) < k_b) := fun h ↦ by omega
              have h3d : ¬ (k_b ≤ (i : ℕ) ∧ (i : ℕ) < N) := fun h ↦ by omega
              rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
                ite_eq_right_of_eq_false _ _ (eq_false h2),
                ite_eq_left_of_eq_true _ _ (eq_true h3),
                ite_eq_right_of_eq_false _ _ (eq_false h3a),
                ite_eq_left_of_eq_true _ _ (eq_true h3b),
                ite_eq_right_of_eq_false _ _ (eq_false h3c),
                ite_eq_right_of_eq_false _ _ (eq_false h3d)]; ring
            · by_cases h4 : (i : ℕ) < k_b
              · have h4a : ¬ (k_a ≤ (i : ℕ) ∧ (i : ℕ) < k_1) := fun h ↦ h2 h.2
                have h4b : ¬ (k_1 ≤ (i : ℕ) ∧ (i : ℕ) < k_2) := fun h ↦ h3 h.2
                have h4c : k_2 ≤ (i : ℕ) ∧ (i : ℕ) < k_b := ⟨by omega, h4⟩
                have h4d : ¬ (k_b ≤ (i : ℕ) ∧ (i : ℕ) < N) := fun h ↦ by omega
                rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
                  ite_eq_right_of_eq_false _ _ (eq_false h2),
                  ite_eq_right_of_eq_false _ _ (eq_false h3),
                  ite_eq_left_of_eq_true _ _ (eq_true h4),
                  ite_eq_right_of_eq_false _ _ (eq_false h4a),
                  ite_eq_right_of_eq_false _ _ (eq_false h4b),
                  ite_eq_left_of_eq_true _ _ (eq_true h4c),
                  ite_eq_right_of_eq_false _ _ (eq_false h4d)]; ring
              · have h5a : ¬ (k_a ≤ (i : ℕ) ∧ (i : ℕ) < k_1) := fun h ↦ h2 h.2
                have h5b : ¬ (k_1 ≤ (i : ℕ) ∧ (i : ℕ) < k_2) := fun h ↦ h3 h.2
                have h5c : ¬ (k_2 ≤ (i : ℕ) ∧ (i : ℕ) < k_b) := fun h ↦ h4 h.2
                have h5d : k_b ≤ (i : ℕ) ∧ (i : ℕ) < N := ⟨by omega, i.isLt⟩
                rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
                  ite_eq_right_of_eq_false _ _ (eq_false h2),
                  ite_eq_right_of_eq_false _ _ (eq_false h3),
                  ite_eq_right_of_eq_false _ _ (eq_false h4),
                  ite_eq_right_of_eq_false _ _ (eq_false h5a),
                  ite_eq_right_of_eq_false _ _ (eq_false h5b),
                  ite_eq_right_of_eq_false _ _ (eq_false h5c),
                  ite_eq_left_of_eq_true _ _ (eq_true h5d)]; ring
      have hge1 := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hterm_ge i
      rw [hite_split,
        sum_ite_v_eq n k_a k_1 hk_ord.2.1.le (by omega),
        sum_ite_v_eq n k_1 k_2 hk_ord.2.2.1.le (by omega),
        sum_ite_v_eq n k_2 k_b hk_ord.2.2.2.1.le (by omega),
        sum_ite_v_eq n k_b N hk_ord.2.2.2.2.le le_rfl,
        div_self hN_pos.ne', Nat.cast_pow, Nat.cast_ofNat, h2N] at hge1
      have h_err_ka1' : pSpinCovDeriv β ((k_1 : ℝ) / (N : ℝ)) -
          pSpinCovDeriv β ((k_a : ℝ) / (N : ℝ)) < (δ * Δv_ab) / 32 := by
        simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using h_err_ka1
      have h_err_k2b' : pSpinCovDeriv β q_b -
          pSpinCovDeriv β ((k_2 : ℝ) / (N : ℝ)) < (δ * Δv_ab) / 32 := by
        simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using h_err_k2b
      have h_mid_ge' : Δv_ab / 4 ≤ pSpinCovDeriv β ((k_2 : ℝ) / (N : ℝ)) -
          pSpinCovDeriv β ((k_1 : ℝ) / (N : ℝ)) := by
        simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using h_mid_ge
      have hk2_le_kb : pSpinCovDeriv β ((k_2 : ℝ) / (N : ℝ)) ≤
          pSpinCovDeriv β ((k_b : ℝ) / (N : ℝ)) :=
        monotoneOn_pSpinCovDeriv hβ
          ⟨by positivity, by rw [div_le_one hN_pos]; exact_mod_cast (by omega : k_2 ≤ N)⟩
          ⟨by positivity, by rw [div_le_one hN_pos]; exact_mod_cast (by omega : k_b ≤ N)⟩
          (by gcongr; exact_mod_cast hk_ord.2.2.2.1.le)
      have hkb_ub_qb' : (k_b : ℝ) / (N : ℝ) ≤ q_b := by
        simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using hkb_ub_qb
      have hkb_le_qb := monotoneOn_pSpinCovDeriv hβ
        ⟨by positivity, by rw [div_le_one hN_pos]; exact_mod_cast (by omega : k_b ≤ N)⟩
        hqb_mem hkb_ub_qb'
      have htail_bd : (C_d / M₀) * (Vmax - pSpinCovDeriv β ((k_b : ℝ) / (N : ℝ))) ≤
          (3 / 128 : ℝ) * (δ * Δv_ab) := by
        have hsum_le : Vmax - pSpinCovDeriv β ((k_b : ℝ) / (N : ℝ)) ≤
            V₁ + (δ * Δv_ab) / 32 := by
          dsimp only [Vmax]; linarith only [hV₁_eq, hk2_le_kb, h_err_k2b']
        have hCM_nn : 0 ≤ C_d / M₀ := by
          rw [hC_d_def]
          exact div_nonneg (add_nonneg (Real.log_nonneg (by norm_num)) (by positivity))
            hM₀_pos.le
        have hmul1 : (C_d / M₀) * (Vmax - pSpinCovDeriv β ((k_b : ℝ) / (N : ℝ))) ≤
            (C_d / M₀) * V₁ + (C_d / M₀) * ((δ * Δv_ab) / 32) := by
          calc (C_d / M₀) * (Vmax - pSpinCovDeriv β ((k_b : ℝ) / (N : ℝ)))
              ≤ (C_d / M₀) * (V₁ + (δ * Δv_ab) / 32) := by gcongr
            _ = (C_d / M₀) * V₁ + (C_d / M₀) * ((δ * Δv_ab) / 32) := by ring
        have hmul2 : (C_d / M₀) * ((δ * Δv_ab) / 32) ≤
            (1 / 4 : ℝ) * ((δ * Δv_ab) / 32) := by
          gcongr
        linarith only [hV₁_CM₀, hmul1, hmul2]
      have h_err_k2b_kb : pSpinCovDeriv β ((k_b : ℝ) / (N : ℝ)) -
          pSpinCovDeriv β ((k_2 : ℝ) / (N : ℝ)) < (δ * Δv_ab) / 32 := by
        linarith only [hkb_le_qb, h_err_k2b']
      have hmid_mul : (3 / 2 : ℝ) * δ * (Δv_ab / 4) ≤
          (3 / 2 : ℝ) * δ * (pSpinCovDeriv β ((k_2 : ℝ) / (N : ℝ)) -
            pSpinCovDeriv β ((k_1 : ℝ) / (N : ℝ))) := by gcongr
      change (29 / 128 : ℝ) * δ * Δv_ab ≤ ∑ i : Fin N, Δζ i * v i * (u₁ i - u₂ i)
      have hVmax_eq : Vmax = pSpinCovDeriv β 1 := rfl
      linarith only [hge1, h_err_ka1', h_err_k2b_kb, hmid_mul, htail_bd, hVmax_eq]
    have hkappa_or : κ ≤ |X₀ (w + s₁) - X₁ (w + s₁)| ∨
        κ ≤ |X₀ (w + s₂) - X₁ (w + s₂)| := by
      by_contra hnot
      push Not at hnot
      have h1 := abs_lt.mp hnot.1
      have h2 := abs_lt.mp hnot.2
      rw [hκ_def] at h1 h2
      have hδΔv : 0 < δ * Δv_ab := mul_pos hδ hΔv
      linarith only [h1.2, h2.1, hsum_lower, hδΔv]
    rcases hkappa_or with hE1 | hE2
    · left; exact ⟨hX_le_R ζ₀ s₁ hs₁_bd, hX_le_R ζ₁ s₁ hs₁_bd, hE1⟩
    · right; exact ⟨hX_le_R ζ₀ s₂ hs₂_bd, hX_le_R ζ₁ s₂ hs₂_bd, hE2⟩
  have hm_union := measureReal_mono hcover (measure_ne_top μn _)
  have hm_add := measureReal_union_le (μ := μn) {w | w + s₁ ∈ E} {w | w + s₂ ∈ E}
  have hsh₁ := measureReal_pi_shift_le N s₁ hEm hρ_pos
  have hsh₂ := measureReal_pi_shift_le N s₂ hEm hρ_pos
  have hS_lt : μn.real E + ρ < 2 * ρ := by
    dsimp only [μn, E, N, X₀, X₁, U] at hE_lt ⊢; linarith only [hE_lt]
  have hsq2 : Real.sqrt 2 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have heK : Real.exp (K / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hval : Real.sqrt (2 * ρ) * Real.exp (K / 2) = Real.sqrt 2 / 8 := by
    rw [hρ_def, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    field_simp [heK]
  have hsh₁_lt : μn.real {w | w + s₁ ∈ E} < 3 / 8 := by
    have hsqrt_lt : Real.sqrt (μn.real E + ρ) < Real.sqrt (2 * ρ) :=
      Real.sqrt_lt_sqrt (add_nonneg MeasureTheory.measureReal_nonneg hρ_pos.le) hS_lt
    have hexp_le : Real.exp ((1 / 2 : ℝ) * ∑ i : Fin N, (s₁ i) ^ 2) ≤ Real.exp (K / 2) :=
      Real.exp_le_exp.mpr (by linarith only [hs₁_norm])
    have hprod_lt :
        Real.sqrt (μn.real E + ρ) * Real.exp ((1 / 2 : ℝ) * ∑ i : Fin N, (s₁ i) ^ 2) <
        Real.sqrt (2 * ρ) * Real.exp (K / 2) := by
      calc Real.sqrt (μn.real E + ρ) * Real.exp ((1 / 2 : ℝ) * ∑ i : Fin N, (s₁ i) ^ 2)
          ≤ Real.sqrt (μn.real E + ρ) * Real.exp (K / 2) := by gcongr
        _ < Real.sqrt (2 * ρ) * Real.exp (K / 2) := by gcongr
    linarith only [hsh₁, hprod_lt, hval, hsq2]
  have hsh₂_lt : μn.real {w | w + s₂ ∈ E} < 3 / 8 := by
    have hsqrt_lt : Real.sqrt (μn.real E + ρ) < Real.sqrt (2 * ρ) :=
      Real.sqrt_lt_sqrt (add_nonneg MeasureTheory.measureReal_nonneg hρ_pos.le) hS_lt
    have hexp_le : Real.exp ((1 / 2 : ℝ) * ∑ i : Fin N, (s₂ i) ^ 2) ≤ Real.exp (K / 2) :=
      Real.exp_le_exp.mpr (by linarith only [hs₂_norm])
    have hprod_lt :
        Real.sqrt (μn.real E + ρ) * Real.exp ((1 / 2 : ℝ) * ∑ i : Fin N, (s₂ i) ^ 2) <
        Real.sqrt (2 * ρ) * Real.exp (K / 2) := by
      calc Real.sqrt (μn.real E + ρ) * Real.exp ((1 / 2 : ℝ) * ∑ i : Fin N, (s₂ i) ^ 2)
          ≤ Real.sqrt (μn.real E + ρ) * Real.exp (K / 2) := by gcongr
        _ < Real.sqrt (2 * ρ) * Real.exp (K / 2) := by gcongr
    linarith only [hsh₂, hprod_lt, hval, hsq2]
  linarith only [hG_ge, hm_union, hm_add, hsh₁_lt, hsh₂_lt]

private lemma not_le_parisiFunctional_convexComb_of_Icc {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (hpos : 0 < pSpinCovSeries β 1) (h : ℝ)
    {a b : ℝ≥0∞} (hab : a + b = 1) (ha : 0 < a) (hb : 0 < b)
    (ζ₀ ζ₁ : ParisiMeasure)
    (hle : a.toReal * parisiFunctional β h ζ₀ + b.toReal * parisiFunctional β h ζ₁ ≤
      parisiFunctional β h (ProbabilityMeasure.convexComb hab ζ₀ ζ₁))
    {qₐ q_b δ : ℝ} (hqₐ : 0 < qₐ) (hqab : qₐ < q_b) (hqb : q_b < 1) (hδ : 0 < δ)
    (hdiff : ∀ t ∈ Set.Icc qₐ q_b, δ ≤ parisiCDF ζ₀ t - parisiCDF ζ₁ t) : False := by
  have hmono_strict := strictMonoOn_pSpinCovDeriv_of_pos hβ hpos
  let Vmax := pSpinCovDeriv β 1
  let V₀ := pSpinCovDeriv β qₐ
  let Δv_ab := pSpinCovDeriv β q_b - pSpinCovDeriv β qₐ
  let V₁ := pSpinCovDeriv β 1 - pSpinCovDeriv β q_b
  have hV₀ : 0 < V₀ := by
    have h0 : pSpinCovDeriv β 0 = 0 := pSpinCovDeriv_zero_right β
    rw [← h0]
    exact hmono_strict ⟨le_rfl, zero_le_one⟩ ⟨hqₐ.le, (hqab.trans hqb).le⟩ hqₐ
  have hΔv : 0 < Δv_ab := sub_pos.mpr
    (hmono_strict ⟨hqₐ.le, (hqab.trans hqb).le⟩ ⟨(hqₐ.trans hqab).le, hqb.le⟩ hqab)
  have hV₁ : 0 < V₁ := sub_pos.mpr
    (hmono_strict ⟨(hqₐ.trans hqab).le, hqb.le⟩ ⟨zero_le_one, le_rfl⟩ hqb)
  have hVmax : 0 ≤ Vmax := pSpinCovDeriv_one_nonneg β
  have huc : UniformContinuousOn (pSpinCovDeriv β) (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous
      ((continuousOn_pSpinCovDeriv hβ).mono (Set.Icc_subset_Icc (by norm_num) le_rfl))
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨r₁, hr₁, hr₁b⟩ := huc ((δ * Δv_ab) / 64) (by positivity)
  let ε : ℝ := min (r₁ / 2) ((q_b - qₐ) / 4)
  have hε : 0 < ε := lt_min (by positivity) (by linarith)
  let q₁ : ℝ := qₐ + ε
  let q₂ : ℝ := q_b - ε
  have hq_ord : qₐ < q₁ ∧ q₁ < q₂ ∧ q₂ < q_b := by
    have hle4 : ε ≤ (q_b - qₐ) / 4 := min_le_right _ _
    exact ⟨by linarith, by linarith, by linarith⟩
  have hq₁_mem : q₁ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith, by linarith [hq_ord.2.1, hq_ord.2.2]⟩
  have hq₂_mem : q₂ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hq_ord.1, hq_ord.2.1], by linarith⟩
  have hqₐ_mem : qₐ ∈ Set.Icc (0 : ℝ) 1 := ⟨hqₐ.le, (hqab.trans hqb).le⟩
  have hqb_mem : q_b ∈ Set.Icc (0 : ℝ) 1 := ⟨(hqₐ.trans hqab).le, hqb.le⟩
  have hvL_lt : pSpinCovDeriv β q₁ - pSpinCovDeriv β qₐ < (δ * Δv_ab) / 64 := by
    have hd : dist q₁ qₐ < r₁ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [min_le_left (r₁ / 2) ((q_b - qₐ) / 4)]
    have hclose := hr₁b q₁ hq₁_mem qₐ hqₐ_mem hd
    rw [Real.dist_eq] at hclose
    exact (abs_lt.mp hclose).2
  have hvR_lt : pSpinCovDeriv β q_b - pSpinCovDeriv β q₂ < (δ * Δv_ab) / 64 := by
    have hd : dist q_b q₂ < r₁ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [min_le_left (r₁ / 2) ((q_b - qₐ) / 4)]
    have hclose := hr₁b q_b hqb_mem q₂ hq₂_mem hd
    rw [Real.dist_eq] at hclose
    exact (abs_lt.mp hclose).2
  let v_L : ℝ := (1 / 2 : ℝ) * (pSpinCovDeriv β q₁ - pSpinCovDeriv β qₐ)
  let v_R : ℝ := (1 / 2 : ℝ) * (pSpinCovDeriv β q_b - pSpinCovDeriv β q₂)
  have hv_L : 0 < v_L := mul_pos (by norm_num) (sub_pos.mpr
    (hmono_strict hqₐ_mem hq₁_mem hq_ord.1))
  have hv_R : 0 < v_R := mul_pos (by norm_num) (sub_pos.mpr
    (hmono_strict hq₂_mem hqb_mem hq_ord.2.2))
  let C_d : ℝ := Real.log 2 + (1 / 2 : ℝ) * Vmax
  have hC_d : 0 ≤ C_d := add_nonneg (Real.log_nonneg (by norm_num)) (by positivity)
  let M₀ : ℝ := max 1 (max (4 * C_d) (64 * (V₁ + 1) * C_d / (δ * Δv_ab) + 1))
  have hM₀_pos : 0 < M₀ := by have : 1 ≤ M₀ := le_max_left _ _; linarith
  have hCM₀ : C_d / M₀ ≤ 1 / 4 := by
    rw [div_le_iff₀ hM₀_pos]
    have hle : 4 * C_d ≤ M₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have hV₁_CM₀ : V₁ * (C_d / M₀) ≤ (δ * Δv_ab) / 64 := by
    have hle : 64 * (V₁ + 1) * C_d / (δ * Δv_ab) ≤ M₀ := by
      have h1 : 64 * (V₁ + 1) * C_d / (δ * Δv_ab) + 1 ≤ M₀ :=
        le_trans (le_max_right (4 * C_d) (64 * (V₁ + 1) * C_d / (δ * Δv_ab) + 1))
          (le_max_right 1 _)
      linarith only [h1]
    rw [div_le_iff₀ (by positivity)] at hle
    have hdiv : C_d / M₀ ≤ (δ * Δv_ab) / (64 * (V₁ + 1)) := by
      rw [div_le_div_iff₀ hM₀_pos (by positivity)]
      linarith only [hle]
    calc V₁ * (C_d / M₀) ≤ V₁ * ((δ * Δv_ab) / (64 * (V₁ + 1))) := by gcongr
      _ ≤ (V₁ + 1) * ((δ * Δv_ab) / (64 * (V₁ + 1))) := by gcongr; linarith only []
      _ = (δ * Δv_ab) / 64 := by field_simp [(by positivity : (0 : ℝ) < V₁ + 1).ne']
  let B₀ : ℝ := 4 * Real.sqrt (Vmax + 1) + 1
  have hB₀ : 0 < B₀ := by positivity
  have hB₀_sq : 16 * (Vmax + 1) ≤ B₀ ^ 2 := by
    dsimp only [B₀]
    have hsq : Real.sqrt (Vmax + 1) ^ 2 = Vmax + 1 := Real.sq_sqrt (by linarith)
    nlinarith [Real.sqrt_nonneg (Vmax + 1)]
  let A₁ : ℝ := (M₀ + B₀ + Vmax + |h|) / V₀
  let A₂ : ℝ := (A₁ * Vmax + M₀ + B₀ + Vmax + |h|) / v_L
  let A₃ : ℝ := (A₂ * Vmax + M₀ + B₀ + Vmax + |h|) / v_R
  have hA₁ : 0 ≤ A₁ := by positivity
  have hA₂ : 0 ≤ A₂ := by positivity
  have hA₃ : 0 ≤ A₃ := by positivity
  let K : ℝ := (A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2) * Vmax
  let R : ℝ := |h| + B₀ + (A₁ + A₂ + A₃) * Vmax + Vmax
  have hR : 0 ≤ R := by positivity
  let κ : ℝ := (3 / 32 : ℝ) * δ * Δv_ab
  have hκ : 0 < κ := by positivity
  let ρ : ℝ := (1 / (8 * Real.exp (K / 2))) ^ 2
  have hρ : 0 < ρ := by positivity
  let η₁ : ℝ := min (v_L / 2) (min (v_R / 2) (min (Δv_ab / 8) ((δ * Δv_ab) / 128)))
  obtain ⟨r₂, hr₂, hr₂b⟩ := huc η₁ (by positivity)
  have hgap_lim := tendsto_measureReal_gap_event hβ h hab ha hb ζ₀ ζ₁ hle hR hκ
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.1 hgap_lim).2 ρ hρ)
  let thr : ℝ := min r₂ (min (min qₐ (1 - q_b)) (ε / 4))
  have hthr : 0 < thr := lt_min hr₂ (lt_min (lt_min hqₐ (by linarith)) (by positivity))
  have hpow_atTop : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp ((tendsto_order.1 hpow_atTop).2 thr hthr)
  let n : ℕ := max N₁ N₂
  let ζm := ProbabilityMeasure.convexComb hab ζ₀ ζ₁
  have hE_lt : (Measure.pi fun _ : Fin (2 ^ n) ↦ gaussianReal 0 1).real
      {w |
        |parisiCtrlPathState β ζ₀ n (parisiOptCtrl β ζm n h)
            (2 ^ n) 0 Fin.elim0 h w| ≤ R ∧
        |parisiCtrlPathState β ζ₁ n (parisiOptCtrl β ζm n h)
            (2 ^ n) 0 Fin.elim0 h w| ≤ R ∧
        κ ≤ |parisiCtrlPathState β ζ₀ n (parisiOptCtrl β ζm n h) (2 ^ n) 0 Fin.elim0 h w -
          parisiCtrlPathState β ζ₁ n (parisiOptCtrl β ζm n h) (2 ^ n) 0
            Fin.elim0 h w|} < ρ :=
    hN₁ n (le_max_left _ _)
  let N : ℕ := 2 ^ n
  have hpow_lt : 1 / (N : ℝ) < thr := by
    have h := hN₂ n (le_max_right _ _)
    dsimp only [N]
    rw [one_div, Nat.cast_pow, Nat.cast_ofNat, ← inv_pow]
    simpa only [one_div] using h
  have hpow_r₂ : 1 / (N : ℝ) < r₂ := lt_of_lt_of_le hpow_lt (min_le_left _ _)
  have hpow_eps : 1 / (N : ℝ) < ε / 4 :=
    lt_of_lt_of_le hpow_lt (le_trans (min_le_right _ _) (min_le_right _ _))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let k_a : ℕ := Nat.ceil (qₐ * (N : ℝ))
  let k_1 : ℕ := Nat.ceil (q₁ * (N : ℝ))
  let k_2 : ℕ := Nat.floor (q₂ * (N : ℝ))
  let k_b : ℕ := Nat.floor (q_b * (N : ℝ))
  have hq₂_nn : 0 ≤ q₂ := by linarith only [hqₐ, hq_ord.1, hq_ord.2.1]
  have hqb_nn : 0 ≤ q_b := by linarith only [hqₐ, hqab]
  have hka_lb : qₐ ≤ (k_a : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ hN_pos]; exact Nat.le_ceil _
  have hka_ub : (k_a : ℝ) / (N : ℝ) < qₐ + 1 / (N : ℝ) := by
    rw [div_lt_iff₀ hN_pos, add_mul, one_div, inv_mul_cancel₀ hN_pos.ne']
    exact Nat.ceil_lt_add_one (by positivity)
  have hk1_lb : q₁ ≤ (k_1 : ℝ) / (N : ℝ) := by
    rw [le_div_iff₀ hN_pos]; exact Nat.le_ceil _
  have hk1_ub : (k_1 : ℝ) / (N : ℝ) < q₁ + 1 / (N : ℝ) := by
    rw [div_lt_iff₀ hN_pos, add_mul, one_div, inv_mul_cancel₀ hN_pos.ne']
    exact Nat.ceil_lt_add_one (by positivity)
  have hk2_ub : (k_2 : ℝ) / (N : ℝ) ≤ q₂ := by
    rw [div_le_iff₀ hN_pos]; exact Nat.floor_le (mul_nonneg hq₂_nn hN_pos.le)
  have hk2_lb : q₂ - 1 / (N : ℝ) < (k_2 : ℝ) / (N : ℝ) := by
    rw [lt_div_iff₀ hN_pos, sub_mul, one_div, inv_mul_cancel₀ hN_pos.ne']
    exact Nat.sub_one_lt_floor _
  have hkb_ub : (k_b : ℝ) / (N : ℝ) ≤ q_b := by
    rw [div_le_iff₀ hN_pos]; exact Nat.floor_le (mul_nonneg hqb_nn hN_pos.le)
  have hkb_lb : q_b - 1 / (N : ℝ) < (k_b : ℝ) / (N : ℝ) := by
    rw [lt_div_iff₀ hN_pos, sub_mul, one_div, inv_mul_cancel₀ hN_pos.ne']
    exact Nat.sub_one_lt_floor _
  have hk_ordR : (0 : ℝ) < (k_a : ℝ) ∧ (k_a : ℝ) < (k_1 : ℝ) ∧
      (k_1 : ℝ) < (k_2 : ℝ) ∧ (k_2 : ℝ) < (k_b : ℝ) ∧ (k_b : ℝ) < (N : ℝ) := by
    have hpow_qa : 1 / (N : ℝ) < qₐ :=
      lt_of_lt_of_le hpow_lt (le_trans (min_le_right _ _) (le_trans (min_le_left _ _)
        (min_le_left _ _)))
    have hpow_qb : 1 / (N : ℝ) < 1 - q_b :=
      lt_of_lt_of_le hpow_lt (le_trans (min_le_right _ _) (le_trans (min_le_left _ _)
        (min_le_right _ _)))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h0 : 0 < qₐ * (N : ℝ) := mul_pos hqₐ hN_pos
      linarith only [h0, Nat.le_ceil (qₐ * (N : ℝ))]
    · rw [← div_lt_div_iff_of_pos_right hN_pos]
      have : qₐ + 1 / (N : ℝ) < q₁ := by dsimp only [q₁]; linarith only [hpow_eps, hε]
      linarith only [hka_ub, hk1_lb, this]
    · rw [← div_lt_div_iff_of_pos_right hN_pos]
      have hε_le : ε ≤ (q_b - qₐ) / 4 := min_le_right _ _
      have : q₁ + 1 / (N : ℝ) < q₂ - 1 / (N : ℝ) := by
        dsimp only [q₁, q₂]; linarith only [hpow_eps, hε, hε_le]
      linarith only [hk1_ub, hk2_lb, this]
    · rw [← div_lt_div_iff_of_pos_right hN_pos]
      have : q₂ < q_b - 1 / (N : ℝ) := by dsimp only [q₂]; linarith only [hpow_eps, hε]
      linarith only [hk2_ub, hkb_lb, this]
    · rw [← div_lt_one hN_pos]; linarith only [hkb_ub, hqb]
  have hk_ord : 0 < k_a ∧ k_a < k_1 ∧ k_1 < k_2 ∧ k_2 < k_b ∧ k_b < N :=
    ⟨Nat.cast_pos.mp hk_ordR.1, by exact_mod_cast hk_ordR.2.1,
      by exact_mod_cast hk_ordR.2.2.1, by exact_mod_cast hk_ordR.2.2.2.1,
      by exact_mod_cast hk_ordR.2.2.2.2⟩
  have hδΔv : 0 < δ * Δv_ab := mul_pos hδ hΔv
  have h_err_ka1 :
      pSpinCovDeriv β ((k_1 : ℝ) / (N : ℝ)) - pSpinCovDeriv β ((k_a : ℝ) / (N : ℝ)) <
      (δ * Δv_ab) / 32 := by
    have h1 : dist ((k_1 : ℝ) / (N : ℝ)) q₁ < r₂ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hk1_lb)]
      linarith only [hk1_ub, hpow_r₂]
    have hq1_mem' : (k_1 : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one hN_pos]; exact_mod_cast (by omega : k_1 ≤ N)⟩
    have hc1 := hr₂b _ hq1_mem' q₁ hq₁_mem h1
    rw [Real.dist_eq] at hc1
    have hlt1 : pSpinCovDeriv β ((k_1 : ℝ) / (N : ℝ)) - pSpinCovDeriv β q₁ < η₁ :=
      (abs_lt.mp hc1).2
    have hlt2 : pSpinCovDeriv β qₐ ≤ pSpinCovDeriv β ((k_a : ℝ) / (N : ℝ)) :=
      monotoneOn_pSpinCovDeriv hβ hqₐ_mem
        ⟨by positivity, by rw [div_le_one hN_pos]; exact_mod_cast (by omega : k_a ≤ N)⟩ hka_lb
    have hη_le : η₁ ≤ (δ * Δv_ab) / 128 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    linarith only [hvL_lt, hlt1, hlt2, hη_le, hδΔv]
  have h_err_k2b :
      pSpinCovDeriv β q_b - pSpinCovDeriv β ((k_2 : ℝ) / (N : ℝ)) <
      (δ * Δv_ab) / 32 := by
    have h1 : dist q₂ ((k_2 : ℝ) / (N : ℝ)) < r₂ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hk2_ub)]
      linarith only [hk2_lb, hpow_r₂]
    have hq2_mem' : (k_2 : ℝ) / (N : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one hN_pos]; exact_mod_cast (by omega : k_2 ≤ N)⟩
    have hc1 := hr₂b q₂ hq₂_mem _ hq2_mem' h1
    rw [Real.dist_eq] at hc1
    have hlt1 : pSpinCovDeriv β q₂ - pSpinCovDeriv β ((k_2 : ℝ) / (N : ℝ)) < η₁ :=
      (abs_lt.mp hc1).2
    have hη_le : η₁ ≤ (δ * Δv_ab) / 128 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    linarith only [hvR_lt, hlt1, hη_le, hδΔv]
  have h_mid_ge : Δv_ab / 4 ≤ pSpinCovDeriv β ((k_2 : ℝ) / (N : ℝ)) -
      pSpinCovDeriv β ((k_1 : ℝ) / (N : ℝ)) := by
    have h1 : dist ((k_1 : ℝ) / (N : ℝ)) q₁ < r₂ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hk1_lb)]
      linarith only [hk1_ub, hpow_r₂]
    have h2 : dist q₂ ((k_2 : ℝ) / (N : ℝ)) < r₂ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hk2_ub)]
      linarith only [hk2_lb, hpow_r₂]
    have hc1 := hr₂b _
      ⟨by positivity, by rw [div_le_one hN_pos]; exact_mod_cast (by omega : k_1 ≤ N)⟩
      q₁ hq₁_mem h1
    have hc2 := hr₂b q₂ hq₂_mem _
      ⟨by positivity, by rw [div_le_one hN_pos]; exact_mod_cast (by omega : k_2 ≤ N)⟩ h2
    rw [Real.dist_eq] at hc1 hc2
    have hη_le : η₁ ≤ Δv_ab / 8 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδ1 : δ ≤ 1 := by
      have hq := hdiff qₐ ⟨le_rfl, hqab.le⟩
      linarith only [hq, parisiCDF_le_oneGen ζ₀ qₐ, parisiCDF_nonnegGen ζ₁ qₐ]
    have hδ_le : (δ * Δv_ab) / 32 ≤ Δv_ab / 32 := by
      calc (δ * Δv_ab) / 32 ≤ (1 * Δv_ab) / 32 := by gcongr
        _ = Δv_ab / 32 := by ring
    have hΔeq : Δv_ab = pSpinCovDeriv β q_b - pSpinCovDeriv β qₐ := rfl
    linarith only [hΔeq, hvL_lt, hvR_lt, (abs_lt.mp hc1).2, (abs_lt.mp hc2).2,
      hη_le, hδ_le, hΔv]
  have hvL_ge : v_L ≤ pSpinCovDeriv β ((k_1 : ℝ) / (N : ℝ)) -
      pSpinCovDeriv β ((k_a : ℝ) / (N : ℝ)) := by
    have h1 : dist ((k_a : ℝ) / (N : ℝ)) qₐ < r₂ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hka_lb)]
      linarith only [hka_ub, hpow_r₂]
    have hc1 := hr₂b _
      ⟨by positivity, by rw [div_le_one hN_pos]; exact_mod_cast (by omega : k_a ≤ N)⟩
      qₐ hqₐ_mem h1
    rw [Real.dist_eq] at hc1
    have hle1 : pSpinCovDeriv β q₁ ≤ pSpinCovDeriv β ((k_1 : ℝ) / (N : ℝ)) :=
      monotoneOn_pSpinCovDeriv hβ hq₁_mem
        ⟨by positivity, by rw [div_le_one hN_pos]; exact_mod_cast (by omega : k_1 ≤ N)⟩ hk1_lb
    have hη_le : η₁ ≤ v_L / 2 := min_le_left _ _
    have hvLeq : v_L = (1 / 2 : ℝ) * (pSpinCovDeriv β q₁ - pSpinCovDeriv β qₐ) := rfl
    linarith only [hvLeq, (abs_lt.mp hc1).2, hle1, hη_le, hv_L]
  have hvR_ge : v_R ≤ pSpinCovDeriv β ((k_b : ℝ) / (N : ℝ)) -
      pSpinCovDeriv β ((k_2 : ℝ) / (N : ℝ)) := by
    have h1 : dist q_b ((k_b : ℝ) / (N : ℝ)) < r₂ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hkb_ub)]
      linarith only [hkb_lb, hpow_r₂]
    have hc1 := hr₂b q_b hqb_mem _
      ⟨by positivity, by rw [div_le_one hN_pos]; exact_mod_cast (by omega : k_b ≤ N)⟩ h1
    rw [Real.dist_eq] at hc1
    have hle2 : pSpinCovDeriv β ((k_2 : ℝ) / (N : ℝ)) ≤ pSpinCovDeriv β q₂ :=
      monotoneOn_pSpinCovDeriv hβ
        ⟨by positivity, by rw [div_le_one hN_pos]; exact_mod_cast (by omega : k_2 ≤ N)⟩
        hq₂_mem hk2_ub
    have hη_le : η₁ ≤ v_R / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hvReq : v_R = (1 / 2 : ℝ) * (pSpinCovDeriv β q_b - pSpinCovDeriv β q₂) := rfl
    linarith only [hvReq, (abs_lt.mp hc1).2, hle2, hη_le, hv_R]
  have hVka_ge : V₀ ≤ pSpinCovDeriv β ((k_a : ℝ) / (N : ℝ)) :=
    monotoneOn_pSpinCovDeriv hβ hqₐ_mem
      ⟨by positivity, by rw [div_le_one hN_pos]; exact_mod_cast (by omega : k_a ≤ N)⟩ hka_lb
  exact not_le_parisiFunctional_convexComb_dyadic hβ h ζ₀ ζ₁ ζm hV₀ hΔv hv_L hv_R
    hM₀_pos hCM₀ hV₁_CM₀ hB₀ hB₀_sq hA₁ hA₂ hA₃
    (div_mul_cancel₀ _ hV₀.ne') (div_mul_cancel₀ _ hv_L.ne') (div_mul_cancel₀ _ hv_R.ne')
    rfl rfl rfl hρ rfl rfl hδ hqab hqₐ_mem hqb_mem hdiff n k_a k_1 k_2 k_b hk_ord
    (by simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using hk1_lb.trans' hq_ord.1.le)
    (by simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using hk2_ub.trans hq_ord.2.2.le)
    (by simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using hkb_ub)
    (by simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using hVka_ge) rfl
    (by simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using hvL_ge)
    (by simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using hvR_ge)
    (by simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using h_err_ka1)
    (by simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using h_err_k2b)
    (by simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using h_mid_ge) hE_lt

/-- Auffinger–Chen strict convexity of the Parisi functional `parisiFunctional β h`
whenever `0 < pSpinCovSeries β 1`. -/
theorem isStrictlyConvexParisiFunctional_parisiFunctional {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (hpos : 0 < pSpinCovSeries β 1) (h : ℝ) :
    IsStrictlyConvexParisiFunctional (parisiFunctional β h) := by
  intro ζ₀ ζ₁ hne a b hab ha hb
  by_contra hnot
  push Not at hnot
  have ha_pos : 0 < a := pos_iff_ne_zero.mpr ha
  have hb_pos : 0 < b := pos_iff_ne_zero.mpr hb
  obtain ⟨qₐ, q_b, δ, hqₐ, hqab, hqb, hδ, hdiff⟩ := exists_Icc_diff_ge_of_ne hne
  rcases hdiff with h01 | h10
  · exact not_le_parisiFunctional_convexComb_of_Icc hβ hpos h hab ha_pos hb_pos ζ₀ ζ₁ hnot
      hqₐ hqab hqb hδ h01
  · have hab' : b + a = 1 := (add_comm b a).trans hab
    have hcomb_eq : ProbabilityMeasure.convexComb hab' ζ₁ ζ₀ =
        ProbabilityMeasure.convexComb hab ζ₀ ζ₁ := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_convexComb, ProbabilityMeasure.toMeasure_convexComb,
        add_comm]
    have hnot' : b.toReal * parisiFunctional β h ζ₁ + a.toReal * parisiFunctional β h ζ₀ ≤
        parisiFunctional β h (ProbabilityMeasure.convexComb hab' ζ₁ ζ₀) := by
      rw [hcomb_eq]; linarith
    exact not_le_parisiFunctional_convexComb_of_Icc hβ hpos h hab' hb_pos ha_pos ζ₁ ζ₀ hnot'
      hqₐ hqab hqb hδ h10

/-- Existence and uniqueness under standard Lean axioms of the Parisi functional minimizer whenever
`0 < pSpinCovSeries β 1`. -/
theorem existsUnique_parisiMinimizer_pure {β : ℕ → ℝ}
    (hβ : IsAdmissiblePSpinWeights β) (hpos : 0 < pSpinCovSeries β 1) (h : ℝ) :
    ∃! ζStar : ParisiMeasure, parisiFunctional β h ζStar = parisiVariationalInf β h := by
  simpa only [parisiVariationalInf_def] using
    existsUnique_minimizer_of_continuous_strictlyConvex
      (continuous_parisiFunctionalGen hβ h)
      (isStrictlyConvexParisiFunctional_parisiFunctional hβ hpos h)

end StrictConvexity

end ProbabilityTheory
