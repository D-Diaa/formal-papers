module

public import PaperLib.Analysis.PDE.QuasilinearConormal.ConormalComparison
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# $L^1$ Contraction and Uniqueness for Classical Conormal Solutions

$L^1$-contraction and unconditional uniqueness principles for classical and forward-complete
solutions to one-dimensional quasilinear parabolic initial-boundary value problems in divergence
form with state-monotone nonlinear conormal boundary fluxes, proved via smooth strictly convex
regularizations of $|\cdot|$.

## Main results

* `PaperLib.QuasilinearConormal.l1_contraction_of_isClassicalConormalSolOn`,
  `PaperLib.QuasilinearConormal.l1_contraction_of_isClassicalConormalSol`: $L^1$ contraction on
  compact cylinders $[a, b] \times [0, T]$ and half-open cylinders $[a, b] \times [0, T)$ under
  state-monotone boundary fluxes.
* `PaperLib.QuasilinearConormal.eqOn_of_isClassicalConormalSolOn`,
  `PaperLib.QuasilinearConormal.eqOn_of_isClassicalConormalSol`: unconditional uniqueness of
  classical conormal solutions agreeing at $t = 0$.

## References

* H. W. Alt and S. Luckhaus, *Quasilinear elliptic-parabolic differential equations*, Math. Z.
  **183** (1983), no. 3, 311–341, `doi:10.1007/bf01176474`.
* O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural'ceva, *Linear and Quasi-linear Equations
  of Parabolic Type*, Translations of Mathematical Monographs, vol. 23, American Mathematical
  Society, 1968, `doi:10.1090/mmono/023`.
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  `doi:10.1142/3302`.
-/

public section

noncomputable section

namespace PaperLib.QuasilinearConormal

open MeasureTheory Set Filter
open scoped Topology Interval

private lemma exists_subhorizon_ge {T : ENNReal} {t : ℝ} (ht₀ : 0 ≤ t)
    (htT : ENNReal.ofReal t < T) : ∃ τ : ℝ, 0 < τ ∧ ENNReal.ofReal τ < T ∧ t ≤ τ := by
  rcases eq_or_ne T ⊤ with rfl | hT_top
  · exact ⟨t + 1, by linarith, ENNReal.ofReal_lt_top, by linarith⟩
  · have ht_lt : t < T.toReal := (ENNReal.ofReal_lt_iff_lt_toReal ht₀ hT_top).mp htT
    refine ⟨(t + T.toReal) / 2, by linarith, ?_, by linarith⟩
    exact (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hT_top).mpr (by linarith)

/-! ### $L^1$ contraction and uniqueness under monotone boundary fluxes -/

section L1ContractionAndUniqueness

private def smoothAbs (ε r : ℝ) : ℝ :=
  Real.sqrt (r ^ 2 + ε ^ 2) - ε

private def smoothAbsDeriv (ε r : ℝ) : ℝ :=
  r / Real.sqrt (r ^ 2 + ε ^ 2)

private def smoothAbsSecondDeriv (ε r : ℝ) : ℝ :=
  ε ^ 2 / (Real.sqrt (r ^ 2 + ε ^ 2)) ^ 3

private lemma abs_sub_smoothAbs_le {ε r : ℝ} (hε : 0 < ε) :
    0 ≤ |r| - smoothAbs ε r ∧ |r| - smoothAbs ε r ≤ ε := by
  have hsq : |r| ≤ Real.sqrt (r ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsq2 : Real.sqrt (r ^ 2 + ε ^ 2) ≤ |r| + ε := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ |r| + ε)]
    refine Real.sqrt_le_sqrt ?_
    rw [← sq_abs r]
    nlinarith [abs_nonneg r]
  dsimp [smoothAbs]
  exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_smoothAbs {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    HasDerivAt (smoothAbs ε) (smoothAbsDeriv ε r) r := by
  have hne : r ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have hbase : HasDerivAt (fun x : ℝ ↦ x ^ 2 + ε ^ 2) (2 * r) r := by
    simpa using (((hasDerivAt_id' r).pow 2).add_const (ε ^ 2))
  refine ((hbase.sqrt hne).sub_const ε).congr_deriv ?_
  dsimp [smoothAbsDeriv]
  have hsq_pos : 0 < Real.sqrt (r ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  field_simp [hsq_pos.ne']

private lemma hasDerivAt_smoothAbsDeriv {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    HasDerivAt (smoothAbsDeriv ε) (smoothAbsSecondDeriv ε r) r := by
  have hne : r ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have hsq_pos : 0 < Real.sqrt (r ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hbase : HasDerivAt (fun x : ℝ ↦ x ^ 2 + ε ^ 2) (2 * r) r := by
    simpa using (((hasDerivAt_id' r).pow 2).add_const (ε ^ 2))
  have hquot := (hasDerivAt_id' r).div (hbase.sqrt hne) hsq_pos.ne'
  refine hquot.congr_deriv ?_
  dsimp [smoothAbsSecondDeriv]
  have hsq_sq : Real.sqrt (r ^ 2 + ε ^ 2) ^ 2 = r ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  calc
    (1 * Real.sqrt (r ^ 2 + ε ^ 2) - r * (2 * r / (2 * Real.sqrt (r ^ 2 + ε ^ 2)))) /
        Real.sqrt (r ^ 2 + ε ^ 2) ^ 2 =
        (Real.sqrt (r ^ 2 + ε ^ 2) ^ 2 - r ^ 2) / Real.sqrt (r ^ 2 + ε ^ 2) ^ 3 := by
      field_simp [hsq_pos.ne']
    _ = ε ^ 2 / Real.sqrt (r ^ 2 + ε ^ 2) ^ 3 := by rw [hsq_sq]; ring

private lemma abs_smoothAbsDeriv_le_one {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    |smoothAbsDeriv ε r| ≤ 1 := by
  have hsq_pos : 0 < Real.sqrt (r ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hle : |r| ≤ Real.sqrt (r ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  dsimp [smoothAbsDeriv]
  rw [abs_div, abs_of_pos hsq_pos, div_le_one hsq_pos]
  exact hle

private lemma mul_smoothAbsDeriv_nonneg {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    0 ≤ r * smoothAbsDeriv ε r := by
  dsimp [smoothAbsDeriv]
  rw [← mul_div_assoc, ← sq]
  positivity

private lemma tendsto_smoothAbsDeriv (r : ℝ) :
    Tendsto (fun n : ℕ ↦ smoothAbsDeriv (1 / ((n : ℝ) + 1)) r) atTop
      (𝓝 (if 0 < r then 1 else if r < 0 then -1 else 0)) := by
  have heps : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hcont_of_ne (hr : r ≠ 0) : ContinuousAt (fun ε : ℝ ↦ smoothAbsDeriv ε r) 0 := by
    unfold smoothAbsDeriv
    refine ContinuousAt.div continuousAt_const (ContinuousAt.sqrt ?_) ?_
    · fun_prop
    · exact Real.sqrt_ne_zero'.mpr (by positivity)
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · have hite : (if 0 < r then (1 : ℝ) else if r < 0 then -1 else 0) = -1 := by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hr_neg.le),
        ite_eq_left_iff.mpr fun h ↦ absurd hr_neg h]
    have hval : smoothAbsDeriv 0 r = -1 := by
      dsimp [smoothAbsDeriv]
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg hr_neg]
      field_simp [hr_neg.ne]
    exact (hite.trans hval.symm) ▸ (hcont_of_ne hr_neg.ne).tendsto.comp heps
  · simp [smoothAbsDeriv]
  · have hite : (if 0 < r then (1 : ℝ) else if r < 0 then -1 else 0) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd hr_pos h
    have hval : smoothAbsDeriv 0 r = 1 := by
      dsimp [smoothAbsDeriv]
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_pos hr_pos]
      field_simp [hr_pos.ne']
    exact (hite.trans hval.symm) ▸ (hcont_of_ne hr_pos.ne').tendsto.comp heps

private lemma continuousOn_intervalIntegral_ab {a b t₁ t₂ : ℝ} (hab : a ≤ b)
    {G : ℝ → ℝ → ℝ} (hG : ContinuousOn (Function.uncurry G) (Set.Icc a b ×ˢ Set.Icc t₁ t₂)) :
    ContinuousOn (fun s ↦ ∫ x in a..b, G x s) (Set.Icc t₁ t₂) := by
  have huG : UniformContinuousOn (Function.uncurry G) (Set.Icc a b ×ˢ Set.Icc t₁ t₂) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG
  let L : ℝ := max (b - a) 1
  have hL : 0 < L := lt_of_lt_of_le one_pos (le_max_right _ _)
  rw [Metric.continuousOn_iff]
  intro s₀ hs₀ ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huG (ε / (2 * L)) (by positivity)
  refine ⟨δ, hδ, fun s hs hss₀ ↦ ?_⟩
  have hslice : ∀ t ∈ Set.Icc t₁ t₂, IntervalIntegrable (fun x ↦ G x t) volume a b := fun t ht' ↦
    (hG.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, ht'⟩)
      |>.intervalIntegrable_of_Icc hab
  have hdiff_int : IntervalIntegrable (fun x ↦ |G x s - G x s₀|) volume a b :=
    ((hG.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs⟩).sub
      (hG.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs₀⟩)).abs
      |>.intervalIntegrable_of_Icc hab
  have hpt : ∀ x ∈ Set.Icc a b, |G x s - G x s₀| ≤ ε / (2 * L) := fun x hx ↦ by
    have hd : dist (x, s) (x, s₀) < δ := by
      simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hss₀
    have hlt := hdist (x, s) ⟨hx, hs⟩ (x, s₀) ⟨hx, hs₀⟩ hd
    simpa only [Real.dist_eq, Function.uncurry_apply_pair] using hlt.le
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hslice s hs) (hslice s₀ hs₀)]
  calc
    |∫ x in a..b, (G x s - G x s₀)| ≤ ∫ x in a..b, |G x s - G x s₀| :=
      intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ _ in a..b, ε / (2 * L) :=
      intervalIntegral.integral_mono_on hab hdiff_int intervalIntegrable_const hpt
    _ = (ε / (2 * L)) * (b - a) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    _ ≤ (ε / (2 * L)) * L :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    _ < ε := by
      have heq : ε / (2 * L) * L = ε / 2 := by field_simp [hL.ne']
      linarith [half_lt_self hε]

private lemma hasDerivAt_smoothAbsIntegral {a b t₁ t₂ T ε : ℝ} (hab : a ≤ b) (ht₁ : 0 ≤ t₁)
    (ht₂ : t₂ ≤ T) (hε : 0 < ε) {e et : ℝ → ℝ → ℝ}
    (he_cont : ContinuousOn (Function.uncurry e) (Set.Icc a b ×ˢ Set.Icc 0 T))
    (het_cont : ContinuousOn (Function.uncurry et) (Set.Icc a b ×ˢ Set.Icc 0 T))
    (he_deriv : ∀ x ∈ Set.Icc a b, ∀ s ∈ Set.Ioo t₁ t₂, HasDerivAt (e x) (et x s) s)
    {s : ℝ} (hs : s ∈ Set.Ioo t₁ t₂) :
    HasDerivAt (fun τ ↦ ∫ x in a..b, smoothAbs ε (e x τ))
      (∫ x in a..b, smoothAbsDeriv ε (e x s) * et x s) s := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn het_cont
  let B' : ℝ := max B 0
  have : 0 ≤ B' := le_max_right _ _
  have hsub_t : Set.Icc t₁ t₂ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ht₁ ht₂
  have hφ_cont : Continuous (smoothAbs ε) :=
    continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_smoothAbs hε r).continuousAt
  have hφ'_cont : Continuous (smoothAbsDeriv ε) :=
    continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_smoothAbsDeriv hε r).continuousAt
  have hF_slice : ∀ τ ∈ Set.Ioo t₁ t₂, ContinuousOn (fun x ↦ smoothAbs ε (e x τ)) (Set.Icc a b) :=
    fun τ hτ ↦ hφ_cont.comp_continuousOn
      (he_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, hsub_t (mem_Icc_of_Ioo hτ)⟩)
  have hF'_slice : ContinuousOn (fun x ↦ smoothAbsDeriv ε (e x s) * et x s) (Set.Icc a b) :=
    (hφ'_cont.comp_continuousOn (he_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨hx, hsub_t (mem_Icc_of_Ioo hs)⟩)).mul
      (het_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, hsub_t (mem_Icc_of_Ioo hs)⟩)
  have hmeas : ∀ᶠ τ in 𝓝 s, AEStronglyMeasurable (fun x ↦ smoothAbs ε (e x τ))
      (volume.restrict (Ι a b)) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun τ hτ ↦ by
      rw [Set.uIoc_of_le hab]
      exact ((hF_slice τ hτ).intervalIntegrable_of_Icc hab).aestronglyMeasurable
  have hint_s : IntervalIntegrable (fun x ↦ smoothAbs ε (e x s)) volume a b :=
    (hF_slice s hs).intervalIntegrable_of_Icc hab
  have hmeas' : AEStronglyMeasurable (fun x ↦ smoothAbsDeriv ε (e x s) * et x s)
      (volume.restrict (Ι a b)) := by
    rw [Set.uIoc_of_le hab]
    exact (hF'_slice.intervalIntegrable_of_Icc hab).aestronglyMeasurable
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun τ x ↦ smoothAbs ε (e x τ)) (F' := fun τ x ↦ smoothAbsDeriv ε (e x τ) * et x τ)
    (bound := fun _ ↦ B') (Ioo_mem_nhds hs.1 hs.2) hmeas hint_s hmeas'
    (Eventually.of_forall fun x hx τ hτ ↦ by
      rw [Set.uIoc_of_le hab] at hx
      rw [Real.norm_eq_abs, abs_mul]
      have hb1 := abs_smoothAbsDeriv_le_one hε (e x τ)
      have hb2 : |et x τ| ≤ B' :=
        (hB (x, τ) ⟨⟨hx.1.le, hx.2⟩, hsub_t (mem_Icc_of_Ioo hτ)⟩).trans (le_max_left _ _)
      calc
        |smoothAbsDeriv ε (e x τ)| * |et x τ| ≤ 1 * B' :=
          mul_le_mul hb1 hb2 (abs_nonneg _) zero_le_one
        _ = B' := one_mul B')
    intervalIntegrable_const
    (Eventually.of_forall fun x hx τ hτ ↦ by
      rw [Set.uIoc_of_le hab] at hx
      exact (hasDerivAt_smoothAbs hε (e x τ)).comp τ (he_deriv x ⟨hx.1.le, hx.2⟩ τ hτ))).2

private lemma kato_spatial_ibp_nonpos {a b ε : ℝ} (hab : a < b) (hε : 0 < ε)
    {e w wx wxx : ℝ → ℝ}
    (hw_deriv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt w (wx x) (Set.Icc a b) x)
    (hwx_deriv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt wx (wxx x) (Set.Icc a b) x)
    (hw_cont : ContinuousOn w (Set.Icc a b))
    (hwx_cont : ContinuousOn wx (Set.Icc a b))
    (hwxx_cont : ContinuousOn wxx (Set.Icc a b))
    (hsign : ∀ x ∈ Set.Icc a b, (w x = 0 ↔ e x = 0) ∧ 0 ≤ e x * smoothAbsDeriv ε (w x))
    (hbca : 0 ≤ e a * wx a)
    (hbcb : e b * wx b ≤ 0) :
    ∫ x in a..b, smoothAbsDeriv ε (w x) * wxx x ≤ 0 := by
  have hu : ∀ x ∈ [[a, b]],
      HasDerivWithinAt (fun y ↦ smoothAbsDeriv ε (w y))
        (smoothAbsSecondDeriv ε (w x) * wx x) [[a, b]] x := fun x hx ↦ by
    rw [Set.uIcc_of_le hab.le] at hx ⊢
    exact (hasDerivAt_smoothAbsDeriv hε (w x)).comp_hasDerivWithinAt x (hw_deriv x hx)
  have hv : ∀ x ∈ [[a, b]], HasDerivWithinAt wx (wxx x) [[a, b]] x := fun x hx ↦ by
    rw [Set.uIcc_of_le hab.le] at hx ⊢
    exact hwx_deriv x hx
  have hφ''_cont : Continuous (smoothAbsSecondDeriv ε) := by
    unfold smoothAbsSecondDeriv
    refine Continuous.div continuous_const ((Continuous.sqrt ?_).pow 3) ?_
    · fun_prop
    · intro r; positivity
  have hu'_int : IntervalIntegrable (fun x ↦ smoothAbsSecondDeriv ε (w x) * wx x) volume a b :=
    ((hφ''_cont.comp_continuousOn hw_cont).mul hwx_cont).intervalIntegrable_of_Icc hab.le
  have hv'_int : IntervalIntegrable wxx volume a b := hwxx_cont.intervalIntegrable_of_Icc hab.le
  have hibp :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu hv hu'_int hv'_int
  have hquad_nonneg : 0 ≤ ∫ x in a..b, smoothAbsSecondDeriv ε (w x) * wx x * wx x := by
    refine intervalIntegral.integral_nonneg hab.le fun x _ ↦ ?_
    have hnn : 0 ≤ smoothAbsSecondDeriv ε (w x) := by
      dsimp [smoothAbsSecondDeriv]; positivity
    calc
      0 ≤ smoothAbsSecondDeriv ε (w x) * (wx x) ^ 2 := mul_nonneg hnn (sq_nonneg _)
      _ = smoothAbsSecondDeriv ε (w x) * wx x * wx x := by ring
  have hbdry_b : smoothAbsDeriv ε (w b) * wx b ≤ 0 := by
    have hb_mem : b ∈ Set.Icc a b := ⟨hab.le, le_rfl⟩
    by_cases heb : e b = 0
    · have hwb : w b = 0 := ((hsign b hb_mem).1).mpr heb
      simp [smoothAbsDeriv, hwb]
    · have heb_sq : 0 < e b ^ 2 := sq_pos_of_ne_zero heb
      have hprod : e b ^ 2 * (smoothAbsDeriv ε (w b) * wx b) ≤ 0 := by
        calc
          e b ^ 2 * (smoothAbsDeriv ε (w b) * wx b) =
              (e b * smoothAbsDeriv ε (w b)) * (e b * wx b) := by ring
          _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ((hsign b hb_mem).2) hbcb
      exact nonpos_of_mul_nonpos_right hprod heb_sq
  have hbdry_a : 0 ≤ smoothAbsDeriv ε (w a) * wx a := by
    have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab.le⟩
    by_cases hea : e a = 0
    · have hwa : w a = 0 := ((hsign a ha_mem).1).mpr hea
      simp [smoothAbsDeriv, hwa]
    · have hea_sq : 0 < e a ^ 2 := sq_pos_of_ne_zero hea
      have hprod : 0 ≤ e a ^ 2 * (smoothAbsDeriv ε (w a) * wx a) := by
        calc
          0 ≤ (e a * smoothAbsDeriv ε (w a)) * (e a * wx a) :=
            mul_nonneg ((hsign a ha_mem).2) hbca
          _ = e a ^ 2 * (smoothAbsDeriv ε (w a) * wx a) := by ring
      exact nonneg_of_mul_nonneg_right hprod hea_sq
  linarith

/-- **$L^1$ contraction principle** on `[a, b] × [0, T]` under state-monotone boundary fluxes: if
`Ψ ∈ C^2(ℝ)` satisfies `Ψ'(r) > 0` everywhere and `ψ_a(t, ·), ψ_b(t, ·)` are nondecreasing for
all `t ∈ [0, T]`, then any two classical conormal solutions `z₁, z₂` satisfy
`∫_a^b |z₁(x, t₂) - z₂(x, t₂)| dx ≤ ∫_a^b |z₁(x, t₁) - z₂(x, t₁)| dx` for `0 ≤ t₁ ≤ t₂ ≤ T`. -/
theorem l1_contraction_of_isClassicalConormalSolOn {β₁ β₂ a b T : ℝ} {Ψ : ℝ → ℝ}
    {ψa ψb : ℝ → ℝ → ℝ} {z₁₀ z₂₀ : ℝ → ℝ} {z₁ z₂ : ℝ → ℝ → ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hΨ' : ∀ r : ℝ, 0 < deriv Ψ r)
    (hmono : ∀ t ∈ Set.Icc 0 T, ∀ r₁ r₂ : ℝ,
      0 ≤ (r₁ - r₂) * (ψa t r₁ - ψa t r₂) ∧ 0 ≤ (r₁ - r₂) * (ψb t r₁ - ψb t r₂))
    (hz₁ : IsClassicalConormalSolOn β₁ a b T Ψ ψa ψb z₁₀ z₁)
    (hz₂ : IsClassicalConormalSolOn β₂ a b T Ψ ψa ψb z₂₀ z₂)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) :
    ∫ x in a..b, |z₁ x t₂ - z₂ x t₂| ≤ ∫ x in a..b, |z₁ x t₁ - z₂ x t₁| := by
  rcases eq_or_lt_of_le ht₁₂ with rfl | ht₁₂_lt
  · exact le_rfl
  obtain ⟨hab, _, hholder₁, _, hbc₁, _⟩ := isClassicalConormalSolOn_iff.mp hz₁
  obtain ⟨_, _, hholder₂, _, hbc₂, _⟩ := isClassicalConormalSolOn_iff.mp hz₂
  have hpde₁ := hz₁.pde_on_Icc hΨ
  have hpde₂ := hz₂.pde_on_Icc hΨ
  have hΨ_strict : StrictMono Ψ := strictMono_of_deriv_pos hΨ'
  have hΨ_diff : Differentiable ℝ Ψ := hΨ.differentiable (by norm_num)
  have hΨ'_cont : Continuous (deriv Ψ) := hΨ.continuous_deriv (by norm_num)
  have hΨ''_cont : Continuous (deriv (deriv Ψ)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hΨ).2.2.continuous_deriv le_rfl
  let Q : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc 0 T
  let e : ℝ → ℝ → ℝ := fun x s ↦ z₁ x s - z₂ x s
  let w : ℝ → ℝ → ℝ := fun x s ↦ Ψ (z₁ x s) - Ψ (z₂ x s)
  let et : ℝ → ℝ → ℝ := fun x s ↦ timeDerivOn 0 T z₁ x s - timeDerivOn 0 T z₂ x s
  let wx : ℝ → ℝ → ℝ := fun x s ↦
    spatialDerivOn a b (fun y ↦ Ψ (z₁ y s)) x - spatialDerivOn a b (fun y ↦ Ψ (z₂ y s)) x
  let wxx : ℝ → ℝ → ℝ := fun x s ↦
    spatialSecondDerivOn a b (fun y ↦ Ψ (z₁ y s)) x -
      spatialSecondDerivOn a b (fun y ↦ Ψ (z₂ y s)) x
  have he_cont : ContinuousOn (Function.uncurry e) Q :=
    hholder₁.continuousOn_uncurry.sub hholder₂.continuousOn_uncurry
  have het_cont : ContinuousOn (Function.uncurry et) Q :=
    hholder₁.continuousOn_timeDerivOn.sub hholder₂.continuousOn_timeDerivOn
  have hw_cont : ContinuousOn (Function.uncurry w) Q :=
    (hΨ.continuous.comp_continuousOn hholder₁.continuousOn_uncurry).sub
      (hΨ.continuous.comp_continuousOn hholder₂.continuousOn_uncurry)
  have hwx_comp : ∀ {z : ℝ → ℝ → ℝ} {β : ℝ}, MemIntervalParabolicHolder21 β a b 0 T z →
      ContinuousOn (fun p : ℝ × ℝ ↦ spatialDerivOn a b (fun y ↦ Ψ (z y p.2)) p.1) Q :=
    fun hz_h ↦ ((hΨ'_cont.comp_continuousOn hz_h.continuousOn_uncurry).mul
      hz_h.continuousOn_spatialDerivOn).congr fun ⟨x, s⟩ ⟨hx, hs⟩ ↦
        spatialDerivOn_comp_eq hΨ_diff
          (((memIntervalParabolicHolder21_iff.mp hz_h).2.2.2.2.1 s hs).differentiableOn
            (by norm_num)) hx
  have hwx_cont : ContinuousOn (Function.uncurry wx) Q :=
    (hwx_comp hholder₁).sub (hwx_comp hholder₂)
  have hwxx_comp : ∀ {z : ℝ → ℝ → ℝ} {β : ℝ}, MemIntervalParabolicHolder21 β a b 0 T z →
      ContinuousOn (fun p : ℝ × ℝ ↦ spatialSecondDerivOn a b (fun y ↦ Ψ (z y p.2)) p.1) Q :=
    fun hz_h ↦ (((hΨ''_cont.comp_continuousOn hz_h.continuousOn_uncurry).mul
      (hz_h.continuousOn_spatialDerivOn.pow 2)).add
      ((hΨ'_cont.comp_continuousOn hz_h.continuousOn_uncurry).mul
        hz_h.continuousOn_spatialSecondDerivOn)).congr fun ⟨x, s⟩ ⟨hx, hs⟩ ↦
      spatialSecondDerivOn_comp_eq hab hΨ
        ((memIntervalParabolicHolder21_iff.mp hz_h).2.2.2.2.1 s hs) hx
  have hwxx_cont : ContinuousOn (Function.uncurry wxx) Q :=
    (hwxx_comp hholder₁).sub (hwxx_comp hholder₂)
  have het_eq_wxx : ∀ x ∈ Set.Icc a b, ∀ s ∈ Set.Icc 0 T, et x s = wxx x s := fun x hx s hs ↦ by
    dsimp [et, wxx]; rw [hpde₁ x hx s hs, hpde₂ x hx s hs]
  have he_deriv_t : ∀ x ∈ Set.Icc a b, ∀ s ∈ Set.Ioo t₁ t₂, HasDerivAt (e x) (et x s) s :=
    fun x hx s hs ↦ by
      have hs_ioo : s ∈ Set.Ioo 0 T := ⟨lt_of_le_of_lt ht₁ hs.1, lt_of_lt_of_le hs.2 ht₂⟩
      have hd₁ : HasDerivAt (z₁ x) (timeDerivOn 0 T z₁ x s) s := by
        rw [timeDerivOn_apply]
        exact ((((memIntervalParabolicHolder21_iff.mp hholder₁).2.2.2.2.2.1 x hx).differentiableOn
          one_ne_zero s (mem_Icc_of_Ioo hs_ioo)).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds hs_ioo.1 hs_ioo.2)
      have hd₂ : HasDerivAt (z₂ x) (timeDerivOn 0 T z₂ x s) s := by
        rw [timeDerivOn_apply]
        exact ((((memIntervalParabolicHolder21_iff.mp hholder₂).2.2.2.2.2.1 x hx).differentiableOn
          one_ne_zero s (mem_Icc_of_Ioo hs_ioo)).hasDerivWithinAt).hasDerivAt
          (Icc_mem_nhds hs_ioo.1 hs_ioo.2)
      exact hd₁.sub hd₂
  have hw_deriv_x : ∀ s ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt (fun y ↦ w y s) (wx x s) (Set.Icc a b) x := fun s hs x hx ↦ by
    have hd₁ : DifferentiableOn ℝ (fun y ↦ Ψ (z₁ y s)) (Set.Icc a b) :=
      hΨ_diff.comp_differentiableOn
        (((memIntervalParabolicHolder21_iff.mp hholder₁).2.2.2.2.1 s hs).differentiableOn
          (by norm_num))
    have hd₂ : DifferentiableOn ℝ (fun y ↦ Ψ (z₂ y s)) (Set.Icc a b) :=
      hΨ_diff.comp_differentiableOn
        (((memIntervalParabolicHolder21_iff.mp hholder₂).2.2.2.2.1 s hs).differentiableOn
          (by norm_num))
    dsimp [w, wx]
    rw [spatialDerivOn_apply, spatialDerivOn_apply]
    exact (hd₁ x hx).hasDerivWithinAt.sub (hd₂ x hx).hasDerivWithinAt
  have hwx_deriv_x : ∀ s ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt (fun y ↦ wx y s) (wxx x s) (Set.Icc a b) x := fun s hs x hx ↦ by
    have hcd₁ : ContDiffOn ℝ 2 (fun y ↦ Ψ (z₁ y s)) (Set.Icc a b) :=
      hΨ.comp_contDiffOn ((memIntervalParabolicHolder21_iff.mp hholder₁).2.2.2.2.1 s hs)
    have hcd₂ : ContDiffOn ℝ 2 (fun y ↦ Ψ (z₂ y s)) (Set.Icc a b) :=
      hΨ.comp_contDiffOn ((memIntervalParabolicHolder21_iff.mp hholder₂).2.2.2.2.1 s hs)
    have hd₁ : HasDerivWithinAt (spatialDerivOn a b (fun y ↦ Ψ (z₁ y s)))
        (spatialSecondDerivOn a b (fun y ↦ Ψ (z₁ y s)) x) (Set.Icc a b) x := by
      rw [spatialDerivOn_def, spatialSecondDerivOn_def]
      exact ((hcd₁.derivWithin (uniqueDiffOn_Icc hab) (m := 1) (by norm_num)).differentiableOn
        one_ne_zero x hx).hasDerivWithinAt
    have hd₂ : HasDerivWithinAt (spatialDerivOn a b (fun y ↦ Ψ (z₂ y s)))
        (spatialSecondDerivOn a b (fun y ↦ Ψ (z₂ y s)) x) (Set.Icc a b) x := by
      rw [spatialDerivOn_def, spatialSecondDerivOn_def]
      exact ((hcd₂.derivWithin (uniqueDiffOn_Icc hab) (m := 1) (by norm_num)).differentiableOn
        one_ne_zero x hx).hasDerivWithinAt
    exact hd₁.sub hd₂
  have hsub_t : Set.Icc t₁ t₂ ⊆ Set.Icc 0 T := Set.Icc_subset_Icc ht₁ ht₂
  let rem : ℝ → ℝ → ℝ → ℝ := fun ε x s ↦
    (smoothAbsDeriv ε (e x s) - smoothAbsDeriv ε (w x s)) * et x s
  have hrem_cont : ∀ ε : ℝ, 0 < ε →
      ContinuousOn (Function.uncurry fun x s ↦ rem ε x s) (Set.Icc a b ×ˢ Set.Icc t₁ t₂) := by
    intro ε hε
    have hφ'_cont : Continuous (smoothAbsDeriv ε) :=
      continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_smoothAbsDeriv hε r).continuousAt
    have hsub_Q : Set.Icc a b ×ˢ Set.Icc t₁ t₂ ⊆ Q := Set.prod_mono_right hsub_t
    exact (((hφ'_cont.comp_continuousOn (he_cont.mono hsub_Q)).sub
      (hφ'_cont.comp_continuousOn (hw_cont.mono hsub_Q))).mul (het_cont.mono hsub_Q))
  have hstep_eps : ∀ ε : ℝ, 0 < ε →
      (∫ x in a..b, smoothAbs ε (e x t₂)) - (∫ x in a..b, smoothAbs ε (e x t₁)) ≤
        ∫ s in t₁..t₂, ∫ x in a..b, rem ε x s := by
    intro ε hε
    let E : ℝ → ℝ := fun s ↦ ∫ x in a..b, smoothAbs ε (e x s)
    let Rint : ℝ → ℝ := fun s ↦ ∫ x in a..b, rem ε x s
    let G : ℝ → ℝ := fun s ↦ E s - ∫ τ in t₁..s, Rint τ
    have hφ_cont : Continuous (smoothAbs ε) :=
      continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_smoothAbs hε r).continuousAt
    have hE_cont : ContinuousOn E (Set.Icc t₁ t₂) :=
      continuousOn_intervalIntegral_ab hab.le
        (hφ_cont.comp_continuousOn (he_cont.mono (Set.prod_mono_right hsub_t)))
    have hRint_cont : ContinuousOn Rint (Set.Icc t₁ t₂) :=
      continuousOn_intervalIntegral_ab hab.le (hrem_cont ε hε)
    have hRint_ext : ∃ Rext : ℝ → ℝ, Continuous Rext ∧ Set.EqOn Rint Rext (Set.Icc t₁ t₂) := by
      let Rext : ℝ → ℝ := fun s ↦ Rint (max t₁ (min t₂ s))
      refine ⟨Rext, continuousOn_univ.mp (hRint_cont.comp
        (continuous_const.max (continuous_const.min continuous_id)).continuousOn
        fun s _ ↦ ⟨le_max_left _ _, max_le ht₁₂_lt.le (min_le_left _ _)⟩), fun s hs ↦ ?_⟩
      dsimp [Rext]; rw [min_eq_right hs.2, max_eq_right hs.1]
    obtain ⟨Rext, hRext_cont, hRext_eq⟩ := hRint_ext
    have hG_deriv : ∀ s ∈ Set.Ioo t₁ t₂,
        HasDerivAt G ((∫ x in a..b, smoothAbsDeriv ε (e x s) * et x s) - Rint s) s := by
      intro s hs
      have hEd := hasDerivAt_smoothAbsIntegral hab.le ht₁ ht₂ hε he_cont het_cont he_deriv_t hs
      have hprim_d : HasDerivAt (fun τ ↦ ∫ u in t₁..τ, Rint u) (Rint s) s := by
        have heq_nhds : (fun τ ↦ ∫ u in t₁..τ, Rint u) =ᶠ[𝓝 s] fun τ ↦ ∫ u in t₁..τ, Rext u :=
          Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2) fun τ hτ ↦
            intervalIntegral.integral_congr fun u hu ↦ by
              rw [Set.uIcc_of_le hτ.1] at hu
              exact hRext_eq ⟨hu.1, hu.2.trans hτ.2⟩
        exact hRext_eq (mem_Icc_of_Ioo hs) ▸
          (hRext_cont.integral_hasStrictDerivAt t₁ s).hasDerivAt.congr_of_eventuallyEq heq_nhds
      exact hEd.sub hprim_d
    have hG_anti : AntitoneOn G (Set.Icc t₁ t₂) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ t₂) ?_ ?_ ?_
      · refine hE_cont.sub ?_
        have hprim_eq : Set.EqOn (fun s ↦ ∫ τ in t₁..s, Rint τ) (fun s ↦ ∫ τ in t₁..s, Rext τ)
            (Set.Icc t₁ t₂) := fun s hs ↦ intervalIntegral.integral_congr fun τ hτ ↦ by
          rw [Set.uIcc_of_le hs.1] at hτ
          exact hRext_eq ⟨hτ.1, hτ.2.trans hs.2⟩
        exact (continuous_iff_continuousAt.mpr fun s ↦
          (hRext_cont.integral_hasStrictDerivAt t₁ s).hasDerivAt.continuousAt).continuousOn.congr
          hprim_eq
      · rw [interior_Icc]
        exact fun s hs ↦ (hG_deriv s hs).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro s hs
        rw [(hG_deriv s hs).deriv]
        have hs_T : s ∈ Set.Icc 0 T := hsub_t (mem_Icc_of_Ioo hs)
        have hsplit : (∫ x in a..b, smoothAbsDeriv ε (e x s) * et x s) =
            (∫ x in a..b, smoothAbsDeriv ε (w x s) * wxx x s) + Rint s := by
          have hφ'_cont : Continuous (smoothAbsDeriv ε) :=
            continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_smoothAbsDeriv hε r).continuousAt
          have hint1 : IntervalIntegrable (fun x ↦ smoothAbsDeriv ε (w x s) * wxx x s) volume a b :=
            ((hφ'_cont.comp_continuousOn (hw_cont.comp (continuousOn_id.prodMk continuousOn_const)
              fun x hx ↦ ⟨hx, hs_T⟩)).mul
              (hwxx_cont.comp (continuousOn_id.prodMk continuousOn_const)
                fun x hx ↦ ⟨hx, hs_T⟩)).intervalIntegrable_of_Icc hab.le
          have hint2 : IntervalIntegrable (fun x ↦ rem ε x s) volume a b :=
            ((hrem_cont ε hε).comp (continuousOn_id.prodMk continuousOn_const)
              fun x hx ↦ ⟨hx, mem_Icc_of_Ioo hs⟩).intervalIntegrable_of_Icc hab.le
          rw [← intervalIntegral.integral_add hint1 hint2]
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [Set.uIcc_of_le hab.le] at hx
          dsimp [rem]
          rw [het_eq_wxx x hx s hs_T]; ring
        have hkato := kato_spatial_ibp_nonpos hab hε (hw_deriv_x s hs_T) (hwx_deriv_x s hs_T)
          (hw_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs_T⟩)
          (hwx_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs_T⟩)
          (hwxx_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs_T⟩)
          (fun x _ ↦ ⟨⟨fun hw0 ↦ sub_eq_zero.mpr (hΨ_strict.injective (sub_eq_zero.mp hw0)),
            fun he0 ↦ by
              have he0' : z₁ x s - z₂ x s = 0 := he0
              simp [w, sub_eq_zero.mp he0']⟩, by
              rcases lt_trichotomy (e x s) 0 with he_neg | he_zero | he_pos
              · have hw_neg : w x s < 0 := sub_neg.mpr (hΨ_strict (sub_neg.mp he_neg))
                have hφ_neg : smoothAbsDeriv ε (w x s) < 0 := by
                  dsimp [smoothAbsDeriv]
                  exact div_neg_of_neg_of_pos hw_neg (Real.sqrt_pos.mpr (by positivity))
                exact mul_nonneg_of_nonpos_of_nonpos he_neg.le hφ_neg.le
              · dsimp [e] at he_zero
                rw [he_zero, zero_mul]
              · have hw_pos : 0 < w x s := sub_pos.mpr (hΨ_strict (sub_pos.mp he_pos))
                exact mul_nonneg he_pos.le (div_nonneg hw_pos.le (Real.sqrt_nonneg _))⟩)
          (by
            obtain ⟨hb1a, _⟩ := hbc₁ s hs_T
            obtain ⟨hb2a, _⟩ := hbc₂ s hs_T
            have hwxa : wx a s = ψa s (z₁ a s) - ψa s (z₂ a s) := by
              dsimp [wx]; linarith
            rw [hwxa]
            exact (hmono s hs_T (z₁ a s) (z₂ a s)).1)
          (by
            obtain ⟨_, hb1b⟩ := hbc₁ s hs_T
            obtain ⟨_, hb2b⟩ := hbc₂ s hs_T
            have hwxb : wx b s = -(ψb s (z₁ b s) - ψb s (z₂ b s)) := by
              dsimp [wx]; linarith
            rw [hwxb, ← neg_mul_eq_mul_neg, neg_nonpos]
            exact (hmono s hs_T (z₁ b s) (z₂ b s)).2)
        linarith
    have hG_le := hG_anti ⟨le_rfl, ht₁₂_lt.le⟩ ⟨ht₁₂_lt.le, le_rfl⟩ ht₁₂_lt.le
    dsimp [G, E, Rint] at hG_le
    rw [intervalIntegral.integral_same, sub_zero] at hG_le
    linarith
  -- Pass to the limit ε_n = 1 / (n + 1) → 0⁺ via Dominated Convergence
  obtain ⟨B_et, hB_et⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn het_cont
  let M_et : ℝ := max B_et 0
  have : 0 ≤ M_et := le_max_right _ _
  let eps : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have heps_pos : ∀ n : ℕ, 0 < eps n := fun n ↦ by dsimp [eps]; positivity
  have heps_tendsto : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hrem_tendsto :
      Tendsto (fun n : ℕ ↦ ∫ s in t₁..t₂, ∫ x in a..b, rem (eps n) x s) atTop (𝓝 0) := by
    let H : ℕ → ℝ → ℝ := fun n s ↦ ∫ x in a..b, rem (eps n) x s
    have hH_tendsto : ∀ s ∈ Set.Icc t₁ t₂, Tendsto (fun n ↦ H n s) atTop (𝓝 0) := by
      intro s hs
      have hs_T : s ∈ Set.Icc 0 T := hsub_t hs
      have hslice_tendsto : Tendsto (fun n : ℕ ↦ ∫ x in a..b, rem (eps n) x s) atTop
          (𝓝 (∫ _ in a..b, (0 : ℝ))) := by
        simp only [intervalIntegral.integral_of_le hab.le]
        refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M_et)
          (fun n ↦ (((hrem_cont (eps n) (heps_pos n)).comp
            (continuousOn_id.prodMk continuousOn_const)
            fun x hx ↦ ⟨hx, hs⟩).intervalIntegrable_of_Icc hab.le).aestronglyMeasurable)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ by
            have hx_icc : x ∈ Set.Icc a b := ⟨hx.1.le, hx.2.trans le_rfl⟩
            dsimp [rem]
            simp only [abs_mul]
            have h1 : |smoothAbsDeriv (eps n) (e x s) - smoothAbsDeriv (eps n) (w x s)| ≤ 2 :=
              (abs_sub _ _).trans (by
                linarith [abs_smoothAbsDeriv_le_one (heps_pos n) (e x s),
                  abs_smoothAbsDeriv_le_one (heps_pos n) (w x s)])
            have h2 : |et x s| ≤ M_et :=
              (hB_et (x, s) ⟨hx_icc, hs_T⟩).trans (le_max_left _ _)
            calc
              |smoothAbsDeriv (eps n) (e x s) - smoothAbsDeriv (eps n) (w x s)| * |et x s| ≤
                  2 * M_et := mul_le_mul h1 h2 (abs_nonneg _) zero_le_two)
          (Eventually.of_forall fun x ↦ by
            have hsign_eq : (if 0 < e x s then (1 : ℝ) else if e x s < 0 then -1 else 0) =
                (if 0 < w x s then (1 : ℝ) else if w x s < 0 then -1 else 0) := by
              rcases lt_trichotomy (e x s) 0 with he_neg | he_zero | he_pos
              · have hw_neg : w x s < 0 := sub_neg.mpr (hΨ_strict (sub_neg.mp he_neg))
                simp [he_neg, hw_neg, not_lt.mpr he_neg.le, not_lt.mpr hw_neg.le]
              · have hw_zero : w x s = 0 := by
                  dsimp [e] at he_zero; simp [w, sub_eq_zero.mp he_zero]
                simp [he_zero, hw_zero]
              · have hw_pos : 0 < w x s := sub_pos.mpr (hΨ_strict (sub_pos.mp he_pos))
                simp [he_pos, hw_pos]
            have hdiff_lim : Tendsto
                (fun n : ℕ ↦ smoothAbsDeriv (eps n) (e x s) - smoothAbsDeriv (eps n) (w x s))
                atTop (𝓝 0) := by
              have hsub := (tendsto_smoothAbsDeriv (e x s)).sub (tendsto_smoothAbsDeriv (w x s))
              rw [hsign_eq, sub_self] at hsub
              exact hsub
            simpa using hdiff_lim.mul_const (et x s))
      simpa using hslice_tendsto
    simp only [intervalIntegral.integral_of_le ht₁₂_lt.le]
    have houter := MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ ↦ 2 * M_et * (b - a))
      (fun n ↦ ((continuousOn_intervalIntegral_ab hab.le
        (hrem_cont (eps n) (heps_pos n))).intervalIntegrable_of_Icc
        ht₁₂_lt.le).aestronglyMeasurable)
      (integrableOn_const (hs := (measure_Ioc_lt_top (μ := volume)).ne))
      (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ by
        have hs_icc : s ∈ Set.Icc t₁ t₂ := ⟨hs.1.le, hs.2.trans le_rfl⟩
        have hs_T : s ∈ Set.Icc 0 T := hsub_t hs_icc
        dsimp [H]
        have hint_ab : IntervalIntegrable (fun x ↦ rem (eps n) x s) volume a b :=
          ((hrem_cont (eps n) (heps_pos n)).comp (continuousOn_id.prodMk continuousOn_const)
            fun x hx ↦ ⟨hx, hs_icc⟩).intervalIntegrable_of_Icc hab.le
        calc
          |∫ x in a..b, rem (eps n) x s| ≤ ∫ x in a..b, |rem (eps n) x s| :=
            intervalIntegral.abs_integral_le_integral_abs hab.le
          _ ≤ ∫ _ in a..b, 2 * M_et :=
            intervalIntegral.integral_mono_on hab.le hint_ab.abs intervalIntegrable_const
              fun x hx ↦ by
                dsimp [rem]; rw [abs_mul]
                have h1 : |smoothAbsDeriv (eps n) (e x s) - smoothAbsDeriv (eps n) (w x s)| ≤ 2 :=
                  (abs_sub _ _).trans (by
                    linarith [abs_smoothAbsDeriv_le_one (heps_pos n) (e x s),
                      abs_smoothAbsDeriv_le_one (heps_pos n) (w x s)])
                exact mul_le_mul h1 ((hB_et (x, s) ⟨hx, hs_T⟩).trans (le_max_left _ _))
                  (abs_nonneg _) zero_le_two
          _ = 2 * M_et * (b - a) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm])
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦
        hH_tendsto s ⟨hs.1.le, hs.2.trans le_rfl⟩)
    simpa using houter
  have hE_lim : ∀ s ∈ Set.Icc 0 T,
      Tendsto (fun n : ℕ ↦ ∫ x in a..b, smoothAbs (eps n) (e x s)) atTop
        (𝓝 (∫ x in a..b, |e x s|)) := by
    intro s hs
    have he_s : ContinuousOn (fun x ↦ |e x s|) (Set.Icc a b) :=
      (he_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs⟩).abs
    have hdiff_lim : Tendsto
        (fun n : ℕ ↦ (∫ x in a..b, |e x s|) - ∫ x in a..b, smoothAbs (eps n) (e x s))
        atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_)
        (by simpa using heps_tendsto.const_mul (b - a))
      · have hφ_cont : Continuous (smoothAbs (eps n)) :=
          continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_smoothAbs (heps_pos n) r).continuousAt
        have hφ_s : IntervalIntegrable (fun x ↦ smoothAbs (eps n) (e x s)) volume a b :=
          (hφ_cont.comp_continuousOn (he_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun x hx ↦ ⟨hx, hs⟩)).intervalIntegrable_of_Icc hab.le
        rw [← intervalIntegral.integral_sub (he_s.intervalIntegrable_of_Icc hab.le) hφ_s]
        exact intervalIntegral.integral_nonneg hab.le fun x _ ↦
          (abs_sub_smoothAbs_le (heps_pos n)).1
      · have hφ_cont : Continuous (smoothAbs (eps n)) :=
          continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_smoothAbs (heps_pos n) r).continuousAt
        have hφ_s : IntervalIntegrable (fun x ↦ smoothAbs (eps n) (e x s)) volume a b :=
          (hφ_cont.comp_continuousOn (he_cont.comp (continuousOn_id.prodMk continuousOn_const)
            fun x hx ↦ ⟨hx, hs⟩)).intervalIntegrable_of_Icc hab.le
        rw [← intervalIntegral.integral_sub (he_s.intervalIntegrable_of_Icc hab.le) hφ_s]
        calc
          ∫ x in a..b, (|e x s| - smoothAbs (eps n) (e x s)) ≤ ∫ _ in a..b, eps n :=
            intervalIntegral.integral_mono_on hab.le
              ((he_s.intervalIntegrable_of_Icc hab.le).sub hφ_s) intervalIntegrable_const
              fun x _ ↦ (abs_sub_smoothAbs_le (heps_pos n)).2
          _ = (b - a) * eps n := by rw [intervalIntegral.integral_const, smul_eq_mul]
    have hsub_back := (tendsto_const_nhds (x := ∫ x in a..b, |e x s|)).sub hdiff_lim
    simpa using hsub_back
  have hlim_le := le_of_tendsto_of_tendsto
    ((hE_lim t₂ ⟨ht₁.trans ht₁₂_lt.le, ht₂⟩).sub (hE_lim t₁ ⟨ht₁, ht₁₂_lt.le.trans ht₂⟩))
    hrem_tendsto
    (Eventually.of_forall fun n ↦ hstep_eps (eps n) (heps_pos n))
  dsimp [e] at hlim_le
  linarith

/-- **$L^1$ contraction principle** on `[a, b] × [0, T)` (`T ∈ (0, ∞]`) under state-monotone
boundary fluxes. -/
theorem l1_contraction_of_isClassicalConormalSol {β₁ β₂ a b : ℝ} {T : ENNReal} {Ψ : ℝ → ℝ}
    {ψa ψb : ℝ → ℝ → ℝ} {z₁₀ z₂₀ : ℝ → ℝ} {z₁ z₂ : ℝ → ℝ → ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hΨ' : ∀ r : ℝ, 0 < deriv Ψ r)
    (hmono : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T → ∀ r₁ r₂ : ℝ,
      0 ≤ (r₁ - r₂) * (ψa t r₁ - ψa t r₂) ∧ 0 ≤ (r₁ - r₂) * (ψb t r₁ - ψb t r₂))
    (hz₁ : IsClassicalConormalSol β₁ a b T Ψ ψa ψb z₁₀ z₁)
    (hz₂ : IsClassicalConormalSol β₂ a b T Ψ ψa ψb z₂₀ z₂)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂T : ENNReal.ofReal t₂ < T) :
    ∫ x in a..b, |z₁ x t₂ - z₂ x t₂| ≤ ∫ x in a..b, |z₁ x t₁ - z₂ x t₁| := by
  obtain ⟨τ, hτ₀, hτT, ht₂τ⟩ := exists_subhorizon_ge (ht₁.trans ht₁₂) ht₂T
  exact l1_contraction_of_isClassicalConormalSolOn hΨ hΨ'
    (fun s hs ↦ hmono s hs.1 ((ENNReal.ofReal_le_ofReal hs.2).trans_lt hτT))
    (hz₁.toOn hτ₀ hτT) (hz₂.toOn hτ₀ hτT) ht₁ ht₁₂ ht₂τ

/-- **Uniqueness of classical conormal solutions** on `[a, b] × [0, T]` under state-monotone
boundary fluxes when `z₁₀` and `z₂₀` agree on `[a, b]`. -/
theorem eqOn_of_isClassicalConormalSolOn {β₁ β₂ a b T : ℝ} {Ψ : ℝ → ℝ}
    {ψa ψb : ℝ → ℝ → ℝ} {z₁₀ z₂₀ : ℝ → ℝ} {z₁ z₂ : ℝ → ℝ → ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hΨ' : ∀ r : ℝ, 0 < deriv Ψ r)
    (hmono : ∀ t ∈ Set.Icc 0 T, ∀ r₁ r₂ : ℝ,
      0 ≤ (r₁ - r₂) * (ψa t r₁ - ψa t r₂) ∧ 0 ≤ (r₁ - r₂) * (ψb t r₁ - ψb t r₂))
    (hz₁ : IsClassicalConormalSolOn β₁ a b T Ψ ψa ψb z₁₀ z₁)
    (hz₂ : IsClassicalConormalSolOn β₂ a b T Ψ ψa ψb z₂₀ z₂)
    (hinit : Set.EqOn z₁₀ z₂₀ (Set.Icc a b))
    {x t : ℝ} (hx : x ∈ Set.Icc a b) (ht : t ∈ Set.Icc 0 T) :
    z₁ x t = z₂ x t := by
  obtain ⟨hab, _, hholder₁, _, _, hic₁⟩ := isClassicalConormalSolOn_iff.mp hz₁
  obtain ⟨_, _, hholder₂, _, _, hic₂⟩ := isClassicalConormalSolOn_iff.mp hz₂
  have hcontr := l1_contraction_of_isClassicalConormalSolOn hΨ hΨ' hmono hz₁ hz₂
    le_rfl ht.1 ht.2
  have hzero : ∫ y in a..b, |z₁ y 0 - z₂ y 0| = 0 := by
    have hc : ∫ y in a..b, |z₁ y 0 - z₂ y 0| = ∫ _ in a..b, (0 : ℝ) :=
      intervalIntegral.integral_congr fun y hy ↦ by
        rw [Set.uIcc_of_le hab.le] at hy
        simp [hic₁ y hy, hic₂ y hy, hinit hy]
    exact hc.trans intervalIntegral.integral_zero
  have hcont_t : ContinuousOn (fun y ↦ |z₁ y t - z₂ y t|) (Set.Icc a b) :=
    ((hholder₁.slice_memIntervalC2Holder ht).continuousOn.sub
      (hholder₂.slice_memIntervalC2Holder ht).continuousOn).abs
  by_contra hne
  have hpos := intervalIntegral.integral_pos hab hcont_t (fun _ _ ↦ abs_nonneg _)
    ⟨x, hx, abs_pos.mpr (sub_ne_zero.mpr hne)⟩
  linarith

/-- **Uniqueness of classical conormal solutions** on `[a, b] × [0, T)` (`T ∈ (0, ∞]`) under
state-monotone boundary fluxes when `z₁₀` and `z₂₀` agree on `[a, b]`. -/
theorem eqOn_of_isClassicalConormalSol {β₁ β₂ a b : ℝ} {T : ENNReal} {Ψ : ℝ → ℝ}
    {ψa ψb : ℝ → ℝ → ℝ} {z₁₀ z₂₀ : ℝ → ℝ} {z₁ z₂ : ℝ → ℝ → ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hΨ' : ∀ r : ℝ, 0 < deriv Ψ r)
    (hmono : ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < T → ∀ r₁ r₂ : ℝ,
      0 ≤ (r₁ - r₂) * (ψa t r₁ - ψa t r₂) ∧ 0 ≤ (r₁ - r₂) * (ψb t r₁ - ψb t r₂))
    (hz₁ : IsClassicalConormalSol β₁ a b T Ψ ψa ψb z₁₀ z₁)
    (hz₂ : IsClassicalConormalSol β₂ a b T Ψ ψa ψb z₂₀ z₂)
    (hinit : Set.EqOn z₁₀ z₂₀ (Set.Icc a b))
    {x t : ℝ} (hx : x ∈ Set.Icc a b) (ht₀ : 0 ≤ t) (htT : ENNReal.ofReal t < T) :
    z₁ x t = z₂ x t := by
  obtain ⟨τ, hτ₀, hτT, htτ⟩ := exists_subhorizon_ge ht₀ htT
  exact eqOn_of_isClassicalConormalSolOn hΨ hΨ'
    (fun s hs ↦ hmono s hs.1 ((ENNReal.ofReal_le_ofReal hs.2).trans_lt hτT))
    (hz₁.toOn hτ₀ hτT) (hz₂.toOn hτ₀ hτT) hinit hx ⟨ht₀, htτ⟩

end L1ContractionAndUniqueness

end PaperLib.QuasilinearConormal
