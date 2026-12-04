module

public import PaperLib.Geometry.SubRiemannian.HorizontalPoincare

import PaperLib.Geometry.SubRiemannian.HorizontalSubmodularity
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Topology.Instances.ENNReal

/-!
# Relative Ball and Global Isoperimetric Inequalities in the Heisenberg Group `ℍ¹`

Self-contained, pure-proofs under standard Lean axioms of the relative isoperimetric inequality on
Carnot–Carathéodory
balls, the global Heisenberg isoperimetric inequality, and the Caccioppoli finiteness dichotomy for
sets of finite horizontal perimeter in `(ℝ × ℝ × ℝ, ccDist)`:

1. **Relative ball isoperimetry**:
   - Left-invariant Heisenberg mollification (`heisenbergConv`) on `ccBall 0 ρ` (`0 < ρ < 1`),
     combined with the unit-ball weak-`L^{4/3}` Poincaré–Sobolev inequality
     (`exists_weakSobolev_unitBall`), monotonicity as `ρ → 1⁻`, left-translation invariance, and
     parabolic dilation scaling, yields `exists_horizBallIsoperimetric_const` and
     `exists_horizBallIsoperimetric_const_inter`.
2. **Global isoperimetry and Caccioppoli dichotomy**:
   - Exhausting `ℝ × ℝ × ℝ` by `ccBall 0 (n + 1)` yields `exists_horizIsoperimetric_const`
     (including the infinite-volume case `volume E = ⊤ ∧ volume Eᶜ = ⊤` forcing
     `horizPerim E univ = ⊤`), `isCaccioppoliSet_or_compl_of_hasFiniteHorizPerim`, and
     `volume_eq_zero_or_compl_eq_zero_of_horizPerim_eq_zero`.

## Main declarations

- `Heisenberg.horizPerim_inter_ccBall`:
  `horizPerim (E ∩ ccBall p r) (ccBall p r) = horizPerim E (ccBall p r)`.
- `Heisenberg.exists_horizBallIsoperimetric_const`: relative isoperimetric inequality on arbitrary
  Carnot–Carathéodory balls `ccBall p r` (`r > 0`).
- `Heisenberg.exists_horizBallIsoperimetric_const_inter`: relative ball isoperimetric inequality
  stated with `horizPerim (E ∩ ccBall p r) (ccBall p r)`.
- `Heisenberg.exists_horizIsoperimetric_const`: global Heisenberg isoperimetric inequality in `ℍ¹`.
- `Heisenberg.isCaccioppoliSet_or_compl_of_hasFiniteHorizPerim`: every set of finite global
  horizontal perimeter is either an `ℍ`-Caccioppoli set or has an `ℍ`-Caccioppoli complement.
- `Heisenberg.volume_eq_zero_or_compl_eq_zero_of_horizPerim_eq_zero`: every null-measurable set of
  zero global horizontal perimeter is either Lebesgue-null or co-null.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal symmDiff

noncomputable section

namespace Heisenberg

/-! ### 1. Relative Isoperimetric Inequality on Carnot–Carathéodory Balls -/

section RelativeBallIsoperimetry

private lemma ennreal_mul_min_iso (c a b : ℝ≥0∞) : c * min a b = min (c * a) (c * b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (mul_le_mul_right h c)]
  · rw [min_eq_right h, min_eq_right (mul_le_mul_right h c)]

private lemma ennreal_ofReal_pow4_rpow34_iso {x : ℝ} (hx : 0 < x) :
    (ENNReal.ofReal (x ^ 4)) ^ ((3 : ℝ) / 4) = ENNReal.ofReal (x ^ 3) := by
  rw [ENNReal.ofReal_rpow_of_pos (pow_pos hx 4)]
  congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num

private def stdBump (n : ℕ) : ContDiffBump (0 : ℝ × ℝ × ℝ) :=
  ⟨1 / (2 * (n + 2 : ℝ)), 1 / (n + 2 : ℝ), by positivity, by
    have hpos : (0 : ℝ) < n + 2 := by positivity
    rw [div_lt_div_iff₀ (by positivity) hpos]; linarith⟩

private abbrev stdMollifier (n : ℕ) : ℝ × ℝ × ℝ → ℝ := (stdBump n).normed volume

private lemma tendsto_two_div_add_two :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      dsimp [Function.comp]; push_cast; ring_nf
  simpa [div_eq_mul_inv, mul_zero] using h1.const_mul 2

private lemma stdMollifier_tsupport_ball (n : ℕ) :
    tsupport (stdMollifier n) ⊆ Metric.ball 0 (2 / (n + 2 : ℝ)) :=
  ((stdBump n).tsupport_normed_eq (μ := volume)).subset.trans (Metric.closedBall_subset_ball (by
    change (1 : ℝ) / (n + 2 : ℝ) < 2 / (n + 2 : ℝ)
    have hpos : (0 : ℝ) < n + 2 := by positivity
    rw [div_lt_div_iff₀ hpos hpos]; linarith))

private lemma stdMollifier_lintegral_abs (n : ℕ) :
    ∫⁻ q, ENNReal.ofReal |stdMollifier n q| ∂volume = 1 := by
  have habs : (fun q ↦ ENNReal.ofReal |stdMollifier n q|) =
      fun q ↦ ENNReal.ofReal (stdMollifier n q) := by
    ext q; rw [abs_of_nonneg ((stdBump n).nonneg_normed q)]
  rw [habs, ← ofReal_integral_eq_lintegral_ofReal (stdBump n).integrable_normed
    (ae_of_all _ (stdBump n).nonneg_normed), (stdBump n).integral_normed, ENNReal.ofReal_one]

private lemma le_of_frequently_le_add_tendsto_zero {a b : ℝ≥0∞} {ε : ℕ → ℝ≥0∞}
    (hε : Tendsto ε atTop (𝓝 0)) (hfreq : ∃ᶠ n in atTop, a ≤ ε n + b) : a ≤ b := by
  by_contra hlt; push Not at hlt
  have ht : Tendsto (fun n ↦ ε n + b) atTop (𝓝 b) := by simpa using hε.add_const b
  obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually (ht.eventually (gt_mem_nhds hlt))).exists
  exact not_lt_of_ge hn1 hn2

private lemma symmDilation_inv_cancel {ρ : ℝ} (hρ : ρ ≠ 0) (p : ℝ × ℝ × ℝ) :
    symmDilation ρ⁻¹ (symmDilation ρ p) = p := by
  rw [symmDilation_symmDilation, inv_mul_cancel₀ hρ, symmDilation_one]

private lemma symmDilation_cancel_inv {ρ : ℝ} (hρ : ρ ≠ 0) (p : ℝ × ℝ × ℝ) :
    symmDilation ρ (symmDilation ρ⁻¹ p) = p := by
  rw [symmDilation_symmDilation, mul_inv_cancel₀ hρ, symmDilation_one]

private lemma symmDilation_mem_ccBall_iff {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ × ℝ × ℝ) :
    symmDilation ρ x ∈ ccBall 0 ρ ↔ x ∈ ccBall 0 1 := by
  simp only [mem_ccBall]
  have h := ccDist_symmDilation ρ 0 x
  rw [symmDilation_apply_zero, abs_of_pos hρ] at h
  rw [h]; exact ⟨fun hlt ↦ by nlinarith, fun hlt ↦ by nlinarith⟩

private lemma symmDilation_image_ccBall_unit {ρ : ℝ} (hρ : 0 < ρ) :
    symmDilation ρ '' ccBall 0 1 = ccBall 0 ρ := by
  ext q; simp only [mem_image]
  exact ⟨by rintro ⟨w, hw, rfl⟩; exact (symmDilation_mem_ccBall_iff hρ w).mpr hw,
    fun hq ↦ ⟨symmDilation ρ⁻¹ q,
      (symmDilation_mem_ccBall_iff hρ _).mp (by rwa [symmDilation_cancel_inv hρ.ne']),
      symmDilation_cancel_inv hρ.ne' q⟩⟩

private lemma contDiff_symmDilation_one (ρ : ℝ) : ContDiff ℝ 1 (symmDilation ρ) := by
  have h : symmDilation ρ = fun p : ℝ × ℝ × ℝ ↦ (ρ * p.1, ρ * p.2.1, ρ ^ 2 * p.2.2) :=
    funext fun p ↦ symmDilation_def ρ p
  rw [h]; fun_prop

private lemma mollified_scaled_horizVar_ev {E : Set (ℝ × ℝ × ℝ)} (hE : MeasurableSet E)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ᶠ n in atTop,
      ∫⁻ z in ccBall 0 1, ENNReal.ofReal (horizNorm (horizGrad
        (fun x ↦ heisenbergConv (stdMollifier n) (E.indicator 1) (symmDilation ρ x)) z)) ∂volume ≤
        ENNReal.ofReal (ρ⁻¹ ^ 3) * horizPerim E (ccBall 0 1) := by
  let f : ℝ × ℝ × ℝ → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hf_loc : LocallyIntegrable f volume := (locallyIntegrable_const (1 : ℝ)).indicator hE
  have hcont_d : Continuous (fun q : ℝ × ℝ × ℝ ↦ ccDist 0 (symmInv q)) := by
    have : (fun q : ℝ × ℝ × ℝ ↦ ccDist 0 (symmInv q)) =
        fun q ↦ dist (toCC 0) (WithCCMetric.homeomorphProd.symm (-q)) :=
      funext fun q ↦ by simp [symmInv_eq_neg]
    rw [this]
    exact continuous_const.dist (WithCCMetric.homeomorphProd.symm.continuous.comp continuous_neg)
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp (hcont_d.continuousAt (x := 0))
    (1 - ρ) (sub_pos.mpr hρ1)
  filter_upwards [tendsto_two_div_add_two.eventually (gt_mem_nhds hδpos)] with n hn
  let u := heisenbergConv (stdMollifier n) f
  let v := fun x ↦ u (symmDilation ρ x)
  have hv_cd : ContDiff ℝ 1 v :=
    (contDiff_heisenbergConv (stdBump n).contDiff_normed
      (stdBump n).hasCompactSupport_normed hf_loc).comp (contDiff_symmDilation_one ρ)
  have hΩ : ∀ q ∈ tsupport (stdMollifier n), ∀ p ∈ ccBall 0 ρ,
      symmMul (symmInv q) p ∈ ccBall 0 1 := fun q hq p hp ↦ by
    have hdq : ccDist 0 (symmInv q) < 1 - ρ := by
      simpa [Real.dist_eq, abs_of_nonneg (ccDist_nonneg _ _)] using
        hδ ((Metric.mem_ball.mp (stdMollifier_tsupport_ball n hq)).trans hn)
    have hshift : ccDist (symmInv q) (symmMul (symmInv q) p) = ccDist 0 p := by
      simpa [symmMul_zero] using ccDist_symmMul_left (symmInv q) 0 p
    rw [mem_ccBall]
    linarith [ccDist_triangle 0 (symmInv q) (symmMul (symmInv q) p), mem_ccBall.mp hp]
  have hconv := horizVar_heisenbergConv_le (stdBump n).integrable_normed
    (stdBump n).hasCompactSupport_normed hf_loc hΩ
  rw [stdMollifier_lintegral_abs n, one_mul, ← horizPerim_def] at hconv
  have hdil := horizVar_image_symmDilation hρ0.ne' u (ccBall 0 1)
  rw [symmDilation_image_ccBall_unit hρ0, abs_of_pos hρ0] at hdil
  change horizVar u (ccBall 0 ρ) = ENNReal.ofReal (ρ ^ 3) * horizVar v (ccBall 0 1) at hdil
  change ∫⁻ z in ccBall 0 1, ENNReal.ofReal (horizNorm (horizGrad v z)) ∂volume ≤ _
  rw [← horizVar_eq_lintegral_horizGrad (isOpen_ccBall 0 1) hv_cd]
  have hmul : ENNReal.ofReal (ρ⁻¹ ^ 3) * (ENNReal.ofReal (ρ ^ 3) * horizVar v (ccBall 0 1)) =
      horizVar v (ccBall 0 1) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      show ρ⁻¹ ^ 3 * ρ ^ 3 = 1 by field_simp [hρ0.ne'], ENNReal.ofReal_one, one_mul]
  rw [← hmul, ← hdil]; exact mul_le_mul_right hconv _

private lemma mollified_scaled_L1_le {E : Set (ℝ × ℝ × ℝ)} (hE : MeasurableSet E)
    {ρ : ℝ} (hρ0 : 0 < ρ) (n : ℕ) :
    let u := heisenbergConv (stdMollifier n) (E.indicator 1)
    let Eρ := symmDilation ρ ⁻¹' E
    ∫⁻ x in ccBall 0 1,
        ENNReal.ofReal |u (symmDilation ρ x) - Eρ.indicator (fun _ ↦ (1 : ℝ)) x| ∂volume ≤
      ENNReal.ofReal (ρ⁻¹ ^ 4) *
        ∫⁻ y in ccClosedBall 0 ρ, ENNReal.ofReal |u y - E.indicator 1 y| ∂volume := by
  intro u Eρ
  have hf_loc : LocallyIntegrable (E.indicator (fun _ ↦ (1 : ℝ))) volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator hE
  have hu_cd : ContDiff ℝ 1 u := contDiff_heisenbergConv (stdBump n).contDiff_normed
    (stdBump n).hasCompactSupport_normed hf_loc
  have hv_cd : ContDiff ℝ 1 (fun x ↦ u (symmDilation ρ x)) :=
    hu_cd.comp (contDiff_symmDilation_one ρ)
  have hEρ : MeasurableSet Eρ := hE.preimage (contDiff_symmDilation_one ρ).continuous.measurable
  have hsub_int : IntegrableOn
      (fun x ↦ |u (symmDilation ρ x) - Eρ.indicator (fun _ ↦ (1 : ℝ)) x|) (ccBall 0 1) volume :=
    ((((hv_cd.continuous.continuousOn.integrableOn_compact (isCompact_ccClosedBall 0 1)).mono_set
      fun _ h ↦ le_of_lt (mem_ccBall.mp h)).sub
      ((integrableOn_const (volume_ccBall_ne_top 0 1)).indicator hEρ)).abs)
  have huf_cl : IntegrableOn (fun y ↦ |u y - E.indicator 1 y|) (ccClosedBall 0 ρ) volume :=
    (((hu_cd.continuous.continuousOn.integrableOn_compact (isCompact_ccClosedBall 0 ρ)).sub
      ((integrableOn_const (isCompact_ccClosedBall 0 ρ).measure_lt_top.ne).indicator hE)).abs)
  have huf_int : IntegrableOn (fun y ↦ |u y - E.indicator 1 y|) (ccBall 0 ρ) volume :=
    huf_cl.mono_set fun _ h ↦ le_of_lt (mem_ccBall.mp h)
  have hchg := integral_comp_symmDilation hρ0.ne'
    (fun y ↦ (ccBall 0 ρ).indicator (fun z ↦ |u z - E.indicator 1 z|) y)
  have hind_eq :
      (fun x ↦ (ccBall 0 ρ).indicator (fun z ↦ |u z - E.indicator 1 z|) (symmDilation ρ x)) =
      (ccBall 0 1).indicator
        (fun x ↦ |u (symmDilation ρ x) - Eρ.indicator (fun _ ↦ (1 : ℝ)) x|) := by
    ext x; by_cases hx : x ∈ ccBall 0 1
    · simp only [indicator_of_mem hx, indicator_of_mem ((symmDilation_mem_ccBall_iff hρ0 x).mpr hx),
        Eρ]
      by_cases hE' : symmDilation ρ x ∈ E <;> simp [hE']
    · simp [indicator_of_notMem hx,
        indicator_of_notMem (mt (symmDilation_mem_ccBall_iff hρ0 x).mp hx)]
  rw [hind_eq, integral_indicator (isOpen_ccBall 0 1).measurableSet,
    integral_indicator (isOpen_ccBall 0 ρ).measurableSet, abs_of_pos hρ0] at hchg
  rw [← ofReal_integral_eq_lintegral_ofReal hsub_int (ae_of_all _ fun _ ↦ abs_nonneg _),
    hchg, ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal huf_int (ae_of_all _ fun _ ↦ abs_nonneg _)]
  exact mul_le_mul_right (lintegral_mono_set fun _ h ↦ le_of_lt (mem_ccBall.mp h)) _

private lemma unitBall_isoperimetric_of_lt_one {C_PS : ℝ} (hC_pos : 0 < C_PS)
    (hPS : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 1 u →
      ∀ {S : Set (ℝ × ℝ × ℝ)}, MeasurableSet S → S ⊆ ccBall 0 1 →
      ∫⁻ x in S, ENNReal.ofReal |u x - ⨍ y in ccBall 0 1, u y ∂volume| ∂volume ≤
        ENNReal.ofReal C_PS * (volume S) ^ ((1 : ℝ) / 4) *
          ∫⁻ z in ccBall 0 1, ENNReal.ofReal (horizNorm (horizGrad u z)) ∂volume)
    {E : Set (ℝ × ℝ × ℝ)} (hE : MeasurableSet E) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ENNReal.ofReal (1 / (2 * C_PS)) *
      (min (volume (E ∩ ccBall 0 ρ)) (volume (ccBall 0 ρ \ E))) ^ ((3 : ℝ) / 4) ≤
      horizPerim E (ccBall 0 1) := by
  let f : ℝ × ℝ × ℝ → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hf_loc : LocallyIntegrable f volume := (locallyIntegrable_const (1 : ℝ)).indicator hE
  let u : ℕ → ℝ × ℝ × ℝ → ℝ := fun n ↦ heisenbergConv (stdMollifier n) f
  let v : ℕ → ℝ × ℝ × ℝ → ℝ := fun n x ↦ u n (symmDilation ρ x)
  let mAvg : ℕ → ℝ := fun n ↦ ⨍ y in ccBall 0 1, v n y ∂volume
  have hu_cd : ∀ n, ContDiff ℝ 1 (u n) := fun n ↦
    contDiff_heisenbergConv (stdBump n).contDiff_normed
      (stdBump n).hasCompactSupport_normed hf_loc
  have hv_cd : ∀ n, ContDiff ℝ 1 (v n) := fun n ↦ (hu_cd n).comp (contDiff_symmDilation_one ρ)
  let Eρ : Set (ℝ × ℝ × ℝ) := symmDilation ρ ⁻¹' E
  have hEρ : MeasurableSet Eρ := hE.preimage (contDiff_symmDilation_one ρ).continuous.measurable
  let ε : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal (ρ⁻¹ ^ 4) * ∫⁻ y in ccClosedBall 0 ρ, ENNReal.ofReal |u n y - f y| ∂volume
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have hlim := tendsto_setLIntegral_heisenbergConv_sub
      (fun n ↦ (stdBump n).continuous_normed) (fun n ↦ (stdBump n).nonneg_normed)
      (fun n ↦ (stdBump n).integrable_normed) (fun n ↦ (stdBump n).integral_normed)
      (fun n ↦ (stdBump n).hasCompactSupport_normed) stdMollifier_tsupport_ball
      tendsto_two_div_add_two hf_loc (isCompact_ccClosedBall 0 ρ)
    simpa [ε, mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr ENNReal.ofReal_ne_top)
  have hstep_set : ∀ (S : Set (ℝ × ℝ × ℝ)), MeasurableSet S → S ⊆ ccBall 0 1 →
      (∃ᶠ n in atTop, ∀ x ∈ S, (1 / 2 : ℝ) ≤ |Eρ.indicator (fun _ ↦ (1 : ℝ)) x - mAvg n|) →
      ENNReal.ofReal (1 / 2) * volume S ≤
        ENNReal.ofReal C_PS * (volume S) ^ ((1 : ℝ) / 4) *
          (ENNReal.ofReal (ρ⁻¹ ^ 3) * horizPerim E (ccBall 0 1)) := fun S hS hSsub hfreq ↦
    le_of_frequently_le_add_tendsto_zero hε0 <|
      (hfreq.and_eventually (mollified_scaled_horizVar_ev hE hρ0 hρ1)).mono fun n ⟨hnS, hnvar⟩ ↦ by
        have hm1 : Measurable (fun x ↦ ENNReal.ofReal |v n x - Eρ.indicator (fun _ ↦ (1 : ℝ)) x|) :=
          ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp
            ((hv_cd n).continuous.measurable.sub (measurable_const.indicator hEρ)))
        have htri : ENNReal.ofReal (1 / 2 : ℝ) * volume S ≤
            (∫⁻ x in S, ENNReal.ofReal |v n x - Eρ.indicator (fun _ ↦ (1 : ℝ)) x| ∂volume) +
            ∫⁻ x in S, ENNReal.ofReal |v n x - mAvg n| ∂volume := by
          rw [← setLIntegral_const, ← lintegral_add_left hm1]
          exact setLIntegral_mono' hS fun x hx ↦ (ENNReal.ofReal_le_ofReal (hnS x hx)).trans (by
            rw [abs_sub_comm (v n x)]
            exact (ENNReal.ofReal_le_ofReal (abs_sub_le _ (v n x) _)).trans_eq
              (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)))
        exact htri.trans (add_le_add
          ((lintegral_mono_set hSsub).trans (mollified_scaled_L1_le hE hρ0 n))
          ((hPS (hv_cd n) hS hSsub).trans (mul_le_mul_right hnvar _)))
  have hpig : (∃ᶠ n in atTop, mAvg n ≤ 1 / 2) ∨ (∃ᶠ n in atTop, 1 / 2 < mAvg n) := by
    by_contra h; push Not at h; obtain ⟨n, hn1, hn2⟩ := (h.1.and h.2).exists; linarith
  have hbound_S : ∃ S ∈ ({Eρ ∩ ccBall 0 1, ccBall 0 1 \ Eρ} : Set (Set (ℝ × ℝ × ℝ))),
      ENNReal.ofReal (1 / 2) * volume S ≤
        ENNReal.ofReal C_PS * (volume S) ^ ((1 : ℝ) / 4) *
          (ENNReal.ofReal (ρ⁻¹ ^ 3) * horizPerim E (ccBall 0 1)) := by
    rcases hpig with hle | hgt
    · refine ⟨Eρ ∩ ccBall 0 1, Or.inl rfl, hstep_set _ (hEρ.inter (isOpen_ccBall 0 1).measurableSet)
        inter_subset_right (hle.mono fun n hn x hx ↦ ?_)⟩
      rw [indicator_of_mem hx.1, abs_of_nonneg (by linarith)]; linarith
    · refine ⟨ccBall 0 1 \ Eρ, Or.inr rfl, hstep_set _ ((isOpen_ccBall 0 1).measurableSet.diff hEρ)
        sdiff_subset (hgt.mono fun n hn x hx ↦ ?_)⟩
      rw [indicator_of_notMem hx.2, zero_sub, abs_neg, abs_of_pos (by linarith)]; linarith
  obtain ⟨S, hSmem, hSineq⟩ := hbound_S
  have hvol_pre : ∀ T : Set (ℝ × ℝ × ℝ), volume (symmDilation ρ ⁻¹' T) =
      ENNReal.ofReal (ρ⁻¹ ^ 4) * volume T := fun T ↦ by
    have heq : symmDilation ρ ⁻¹' T = symmDilation ρ⁻¹ '' T := by
      ext x; exact ⟨fun hx ↦ ⟨symmDilation ρ x, hx, symmDilation_inv_cancel hρ0.ne' x⟩,
        by rintro ⟨y, hy, rfl⟩; simpa [symmDilation_cancel_inv hρ0.ne'] using hy⟩
    rw [heq, volume_image_symmDilation, abs_inv, abs_of_pos hρ0]
  have hvol_Eρ :
      volume (Eρ ∩ ccBall 0 1) = ENNReal.ofReal (ρ⁻¹ ^ 4) * volume (E ∩ ccBall 0 ρ) := by
    rw [← hvol_pre]; congr 1; ext x
    simp only [Eρ, mem_inter_iff, mem_preimage, symmDilation_mem_ccBall_iff hρ0]
  have hvol_Ecρ :
      volume (ccBall 0 1 \ Eρ) = ENNReal.ofReal (ρ⁻¹ ^ 4) * volume (ccBall 0 ρ \ E) := by
    rw [← hvol_pre]; congr 1; ext x
    simp only [Eρ, Set.mem_sdiff, mem_preimage, symmDilation_mem_ccBall_iff hρ0]
  have hmin_le_S : ENNReal.ofReal (ρ⁻¹ ^ 4) *
      min (volume (E ∩ ccBall 0 ρ)) (volume (ccBall 0 ρ \ E)) ≤ volume S := by
    rw [ennreal_mul_min_iso]
    rcases hSmem with rfl | rfl
    · rw [hvol_Eρ]; exact min_le_left _ _
    · rw [hvol_Ecρ]; exact min_le_right _ _
  have hS_top : volume S ≠ ⊤ := by
    rcases hSmem with rfl | rfl
    · exact ((measure_mono inter_subset_right).trans_lt volume_ccBall_unit_ne_top.lt_top).ne
    · exact ((measure_mono sdiff_subset).trans_lt volume_ccBall_unit_ne_top.lt_top).ne
  by_cases hS0 : volume S = 0
  · have hm0 : min (volume (E ∩ ccBall 0 ρ)) (volume (ccBall 0 ρ \ E)) = 0 := by
      rw [hS0] at hmin_le_S
      rcases mul_eq_zero.mp (nonpos_iff_eq_zero.mp hmin_le_S) with h | h
      · exact absurd h (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      · exact h
    simp [hm0]
  have hdivS : ENNReal.ofReal (1 / 2) * (volume S) ^ ((3 : ℝ) / 4) ≤
      ENNReal.ofReal C_PS * (ENNReal.ofReal (ρ⁻¹ ^ 3) * horizPerim E (ccBall 0 1)) := by
    have hS_factor : volume S = (volume S) ^ ((3 : ℝ) / 4) * (volume S) ^ ((1 : ℝ) / 4) := by
      rw [← ENNReal.rpow_add_of_nonneg ((3 : ℝ) / 4) ((1 : ℝ) / 4) (by norm_num) (by norm_num)]
      norm_num
    rw [← ENNReal.mul_le_mul_iff_left
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hS0) hS_top).ne'
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) hS_top)]
    calc ENNReal.ofReal (1 / 2) * (volume S) ^ ((3 : ℝ) / 4) * (volume S) ^ ((1 : ℝ) / 4)
        = ENNReal.ofReal (1 / 2) * volume S := by rw [mul_assoc, ← hS_factor]
      _ ≤ ENNReal.ofReal C_PS * (volume S) ^ ((1 : ℝ) / 4) *
            (ENNReal.ofReal (ρ⁻¹ ^ 3) * horizPerim E (ccBall 0 1)) := hSineq
      _ = _ := by ring
  have hstep1 : ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (ρ⁻¹ ^ 3) *
      (min (volume (E ∩ ccBall 0 ρ)) (volume (ccBall 0 ρ \ E))) ^ ((3 : ℝ) / 4)) ≤
      ENNReal.ofReal C_PS * (ENNReal.ofReal (ρ⁻¹ ^ 3) * horizPerim E (ccBall 0 1)) := by
    have hpow := ENNReal.rpow_le_rpow hmin_le_S (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ennreal_ofReal_pow4_rpow34_iso (inv_pos.mpr hρ0)] at hpow
    exact (mul_le_mul_right hpow _).trans hdivS
  have hmul_C : ENNReal.ofReal (ρ⁻¹ ^ 3) * (ENNReal.ofReal (1 / (2 * C_PS)) *
      (min (volume (E ∩ ccBall 0 ρ)) (volume (ccBall 0 ρ \ E))) ^ ((3 : ℝ) / 4)) ≤
      ENNReal.ofReal (ρ⁻¹ ^ 3) * horizPerim E (ccBall 0 1) := by
    have hinvC : ENNReal.ofReal C_PS⁻¹ * ENNReal.ofReal C_PS = 1 := by
      rw [← ENNReal.ofReal_mul (inv_pos.mpr hC_pos).le, inv_mul_cancel₀ hC_pos.ne',
        ENNReal.ofReal_one]
    have h12C :
        ENNReal.ofReal C_PS⁻¹ * ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / (2 * C_PS)) := by
      rw [← ENNReal.ofReal_mul (inv_pos.mpr hC_pos).le]; congr 1; field_simp [hC_pos.ne']
    calc _ = ENNReal.ofReal C_PS⁻¹ * (ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (ρ⁻¹ ^ 3) *
            (min (volume (E ∩ ccBall 0 ρ)) (volume (ccBall 0 ρ \ E))) ^ ((3 : ℝ) / 4))) := by
          rw [← h12C]; ring
      _ ≤ ENNReal.ofReal C_PS⁻¹ * (ENNReal.ofReal C_PS *
            (ENNReal.ofReal (ρ⁻¹ ^ 3) * horizPerim E (ccBall 0 1))) := mul_le_mul_right hstep1 _
      _ = _ := by rw [← mul_assoc, hinvC, one_mul]
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top).mp hmul_C

private lemma unitBall_isoperimetric {C_PS : ℝ} (hC_pos : 0 < C_PS)
    (hPS : ∀ {u : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 1 u →
      ∀ {S : Set (ℝ × ℝ × ℝ)}, MeasurableSet S → S ⊆ ccBall 0 1 →
      ∫⁻ x in S, ENNReal.ofReal |u x - ⨍ y in ccBall 0 1, u y ∂volume| ∂volume ≤
        ENNReal.ofReal C_PS * (volume S) ^ ((1 : ℝ) / 4) *
          ∫⁻ z in ccBall 0 1, ENNReal.ofReal (horizNorm (horizGrad u z)) ∂volume)
    {A : Set (ℝ × ℝ × ℝ)} (hA : MeasurableSet A) :
    ENNReal.ofReal (1 / (2 * C_PS)) *
      (min (volume (A ∩ ccBall 0 1)) (volume (ccBall 0 1 \ A))) ^ ((3 : ℝ) / 4) ≤
      horizPerim A (ccBall 0 1) := by
  let ρ : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hρ0 : ∀ k, 0 < ρ k := fun k ↦ by
    dsimp only [ρ]
    have : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hρ1 : ∀ k, ρ k < 1 := fun k ↦ by
    dsimp only [ρ]
    have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hρ_mono : Monotone ρ := fun a b hab ↦ by
    dsimp only [ρ]
    have h1 : (1 : ℝ) / ((b : ℝ) + 2) ≤ 1 / ((a : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 2)
    linarith
  have hU : ⋃ k : ℕ, ccBall 0 (ρ k) = ccBall 0 1 := by
    ext x; simp only [mem_iUnion, mem_ccBall]
    refine ⟨fun ⟨k, hxk⟩ ↦ hxk.trans (hρ1 k), fun hx1 ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx1)
    have hle : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact ⟨k, by dsimp only [ρ]; linarith⟩
  have ht1 : Tendsto (fun k ↦ volume (A ∩ ccBall 0 (ρ k))) atTop (𝓝 (volume (A ∩ ccBall 0 1))) := by
    rw [← hU, inter_iUnion]
    exact tendsto_measure_iUnion_atTop (fun a b hab x hx ↦
      ⟨hx.1, mem_ccBall.mpr ((mem_ccBall.mp hx.2).trans_le (hρ_mono hab))⟩)
  have ht2 : Tendsto (fun k ↦ volume (ccBall 0 (ρ k) \ A)) atTop (𝓝 (volume (ccBall 0 1 \ A))) := by
    rw [← hU, iUnion_sdiff]
    exact tendsto_measure_iUnion_atTop (fun a b hab x hx ↦
      ⟨mem_ccBall.mpr ((mem_ccBall.mp hx.1).trans_le (hρ_mono hab)), hx.2⟩)
  have ht := ENNReal.Tendsto.const_mul
    ((ENNReal.continuous_rpow_const (y := (3 : ℝ) / 4)).continuousAt.tendsto.comp (ht1.min ht2))
    (Or.inr (ENNReal.ofReal_ne_top (r := 1 / (2 * C_PS))))
  exact le_of_tendsto ht (Eventually.of_forall fun k ↦
    unitBall_isoperimetric_of_lt_one hC_pos hPS hA (hρ0 k) (hρ1 k))

/-- Horizontal perimeter inside a Carnot–Carathéodory ball is unchanged by intersecting the set
with the ball: `P_ℍ(E ∩ B(p, r); B(p, r)) = P_ℍ(E; B(p, r))`. -/
lemma horizPerim_inter_ccBall (E : Set (ℝ × ℝ × ℝ)) (p : ℝ × ℝ × ℝ) (r : ℝ) :
    horizPerim (E ∩ ccBall p r) (ccBall p r) = horizPerim E (ccBall p r) := by
  refine horizPerim_congr_ae (isOpen_ccBall p r).measurableSet ?_
  have hemp : ((E ∩ ccBall p r) ∆ E) ∩ ccBall p r = ∅ := by
    ext x; simp only [mem_inter_iff, Set.mem_symmDiff, mem_empty_iff_false, iff_false]; tauto
  rw [hemp, measure_empty]

/-- **Relative isoperimetric inequality on Carnot–Carathéodory balls in `ℍ¹`**:
there exists a universal constant `C > 0` such that for every center `p ∈ ℝ × ℝ × ℝ`, every
radius `r > 0`, and every null-measurable set `E ⊆ ℝ × ℝ × ℝ`,
`C * min(|E ∩ B(p, r)|, |B(p, r) \ E|)^{3/4} ≤ P_ℍ(E; B(p, r))`. -/
theorem exists_horizBallIsoperimetric_const :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ × ℝ × ℝ) {r : ℝ}, 0 < r → ∀ {E : Set (ℝ × ℝ × ℝ)},
      NullMeasurableSet E volume →
      ENNReal.ofReal C *
        (min (volume (E ∩ ccBall p r)) (volume (ccBall p r \ E))) ^ ((3 : ℝ) / 4) ≤
        horizPerim E (ccBall p r) := by
  obtain ⟨C_PS, hC_pos, hPS⟩ := exists_weakSobolev_unitBall
  let C : ℝ := 1 / (2 * C_PS)
  refine ⟨C, by positivity, fun p {r} hr {E} hE ↦ ?_⟩
  obtain ⟨E', -, hE'm, hE'ae⟩ := hE.exists_measurable_subset_ae_eq
  have hvol_eq1 : volume (E' ∩ ccBall p r) = volume (E ∩ ccBall p r) :=
    measure_congr (EventuallyEqSet.inter hE'ae EventuallyEqSet.rfl)
  have hvol_eq2 : volume (ccBall p r \ E') = volume (ccBall p r \ E) := by
    rw [Set.sdiff_eq, Set.sdiff_eq]
    exact measure_congr (EventuallyEqSet.inter EventuallyEqSet.rfl hE'ae.compl)
  have hper_eq : horizPerim E' (ccBall p r) = horizPerim E (ccBall p r) :=
    horizPerim_congr_ae (isOpen_ccBall p r).measurableSet (measure_mono_null inter_subset_left
      (ae_eq_set.mp hE'ae |> fun h ↦ by rw [Set.symmDiff_def]; exact measure_union_null h.1 h.2))
  rw [← hvol_eq1, ← hvol_eq2, ← hper_eq]
  let A : Set (ℝ × ℝ × ℝ) := symmDilation r⁻¹ '' (symmLeftMul (symmInv p) '' E')
  have hA : MeasurableSet A := by
    have heq : A = (fun x ↦ symmLeftMul p (symmDilation r x)) ⁻¹' E' := by
      ext x; simp only [A, mem_image, mem_preimage]
      refine ⟨?_, fun hx ↦ ⟨symmLeftMul (symmInv p) (symmLeftMul p (symmDilation r x)),
        ⟨symmLeftMul p (symmDilation r x), hx, rfl⟩,
        by rw [symmLeftMul_inv_cancel, symmDilation_inv_cancel hr.ne']⟩⟩
      rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      rw [symmDilation_cancel_inv hr.ne', symmLeftMul_cancel_inv]; exact hz
    rw [heq]; exact hE'm.preimage ((contDiff_symmLeftMul (n := 0) p).continuous.measurable.comp
      (contDiff_symmDilation_one r).continuous.measurable)
  have hball_tr : symmDilation r⁻¹ '' (symmLeftMul (symmInv p) '' ccBall p r) = ccBall 0 1 := by
    have hL : symmLeftMul (symmInv p) '' ccBall p r = ccBall 0 r := by
      ext q; simp only [mem_image, mem_ccBall]
      refine ⟨?_, fun hq ↦ ?_⟩
      · rintro ⟨w, hw, rfl⟩
        have h := ccDist_symmMul_left (symmInv p) p w
        rw [symmInv_mul_self] at h; simpa [symmLeftMul_def, h] using hw
      · refine ⟨symmLeftMul p q, ?_, symmLeftMul_inv_cancel p q⟩
        have h := ccDist_symmMul_left p 0 q
        rw [symmMul_zero] at h; simpa [symmLeftMul_def, h] using hq
    rw [hL, ← symmDilation_image_ccBall_unit hr, ← image_comp]
    simp [symmDilation_inv_cancel hr.ne']
  have hper_A :
      horizPerim A (ccBall 0 1) = ENNReal.ofReal (r⁻¹ ^ 3) * horizPerim E' (ccBall p r) := by
    dsimp only [A]
    rw [← hball_tr, horizPerim_image_symmDilation (inv_ne_zero hr.ne'),
      horizPerim_image_symmLeftMul, abs_inv, abs_of_pos hr]
  have hbij : Function.Injective (symmDilation r⁻¹ ∘ symmLeftMul (symmInv p)) := fun a b h ↦ by
    have := congrArg (symmLeftMul p ∘ symmDilation r) h
    simpa [symmDilation_cancel_inv hr.ne', symmLeftMul_cancel_inv] using this
  have hvol_tr : ∀ S : Set (ℝ × ℝ × ℝ), MeasurableSet S →
      volume (symmDilation r⁻¹ '' (symmLeftMul (symmInv p) '' S)) =
        ENNReal.ofReal (r⁻¹ ^ 4) * volume S := fun S hS ↦ by
    rw [volume_image_symmDilation, abs_inv, abs_of_pos hr, volume_image_symmLeftMul _ hS]
  have hvol_A1 : volume (A ∩ ccBall 0 1) = ENNReal.ofReal (r⁻¹ ^ 4) * volume (E' ∩ ccBall p r) := by
    rw [← hvol_tr _ (hE'm.inter (isOpen_ccBall p r).measurableSet), ← hball_tr]; dsimp only [A]
    rw [← image_comp, ← image_comp, ← image_comp, Set.image_inter hbij]
  have hvol_A2 : volume (ccBall 0 1 \ A) = ENNReal.ofReal (r⁻¹ ^ 4) * volume (ccBall p r \ E') := by
    rw [← hvol_tr _ ((isOpen_ccBall p r).measurableSet.diff hE'm), ← hball_tr]; dsimp only [A]
    rw [← image_comp, ← image_comp, ← image_comp, Set.image_sdiff hbij]
  have hA_iso := unitBall_isoperimetric hC_pos hPS hA
  rw [hvol_A1, hvol_A2, hper_A, ← ennreal_mul_min_iso,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ennreal_ofReal_pow4_rpow34_iso (inv_pos.mpr hr), ← mul_assoc,
    mul_comm (ENNReal.ofReal C), mul_assoc] at hA_iso
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top).mp hA_iso

/-- Relative ball isoperimetric inequality stated with
`horizPerim (E ∩ ccBall p r) (ccBall p r)`. -/
theorem exists_horizBallIsoperimetric_const_inter :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℝ × ℝ × ℝ) {r : ℝ}, 0 < r → ∀ {E : Set (ℝ × ℝ × ℝ)},
      NullMeasurableSet E volume →
      ENNReal.ofReal C *
        (min (volume (E ∩ ccBall p r)) (volume (ccBall p r \ E))) ^ ((3 : ℝ) / 4) ≤
        horizPerim (E ∩ ccBall p r) (ccBall p r) := by
  obtain ⟨C, hC, hball⟩ := exists_horizBallIsoperimetric_const
  exact ⟨C, hC, fun p {r} hr {E} hE ↦ by rw [horizPerim_inter_ccBall]; exact hball p hr hE⟩

end RelativeBallIsoperimetry

/-! ### 2. Global Heisenberg Isoperimetric Inequality and Caccioppoli Dichotomy -/

section GlobalIsoperimetry

private lemma tendsto_volume_inter_ccBall_nat (A : Set (ℝ × ℝ × ℝ)) :
    Tendsto (fun n : ℕ ↦ volume (A ∩ ccBall 0 ((n : ℝ) + 1))) atTop (𝓝 (volume A)) := by
  have hU : ⋃ n : ℕ, (A ∩ ccBall 0 ((n : ℝ) + 1)) = A := by
    ext x; simp only [mem_iUnion, mem_inter_iff, mem_ccBall]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ by
      obtain ⟨n, hn⟩ := exists_nat_gt (ccDist 0 x)
      exact ⟨n, hx, hn.trans (by linarith)⟩⟩
  have hmono : Monotone (fun n : ℕ ↦ A ∩ ccBall 0 ((n : ℝ) + 1)) := fun a b hab x hx ↦
    ⟨hx.1, mem_ccBall.mpr
      ((mem_ccBall.mp hx.2).trans_le (by exact_mod_cast Nat.add_le_add_right hab 1))⟩
  have ht := tendsto_measure_iUnion_atTop (μ := volume) hmono
  rwa [hU] at ht

/-- **Global Heisenberg isoperimetric inequality in `ℍ¹`**:
there exists a universal constant `C > 0` such that for every null-measurable set `E ⊆ ℝ × ℝ × ℝ`,
`C * min(|E|, |Eᶜ|)^{3/4} ≤ P_ℍ(E; ℝ³)`. -/
theorem exists_horizIsoperimetric_const :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Set (ℝ × ℝ × ℝ)}, NullMeasurableSet E volume →
      ENNReal.ofReal C * (min (volume E) (volume Eᶜ)) ^ ((3 : ℝ) / 4) ≤ horizPerim E univ := by
  obtain ⟨C, hC, hball⟩ := exists_horizBallIsoperimetric_const
  refine ⟨C, hC, fun {E} hE ↦ ?_⟩
  have hfin : ∀ {A : Set (ℝ × ℝ × ℝ)}, NullMeasurableSet A volume → volume A < ⊤ →
      ENNReal.ofReal C * (volume A) ^ ((3 : ℝ) / 4) ≤ horizPerim A univ := fun {A} hA hAfin ↦ by
    have hvol_top : Tendsto (fun n : ℕ ↦ volume (ccBall 0 ((n : ℝ) + 1))) atTop (𝓝 ⊤) := by
      have hof : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1) ^ 4)) atTop (𝓝 ⊤) :=
        ENNReal.tendsto_ofReal_atTop.comp ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [show (fun n : ℕ ↦ volume (ccBall 0 ((n : ℝ) + 1))) =
          fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1) ^ 4) * volume (ccBall 0 1) from
        funext fun n ↦ volume_ccBall 0 (by positivity)]
      have hmul := ENNReal.Tendsto.mul_const hof (Or.inr volume_ccBall_unit_ne_top)
      rwa [ENNReal.top_mul volume_ccBall_unit_pos.ne'] at hmul
    have hev : ∀ᶠ n : ℕ in atTop, 2 * volume A ≤ volume (ccBall 0 ((n : ℝ) + 1)) :=
      (hvol_top.eventually
        (lt_mem_nhds (ENNReal.mul_lt_top (by norm_num) hAfin))).mono fun _ h ↦ h.le
    have ht := ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_rpow_const (y := (3 : ℝ) / 4)).continuousAt.tendsto.comp
        (tendsto_volume_inter_ccBall_nat A)) (Or.inr (ENNReal.ofReal_ne_top (r := C)))
    refine le_of_tendsto ht (hev.mono fun n hn ↦ ?_)
    have hmin_eq : min (volume (A ∩ ccBall 0 ((n : ℝ) + 1)))
        (volume (ccBall 0 ((n : ℝ) + 1) \ A)) = volume (A ∩ ccBall 0 ((n : ℝ) + 1)) := by
      refine min_eq_left ?_
      have hleA : volume (A ∩ ccBall 0 ((n : ℝ) + 1)) ≤ volume A := measure_mono inter_subset_left
      have hadd : volume (ccBall 0 ((n : ℝ) + 1)) ≤
          volume (A ∩ ccBall 0 ((n : ℝ) + 1)) + volume (ccBall 0 ((n : ℝ) + 1) \ A) :=
        (measure_mono fun x hx ↦ by
          by_cases h : x ∈ A <;> simp [h, hx]).trans (measure_union_le _ _)
      have h2 : volume A + volume A ≤ volume A + volume (ccBall 0 ((n : ℝ) + 1) \ A) := by
        rw [← two_mul]; exact hn.trans (hadd.trans (add_le_add hleA le_rfl))
      exact hleA.trans ((ENNReal.add_le_add_iff_left hAfin.ne).mp h2)
    calc _ = ENNReal.ofReal C * (min (volume (A ∩ ccBall 0 ((n : ℝ) + 1)))
            (volume (ccBall 0 ((n : ℝ) + 1) \ A))) ^ ((3 : ℝ) / 4) := by
          dsimp [Function.comp]; rw [hmin_eq]
      _ ≤ horizPerim A (ccBall 0 ((n : ℝ) + 1)) := hball 0 (by positivity) hA
      _ ≤ horizPerim A univ := horizPerim_mono_open (subset_univ _)
  by_cases hEfin : volume E < ⊤
  · exact (mul_le_mul_right (ENNReal.rpow_le_rpow (min_le_left _ _) (by norm_num)) _).trans
      (hfin hE hEfin)
  by_cases hEcfin : volume Eᶜ < ⊤
  · rw [← horizPerim_compl hE univ]
    exact (mul_le_mul_right (ENNReal.rpow_le_rpow (min_le_right _ _) (by norm_num)) _).trans
      (hfin hE.compl hEcfin)
  have hEtop : volume E = ⊤ := top_le_iff.mp (le_of_not_gt hEfin)
  have hEctop : volume Eᶜ = ⊤ := top_le_iff.mp (le_of_not_gt hEcfin)
  suffices horizPerim E univ = ⊤ by rw [this]; exact le_top
  by_contra hPne
  let M : ℝ≥0∞ := ((horizPerim E univ) / ENNReal.ofReal C) ^ ((4 : ℝ) / 3)
  have hMfin : M < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (ENNReal.div_ne_top hPne (ENNReal.ofReal_pos.mpr hC).ne')
  have ht1 : Tendsto (fun n : ℕ ↦ volume (E ∩ ccBall 0 ((n : ℝ) + 1))) atTop (𝓝 ⊤) := by
    rw [← hEtop]; exact tendsto_volume_inter_ccBall_nat E
  have ht2 : Tendsto (fun n : ℕ ↦ volume (ccBall 0 ((n : ℝ) + 1) \ E)) atTop (𝓝 ⊤) := by
    rw [show (fun n : ℕ ↦ volume (ccBall 0 ((n : ℝ) + 1) \ E)) =
        fun n : ℕ ↦ volume (Eᶜ ∩ ccBall 0 ((n : ℝ) + 1)) from funext fun n ↦ by
      congr 1; ext x; simp [and_comm], ← hEctop]
    exact tendsto_volume_inter_ccBall_nat Eᶜ
  obtain ⟨N₁, hN₁⟩ := (ht1.eventually (lt_mem_nhds hMfin)).exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := (ht2.eventually (lt_mem_nhds hMfin)).exists_forall_of_atTop
  let N := max N₁ N₂
  have hmin_gt : M < min (volume (E ∩ ccBall 0 ((N : ℝ) + 1)))
      (volume (ccBall 0 ((N : ℝ) + 1) \ E)) :=
    lt_min (hN₁ N (le_max_left _ _)) (hN₂ N (le_max_right _ _))
  have hballN : ENNReal.ofReal C * (min (volume (E ∩ ccBall 0 ((N : ℝ) + 1)))
      (volume (ccBall 0 ((N : ℝ) + 1) \ E))) ^ ((3 : ℝ) / 4) ≤ horizPerim E univ :=
    (hball 0 (by positivity) hE).trans (horizPerim_mono_open (subset_univ _))
  have hleM : min (volume (E ∩ ccBall 0 ((N : ℝ) + 1)))
      (volume (ccBall 0 ((N : ℝ) + 1) \ E)) ≤ M := by
    have hdiv : (min (volume (E ∩ ccBall 0 ((N : ℝ) + 1)))
        (volume (ccBall 0 ((N : ℝ) + 1) \ E))) ^ ((3 : ℝ) / 4) ≤
        horizPerim E univ / ENNReal.ofReal C :=
      (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hC).ne')
        (Or.inl ENNReal.ofReal_ne_top)).mpr (by rw [mul_comm]; exact hballN)
    have hpow := ENNReal.rpow_le_rpow hdiv (by norm_num : (0 : ℝ) ≤ 4 / 3)
    rw [← ENNReal.rpow_mul, show ((3 : ℝ) / 4) * ((4 : ℝ) / 3) = 1 by norm_num,
      ENNReal.rpow_one] at hpow
    exact hpow
  exact not_lt_of_ge hleM hmin_gt

/-- **Caccioppoli finiteness dichotomy in `ℍ¹`**: every null-measurable set with finite global
horizontal perimeter is either an `ℍ`-Caccioppoli set (`volume E < ⊤`) or has an `ℍ`-Caccioppoli
complement (`volume Eᶜ < ⊤`). -/
theorem isCaccioppoliSet_or_compl_of_hasFiniteHorizPerim {E : Set (ℝ × ℝ × ℝ)}
    (hE : HasFiniteHorizPerim E) :
    IsCaccioppoliSet E ∨ IsCaccioppoliSet Eᶜ := by
  obtain ⟨C, hC, hiso⟩ := exists_horizIsoperimetric_const
  have hlt : ENNReal.ofReal C * (min (volume E) (volume Eᶜ)) ^ ((3 : ℝ) / 4) < ⊤ :=
    (hiso hE.1).trans_lt hE.2
  have hmin_lt : min (volume E) (volume Eᶜ) < ⊤ := by
    by_contra hge
    have htop : min (volume E) (volume Eᶜ) = ⊤ := top_le_iff.mp (le_of_not_gt hge)
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne'] at hlt
    exact lt_irrefl ⊤ hlt
  rcases min_lt_iff.mp hmin_lt with hvol | hvolc
  · exact Or.inl ⟨hE.1, hvol, hE.2⟩
  · exact Or.inr ⟨hE.1.compl, hvolc, by rw [horizPerim_compl hE.1]; exact hE.2⟩

/-- **Rigidity of sets of zero global horizontal perimeter in `ℍ¹`**: every null-measurable set
`E ⊆ ℝ × ℝ × ℝ` with `horizPerim E univ = 0` is either Lebesgue-null or co-null. -/
theorem volume_eq_zero_or_compl_eq_zero_of_horizPerim_eq_zero {E : Set (ℝ × ℝ × ℝ)}
    (hE : NullMeasurableSet E volume) (hP : horizPerim E univ = 0) :
    volume E = 0 ∨ volume Eᶜ = 0 := by
  obtain ⟨C, hC, hiso⟩ := exists_horizIsoperimetric_const
  have h0 : ENNReal.ofReal C * (min (volume E) (volume Eᶜ)) ^ ((3 : ℝ) / 4) = 0 :=
    nonpos_iff_eq_zero.mp ((hiso hE).trans_eq hP)
  rcases mul_eq_zero.mp h0 with hC0 | hpow0
  · exact absurd hC0 (ENNReal.ofReal_pos.mpr hC).ne'
  · have hmin0 : min (volume E) (volume Eᶜ) = 0 :=
      ((ENNReal.rpow_eq_zero_iff.mp hpow0).resolve_right (by norm_num)).1
    rcases le_total (volume E) (volume Eᶜ) with hle | hle
    · exact Or.inl (by rwa [min_eq_left hle] at hmin0)
    · exact Or.inr (by rwa [min_eq_right hle] at hmin0)

end GlobalIsoperimetry

end Heisenberg

end
