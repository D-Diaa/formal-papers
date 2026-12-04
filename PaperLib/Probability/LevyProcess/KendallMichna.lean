module

public import PaperLib.Probability.LevyProcess.ResolventDensity

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Kendall's Identity and Michna's Master Overflow Formula

Fluctuation-theoretic Laplace-inversion formulas for spectrally one-sided Lévy processes with
Lebesgue marginal densities:

1. **Laplace inversion for monotone functions**: pointwise uniqueness at every continuity point of
   the target function for monotone functions with matching Laplace transforms on a right half-line,
   with no continuity assumption on the monotone side.
2. **Resolvent density identification & Kendall's identity**: identifies the `q`-potential density
   `x ↦ ∫_0^∞ e^{-q s} f_L(s, x) ds` with `ProbabilityTheory.resolventDensity` on `(0, ∞)` (where
   it equals `Φ'(q) e^{-Φ(q) x}`) and on `(-∞, 0)`, and integrates over `q ∈ (r, ∞)` via Tonelli
   and Laplace determinacy on `ℝ≥0` to obtain Kendall's identity
   `P(sup_{[0, t]} L > x) = P(τ_x^+ < t) = ∫_0^t (x / s) f_L(s, x) ds`.
3. **Michna's master overflow formula & Takács's `u > 0` formula**: combines the negative half-line
   resolvent cancellation identity, the unconditional Spitzer expectation identity, and monotone
   Laplace inversion to prove Michna's overflow formula for spectrally positive Lévy processes,
   along with automatic RHS continuity helpers, a continuous-bounded-density corollary, and
   Takács's unconditional `u > 0` overflow formula for subordinators.

## Main declarations

- `ProbabilityTheory.eq_of_ae_eq_of_monotoneOn_of_continuousAt`,
  `ProbabilityTheory.eq_of_laplace_eq_of_monotoneOn_of_continuousAt`.
- `ProbabilityTheory.HasLaplaceExponent.ae_eq_resolventDensity_integral_density`,
  `ProbabilityTheory.HasLaplaceExponent.resolventDensity_eq_integral_density_pos`,
  `ProbabilityTheory.HasLaplaceExponent.resolventDensity_eq_integral_density_neg`,
  `ProbabilityTheory.HasLaplaceExponent.kendall_identity_firstUpCrossing`,
  `ProbabilityTheory.HasLaplaceExponent.kendall_identity`,
  `ProbabilityTheory.HasLaplaceExponent.kendall_identity_intervalIntegral`.
- `ProbabilityTheory.continuousAt_michna_rhs`,
  `ProbabilityTheory.continuousAt_michna_rhs_of_subordinator`,
  `ProbabilityTheory.michna_overflow_prob_eq`,
  `ProbabilityTheory.michna_overflow_prob_eq_of_continuous_bdd`,
  `ProbabilityTheory.takacs_overflow_prob_eq`.
- `ProbabilityTheory.eq_of_laplace_eq_monotone_witness`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Topology MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L X : ℝ → Ω → ℝ} {ψ : ℝ → ℝ}

/-! ### Section 1: Monotone Pointwise Identification and Laplace Inversion -/

/-- If `F` is monotone on an open set `U`, `G` is continuous at `t₀ ∈ U`, and `F =ᵐ G` on `U`
with respect to Lebesgue measure, then `F t₀ = G t₀`. -/
theorem eq_of_ae_eq_of_monotoneOn_of_continuousAt {F G : ℝ → ℝ} {U : Set ℝ} {t₀ : ℝ}
    (hU : IsOpen U) (ht₀ : t₀ ∈ U) (hF_mono : MonotoneOn F U) (hG_cont : ContinuousAt G t₀)
    (hae : F =ᵐ[volume.restrict U] G) : F t₀ = G t₀ := by
  have hcontra {p q : ℝ} (hpq : p < q) (hsub : Ioo p q ⊆ U) (hne : ∀ y ∈ Ioo p q, F y ≠ G y) :
      False := by
    have hnull : volume.restrict U (Ioo p q) = 0 :=
      measure_mono_null (t := {y | ¬F y = G y}) hne (ae_iff.mp hae)
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hsub,
      Real.volume_Ioo] at hnull
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hpq)).ne' hnull
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨a, b, ht₀_ab, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (Filter.inter_mem (hG_cont.preimage_mem_nhds (Ioi_mem_nhds hlt)) (hU.mem_nhds ht₀))
    have hsub : Ioo a t₀ ⊆ U := fun y hy ↦ (hab ⟨hy.1, hy.2.trans ht₀_ab.2⟩).2
    exact hcontra ht₀_ab.1 hsub fun y hy ↦ ne_of_lt <|
      lt_of_le_of_lt (hF_mono (hsub hy) ht₀ hy.2.le) (hab ⟨hy.1, hy.2.trans ht₀_ab.2⟩).1
  · obtain ⟨a, b, ht₀_ab, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (Filter.inter_mem (hG_cont.preimage_mem_nhds (Iio_mem_nhds hgt)) (hU.mem_nhds ht₀))
    have hsub : Ioo t₀ b ⊆ U := fun y hy ↦ (hab ⟨ht₀_ab.1.trans hy.1, hy.2⟩).2
    exact hcontra ht₀_ab.2 hsub fun y hy ↦ ne_of_gt <|
      lt_of_lt_of_le (hab ⟨ht₀_ab.1.trans hy.1, hy.2⟩).1 (hF_mono ht₀ (hsub hy) hy.1.le)

private lemma not_pos_on_Ioo_of_laplace_zero {h : ℝ → ℝ} {s₀ : ℝ}
    (hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s₀ * t)) * h t) (Ioi 0))
    (hlap : ∀ n : ℕ, ∫ t in Ioi (0 : ℝ), Real.exp (-((s₀ + (n : ℝ)) * t)) * h t = 0)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hpos : ∀ t ∈ Ioo a b, 0 < h t) : False := by
  have hφ_ae := (setIntegral_eq_zero_iff_of_nonneg_ae (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    by_cases ht : t ∈ Ioo a b
    · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (laplaceBump_nonneg a b _)) (hpos t ht).le
    · simp only [Pi.zero_apply, laplaceBump_exp_eq_zero_of_notMem_Ioo hab.le ht,
        mul_zero, zero_mul, le_refl])
    (integrableOn_exp_neg_mul_comp_exp_of_continuous (continuous_laplaceBump a b) hint)).mp
    (integral_exp_neg_mul_comp_exp_eq_zero_of_continuous (continuous_laplaceBump a b) hint hlap)
  have hnull : volume.restrict (Ioi (0 : ℝ)) (Ioo a b) = 0 :=
    measure_mono_null (t := {t | ¬Real.exp (-(s₀ * t)) * laplaceBump a b (Real.exp (-t)) * h t = 0})
      (fun t ht h0 ↦ (mul_pos (mul_pos (Real.exp_pos _) (laplaceBump_exp_pos_of_mem_Ioo ht))
        (hpos t ht)).ne' h0) (ae_iff.mp hφ_ae)
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left
    (fun _ (ht : _ ∈ Ioo a b) ↦ ha.trans_lt ht.1), Real.volume_Ioo] at hnull
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hnull

/-- **Laplace inversion for monotone functions**: if `F` is monotone on `(0, ∞)`, `G` is continuous
at `t₀ > 0`, and `F` and `G` have matching Laplace transforms on `[s₀, ∞)` (with integrability at
`s₀`), then `F t₀ = G t₀`, with no continuity assumption on `F`. -/
theorem eq_of_laplace_eq_of_monotoneOn_of_continuousAt {F G : ℝ → ℝ} {s₀ t₀ : ℝ}
    (ht₀ : 0 < t₀) (hF_mono : MonotoneOn F (Ioi 0)) (hG_cont : ContinuousAt G t₀)
    (hF_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s₀ * t) * F t) (Ioi 0) volume)
    (hG_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-s₀ * t) * G t) (Ioi 0) volume)
    (hlap : ∀ q ≥ s₀,
      ∫ t in Ioi (0 : ℝ), Real.exp (-q * t) * F t =
        ∫ t in Ioi (0 : ℝ), Real.exp (-q * t) * G t) :
    F t₀ = G t₀ := by
  have hF_int' : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s₀ * t)) * F t) (Ioi 0) volume := by
    simpa only [neg_mul] using hF_int
  have hG_int' : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s₀ * t)) * G t) (Ioi 0) volume := by
    simpa only [neg_mul] using hG_int
  have hint_d : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s₀ * t)) * (F t - G t)) (Ioi 0) volume :=
    (hF_int'.sub hG_int').congr_fun (fun _ _ ↦ (mul_sub _ _ _).symm) measurableSet_Ioi
  have hlap_d (n : ℕ) :
      ∫ t in Ioi (0 : ℝ), Real.exp (-((s₀ + (n : ℝ)) * t)) * (F t - G t) = 0 := by
    have hge : s₀ ≤ s₀ + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [show (fun t : ℝ ↦ Real.exp (-((s₀ + (n : ℝ)) * t)) * (F t - G t)) = fun t ↦
          Real.exp (-((s₀ + (n : ℝ)) * t)) * F t - Real.exp (-((s₀ + (n : ℝ)) * t)) * G t by
        ext; exact mul_sub _ _ _,
      integral_sub (integrableOn_exp_neg_mul_of_le hF_int' hge)
        (integrableOn_exp_neg_mul_of_le hG_int' hge)]
    have heq := hlap (s₀ + (n : ℝ)) hge; simp only [neg_mul] at heq; rw [heq, sub_self]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨δ, hδ, hgc⟩ := Metric.continuousAt_iff.mp hG_cont (G t₀ - F t₀) (sub_pos.mpr hlt)
    refine not_pos_on_Ioo_of_laplace_zero (h := fun t ↦ G t - F t)
      (hint_d.neg.congr_fun (fun _ _ ↦ by dsimp only [Pi.neg_apply]; ring) measurableSet_Ioi)
      (fun n ↦ by
        rw [show (fun t : ℝ ↦ Real.exp (-((s₀ + (n : ℝ)) * t)) * (G t - F t)) =
              fun t ↦ -(Real.exp (-((s₀ + (n : ℝ)) * t)) * (F t - G t)) by ext; ring,
          integral_neg, hlap_d n, neg_zero])
      (a := max (t₀ / 2) (t₀ - δ / 2)) (b := t₀) (le_trans (half_pos ht₀).le (le_max_left _ _))
      (max_lt (half_lt_self ht₀) (by linarith)) fun t ht ↦ ?_
    have h1 := hgc (by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2.le)]
      linarith [(le_max_right (t₀ / 2) (t₀ - δ / 2)).trans_lt ht.1])
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).1, hF_mono
      (lt_of_le_of_lt (le_trans (half_pos ht₀).le (le_max_left _ _)) ht.1) ht₀ ht.2.le]
  · obtain ⟨δ, hδ, hgc⟩ := Metric.continuousAt_iff.mp hG_cont (F t₀ - G t₀) (sub_pos.mpr hgt)
    refine not_pos_on_Ioo_of_laplace_zero hint_d hlap_d ht₀.le (lt_add_of_pos_right t₀ hδ)
      fun t ht ↦ ?_
    have h1 := hgc (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2])
    rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).2, hF_mono ht₀ (ht₀.trans ht.1) ht.1.le]

/-! ### Section 2: Resolvent Density Identification and Kendall's Identity -/

private lemma integrableOn_of_integral_pos {g : ℝ → ℝ} {s : Set ℝ}
    (hpos : 0 < ∫ t in s, g t) : IntegrableOn g s volume := by
  by_contra hnot; have hnot' : ¬Integrable g (volume.restrict s) := hnot
  rw [integral_undef hnot'] at hpos; exact lt_irrefl 0 hpos

private lemma probReal_le_one [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

private lemma integral_indicator_one_eq_measureReal {s : Set Ω} (hs : MeasurableSet s) :
    ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real s := by
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]

private lemma bddAbove_image_Icc_of_cadlag (h : IsLevyProcess P L) {t : ℝ} (ht : 0 ≤ t) (ω : Ω) :
    BddAbove ((L · ω) '' Icc 0 t) := by
  have hb := isBounded_image_of_isCadlag_of_isCompact (h.isCadlag ω)
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := ⟨t, ht⟩))
  rw [show (fun u : ℝ≥0 ↦ L (u : ℝ) ω) '' Icc 0 ⟨t, ht⟩ = (L · ω) '' Icc 0 t from by
    ext y; exact ⟨fun ⟨u, ⟨_, hur⟩, hy⟩ ↦ ⟨u, ⟨u.2, hur⟩, hy⟩,
      fun ⟨u, ⟨hu0, hur⟩, hy⟩ ↦ ⟨⟨u, hu0⟩, ⟨bot_le, hur⟩, hy⟩⟩] at hb
  exact hb.bddAbove

open scoped Pointwise in
private lemma sInf_Icc_eq_neg_sSup (f : ℝ → ℝ) (t : ℝ) :
    sInf (f '' Icc 0 t) = -sSup ((fun s ↦ -f s) '' Icc 0 t) := by
  rw [show (fun s ↦ -f s) '' Icc 0 t = -(f '' Icc 0 t) by
    ext y; simp [mem_image, Set.mem_neg, neg_eq_iff_eq_neg], Real.sSup_neg, neg_neg]

private lemma measurable_sSup_uncurry (h : IsLevyProcess P L) :
    Measurable (fun p : Ω × ℝ ↦ sSup ((L · p.1) '' Icc 0 (max p.2 0))) := by
  let idx (k : ℕ) (s : ℝ) : ℕ := ⌊(2 : ℝ) ^ k * max s 0⌋₊
  let d (k : ℕ) (s : ℝ) : ℝ := ((idx k s : ℝ) + 1) / (2 : ℝ) ^ k
  refine measurable_of_tendsto_metrizable (f := fun k p ↦ sSup ((L · p.1) '' Icc 0 (d k p.2)))
    (fun k U hU ↦ ?_) (tendsto_pi_nhds.mpr fun ⟨ω, s⟩ ↦ ?_)
  · have hidx : Measurable (idx k) :=
      Nat.measurable_floor.comp (measurable_const.mul (measurable_id.max measurable_const))
    rw [show (fun p : Ω × ℝ ↦ sSup ((L · p.1) '' Icc 0 (d k p.2))) ⁻¹' U =
        ⋃ m : ℕ, ((fun ω ↦ sSup ((L · ω) '' Icc 0 (((m : ℝ) + 1) / (2 : ℝ) ^ k))) ⁻¹' U) ×ˢ
          (idx k ⁻¹' {m}) by
      ext ⟨ω, s⟩; simp only [mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff]
      exact ⟨fun hm ↦ ⟨idx k s, hm, rfl⟩, fun ⟨m, hm, hme⟩ ↦ by simpa [d, ← hme] using hm⟩]
    exact MeasurableSet.iUnion fun m ↦
      (h.measurable_sSup_Icc (by positivity) hU).prod (hidx (measurableSet_singleton m))
  · set t := max s 0; have ht : 0 ≤ t := le_max_right s 0
    have hd_gt (k : ℕ) : t < d k s := by
      rw [lt_div_iff₀ (by positivity), mul_comm]; exact Nat.lt_floor_add_one _
    have hd_le (k : ℕ) : d k s ≤ t + ((2 : ℝ) ^ k)⁻¹ := by
      have hfl : (idx k s : ℝ) / (2 : ℝ) ^ k ≤ t :=
        (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact Nat.floor_le (by positivity))
      simpa [d, add_div, one_div] using add_le_add_right hfl (((2 : ℝ) ^ k)⁻¹)
    have hrc : ContinuousWithinAt (fun u : ℝ ↦ L u ω) (Ici t) t := by
      have hrc' : ContinuousWithinAt (fun u : ℝ≥0 ↦ L u ω) (Ici (Real.toNNReal t))
          (Real.toNNReal t) :=
        (Ioi_union_left (a := Real.toNNReal t)) ▸ continuousWithinAt_union.mpr
          ⟨(h.isCadlag ω).isRightContinuous _, continuousWithinAt_singleton⟩
      simpa [ContinuousWithinAt, Real.coe_toNNReal t ht] using (hrc'.tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨(continuous_real_toNNReal.tendsto t).mono_left
          nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun _ (hs : t ≤ _) ↦
          Real.toNNReal_le_toNNReal hs⟩)).congr'
        (eventually_nhdsWithin_of_forall fun u (hu : t ≤ u) ↦ by
          simp [Real.coe_toNNReal u (ht.trans hu)])
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp hrc (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ); refine ⟨N, fun k hk ↦ ?_⟩
    have hstep : ((2 : ℝ) ^ k)⁻¹ < δ := by
      rw [inv_lt_comm₀ (by positivity) hδ, ← one_div]
      have : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
      linarith [Nat.cast_le (α := ℝ).mpr hk]
    have hbdd := bddAbove_image_Icc_of_cadlag h ht ω
    have hge : sSup ((L · ω) '' Icc 0 t) ≤ sSup ((L · ω) '' Icc 0 (d k s)) :=
      csSup_le_csSup (bddAbove_image_Icc_of_cadlag h (ht.trans (hd_gt k).le) ω)
        ⟨L 0 ω, ⟨0, ⟨le_rfl, ht⟩, rfl⟩⟩ (image_mono (Icc_subset_Icc_right (hd_gt k).le))
    have hle : sSup ((L · ω) '' Icc 0 (d k s)) ≤ sSup ((L · ω) '' Icc 0 t) + ε / 2 :=
      csSup_le ⟨L 0 ω, ⟨0, ⟨le_rfl, ht.trans (hd_gt k).le⟩, rfl⟩⟩ fun _ ⟨u, ⟨hu0, hud⟩, hu⟩ ↦ by
        rw [← hu]; rcases le_total u t with hut | htu
        · exact (le_csSup hbdd ⟨u, ⟨hu0, hut⟩, rfl⟩).trans (by linarith)
        · have hd := hc htu (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htu)]
                                linarith [hd_le k])
          rw [Real.dist_eq] at hd
          linarith [(abs_lt.mp hd).2, le_csSup hbdd ⟨t, ⟨ht, le_rfl⟩, rfl⟩]
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]; linarith

private lemma measurable_sInf_uncurry (h : IsLevyProcess P L) :
    Measurable (fun p : Ω × ℝ ↦ sInf ((L · p.1) '' Icc 0 (max p.2 0))) := by
  convert (measurable_sSup_uncurry (isLevyProcess_neg h)).neg using 1
  exact funext fun p ↦ sInf_Icc_eq_neg_sSup (L · p.1) (max p.2 0)

private lemma measurable_integral_of_nonneg [IsProbabilityMeasure P] {F : Ω × ℝ → ℝ}
    (hFm : Measurable F) (hFnn : ∀ p, 0 ≤ F p) (hFint : ∀ t, Integrable (fun ω ↦ F (ω, t)) P) :
    Measurable (fun t : ℝ ↦ ∫ ω, F (ω, t) ∂P) := by
  convert ((ENNReal.measurable_ofReal.comp hFm).lintegral_prod_left' (μ := P)).ennreal_toReal
    using 1
  ext t; dsimp only [Function.comp_apply]
  rw [← ofReal_integral_eq_lintegral_ofReal (hFint t) (ae_of_all _ fun ω ↦ hFnn (ω, t)),
    ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ hFnn (ω, t))]

private lemma integrableOn_exp_neg_prob [IsProbabilityMeasure P] {q : ℝ} (hq : 0 < q)
    {Y : Ω × ℝ → ℝ} (hYm : Measurable Y) {A : Set ℝ} (hA : MeasurableSet A) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-q * t) * P.real {ω | Y (ω, t) ∈ A}) (Ioi 0) volume := by
  have hslice (t : ℝ) : Measurable (fun ω ↦ Y (ω, t)) :=
    hYm.comp (measurable_id.prodMk measurable_const)
  have hm := measurable_integral_of_nonneg (P := P)
    (F := fun p : Ω × ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ)) (Y p))
    ((measurable_const.indicator hA).comp hYm)
    (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (fun t ↦ Integrable.of_bound
      ((measurable_const.indicator hA).comp (hslice t)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by by_cases hω : Y (ω, t) ∈ A <;> simp [hω]))
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0).mono'
    (((by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-q * t)).mul hm).aestronglyMeasurable.congr
      (ae_of_all _ fun t ↦ by
        simp only [Pi.mul_apply]; congr 1
        have hAt : MeasurableSet {ω | Y (ω, t) ∈ A} := hslice t hA
        rw [show (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (Y (ω, t))) =
            {ω | Y (ω, t) ∈ A}.indicator (fun _ ↦ (1 : ℝ)) by
              ext ω; by_cases hω : Y (ω, t) ∈ A <;> simp [hω],
          integral_indicator_one_eq_measureReal hAt])) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) measureReal_nonneg)]
  exact mul_le_of_le_one_right (Real.exp_nonneg _) (probReal_le_one _)

private lemma monotone_resolventDensity_factor (h : IsLevyProcess P L) {q Φq : ℝ} (hq : 0 < q)
    (hΦq : 0 < Φq) :
    Monotone fun x : ℝ ↦
      ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
        ∫ ω, (if sInf ((L · ω) '' Icc 0 t) ≤ min 0 x
          then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P := by
  have := h.isProbabilityMeasure
  have hI := measurable_sInf_uncurry h
  have hle1 (x z : ℝ) : (if z ≤ min 0 x then Real.exp (Φq * z) else 0) ≤ 1 := by
    split_ifs with hle
    · exact Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos hΦq.le (hle.trans (min_le_left 0 x)))
    · exact zero_le_one
  have hinner (x t : ℝ) (ht : 0 ≤ t) :
      Integrable (fun ω ↦ if sInf ((L · ω) '' Icc 0 t) ≤ min 0 x
        then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) P :=
    Integrable.of_bound ((Real.continuous_exp.measurable.comp
      (measurable_const.mul (h.measurable_sInf_Icc ht))).ite
      (measurableSet_le (h.measurable_sInf_Icc ht) measurable_const)
      measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]; exact hle1 x _)
  have houter (x : ℝ) : IntegrableOn (fun t : ℝ ↦ q * Real.exp (-q * t) *
      ∫ ω, (if sInf ((L · ω) '' Icc 0 t) ≤ min 0 x
        then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P) (Ioi 0) volume := by
    have hm := measurable_integral_of_nonneg
      (F := fun p : Ω × ℝ ↦ if sInf ((L · p.1) '' Icc 0 (max p.2 0)) ≤ min 0 x
        then Real.exp (Φq * sInf ((L · p.1) '' Icc 0 (max p.2 0))) else 0)
      ((Real.continuous_exp.measurable.comp (measurable_const.mul hI)).ite
        (measurableSet_le hI measurable_const) measurable_const)
      (fun _ ↦ by split_ifs <;> positivity) (fun t ↦ hinner x _ (le_max_right t 0))
    have hbm : Measurable fun t : ℝ ↦ q * Real.exp (-q * t) := by fun_prop
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0).const_mul q).mono'
      ((hbm.mul hm).aestronglyMeasurable.congr
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            simp only [Pi.mul_apply, max_eq_left ht.le])) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
      (integral_nonneg fun _ ↦ by split_ifs <;> positivity))]
    exact mul_le_of_le_one_right (by positivity) ((integral_mono (hinner x t ht.le)
      (integrable_const 1) fun ω ↦ hle1 x _).trans_eq (by simp))
  intro x₁ x₂ hx
  refine setIntegral_mono_on (houter x₁) (houter x₂) measurableSet_Ioi fun t ht ↦
    mul_le_mul_of_nonneg_left (integral_mono (hinner x₁ t ht.le) (hinner x₂ t ht.le) fun ω ↦ by
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (h1.trans (min_le_min_left 0 hx)) h2
      · exact Real.exp_nonneg _
      · exact le_rfl) (by positivity)

private lemma measurable_resolventDensity (h : IsLevyProcess P L) {q Φq : ℝ} (hq : 0 < q)
    (hΦq : 0 < Φq) : Measurable (fun x : ℝ ↦ resolventDensity P L q Φq x) := by
  convert (by fun_prop : Measurable fun x : ℝ ↦ (Φq / q) * Real.exp (-Φq * x)).mul
    (monotone_resolventDensity_factor h hq hΦq).measurable using 1
  ext x; exact resolventDensity_def P L q Φq x

/-- **A.e. resolvent density identification**: if `L s` has Lebesgue density `f s` for every
`s > 0` with jointly measurable nonnegative `f`, then for every `q > 0`,
`x ↦ ∫ s in Ioi 0, exp (-q * s) * f s x` agrees Lebesgue-a.e. on `ℝ` with
`resolventDensity P L q (laplaceRightInverse ψ q)`. -/
theorem HasLaplaceExponent.ae_eq_resolventDensity_integral_density
    (h : HasLaplaceExponent P L ψ) (htop : Tendsto ψ atTop atTop) {q : ℝ} (hq : 0 < q)
    {f : ℝ → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ s > 0, ∀ x, 0 ≤ f s x)
    (hf_law : ∀ s > 0, P.map (L s) = volume.withDensity (fun x ↦ ENNReal.ofReal (f s x))) :
    (fun x : ℝ ↦ ∫ s in Ioi (0 : ℝ), Real.exp (-q * s) * f s x) =ᵐ[volume]
      resolventDensity P L q (laplaceRightInverse ψ q) := by
  have := h.isProbabilityMeasure
  set Φq := laplaceRightInverse ψ q
  have hΦ_pos := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  let r_q (x : ℝ) : ℝ := resolventDensity P L q Φq x
  let U_q (x : ℝ) : ℝ≥0∞ := ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-q * s) * f s x)
  have hprod_m : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-q * p.1) * f p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)).mul hf_meas)
  have hr_int : Integrable (fun x : ℝ ↦ q * r_q x) volume := by
    have h1 := h.integral_exp_neg_prob_L_eq_convolution htop hq (h_test := fun _ ↦ (1 : ℝ))
      measurable_const ⟨1, fun _ ↦ by norm_num⟩
    have hlhs : ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) * ∫ _ω, (1 : ℝ) ∂P = 1 := by
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hq) 0]; simp [hq.ne']
    have hrhs : ∫ x : ℝ, q * r_q x = 1 := by
      rw [← hlhs, h1]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [one_mul, r_q, resolventDensity_def, Φq]; field_simp [hq.ne']
    by_contra hnot; rw [integral_undef hnot] at hrhs; norm_num at hrhs
  have hl_eq (A : Set ℝ) (hA : MeasurableSet A) :
      ∫⁻ x in A, ENNReal.ofReal q * U_q x = ∫⁻ x in A, ENNReal.ofReal (q * r_q x) := by
    have hconv := h.integral_exp_neg_prob_L_eq_convolution htop hq
      (h_test := A.indicator (fun _ ↦ (1 : ℝ))) (measurable_const.indicator hA)
      ⟨1, fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]⟩
    have hrhs_eq : (∫ x : ℝ, A.indicator (fun _ ↦ (1 : ℝ)) x *
        (Φq * Real.exp (-Φq * x) * ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
          ∫ ω, (if sInf ((L · ω) '' Icc 0 t) ≤ min 0 x
            then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P)) =
        ∫ x in A, q * r_q x := by
      rw [← integral_indicator hA]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ A
      · simp only [Set.indicator_of_mem hx, one_mul, r_q, resolventDensity_def, Φq]
        field_simp [hq.ne']
      · simp [hx]
    have hprob_s (s : ℝ) (hs : 0 < s) :
        ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) (L s ω) ∂P = P.real (L s ⁻¹' A) := by
      rw [show (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (L s ω)) =
          (L s ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) by
            ext ω; by_cases hω : L s ω ∈ A <;> simp [hω],
        integral_indicator_one_eq_measureReal ((h.isLevyProcess.measurable_eval hs.le) hA)]
    have hlhs_int : IntegrableOn (fun s : ℝ ↦ q * Real.exp (-q * s) *
        ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) (L s ω) ∂P) (Ioi 0) volume :=
      IntegrableOn.congr_fun
        ((integrableOn_exp_neg_prob (P := P) hq h.isLevyProcess.measurable_uncurry hA).const_mul q)
        (fun s hs ↦ by
          simp only [max_eq_left hs.le, hprob_s s hs]
          rw [show {ω | L s ω ∈ A} = L s ⁻¹' A from rfl]; ring) measurableSet_Ioi
    rw [hrhs_eq] at hconv
    have hof := congrArg ENNReal.ofReal hconv
    rw [ofReal_integral_eq_lintegral_ofReal hlhs_int (ae_of_all _ fun _ ↦
          mul_nonneg (by positivity)
            (integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)),
      ofReal_integral_eq_lintegral_ofReal hr_int.integrableOn (ae_of_all _ fun x ↦
          mul_nonneg hq.le (resolventDensity_nonneg hq hΦ_pos x))] at hof
    rw [← hof]
    have hstep1 : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (q * Real.exp (-q * s) *
          ∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) (L s ω) ∂P)) =
        ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x in A,
          ENNReal.ofReal q * ENNReal.ofReal (Real.exp (-q * s) * f s x) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      rw [hprob_s s hs, ENNReal.ofReal_mul (by positivity), measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top P _),
        ← Measure.map_apply (h.isLevyProcess.measurable_eval hs.le) hA, hf_law s hs,
        withDensity_apply _ hA, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun hA fun x _ ↦ ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hq.le]; congr 1; ring
    rw [hstep1, lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ)))
      (ν := volume.restrict A)
      (f := fun s x ↦ ENNReal.ofReal q * ENNReal.ofReal (Real.exp (-q * s) * f s x))
      (measurable_const.mul hprod_m).aemeasurable]
    exact setLIntegral_congr_fun hA fun _ _ ↦ (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  have hae_enn := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    (measurable_const.mul hprod_m.lintegral_prod_left')
    (ENNReal.measurable_ofReal.comp
      ((measurable_resolventDensity h.isLevyProcess hq hΦ_pos).const_mul q))
    (fun A hA _ ↦ hl_eq A hA)
  filter_upwards [hae_enn] with x hx
  have hUq_eq : U_q x = ENNReal.ofReal (r_q x) := by
    simp only [Pi.mul_apply, Function.comp_apply] at hx
    rw [ENNReal.ofReal_mul hq.le] at hx
    exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).mp hx
  have hint_x : IntegrableOn (fun s : ℝ ↦ Real.exp (-q * s) * f s x) (Ioi 0) volume := by
    refine ⟨((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
      (hf_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦
      Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_nonneg _) (hf_nn s hs x))]
    change U_q x < ⊤; rw [hUq_eq]; exact ENNReal.ofReal_lt_top
  exact (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi fun s hs ↦
    mul_nonneg (Real.exp_nonneg _) (hf_nn s hs x))
    (resolventDensity_nonneg hq hΦ_pos x)).mp
    ((ofReal_integral_eq_lintegral_ofReal hint_x (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_nonneg (Real.exp_nonneg _) (hf_nn s hs x))).trans hUq_eq)

/-- **Positive half-line resolvent density formula**: when `x ↦ ∫_0^∞ e^{-q s} f s x ds` is
continuous on `(0, ∞)`, for every `x > 0` it equals both `resolventDensity P L q (Φ q) x` and
`Φ'(q) * exp (-Φ(q) * x)`. -/
theorem HasLaplaceExponent.resolventDensity_eq_integral_density_pos
    (h : HasLaplaceExponent P L ψ) (htop : Tendsto ψ atTop atTop) {q x : ℝ}
    (hq : 0 < q) (hx : 0 < x) {f : ℝ → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ s > 0, ∀ y, 0 ≤ f s y)
    (hf_law : ∀ s > 0, P.map (L s) = volume.withDensity (fun y ↦ ENNReal.ofReal (f s y)))
    (hu_cont : ContinuousOn (fun y : ℝ ↦ ∫ s in Ioi (0 : ℝ), Real.exp (-q * s) * f s y) (Ioi 0)) :
    (∫ s in Ioi (0 : ℝ), Real.exp (-q * s) * f s x) =
        resolventDensity P L q (laplaceRightInverse ψ q) x ∧
      (∫ s in Ioi (0 : ℝ), Real.exp (-q * s) * f s x) =
        deriv (laplaceRightInverse ψ) q * Real.exp (-laplaceRightInverse ψ q * x) := by
  have hae_rhs : (fun y : ℝ ↦ ∫ s in Ioi (0 : ℝ), Real.exp (-q * s) * f s y)
      =ᵐ[volume.restrict (Ioi 0)]
      fun y : ℝ ↦ deriv (laplaceRightInverse ψ) q * Real.exp (-laplaceRightInverse ψ q * y) := by
    filter_upwards [ae_restrict_of_ae (h.ae_eq_resolventDensity_integral_density htop hq hf_meas
      hf_nn hf_law) (s := Ioi (0 : ℝ)), ae_restrict_mem measurableSet_Ioi] with y hy hypos
    exact hy.trans (h.resolventDensity_of_pos htop hq hypos)
  have heq := Measure.eqOn_open_of_ae_eq hae_rhs isOpen_Ioi hu_cont (by fun_prop) hx
  exact ⟨heq.trans (h.resolventDensity_of_pos htop hq hx).symm, heq⟩

/-- **Negative half-line resolvent density formula**: when `x ↦ ∫_0^∞ e^{-q s} f s x ds` is
continuous on `(-∞, 0)`, for every `x < 0` it equals `resolventDensity P L q (Φ q) x`. -/
theorem HasLaplaceExponent.resolventDensity_eq_integral_density_neg
    (h : HasLaplaceExponent P L ψ) (htop : Tendsto ψ atTop atTop) {q x : ℝ}
    (hq : 0 < q) (hx : x < 0) {f : ℝ → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ s > 0, ∀ y, 0 ≤ f s y)
    (hf_law : ∀ s > 0, P.map (L s) = volume.withDensity (fun y ↦ ENNReal.ofReal (f s y)))
    (hu_cont : ContinuousOn (fun y : ℝ ↦ ∫ s in Ioi (0 : ℝ), Real.exp (-q * s) * f s y) (Iio 0)) :
    (∫ s in Ioi (0 : ℝ), Real.exp (-q * s) * f s x) =
      resolventDensity P L q (laplaceRightInverse ψ q) x := by
  set Φq := laplaceRightInverse ψ q
  have hΦ_pos := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq
  let F (y : ℝ) : ℝ := (q / Φq) * Real.exp (Φq * y) * resolventDensity P L q Φq y
  let G (y : ℝ) : ℝ := (q / Φq) * Real.exp (Φq * y) *
    ∫ s in Ioi (0 : ℝ), Real.exp (-q * s) * f s y
  have hF_eq (y : ℝ) : F y = ∫ t in Ioi (0 : ℝ), q * Real.exp (-q * t) *
      ∫ ω, (if sInf ((L · ω) '' Icc 0 t) ≤ min 0 y
        then Real.exp (Φq * sInf ((L · ω) '' Icc 0 t)) else 0) ∂P := by
    dsimp only [F]; rw [resolventDensity_def, ← mul_assoc]
    have h1 : (q / Φq) * Real.exp (Φq * y) * ((Φq / q) * Real.exp (-Φq * y)) = 1 := by
      rw [show (q / Φq) * Real.exp (Φq * y) * ((Φq / q) * Real.exp (-Φq * y)) =
          ((q / Φq) * (Φq / q)) * (Real.exp (Φq * y) * Real.exp (-Φq * y)) by ring,
        div_mul_div_cancel₀ hΦ_pos.ne', div_self hq.ne', ← Real.exp_add,
        show Φq * y + -Φq * y = 0 by ring, Real.exp_zero, one_mul]
    rw [h1, one_mul]
  have hF_mono : MonotoneOn F (Iio 0) :=
    (show Monotone F from fun y₁ y₂ hy ↦ by
      rw [hF_eq y₁, hF_eq y₂]; exact monotone_resolventDensity_factor h.isLevyProcess hq hΦ_pos hy
    ).monotoneOn _
  have hG_cont : ContinuousAt G x :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousAt).mul
      (hu_cont.continuousAt (Iio_mem_nhds hx))
  have hae : F =ᵐ[volume.restrict (Iio 0)] G := by
    filter_upwards [ae_restrict_of_ae (h.ae_eq_resolventDensity_integral_density htop hq hf_meas
      hf_nn hf_law) (s := Iio (0 : ℝ))] with y hy
    dsimp only [F, G]; rw [hy]
  have heq := eq_of_ae_eq_of_monotoneOn_of_continuousAt isOpen_Iio hx hF_mono hG_cont hae
  exact (mul_left_cancel₀ (show (q / Φq) * Real.exp (Φq * x) ≠ 0 by positivity) heq).symm

private lemma kendall_laplace_density_eq (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ s > 0, ∀ y, 0 ≤ f s y)
    (hf_law : ∀ s > 0, P.map (L s) = volume.withDensity (fun y ↦ ENNReal.ofReal (f s y)))
    (hu_cont : ∀ q > 0, ContinuousOn (fun y : ℝ ↦ ∫ s in Ioi (0 : ℝ), Real.exp (-q * s) * f s y)
      (Ioi 0))
    {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-r * s) * ((x / s) * f s x)) =
      ENNReal.ofReal (Real.exp (-laplaceRightInverse ψ r * x)) := by
  have hq_eq (q : ℝ) (hq : 0 < q) :
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-q * s) * f s x) =
        ENNReal.ofReal (deriv (laplaceRightInverse ψ) q *
          Real.exp (-laplaceRightInverse ψ q * x)) := by
    have hval := (h.resolventDensity_eq_integral_density_pos htop hq hx hf_meas hf_nn hf_law
      (hu_cont q hq)).2
    have hpos : 0 < ∫ s in Ioi (0 : ℝ), Real.exp (-q * s) * f s x :=
      hval.symm ▸ mul_pos (h.deriv_laplaceRightInverse_pos htop hq) (Real.exp_pos _)
    rw [← hval, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_of_integral_pos hpos)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          exact mul_nonneg (Real.exp_nonneg _) (hf_nn s hs x))]
  have hprod_m : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.exp (-p.1 * p.2) * f p.2 x)) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.measurable.comp (measurable_fst.neg.mul measurable_snd)).mul
        ((hf_meas.comp (measurable_id.prodMk measurable_const)).comp measurable_snd))
  have hton := lintegral_lintegral_swap (μ := volume.restrict (Ioi r))
    (ν := volume.restrict (Ioi (0 : ℝ)))
    (f := fun q s ↦ ENNReal.ofReal (Real.exp (-q * s) * f s x)) hprod_m.aemeasurable
  have hlhs : ∫⁻ q in Ioi r, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-q * s) * f s x) =
      ENNReal.ofReal (x⁻¹ * Real.exp (-laplaceRightInverse ψ r * x)) := by
    rw [setLIntegral_congr_fun measurableSet_Ioi fun q hq ↦ hq_eq q (hr.trans hq)]
    let G (q : ℝ) : ℝ := -(x⁻¹) * Real.exp (-laplaceRightInverse ψ q * x)
    let G' (q : ℝ) : ℝ := deriv (laplaceRightInverse ψ) q * Real.exp (-laplaceRightInverse ψ q * x)
    have hderiv : ∀ q ∈ Ici r, HasDerivAt G (G' q) q := fun q hq ↦ by
      obtain ⟨_, hΦd⟩ := h.hasDerivAt_laplaceRightInverse htop (hr.trans_le hq)
      have h1 : HasDerivAt (fun v ↦ -laplaceRightInverse ψ v * x)
          (-(deriv (laplaceRightInverse ψ) q) * x) q := by
        rw [hΦd.deriv]; exact hΦd.neg.mul_const x
      exact ((h1.exp).const_mul (-(x⁻¹))).congr_deriv (by dsimp only [G']; field_simp [hx.ne'])
    have hG'_nn : ∀ q ∈ Ioi r, 0 ≤ G' q := fun q hq ↦
      mul_nonneg (h.deriv_laplaceRightInverse_pos htop (hr.trans hq)).le (Real.exp_nonneg _)
    have hG_lim : Tendsto G atTop (𝓝 0) := by
      have h1 : Tendsto (fun q ↦ -laplaceRightInverse ψ q * x) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp
          ((tendsto_laplaceRightInverse_atTop htop).atTop_mul_const hx)).congr fun _ ↦ by
            simp [neg_mul]
      simpa [G] using (Real.tendsto_exp_atBot.comp h1).const_mul (-(x⁻¹))
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_Ioi_deriv_of_nonneg' hderiv hG'_nn hG_lim)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with q hq; exact hG'_nn q hq),
      integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hG'_nn hG_lim]; simp [G]
  have hrhs : ∫⁻ s in Ioi (0 : ℝ), ∫⁻ q in Ioi r, ENNReal.ofReal (Real.exp (-q * s) * f s x) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-r * s) * (f s x / s)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have h1 : ∫⁻ q in Ioi r, ENNReal.ofReal (Real.exp (-q * s) * f s x) =
        ENNReal.ofReal (f s x) * ∫⁻ q in Ioi r, ENNReal.ofReal (Real.exp (-s * q)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun q _ ↦ ?_
      rw [← ENNReal.ofReal_mul (hf_nn s hs x), mul_comm (f s x), show -s * q = -q * s by ring]
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) r) (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
      integral_exp_mul_Ioi (neg_lt_zero.mpr hs) r, ← ENNReal.ofReal_mul (hf_nn s hs x)]
    congr 1; rw [div_neg, neg_div, neg_neg, show -s * r = -r * s by ring]; ring
  rw [hlhs, hrhs] at hton
  have hmul := congrArg (fun a ↦ ENNReal.ofReal x * a) hton.symm
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hx.le,
    show x * (x⁻¹ * Real.exp (-laplaceRightInverse ψ r * x)) =
      Real.exp (-laplaceRightInverse ψ r * x) by field_simp [hx.ne']] at hmul
  rw [← hmul]; refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [← ENNReal.ofReal_mul hx.le]; congr 1; ring

private lemma measure_eq_of_forall_lintegral_exp_neg_eq {μ₀ ν₀ : Measure ℝ≥0}
    (hfin : ∀ r > 0, ∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-r * (s : ℝ))) ∂μ₀ < ⊤)
    (heq : ∀ r > 0, ∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-r * (s : ℝ))) ∂μ₀ =
      ∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-r * (s : ℝ))) ∂ν₀) : μ₀ = ν₀ := by
  let w (s : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(s : ℝ)))
  have hw_m : Measurable w := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp NNReal.continuous_coe.measurable.neg)
  let μ₁ := μ₀.withDensity w; let ν₁ := ν₀.withDensity w
  have h1_lt : ∫⁻ s : ℝ≥0, w s ∂μ₀ < ⊤ := by simpa [w] using hfin 1 zero_lt_one
  have : IsFiniteMeasure μ₁ :=
    ⟨by rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]⟩
  have : IsFiniteMeasure ν₁ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h1 := heq 1 zero_lt_one; simp only [neg_mul, one_mul] at h1; exact h1 ▸ h1_lt⟩
  have hμ₁_eq_ν₁ : μ₁ = ν₁ := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun lam hlam ↦ ?_
    have h_int (ρ : Measure ℝ≥0) [IsFiniteMeasure ρ] :
        ∫ s : ℝ≥0, Real.exp (-lam * (s : ℝ)) ∂ρ =
          (∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-lam * (s : ℝ))) ∂ρ).toReal := by
      have hint : Integrable (fun s : ℝ≥0 ↦ Real.exp (-lam * (s : ℝ))) ρ :=
        Integrable.of_bound (Real.continuous_exp.comp
          (continuous_const.mul NNReal.continuous_coe)).aestronglyMeasurable 1
          (ae_of_all _ fun s ↦ by
            rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
            exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) s.2)
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.exp_nonneg _)]
    have hshift (ρ : Measure ℝ≥0) :
        ∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-lam * (s : ℝ))) ∂(ρ.withDensity w) =
          ∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-(lam + 1) * (s : ℝ))) ∂ρ := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hw_m (by fun_prop)]
      refine lintegral_congr fun s ↦ ?_
      simp only [Pi.mul_apply, w, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2; ring
    rw [h_int μ₁, h_int ν₁, hshift μ₀, hshift ν₀, heq (lam + 1) (by linarith)]
  refine Measure.ext fun A hA ↦ ?_
  have hrec (ρ : Measure ℝ≥0) :
      ρ A = ∫⁻ s, A.indicator (fun s : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (s : ℝ))) s
        ∂(ρ.withDensity w) := by
    have hind_m : Measurable (fun s : ℝ≥0 ↦
        A.indicator (fun s : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (s : ℝ))) s) :=
      (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp NNReal.continuous_coe.measurable)).indicator hA
    rw [lintegral_withDensity_eq_lintegral_mul _ hw_m hind_m, ← lintegral_indicator_one hA]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ A
    · simp [Set.indicator_of_mem hs, w, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    · simp [hs]
  rw [hrec μ₀, hrec ν₀, show μ₀.withDensity w = μ₁ from rfl,
    show ν₀.withDensity w = ν₁ from rfl, hμ₁_eq_ν₁]

/-- **Kendall's identity for the upward first-passage time**: for a spectrally negative Lévy
process `L` with Laplace exponent `ψ` diverging at `+∞` and marginal densities `f s` whose
resolvent density is continuous on `(0, ∞)`, for every `x > 0` and `t > 0`,
`P(τ_x^+ < t) = ∫_0^t (x / s) f(s, x) ds`. -/
theorem HasLaplaceExponent.kendall_identity_firstUpCrossing (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ s > 0, ∀ y, 0 ≤ f s y)
    (hf_law : ∀ s > 0, P.map (L s) = volume.withDensity (fun y ↦ ENNReal.ofReal (f s y)))
    (hu_cont : ∀ q > 0, ContinuousOn (fun y : ℝ ↦ ∫ s in Ioi (0 : ℝ), Real.exp (-q * s) * f s y)
      (Ioi 0))
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    P.real {ω | firstUpCrossing (L · ω) x < ENNReal.ofReal t} =
      ∫ s in (0 : ℝ)..t, (x / s) * f s x := by
  have := h.isProbabilityMeasure
  have hfx_m : Measurable (fun s : ℝ ↦ f s x) :=
    hf_meas.comp (measurable_id.prodMk measurable_const)
  let τ (ω : Ω) : ℝ≥0∞ := firstUpCrossing (L · ω) x
  have hτ_m : Measurable τ := h.isLevyProcess.measurable_firstUpCrossing x
  let μ₀ : Measure ℝ≥0 := (P.restrict {ω | τ ω ≠ ⊤}).map (fun ω ↦ (τ ω).toNNReal)
  let ν₀ : Measure ℝ≥0 := ((volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun s ↦ ENNReal.ofReal ((x / s) * f s x))).map Real.toNNReal
  have hμ_lap (r : ℝ) (hr : 0 < r) :
      ∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-r * (s : ℝ))) ∂μ₀ =
        ENNReal.ofReal (Real.exp (-laplaceRightInverse ψ r * x)) := by
    have hΦ_pos := laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hr
    have hψΦ := psi_laplaceRightInverse_eq h.continuousOn_psi h.psi_zero htop hr.le
    have hne_m : MeasurableSet {ω | τ ω ≠ ⊤} := (measurableSet_eq_fun hτ_m measurable_const).compl
    rw [lintegral_map (f := fun s : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-r * (s : ℝ))))
          (by fun_prop) hτ_m.ennreal_toNNReal,
      ← lintegral_indicator hne_m]
    have hcongr : (∫⁻ ω, {ω | τ ω ≠ ⊤}.indicator
          (fun ω ↦ ENNReal.ofReal (Real.exp (-r * ((τ ω).toNNReal : ℝ)))) ω ∂P) =
        ∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal r * τ ω) : ℝ≥0∞) ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      rcases eq_or_ne (τ ω) ⊤ with htopω | hfin
      · simp [htopω, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hr).ne']
      · rw [Set.indicator_of_mem hfin, ← ENNReal.coe_toNNReal hfin,
          ENNReal.ofReal_eq_coe_nnreal hr.le, ← ENNReal.coe_mul, ENNReal.expNeg_coe,
          ENNReal.ofReal_eq_coe_nnreal (Real.exp_nonneg _), ENNReal.coe_inj]
        ext; simp [Real.coe_toNNReal _ (Real.exp_nonneg _), neg_mul]
    have hint : Integrable (fun ω ↦ (ENNReal.expNeg (ENNReal.ofReal r * τ ω) : ℝ)) P :=
      Integrable.of_bound (NNReal.continuous_coe.measurable.comp
        (ENNReal.measurable_expNeg.comp (measurable_const.mul hτ_m))).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]; exact_mod_cast ENNReal.expNeg_le_one _)
    rw [hcongr, ← h.integral_exp_neg_firstUpCrossing_eq hr hΦ_pos hψΦ hx,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ NNReal.coe_nonneg _)]
    exact lintegral_congr fun _ ↦ by simp [ENNReal.ofReal_coe_nnreal]
  have hν_lap (r : ℝ) (hr : 0 < r) :
      ∫⁻ s : ℝ≥0, ENNReal.ofReal (Real.exp (-r * (s : ℝ))) ∂ν₀ =
        ENNReal.ofReal (Real.exp (-laplaceRightInverse ψ r * x)) := by
    have hdens_m : Measurable (fun s : ℝ ↦ ENNReal.ofReal ((x / s) * f s x)) :=
      ENNReal.measurable_ofReal.comp ((measurable_const.div measurable_id).mul hfx_m)
    have hexp_m : Measurable (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-r * (s.toNNReal : ℝ)))) :=
      by fun_prop
    rw [lintegral_map (f := fun s : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-r * (s : ℝ))))
          (by fun_prop) continuous_real_toNNReal.measurable,
      lintegral_withDensity_eq_lintegral_mul _ hdens_m hexp_m,
      ← kendall_laplace_density_eq h htop hf_meas hf_nn hf_law hu_cont hx hr]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    simp only [Pi.mul_apply, Real.coe_toNNReal s hs.le]
    rw [← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hx.le hs.le) (hf_nn s hs x)), mul_comm]
  have hset_eq := congrArg (fun ρ : Measure ℝ≥0 ↦ ρ (Iio (Real.toNNReal t)))
    (measure_eq_of_forall_lintegral_exp_neg_eq
      (fun r hr ↦ (hμ_lap r hr).symm ▸ ENNReal.ofReal_lt_top)
      (fun r hr ↦ (hμ_lap r hr).trans (hν_lap r hr).symm))
  have hμ_set : μ₀ (Iio (Real.toNNReal t)) = P {ω | τ ω < ENNReal.ofReal t} := by
    rw [Measure.map_apply hτ_m.ennreal_toNNReal measurableSet_Iio,
      Measure.restrict_apply (hτ_m.ennreal_toNNReal measurableSet_Iio)]
    congr 1; ext ω; simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_ofPred_eq]
    exact ⟨fun ⟨hlt, hfin⟩ ↦ by rw [← ENNReal.coe_toNNReal hfin]; exact ENNReal.coe_lt_coe.mpr hlt,
      fun hlt ↦ by
        have hfin : τ ω ≠ ⊤ := ne_top_of_lt (hlt.trans_le le_top)
        exact ⟨by rw [← ENNReal.coe_toNNReal hfin] at hlt; exact ENNReal.coe_lt_coe.mp hlt, hfin⟩⟩
  have hν_set : ν₀ (Iio (Real.toNNReal t)) =
      ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal ((x / s) * f s x) := by
    rw [Measure.map_apply continuous_real_toNNReal.measurable measurableSet_Iio,
      withDensity_apply _ (continuous_real_toNNReal.measurable measurableSet_Iio),
      Measure.restrict_restrict (continuous_real_toNNReal.measurable measurableSet_Iio),
      show Real.toNNReal ⁻¹' Iio (Real.toNNReal t) ∩ Ioi 0 = Ioo (0 : ℝ) t by
        ext s; simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ioi, mem_Ioo]
        exact ⟨fun ⟨hlt, hs⟩ ↦ ⟨hs, (Real.toNNReal_lt_toNNReal_iff ht).mp hlt⟩,
          fun ⟨hs, hst⟩ ↦ ⟨(Real.toNNReal_lt_toNNReal_iff ht).mpr hst, hs⟩⟩,
      setLIntegral_congr Ioo_ae_eq_Ioc]
  rw [hμ_set, hν_set] at hset_eq
  have hint_Ioc : IntegrableOn (fun s : ℝ ↦ (x / s) * f s x) (Ioc 0 t) volume := by
    refine ⟨((measurable_const.div measurable_id).mul hfx_m).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦
      Real.eNorm_eq_ofReal (mul_nonneg (div_nonneg hx.le hs.1.le) (hf_nn s hs.1 x)), ← hset_eq]
    exact measure_lt_top P _
  rw [intervalIntegral.integral_of_le ht.le, measureReal_def, hset_eq,
    ← ofReal_integral_eq_lintegral_ofReal hint_Ioc (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact mul_nonneg (div_nonneg hx.le hs.1.le) (hf_nn s hs.1 x)),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun s hs ↦
      mul_nonneg (div_nonneg hx.le hs.1.le) (hf_nn s hs.1 x))]

/-- **Kendall's identity (interval-integral form)** for the running supremum of a spectrally
negative Lévy process: `P(sup_{[0, t]} L > x) = ∫_0^t (x / s) f(s, x) ds`. -/
theorem HasLaplaceExponent.kendall_identity_intervalIntegral (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ s > 0, ∀ y, 0 ≤ f s y)
    (hf_law : ∀ s > 0, P.map (L s) = volume.withDensity (fun y ↦ ENNReal.ofReal (f s y)))
    (hu_cont : ∀ q > 0, ContinuousOn (fun y : ℝ ↦ ∫ s in Ioi (0 : ℝ), Real.exp (-q * s) * f s y)
      (Ioi 0))
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    P.real {ω | x < sSup ((L · ω) '' Icc 0 t)} = ∫ s in (0 : ℝ)..t, (x / s) * f s x := by
  rw [← h.kendall_identity_firstUpCrossing htop hf_meas hf_nn hf_law hu_cont hx ht,
    measureReal_def, measureReal_def]
  congr 1; exact measure_congr <| (h.isLevyProcess.ae_continuousAt ht).mono fun ω hω ↦
    sSup_gt_iff_firstUpCrossing_lt (h.isLevyProcess.isCadlag ω) ht hω x

/-- **Kendall's identity (`Ioc` set-integral form)** for the running supremum of a spectrally
negative Lévy process: `P(sup_{[0, t]} L > x) = ∫ s in Ioc 0 t, (x / s) f(s, x)`. -/
theorem HasLaplaceExponent.kendall_identity (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f)) (hf_nn : ∀ s > 0, ∀ y, 0 ≤ f s y)
    (hf_law : ∀ s > 0, P.map (L s) = volume.withDensity (fun y ↦ ENNReal.ofReal (f s y)))
    (hu_cont : ∀ q > 0, ContinuousOn (fun y : ℝ ↦ ∫ s in Ioi (0 : ℝ), Real.exp (-q * s) * f s y)
      (Ioi 0))
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    P.real {ω | x < sSup ((L · ω) '' Icc 0 t)} = ∫ s in Ioc (0 : ℝ) t, (x / s) * f s x := by
  rw [h.kendall_identity_intervalIntegral htop hf_meas hf_nn hf_law hu_cont hx ht,
    intervalIntegral.integral_of_le ht.le]

/-! ### Section 3: Michna's Master Overflow Formula and Takács's `u > 0` Formula -/

private lemma measurable_eval_of_sub (h : IsLevyProcess P (fun t ω ↦ t - X t ω))
    {s : ℝ} (hs : 0 ≤ s) : Measurable (X s) := by
  convert (measurable_const (a := s)).sub (h.measurable_eval hs) using 1; ext ω; simp

private lemma map_sub_left_withDensity {Y : Ω → ℝ} {g : ℝ → ℝ} {s : ℝ} (hYm : Measurable Y)
    (hY_law : P.map Y = volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) :
    P.map (fun ω ↦ s - Y ω) = volume.withDensity (fun y ↦ ENNReal.ofReal (g (s - y))) := by
  have hsub_m : Measurable (fun x : ℝ ↦ s - x) := measurable_const.sub measurable_id
  rw [show (fun ω ↦ s - Y ω) = (fun x : ℝ ↦ s - x) ∘ Y from rfl,
    ← Measure.map_map hsub_m hYm, hY_law]
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply hsub_m hA, withDensity_apply _ (hsub_m hA), withDensity_apply _ hA,
    ← lintegral_indicator (hsub_m hA), ← lintegral_indicator hA,
    ← lintegral_sub_left_eq_self (fun y ↦ A.indicator (fun z ↦ ENNReal.ofReal (g (s - z))) y) s]
  exact lintegral_congr fun x ↦ by
    by_cases hx : s - x ∈ A <;> simp [Set.indicator, mem_preimage, hx, sub_sub_cancel]

private lemma ae_ne_on_Ioo (a b c : ℝ) : ∀ᵐ v ∂(volume.restrict (Ioo a b)), v ≠ c :=
  ae_iff.mpr <| measure_mono_null (fun _ hv ↦ not_not.mp hv) <| by
    rw [Measure.restrict_apply (measurableSet_singleton c)]
    exact measure_mono_null inter_subset_left Real.volume_singleton

private lemma setIntegral_Ioo_eq_ite {g : ℝ → ℝ} {r T : ℝ} (hr : r ≤ T) :
    ∫ v in Ioo (0 : ℝ) r, g v = ∫ v in Ioo (0 : ℝ) T, if v < r then g v else 0 := by
  rw [show Ioo (0 : ℝ) r = Iio r ∩ Ioo (0 : ℝ) T by
      ext v; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_le hr⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩⟩,
    ← Measure.restrict_restrict measurableSet_Iio, ← integral_indicator measurableSet_Iio]
  exact setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ by by_cases hvr : v < r <;> simp [hvr]

private lemma measurable_posPart_integral (h : HasLaplaceExponent P L ψ) :
    Measurable (fun r : ℝ ↦ ∫ ω, max 0 (L (max r 0) ω) ∂P) :=
  have := h.isProbabilityMeasure
  measurable_integral_of_nonneg ((measurable_const (a := (0 : ℝ))).sup
    h.isLevyProcess.measurable_uncurry) (fun _ ↦ le_max_left _ _)
    (fun r ↦ h.integrable_posPart (le_max_right r 0))

private lemma michna_sSup_eq_sInf (u r : ℝ) :
    P.real {ω | u < sSup ((fun s ↦ X s ω - s) '' Icc 0 r)} =
      P.real {ω | sInf ((fun s ↦ s - X s ω) '' Icc 0 r) < -u} := by
  congr 1; ext ω; simp only [mem_ofPred_eq]
  rw [show sInf ((fun s ↦ s - X s ω) '' Icc 0 r) = -sSup ((fun s ↦ X s ω - s) '' Icc 0 r) by
    rw [sInf_Icc_eq_neg_sSup]; congr 2; ext s; simp]
  exact ⟨neg_lt_neg, neg_lt_neg_iff.mp⟩

private lemma michna_conv_eq_Ioo (h : HasLaplaceExponent P (fun t ω ↦ t - X t ω) ψ)
    {f : ℝ → ℝ → ℝ} {u r : ℝ} (hr : 0 < r) :
    (∫ s in (0 : ℝ)..r, (f (u + s) s / (r - s)) *
        ∫ x in Iic (r - s), P.real {ω | X (r - s) ω ≤ x}) =
      ∫ s in Ioo (0 : ℝ) r, f (u + s) s *
        ((r - s)⁻¹ * ∫ ω, max 0 (max (r - s) 0 - X (max (r - s) 0) ω) ∂P) := by
  have := h.isProbabilityMeasure
  rw [intervalIntegral.integral_of_le hr.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hrs : 0 < r - s := sub_pos.mpr hs.2
  rw [integral_Iic_prob_le_eq_integral_posPart (measurable_eval_of_sub h.isLevyProcess hrs.le)
    (h.integrable_posPart hrs.le)]
  simp only [max_eq_left hrs.le, div_eq_mul_inv]; ring

private lemma continuousAt_michna_term1 (h : IsLevyProcess P (fun t ω ↦ t - X t ω))
    {f : ℝ → ℝ → ℝ}
    (hf_law : ∀ s > 0, P.map (X s) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x s)))
    {u t : ℝ} (ht : 0 < t) : ContinuousAt (fun r : ℝ ↦ P.real {ω | u < X r ω - r}) t := by
  have := h.isProbabilityMeasure
  simp_rw [show ∀ r : ℝ, P.real {ω | u < X r ω - r} = P.real {ω | r - X r ω < -u} from fun r ↦
    congrArg P.real (by ext ω; simp only [mem_ofPred_eq]; constructor <;> intro h1 <;> linarith)]
  have hzero : P {ω | t - X t ω = -u} = 0 := by
    rw [show {ω | t - X t ω = -u} = X t ⁻¹' {u + t} by
        ext ω; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
        constructor <;> intro heq <;> linarith,
      ← Measure.map_apply (measurable_eval_of_sub h ht.le) (measurableSet_singleton _),
      hf_law t ht, withDensity_apply _ (measurableSet_singleton _), Measure.restrict_singleton,
      Real.volume_singleton, zero_smul, lintegral_zero_measure]
  have hprob (r : ℝ) (hr : 0 < r) : P.real {ω | r - X r ω < -u} =
      ∫ ω, ({ω | r - X r ω < -u}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
    (integral_indicator_one_eq_measureReal
      (measurableSet_lt (h.measurable_eval hr.le) measurable_const)).symm
  rw [ContinuousAt, hprob t ht]
  refine (tendsto_integral_filter_of_dominated_convergence (F := fun r ω ↦
      ({ω | r - X r ω < -u}).indicator (fun _ ↦ (1 : ℝ)) ω) (fun _ ↦ (1 : ℝ))
    (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun r hr ↦ (measurable_const.indicator
      (measurableSet_lt (h.measurable_eval hr.le) measurable_const)).aestronglyMeasurable)
    (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun r _ ↦ ae_of_all _ fun ω ↦ by
      by_cases hω : r - X r ω < -u <;> simp [hω]) (integrable_const 1) ?_).congr'
    (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun r hr ↦ (hprob r hr).symm)
  filter_upwards [h.ae_continuousAt ht, ae_iff.mpr (measure_mono_null
    (fun _ hω ↦ not_not.mp hω) hzero)] with ω hω hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [Set.indicator_of_mem hlt]
    exact tendsto_const_nhds.congr'
      ((hω.tendsto.eventually (Iio_mem_nhds hlt)).mono fun _ hr ↦ (Set.indicator_of_mem hr _).symm)
  · rw [Set.indicator_of_notMem (not_lt.mpr hgt.le)]
    exact tendsto_const_nhds.congr' ((hω.tendsto.eventually (Ioi_mem_nhds hgt)).mono fun _ hr ↦
      (Set.indicator_of_notMem (not_lt.mpr hr.le) _).symm)

private lemma continuousAt_inv_mul_integral_posPart (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {v : ℝ} (hv : 0 < v) :
    ContinuousAt (fun r : ℝ ↦ r⁻¹ * ∫ ω, max 0 (L r ω) ∂P) v := by
  have := h.isProbabilityMeasure
  have hM_int := h.integrable_sSup_Icc zero_lt_one
    (laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop zero_lt_one)
    (psi_laplaceRightInverse_eq h.continuousOn_psi h.psi_zero htop zero_le_one)
    (show (0 : ℝ) ≤ v + 1 by linarith)
  have hnb : Ioo (v / 2) (v + 1) ∈ 𝓝 v := isOpen_Ioo.mem_nhds ⟨half_lt_self hv, lt_add_one v⟩
  refine (continuousAt_inv₀ hv.ne').mul (tendsto_integral_filter_of_dominated_convergence
    (F := fun r ω ↦ max (0 : ℝ) (L r ω)) (fun ω ↦ sSup ((L · ω) '' Icc 0 (v + 1)))
    (Filter.eventually_of_mem hnb fun r hr ↦ ((measurable_const (a := (0 : ℝ))).sup
      (h.isLevyProcess.measurable_eval (by linarith [hr.1]))).aestronglyMeasurable)
    (Filter.eventually_of_mem hnb fun r hr ↦ ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (le_max_left _ _)]
      have hbdd := bddAbove_image_Icc_of_cadlag h.isLevyProcess (t := v + 1) (by linarith) ω
      exact max_le ((h.isLevyProcess.zero_apply ω).symm.trans_le
        (le_csSup hbdd ⟨0, ⟨le_rfl, by linarith⟩, rfl⟩))
        (le_csSup hbdd ⟨r, ⟨by linarith [hr.1], hr.2.le⟩, rfl⟩))
    hM_int ((h.isLevyProcess.ae_continuousAt hv).mono fun _ hω ↦
      tendsto_const_nhds.max hω.tendsto))

private lemma continuousAt_setIntegral_Ioo_ite {F : ℝ → ℝ → ℝ} {bound : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t)
    (hF_m : ∀ r ∈ Ioo (t / 2) (t + 1), AEStronglyMeasurable (fun v ↦ if v < r then F r v else 0)
      (volume.restrict (Ioo 0 (t + 1))))
    (hbound_int : IntegrableOn bound (Ioo 0 (t + 1)) volume)
    (hbound : ∀ r ∈ Ioo (t / 2) (t + 1), ∀ v ∈ Ioo (0 : ℝ) (t + 1),
      ‖if v < r then F r v else 0‖ ≤ bound v)
    (hlim : ∀ v ∈ Ioo (0 : ℝ) t, Tendsto (fun r ↦ F r v) (𝓝 t) (𝓝 (F t v))) :
    ContinuousAt (fun r : ℝ ↦ ∫ v in Ioo (0 : ℝ) (t + 1), if v < r then F r v else 0) t := by
  have hnb : Ioo (t / 2) (t + 1) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨half_lt_self ht, lt_add_one t⟩
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun r v ↦ if v < r then F r v else 0) bound (Filter.eventually_of_mem hnb hF_m)
    (Filter.eventually_of_mem hnb fun r hr ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv; exact hbound r hr v hv)
    hbound_int ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_ne_on_Ioo 0 (t + 1) t] with v hv hne
  rcases lt_or_gt_of_ne hne with hvt | htv
  · simp only [hvt, ↓reduceIte]
    exact (hlim v ⟨hv.1, hvt⟩).congr'
      (Filter.eventually_of_mem (Ioi_mem_nhds hvt) fun _ hr ↦ by simp [mem_Ioi.mp hr])
  · simp only [not_lt.mpr htv.le, ↓reduceIte]
    exact tendsto_const_nhds.congr'
      (Filter.eventually_of_mem (Iio_mem_nhds htv) fun _ hr ↦ by simp [not_lt.mpr (le_of_lt hr)])

/-- **Automatic RHS continuity helper for Michna's overflow formula**: if `s ↦ f (u + s) s` is
continuous on `(0, ∞)` and bounded on `(0, t + 1)`, then the RHS of Michna's overflow formula is
continuous at `t > 0`. -/
theorem continuousAt_michna_rhs (h : HasLaplaceExponent P (fun t ω ↦ t - X t ω) ψ)
    (htop : Tendsto ψ atTop atTop)
    {f : ℝ → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ s > 0, ∀ x, 0 ≤ f x s)
    (hf_law : ∀ s > 0, P.map (X s) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x s)))
    {u t : ℝ} (ht : 0 < t)
    (hf_cont : ContinuousOn (fun s : ℝ ↦ f (u + s) s) (Ioi 0))
    (hf_bdd : ∃ M : ℝ, ∀ s ∈ Ioo (0 : ℝ) (t + 1), f (u + s) s ≤ M) :
    ContinuousAt (fun r : ℝ ↦ P.real {ω | u < X r ω - r} +
      ∫ s in (0 : ℝ)..r, (f (u + s) s / (r - s)) *
        ∫ x in Iic (r - s), P.real {ω | X (r - s) ω ≤ x}) t := by
  have := h.isProbabilityMeasure
  obtain ⟨M, hM⟩ := hf_bdd
  let φ (v : ℝ) : ℝ := v⁻¹ * ∫ ω, max 0 (max v 0 - X (max v 0) ω) ∂P
  have hspitz_int := h.integrableOn_spitzer_posPart htop zero_lt_one
  have hφ_int : IntegrableOn φ (Ioo 0 (t + 1)) volume := by
    refine ((hspitz_int.mono_set Ioo_subset_Ioi_self).const_mul (Real.exp (t + 1))).mono'
      (measurable_id.inv.mul (measurable_posPart_integral h)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
    have hnn : 0 ≤ φ v :=
      mul_nonneg (inv_nonneg.mpr hv.1.le) (integral_nonneg fun _ ↦ le_max_left _ _)
    rw [Real.norm_of_nonneg hnn]
    have hexp : 1 ≤ Real.exp (t + 1) * Real.exp (-1 * v) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; linarith [hv.2]
    simpa only [one_mul, φ, max_eq_left hv.1.le, div_eq_mul_inv, mul_assoc, mul_left_comm,
      mul_comm] using mul_le_mul_of_nonneg_right hexp hnn
  have hB_eq (r : ℝ) (hr : r ∈ Ioo (t / 2) (t + 1)) :
      (∫ s in (0 : ℝ)..r, (f (u + s) s / (r - s)) *
        ∫ x in Iic (r - s), P.real {ω | X (r - s) ω ≤ x}) =
      ∫ v in Ioo (0 : ℝ) (t + 1), if v < r then f (u + (r - v)) (r - v) * φ v else 0 := by
    rw [michna_conv_eq_Ioo h (lt_trans (half_pos ht) hr.1),
      ← setIntegral_Ioo_eq_ite hr.2.le, ← integral_indicator measurableSet_Ioo,
      ← integral_indicator measurableSet_Ioo,
      ← integral_sub_left_eq_self
        (fun s : ℝ ↦ (Ioo (0 : ℝ) r).indicator (fun z ↦ f (u + z) z * φ (r - z)) s) volume r]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    by_cases hv : v ∈ Ioo (0 : ℝ) r
    · have hrv : r - v ∈ Ioo (0 : ℝ) r := ⟨sub_pos.mpr hv.2, sub_lt_self r hv.1⟩
      simp [Set.indicator_of_mem hv, Set.indicator_of_mem hrv, sub_sub_cancel]
    · have hrv : r - v ∉ Ioo (0 : ℝ) r := fun hm ↦ hv ⟨by linarith [hm.2], by linarith [hm.1]⟩
      simp [Set.indicator_of_notMem hv, Set.indicator_of_notMem hrv]
  have hnb : Ioo (t / 2) (t + 1) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨half_lt_self ht, lt_add_one t⟩
  refine (continuousAt_michna_term1 h.isLevyProcess hf_law ht).add
    ((continuousAt_setIntegral_Ioo_ite (F := fun r v ↦ f (u + (r - v)) (r - v) * φ v)
      (bound := fun v ↦ max M 0 * φ v) ht
      (fun r _ ↦ (((hf_meas.comp ((measurable_const.add (measurable_const.sub measurable_id)).prodMk
        (measurable_const.sub measurable_id))).mul (measurable_id.inv.mul
          (measurable_posPart_integral h))).ite
        (measurableSet_lt measurable_id measurable_const) measurable_const).aestronglyMeasurable)
      (hφ_int.const_mul (max M 0)) (fun r hr v hv ↦ by
        have hφ_nn : 0 ≤ φ v :=
          mul_nonneg (inv_nonneg.mpr hv.1.le) (integral_nonneg fun _ ↦ le_max_left _ _)
        split_ifs with hvr
        · rw [Real.norm_of_nonneg (mul_nonneg (hf_nn (r - v) (sub_pos.mpr hvr) _) hφ_nn)]
          exact mul_le_mul_of_nonneg_right
            ((hM _ ⟨sub_pos.mpr hvr, by linarith [hv.1, hr.2]⟩).trans (le_max_left M 0)) hφ_nn
        · rw [norm_zero]; exact mul_nonneg (le_max_right M 0) hφ_nn)
      (fun v hv ↦ ((hf_cont.continuousAt (Ioi_mem_nhds (sub_pos.mpr hv.2))).tendsto.comp
        (tendsto_id.sub tendsto_const_nhds)).mul_const (φ v))).congr
      (Filter.eventually_of_mem hnb fun r hr ↦ (hB_eq r hr).symm))

/-- **Automatic RHS continuity for subordinators**: for any subordinator `X` such that `t - X t`
has Laplace exponent `ψ` diverging at `+∞`, marginal densities `f · s`, and
`IntegrableOn (fun s ↦ exp (-q₀ * s) * f (u + s) s) (Ioi 0)` for some `q₀ > 0`, the Michna
overflow RHS is automatically continuous at every `t > 0` (with no continuity or boundedness
assumptions on `f`). -/
theorem continuousAt_michna_rhs_of_subordinator (hX : IsSubordinator P X)
    (hL : HasLaplaceExponent P (fun t ω ↦ t - X t ω) ψ) (htop : Tendsto ψ atTop atTop)
    {f : ℝ → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ s > 0, ∀ x, 0 ≤ f x s)
    (hf_law : ∀ s > 0, P.map (X s) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x s)))
    {u t q₀ : ℝ} (ht : 0 < t) (hq₀ : 0 < q₀)
    (hf_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-q₀ * s) * f (u + s) s) (Ioi 0) volume) :
    ContinuousAt (fun r : ℝ ↦ P.real {ω | u < X r ω - r} +
      ∫ s in (0 : ℝ)..r, (f (u + s) s / (r - s)) *
        ∫ x in Iic (r - s), P.real {ω | X (r - s) ω ≤ x}) t := by
  have := hL.isProbabilityMeasure
  let φ (v : ℝ) : ℝ := v⁻¹ * ∫ ω, max 0 (max v 0 - X (max v 0) ω) ∂P
  have hφ_le_one {v : ℝ} (hv : 0 < v) : φ v ≤ 1 := by
    simp only [φ, max_eq_left hv.le]
    have hle : ∫ ω, max 0 (v - X v ω) ∂P ≤ v :=
      (integral_mono (hL.integrable_posPart hv.le) (integrable_const v) fun ω ↦
        max_le hv.le (by linarith [hX.nonneg ω hv.le])).trans_eq (by simp)
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hv.le)).trans_eq (inv_mul_cancel₀ hv.ne')
  have hf_loc : IntegrableOn (fun s : ℝ ↦ f (u + s) s) (Ioo 0 (t + 1)) volume := by
    refine ((hf_int.mono_set Ioo_subset_Ioi_self).const_mul (Real.exp (q₀ * (t + 1)))).mono'
      (hf_meas.comp
        ((measurable_const.add measurable_id).prodMk measurable_id)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
        rw [Real.norm_of_nonneg (hf_nn s hs.1 _)]
        have hexp : 1 ≤ Real.exp (q₀ * (t + 1)) * Real.exp (-q₀ * s) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]; nlinarith [hs.2]
        nlinarith [hf_nn s hs.1 (u + s)])
  have hnb : Ioo (t / 2) (t + 1) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨half_lt_self ht, lt_add_one t⟩
  refine (continuousAt_michna_term1 hL.isLevyProcess hf_law ht).add
    ((continuousAt_setIntegral_Ioo_ite (F := fun r s ↦ f (u + s) s * φ (r - s))
      (bound := fun s ↦ f (u + s) s) ht
      (fun r _ ↦ (((hf_meas.comp ((measurable_const.add measurable_id).prodMk measurable_id)).mul
        ((measurable_id.inv.mul (measurable_posPart_integral hL)).comp
          (measurable_const.sub measurable_id))).ite
        (measurableSet_lt measurable_id measurable_const) measurable_const).aestronglyMeasurable)
      hf_loc (fun r _ s hs ↦ by
        split_ifs with hsr
        · rw [Real.norm_of_nonneg (mul_nonneg (hf_nn s hs.1 _) (show 0 ≤ φ (r - s) from mul_nonneg
            (inv_nonneg.mpr (sub_pos.mpr hsr).le) (integral_nonneg fun _ ↦ le_max_left _ _)))]
          exact mul_le_of_le_one_right (hf_nn s hs.1 _) (hφ_le_one (sub_pos.mpr hsr))
        · rw [norm_zero]; exact hf_nn s hs.1 _)
      (fun s hs ↦ ((continuousAt_inv_mul_integral_posPart hL htop (sub_pos.mpr hs.2)).congr
        (Filter.eventually_of_mem (Ioi_mem_nhds (sub_pos.mpr hs.2)) fun _ hv ↦ by
          simp [φ, max_eq_left (mem_Ioi.mp hv).le])).tendsto.comp
        (tendsto_id.sub tendsto_const_nhds) |>.const_mul (f (u + s) s))).congr
      (Filter.eventually_of_mem hnb fun r hr ↦ by
        dsimp only
        rw [michna_conv_eq_Ioo hL (lt_trans (half_pos ht) hr.1), setIntegral_Ioo_eq_ite hr.2.le]))

private lemma prob_L_exp_lt_neg_add_resolventDensity_strict (h : HasLaplaceExponent P L ψ)
    (htop : Tendsto ψ atTop atTop) {q u : ℝ} (hq : 0 < q) (hu : 0 < u)
    (hr_cont : ContinuousAt (fun x : ℝ ↦ resolventDensity P L q (laplaceRightInverse ψ q) x) (-u)) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-q * t) * P.real {ω | L t ω < -u}) +
        (laplaceRightInverse ψ q)⁻¹ * resolventDensity P L q (laplaceRightInverse ψ q) (-u) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-q * t) * P.real {ω | sInf ((L · ω) '' Icc 0 t) < -u} := by
  have := h.isProbabilityMeasure
  have hI_int (A : Set ℝ) (hA : MeasurableSet A) : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-q * t) * P.real {ω | sInf ((L · ω) '' Icc 0 t) ∈ A}) (Ioi 0) volume :=
    (integrableOn_exp_neg_prob (P := P) hq (measurable_sInf_uncurry h.isLevyProcess) hA).congr_fun
      (fun t ht ↦ by simp [max_eq_left ht.le]) measurableSet_Ioi
  let v (n : ℕ) : ℝ := u + 1 / ((n : ℝ) + 1)
  have hv_gt (n : ℕ) : u < v n := lt_add_of_pos_right u (by positivity)
  have hv_lim : Tendsto v atTop (𝓝 u) := by
    simpa [v] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim_L : Tendsto (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-q * t) *
      P.real {ω | L t ω < -v n}) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-q * t) * P.real {ω | L t ω < -u})) := by
    refine tendsto_integral_of_dominated_convergence (fun t ↦ Real.exp (-q * t))
      (fun n ↦ ((integrableOn_exp_neg_prob (P := P) hq h.isLevyProcess.measurable_uncurry
        (A := Iio (-v n)) measurableSet_Iio).congr_fun
          (fun t ht ↦ by simp [max_eq_left ht.le]) measurableSet_Ioi).aestronglyMeasurable)
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) 0) (fun _ ↦ ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) measureReal_nonneg)]
        exact mul_le_of_le_one_right (Real.exp_nonneg _) (probReal_le_one _)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine Tendsto.const_mul _ ?_
    simp_rw [show ∀ w : ℝ, P.real {ω | L t ω < -w} =
      ∫ ω, ({ω | L t ω < -w}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P from fun w ↦
      (integral_indicator_one_eq_measureReal
        (measurableSet_lt (h.isLevyProcess.measurable_eval ht.le) measurable_const)).symm]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (measurable_const.indicator
        (measurableSet_lt (h.isLevyProcess.measurable_eval ht.le)
          measurable_const)).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ ae_of_all _ fun ω ↦ by by_cases hω : L t ω < -v n <;> simp [hω])
      (ae_of_all _ fun ω ↦ ?_)
    by_cases hlt : L t ω < -u
    · rw [Set.indicator_of_mem hlt]
      exact tendsto_const_nhds.congr' ((hv_lim.neg.eventually (Ioi_mem_nhds hlt)).mono fun _ hn ↦
        (Set.indicator_of_mem hn _).symm)
    · rw [Set.indicator_of_notMem hlt]
      exact tendsto_const_nhds.congr fun n ↦
        (Set.indicator_of_notMem (show ¬(L t ω < -v n) by linarith [hv_gt n]) _).symm
  refine le_antisymm (le_of_tendsto
    (hlim_L.add ((hr_cont.tendsto.comp hv_lim.neg).const_mul (laplaceRightInverse ψ q)⁻¹))
    (Eventually.of_forall fun n ↦ by
      simp only [Function.comp_apply]
      rw [h.prob_L_exp_lt_neg_add_resolventDensity htop hq (hu.trans (hv_gt n))]
      exact setIntegral_mono_on (hI_int (Iic (-v n)) measurableSet_Iic)
        (hI_int (Iio (-u)) measurableSet_Iio) measurableSet_Ioi fun _ _ ↦
        mul_le_mul_of_nonneg_left (measureReal_mono fun _ (hω : sInf _ ≤ -v n) ↦
          lt_of_le_of_lt hω (neg_lt_neg (hv_gt n))) (Real.exp_nonneg _))) ?_
  rw [h.prob_L_exp_lt_neg_add_resolventDensity htop hq hu]
  exact setIntegral_mono_on (hI_int (Iio (-u)) measurableSet_Iio)
    (hI_int (Iic (-u)) measurableSet_Iic) measurableSet_Ioi fun _ _ ↦
    mul_le_mul_of_nonneg_left (measureReal_mono fun _ (hω : sInf _ < -u) ↦ le_of_lt hω)
      (Real.exp_nonneg _)

private lemma laplace_convolution_Ioi {a φ : ℝ → ℝ} {q : ℝ} (ha_m : Measurable a)
    (hφ_m : Measurable φ) (ha_nn : ∀ s > 0, 0 ≤ a s) (hφ_nn : ∀ r > 0, 0 ≤ φ r)
    (ha_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-q * s) * a s) (Ioi 0) volume)
    (hφ_int : IntegrableOn (fun r : ℝ ↦ Real.exp (-q * r) * φ r) (Ioi 0) volume) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-q * r) * ∫ s in Ioo (0 : ℝ) r, a s * φ (r - s))
        (Ioi 0) volume ∧
      (∫ r in Ioi (0 : ℝ), Real.exp (-q * r) * ∫ s in Ioo (0 : ℝ) r, a s * φ (r - s)) =
        (∫ r in Ioi (0 : ℝ), Real.exp (-q * r) * φ r) *
          (∫ s in Ioi (0 : ℝ), Real.exp (-q * s) * a s) := by
  let B (r : ℝ) : ℝ := ∫ s in Ioo (0 : ℝ) r, a s * φ (r - s)
  let K (p : ℝ × ℝ) : ℝ≥0∞ :=
    if p.1 < p.2 then ENNReal.ofReal (Real.exp (-q * p.2) * (a p.1 * φ (p.2 - p.1))) else 0
  have hK_m : Measurable K := (ENNReal.measurable_ofReal.comp ((Real.continuous_exp.measurable.comp
    (measurable_const.mul measurable_snd)).mul ((ha_m.comp measurable_fst).mul
      (hφ_m.comp (measurable_snd.sub measurable_fst))))).ite
    (measurableSet_lt measurable_fst measurable_snd) measurable_const
  have hton := lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := volume.restrict (Ioi (0 : ℝ))) (f := fun s r ↦ K (s, r)) hK_m.aemeasurable
  have hleft : ∫⁻ s in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ), K (s, r) =
      ENNReal.ofReal ((∫ r in Ioi (0 : ℝ), Real.exp (-q * r) * φ r) *
        ∫ s in Ioi (0 : ℝ), Real.exp (-q * s) * a s) := by
    have hinner (s : ℝ) (hs : 0 < s) : ∫⁻ r in Ioi (0 : ℝ), K (s, r) =
        ENNReal.ofReal (Real.exp (-q * s) * a s) *
          ENNReal.ofReal (∫ r in Ioi (0 : ℝ), Real.exp (-q * r) * φ r) := by
      have h1 : ∫⁻ r in Ioi (0 : ℝ), K (s, r) =
          ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-q * (s + v)) * (a s * φ v)) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
          ← lintegral_add_left_eq_self (fun r ↦ (Ioi (0 : ℝ)).indicator (fun z ↦ K (s, z)) r) s]
        refine lintegral_congr fun v ↦ ?_
        by_cases hv : 0 < v
        · simp [Set.indicator_of_mem (mem_Ioi.mpr hv),
            Set.indicator_of_mem (mem_Ioi.mpr (add_pos hs hv)), K, lt_add_of_pos_right s hv]
        · simp only [Set.indicator_of_notMem (show v ∉ Ioi (0 : ℝ) from hv)]
          by_cases hsv : 0 < s + v
          · simp [Set.indicator_of_mem (mem_Ioi.mpr hsv), K, show ¬(s < s + v) by linarith]
          · simp [Set.indicator_of_notMem (show s + v ∉ Ioi (0 : ℝ) from hsv)]
      rw [h1, ofReal_integral_eq_lintegral_ofReal hφ_int (ae_restrict_of_forall_mem
            measurableSet_Ioi fun v hv ↦ mul_nonneg (Real.exp_nonneg _) (hφ_nn v hv)),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (ha_nn s hs))]
      congr 1; rw [mul_add, Real.exp_add]; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal ha_int (ae_restrict_of_forall_mem measurableSet_Ioi
        fun s hs ↦ mul_nonneg (Real.exp_nonneg _) (ha_nn s hs)),
      mul_comm, ← ENNReal.ofReal_mul (setIntegral_nonneg measurableSet_Ioi fun r hr ↦
        mul_nonneg (Real.exp_nonneg _) (hφ_nn r hr))]
  rw [hleft] at hton
  have hinner_r (r : ℝ) : ∫⁻ s in Ioi (0 : ℝ), K (s, r) =
      ENNReal.ofReal (Real.exp (-q * r)) *
        ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (a s * φ (r - s)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Ioo (0 : ℝ) r
    · simp only [Set.indicator_of_mem hs, Set.indicator_of_mem (mem_Ioi.mpr hs.1), K,
        hs.2, ↓reduceIte, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    · rw [Set.indicator_of_notMem hs]; by_cases hs0 : 0 < s
      · simp [Set.indicator_of_mem (mem_Ioi.mpr hs0), K, show ¬(s < r) from fun h ↦ hs ⟨hs0, h⟩]
      · simp [Set.indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs0)]
  have hB_ae_enn : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))),
      ENNReal.ofReal (Real.exp (-q * r) * B r) = ∫⁻ s in Ioi (0 : ℝ), K (s, r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      (ae_lt_top hK_m.lintegral_prod_left' (hton.symm ▸ ENNReal.ofReal_ne_top)).mono
        fun _ h ↦ h.ne] with r _ hfin
    rw [hinner_r r] at hfin ⊢
    have hfin_s : ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (a s * φ (r - s)) ≠ ⊤ := fun htop_s ↦
      hfin (by rw [htop_s, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'])
    have hint_s : IntegrableOn (fun s : ℝ ↦ a s * φ (r - s)) (Ioo 0 r) volume :=
      ⟨(ha_m.mul (hφ_m.comp (measurable_const.sub measurable_id))).aestronglyMeasurable, by
        rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦
          Real.eNorm_eq_ofReal (mul_nonneg (ha_nn s hs.1) (hφ_nn (r - s) (sub_pos.mpr hs.2)))]
        exact lt_top_iff_ne_top.mpr hfin_s⟩
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _), ofReal_integral_eq_lintegral_ofReal hint_s
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
        mul_nonneg (ha_nn s hs.1) (hφ_nn (r - s) (sub_pos.mpr hs.2)))]
  have hB_nn : ∀ᵐ r ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ Real.exp (-q * r) * B r :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun r _ ↦
      mul_nonneg (Real.exp_nonneg _) (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        mul_nonneg (ha_nn s hs.1) (hφ_nn (r - s) (sub_pos.mpr hs.2)))
  have hB_int : IntegrableOn (fun r : ℝ ↦ Real.exp (-q * r) * B r) (Ioi 0) volume :=
    ⟨(hK_m.lintegral_prod_left'.ennreal_toReal).aestronglyMeasurable.congr (by
        filter_upwards [hB_nn, hB_ae_enn] with r hnn heq; rw [← heq, ENNReal.toReal_ofReal hnn]),
      by rw [HasFiniteIntegral, lintegral_congr_ae (by
          filter_upwards [hB_nn, hB_ae_enn] with r hnn heq; rw [Real.eNorm_eq_ofReal hnn, heq]),
          ← hton]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨hB_int, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hB_int hB_nn
  rw [lintegral_congr_ae hB_ae_enn, ← hton] at hof
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hB_nn)
    (mul_nonneg (setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      mul_nonneg (Real.exp_nonneg _) (hφ_nn r hr))
      (setIntegral_nonneg measurableSet_Ioi fun s hs ↦
        mul_nonneg (Real.exp_nonneg _) (ha_nn s hs)))).mp hof

private lemma michna_resolvent_neg (h : HasLaplaceExponent P (fun t ω ↦ t - X t ω) ψ)
    (htop : Tendsto ψ atTop atTop) {f : ℝ → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ s > 0, ∀ x, 0 ≤ f x s)
    (hf_law : ∀ s > 0, P.map (X s) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x s)))
    (hu_cont : ∀ q > 0,
      ContinuousOn (fun v : ℝ ↦ ∫ s in Ioi (0 : ℝ), Real.exp (-q * s) * f (v + s) s) (Ioi 0))
    {u q : ℝ} (hu : 0 < u) (hq : 0 < q) :
    ContinuousAt
        (fun y : ℝ ↦ resolventDensity P (fun t ω ↦ t - X t ω) q (laplaceRightInverse ψ q) y)
        (-u) ∧
      resolventDensity P (fun t ω ↦ t - X t ω) q (laplaceRightInverse ψ q) (-u) =
        ∫ s in Ioi (0 : ℝ), Real.exp (-q * s) * f (u + s) s := by
  have := h.isProbabilityMeasure
  have hfL_meas : Measurable (Function.uncurry fun s y : ℝ ↦ f (s - y) s) :=
    hf_meas.comp ((measurable_fst.sub measurable_snd).prodMk measurable_fst)
  have hfL_law : ∀ s > 0, P.map (fun ω ↦ s - X s ω) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (f (s - y) s)) := fun s hs ↦
    map_sub_left_withDensity (Y := X s) (g := fun x ↦ f x s) (s := s)
      (measurable_eval_of_sub h.isLevyProcess hs.le) (hf_law s hs)
  have hfL_cont : ContinuousOn (fun y : ℝ ↦ ∫ s in Ioi (0 : ℝ), Real.exp (-q * s) * f (s - y) s)
      (Iio 0) :=
    ((hu_cont q hq).comp continuous_neg.continuousOn fun _ hy ↦ neg_pos.mpr hy).congr fun y _ ↦
      setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by rw [show s - y = -y + s by ring]
  have hres_neg (y : ℝ) (hy : y < 0) :
      resolventDensity P (fun t ω ↦ t - X t ω) q (laplaceRightInverse ψ q) y =
        ∫ s in Ioi (0 : ℝ), Real.exp (-q * s) * f (s - y) s :=
    (h.resolventDensity_eq_integral_density_neg (f := fun s y ↦ f (s - y) s) htop hq hy hfL_meas
      (fun s hs z ↦ hf_nn s hs (s - z)) hfL_law hfL_cont).symm
  refine ⟨(hfL_cont.continuousAt (Iio_mem_nhds (neg_lt_zero.mpr hu))).congr
    (Filter.eventually_of_mem (Iio_mem_nhds (neg_lt_zero.mpr hu)) fun y hy ↦ (hres_neg y hy).symm),
    ?_⟩
  rw [hres_neg (-u) (neg_lt_zero.mpr hu)]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by rw [show s - -u = u + s by ring]

private lemma michna_laplace_eq (h : HasLaplaceExponent P (fun t ω ↦ t - X t ω) ψ)
    (htop : Tendsto ψ atTop atTop)
    {f : ℝ → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ s > 0, ∀ x, 0 ≤ f x s)
    (hf_law : ∀ s > 0, P.map (X s) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x s)))
    (hu_cont : ∀ q > 0,
      ContinuousOn (fun v : ℝ ↦ ∫ s in Ioi (0 : ℝ), Real.exp (-q * s) * f (v + s) s) (Ioi 0))
    {u q : ℝ} (hu : 0 < u) (hq : 0 < q)
    (hf_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-q * s) * f (u + s) s) (Ioi 0) volume) :
    IntegrableOn (fun r : ℝ ↦ Real.exp (-q * r) * (P.real {ω | u < X r ω - r} +
        ∫ s in (0 : ℝ)..r, (f (u + s) s / (r - s)) *
          ∫ x in Iic (r - s), P.real {ω | X (r - s) ω ≤ x})) (Ioi 0) volume ∧
      (∫ r in Ioi (0 : ℝ), Real.exp (-q * r) *
          P.real {ω | u < sSup ((fun s ↦ X s ω - s) '' Icc 0 r)}) =
        ∫ r in Ioi (0 : ℝ), Real.exp (-q * r) * (P.real {ω | u < X r ω - r} +
          ∫ s in (0 : ℝ)..r, (f (u + s) s / (r - s)) *
            ∫ x in Iic (r - s), P.real {ω | X (r - s) ω ≤ x}) := by
  have := h.isProbabilityMeasure
  set φ : ℝ → ℝ := fun r ↦ r⁻¹ * ∫ ω, max 0 (max r 0 - X (max r 0) ω) ∂P
  have hA_eq (r : ℝ) : P.real {ω | u < X r ω - r} = P.real {ω | r - X r ω < -u} := by
    congr 1; ext ω; simp only [mem_ofPred_eq]; constructor <;> intro h1 <;> linarith
  have hA_int : IntegrableOn (fun r : ℝ ↦ Real.exp (-q * r) * P.real {ω | u < X r ω - r})
      (Ioi 0) volume :=
    (integrableOn_exp_neg_prob (P := P) hq h.isLevyProcess.measurable_uncurry
      (A := Iio (-u)) measurableSet_Iio).congr_fun
      (fun r hr ↦ by simp only [max_eq_left hr.le, hA_eq r]; rfl) measurableSet_Ioi
  have hφ_lap_eq : ∫ r in Ioi (0 : ℝ), Real.exp (-q * r) * φ r = (laplaceRightInverse ψ q)⁻¹ := by
    rw [← h.spitzer_expectation_exp_eq_inv_laplaceRightInverse htop hq]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    simp only [φ, max_eq_left hr.le, div_eq_mul_inv]; ring
  obtain ⟨hB_int_raw, hB_eq_lap⟩ := laplace_convolution_Ioi (a := fun s ↦ f (u + s) s) (φ := φ)
    (hf_meas.comp ((measurable_const.add measurable_id).prodMk measurable_id))
    (measurable_id.inv.mul (measurable_posPart_integral h))
    (fun s hs ↦ hf_nn s hs _)
    (fun r hr ↦ mul_nonneg (inv_nonneg.mpr hr.le) (integral_nonneg fun _ ↦ le_max_left _ _))
    hf_int (integrableOn_of_integral_pos <| hφ_lap_eq.symm ▸ inv_pos.mpr
      (laplaceRightInverse_pos_of_pos h.continuousOn_psi h.psi_zero htop hq))
  have hB_eq (r : ℝ) (hr : 0 < r) :
      (∫ s in (0 : ℝ)..r, (f (u + s) s / (r - s)) *
        ∫ x in Iic (r - s), P.real {ω | X (r - s) ω ≤ x}) =
      ∫ s in Ioo (0 : ℝ) r, f (u + s) s * φ (r - s) := michna_conv_eq_Ioo h hr
  have hB_int : IntegrableOn (fun r : ℝ ↦ Real.exp (-q * r) *
      ∫ s in (0 : ℝ)..r, (f (u + s) s / (r - s)) *
        ∫ x in Iic (r - s), P.real {ω | X (r - s) ω ≤ x}) (Ioi 0) volume :=
    hB_int_raw.congr_fun (fun r hr ↦ by dsimp only; rw [hB_eq r hr]) measurableSet_Ioi
  refine ⟨(hA_int.add hB_int).congr_fun (fun _ _ ↦ (mul_add _ _ _).symm) measurableSet_Ioi, ?_⟩
  obtain ⟨hr_cont, hres_u⟩ := michna_resolvent_neg h htop hf_meas hf_nn hf_law hu_cont hu hq
  calc ∫ r in Ioi (0 : ℝ), Real.exp (-q * r) *
        P.real {ω | u < sSup ((fun s ↦ X s ω - s) '' Icc 0 r)}
      = ∫ r in Ioi (0 : ℝ), Real.exp (-q * r) *
          P.real {ω | sInf ((fun s ↦ s - X s ω) '' Icc 0 r) < -u} :=
        setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ congrArg _ (michna_sSup_eq_sInf u r)
    _ = (∫ r in Ioi (0 : ℝ), Real.exp (-q * r) * P.real {ω | r - X r ω < -u}) +
          (laplaceRightInverse ψ q)⁻¹ *
            resolventDensity P (fun t ω ↦ t - X t ω) q (laplaceRightInverse ψ q) (-u) :=
        (prob_L_exp_lt_neg_add_resolventDensity_strict h htop hq hu hr_cont).symm
    _ = (∫ r in Ioi (0 : ℝ), Real.exp (-q * r) * P.real {ω | u < X r ω - r}) +
          ∫ r in Ioi (0 : ℝ), Real.exp (-q * r) *
            ∫ s in (0 : ℝ)..r, (f (u + s) s / (r - s)) *
              ∫ x in Iic (r - s), P.real {ω | X (r - s) ω ≤ x} := by
        congr 1
        · exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ congrArg _ (hA_eq r).symm
        · rw [hres_u, ← hφ_lap_eq, ← hB_eq_lap]
          exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ congrArg _ (hB_eq r hr).symm
    _ = ∫ r in Ioi (0 : ℝ), Real.exp (-q * r) * (P.real {ω | u < X r ω - r} +
          ∫ s in (0 : ℝ)..r, (f (u + s) s / (r - s)) *
            ∫ x in Iic (r - s), P.real {ω | X (r - s) ω ≤ x}) := by
        rw [← integral_add hA_int hB_int]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ (mul_add _ _ _).symm

/-- **Michna's master overflow formula**: let `X` be a spectrally positive càdlàg Lévy process such
that `L t = t - X t` has Laplace exponent `ψ` diverging at `+∞`, marginal Lebesgue densities
`f · s` whose resolvent density `v ↦ ∫_0^∞ e^{-q s} f(v + s, s) ds` is continuous on `(0, ∞)`,
and `e^{-q₀ s} f(u + s, s)` integrable on `(0, ∞)` for some `q₀ > 0`. Then at every `t > 0` where
the RHS is continuous, `P(sup_{[0, t]} (X s - s) > u)` equals
`P(X t - t > u) + ∫_0^t (f(u + s, s) / (t - s)) ∫_{-∞}^{t-s} P(X(t-s) ≤ x) dx ds`. -/
theorem michna_overflow_prob_eq (h : HasLaplaceExponent P (fun t ω ↦ t - X t ω) ψ)
    (htop : Tendsto ψ atTop atTop)
    {f : ℝ → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ s > 0, ∀ x, 0 ≤ f x s)
    (hf_law : ∀ s > 0, P.map (X s) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x s)))
    (hu_cont : ∀ q > 0,
      ContinuousOn (fun v : ℝ ↦ ∫ s in Ioi (0 : ℝ), Real.exp (-q * s) * f (v + s) s) (Ioi 0))
    {u t q₀ : ℝ} (hu : 0 < u) (ht : 0 < t) (hq₀ : 0 < q₀)
    (hf_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-q₀ * s) * f (u + s) s) (Ioi 0) volume)
    (hrhs_cont : ContinuousAt (fun r : ℝ ↦ P.real {ω | u < X r ω - r} +
      ∫ s in (0 : ℝ)..r, (f (u + s) s / (r - s)) *
        ∫ x in Iic (r - s), P.real {ω | X (r - s) ω ≤ x}) t) :
    P.real {ω | u < sSup ((fun s ↦ X s ω - s) '' Icc 0 t)} =
      P.real {ω | u < X t ω - t} +
        ∫ s in (0 : ℝ)..t, (f (u + s) s / (t - s)) *
          ∫ x in Iic (t - s), P.real {ω | X (t - s) ω ≤ x} := by
  have := h.isProbabilityMeasure
  have hF_mono : MonotoneOn (fun r : ℝ ↦
      P.real {ω | u < sSup ((fun s ↦ X s ω - s) '' Icc 0 r)}) (Ioi 0) := fun r₁ hr₁ r₂ hr₂ hle ↦ by
    refine measureReal_mono fun ω (hω : u < sSup ((fun s ↦ X s ω - s) '' Icc 0 r₁)) ↦ ?_
    change u < sSup ((fun s ↦ X s ω - s) '' Icc 0 r₂)
    have hY := isLevyProcess_neg h.isLevyProcess
    have hY_eq : (fun s ↦ X s ω - s) = (fun s ↦ -(s - X s ω)) := funext fun s ↦ by simp
    rw [hY_eq] at hω ⊢
    exact hω.trans_le (csSup_le_csSup (bddAbove_image_Icc_of_cadlag hY hr₂.le ω)
      ⟨-(0 - X 0 ω), ⟨0, ⟨le_rfl, hr₁.le⟩, rfl⟩⟩ (image_mono (Icc_subset_Icc_right hle)))
  have hF_int : IntegrableOn (fun r : ℝ ↦ Real.exp (-q₀ * r) *
      P.real {ω | u < sSup ((fun s ↦ X s ω - s) '' Icc 0 r)}) (Ioi 0) volume :=
    (integrableOn_exp_neg_prob (P := P) hq₀ (measurable_sInf_uncurry h.isLevyProcess)
      (A := Iio (-u)) measurableSet_Iio).congr_fun (fun r hr ↦ by
        simp only [max_eq_left hr.le, michna_sSup_eq_sInf u r]; rfl) measurableSet_Ioi
  have hf_int_ge {q : ℝ} (hq : q₀ ≤ q) :
      IntegrableOn (fun s : ℝ ↦ Real.exp (-q * s) * f (u + s) s) (Ioi 0) volume := by
    simpa only [neg_mul] using integrableOn_exp_neg_mul_of_le (by simpa only [neg_mul] using hf_int)
      hq
  exact eq_of_laplace_eq_of_monotoneOn_of_continuousAt ht hF_mono hrhs_cont hF_int
    (michna_laplace_eq h htop hf_meas hf_nn hf_law hu_cont hu hq₀ hf_int).1
    (fun q hq ↦ (michna_laplace_eq h htop hf_meas hf_nn hf_law hu_cont hu
      (hq₀.trans_le hq) (hf_int_ge hq)).2)

/-- **Michna's overflow formula under natural density regularity**: discharges RHS continuity in
`michna_overflow_prob_eq` automatically when `s ↦ f (u + s) s` is continuous on `(0, ∞)` and
bounded on `(0, t + 1)`. -/
theorem michna_overflow_prob_eq_of_continuous_bdd
    (h : HasLaplaceExponent P (fun t ω ↦ t - X t ω) ψ) (htop : Tendsto ψ atTop atTop)
    {f : ℝ → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ s > 0, ∀ x, 0 ≤ f x s)
    (hf_law : ∀ s > 0, P.map (X s) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x s)))
    (hu_cont : ∀ q > 0,
      ContinuousOn (fun v : ℝ ↦ ∫ s in Ioi (0 : ℝ), Real.exp (-q * s) * f (v + s) s) (Ioi 0))
    {u t q₀ : ℝ} (hu : 0 < u) (ht : 0 < t) (hq₀ : 0 < q₀)
    (hf_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-q₀ * s) * f (u + s) s) (Ioi 0) volume)
    (hf_cont : ContinuousOn (fun s : ℝ ↦ f (u + s) s) (Ioi 0))
    (hf_bdd : ∃ M : ℝ, ∀ s ∈ Ioo (0 : ℝ) (t + 1), f (u + s) s ≤ M) :
    P.real {ω | u < sSup ((fun s ↦ X s ω - s) '' Icc 0 t)} =
      P.real {ω | u < X t ω - t} +
        ∫ s in (0 : ℝ)..t, (f (u + s) s / (t - s)) *
          ∫ x in Iic (t - s), P.real {ω | X (t - s) ω ≤ x} :=
  michna_overflow_prob_eq h htop hf_meas hf_nn hf_law hu_cont hu ht hq₀ hf_int
    (continuousAt_michna_rhs h htop hf_meas hf_nn hf_law ht hf_cont hf_bdd)

/-- **Takács's `u > 0` overflow formula for subordinators**: for any subordinator `X` such that
`t - X t` has Laplace exponent `ψ` (with no divergence assumption on `ψ`), marginal Lebesgue
densities `f · s` with continuous resolvent density on `(0, ∞)`, and `e^{-q₀ s} f(u + s, s)`
integrable on `(0, ∞)` for some `q₀ > 0`, `P(sup_{[0, t]} (X s - s) > u)` equals
`P(X t - t > u) + ∫_0^t (f(u + s, s) / (t - s)) ∫_0^{t-s} P(X(t-s) ≤ x) dx ds`. -/
theorem takacs_overflow_prob_eq (hX : IsSubordinator P X)
    (hL : HasLaplaceExponent P (fun t ω ↦ t - X t ω) ψ)
    {f : ℝ → ℝ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ s > 0, ∀ x, 0 ≤ f x s)
    (hf_law : ∀ s > 0, P.map (X s) = volume.withDensity (fun x ↦ ENNReal.ofReal (f x s)))
    (hu_cont : ∀ q > 0,
      ContinuousOn (fun v : ℝ ↦ ∫ s in Ioi (0 : ℝ), Real.exp (-q * s) * f (v + s) s) (Ioi 0))
    {u t q₀ : ℝ} (hu : 0 < u) (ht : 0 < t) (hq₀ : 0 < q₀)
    (hf_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-q₀ * s) * f (u + s) s) (Ioi 0) volume) :
    P.real {ω | u < sSup ((fun s ↦ X s ω - s) '' Icc 0 t)} =
      P.real {ω | u < X t ω - t} +
        ∫ s in (0 : ℝ)..t, (f (u + s) s / (t - s)) *
          ∫ x in (0 : ℝ)..(t - s), P.real {ω | X (t - s) ω ≤ x} := by
  have := hL.isProbabilityMeasure
  by_cases htop : Tendsto ψ atTop atTop
  · rw [michna_overflow_prob_eq hL htop hf_meas hf_nn hf_law hu_cont hu ht hq₀ hf_int
      (continuousAt_michna_rhs_of_subordinator hX hL htop hf_meas hf_nn hf_law ht hq₀ hf_int)]
    congr 1
    rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le,
      ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hrs : 0 < t - s := sub_pos.mpr hs.2
    rw [integral_Iic_prob_le_eq_integral_posPart (hX.isLevyProcess.measurable_eval hrs.le)
        (hL.integrable_posPart hrs.le),
      ← integral_Icc_zero_prob_le_eq_integral_posPart hrs.le
        (hX.isLevyProcess.measurable_eval hrs.le) (ae_of_all _ fun ω ↦ hX.nonneg ω hrs.le)
        (hL.integrable_posPart hrs.le)]
  · have hψ_le : ∀ w ≥ 0, ψ w ≤ 0 := fun w₀ hw₀ ↦ by
      by_contra hpos; push Not at hpos
      have hw₀_pos : 0 < w₀ := lt_of_le_of_ne hw₀ fun h ↦ by linarith [h ▸ hL.psi_zero]
      refine htop (tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨w₀, fun w hw ↦ ?_⟩)
        (tendsto_id.const_mul_atTop (div_pos hpos hw₀_pos)))
      have hw_pos : 0 < w := hw₀_pos.trans_le hw
      have hconv := hL.convexOn_psi.2 (show (0 : ℝ) ∈ Ici 0 from le_rfl) hw_pos.le
        (show 0 ≤ 1 - w₀ / w by rw [sub_nonneg, div_le_one hw_pos]; exact hw)
        (div_nonneg hw₀_pos.le hw_pos.le) (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hw_pos.ne',
        hL.psi_zero] at hconv
      rw [id_eq, div_mul_eq_mul_div, div_le_iff₀ hw₀_pos]
      have h1 := mul_le_mul_of_nonneg_left hconv hw_pos.le
      linarith [show w * (w₀ / w * ψ w) = w₀ * ψ w by field_simp [hw_pos.ne']]
    have hae_ge (r : ℝ) (hr : 0 ≤ r) : ∀ᵐ ω ∂P, r ≤ X r ω := by
      have hnull (ε : ℝ) (hε : 0 < ε) : P {ω | ε ≤ r - X r ω} = 0 := by
        have hAm : MeasurableSet {ω | ε ≤ r - X r ω} :=
          measurableSet_le measurable_const (hL.isLevyProcess.measurable_eval hr)
        have hle (w : ℝ) (hw : 0 ≤ w) : P.real {ω | ε ≤ r - X r ω} ≤ Real.exp (-w * ε) := by
          have hm : Real.exp (w * ε) * P.real {ω | ε ≤ r - X r ω} ≤ 1 := by
            rw [mul_comm, ← smul_eq_mul, ← setIntegral_const, ← integral_indicator hAm]
            refine (integral_mono ((integrable_const _).indicator hAm) (hL.integrable_exp hr hw)
              fun ω ↦ by by_cases hω : ε ≤ r - X r ω
                         · rw [Set.indicator_of_mem hω]
                           exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hw)
                         · rw [Set.indicator_of_notMem hω]; exact Real.exp_nonneg _).trans
              ((hL.integral_exp_eq hr hw).trans_le (Real.exp_le_one_iff.mpr
                (mul_nonpos_of_nonneg_of_nonpos hr (hψ_le w hw))))
          have := mul_le_mul_of_nonneg_left hm (Real.exp_nonneg (-w * ε))
          rwa [← mul_assoc, ← Real.exp_add, show -w * ε + w * ε = 0 by ring, Real.exp_zero,
            one_mul, mul_one] at this
        exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp <| le_antisymm
          (ge_of_tendsto (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const hε))
            (eventually_atTop.mpr ⟨0, hle⟩)) measureReal_nonneg
      refine ae_iff.mpr (measure_mono_null (fun ω (hω : ¬ r ≤ X r ω) ↦ ?_)
        (measure_iUnion_null fun n : ℕ ↦ hnull (((n : ℝ) + 1)⁻¹) (by positivity)))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (not_le.mp hω))
      exact mem_iUnion.mpr ⟨n, by simpa [one_div] using hn.le⟩
    have hq_ae (q : ℚ) : ∀ᵐ ω ∂P, (q : ℝ) ∈ Icc 0 t → X (q : ℝ) ω - (q : ℝ) ≤ X t ω - t := by
      by_cases hq : (q : ℝ) ∈ Icc 0 t
      · refine ae_iff.mpr (measure_mono_null (fun ω hω ↦ ?_)
            (show P ((fun ω ↦ X t ω - X (q : ℝ) ω) ⁻¹' Iio (t - (q : ℝ))) = 0 by
          rw [← Measure.map_apply (f := fun ω ↦ X t ω - X (q : ℝ) ω)
                ((hX.isLevyProcess.measurable_eval ht.le).sub
                  (hX.isLevyProcess.measurable_eval hq.1)) measurableSet_Iio,
            hX.isLevyProcess.map_sub_eq hq.1 hq.2,
            Measure.map_apply (hX.isLevyProcess.measurable_eval (sub_nonneg.mpr hq.2))
              measurableSet_Iio]
          exact (ae_iff.mp (hae_ge (t - (q : ℝ)) (sub_nonneg.mpr hq.2))).symm ▸
            congrArg P (by ext ω; simp only [mem_preimage, mem_Iio, mem_ofPred_eq, not_le])))
        simp only [mem_preimage, mem_Iio, mem_ofPred_eq, not_forall, not_le] at hω ⊢
        linarith [hω.2]
      · exact ae_of_all _ fun _ hmem ↦ absurd hmem hq
    have hsSup_ae : ∀ᵐ ω ∂P, sSup ((fun s ↦ X s ω - s) '' Icc 0 t) = X t ω - t := by
      have hY := isLevyProcess_sub_id hX.isLevyProcess
      filter_upwards [ae_all_iff.mpr hq_ae] with ω hω
      refine le_antisymm (csSup_le ⟨X 0 ω - 0, ⟨0, ⟨le_rfl, ht.le⟩, rfl⟩⟩ fun _ ⟨s, hs, hse⟩ ↦ ?_)
        (le_csSup (bddAbove_image_Icc_of_cadlag hY ht.le ω) ⟨t, ⟨ht.le, le_rfl⟩, rfl⟩)
      rw [← hse]; rcases eq_or_lt_of_le hs.2 with rfl | hst
      · exact le_rfl
      · have hs0 : (0 : ℝ) ≤ s := hs.1; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨δ, hδ, hc⟩ := Metric.continuousWithinAt_iff.mp
          ((hY.isCadlag ω).isRightContinuous ⟨s, hs0⟩) ε hε
        obtain ⟨q, hsq, hqm⟩ := exists_rat_btwn (lt_min hst (lt_add_of_pos_right s hδ))
        have hq0 : (0 : ℝ) ≤ (q : ℝ) := hs0.trans hsq.le
        have hcd : dist (X (q : ℝ) ω - (q : ℝ)) (X s ω - s) < ε :=
          hc (show (⟨(q : ℝ), hq0⟩ : ℝ≥0) ∈ Ioi ⟨s, hs0⟩ from hsq)
            (by change dist (q : ℝ) s < δ
                rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hsq)]; linarith [(lt_min_iff.mp hqm).2])
        rw [Real.dist_eq] at hcd; dsimp only
        linarith [(abs_lt.mp hcd).1, hω q ⟨hq0, (lt_min_iff.mp hqm).1.le⟩]
    rw [show P.real {ω | u < sSup ((fun s ↦ X s ω - s) '' Icc 0 t)} = P.real {ω | u < X t ω - t} by
        simp only [measureReal_def]; congr 1
        exact measure_congr (hsSup_ae.mono fun ω hω ↦ by simp [hω]),
      show ∫ s in (0 : ℝ)..t, (f (u + s) s / (t - s)) *
          ∫ x in (0 : ℝ)..(t - s), P.real {ω | X (t - s) ω ≤ x} = 0 by
        rw [intervalIntegral.integral_of_le ht.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        have hrs : 0 < t - s := sub_pos.mpr hs.2
        rw [show ∫ x in (0 : ℝ)..(t - s), P.real {ω | X (t - s) ω ≤ x} = 0 by
          rw [intervalIntegral.integral_of_le hrs.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
          refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
          simp [measureReal_def, measure_mono_null (s := {ω | X (t - s) ω ≤ x})
            (fun ω hω ↦ not_le.mpr (lt_of_le_of_lt hω hx.2)) (ae_iff.mp (hae_ge (t - s) hrs.le))],
          mul_zero], add_zero]

/-! ### Section 4: Concrete Nontrivial Witness -/

/-- Concrete nontrivial witness demonstrating `eq_of_laplace_eq_of_monotoneOn_of_continuousAt` on
a step function discontinuous at `1` (`F t := if t < 1 then 0 else 1` vs
`G t := if t ≤ 1 then 0 else 1`), confirming pointwise recovery at `t₀ = 2`. -/
theorem eq_of_laplace_eq_monotone_witness :
    (if (2 : ℝ) < 1 then (0 : ℝ) else 1) = (if (2 : ℝ) ≤ 1 then (0 : ℝ) else 1) := by
  let F (t : ℝ) : ℝ := if t < 1 then 0 else 1; let G (t : ℝ) : ℝ := if t ≤ 1 then 0 else 1
  have hae : F =ᵐ[volume.restrict (Ioi (0 : ℝ))] G := by
    filter_upwards [ae_iff.mpr (measure_mono_null (fun _ ht ↦ not_not.mp ht) (by
      rw [Measure.restrict_apply (measurableSet_singleton (1 : ℝ))]
      exact measure_mono_null inter_subset_left Real.volume_singleton))] with t ht
    dsimp only [F, G]; rcases lt_or_gt_of_ne ht with hlt | hgt
    · simp [hlt, hlt.le]
    · simp [not_lt.mpr hgt.le, not_le.mpr hgt]
  have hF_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-1 * t) * F t) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).mono'
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).mul
        (measurable_const.ite (measurableSet_lt measurable_id measurable_const)
          measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by dsimp only [F]; split_ifs <;> simp [Real.exp_nonneg])
  exact eq_of_laplace_eq_of_monotoneOn_of_continuousAt (F := F) (G := G) (s₀ := 1) (t₀ := 2)
    (by norm_num) (fun _ _ _ _ hxy ↦ by
      dsimp only [F]; split_ifs <;> first | exact le_rfl | exact zero_le_one | linarith)
    (continuousAt_const.congr (Filter.eventually_of_mem (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2))
      fun t ht ↦ by dsimp only [G]; rw [ite_eq_right (not_le.mpr ht)]))
    hF_int (hF_int.congr_fun_ae (hae.mono fun t ht ↦ by simp [ht])) fun q _ ↦
      setIntegral_congr_ae measurableSet_Ioi
        (((ae_restrict_iff' measurableSet_Ioi).mp hae).mono fun t ht hmem ↦ by rw [ht hmem])

end ProbabilityTheory
