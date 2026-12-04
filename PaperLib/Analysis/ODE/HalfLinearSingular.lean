module

public import PaperLib.Analysis.ODE.HalfLinearPrufer

import PaperLib.Analysis.ODE.HalfLinearVolterra
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Singular Weighted Half-Linear ODEs

Well-posedness, canonical $p$-Prüfer phase lifting, and uniform continuous parameter dependence
for the singular weighted half-linear initial value problem on `[0, ∞)`:
`d/dt (t^γ h(t) Φ_p(w'(t))) + λ t^γ h(t) Φ_p(w(t)) = 0` on `(0, ∞)`, with `w(0) = -1` and
`w'(0^+) = 0`, where `p > 1`, `λ > 0`, `γ ≥ 0`, and `h : ℝ → ℝ` is positive and continuous on
`[0, ∞)` and `C^1` on `(0, ∞)`.

Local existence, uniqueness, and uniform parameter stability near the singular endpoint `t = 0`
(uniformly across initial points `a ≥ 0` and exponents `γ ≥ 0`) come from the Volterra contraction
theory in `PaperLib.Analysis.ODE.HalfLinearVolterra`; global extension to `(0, ∞)`, canonical
phase lifting, and propagation of uniform convergence to arbitrary compacts `[c, d] ⊂ (0, ∞)`
follow from `PaperLib.Analysis.ODE.HalfLinearPrufer`.

## Main declarations

- `ODE.IsSingularHalfLinearSol`, `ODE.isSingularHalfLinearSol_iff`,
  `ODE.IsSingularHalfLinearSol.isHalfLinearSol`, `ODE.isSingularHalfLinearSol_iff_isHalfLinearSol`,
  `ODE.IsSingularHalfLinearSol.continuousOn_deriv`, `ODE.IsSingularHalfLinearSol.contDiffOn_one`,
  `ODE.IsSingularHalfLinearSol.deriv_pos_eventually`.
- `ODE.eqOn_Ici_of_isSingularHalfLinearSol`, `ODE.existsUnique_isSingularHalfLinearSol`.
- `ODE.exists_eventually_le_weight_T`, `ODE.eqOn_pPruferPhase_Ioi_of_tendsto_neg_piP_div_two`,
  `ODE.exists_pPruferPhase_of_isSingularHalfLinearSol`.
- `ODE.tendsto_singularHalfLinear_uniformOn_Icc`,
  `ODE.tendsto_pPruferPhase_singular_uniformOn_Icc`.
- `ODE.exists_isSingularHalfLinearSol_witness`, `ODE.not_isSingularHalfLinearSol_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set TauCeti.Manifold
open scoped Topology

namespace ODE

/-! ### Private calculus and weight helpers -/

private lemma conj_gt_one {p : ℝ} (hp : 1 < p) : 1 < p / (p - 1) := by
  rw [one_lt_div (sub_pos.mpr hp)]; linarith

private lemma signedPower_conj_signedPower {p : ℝ} (hp : 1 < p) (s : ℝ) :
    signedPower (p / (p - 1)) (signedPower p s) = s := by
  have hq := conj_gt_one hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hexp : (p - 1) * (p / (p - 1) - 1) = 1 := by field_simp [hp1.ne']; ring
  rcases le_or_gt 0 s with hs | hs
  · rw [signedPower_of_nonneg hp hs, signedPower_of_nonneg hq (rpow_nonneg hs _),
      ← rpow_mul hs, hexp, rpow_one]
  · have hpos : 0 < -s := neg_pos.mpr hs
    rw [signedPower_of_neg p hs, signedPower_neg,
      signedPower_of_nonneg hq (rpow_nonneg hpos.le _), ← rpow_mul hpos.le, hexp, rpow_one,
      neg_neg]

private lemma rpow_p_mul_sub_one {p lam : ℝ} (hp : 1 < p) (hlam : 0 < lam) :
    (p - 1) * ((lam / (p - 1)) ^ (1 / p)) ^ p = lam := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [← rpow_mul (div_pos hlam hp1).le, one_div_mul_cancel (zero_lt_one.trans hp).ne', rpow_one,
    mul_div_cancel₀ _ hp1.ne']

private lemma continuousOn_rpow_Ici {γ : ℝ} (hγ : 0 ≤ γ) :
    ContinuousOn (fun t : ℝ ↦ t ^ γ) (Ici 0) := by
  rcases eq_or_lt_of_le hγ with rfl | hγp
  · simpa only [rpow_zero] using continuousOn_const
  · exact (continuous_id.rpow_const fun _ ↦ Or.inr hγp.le).continuousOn

private lemma hasDerivAt_weight_Ioi {γ : ℝ} {h h' : ℝ → ℝ}
    (hh_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h (h' t) t) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    HasDerivAt (fun s ↦ s ^ γ * h s) (γ * t ^ (γ - 1) * h t + t ^ γ * h' t) t :=
  ((hasDerivAt_rpow_const (p := γ) (Or.inl ht.ne')).mul (hh_deriv t ht)).congr_deriv (by ring)

private lemma weight_logDeriv_eq {γ : ℝ} {h h' : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (hht : 0 < h t) :
    -(γ * t ^ (γ - 1) * h t + t ^ γ * h' t) / (t ^ γ * h t) = -(γ / t + h' t / h t) := by
  have htγ : t ^ γ ≠ 0 := (rpow_pos_of_pos ht γ).ne'
  have hpow : t ^ (γ - 1) * t = t ^ γ := by rw [← rpow_add_one ht.ne']; congr 1; ring
  field_simp [ht.ne', hht.ne', htγ]
  rw [show (γ * t ^ (γ - 1) * h t + t ^ γ * h' t) * t =
      γ * (t ^ (γ - 1) * t) * h t + t ^ γ * h' t * t by ring, hpow]; ring

private lemma continuousOn_weight_T {γ : ℝ} {T h h' : ℝ → ℝ}
    (hh_c : ContinuousOn h (Ioi 0)) (hh_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < h t)
    (hh'_c : ContinuousOn h' (Ioi 0))
    (hT : ∀ t ∈ Ioi (0 : ℝ), T t = -(γ / t + h' t / h t)) : ContinuousOn T (Ioi 0) :=
  ((continuousOn_const.div continuousOn_id fun _ ht ↦ (mem_Ioi.mp ht).ne').add
    (hh'_c.div hh_c fun t ht ↦ (hh_pos t ht).ne')).neg.congr fun t ht ↦ hT t ht

/-! ### Section 1: Singular Half-Linear Solution Predicate and Divergence-Form Bridge -/

section Predicate

/-- Singular weighted half-linear ODE solution predicate on `[0, ∞)` for
`(t^γ h(t) Φ_p(w'(t)))' = -lam * t^γ h(t) Φ_p(w(t))` with `w(0) = -1` and `w'(0^+) = 0`. -/
def IsSingularHalfLinearSol (p lam γ : ℝ) (h : ℝ → ℝ) (w : ℝ → ℝ) : Prop :=
  ContinuousOn w (Ici 0) ∧ w 0 = -1 ∧ HasDerivWithinAt w 0 (Ici 0) 0 ∧
    Tendsto (deriv w) (𝓝[>] 0) (𝓝 0) ∧
    ∀ t ∈ Ioi (0 : ℝ), HasDerivAt w (deriv w t) t ∧
      HasDerivAt (fun s ↦ s ^ γ * h s * signedPower p (deriv w s))
        (-lam * (t ^ γ * h t) * signedPower p (w t)) t

@[simp, grind =]
theorem isSingularHalfLinearSol_iff {p lam γ : ℝ} {h w : ℝ → ℝ} :
    IsSingularHalfLinearSol p lam γ h w ↔
      ContinuousOn w (Ici 0) ∧ w 0 = -1 ∧ HasDerivWithinAt w 0 (Ici 0) 0 ∧
      Tendsto (deriv w) (𝓝[>] 0) (𝓝 0) ∧
      ∀ t ∈ Ioi (0 : ℝ), HasDerivAt w (deriv w t) t ∧
        HasDerivAt (fun s ↦ s ^ γ * h s * signedPower p (deriv w s))
          (-lam * (t ^ γ * h t) * signedPower p (w t)) t := Iff.rfl

/-- Bridge from `ODE.IsSingularHalfLinearSol` to `ODE.IsHalfLinearSol` on `(0, ∞)` when `h` is
positive and differentiable on `(0, ∞)` with `T(t) = -(γ / t + h'(t) / h(t))`. -/
theorem IsSingularHalfLinearSol.isHalfLinearSol {p lam γ : ℝ} {T h h' w : ℝ → ℝ}
    (hh_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < h t) (hh_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h (h' t) t)
    (hT : ∀ t ∈ Ioi (0 : ℝ), T t = -(γ / t + h' t / h t))
    (hw : IsSingularHalfLinearSol p lam γ h w) : IsHalfLinearSol p lam T (Ioi 0) w :=
  (isHalfLinearSol_iff_divergence (μ := fun t ↦ t ^ γ * h t)
    (μ' := fun t ↦ γ * t ^ (γ - 1) * h t + t ^ γ * h' t)
    (fun t ht ↦ mul_pos (rpow_pos_of_pos ht γ) (hh_pos t ht))
    (fun t ht ↦ hasDerivAt_weight_Ioi hh_deriv ht)
    (fun t ht ↦ by rw [hT t ht, weight_logDeriv_eq ht (hh_pos t ht)])).mpr hw.2.2.2.2

/-- Equivalence between `ODE.IsSingularHalfLinearSol` and `ODE.IsHalfLinearSol` on `(0, ∞)` paired
with the singular initial data at `0`. -/
theorem isSingularHalfLinearSol_iff_isHalfLinearSol {p lam γ : ℝ} {T h h' w : ℝ → ℝ}
    (hh_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < h t) (hh_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h (h' t) t)
    (hT : ∀ t ∈ Ioi (0 : ℝ), T t = -(γ / t + h' t / h t)) :
    IsSingularHalfLinearSol p lam γ h w ↔
      ContinuousOn w (Ici 0) ∧ w 0 = -1 ∧ HasDerivWithinAt w 0 (Ici 0) 0 ∧
      Tendsto (deriv w) (𝓝[>] 0) (𝓝 0) ∧ IsHalfLinearSol p lam T (Ioi 0) w := by
  rw [isSingularHalfLinearSol_iff, isHalfLinearSol_iff_divergence (μ := fun t ↦ t ^ γ * h t)
    (μ' := fun t ↦ γ * t ^ (γ - 1) * h t + t ^ γ * h' t)
    (fun t ht ↦ mul_pos (rpow_pos_of_pos ht γ) (hh_pos t ht))
    (fun t ht ↦ hasDerivAt_weight_Ioi hh_deriv ht)
    (fun t ht ↦ by rw [hT t ht, weight_logDeriv_eq ht (hh_pos t ht)])]

/-- Continuity of `deriv w` on `(0, ∞)` for any singular half-linear solution. -/
theorem IsSingularHalfLinearSol.continuousOn_deriv {p lam γ : ℝ} (hp : 1 < p) {h w : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Ioi 0)) (hh_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < h t)
    (hw : IsSingularHalfLinearSol p lam γ h w) : ContinuousOn (deriv w) (Ioi 0) := by
  have hμ_c : ContinuousOn (fun s ↦ s ^ γ * h s) (Ioi 0) :=
    (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne').mul hh_cont
  have hF_c : ContinuousOn (fun s ↦ s ^ γ * h s * signedPower p (deriv w s)) (Ioi 0) :=
    fun t ht ↦ (hw.2.2.2.2 t ht).2.continuousAt.continuousWithinAt
  have hsp_c : ContinuousOn (fun s ↦ signedPower p (deriv w s)) (Ioi 0) :=
    (hF_c.div hμ_c fun t ht ↦ (mul_pos (rpow_pos_of_pos ht γ) (hh_pos t ht)).ne').congr
      fun t ht ↦ (mul_div_cancel_left₀ _
        (mul_pos (rpow_pos_of_pos ht γ) (hh_pos t ht)).ne').symm
  exact ((continuous_signedPower (conj_gt_one hp)).comp_continuousOn hsp_c).congr
    fun _ _ ↦ (signedPower_conj_signedPower hp _).symm

/-- Regularity upgrade: every singular half-linear solution belongs to `C^1([0, ∞))`. -/
theorem IsSingularHalfLinearSol.contDiffOn_one {p lam γ : ℝ} (hp : 1 < p) {h w : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Ioi 0)) (hh_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < h t)
    (hw : IsSingularHalfLinearSol p lam γ h w) : ContDiffOn ℝ 1 w (Ici 0) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
  have hd_eq : ∀ t ∈ Ioi (0 : ℝ), derivWithin w (Ici 0) t = deriv w t := fun t ht ↦
    (hw.2.2.2.2 t ht).1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht.le)
  have hd0 : derivWithin w (Ici 0) 0 = 0 := hw.2.2.1.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hpos
    · exact hw.2.2.1.differentiableWithinAt
    · exact (hw.2.2.2.2 t hpos).1.differentiableAt.differentiableWithinAt
  · rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hpos
    · have hnhds : 𝓝[Ici (0 : ℝ)] 0 = pure 0 ⊔ 𝓝[>] 0 := by
        rw [show Ici (0 : ℝ) = {0} ∪ Ioi 0 by ext x; simp [le_iff_eq_or_lt, eq_comm],
          nhdsWithin_union, nhdsWithin_singleton]
      rw [ContinuousWithinAt, hd0, hnhds, tendsto_sup]
      exact ⟨by simpa only [hd0] using tendsto_pure_nhds (derivWithin w (Ici 0)) 0,
        hw.2.2.2.1.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs
                              exact (hd_eq s hs).symm)⟩
    · exact (((hw.continuousOn_deriv hp hh_cont hh_pos).continuousAt
        (isOpen_Ioi.mem_nhds hpos)).congr (by
          filter_upwards [isOpen_Ioi.mem_nhds hpos] with s hs
          exact (hd_eq s hs).symm)).continuousWithinAt

private lemma singular_flux_eq_integral {p lam γ : ℝ} (hp : 1 < p) (hγ : 0 ≤ γ) {h w : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Ici 0)) (hw : IsSingularHalfLinearSol p lam γ h w)
    {t : ℝ} (ht : 0 < t) :
    t ^ γ * h t * signedPower p (deriv w t) =
      ∫ r in (0 : ℝ)..t, r ^ γ * h r * (-lam * signedPower p (w r)) := by
  let F : ℝ → ℝ := fun s ↦ s ^ γ * h s * signedPower p (deriv w s)
  let G : ℝ → ℝ := fun r ↦ r ^ γ * h r * (-lam * signedPower p (w r))
  have hG_c : ContinuousOn G (Icc 0 t) :=
    ((continuousOn_rpow_Ici hγ).mono Icc_subset_Ici_self |>.mul
      (hh_cont.mono Icc_subset_Ici_self)).mul (continuousOn_const.mul
      ((continuous_signedPower hp).comp_continuousOn (hw.1.mono Icc_subset_Ici_self)))
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hsp0 : Tendsto (fun s ↦ signedPower p (deriv w s)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, signedPower_zero] using
        ((continuous_signedPower hp).tendsto 0).comp hw.2.2.2.1
    have hμ0 : Tendsto (fun s ↦ s ^ γ * h s) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ γ * h 0)) :=
      (((continuousOn_rpow_Ici hγ).continuousWithinAt le_rfl).mul
        (hh_cont.continuousWithinAt le_rfl)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    simpa only [mul_zero] using hμ0.mul hsp0
  have hR : Tendsto (fun ε ↦ ∫ r in ε..t, G r) (𝓝[>] 0) (𝓝 (∫ r in (0 : ℝ)..t, G r)) := by
    have hc := intervalIntegral.continuousOn_primitive_interval_left (μ := volume) (f := G)
      (a := 0) (b := t) (by rw [uIcc_of_le ht.le]; exact hG_c.integrableOn_Icc)
    rw [uIcc_of_le ht.le] at hc
    exact (hc.continuousWithinAt ⟨le_rfl, ht.le⟩).mono_left <| nhdsWithin_le_iff.mpr
      (mem_of_superset (inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds ht))
        fun s hs ↦ ⟨hs.1.le, hs.2.le⟩)
  refine tendsto_nhds_unique ((show Tendsto (fun ε ↦ F t - F ε) (𝓝[>] 0) (𝓝 (F t)) by
    simpa only [sub_zero] using tendsto_const_nhds.sub hF0).congr' ?_) hR
  filter_upwards [inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds ht)] with ε hε
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := G) (a := ε) (b := t)
    (fun r hr ↦ by rw [uIcc_of_le hε.2.le] at hr
                   exact (hw.2.2.2.2 r (hε.1.trans_le hr.1)).2.congr_deriv (by dsimp [G]; ring))
    ((hG_c.mono (Icc_subset_Icc_left hε.1.le)).intervalIntegrable_of_Icc hε.2.le)).symm

/-- Every singular half-linear solution has strictly positive derivative immediately to the right
of `0`. -/
theorem IsSingularHalfLinearSol.deriv_pos_eventually {p lam γ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hγ : 0 ≤ γ) {h w : ℝ → ℝ} (hh_cont : ContinuousOn h (Ici 0))
    (hh_pos : ∀ t ∈ Ici (0 : ℝ), 0 < h t) (hw : IsSingularHalfLinearSol p lam γ h w) :
    ∀ᶠ t in 𝓝[>] 0, 0 < deriv w t := by
  have hw_neg : ∀ᶠ r in 𝓝[≥] 0, w r < 0 := (hw.1.continuousWithinAt le_rfl).eventually
    (by rw [hw.2.1]; exact Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hw_neg
  obtain ⟨δ, hδ, hδ_neg⟩ := hw_neg
  filter_upwards [inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hδ)] with t ht
  have ht0 : 0 < t := ht.1; have htd : t < δ := ht.2
  let G : ℝ → ℝ := fun r ↦ r ^ γ * h r * (-lam * signedPower p (w r))
  have hG_c : ContinuousOn G (Icc 0 t) :=
    ((continuousOn_rpow_Ici hγ).mono Icc_subset_Ici_self |>.mul
      (hh_cont.mono Icc_subset_Ici_self)).mul (continuousOn_const.mul
      ((continuous_signedPower hp).comp_continuousOn (hw.1.mono Icc_subset_Ici_self)))
  have hsp_neg : ∀ r ∈ Icc 0 t, signedPower p (w r) < 0 := fun r hr ↦ by
    have hwr : w r < 0 :=
      hδ_neg (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]; linarith [hr.2]) hr.1
    rw [signedPower_of_neg p hwr]; exact neg_lt_zero.mpr (rpow_pos_of_pos (neg_pos.mpr hwr) _)
  have hint_pos : 0 < ∫ r in (0 : ℝ)..t, G r := intervalIntegral.integral_pos ht0 hG_c
    (fun r hr ↦ mul_nonneg (mul_nonneg (rpow_nonneg hr.1.le γ) (hh_pos r hr.1.le).le)
      (by nlinarith [hsp_neg r ⟨hr.1.le, hr.2⟩]))
    ⟨t / 2, ⟨(half_pos ht0).le, by linarith⟩, mul_pos (mul_pos (rpow_pos_of_pos (half_pos ht0) γ)
      (hh_pos (t / 2) (half_pos ht0).le))
      (by nlinarith [hsp_neg (t / 2) ⟨(half_pos ht0).le, by linarith⟩])⟩
  rw [← singular_flux_eq_integral hp hγ hh_cont hw ht0] at hint_pos
  have hsp := pos_of_mul_pos_right hint_pos (mul_pos (rpow_pos_of_pos ht0 γ) (hh_pos t ht0.le)).le
  exact lt_of_le_of_ne ((signedPower_nonneg_iff p _).mp hsp.le)
    fun h ↦ by rw [← h, signedPower_zero] at hsp; exact lt_irrefl 0 hsp

end Predicate

/-! ### Section 2: Global Existence and Uniqueness on `[0, ∞)` -/

section WellPosedness

private lemma sol_volterra_fixedPt_small {p lam γ a δ' c₁ c₂ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hγ : 0 ≤ γ) (ha : 0 ≤ a) (haδ' : a < δ') (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂)
    {T h h' w : ℝ → ℝ} (hh_c : ContinuousOn h (Ici 0))
    (hh_b : ∀ r ∈ Icc 0 δ', c₁ ≤ h r ∧ h r ≤ c₂) (hh_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < h t)
    (hh_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h (h' t) t)
    (hT : ∀ t ∈ Ioi (0 : ℝ), T t = -(γ / t + h' t / h t))
    (hw_b : ∀ r ∈ Icc a δ', w r ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2)))
    (hsol : (a = 0 ∧ IsSingularHalfLinearSol p lam γ h w) ∨
      (0 < a ∧ IsHalfLinearSol p lam T (Ioi 0) w ∧ w a = -1 ∧ deriv w a = 0)) :
    let wt : ℝ → ℝ := fun r ↦ if r ≤ a then -1 else w r
    ContinuousOn wt (Icc 0 δ') ∧ (∀ r ∈ Icc 0 δ', wt r ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2))) ∧
    ∀ t ∈ Icc 0 δ', wt t = -1 + ∫ s in (0 : ℝ)..t, halfLinearVolterraSlope p lam γ a h wt s := by
  intro wt
  have hr : 0 < 1 / (p - 1) := one_div_pos.mpr (sub_pos.mpr hp)
  have hw_Ioi : IsHalfLinearSol p lam T (Ioi 0) w := by
    rcases hsol with ⟨_, hs⟩ | ⟨_, hs, _, _⟩
    · exact hs.isHalfLinearSol hh_pos hh_deriv hT
    · exact hs
  have hwa : w a = -1 := by
    rcases hsol with ⟨rfl, hs⟩ | ⟨_, _, hwa, _⟩ <;> [exact hs.2.1; exact hwa]
  have hR_c : ContinuousOn w (Icc a δ') := by
    rcases hsol with ⟨rfl, hs⟩ | ⟨hap, hs, _, _⟩
    · exact hs.1.mono Icc_subset_Ici_self
    · exact fun r hr ↦ ((isHalfLinearSol_iff.mp hs) r (hap.trans_le hr.1)).1.continuousAt
        |>.continuousWithinAt
  have hwt_c : ContinuousOn wt (Icc 0 δ') := by
    rw [← Icc_union_Icc_eq_Icc ha haδ'.le]
    exact ((continuousOn_const (c := (-1 : ℝ))).congr
        fun r hr ↦ by simp [wt, hr.2]).union_of_isClosed
      (hR_c.congr fun r hr ↦ by
        rcases eq_or_lt_of_le hr.1 with rfl | hgt <;> [simp [wt, hwa]; simp [wt, not_le.mpr hgt]])
      isClosed_Icc isClosed_Icc
  have hwt_b : ∀ r ∈ Icc 0 δ', wt r ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2)) := fun r hr ↦ by
    by_cases hra : r ≤ a
    · simp only [wt, hra, ↓reduceIte]; constructor <;> norm_num
    · simp only [wt, hra, ↓reduceIte]; exact hw_b r ⟨le_of_not_ge hra, hr.2⟩
  have hdw_eq : ∀ s ∈ Ioc a δ', deriv w s = halfLinearVolterraSlope p lam γ a h wt s :=
    fun s hs ↦ by
      have hs0 : 0 < s := ha.trans_lt hs.1
      have hflux : s ^ γ * h s * signedPower p (deriv w s) =
          ∫ r in a..s, r ^ γ * h r * (-lam * signedPower p (wt r)) := by
        rw [← intervalIntegral.integral_congr_ae
          (f := fun r ↦ r ^ γ * h r * (-lam * signedPower p (w r))) (by
            filter_upwards with r hr'; rw [uIoc_of_le hs.1.le] at hr'
            simp [wt, not_le.mpr hr'.1])]
        rcases hsol with ⟨rfl, hsing⟩ | ⟨hap, _, _, hdw_a⟩
        · exact singular_flux_eq_integral hp hγ hh_c hsing hs.1
        · have hdiv := (isHalfLinearSol_iff_divergence (μ := fun t ↦ t ^ γ * h t)
            (μ' := fun t ↦ γ * t ^ (γ - 1) * h t + t ^ γ * h' t)
            (fun t ht ↦ mul_pos (rpow_pos_of_pos ht γ) (hh_pos t ht))
            (fun t ht ↦ hasDerivAt_weight_Ioi hh_deriv ht)
            (fun t ht ↦ by rw [hT t ht, weight_logDeriv_eq ht (hh_pos t ht)])).mp hw_Ioi
          have hG_c : ContinuousOn (fun r ↦ r ^ γ * h r * (-lam * signedPower p (w r)))
              (Icc a s) :=
            (((continuousOn_rpow_Ici hγ).mono (fun _ hr' ↦ ha.trans hr'.1 : Icc a s ⊆ Ici 0)).mul
              (hh_c.mono (fun _ hr' ↦ ha.trans hr'.1 : Icc a s ⊆ Ici 0))).mul
              (continuousOn_const.mul ((continuous_signedPower hp).comp_continuousOn
                (hR_c.mono (Icc_subset_Icc_right hs.2))))
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun r ↦ r ^ γ * h r * signedPower p (deriv w r))
            (f' := fun r ↦ r ^ γ * h r * (-lam * signedPower p (w r))) (a := a) (b := s)
            (fun r hr' ↦ by rw [uIcc_of_le hs.1.le] at hr'
                            exact (hdiv r (hap.trans_le hr'.1)).2.congr_deriv (by ring))
            (hG_c.intervalIntegrable_of_Icc hs.1.le)
          rw [hdw_a, signedPower_zero, mul_zero, sub_zero] at hftc; exact hftc.symm
      have hsp : signedPower p (deriv w s) = halfLinearVolterraAvg p lam γ a h wt s := by
        simp only [halfLinearVolterraAvg_def, not_le.mpr hs.1, ↓reduceIte, ← hflux]
        field_simp [(hh_pos s hs0).ne', (rpow_pos_of_pos hs0 γ).ne']
      have havg_nn := halfLinearVolterraAvg_nonneg hp hlam hγ ha hc₁ hc
        (hh_c.mono Icc_subset_Ici_self) hh_b hwt_c hwt_b ⟨hs0.le, hs.2⟩
      rw [← signedPower_conj_signedPower hp (deriv w s), hsp,
        signedPower_of_nonneg (conj_gt_one hp) havg_nn, halfLinearVolterraSlope_def]
      congr 1; field_simp [(sub_pos.mpr hp).ne']; ring
  have hS_c' := continuousOn_halfLinearVolterraSlope hp hlam hγ ha hc₁ hc
    (hh_c.mono Icc_subset_Ici_self) hh_b hwt_c hwt_b
  refine ⟨hwt_c, hwt_b, fun t ht ↦ ?_⟩
  by_cases hta : t ≤ a
  · simp only [wt, hta, ↓reduceIte]
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun s hs' ↦ by
      rw [uIcc_of_le ht.1] at hs'
      simp only [halfLinearVolterraSlope_def, halfLinearVolterraAvg_def, hs'.2.trans hta,
        ↓reduceIte, Real.zero_rpow hr.ne']),
      intervalIntegral.integral_zero, add_zero]
  · have hat : a < t := lt_of_not_ge hta
    simp only [wt, hta, ↓reduceIte]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      ((hS_c'.mono (Icc_subset_Icc_right haδ'.le)).intervalIntegrable_of_Icc ha)
      ((hS_c'.mono (Icc_subset_Icc ha ht.2)).intervalIntegrable_of_Icc hat.le),
      intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun s hs' ↦ by
        rw [uIcc_of_le ha] at hs'
        simp only [halfLinearVolterraSlope_def, halfLinearVolterraAvg_def, hs'.2, ↓reduceIte,
          Real.zero_rpow hr.ne']),
      intervalIntegral.integral_zero, zero_add]
    suffices hdiff : w t - (-1) = ∫ s in a..t, halfLinearVolterraSlope p lam γ a h wt s by linarith
    rcases hsol with ⟨rfl, hsing⟩ | ⟨hap, _, _, _⟩
    · have hR : Tendsto (fun r ↦ ∫ s in r..t, halfLinearVolterraSlope p lam γ 0 h wt s) (𝓝[>] 0)
          (𝓝 (∫ s in (0 : ℝ)..t, halfLinearVolterraSlope p lam γ 0 h wt s)) := by
        have hc' := intervalIntegral.continuousOn_primitive_interval_left (μ := volume)
          (f := halfLinearVolterraSlope p lam γ 0 h wt) (a := 0) (b := t)
          (by rw [uIcc_of_le hat.le]
              exact (hS_c'.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc)
        rw [uIcc_of_le hat.le] at hc'
        exact (hc'.continuousWithinAt ⟨le_rfl, hat.le⟩).mono_left <| nhdsWithin_le_iff.mpr
          (mem_of_superset (inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hat))
            fun r hr' ↦ ⟨hr'.1.le, hr'.2.le⟩)
      refine tendsto_nhds_unique ((show Tendsto (fun r ↦ w t - w r) (𝓝[>] 0) (𝓝 (w t - (-1))) by
        simpa only [hsing.2.1] using tendsto_const_nhds.sub
          ((hsing.1.continuousWithinAt le_rfl).mono_left
            (nhdsWithin_mono 0 Ioi_subset_Ici_self))).congr' ?_) hR
      filter_upwards [inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hat)] with r hr'
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := w)
        (f' := halfLinearVolterraSlope p lam γ 0 h wt) (fun s hs' ↦ by
          rw [uIcc_of_le hr'.2.le] at hs'; have hs0 := hr'.1.trans_le hs'.1
          rw [← hdw_eq s ⟨hs0, hs'.2.trans ht.2⟩]; exact (hsing.2.2.2.2 s hs0).1)
        ((hS_c'.mono (Icc_subset_Icc hr'.1.le ht.2)).intervalIntegrable_of_Icc hr'.2.le)).symm
    · rw [← hwa, ← intervalIntegral.integral_eq_sub_of_hasDerivAt (f := w) (f' := deriv w)
        (fun s hs' ↦ by rw [uIcc_of_le hat.le] at hs'
                        exact ((isHalfLinearSol_iff.mp hw_Ioi) s (hap.trans_le hs'.1)).1)
        (((hw_Ioi.continuousOn_deriv hp).mono
          (fun _ hs' ↦ hap.trans_le hs'.1 : Icc a t ⊆ Ioi 0)).intervalIntegrable_of_Icc hat.le)]
      exact intervalIntegral.integral_congr_ae (by
        filter_upwards with s hs'; rw [uIoc_of_le hat.le] at hs'
        exact hdw_eq s ⟨hs'.1, hs'.2.trans ht.2⟩)

private lemma sol_eq_volterra_on_Icc {p lam lam₁ lam₂ γ a δ c₁ c₂ : ℝ} (hp : 1 < p)
    (hlam₁ : 0 < lam₁) (hlam_l : lam₁ ≤ lam) (hlam_u : lam ≤ lam₂) (hγ : 0 ≤ γ) (ha : 0 ≤ a)
    (haδ : a < δ) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) {T h h' w : ℝ → ℝ}
    (hh_c : ContinuousOn h (Ici 0)) (hh_b : ∀ r ∈ Icc 0 δ, c₁ ≤ h r ∧ h r ≤ c₂)
    (hh_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < h t) (hh_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h (h' t) t)
    (hh'_c : ContinuousOn h' (Ioi 0)) (hT : ∀ t ∈ Ioi (0 : ℝ), T t = -(γ / t + h' t / h t))
    (hself : (halfLinearVolterraCMax p lam₂ c₁ c₂ * δ) ^ (1 / (p - 1)) * δ ≤ 1 / 2)
    (hcon : halfLinearVolterraLipConst p lam₁ lam₂ c₁ c₂ * δ ^ (1 / (p - 1)) * δ ≤ 1 / 2)
    (hsol : (a = 0 ∧ IsSingularHalfLinearSol p lam γ h w) ∨
      (0 < a ∧ IsHalfLinearSol p lam T (Ioi 0) w ∧ w a = -1 ∧ deriv w a = 0)) :
    let wt : ℝ → ℝ := fun r ↦ if r ≤ a then -1 else w r
    ContinuousOn wt (Icc 0 δ) ∧ (∀ r ∈ Icc 0 δ, wt r ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2))) ∧
    (∀ t ∈ Icc 0 δ, wt t = -1 + ∫ s in (0 : ℝ)..t, halfLinearVolterraSlope p lam γ a h wt s) ∧
    (∀ t ∈ Icc a δ, w t = wt t) ∧
    (∀ t ∈ Ioo a δ, deriv w t = halfLinearVolterraSlope p lam γ a h wt t ∧ 0 < deriv w t) := by
  intro wt
  have hδ : 0 < δ := ha.trans_lt haδ; have hlam : 0 < lam := hlam₁.trans_le hlam_l
  have hT_c := continuousOn_weight_T (hh_c.mono Ioi_subset_Ici_self) hh_pos hh'_c hT
  have hw_Ioi : IsHalfLinearSol p lam T (Ioi 0) w := by
    rcases hsol with ⟨_, hs⟩ | ⟨_, hs, _, _⟩
    · exact hs.isHalfLinearSol hh_pos hh_deriv hT
    · exact hs
  have hwa : w a = -1 := by
    rcases hsol with ⟨rfl, hs⟩ | ⟨_, _, hwa, _⟩ <;> [exact hs.2.1; exact hwa]
  have hw_cont_a : ContinuousWithinAt w (Ici a) a := by
    rcases hsol with ⟨rfl, hs⟩ | ⟨hap, hs, _, _⟩
    · exact hs.1.continuousWithinAt le_rfl
    · exact ((isHalfLinearSol_iff.mp hs) a hap).1.continuousAt.continuousWithinAt
  have hnear : ∀ᶠ r in 𝓝[≥] a, w r ∈ Ioo (-(3 / 2 : ℝ)) (-(1 / 2)) :=
    hw_cont_a.eventually (by rw [hwa]; exact Ioo_mem_nhds (by norm_num) (by norm_num))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnear
  obtain ⟨ε, hε, hε_mem⟩ := hnear
  let δ' : ℝ := min δ (a + ε / 2)
  have haδ' : a < δ' := lt_min haδ (by linarith); have hδ'δ : δ' ≤ δ := min_le_left _ _
  have hδ'0 : 0 < δ' := ha.trans_lt haδ'
  have hw_b : ∀ r ∈ Icc a δ', w r ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2)) := fun r hr' ↦
    Ioo_subset_Icc_self (hε_mem (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr'.1)]
      linarith [hr'.2, min_le_right δ (a + ε / 2)]) hr'.1)
  obtain ⟨hwt_c', hwt_b', hwt_eq'⟩ := sol_volterra_fixedPt_small hp hlam hγ ha haδ' hc₁ hc hh_c
    (fun r hr' ↦ hh_b r ⟨hr'.1, hr'.2.trans hδ'δ⟩) hh_pos hh_deriv hT hw_b hsol
  obtain ⟨w_loc, _, hw_loc_d, hw_loc_prop, hw_loc_0, hw_loc_ode⟩ :=
    exists_halfLinearVolterra_localSol hp hlam₁ hlam_l hlam_u hγ ha hδ hc₁ hc
      (hh_c.mono Icc_subset_Ici_self) hh_b hself hcon
  have hw_loc_c : Continuous w_loc :=
    continuous_iff_continuousAt.mpr fun t ↦ (hw_loc_d t).continuousAt
  have heq_small : EqOn wt w_loc (Icc 0 δ') := eqOn_Icc_of_halfLinearVolterra_integral hp hlam₁
    hlam_l hlam_u hγ ha hδ'0 hδ'δ hc₁ hc (hh_c.mono Icc_subset_Ici_self) hh_b hself hcon
    hwt_c' hwt_b' hwt_eq' hw_loc_c.continuousOn
    (fun r hr' ↦ (hw_loc_prop r ⟨hr'.1, hr'.2.trans hδ'δ⟩).1)
    (fun t ht ↦ (hw_loc_prop t ⟨ht.1, ht.2.trans hδ'δ⟩).2.1)
  have hw_small : ∀ t ∈ Ioo a δ', w t = w_loc t := fun t ht ↦ by
    have h1 := heq_small ⟨ha.trans ht.1.le, ht.2.le⟩
    simpa only [wt, not_le.mpr ht.1, ↓reduceIte] using h1
  have hloc_hl : IsHalfLinearSol p lam T (Ioo a δ) w_loc :=
    (isHalfLinearSol_iff_divergence (I := Ioo a δ) (μ := fun t ↦ t ^ γ * h t)
      (μ' := fun t ↦ γ * t ^ (γ - 1) * h t + t ^ γ * h' t)
      (fun t ht ↦ mul_pos (rpow_pos_of_pos (ha.trans_lt ht.1) γ) (hh_pos t (ha.trans_lt ht.1)))
      (fun t ht ↦ hasDerivAt_weight_Ioi hh_deriv (ha.trans_lt ht.1))
      (fun t ht ↦ by rw [hT t (ha.trans_lt ht.1), weight_logDeriv_eq (ha.trans_lt ht.1)
        (hh_pos t (ha.trans_lt ht.1))])).mpr fun t ht ↦ ⟨hw_loc_d t, (hw_loc_ode t ht).2⟩
  let t₀ : ℝ := (a + δ') / 2
  have ht₀ : t₀ ∈ Ioo a δ' := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have heq_Ioo : EqOn w w_loc (Ioo a δ) := eqOn_of_isHalfLinearSol hp hlam isOpen_Ioo
    ordConnected_Ioo (hT_c.mono fun _ ht ↦ ha.trans_lt ht.1)
    (hw_Ioi.mono fun _ ht ↦ ha.trans_lt ht.1) hloc_hl ⟨ht₀.1, ht₀.2.trans_le hδ'δ⟩
    (hw_small t₀ ht₀) (Filter.EventuallyEq.deriv_eq (by
      filter_upwards [isOpen_Ioo.mem_nhds ht₀] with s hs; exact hw_small s hs))
  have hwt_eq_loc : EqOn wt w_loc (Icc 0 δ) := fun t ht ↦ by
    by_cases hta : t ≤ a
    · simp only [wt, hta, ↓reduceIte, (hw_loc_0 t ⟨ht.1, hta⟩ ht.2).1]
    · rcases eq_or_lt_of_le ht.2 with htd | htδ
      · rw [htd]
        have hw_c_δ : ContinuousAt w δ := ((isHalfLinearSol_iff.mp hw_Ioi) δ hδ).1.continuousAt
        have hlim : Tendsto w (𝓝[<] δ) (𝓝 (w δ)) :=
          hw_c_δ.tendsto.mono_left nhdsWithin_le_nhds
        have hlim' : Tendsto w_loc (𝓝[<] δ) (𝓝 (w_loc δ)) :=
          (hw_loc_c.tendsto δ).mono_left nhdsWithin_le_nhds
        simp only [wt, not_le.mpr haδ, ↓reduceIte]
        exact tendsto_nhds_unique hlim (hlim'.congr' (by
          filter_upwards [inter_mem_nhdsWithin (Iio δ) (Ioi_mem_nhds haδ)] with s hs
          exact (heq_Ioo ⟨hs.2, hs.1⟩).symm))
      · simp only [wt, hta, ↓reduceIte]; exact heq_Ioo ⟨lt_of_not_ge hta, htδ⟩
  have hsl_eq : ∀ s ∈ Icc 0 δ, halfLinearVolterraSlope p lam γ a h wt s =
      halfLinearVolterraSlope p lam γ a h w_loc s := fun s hs ↦ by
    simp only [halfLinearVolterraSlope_def, halfLinearVolterraAvg_def]; split_ifs with hsa
    · rfl
    · congr 2; apply intervalIntegral.integral_congr; intro r hr'
      rw [uIcc_of_le (le_of_not_ge hsa)] at hr'
      dsimp only; rw [hwt_eq_loc ⟨ha.trans hr'.1, hr'.2.trans hs.2⟩]
  refine ⟨hw_loc_c.continuousOn.congr hwt_eq_loc,
    fun r hr ↦ by rw [hwt_eq_loc hr]; exact (hw_loc_prop r hr).1,
    fun t ht ↦ by
      rw [hwt_eq_loc ht, (hw_loc_prop t ht).2.1]; congr 1
      apply intervalIntegral.integral_congr; intro s hs; rw [uIcc_of_le ht.1] at hs
      exact (hsl_eq s ⟨hs.1, hs.2.trans ht.2⟩).symm,
    fun t ht ↦ by
      rcases eq_or_lt_of_le ht.1 with rfl | hgt <;> [simp [wt, hwa]; simp [wt, not_le.mpr hgt]],
    fun t ht ↦ by
      have hd : deriv w t = deriv w_loc t := Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact heq_Ioo hs)
      rw [hd]; exact ⟨by rw [(hw_loc_prop t ⟨ha.trans ht.1.le, ht.2.le⟩).2.2,
        hsl_eq t ⟨ha.trans ht.1.le, ht.2.le⟩], (hw_loc_ode t ht).1⟩⟩

private lemma exists_unit_volterra_delta {p lam : ℝ} (hp : 1 < p) {h : ℝ → ℝ}
    (hh_c : ContinuousOn h (Ici 0)) (hh_pos : ∀ t ∈ Ici (0 : ℝ), 0 < h t) :
    ∃ c₁ c₂ δ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ 0 < δ ∧
      (∀ r ∈ Icc 0 δ, c₁ ≤ h r ∧ h r ≤ c₂) ∧
      (halfLinearVolterraCMax p lam c₁ c₂ * δ) ^ (1 / (p - 1)) * δ ≤ 1 / 2 ∧
      halfLinearVolterraLipConst p lam lam c₁ c₂ * δ ^ (1 / (p - 1)) * δ ≤ 1 / 2 := by
  obtain ⟨x₁, hx₁, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩
    (hh_c.mono Icc_subset_Ici_self)
  obtain ⟨x₂, hx₂, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩
    (hh_c.mono Icc_subset_Ici_self)
  obtain ⟨δ, ⟨hδ_pos, hδ_le⟩, hself, hcon⟩ := exists_small_halfLinearVolterra_delta
    (p := p) (lam₁ := lam) (lam₂ := lam) (c₁ := h x₁) (c₂ := h x₂) hp zero_lt_one
  exact ⟨h x₁, h x₂, δ, hh_pos x₁ hx₁.1, hmin hx₂, hδ_pos,
    fun r hr ↦ ⟨hmin ⟨hr.1, hr.2.trans hδ_le⟩, hmax ⟨hr.1, hr.2.trans hδ_le⟩⟩, hself, hcon⟩

/-- **Global uniqueness for the singular weighted half-linear IVP on `[0, ∞)`.** -/
theorem eqOn_Ici_of_isSingularHalfLinearSol {p lam γ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hγ : 0 ≤ γ) {h h' w₁ w₂ : ℝ → ℝ} (hh_c : ContinuousOn h (Ici 0))
    (hh_pos : ∀ t ∈ Ici (0 : ℝ), 0 < h t) (hh_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h (h' t) t)
    (hh'_c : ContinuousOn h' (Ioi 0))
    (hw₁ : IsSingularHalfLinearSol p lam γ h w₁) (hw₂ : IsSingularHalfLinearSol p lam γ h w₂) :
    EqOn w₁ w₂ (Ici 0) := by
  obtain ⟨c₁, c₂, δ, hc₁, hc, hδ_pos, hhb, hself, hcon⟩ :=
    exists_unit_volterra_delta (lam := lam) hp hh_c hh_pos
  let T : ℝ → ℝ := fun t ↦ -(γ / t + h' t / h t)
  have hT_c := continuousOn_weight_T (γ := γ) (T := T) (hh_c.mono Ioi_subset_Ici_self)
    (fun t ht ↦ hh_pos t ht.le) hh'_c (fun _ _ ↦ rfl)
  obtain ⟨hw₁_c, hw₁_b, hw₁_eq, hw₁_m, _⟩ := sol_eq_volterra_on_Icc hp hlam le_rfl le_rfl hγ le_rfl
    hδ_pos hc₁ hc hh_c hhb (fun t ht ↦ hh_pos t ht.le) hh_deriv hh'_c (T := T) (fun _ _ ↦ rfl)
    hself hcon (Or.inl ⟨rfl, hw₁⟩)
  obtain ⟨hw₂_c, hw₂_b, hw₂_eq, hw₂_m, _⟩ := sol_eq_volterra_on_Icc hp hlam le_rfl le_rfl hγ le_rfl
    hδ_pos hc₁ hc hh_c hhb (fun t ht ↦ hh_pos t ht.le) hh_deriv hh'_c (T := T) (fun _ _ ↦ rfl)
    hself hcon (Or.inl ⟨rfl, hw₂⟩)
  have hwt_eq := eqOn_Icc_of_halfLinearVolterra_integral hp hlam le_rfl le_rfl hγ le_rfl hδ_pos
    le_rfl hc₁ hc (hh_c.mono Icc_subset_Ici_self) hhb hself hcon hw₁_c hw₁_b hw₁_eq hw₂_c hw₂_b
    hw₂_eq
  have hw_Ioo : ∀ s ∈ Ioo 0 δ, w₁ s = w₂ s := fun s hs ↦ by
    rw [hw₁_m s ⟨hs.1.le, hs.2.le⟩, hw₂_m s ⟨hs.1.le, hs.2.le⟩]
    exact hwt_eq ⟨hs.1.le, hs.2.le⟩
  have ht₁ : δ / 2 ∈ Ioo 0 δ := ⟨half_pos hδ_pos, by linarith⟩
  have hIoi : EqOn w₁ w₂ (Ioi 0) := eqOn_of_isHalfLinearSol hp hlam isOpen_Ioi ordConnected_Ioi hT_c
    (hw₁.isHalfLinearSol (fun t ht ↦ hh_pos t ht.le) hh_deriv fun _ _ ↦ rfl)
    (hw₂.isHalfLinearSol (fun t ht ↦ hh_pos t ht.le) hh_deriv fun _ _ ↦ rfl) ht₁.1
    (hw_Ioo (δ / 2) ht₁) (Filter.EventuallyEq.deriv_eq (by
      filter_upwards [isOpen_Ioo.mem_nhds ht₁] with s hs; exact hw_Ioo s hs))
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hpos
  · exact hw₁.2.1.trans hw₂.2.1.symm
  · exact hIoi hpos

/-- **Global existence and uniqueness for the singular weighted half-linear IVP on `[0, ∞)`.** -/
theorem existsUnique_isSingularHalfLinearSol {p lam γ : ℝ} (hp : 1 < p) (hlam : 0 < lam)
    (hγ : 0 ≤ γ) {h h' : ℝ → ℝ} (hh_c : ContinuousOn h (Ici 0))
    (hh_pos : ∀ t ∈ Ici (0 : ℝ), 0 < h t) (hh_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h (h' t) t)
    (hh'_c : ContinuousOn h' (Ioi 0)) :
    ∃ w : ℝ → ℝ, IsSingularHalfLinearSol p lam γ h w ∧
      ∀ w₂ : ℝ → ℝ, IsSingularHalfLinearSol p lam γ h w₂ → EqOn w₂ w (Ici 0) := by
  obtain ⟨c₁, c₂, δ, hc₁, hc, hδ_pos, hhb, hself, hcon⟩ :=
    exists_unit_volterra_delta (lam := lam) hp hh_c hh_pos
  obtain ⟨w_loc, hdw_loc_c, hw_loc_d, _, hw_loc_0, hw_loc_ode⟩ :=
    exists_halfLinearVolterra_localSol hp hlam le_rfl le_rfl hγ le_rfl hδ_pos hc₁ hc
      (hh_c.mono Icc_subset_Ici_self) hhb hself hcon
  let T : ℝ → ℝ := fun t ↦ -(γ / t + h' t / h t)
  have hT_c := continuousOn_weight_T (γ := γ) (T := T) (hh_c.mono Ioi_subset_Ici_self)
    (fun t ht ↦ hh_pos t ht.le) hh'_c (fun _ _ ↦ rfl)
  have hloc_hl : IsHalfLinearSol p lam T (Ioo 0 δ) w_loc :=
    (isHalfLinearSol_iff_divergence (I := Ioo 0 δ) (μ := fun t ↦ t ^ γ * h t)
      (μ' := fun t ↦ γ * t ^ (γ - 1) * h t + t ^ γ * h' t)
      (fun t ht ↦ mul_pos (rpow_pos_of_pos ht.1 γ) (hh_pos t ht.1.le))
      (fun t ht ↦ hasDerivAt_weight_Ioi hh_deriv ht.1)
      (fun t ht ↦ (weight_logDeriv_eq ht.1 (hh_pos t ht.1.le)).symm)).mpr
      fun t ht ↦ ⟨hw_loc_d t, (hw_loc_ode t ht).2⟩
  let t₁ : ℝ := δ / 2; have ht₁ : t₁ ∈ Ioo 0 δ := ⟨half_pos hδ_pos, by dsimp [t₁]; linarith⟩
  set α : ℝ := (lam / (p - 1)) ^ (1 / p)
  have hα : 0 < α := rpow_pos_of_pos (div_pos hlam (sub_pos.mpr hp)) _
  obtain ⟨e₁, he₁_p, _, φ₁, _, hsin₁, hcos₁⟩ :=
    exists_pPolar hp (fun h0 ↦ (hw_loc_ode t₁ ht₁).1.ne' (Prod.mk.inj h0).2 :
      (α * w_loc t₁, deriv w_loc t₁) ≠ (0, 0))
  obtain ⟨φ, hφ_init, hφ_sol, _⟩ := existsUnique_pPruferPhase_Ioi hp ht₁.1 hT_c φ₁
  let e : ℝ → ℝ := pPruferAmp p T φ t₁ e₁
  obtain ⟨hw_pos_hl, hw_pos_d⟩ := prufer_to_halfLinear hp hα (rpow_p_mul_sub_one hp hlam) isOpen_Ioi
    hφ_sol (isPPruferAmpSol_pPruferAmp hp isOpen_Ioi ordConnected_Ioi ht₁.1 he₁_p hT_c
      hφ_sol.isPPruferPhaseSolOn.continuousOn)
  set w_pos : ℝ → ℝ := fun s ↦ e s / α * sinP p (φ s)
  have heq_Ioo : EqOn w_loc w_pos (Ioo 0 δ) := eqOn_of_isHalfLinearSol hp hlam isOpen_Ioo
    ordConnected_Ioo (hT_c.mono fun _ ht ↦ ht.1) hloc_hl (hw_pos_hl.mono fun _ ht ↦ ht.1) ht₁
    (by dsimp [w_pos, e]; rw [pPruferAmp_self, hφ_init, ← mul_div_right_comm, ← hsin₁,
          mul_div_cancel_left₀ _ hα.ne'])
    (by rw [hw_pos_d t₁ ht₁.1]; rw [pPruferAmp_self, hφ_init, ← hcos₁])
  let w : ℝ → ℝ := fun t ↦ if t ≤ 0 then -1 else w_pos t
  have hw_eq_loc : ∀ t ∈ Ico 0 δ, w t = w_loc t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · simp only [w, le_refl, ↓reduceIte, (hw_loc_0 0 ⟨le_rfl, le_rfl⟩ hδ_pos.le).1]
    · simp only [w, not_le.mpr hpos, ↓reduceIte]; exact (heq_Ioo ⟨hpos, ht.2⟩).symm
  have hw_hl : IsHalfLinearSol p lam T (Ioi 0) w := isHalfLinearSol_iff.mpr fun t ht ↦ by
    have hev : w =ᶠ[𝓝 t] w_pos := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs; simp [w, not_le.mpr hs]
    have hdw : deriv w =ᶠ[𝓝 t] deriv w_pos := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr; simp [w, not_le.mpr hr])
    have hpt := (isHalfLinearSol_iff.mp hw_pos_hl) t ht
    refine ⟨by rw [hdw.eq_of_nhds]; exact hpt.1.congr_of_eventuallyEq hev,
      (hpt.2.congr_of_eventuallyEq (by filter_upwards [hdw] with s hs; rw [hs])).congr_deriv
        (by rw [hdw.eq_of_nhds, hev.eq_of_nhds])⟩
  have hD0 : deriv w_loc 0 = 0 := (hw_loc_0 0 ⟨le_rfl, le_rfl⟩ hδ_pos.le).2
  have hw_sing : IsSingularHalfLinearSol p lam γ h w := by
    rw [isSingularHalfLinearSol_iff_isHalfLinearSol (fun t ht ↦ hh_pos t ht.le) hh_deriv
      fun _ _ ↦ rfl]
    refine ⟨fun t ht ↦ ?_, by simp [w], ?_, ?_, hw_hl⟩
    · rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hpos
      · exact ((hw_loc_d 0).continuousAt.continuousWithinAt).congr_of_eventuallyEq
          (by filter_upwards [inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hδ_pos)] with s hs
              exact hw_eq_loc s ⟨hs.1, hs.2⟩) (hw_eq_loc 0 ⟨le_rfl, hδ_pos⟩)
      · exact ((isHalfLinearSol_iff.mp hw_hl) t hpos).1.continuousAt.continuousWithinAt
    · exact (by simpa only [hD0] using (hw_loc_d 0).hasDerivWithinAt :
        HasDerivWithinAt w_loc 0 (Ici 0) 0).congr_of_eventuallyEq
          (by filter_upwards [inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hδ_pos)] with s hs
              exact hw_eq_loc s ⟨hs.1, hs.2⟩) (hw_eq_loc 0 ⟨le_rfl, hδ_pos⟩)
    · refine (by simpa only [hD0] using (hdw_loc_c.tendsto 0).mono_left nhdsWithin_le_nhds :
        Tendsto (deriv w_loc) (𝓝[>] 0) (𝓝 0)).congr' ?_
      filter_upwards [inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hδ_pos)] with s hs
      exact (Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
        exact hw_eq_loc r ⟨hr.1.le, hr.2⟩)).symm
  exact ⟨w, hw_sing, fun w₂ hw₂ ↦
    eqOn_Ici_of_isSingularHalfLinearSol hp hlam hγ hh_c hh_pos hh_deriv hh'_c hw₂ hw_sing⟩

end WellPosedness

/-! ### Section 3: Canonical $p$-Prüfer Phase Lifting at the Singular Endpoint -/

section PruferLifting

/-- If `γ ≥ 0`, `h` is positive continuous on `[0, ∞)`, and `h'` is continuous at `0⁺` on `[0, ∞)`,
then `T(t) = -(γ / t + h'(t) / h(t))` is bounded above near `0⁺`. -/
theorem exists_eventually_le_weight_T {γ : ℝ} (hγ : 0 ≤ γ) {T h h' : ℝ → ℝ}
    (hh_c : ContinuousOn h (Ici 0)) (hh_pos : ∀ t ∈ Ici (0 : ℝ), 0 < h t)
    (hh'_c : ContinuousOn h' (Ici 0)) (hT : ∀ t ∈ Ioi (0 : ℝ), T t = -(γ / t + h' t / h t)) :
    ∃ M : ℝ, ∀ᶠ s in 𝓝[>] 0, T s ≤ M := by
  have hlim : Tendsto (fun s ↦ -(h' s / h s)) (𝓝[>] 0) (𝓝 (-(h' 0 / h 0))) :=
    (((hh'_c.continuousWithinAt le_rfl).div (hh_c.continuousWithinAt le_rfl)
      (hh_pos 0 le_rfl).ne').neg).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  refine ⟨-(h' 0 / h 0) + 1, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    hlim.eventually (Iic_mem_nhds (by linarith : -(h' 0 / h 0) < -(h' 0 / h 0) + 1))] with s hs hle
  rw [hT s hs]; linarith [div_nonneg hγ (mem_Ioi.mp hs).le]

/-- **Singular-endpoint uniqueness for $p$-Prüfer phase solutions on `(0, ∞)`:**
if `T` is continuous on `(0, ∞)` and bounded above near `0⁺`, then at most one $p$-Prüfer phase
solution on `(0, ∞)` approaches `-(piP p / 2)` as `t → 0⁺`. -/
theorem eqOn_pPruferPhase_Ioi_of_tendsto_neg_piP_div_two {p α : ℝ} (hp : 1 < p) {T φ₁ φ₂ : ℝ → ℝ}
    (hT_c : ContinuousOn T (Ioi 0)) (hT_bdd : ∃ M : ℝ, ∀ᶠ s in 𝓝[>] 0, T s ≤ M)
    (hφ₁ : IsPPruferPhaseSol p α T (Ioi 0) φ₁) (hφ₂ : IsPPruferPhaseSol p α T (Ioi 0) φ₂)
    (hlim₁ : Tendsto φ₁ (𝓝[>] 0) (𝓝 (-(piP p / 2))))
    (hlim₂ : Tendsto φ₂ (𝓝[>] 0) (𝓝 (-(piP p / 2)))) : EqOn φ₁ φ₂ (Ioi 0) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp; have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨M₀, hM₀⟩ := hT_bdd; let M : ℝ := max M₀ 0; have hM_nn : 0 ≤ M := le_max_right _ _
  have hTM : ∀ᶠ s in 𝓝[>] 0, T s ≤ M := hM₀.mono fun _ hs ↦ hs.trans (le_max_left _ _)
  let x₀ : ℝ := -(piP p / 2)
  let g : ℝ → ℝ := fun x ↦ signedPower p (cosP p x) * sinP p x
  let g' : ℝ → ℝ := fun x ↦ 1 - p * |sinP p x| ^ p
  have hg'_c : Continuous g' := continuous_const.sub
    (continuous_const.mul ((continuous_sinP hp).abs.rpow_const fun _ ↦ Or.inr hp0.le))
  have hg'_x₀ : g' x₀ < 0 := by
    simp only [g', x₀, sinP_neg_piP_div_two hp, abs_neg, abs_one, one_rpow, mul_one]; linarith
  obtain ⟨η, hη, hη_neg⟩ := Metric.eventually_nhds_iff.mp (hg'_c.continuousAt.eventually
    (Iio_mem_nhds hg'_x₀))
  have hg_anti : AntitoneOn g (Icc (x₀ - η / 2) (x₀ + η / 2)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (continuous_signedPower_cosP_mul_sinP hp).continuousOn
      (fun x _ ↦ (hasDerivAt_signedPower_cosP_mul_sinP hp x).hasDerivWithinAt)
      (fun x hx ↦ (hη_neg (y := x) (by
        rw [interior_Icc] at hx; rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).le)
  have hIcc_nhds : Icc (x₀ - η / 2) (x₀ + η / 2) ∈ 𝓝 (-(piP p / 2)) :=
    Icc_mem_nhds (by dsimp [x₀]; linarith) (by dsimp [x₀]; linarith)
  have hev := (hlim₁.eventually hIcc_nhds).and ((hlim₂.eventually hIcc_nhds).and hTM)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := hev
  let K : ℝ := M / (p - 1) * max 1 (p - 1)
  let ψ : ℝ → ℝ := fun s ↦ exp (-2 * K * s) * (φ₁ s - φ₂ s) ^ 2
  have hψ_d : ∀ s ∈ Ioo 0 δ₀, HasDerivAt ψ (exp (-2 * K * s) * (2 * (φ₁ s - φ₂ s) *
      (pruferRhs p α T s (φ₁ s) - pruferRhs p α T s (φ₂ s)) - 2 * K * (φ₁ s - φ₂ s) ^ 2)) s := by
    intro s hs
    have h1 : HasDerivAt (fun r ↦ exp (-2 * K * r)) (-2 * K * exp (-2 * K * s)) s :=
      (((hasDerivAt_id' s).const_mul (-2 * K)).exp).congr_deriv (by ring)
    have hsub := (isPPruferPhaseSol_iff.mp hφ₁ s hs.1).sub (isPPruferPhaseSol_iff.mp hφ₂ s hs.1)
    have h2 : HasDerivAt (fun r ↦ (φ₁ r - φ₂ r) ^ 2)
        (2 * (φ₁ s - φ₂ s) * (pruferRhs p α T s (φ₁ s) - pruferRhs p α T s (φ₂ s))) s :=
      ((hsub.mul hsub).congr_deriv (by simp only [Pi.sub_apply]; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by simp only [Pi.mul_apply, Pi.sub_apply, sq])
    exact (h1.mul h2).congr_deriv (by ring)
  have hψ_nonpos : ∀ s ∈ Ioo 0 δ₀, exp (-2 * K * s) * (2 * (φ₁ s - φ₂ s) *
      (pruferRhs p α T s (φ₁ s) - pruferRhs p α T s (φ₂ s)) - 2 * K * (φ₁ s - φ₂ s) ^ 2) ≤ 0 := by
    intro s hs
    obtain ⟨h1m, h2m, hTs⟩ := hδ₀_prop
      (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2) hs.1
    refine mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ?_
    have hrhs_split : pruferRhs p α T s (φ₁ s) - pruferRhs p α T s (φ₂ s) =
        (-(T s - M) / (p - 1)) * (g (φ₁ s) - g (φ₂ s)) +
        (-M / (p - 1)) * (g (φ₁ s) - g (φ₂ s)) := by
      simp only [pruferRhs_def, g]; field_simp [hp1.ne']; ring
    have hterm1 : (φ₁ s - φ₂ s) * ((-(T s - M) / (p - 1)) * (g (φ₁ s) - g (φ₂ s))) ≤ 0 := by
      rw [show (φ₁ s - φ₂ s) * ((-(T s - M) / (p - 1)) * (g (φ₁ s) - g (φ₂ s))) =
          (-(T s - M) / (p - 1)) * ((φ₁ s - φ₂ s) * (g (φ₁ s) - g (φ₂ s))) by ring]
      refine mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) hp1.le) ?_
      rcases le_total (φ₁ s) (φ₂ s) with hle | hle
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle)
          (sub_nonneg.mpr (hg_anti h1m h2m hle))
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle)
          (sub_nonpos.mpr (hg_anti h2m h1m hle))
    have hlip := (lipschitzWith_signedPower_cosP_mul_sinP hp).dist_le_mul (φ₁ s) (φ₂ s)
    rw [Real.dist_eq, Real.dist_eq,
      Real.coe_toNNReal _ (le_trans zero_le_one (le_max_left _ _))] at hlip
    have hterm2 : (φ₁ s - φ₂ s) * ((-M / (p - 1)) * (g (φ₁ s) - g (φ₂ s))) ≤
        K * (φ₁ s - φ₂ s) ^ 2 :=
      calc _ ≤ |(φ₁ s - φ₂ s) * ((-M / (p - 1)) * (g (φ₁ s) - g (φ₂ s)))| := le_abs_self _
        _ = |φ₁ s - φ₂ s| * (M / (p - 1) * |g (φ₁ s) - g (φ₂ s)|) := by
              rw [abs_mul, abs_mul, abs_div, abs_neg, abs_of_nonneg hM_nn, abs_of_pos hp1]
        _ ≤ |φ₁ s - φ₂ s| * (M / (p - 1) * (max 1 (p - 1) * |φ₁ s - φ₂ s|)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlip (div_nonneg hM_nn hp1.le))
                (abs_nonneg _)
        _ = K * (φ₁ s - φ₂ s) ^ 2 := by dsimp [K]; rw [← sq_abs]; ring
    rw [hrhs_split]; linarith
  have hψ_anti : AntitoneOn ψ (Ioo 0 δ₀) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo _ _)
    (fun s hs ↦ (hψ_d s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hψ_d s (interior_subset hs)).hasDerivWithinAt)
    (fun s hs ↦ hψ_nonpos s (interior_subset hs))
  have hψ_lim : Tendsto ψ (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ ↦ exp (-2 * K * s)) :=
      continuous_exp.comp (continuous_const.mul continuous_id)
    have h1 : Tendsto (fun s : ℝ ↦ exp (-2 * K * s)) (𝓝[>] 0) (𝓝 1) := by
      simpa only [mul_zero, exp_zero] using
        (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [sub_self, zero_pow two_ne_zero, mul_zero] using h1.mul ((hlim₁.sub hlim₂).pow 2)
  let t₁ : ℝ := δ₀ / 2; have ht₁ : t₁ ∈ Ioo 0 δ₀ := ⟨half_pos hδ₀, by dsimp [t₁]; linarith⟩
  have hψ_le : ψ t₁ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hψ_lim (by
    filter_upwards [inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds ht₁.1)] with s hs
    exact hψ_anti ⟨hs.1, hs.2.trans ht₁.2⟩ ht₁ hs.2.le)
  have hsq0 : (φ₁ t₁ - φ₂ t₁) ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hψ_le (exp_pos _)) (sq_nonneg _)
  exact eqOn_of_isPPruferPhaseSolOn hp ordConnected_Ioi hT_c hφ₁.isPPruferPhaseSolOn
    hφ₂.isPPruferPhaseSolOn ht₁.1 (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0))

private lemma pPolar_arcsinP_of_pos_deriv {p α w_val dw_val : ℝ} (hp : 1 < p) (hα : 0 < α)
    (hdw : 0 < dw_val) :
    let e_val := (|α * w_val| ^ p + |dw_val| ^ p) ^ (1 / p)
    let φ_val := arcsinP p (α * w_val / e_val)
    0 < e_val ∧ |α * w_val / e_val| < 1 ∧ φ_val ∈ Ioo (-(piP p / 2)) (piP p / 2) ∧
      α * w_val = e_val * sinP p φ_val ∧ dw_val = e_val * cosP p φ_val := by
  intro e_val φ_val
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpow_nn : 0 ≤ |α * w_val| ^ p + |dw_val| ^ p :=
    add_nonneg (rpow_nonneg (abs_nonneg _) _) (rpow_nonneg (abs_nonneg _) _)
  have he_p : 0 < e_val := rpow_pos_of_pos (add_pos_of_nonneg_of_pos
    (rpow_nonneg (abs_nonneg _) p) (rpow_pos_of_pos (abs_pos.mpr hdw.ne') p)) _
  have hpow : e_val ^ p = |α * w_val| ^ p + |dw_val| ^ p := by
    dsimp [e_val]; rw [← rpow_mul hpow_nn, one_div_mul_cancel hp0.ne', rpow_one]
  have hu_lt : |α * w_val / e_val| < 1 := by
    have hab : |α * w_val / e_val| ^ p < 1 := by
      rw [abs_div, abs_of_pos he_p, div_rpow (abs_nonneg _) he_p.le,
        div_lt_one (rpow_pos_of_pos he_p p), hpow]
      linarith [rpow_pos_of_pos (abs_pos.mpr hdw.ne') p]
    by_contra hge; push Not at hge; linarith [rpow_le_rpow zero_le_one hge hp0.le, one_rpow p]
  have hφ_m : φ_val ∈ Ioo (-(piP p / 2)) (piP p / 2) :=
    ⟨by rw [← arcsinP_neg_one hp]; exact strictMonoOn_arcsinP hp (by norm_num)
          (abs_le.mp hu_lt.le) (abs_lt.mp hu_lt).1,
     by rw [← arcsinP_one hp]; exact strictMonoOn_arcsinP hp (abs_le.mp hu_lt.le)
          (by norm_num) (abs_lt.mp hu_lt).2⟩
  have hsin : α * w_val = e_val * sinP p φ_val := by
    dsimp [φ_val]; rw [sinP_arcsinP hp (abs_le.mp hu_lt.le)]; field_simp [he_p.ne']
  have hcos : dw_val = e_val * cosP p φ_val := by
    have hc_p : 0 < cosP p φ_val := cosP_pos_of_mem_Ioo hp hφ_m
    have hpyth := abs_sinP_rpow_add_abs_cosP_rpow hp φ_val
    have hcp : (e_val * cosP p φ_val) ^ p = dw_val ^ p := by
      rw [mul_rpow he_p.le hc_p.le, ← abs_of_pos hc_p,
        show |cosP p φ_val| ^ p = 1 - |sinP p φ_val| ^ p by linarith, mul_sub, mul_one,
        ← mul_rpow he_p.le (abs_nonneg _), ← abs_of_pos he_p, ← abs_mul, abs_of_pos he_p,
        ← hsin, hpow, abs_of_pos hdw]; ring
    simpa only [← rpow_mul (mul_pos he_p hc_p).le, ← rpow_mul hdw.le,
      mul_one_div_cancel hp0.ne', rpow_one] using (congrArg (· ^ (1 / p)) hcp).symm
  exact ⟨he_p, hu_lt, hφ_m, hsin, hcos⟩

private lemma pPruferPhase_mem_Ioo_of_cosP_pos {p a b t₁ : ℝ} (hp : 1 < p) {φ : ℝ → ℝ}
    (hφ_c : ContinuousOn φ (Ioo a b)) (ht₁ : t₁ ∈ Ioo a b)
    (hφ₁ : φ t₁ ∈ Ioo (-(piP p / 2)) (piP p / 2)) (hcos : ∀ s ∈ Ioo a b, 0 < cosP p (φ s)) :
    ∀ t ∈ Ioo a b, φ t ∈ Ioo (-(piP p / 2)) (piP p / 2) := fun t ht ↦ by
  have hsub : Icc (min t t₁) (max t t₁) ⊆ Ioo a b := fun s hs ↦
    ⟨(lt_min ht.1 ht₁.1).trans_le hs.1, hs.2.trans_lt (max_lt ht.2 ht₁.2)⟩
  have hcon := (isConnected_Icc (min_le_max (a := t) (b := t₁))).image φ (hφ_c.mono hsub)
  constructor
  · by_contra hle; push Not at hle
    obtain ⟨s, hs, hφs⟩ := hcon.Icc_subset ⟨t, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩
      ⟨t₁, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩ ⟨hle, hφ₁.1.le⟩
    have := hcos s (hsub hs); rw [hφs, cosP_neg_piP_div_two hp] at this; exact lt_irrefl 0 this
  · by_contra hge; push Not at hge
    obtain ⟨s, hs, hφs⟩ := hcon.Icc_subset ⟨t₁, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩
      ⟨t, ⟨min_le_left _ _, le_max_left _ _⟩, rfl⟩ ⟨hφ₁.2.le, hge⟩
    have := hcos s (hsub hs); rw [hφs, cosP_piP_div_two hp] at this; exact lt_irrefl 0 this

private lemma mem_Ioo_of_near_neg_piP_div_two_of_cosP_pos {p x : ℝ} (hp : 1 < p)
    (hnear : |x - -(piP p / 2)| < piP p) (hcos : 0 < cosP p x) :
    x ∈ Ioo (-(piP p / 2)) (piP p / 2) := by
  have hlt := abs_lt.mp hnear
  refine ⟨?_, by linarith⟩
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with rfl | hgt
  · rw [cosP_neg_piP_div_two hp] at hcos; exact lt_irrefl 0 hcos
  · have hpos := cosP_pos_of_mem_Ioo hp (x := x + piP p) ⟨by linarith, by linarith⟩
    rw [cosP_add_piP hp] at hpos; linarith

/-- **Canonical $p$-Prüfer phase lifting for any singular weighted half-linear solution:**
yields the unique phase `φ` on `(0, ∞)` representing `(w, w')` with `φ(t) → -(piP p / 2)` and
amplitude `e(t) → α` as `t → 0⁺`. -/
theorem exists_pPruferPhase_of_isSingularHalfLinearSol {p α lam γ : ℝ} (hp : 1 < p) (hα : 0 < α)
    (hlam : (p - 1) * α ^ p = lam) (hγ : 0 ≤ γ) {T h h' w : ℝ → ℝ}
    (hh_c : ContinuousOn h (Ici 0)) (hh_pos : ∀ t ∈ Ici (0 : ℝ), 0 < h t)
    (hh_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h (h' t) t) (hh'_c : ContinuousOn h' (Ioi 0))
    (hT : ∀ t ∈ Ioi (0 : ℝ), T t = -(γ / t + h' t / h t))
    (hw : IsSingularHalfLinearSol p lam γ h w) :
    let e : ℝ → ℝ := fun t ↦ (|α * w t| ^ p + |deriv w t| ^ p) ^ (1 / p)
    ∃ φ : ℝ → ℝ, IsPPruferPhaseSol p α T (Ioi 0) φ ∧ IsPPruferAmpSol p T (Ioi 0) φ e ∧
      Tendsto φ (𝓝[>] 0) (𝓝 (-(piP p / 2))) ∧ Tendsto e (𝓝[>] 0) (𝓝 α) ∧
      (∀ t ∈ Ioi (0 : ℝ), w t = e t / α * sinP p (φ t) ∧ deriv w t = e t * cosP p (φ t)) ∧
      ∀ ψ : ℝ → ℝ, IsPPruferPhaseSol p α T (Ioi 0) ψ →
        (∀ t ∈ Ioi (0 : ℝ), w t = e t / α * sinP p (ψ t) ∧ deriv w t = e t * cosP p (ψ t)) →
        Tendsto ψ (𝓝[>] 0) (𝓝 (-(piP p / 2))) → EqOn ψ φ (Ioi 0) := by
  intro e
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hlam_pos : 0 < lam := by rw [← hlam]; exact mul_pos (sub_pos.mpr hp) (rpow_pos_of_pos hα p)
  have hT_c := continuousOn_weight_T (hh_c.mono Ioi_subset_Ici_self)
    (fun t ht ↦ hh_pos t ht.le) hh'_c hT
  have hw_hl := hw.isHalfLinearSol (fun t ht ↦ hh_pos t ht.le) hh_deriv hT
  have hw_lim : Tendsto w (𝓝[>] 0) (𝓝 (-1)) := by
    simpa only [hw.2.1] using (hw.1.continuousWithinAt le_rfl).mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have he_lim : Tendsto e (𝓝[>] 0) (𝓝 α) := by
    have hca : Continuous (fun y : ℝ ↦ |y| ^ p) := continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le
    have ha : Tendsto (fun t ↦ |α * w t| ^ p) (𝓝[>] 0) (𝓝 (α ^ p)) := by
      simpa only [Function.comp_def, mul_neg_one, abs_neg, abs_of_pos hα] using
        (hca.tendsto (α * (-1))).comp (hw_lim.const_mul α)
    have hb : Tendsto (fun t ↦ |deriv w t| ^ p) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, abs_zero, Real.zero_rpow hp0.ne'] using
        (hca.tendsto 0).comp hw.2.2.2.1
    have h1 : Tendsto (fun t ↦ |α * w t| ^ p + |deriv w t| ^ p) (𝓝[>] 0) (𝓝 (α ^ p)) := by
      simpa only [add_zero] using ha.add hb
    have hcr : Continuous (fun y : ℝ ↦ y ^ (1 / p)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (one_div_pos.mpr hp0).le
    simpa only [Function.comp_def, ← rpow_mul hα.le, mul_one_div_cancel hp0.ne', rpow_one] using
      (hcr.tendsto (α ^ p)).comp h1
  have hev_pos := hw.deriv_pos_eventually hp hlam_pos hγ hh_c hh_pos
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos
  obtain ⟨δ, hδ, hδ_pos⟩ := hev_pos
  let t₁ : ℝ := δ / 2; have ht₁ : t₁ ∈ Ioo 0 δ := ⟨half_pos hδ, by dsimp [t₁]; linarith⟩
  have hdw_pos : ∀ t ∈ Ioo 0 δ, 0 < deriv w t := fun t ht ↦
    hδ_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2) ht.1
  obtain ⟨_, _, hφ₁_m, hsin_t₁, hcos_t₁⟩ := pPolar_arcsinP_of_pos_deriv hp hα (hdw_pos t₁ ht₁)
  obtain ⟨φ, hφ_t₁, hφ_sol, _⟩ := existsUnique_pPruferPhase_Ioi hp ht₁.1 hT_c
    (arcsinP p (α * w t₁ / e t₁))
  obtain ⟨he_amp, _, hrep⟩ := halfLinear_to_prufer hp hα hlam isOpen_Ioi ordConnected_Ioi hT_c
    hw_hl hφ_sol ht₁.1 (fun h0 ↦ (hdw_pos t₁ ht₁).ne' (Prod.mk.inj h0).2)
    (by rwa [hφ_t₁]) (by rwa [hφ_t₁])
  have he_p : ∀ t ∈ Ioo 0 δ, 0 < e t := fun t ht ↦
    (pPolar_arcsinP_of_pos_deriv hp hα (hdw_pos t ht)).1
  have hφ_Ioo : ∀ t ∈ Ioo 0 δ, φ t ∈ Ioo (-(piP p / 2)) (piP p / 2) :=
    pPruferPhase_mem_Ioo_of_cosP_pos hp
      (hφ_sol.isPPruferPhaseSolOn.continuousOn.mono Ioo_subset_Ioi_self) ht₁
      (by rwa [hφ_t₁]) fun s hs ↦ by
        have hds := hdw_pos s hs; rw [(hrep s hs.1).2] at hds
        exact pos_of_mul_pos_right hds (he_p s hs).le
  have hφ_lim : Tendsto φ (𝓝[>] 0) (𝓝 (-(piP p / 2))) := by
    have hu_lim : Tendsto (fun t ↦ α * w t / e t) (𝓝[>] 0) (𝓝 (-1)) := by
      have h1 : Tendsto (fun t ↦ α * w t / e t) (𝓝[>] 0) (𝓝 (α * (-1) / α)) :=
        (hw_lim.const_mul α).div he_lim hα.ne'
      simpa only [mul_neg_one, neg_div, div_self hα.ne'] using h1
    have harc : Tendsto (fun t ↦ arcsinP p (α * w t / e t)) (𝓝[>] 0) (𝓝 (-(piP p / 2))) := by
      rw [← arcsinP_neg_one hp]
      exact ((continuousOn_arcsinP hp).continuousWithinAt
        (by norm_num : (-1 : ℝ) ∈ Icc (-1) 1)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim (by
          filter_upwards [inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hδ)] with s hs
          exact abs_le.mp (pPolar_arcsinP_of_pos_deriv hp hα (hdw_pos s hs)).2.1.le))
    refine harc.congr' ?_
    filter_upwards [inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hδ)] with s hs
    have hsu : sinP p (φ s) = α * w s / e s := by
      have h1 : w s = e s / α * sinP p (φ s) := (hrep s hs.1).1
      field_simp [hα.ne', (he_p s hs).ne'] at h1 ⊢; linarith
    rw [← hsu, arcsinP_sinP hp (Ioo_subset_Icc_self (hφ_Ioo s hs))]
  refine ⟨φ, hφ_sol, he_amp, hφ_lim, he_lim, hrep, fun ψ hψ_sol hψ_rep hψ_lim ↦ ?_⟩
  have hdiff_lim : Tendsto (fun t ↦ ψ t - φ t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self] using hψ_lim.sub hφ_lim
  have hev_s : ∀ᶠ t in 𝓝[>] 0, |ψ t - φ t| < piP p := hdiff_lim.eventually
    (Metric.eventually_nhds_iff.mpr ⟨piP p, piP_pos hp, fun {y} hy ↦ by
      simpa only [Real.dist_eq, sub_zero] using hy⟩)
  obtain ⟨s, hs0, hs_lt⟩ := (hev_s.and (inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hδ))).exists
  have hsin_eq : sinP p (ψ s) = sinP p (φ s) := mul_left_cancel₀
    (div_pos (he_p s hs_lt) hα).ne' ((hψ_rep s hs_lt.1).1.symm.trans (hrep s hs_lt.1).1)
  have hcos_eq : cosP p (ψ s) = cosP p (φ s) := mul_left_cancel₀ (he_p s hs_lt).ne'
    ((hψ_rep s hs_lt.1).2.symm.trans (hrep s hs_lt.1).2)
  have hψ_in : ψ s ∈ Icc (-(piP p / 2)) (piP p / 2) := by
    have hφs := hφ_Ioo s hs_lt
    have hcs_p : 0 < cosP p (ψ s) := by rw [hcos_eq]; exact cosP_pos_of_mem_Ioo hp hφs
    by_contra hnot; simp only [mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with hlt | hgt
    · have h4 := cosP_pos_of_mem_Ioo hp (x := ψ s + piP p)
        ⟨by linarith [(abs_lt.mp hs0).1, hφs.1], by linarith⟩
      rw [cosP_add_piP hp] at h4; linarith
    · have h4 := cosP_pos_of_mem_Ioo hp (x := piP p - ψ s)
        ⟨by linarith [(abs_lt.mp hs0).2, hφs.2], by linarith⟩
      rw [cosP_piP_sub hp] at h4; linarith
  exact eqOn_of_isPPruferPhaseSolOn hp ordConnected_Ioi hT_c hψ_sol.isPPruferPhaseSolOn
    hφ_sol.isPPruferPhaseSolOn hs_lt.1 (by
      rw [← arcsinP_sinP hp hψ_in, hsin_eq, arcsinP_sinP hp (Ioo_subset_Icc_self (hφ_Ioo s hs_lt))])

end PruferLifting

/-! ### Section 4: Uniform Continuous Parameter Dependence -/

section ContinuousDependence

private lemma tendstoUniformlyOn_weight_T_Icc {ι : Type*} {l : Filter ι} {γ c' d : ℝ}
    (hc' : 0 < c') (hc'd : c' ≤ d) {T h h' : ℝ → ℝ} (hh_c : ContinuousOn h (Icc c' d))
    (hh_pos : ∀ t ∈ Icc c' d, 0 < h t) (hh'_c : ContinuousOn h' (Icc c' d))
    (hT : ∀ t ∈ Icc c' d, T t = -(γ / t + h' t / h t))
    {γm : ι → ℝ} {Tm hm h'm : ι → ℝ → ℝ} (hγm : Tendsto γm l (𝓝 γ))
    (hhm_u : TendstoUniformlyOn hm h l (Icc c' d))
    (hh'm_u : TendstoUniformlyOn h'm h' l (Icc c' d))
    (hTm : ∀ᶠ m in l, ∀ t ∈ Icc c' d, Tm m t = -(γm m / t + h'm m t / hm m t)) :
    TendstoUniformlyOn Tm T l (Icc c' d) := by
  obtain ⟨x₁, hx₁, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨c', le_rfl, hc'd⟩ hh_c
  have hc₁ : 0 < h x₁ := hh_pos x₁ hx₁
  obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn hh'_c
  set M := max M' 0 + 1; have hM : 0 < M := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at hhm_u hh'm_u ⊢; intro ε hε
  filter_upwards [hTm, (Metric.tendsto_nhds.mp hγm) (ε * c' / 2) (by positivity),
    hhm_u (min (h x₁ / 2) (ε * (h x₁) ^ 2 / (8 * M))) (lt_min (half_pos hc₁) (by positivity)),
    hh'm_u (ε * h x₁ / 8) (by positivity)] with m hTm_m hγ_b hh_b hh'_b t ht
  rw [Real.dist_eq, hT t ht, hTm_m t ht]
  have ht_p : 0 < t := hc'.trans_le ht.1
  have hht : h x₁ ≤ h t := hmin ht; have hht_p : 0 < h t := hc₁.trans_le hht
  have hhd : |h t - hm m t| < min (h x₁ / 2) (ε * (h x₁) ^ 2 / (8 * M)) := by
    simpa only [Real.dist_eq] using hh_b t ht
  have hhmt : h x₁ / 2 < hm m t := by linarith [(abs_lt.mp (hhd.trans_le (min_le_left _ _))).2]
  have hhmt_p : 0 < hm m t := (half_pos hc₁).trans hhmt
  have h1 : |γ / t - γm m / t| < ε / 2 := by
    rw [← sub_div, abs_div, abs_of_pos ht_p, div_lt_iff₀ ht_p, abs_sub_comm]
    have hγ' : |γm m - γ| < ε * c' / 2 := by simpa only [Real.dist_eq] using hγ_b
    exact hγ'.trans_le (by nlinarith [ht.1])
  have h2 : |h' t / h t - h'm m t / hm m t| < ε / 2 := by
    have hsplit : h' t / h t - h'm m t / hm m t =
        (h' t - h'm m t) / hm m t + h' t * (hm m t - h t) / (h t * hm m t) := by
      field_simp [hht_p.ne', hhmt_p.ne']; ring
    rw [hsplit]
    have ha : |(h' t - h'm m t) / hm m t| < ε / 4 := by
      rw [abs_div, abs_of_pos hhmt_p, div_lt_iff₀ hhmt_p]
      have hh'd : |h' t - h'm m t| < ε * h x₁ / 8 := by simpa only [Real.dist_eq] using hh'_b t ht
      exact hh'd.trans (by nlinarith)
    have hb : |h' t * (hm m t - h t) / (h t * hm m t)| < ε / 4 := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hht_p hhmt_p), abs_sub_comm,
        div_lt_iff₀ (mul_pos hht_p hhmt_p)]
      have hh'_le : |h' t| ≤ M :=
        (by simpa [Real.norm_eq_abs] using hM' t ht : |h' t| ≤ M').trans
          (by dsimp [M]; linarith [le_max_left M' 0])
      have hden : (h x₁) ^ 2 / 2 ≤ h t * hm m t := by nlinarith
      calc |h' t| * |h t - hm m t| ≤ M * |h t - hm m t| :=
            mul_le_mul_of_nonneg_right hh'_le (abs_nonneg _)
        _ < M * (ε * (h x₁) ^ 2 / (8 * M)) :=
            mul_lt_mul_of_pos_left (hhd.trans_le (min_le_right _ _)) hM
        _ = ε / 4 * ((h x₁) ^ 2 / 2) := by field_simp [hM.ne']; ring
        _ ≤ ε / 4 * (h t * hm m t) := mul_le_mul_of_nonneg_left hden (by positivity)
    linarith [abs_add_le ((h' t - h'm m t) / hm m t) (h' t * (hm m t - h t) / (h t * hm m t))]
  rw [abs_sub_comm (γ / t)] at h1; rw [abs_sub_comm (h' t / h t)] at h2
  rw [show -(γ / t + h' t / h t) - -(γm m / t + h'm m t / hm m t) =
      (γm m / t - γ / t) + (h'm m t / hm m t - h' t / h t) by ring]
  linarith [abs_add_le (γm m / t - γ / t) (h'm m t / hm m t - h' t / h t)]

private lemma tendsto_singular_init_at_half_delta {ι : Type*} {l : Filter ι} {p lam γ c d : ℝ}
    (hp : 1 < p) (hlam : 0 < lam) (hγ : 0 ≤ γ) (hc : 0 < c) (hcd : c ≤ d)
    {T h h' w : ℝ → ℝ} (hh_c : ContinuousOn h (Ici 0)) (hh_pos : ∀ t ∈ Ici (0 : ℝ), 0 < h t)
    (hh_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h (h' t) t) (hh'_c : ContinuousOn h' (Ioi 0))
    (hT : ∀ t ∈ Ioi (0 : ℝ), T t = -(γ / t + h' t / h t))
    (hw : IsSingularHalfLinearSol p lam γ h w)
    {am lamm γm : ι → ℝ} {Tm hm h'm wm : ι → ℝ → ℝ}
    (ham_nn : ∀ᶠ m in l, 0 ≤ am m) (ham : Tendsto am l (𝓝 0))
    (hlamm : Tendsto lamm l (𝓝 lam)) (hγm_nn : ∀ᶠ m in l, 0 ≤ γm m) (hγm : Tendsto γm l (𝓝 γ))
    (hhm_c : ∀ᶠ m in l, ContinuousOn (hm m) (Ici 0))
    (hhm_pos : ∀ᶠ m in l, ∀ t ∈ Ici (0 : ℝ), 0 < hm m t)
    (hhm_deriv : ∀ᶠ m in l, ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (hm m) (h'm m t) t)
    (hh'm_c : ∀ᶠ m in l, ContinuousOn (h'm m) (Ioi 0))
    (hTm : ∀ᶠ m in l, ∀ t ∈ Ioi (0 : ℝ), Tm m t = -(γm m / t + h'm m t / hm m t))
    (hhm_u : TendstoUniformlyOn hm h l (Icc 0 d))
    (hwm : ∀ᶠ m in l, (am m = 0 ∧ IsSingularHalfLinearSol p (lamm m) (γm m) (hm m) (wm m)) ∨
      (0 < am m ∧ IsHalfLinearSol p (lamm m) (Tm m) (Ioi 0) (wm m) ∧
        wm m (am m) = -1 ∧ deriv (wm m) (am m) = 0)) :
    ∃ δ ∈ Ioc 0 (c / 2), (∀ s ∈ Ioo 0 δ, 0 < deriv w s) ∧
      (∀ᶠ m in l, am m < δ / 2 ∧ ∀ s ∈ Ioo (am m) δ, 0 < deriv (wm m) s) ∧
      Tendsto (fun m ↦ wm m (δ / 2)) l (𝓝 (w (δ / 2))) ∧
      Tendsto (fun m ↦ deriv (wm m) (δ / 2)) l (𝓝 (deriv w (δ / 2))) := by
  obtain ⟨x₁, hx₁, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hc.le.trans hcd⟩
    (hh_c.mono Icc_subset_Ici_self)
  obtain ⟨x₂, hx₂, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hc.le.trans hcd⟩
    (hh_c.mono Icc_subset_Ici_self)
  set c₁ := h x₁ / 2; set c₂ := h x₂ + 1; set lam₁ := lam / 2; set lam₂ := 2 * lam
  have hc₁ : 0 < c₁ := half_pos (hh_pos x₁ hx₁.1)
  have hc_le : c₁ ≤ c₂ := by
    have h12 : h x₁ ≤ h x₂ := hmin hx₂; dsimp [c₁, c₂]; linarith [hh_pos x₁ hx₁.1]
  have hlam₁ : 0 < lam₁ := half_pos hlam
  obtain ⟨δ, hδ_m, hself, hcon⟩ := exists_small_halfLinearVolterra_delta (p := p) (lam₁ := lam₁)
    (lam₂ := lam₂) (c₁ := c₁) (c₂ := c₂) hp (half_pos hc)
  have hδ : 0 < δ := hδ_m.1; have hδd : δ ≤ d := hδ_m.2.trans (by linarith)
  have hhb : ∀ r ∈ Icc 0 δ, c₁ ≤ h r ∧ h r ≤ c₂ := fun r hr ↦ by
    have h1 : h x₁ ≤ h r := hmin ⟨hr.1, hr.2.trans hδd⟩
    have h2 : h r ≤ h x₂ := hmax ⟨hr.1, hr.2.trans hδd⟩
    exact ⟨by dsimp [c₁]; linarith [hh_pos x₁ hx₁.1], by dsimp [c₂]; linarith⟩
  obtain ⟨hw_c, hw_b, hw_eq, hw_m, hdw_m⟩ := sol_eq_volterra_on_Icc hp hlam₁
    (by dsimp [lam₁]; linarith) (by dsimp [lam₂]; linarith) hγ le_rfl hδ hc₁ hc_le hh_c hhb
    (fun t ht ↦ hh_pos t ht.le) hh_deriv hh'_c hT hself hcon (Or.inl ⟨rfl, hw⟩)
  let wt₀ : ℝ → ℝ := fun r ↦ if r ≤ 0 then -1 else w r
  let wtm : ι → ℝ → ℝ := fun m r ↦ if r ≤ am m then -1 else wm m r
  have hlamm_b : ∀ᶠ m in l, lam₁ ≤ lamm m ∧ lamm m ≤ lam₂ :=
    hlamm.eventually (Icc_mem_nhds (by dsimp [lam₁]; linarith) (by dsimp [lam₂]; linarith))
  have hhm_b : ∀ᶠ m in l, ∀ r ∈ Icc 0 δ, c₁ ≤ hm m r ∧ hm m r ≤ c₂ := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hhm_u) (min (h x₁ / 2) 1)
      (lt_min (half_pos (hh_pos x₁ hx₁.1)) zero_lt_one)] with m hmu r hr
    have hd : |h r - hm m r| < min (h x₁ / 2) 1 := by
      simpa only [Real.dist_eq] using hmu r ⟨hr.1, hr.2.trans hδd⟩
    have h1 : h x₁ ≤ h r := hmin ⟨hr.1, hr.2.trans hδd⟩
    have h2 : h r ≤ h x₂ := hmax ⟨hr.1, hr.2.trans hδd⟩
    have hlt := abs_lt.mp hd
    exact ⟨by dsimp [c₁]; linarith [min_le_left (h x₁ / 2) 1],
      by dsimp [c₂]; linarith [min_le_right (h x₁ / 2) 1]⟩
  have hev_sol : ∀ᶠ m in l, am m < δ / 2 ∧
      ContinuousOn (wtm m) (Icc 0 δ) ∧ (∀ r ∈ Icc 0 δ, wtm m r ∈ Icc (-(3 / 2 : ℝ)) (-(1 / 2))) ∧
      (∀ t ∈ Icc 0 δ, wtm m t = -1 + ∫ s in (0 : ℝ)..t,
        halfLinearVolterraSlope p (lamm m) (γm m) (am m) (hm m) (wtm m) s) ∧
      (∀ t ∈ Icc (am m) δ, wm m t = wtm m t) ∧
      (∀ t ∈ Ioo (am m) δ, deriv (wm m) t =
        halfLinearVolterraSlope p (lamm m) (γm m) (am m) (hm m) (wtm m) t ∧
        0 < deriv (wm m) t) := by
    filter_upwards [ham_nn, ham.eventually (Iio_mem_nhds (half_pos hδ)), hlamm_b, hγm_nn,
      hhm_c, hhm_pos, hhm_deriv, hh'm_c, hTm, hhm_b, hwm]
      with m ham0 ham_lt hlm_b hγm0 hmc hmp hmd hm'c hTm_m hmb hwm_m
    have h := sol_eq_volterra_on_Icc hp hlam₁ hlm_b.1 hlm_b.2 hγm0 ham0 (by linarith) hc₁ hc_le
      hmc hmb (fun t ht ↦ hmp t ht.le) hmd hm'c hTm_m hself hcon hwm_m
    exact ⟨ham_lt, h⟩
  obtain ⟨hwtm_u, hslope_u⟩ := tendsto_halfLinearVolterra_fixedPoint hp hlam₁
    (by dsimp [lam₁]; linarith) (by dsimp [lam₂]; linarith) hγ hδ hc₁ hc_le
    (hh_c.mono Icc_subset_Ici_self) hhb hself hcon hw_c hw_b hw_eq ham_nn ham hlamm hlamm_b
    hγm_nn hγm (hhm_c.mono fun _ hc' ↦ hc'.mono Icc_subset_Ici_self) hhm_b
    (hhm_u.mono (Icc_subset_Icc_right hδd)) (hev_sol.mono fun _ h ↦ h.2.1)
    (hev_sol.mono fun _ h ↦ h.2.2.1) (hev_sol.mono fun _ h ↦ h.2.2.2.1)
  have ht₁_m : δ / 2 ∈ Ioo 0 δ := ⟨half_pos hδ, by linarith⟩
  have ht₁_c : δ / 2 ∈ Icc 0 δ := Ioo_subset_Icc_self ht₁_m
  refine ⟨δ, hδ_m, fun s hs ↦ (hdw_m s hs).2,
    hev_sol.mono fun _ h ↦ ⟨h.1, fun s hs ↦ (h.2.2.2.2.2 s hs).2⟩, ?_, ?_⟩
  · rw [hw_m (δ / 2) ht₁_c]
    exact (hwtm_u.tendsto_at ht₁_c).congr' (hev_sol.mono fun m h ↦
      (h.2.2.2.2.1 (δ / 2) ⟨h.1.le, ht₁_c.2⟩).symm)
  · rw [(hdw_m (δ / 2) ht₁_m).1]
    exact ((hslope_u (δ / 2) ⟨ht₁_m.1, ht₁_c.2⟩).tendsto_at ⟨le_rfl, ht₁_c.2⟩).congr'
      (hev_sol.mono fun m h ↦ (h.2.2.2.2.2 (δ / 2) ⟨h.1, ht₁_m.2⟩).1.symm)

/-- **Uniform continuous dependence of singular weighted half-linear solutions and derivatives**
on every compact `[c, d] ⊂ (0, ∞)` as `(a_m, λ_m, γ_m, h_m) → (0, λ, γ, h)`. -/
theorem tendsto_singularHalfLinear_uniformOn_Icc {ι : Type*} {l : Filter ι}
    {p lam γ c d : ℝ} (hp : 1 < p) (hlam : 0 < lam) (hγ : 0 ≤ γ) (hc : 0 < c) (hcd : c ≤ d)
    {T h h' w : ℝ → ℝ} (hh_c : ContinuousOn h (Ici 0)) (hh_pos : ∀ t ∈ Ici (0 : ℝ), 0 < h t)
    (hh_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h (h' t) t) (hh'_c : ContinuousOn h' (Ioi 0))
    (hT : ∀ t ∈ Ioi (0 : ℝ), T t = -(γ / t + h' t / h t))
    (hw : IsSingularHalfLinearSol p lam γ h w)
    {am lamm γm : ι → ℝ} {Tm hm h'm wm : ι → ℝ → ℝ}
    (ham_nn : ∀ᶠ m in l, 0 ≤ am m) (ham : Tendsto am l (𝓝 0))
    (hlamm : Tendsto lamm l (𝓝 lam)) (hγm_nn : ∀ᶠ m in l, 0 ≤ γm m) (hγm : Tendsto γm l (𝓝 γ))
    (hhm_c : ∀ᶠ m in l, ContinuousOn (hm m) (Ici 0))
    (hhm_pos : ∀ᶠ m in l, ∀ t ∈ Ici (0 : ℝ), 0 < hm m t)
    (hhm_deriv : ∀ᶠ m in l, ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (hm m) (h'm m t) t)
    (hh'm_c : ∀ᶠ m in l, ContinuousOn (h'm m) (Ioi 0))
    (hTm : ∀ᶠ m in l, ∀ t ∈ Ioi (0 : ℝ), Tm m t = -(γm m / t + h'm m t / hm m t))
    (hhm_u : TendstoUniformlyOn hm h l (Icc 0 d))
    (hh'm_u : ∀ c' ∈ Ioo 0 d, TendstoUniformlyOn h'm h' l (Icc c' d))
    (hwm : ∀ᶠ m in l, (am m = 0 ∧ IsSingularHalfLinearSol p (lamm m) (γm m) (hm m) (wm m)) ∨
      (0 < am m ∧ IsHalfLinearSol p (lamm m) (Tm m) (Ioi 0) (wm m) ∧
        wm m (am m) = -1 ∧ deriv (wm m) (am m) = 0)) :
    TendstoUniformlyOn wm w l (Icc c d) ∧
    TendstoUniformlyOn (fun m t ↦ deriv (wm m) t) (deriv w) l (Icc c d) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨δ, hδ_m, hdw_pos, hev_pos, hwm_t₁, hdwm_t₁⟩ := tendsto_singular_init_at_half_delta hp hlam
    hγ hc hcd hh_c hh_pos hh_deriv hh'_c hT hw ham_nn ham hlamm hγm_nn hγm hhm_c hhm_pos
    hhm_deriv hh'm_c hTm hhm_u hwm
  set t₁ : ℝ := δ / 2
  have ht₁_pos : 0 < t₁ := half_pos hδ_m.1
  have ht₁_lt_c : t₁ < c := by dsimp [t₁]; linarith [hδ_m.2]
  have ht₁_le_d : t₁ ≤ d := ht₁_lt_c.le.trans hcd
  have hsub_cd : Icc c d ⊆ Icc t₁ d := Icc_subset_Icc_left ht₁_lt_c.le
  have hsub_Ioi : Icc t₁ d ⊆ Ioi 0 := fun _ ht ↦ ht₁_pos.trans_le ht.1
  have hT_c := continuousOn_weight_T (hh_c.mono Ioi_subset_Ici_self)
    (fun t ht ↦ hh_pos t ht.le) hh'_c hT
  have hTm_u : TendstoUniformlyOn Tm T l (Icc t₁ d) := tendstoUniformlyOn_weight_T_Icc ht₁_pos
    ht₁_le_d (hh_c.mono (hsub_Ioi.trans Ioi_subset_Ici_self))
    (fun t ht ↦ hh_pos t (hsub_Ioi ht).le) (hh'_c.mono hsub_Ioi) (fun t ht ↦ hT t (hsub_Ioi ht))
    hγm (hhm_u.mono (Icc_subset_Icc_left ht₁_pos.le))
    (hh'm_u t₁ ⟨ht₁_pos, ht₁_lt_c.trans_le hcd⟩)
    (hTm.mono fun _ h t ht ↦ h t (hsub_Ioi ht))
  set α : ℝ := (lam / (p - 1)) ^ (1 / p)
  set αm : ι → ℝ := fun m ↦ (lamm m / (p - 1)) ^ (1 / p)
  have hα : 0 < α := rpow_pos_of_pos (div_pos hlam hp1) _
  have hαm_lim : Tendsto αm l (𝓝 α) :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr (one_div_pos.mpr hp0).le).tendsto _).comp
      (hlamm.div_const (p - 1))
  have hdw_t₁ : 0 < deriv w t₁ := hdw_pos t₁ ⟨ht₁_pos, by dsimp [t₁]; linarith [hδ_m.1]⟩
  set e₀_val : ℝ := (|α * w t₁| ^ p + |deriv w t₁| ^ p) ^ (1 / p)
  set em_val : ι → ℝ := fun m ↦ (|αm m * wm m t₁| ^ p + |deriv (wm m) t₁| ^ p) ^ (1 / p)
  have hem_lim : Tendsto em_val l (𝓝 e₀_val) := by
    have hca : Continuous (fun y : ℝ ↦ |y| ^ p) := continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le
    have hcr : Continuous (fun y : ℝ ↦ y ^ (1 / p)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (one_div_pos.mpr hp0).le
    exact (hcr.tendsto _).comp (((hca.tendsto _).comp (hαm_lim.mul hwm_t₁)).add
      ((hca.tendsto _).comp hdwm_t₁))
  obtain ⟨he₀_p, hu₀_lt, _, hsin₀, hcos₀⟩ :=
    pPolar_arcsinP_of_pos_deriv (w_val := w t₁) hp hα hdw_t₁
  obtain ⟨φ, hφ_t₁, hφ_sol, _⟩ := existsUnique_pPruferPhase_Ioi hp ht₁_pos hT_c
    (arcsinP p (α * w t₁ / e₀_val))
  have hw_hl := hw.isHalfLinearSol (fun t ht ↦ hh_pos t ht.le) hh_deriv hT
  obtain ⟨he_amp, _, hrep⟩ := halfLinear_to_prufer hp hα (rpow_p_mul_sub_one hp hlam)
    isOpen_Ioi ordConnected_Ioi hT_c hw_hl hφ_sol ht₁_pos
    (fun h0 ↦ hdw_t₁.ne' (Prod.mk.inj h0).2) (by rwa [hφ_t₁]) (by rwa [hφ_t₁])
  set e : ℝ → ℝ := fun t ↦ (|α * w t| ^ p + |deriv w t| ^ p) ^ (1 / p)
  have he_eq_amp : EqOn e (pPruferAmp p T φ t₁ e₀_val) (Icc t₁ d) :=
    (eqOn_pPruferAmp_of_isPPruferAmpSolOn hp isOpen_Ioi ordConnected_Ioi ht₁_pos hT_c
      hφ_sol.isPPruferPhaseSolOn.continuousOn he_amp).mono hsub_Ioi
  have hφm_ex : ∀ᶠ m in l, ∃ φ_m : ℝ → ℝ, IsPPruferPhaseSol p (αm m) (Tm m) (Ioi 0) φ_m ∧
      φ_m t₁ = arcsinP p (αm m * wm m t₁ / em_val m) ∧
      ∀ t ∈ Icc t₁ d,
        wm m t = pPruferAmp p (Tm m) φ_m t₁ (em_val m) t / αm m * sinP p (φ_m t) ∧
        deriv (wm m) t = pPruferAmp p (Tm m) φ_m t₁ (em_val m) t * cosP p (φ_m t) := by
    filter_upwards [hlamm.eventually (Ioi_mem_nhds hlam), hhm_c, hhm_pos, hhm_deriv, hh'm_c, hTm,
      hwm, hev_pos] with m hlm hmc hmp hmd hm'c hTm_m hwm_m hpos_m
    have hαm_p : 0 < αm m := rpow_pos_of_pos (div_pos hlm hp1) _
    have hTm_c := continuousOn_weight_T (hmc.mono Ioi_subset_Ici_self) (fun t ht ↦ hmp t ht.le)
      hm'c hTm_m
    have hdw_m : 0 < deriv (wm m) t₁ := hpos_m.2 t₁ ⟨hpos_m.1, by dsimp [t₁]; linarith [hδ_m.1]⟩
    obtain ⟨hem_p, _, _, hsin_m, hcos_m⟩ :=
      pPolar_arcsinP_of_pos_deriv (w_val := wm m t₁) hp hαm_p hdw_m
    obtain ⟨φ_m, hφm_t₁, hφm_sol, _⟩ := existsUnique_pPruferPhase_Ioi hp ht₁_pos hTm_c
      (arcsinP p (αm m * wm m t₁ / em_val m))
    have hwm_hl : IsHalfLinearSol p (lamm m) (Tm m) (Ioi 0) (wm m) := by
      rcases hwm_m with ⟨_, hs⟩ | ⟨_, hs, _, _⟩
      · exact hs.isHalfLinearSol (fun t ht ↦ hmp t ht.le) hmd hTm_m
      · exact hs
    obtain ⟨hem_amp, _, hrepm⟩ := halfLinear_to_prufer hp hαm_p (rpow_p_mul_sub_one hp hlm)
      isOpen_Ioi ordConnected_Ioi hTm_c hwm_hl hφm_sol ht₁_pos
      (fun h0 ↦ hdw_m.ne' (Prod.mk.inj h0).2) (by rwa [hφm_t₁]) (by rwa [hφm_t₁])
    have hem_eq : EqOn (fun t ↦ (|αm m * wm m t| ^ p + |deriv (wm m) t| ^ p) ^ (1 / p))
        (pPruferAmp p (Tm m) φ_m t₁ (em_val m)) (Ioi 0) :=
      eqOn_pPruferAmp_of_isPPruferAmpSolOn hp isOpen_Ioi ordConnected_Ioi ht₁_pos hTm_c
        hφm_sol.isPPruferPhaseSolOn.continuousOn hem_amp
    exact ⟨φ_m, hφm_sol, hφm_t₁, fun t ht ↦ by
      rw [← hem_eq (hsub_Ioi ht)]; exact hrepm t (hsub_Ioi ht)⟩
  classical
  let φm : ι → ℝ → ℝ := fun m ↦ if h : ∃ φ_m, IsPPruferPhaseSol p (αm m) (Tm m) (Ioi 0) φ_m ∧
      φ_m t₁ = arcsinP p (αm m * wm m t₁ / em_val m) ∧
      ∀ t ∈ Icc t₁ d,
        wm m t = pPruferAmp p (Tm m) φ_m t₁ (em_val m) t / αm m * sinP p (φ_m t) ∧
        deriv (wm m) t = pPruferAmp p (Tm m) φ_m t₁ (em_val m) t * cosP p (φ_m t)
    then h.choose else fun _ ↦ 0
  have hφm_prop : ∀ᶠ m in l, IsPPruferPhaseSol p (αm m) (Tm m) (Ioi 0) (φm m) ∧
      φm m t₁ = arcsinP p (αm m * wm m t₁ / em_val m) ∧
      ∀ t ∈ Icc t₁ d,
        wm m t = pPruferAmp p (Tm m) (φm m) t₁ (em_val m) t / αm m * sinP p (φm m t) ∧
        deriv (wm m) t = pPruferAmp p (Tm m) (φm m) t₁ (em_val m) t * cosP p (φm m t) :=
    hφm_ex.mono fun m hm ↦ by simp only [φm, hm, ↓reduceDIte]; exact hm.choose_spec
  have hφm_init : Tendsto (fun m ↦ φm m t₁) l (𝓝 (φ t₁)) := by
    rw [hφ_t₁]
    have hu_lim : Tendsto (fun m ↦ αm m * wm m t₁ / em_val m) l (𝓝 (α * w t₁ / e₀_val)) :=
      (hαm_lim.mul hwm_t₁).div hem_lim he₀_p.ne'
    have harc : Tendsto (fun m ↦ arcsinP p (αm m * wm m t₁ / em_val m)) l
        (𝓝 (arcsinP p (α * w t₁ / e₀_val))) :=
      ((continuousOn_arcsinP hp).continuousAt (Icc_mem_nhds (abs_lt.mp hu₀_lt).1
        (abs_lt.mp hu₀_lt).2)).tendsto.comp hu_lim
    exact harc.congr' (hφm_prop.mono fun _ h ↦ h.2.1.symm)
  have hφm_u : TendstoUniformlyOn φm φ l (Icc t₁ d) := tendsto_pPruferPhase_uniformOn_Icc hp
    ⟨le_rfl, ht₁_le_d⟩ (hT_c.mono hsub_Ioi) (hφ_sol.isPPruferPhaseSolOn.mono hsub_Ioi)
    (hφm_prop.mono fun _ h ↦ h.1.isPPruferPhaseSolOn.mono hsub_Ioi)
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, ht₁_le_d⟩) hTm_u hαm_lim tendsto_const_nhds hφm_init
  have hem_u : TendstoUniformlyOn (fun m t ↦ pPruferAmp p (Tm m) (φm m) t₁ (em_val m) t)
      (pPruferAmp p T φ t₁ e₀_val) l (Icc t₁ d) := tendsto_pPruferAmp_uniformOn_Icc hp
    ⟨le_rfl, ht₁_le_d⟩ (hT_c.mono hsub_Ioi) (hφ_sol.isPPruferPhaseSolOn.continuousOn.mono hsub_Ioi)
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, ht₁_le_d⟩)
    (by filter_upwards [hhm_c, hhm_pos, hh'm_c, hTm] with m hmc hmp hm'c hTm_m
        exact (continuousOn_weight_T (hmc.mono Ioi_subset_Ici_self) (fun t ht ↦ hmp t ht.le)
          hm'c hTm_m).mono hsub_Ioi)
    (hφm_prop.mono fun _ h ↦ h.1.isPPruferPhaseSolOn.continuousOn.mono hsub_Ioi)
    hTm_u hφm_u tendsto_const_nhds hem_lim
  have he_amp_c : ContinuousOn (pPruferAmp p T φ t₁ e₀_val) (Icc t₁ d) :=
    (he_amp.isPPruferAmpSolOn.continuousOn.mono hsub_Ioi).congr fun t ht ↦ (he_eq_amp ht).symm
  obtain ⟨hw_u, hdw_u⟩ := tendsto_halfLinear_uniformOn_Icc hp hα
    (hφ_sol.isPPruferPhaseSolOn.continuousOn.mono hsub_Ioi) he_amp_c hφm_u hem_u hαm_lim
  exact ⟨(hw_u.congr (hφm_prop.mono fun _ h t ht ↦ (h.2.2 t ht).1.symm)
      |>.congr_right fun t ht ↦ by rw [← he_eq_amp ht]; exact (hrep t (hsub_Ioi ht)).1.symm).mono
      hsub_cd,
    (hdw_u.congr (hφm_prop.mono fun _ h t ht ↦ (h.2.2 t ht).2.symm)
      |>.congr_right fun t ht ↦ by rw [← he_eq_amp ht]; exact (hrep t (hsub_Ioi ht)).2.symm).mono
      hsub_cd⟩

private lemma pPruferPhase_eq_arcsinP_of_pos_deriv {p α a δ t₁ : ℝ} (hp : 1 < p) (hα : 0 < α)
    (ha : 0 ≤ a) (ht₁ : t₁ ∈ Ioo a δ) {T φ w : ℝ → ℝ}
    (hφ_sol : IsPPruferPhaseSol p α T (Ioi 0) φ)
    (hlim_a : Tendsto φ (𝓝[>] a) (𝓝 (-(piP p / 2))))
    (hdw_pos : ∀ s ∈ Ioo a δ, 0 < deriv w s)
    (hrep : ∀ t ∈ Ioi (0 : ℝ),
      let e_t := (|α * w t| ^ p + |deriv w t| ^ p) ^ (1 / p)
      w t = e_t / α * sinP p (φ t) ∧ deriv w t = e_t * cosP p (φ t)) :
    φ t₁ = arcsinP p (α * w t₁ / (|α * w t₁| ^ p + |deriv w t₁| ^ p) ^ (1 / p)) := by
  have hcos_p : ∀ s ∈ Ioo a δ, 0 < cosP p (φ s) := fun s hs ↦ by
    have hs0 : 0 < s := ha.trans_lt hs.1
    have hds := hdw_pos s hs; rw [(hrep s hs0).2] at hds
    exact pos_of_mul_pos_right hds
      (pPolar_arcsinP_of_pos_deriv (w_val := w s) hp hα (hdw_pos s hs)).1.le
  obtain ⟨s₀, hs₀_near, hs₀_m⟩ := ((hlim_a.eventually (Metric.eventually_nhds_iff.mpr
    ⟨piP p, piP_pos hp, fun {y} hy ↦ by simpa only [Real.dist_eq] using hy⟩)).and
    (inter_mem_nhdsWithin (Ioi a) (Iio_mem_nhds (ht₁.1.trans ht₁.2)))).exists
  have hφ_Ioo := pPruferPhase_mem_Ioo_of_cosP_pos hp
    (hφ_sol.isPPruferPhaseSolOn.continuousOn.mono fun _ hs ↦ ha.trans_lt hs.1) hs₀_m
    (mem_Ioo_of_near_neg_piP_div_two_of_cosP_pos hp hs₀_near (hcos_p s₀ hs₀_m)) hcos_p t₁ ht₁
  set e₁ : ℝ := (|α * w t₁| ^ p + |deriv w t₁| ^ p) ^ (1 / p)
  have hep : 0 < e₁ := (pPolar_arcsinP_of_pos_deriv (w_val := w t₁) hp hα (hdw_pos t₁ ht₁)).1
  have hsu : sinP p (φ t₁) = α * w t₁ / e₁ := by
    have h1 : w t₁ = e₁ / α * sinP p (φ t₁) := (hrep t₁ (ha.trans_lt ht₁.1)).1
    rw [h1]; field_simp [hα.ne', hep.ne']
  rw [← hsu, arcsinP_sinP hp (Ioo_subset_Icc_self hφ_Ioo)]

/-- **Uniform continuous dependence of singular $p$-Prüfer phases** on every compact
`[c, d] ⊂ (0, ∞)` as `(a_m, α_m, γ_m, h_m) → (0, α, γ, h)` (covering both singular limits `a_m = 0`
and regular approximations `a_m > 0` with `φ_m(a_m) = -(piP p / 2)`). -/
theorem tendsto_pPruferPhase_singular_uniformOn_Icc {ι : Type*} {l : Filter ι}
    {p α γ c d : ℝ} (hp : 1 < p) (hα : 0 < α) (hγ : 0 ≤ γ) (hc : 0 < c) (hcd : c ≤ d)
    {T h h' φ : ℝ → ℝ} (hh_c : ContinuousOn h (Ici 0)) (hh_pos : ∀ t ∈ Ici (0 : ℝ), 0 < h t)
    (hh_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h (h' t) t) (hh'_c : ContinuousOn h' (Ioi 0))
    (hT : ∀ t ∈ Ioi (0 : ℝ), T t = -(γ / t + h' t / h t))
    (hT_bdd : ∃ M : ℝ, ∀ᶠ s in 𝓝[>] 0, T s ≤ M)
    (hφ : IsPPruferPhaseSol p α T (Ioi 0) φ) (hφ_lim : Tendsto φ (𝓝[>] 0) (𝓝 (-(piP p / 2))))
    {am αm γm : ι → ℝ} {Tm hm h'm φm : ι → ℝ → ℝ}
    (ham_nn : ∀ᶠ m in l, 0 ≤ am m) (ham : Tendsto am l (𝓝 0))
    (hαm : Tendsto αm l (𝓝 α)) (hγm_nn : ∀ᶠ m in l, 0 ≤ γm m) (hγm : Tendsto γm l (𝓝 γ))
    (hhm_c : ∀ᶠ m in l, ContinuousOn (hm m) (Ici 0))
    (hhm_pos : ∀ᶠ m in l, ∀ t ∈ Ici (0 : ℝ), 0 < hm m t)
    (hhm_deriv : ∀ᶠ m in l, ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (hm m) (h'm m t) t)
    (hh'm_c : ∀ᶠ m in l, ContinuousOn (h'm m) (Ioi 0))
    (hTm : ∀ᶠ m in l, ∀ t ∈ Ioi (0 : ℝ), Tm m t = -(γm m / t + h'm m t / hm m t))
    (hhm_u : TendstoUniformlyOn hm h l (Icc 0 d))
    (hh'm_u : ∀ c' ∈ Ioo 0 d, TendstoUniformlyOn h'm h' l (Icc c' d))
    (hφm : ∀ᶠ m in l, IsPPruferPhaseSol p (αm m) (Tm m) (Ioi 0) (φm m) ∧
      ((am m = 0 ∧ Tendsto (φm m) (𝓝[>] 0) (𝓝 (-(piP p / 2))) ∧
          ∃ M : ℝ, ∀ᶠ s in 𝓝[>] 0, Tm m s ≤ M) ∨
        (0 < am m ∧ φm m (am m) = -(piP p / 2)))) :
    TendstoUniformlyOn φm φ l (Icc c d) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set lam : ℝ := (p - 1) * α ^ p; set lamm : ι → ℝ := fun m ↦ (p - 1) * (αm m) ^ p
  have hlam : 0 < lam := mul_pos hp1 (rpow_pos_of_pos hα p)
  have hlamm : Tendsto lamm l (𝓝 lam) :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).tendsto α |>.comp hαm).const_mul (p - 1)
  have hT_c := continuousOn_weight_T (hh_c.mono Ioi_subset_Ici_self)
    (fun t ht ↦ hh_pos t ht.le) hh'_c hT
  obtain ⟨w, hw, _⟩ := existsUnique_isSingularHalfLinearSol hp hlam hγ hh_c hh_pos hh_deriv hh'_c
  obtain ⟨φ₀, hφ₀_sol, _, hφ₀_lim, _, hrep₀, _⟩ := exists_pPruferPhase_of_isSingularHalfLinearSol
    hp hα rfl hγ hh_c hh_pos hh_deriv hh'_c hT hw
  have hφ_eq : EqOn φ φ₀ (Ioi 0) :=
    eqOn_pPruferPhase_Ioi_of_tendsto_neg_piP_div_two hp hT_c hT_bdd hφ hφ₀_sol hφ_lim hφ₀_lim
  set e : ℝ → ℝ := fun t ↦ (|α * w t| ^ p + |deriv w t| ^ p) ^ (1 / p)
  have hwm_ex : ∀ᶠ m in l, ∃ w_m : ℝ → ℝ,
      ((am m = 0 ∧ IsSingularHalfLinearSol p (lamm m) (γm m) (hm m) w_m) ∨
        (0 < am m ∧ IsHalfLinearSol p (lamm m) (Tm m) (Ioi 0) w_m ∧
          w_m (am m) = -1 ∧ deriv w_m (am m) = 0)) ∧
      ∀ t ∈ Ioi (0 : ℝ),
        let e_m := (|αm m * w_m t| ^ p + |deriv w_m t| ^ p) ^ (1 / p)
        w_m t = e_m / αm m * sinP p (φm m t) ∧ deriv w_m t = e_m * cosP p (φm m t) := by
    filter_upwards [hαm.eventually (Ioi_mem_nhds hα), hγm_nn, hhm_c, hhm_pos, hhm_deriv, hh'm_c,
      hTm, hφm] with m hαm_p hγm0 hmc hmp hmd hm'c hTm_m ⟨hφm_sol, hinit_m⟩
    have hTm_c := continuousOn_weight_T (hmc.mono Ioi_subset_Ici_self) (fun t ht ↦ hmp t ht.le)
      hm'c hTm_m
    have hlm_p : 0 < lamm m := mul_pos hp1 (rpow_pos_of_pos hαm_p p)
    rcases hinit_m with ⟨ham0, hlim_m, hTm_bdd⟩ | ⟨ham_p, hφm_a⟩
    · obtain ⟨w_m, hw_m, _⟩ := existsUnique_isSingularHalfLinearSol hp hlm_p hγm0 hmc hmp hmd hm'c
      obtain ⟨φ₀m, hφ₀m_sol, _, hφ₀m_lim, _, hrep_m, _⟩ :=
        exists_pPruferPhase_of_isSingularHalfLinearSol hp hαm_p rfl hγm0 hmc hmp hmd hm'c hTm_m hw_m
      have heq_m := eqOn_pPruferPhase_Ioi_of_tendsto_neg_piP_div_two hp hTm_c hTm_bdd hφm_sol
        hφ₀m_sol hlim_m hφ₀m_lim
      exact ⟨w_m, Or.inl ⟨ham0, hw_m⟩, fun t ht ↦ by rw [heq_m ht]; exact hrep_m t ht⟩
    · let e_a := pPruferAmp p (Tm m) (φm m) (am m) (αm m)
      have he_a_sol := isPPruferAmpSol_pPruferAmp hp isOpen_Ioi ordConnected_Ioi ham_p hαm_p hTm_c
        hφm_sol.isPPruferPhaseSolOn.continuousOn
      obtain ⟨hw_m_hl, hw_m_d⟩ := prufer_to_halfLinear hp hαm_p rfl isOpen_Ioi hφm_sol he_a_sol
      let w_m : ℝ → ℝ := fun t ↦ e_a t / αm m * sinP p (φm m t)
      have he_eq : ∀ t ∈ Ioi (0 : ℝ),
          (|αm m * w_m t| ^ p + |deriv w_m t| ^ p) ^ (1 / p) = e_a t := fun t ht ↦ by
        have hep : 0 < e_a t := pPruferAmp_pos hαm_p t
        have h1 : αm m * w_m t = e_a t * sinP p (φm m t) := by
          dsimp [w_m]; field_simp [hαm_p.ne']
        rw [h1, hw_m_d t ht, abs_mul, abs_mul, abs_of_pos hep, mul_rpow hep.le (abs_nonneg _),
          mul_rpow hep.le (abs_nonneg _), ← mul_add, abs_sinP_rpow_add_abs_cosP_rpow hp, mul_one,
          ← rpow_mul hep.le, mul_one_div_cancel hp0.ne', rpow_one]
      refine ⟨w_m, Or.inr ⟨ham_p, hw_m_hl, ?_, ?_⟩, fun t ht ↦ by
        dsimp only; rw [he_eq t ht]; exact ⟨rfl, hw_m_d t ht⟩⟩
      · dsimp [w_m, e_a]; rw [pPruferAmp_self, div_self hαm_p.ne', one_mul, hφm_a,
          sinP_neg_piP_div_two hp]
      · rw [hw_m_d (am m) ham_p, pPruferAmp_self, hφm_a, cosP_neg_piP_div_two hp, mul_zero]
  classical
  let wm : ι → ℝ → ℝ := fun m ↦ if h : ∃ w_m : ℝ → ℝ,
      ((am m = 0 ∧ IsSingularHalfLinearSol p (lamm m) (γm m) (hm m) w_m) ∨
        (0 < am m ∧ IsHalfLinearSol p (lamm m) (Tm m) (Ioi 0) w_m ∧
          w_m (am m) = -1 ∧ deriv w_m (am m) = 0)) ∧
      ∀ t ∈ Ioi (0 : ℝ),
        let e_m := (|αm m * w_m t| ^ p + |deriv w_m t| ^ p) ^ (1 / p)
        w_m t = e_m / αm m * sinP p (φm m t) ∧ deriv w_m t = e_m * cosP p (φm m t)
    then h.choose else fun _ ↦ 0
  have hwm_prop : ∀ᶠ m in l,
      ((am m = 0 ∧ IsSingularHalfLinearSol p (lamm m) (γm m) (hm m) (wm m)) ∨
        (0 < am m ∧ IsHalfLinearSol p (lamm m) (Tm m) (Ioi 0) (wm m) ∧
          wm m (am m) = -1 ∧ deriv (wm m) (am m) = 0)) ∧
      ∀ t ∈ Ioi (0 : ℝ),
        let e_m := (|αm m * wm m t| ^ p + |deriv (wm m) t| ^ p) ^ (1 / p)
        wm m t = e_m / αm m * sinP p (φm m t) ∧ deriv (wm m) t = e_m * cosP p (φm m t) :=
    hwm_ex.mono fun m hm ↦ by simp only [wm, hm, ↓reduceDIte]; exact hm.choose_spec
  obtain ⟨δ, hδ_m, hdw_pos, hev_pos, hwm_t₁, hdwm_t₁⟩ := tendsto_singular_init_at_half_delta hp hlam
    hγ hc hcd hh_c hh_pos hh_deriv hh'_c hT hw ham_nn ham hlamm hγm_nn hγm hhm_c hhm_pos
    hhm_deriv hh'm_c hTm hhm_u (hwm_prop.mono fun _ h ↦ h.1)
  set t₁ : ℝ := δ / 2
  have ht₁_pos : 0 < t₁ := half_pos hδ_m.1
  have ht₁_lt_c : t₁ < c := by dsimp [t₁]; linarith [hδ_m.2]
  have ht₁_le_d : t₁ ≤ d := ht₁_lt_c.le.trans hcd
  have hsub_cd : Icc c d ⊆ Icc t₁ d := Icc_subset_Icc_left ht₁_lt_c.le
  have hsub_Ioi : Icc t₁ d ⊆ Ioi 0 := fun _ ht ↦ ht₁_pos.trans_le ht.1
  have hTm_u : TendstoUniformlyOn Tm T l (Icc t₁ d) := tendstoUniformlyOn_weight_T_Icc ht₁_pos
    ht₁_le_d (hh_c.mono (hsub_Ioi.trans Ioi_subset_Ici_self))
    (fun t ht ↦ hh_pos t (hsub_Ioi ht).le) (hh'_c.mono hsub_Ioi) (fun t ht ↦ hT t (hsub_Ioi ht))
    hγm (hhm_u.mono (Icc_subset_Icc_left ht₁_pos.le))
    (hh'm_u t₁ ⟨ht₁_pos, ht₁_lt_c.trans_le hcd⟩)
    (hTm.mono fun _ h t ht ↦ h t (hsub_Ioi ht))
  have hdw_t₁ : 0 < deriv w t₁ := hdw_pos t₁ ⟨ht₁_pos, by dsimp [t₁]; linarith [hδ_m.1]⟩
  obtain ⟨he₀_p, hu₀_lt, _, _, _⟩ := pPolar_arcsinP_of_pos_deriv (w_val := w t₁) hp hα hdw_t₁
  have hφ_t₁_eq : φ t₁ = arcsinP p (α * w t₁ / e t₁) := pPruferPhase_eq_arcsinP_of_pos_deriv hp hα
    le_rfl ⟨ht₁_pos, by dsimp [t₁]; linarith [hδ_m.1]⟩ hφ hφ_lim hdw_pos
    (fun t ht ↦ by rw [hφ_eq ht]; exact hrep₀ t ht)
  set em_val : ι → ℝ := fun m ↦ (|αm m * wm m t₁| ^ p + |deriv (wm m) t₁| ^ p) ^ (1 / p)
  have hφm_t₁_eq : ∀ᶠ m in l, φm m t₁ = arcsinP p (αm m * wm m t₁ / em_val m) := by
    filter_upwards [ham_nn, hαm.eventually (Ioi_mem_nhds hα), hφm, hwm_prop, hev_pos]
      with m ham0 hαm_p ⟨hφm_sol, hinit_m⟩ ⟨_, hrepm⟩ ⟨ham_lt, hdwm_pos⟩
    have hlim_a : Tendsto (φm m) (𝓝[>] (am m)) (𝓝 (-(piP p / 2))) := by
      rcases hinit_m with ⟨ham0', hlim_m, _⟩ | ⟨ham_p, hφm_a⟩
      · rw [ham0']; exact hlim_m
      · rw [← hφm_a]
        exact ((isPPruferPhaseSol_iff.mp hφm_sol (am m) ham_p).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds
    exact pPruferPhase_eq_arcsinP_of_pos_deriv hp hαm_p ham0
      ⟨ham_lt, by dsimp [t₁]; linarith [hδ_m.1]⟩ hφm_sol hlim_a hdwm_pos hrepm
  have hem_lim : Tendsto em_val l (𝓝 (e t₁)) := by
    have hca : Continuous (fun y : ℝ ↦ |y| ^ p) := continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le
    have hcr : Continuous (fun y : ℝ ↦ y ^ (1 / p)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (one_div_pos.mpr hp0).le
    exact (hcr.tendsto _).comp (((hca.tendsto _).comp (hαm.mul hwm_t₁)).add
      ((hca.tendsto _).comp hdwm_t₁))
  have hφm_init : Tendsto (fun m ↦ φm m t₁) l (𝓝 (φ t₁)) := by
    rw [hφ_t₁_eq]
    have hu_lim : Tendsto (fun m ↦ αm m * wm m t₁ / em_val m) l (𝓝 (α * w t₁ / e t₁)) :=
      (hαm.mul hwm_t₁).div hem_lim he₀_p.ne'
    have harc : Tendsto (fun m ↦ arcsinP p (αm m * wm m t₁ / em_val m)) l
        (𝓝 (arcsinP p (α * w t₁ / e t₁))) :=
      ((continuousOn_arcsinP hp).continuousAt (Icc_mem_nhds (abs_lt.mp hu₀_lt).1
        (abs_lt.mp hu₀_lt).2)).tendsto.comp hu_lim
    exact harc.congr' (hφm_t₁_eq.mono fun _ h ↦ h.symm)
  exact (tendsto_pPruferPhase_uniformOn_Icc hp ⟨le_rfl, ht₁_le_d⟩ (hT_c.mono hsub_Ioi)
    (hφ.isPPruferPhaseSolOn.mono hsub_Ioi)
    (hφm.mono fun _ h ↦ h.1.isPPruferPhaseSolOn.mono hsub_Ioi)
    (Eventually.of_forall fun _ ↦ ⟨le_rfl, ht₁_le_d⟩) hTm_u hαm tendsto_const_nhds hφm_init).mono
    hsub_cd

end ContinuousDependence

/-! ### Section 5: Positive and Negative Non-Vacuity Witnesses -/

section Witnesses

/-- Positive non-vacuity witnesses:
1. For `γ = 0`, `h ≡ 1`, `p > 1`, `α > 0`, `w(t) = sinP p (α * t - piP p / 2)` explicitly solves
   `ODE.IsSingularHalfLinearSol p ((p - 1) * α ^ p) 0 (fun _ ↦ 1) w` with `w(piP p / α) = 1 ≠ -1`.
2. For the genuinely singular weight `γ = 1`, `h ≡ 1`, `p = 2`, `lam = 1`,
   `ODE.existsUnique_isSingularHalfLinearSol` yields a non-constant solution. -/
theorem exists_isSingularHalfLinearSol_witness {p α : ℝ} (hp : 1 < p) (hα : 0 < α) :
    (∃ w : ℝ → ℝ, IsSingularHalfLinearSol p ((p - 1) * α ^ p) 0 (fun _ ↦ 1) w ∧
      w (piP p / α) = 1) ∧
    (∃ w : ℝ → ℝ, IsSingularHalfLinearSol 2 1 1 (fun _ ↦ 1) w ∧ ∃ t > 0, 0 < deriv w t) := by
  constructor
  · let w : ℝ → ℝ := fun t ↦ sinP p (α * t - piP p / 2)
    have hdw : ∀ t : ℝ, HasDerivAt w (α * cosP p (α * t - piP p / 2)) t := fun t ↦ by
      have h1 : HasDerivAt (fun s ↦ α * s - piP p / 2) α t := by
        simpa only [mul_one] using ((hasDerivAt_id' t).const_mul α).sub_const (piP p / 2)
      have h2 := (hasDerivAt_sinP hp (α * t - piP p / 2)).comp t h1
      exact h2.congr_deriv (mul_comm _ _)
    have hsp : ∀ t : ℝ, HasDerivAt (fun s ↦ (1 : ℝ) * signedPower p (deriv w s))
        (-((p - 1) * α ^ p) * 1 * signedPower p (w t)) t := fun t ↦ by
      have h1 : (fun s ↦ (1 : ℝ) * signedPower p (deriv w s)) =
          fun s ↦ α ^ (p - 1) * signedPower p (cosP p (α * s - piP p / 2)) := by
        ext s; rw [one_mul, (hdw s).deriv, signedPower_mul, signedPower_of_nonneg hp hα.le]
      rw [h1]
      have hlin : HasDerivAt (fun s ↦ α * s - piP p / 2) α t := by
        simpa only [mul_one] using ((hasDerivAt_id' t).const_mul α).sub_const (piP p / 2)
      have h2 := ((hasDerivAt_signedPower_cosP hp (α * t - piP p / 2)).comp t hlin).const_mul
        (α ^ (p - 1))
      refine h2.congr_deriv ?_
      have hpow : α ^ (p - 1) * α = α ^ p := by rw [← rpow_add_one hα.ne']; congr 1; ring
      dsimp [w]
      have halg : α ^ (p - 1) * (-(p - 1) * signedPower p (sinP p (α * t - piP p / 2)) * α) =
          -((p - 1) * (α ^ (p - 1) * α)) * 1 * signedPower p (sinP p (α * t - piP p / 2)) := by
        ring
      rw [halg, hpow]
    refine ⟨w, ?_, ?_⟩
    · refine ⟨(continuous_iff_continuousAt.mpr fun t ↦ (hdw t).continuousAt).continuousOn,
        by simp [w, sinP_neg_piP_div_two hp], ?_, ?_, fun t ht ↦ ?_⟩
      · simpa only [mul_zero, zero_sub, cosP_neg_piP_div_two hp, mul_zero] using
          (hdw 0).hasDerivWithinAt
      · have hc : Continuous (fun t ↦ α * cosP p (α * t - piP p / 2)) :=
          continuous_const.mul ((continuous_cosP hp).comp
            ((continuous_const.mul continuous_id).sub continuous_const))
        have hlim : Tendsto (fun t ↦ α * cosP p (α * t - piP p / 2)) (𝓝[>] 0) (𝓝 0) := by
          simpa only [mul_zero, zero_sub, cosP_neg_piP_div_two hp, mul_zero] using
            (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        exact hlim.congr fun t ↦ ((hdw t).deriv).symm
      · refine ⟨by rw [(hdw t).deriv]; exact hdw t, ?_⟩
        simpa only [rpow_zero, mul_one, one_mul] using hsp t
    · simp only [w, mul_div_cancel₀ _ hα.ne',
        show piP p - piP p / 2 = piP p / 2 by ring, sinP_piP_div_two hp]
  · obtain ⟨w, hw, _⟩ := existsUnique_isSingularHalfLinearSol (p := 2) (lam := 1) (γ := 1)
      (by norm_num) zero_lt_one zero_le_one (h := fun _ ↦ 1) (h' := fun _ ↦ 0)
      continuousOn_const (fun _ _ ↦ zero_lt_one) (fun t _ ↦ hasDerivAt_const t 1) continuousOn_const
    obtain ⟨t, hdt, ht0⟩ := ((hw.deriv_pos_eventually (by norm_num) zero_lt_one zero_le_one
      continuousOn_const (fun _ _ ↦ zero_lt_one)).and self_mem_nhdsWithin).exists
    exact ⟨w, hw, t, ht0, hdt⟩

/-- Negative witnesses: the constant function `-1` fails the singular ODE for `λ = 1, γ = 1, h ≡ 1`,
and the zero function `0` fails the initial value `w(0) = -1`. -/
theorem not_isSingularHalfLinearSol_witness :
    ¬ IsSingularHalfLinearSol 2 1 1 (fun _ ↦ 1) (fun _ ↦ -1) ∧
    ¬ IsSingularHalfLinearSol 2 1 0 (fun _ ↦ 1) (fun _ ↦ 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by have := h.2.1; norm_num at this⟩
  have h1 := (h.2.2.2.2 1 zero_lt_one).2
  have h2 : HasDerivAt
      (fun s : ℝ ↦ s ^ (1 : ℝ) * 1 * signedPower 2 (deriv (fun _ : ℝ ↦ (-1 : ℝ)) s)) 0 1 := by
    simpa only [deriv_const, signedPower_zero, mul_zero] using hasDerivAt_const (1 : ℝ) (0 : ℝ)
  have heq := h1.unique h2
  simp only [rpow_one, mul_one, signedPower_of_neg (2 : ℝ) (by norm_num : (-1 : ℝ) < 0),
    neg_neg, show (2 : ℝ) - 1 = 1 by norm_num, rpow_one] at heq
  norm_num at heq

end Witnesses

end ODE

end
