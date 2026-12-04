module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback.Quasiconformal
public import PaperLib.Analysis.CoronaCauchyBeltrami.BeurlingNorm

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Planar Analytic Quasiregular Criteria and Isolated-Singularity Sobolev Bridges

This module connects the Wirtinger–Beltrami analytic Sobolev ($W^{1,2}_{\mathrm{loc}}$ / ACL)
definition of planar $K$-quasiregular mappings (`Complex.IsKQuasiregularOn`) with the classical
Fréchet operator-norm dilatation inequality $\|Df(z)\|^2 \le K \det Df(z)$, proves dilatation and
domain monotonicity laws, and establishes reusable ACL and $W^{1,2}_{\mathrm{loc}}$ regularity
criteria for continuous planar maps that are $C^1$ away from an isolated point with sub-critical
derivative blowup $\|Df(z)\| \le C \|z - p\|^\alpha$ ($\alpha > -1$).

## Main declarations

- `Complex.norm_mrWirtCLM`, `Complex.norm_fderiv_eq_add_norm_planarWirtingerDeriv`,
  `Complex.norm_mrWirtCLM_sq_le_mul_det_iff`, `Complex.norm_fderiv_sq_le_mul_det_iff`: exact
  operator norm $\|a \cdot \mathrm{id} + b \cdot \mathrm{conj}\| = |a| + |b|$ and algebraic
  equivalence between $\|Df(z)\|^2 \le K \det Df(z)$ and the Wirtinger–Beltrami dilatation bounds
  $J_f(z) \ge 0$ and $|\partial_{\bar z} f(z)| \le k(K) |\partial_z f(z)|$.
- `Complex.isKQuasiregularOn_iff_ae_norm_fderiv_sq_le`,
  `Complex.isQuasiconformalHomeomorphOn_iff_ae_norm_fderiv_sq_le`,
  `Complex.IsKQuasiregularOn.mono_dilatation`, `Complex.IsKQuasiregularOn.mono_set`: Fréchet
  dilatation characterizations and dilatation/subdomain monotonicity of
  `Complex.IsKQuasiregularOn` and `Complex.IsQuasiconformalHomeomorphOn`.
- `Complex.isACLOn_of_contDiffOn_sdiff_singleton`,
  `Complex.locallyIntegrableOn_norm_fderiv_sq_of_contDiffOn_sdiff_singleton`,
  `Complex.isKQuasiregularOn_of_contDiffOn_sdiff_singleton`,
  `Complex.isQuasiconformalHomeomorphOn_of_contDiffOn_sdiff_singleton`: ACL, local $L^2$-gradient,
  $K$-quasiregularity, and $K$-quasiconformal homeomorphism criteria for continuous maps that are
  $C^1$ outside an isolated point, together with a critical-exponent sharpness witness
  ($\alpha = -1$, `Complex.not_locallyIntegrableOn_inv_norm_sq_ball`).
-/

public section

namespace Complex

open Filter MeasureTheory Metric Set
open scoped ComplexConjugate Topology

section WirtingerFrechetBridge

/-- Exact real operator norm of a planar Wirtinger linear map:
`‖v ↦ a * v + b * conj v‖ = ‖a‖ + ‖b‖`. -/
@[simp, grind =]
theorem norm_mrWirtCLM (a b : ℂ) : ‖mrWirtCLM a b‖ = ‖a‖ + ‖b‖ := by
  refine le_antisymm (mr_norm_wirtCLM_le a b) ?_
  by_cases ha : a = 0
  · subst ha
    simpa [mr_wirtCLM_apply] using (mrWirtCLM 0 b).le_opNorm 1
  · by_cases hb : b = 0
    · subst hb
      simpa [mr_wirtCLM_apply] using (mrWirtCLM a 0).le_opNorm 1
    · obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (conj a * b) zero_lt_two
      have hw_norm_sq : ‖w‖ ^ 2 = ‖a‖ * ‖b‖ := by
        calc ‖w‖ ^ 2 = ‖w ^ 2‖ := (norm_pow w 2).symm
          _ = ‖conj a * b‖ := by rw [hw]
          _ = ‖a‖ * ‖b‖ := by rw [norm_mul, norm_conj]
      have hw_ne : w ≠ 0 := by
        intro hw0
        rw [hw0, norm_zero, zero_pow two_ne_zero] at hw_norm_sq
        exact mul_ne_zero (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hb) hw_norm_sq.symm
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      let u : ℂ := w / ‖w‖
      have hu_norm : ‖u‖ = 1 := by
        simp [u, div_self hw_pos.ne']
      have hconj_u : conj u = u⁻¹ := by
        have hmul : u * conj u = 1 := by
          rw [mul_conj, normSq_eq_norm_sq, hu_norm, one_pow, ofReal_one]
        exact (inv_eq_of_mul_eq_one_right hmul).symm
      have hbu : b * conj u = ((‖b‖ / ‖a‖ : ℝ) : ℂ) * (a * u) := by
        have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
        have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
        have hrel : a * w ^ 2 = ((‖a‖ ^ 2 : ℝ) : ℂ) * b := by
          rw [hw, ← mul_assoc, mul_conj, normSq_eq_norm_sq]
        have hu_def : u ^ 2 = w ^ 2 / ((‖a‖ * ‖b‖ : ℝ) : ℂ) := by
          dsimp [u]
          rw [div_pow, ← ofReal_pow, hw_norm_sq]
        have hu_sq : a * u ^ 2 = ((‖a‖ / ‖b‖ : ℝ) : ℂ) * b := by
          rw [hu_def, ← mul_div_assoc, hrel]
          have ha_c : ((‖a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha_pos.ne'
          have hb_c : ((‖b‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hb_pos.ne'
          push_cast
          field_simp [ha_c, hb_c]
        have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
        have ha_c : ((‖a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha_pos.ne'
        have hb_c : ((‖b‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hb_pos.ne'
        have hb_eq : b = ((‖b‖ / ‖a‖ : ℝ) : ℂ) * (a * u ^ 2) := by
          rw [hu_sq]
          push_cast
          field_simp [ha_c, hb_c]
        calc b * conj u = b * u⁻¹ := by rw [hconj_u]
          _ = (((‖b‖ / ‖a‖ : ℝ) : ℂ) * (a * u ^ 2)) * u⁻¹ := congrArg (· * u⁻¹) hb_eq
          _ = ((‖b‖ / ‖a‖ : ℝ) : ℂ) * (a * u) := by field_simp [hu_ne]
      have happly : ‖mrWirtCLM a b u‖ = ‖a‖ + ‖b‖ := by
        have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
        have hcoef_nn : 0 ≤ 1 + ‖b‖ / ‖a‖ := by positivity
        rw [mr_wirtCLM_apply, hbu,
          show a * u + ((‖b‖ / ‖a‖ : ℝ) : ℂ) * (a * u) =
            ((1 + ‖b‖ / ‖a‖ : ℝ) : ℂ) * (a * u) by push_cast; ring,
          norm_mul, norm_real, Real.norm_of_nonneg hcoef_nn, norm_mul, hu_norm, mul_one]
        field_simp [ha_pos.ne']
      have hbound := (mrWirtCLM a b).le_opNorm u
      rwa [happly, hu_norm, mul_one] at hbound

/-- At every point `z ∈ ℂ`, the real operator norm of `fderiv ℝ f z` equals the sum of the norms of
its holomorphic and antiholomorphic Wirtinger derivatives. -/
theorem norm_fderiv_eq_add_norm_planarWirtingerDeriv (f : ℂ → ℂ) (z : ℂ) :
    ‖fderiv ℝ f z‖ = ‖planarWirtingerDeriv f z‖ + ‖planarWirtingerDerivBar f z‖ := by
  rw [beurling_fderiv_wirt, norm_mrWirtCLM]

/-- For `K ≥ 1`, the planar operator-norm dilatation inequality
`‖mrWirtCLM a b‖ ^ 2 ≤ K * (mrWirtCLM a b).det` holds if and only if
`0 ≤ ‖a‖ ^ 2 - ‖b‖ ^ 2` and `‖b‖ ≤ beltramiEccentricity K * ‖a‖`. -/
theorem norm_mrWirtCLM_sq_le_mul_det_iff {K : ℝ} (hK : 1 ≤ K) (a b : ℂ) :
    ‖mrWirtCLM a b‖ ^ 2 ≤ K * (mrWirtCLM a b).det ↔
      0 ≤ ‖a‖ ^ 2 - ‖b‖ ^ 2 ∧ ‖b‖ ≤ beltramiEccentricity K * ‖a‖ := by
  rw [norm_mrWirtCLM, b_det_wirtCLM, beltramiEccentricity_def]
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hK1 : 0 < K + 1 := by linarith
  constructor
  · intro h
    have hdet : 0 ≤ ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
      nlinarith [sq_nonneg (‖a‖ + ‖b‖)]
    refine ⟨hdet, ?_⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hK1]
    have hfac : (K + 1) * ‖b‖ - (K - 1) * ‖a‖ ≤ 0 := by
      by_cases hab : ‖a‖ + ‖b‖ = 0
      · have hb0 : ‖b‖ = 0 := by linarith [norm_nonneg a, norm_nonneg b]
        rw [hb0]; nlinarith [norm_nonneg a]
      · have hab_pos : 0 < ‖a‖ + ‖b‖ :=
          lt_of_le_of_ne (add_nonneg (norm_nonneg a) (norm_nonneg b)) (Ne.symm hab)
        have hprod : ((K + 1) * ‖b‖ - (K - 1) * ‖a‖) * (‖a‖ + ‖b‖) ≤ 0 := by
          nlinarith [h]
        nlinarith
    linarith
  · rintro ⟨_, hb_le⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hK1] at hb_le
    have hprod : ((K + 1) * ‖b‖ - (K - 1) * ‖a‖) * (‖a‖ + ‖b‖) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (add_nonneg (norm_nonneg a) (norm_nonneg b))
    nlinarith

/-- Pointwise equivalence between the Fréchet dilatation inequality
`‖fderiv ℝ f z‖ ^ 2 ≤ K * (fderiv ℝ f z).det` and the Wirtinger–Beltrami bounds for `K ≥ 1`. -/
theorem norm_fderiv_sq_le_mul_det_iff {K : ℝ} (hK : 1 ≤ K) (f : ℂ → ℂ) (z : ℂ) :
    ‖fderiv ℝ f z‖ ^ 2 ≤ K * (fderiv ℝ f z).det ↔
      0 ≤ complexJacobian f z ∧
        ‖planarWirtingerDerivBar f z‖ ≤ beltramiEccentricity K * ‖planarWirtingerDeriv f z‖ := by
  rw [beurling_fderiv_wirt, complexJacobian_apply, norm_mrWirtCLM_sq_le_mul_det_iff hK]

/-- Equivalence between `Complex.IsKQuasiregularOn K f Ω` and the classical analytic Sobolev/ACL
characterization with a.e. Fréchet dilatation inequality
`‖fderiv ℝ f z‖ ^ 2 ≤ K * (fderiv ℝ f z).det`. -/
theorem isKQuasiregularOn_iff_ae_norm_fderiv_sq_le {K : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ} :
    IsKQuasiregularOn K f Ω ↔
      1 ≤ K ∧
        ContinuousOn f Ω ∧
        IsACLOn Ω f ∧
        LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Ω volume ∧
        (∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z) ∧
        (∀ᵐ z : ℂ ∂volume.restrict Ω, ‖fderiv ℝ f z‖ ^ 2 ≤ K * (fderiv ℝ f z).det) := by
  rw [isKQuasiregularOn_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨hK, hcont, hacl, hloc, hdiff, hjac, hbel⟩
    refine ⟨hK, hcont, hacl, hloc, hdiff, ?_⟩
    filter_upwards [hjac, hbel] with z hz_jac hz_bel
    exact (norm_fderiv_sq_le_mul_det_iff hK f z).mpr ⟨hz_jac, hz_bel⟩
  · rintro ⟨hK, hcont, hacl, hloc, hdiff, hdil⟩
    refine ⟨hK, hcont, hacl, hloc, hdiff, ?_, ?_⟩
    · filter_upwards [hdil] with z hz using ((norm_fderiv_sq_le_mul_det_iff hK f z).mp hz).1
    · filter_upwards [hdil] with z hz using ((norm_fderiv_sq_le_mul_det_iff hK f z).mp hz).2

/-- Equivalence between `Complex.IsQuasiconformalHomeomorphOn K f Ω Ω'` and the analytic
Sobolev/ACL homeomorphism characterization with a.e. positive Jacobian determinant and Fréchet
dilatation inequality `‖fderiv ℝ f z‖ ^ 2 ≤ K * (fderiv ℝ f z).det`. -/
theorem isQuasiconformalHomeomorphOn_iff_ae_norm_fderiv_sq_le
    {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ} :
    IsQuasiconformalHomeomorphOn K f Ω Ω' ↔
      1 ≤ K ∧
        (∃ e : Ω ≃ₜ Ω', ∀ z : Ω, (e z : ℂ) = f z.1) ∧
        IsACLOn Ω f ∧
        LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Ω volume ∧
        (∀ᵐ z : ℂ ∂volume.restrict Ω, DifferentiableAt ℝ f z) ∧
        (∀ᵐ z : ℂ ∂volume.restrict Ω, 0 < (fderiv ℝ f z).det) ∧
        (∀ᵐ z : ℂ ∂volume.restrict Ω, ‖fderiv ℝ f z‖ ^ 2 ≤ K * (fderiv ℝ f z).det) := by
  rw [isQuasiconformalHomeomorphOn_iff]
  have hjac_eq : ∀ z : ℂ, complexJacobian f z = (fderiv ℝ f z).det := fun z ↦ by
    rw [beurling_fderiv_wirt, b_det_wirtCLM, complexJacobian_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨hK, he, hacl, hloc, hdiff, hjac, hbel⟩
    refine ⟨hK, he, hacl, hloc, hdiff, ?_, ?_⟩
    · filter_upwards [hjac] with z hz using hjac_eq z ▸ hz
    · filter_upwards [hjac, hbel] with z hz_jac hz_bel
      exact (norm_fderiv_sq_le_mul_det_iff hK f z).mpr ⟨hz_jac.le, hz_bel⟩
  · rintro ⟨hK, he, hacl, hloc, hdiff, hdet_pos, hdil⟩
    refine ⟨hK, he, hacl, hloc, hdiff, ?_, ?_⟩
    · filter_upwards [hdet_pos] with z hz using (hjac_eq z).symm ▸ hz
    · filter_upwards [hdil] with z hz using ((norm_fderiv_sq_le_mul_det_iff hK f z).mp hz).2

/-- Dilatation monotonicity for `Complex.IsKQuasiregularOn`: if `f` is `K`-quasiregular on `Ω`
and `K ≤ K'`, then `f` is `K'`-quasiregular on `Ω`. -/
theorem IsKQuasiregularOn.mono_dilatation {K K' : ℝ} {f : ℂ → ℂ} {Ω : Set ℂ}
    (hf : IsKQuasiregularOn K f Ω) (hKK' : K ≤ K') :
    IsKQuasiregularOn K' f Ω := by
  rw [isKQuasiregularOn_iff_ae_norm_fderiv_sq_le] at hf ⊢
  rcases hf with ⟨hK, hcont, hacl, hloc, hdiff, hdil⟩
  refine ⟨hK.trans hKK', hcont, hacl, hloc, hdiff, ?_⟩
  filter_upwards [hdil] with z hz
  have hdet_nn : 0 ≤ (fderiv ℝ f z).det := by
    have hKpos : 0 < K := zero_lt_one.trans_le hK
    nlinarith [sq_nonneg ‖fderiv ℝ f z‖]
  exact hz.trans (mul_le_mul_of_nonneg_right hKK' hdet_nn)

/-- Subdomain monotonicity for `Complex.IsKQuasiregularOn`: if `f` is `K`-quasiregular on `Ω`
and `Ω' ⊆ Ω`, then `f` is `K`-quasiregular on `Ω'`. -/
theorem IsKQuasiregularOn.mono_set {K : ℝ} {f : ℂ → ℂ} {Ω Ω' : Set ℂ}
    (hf : IsKQuasiregularOn K f Ω) (hsub : Ω' ⊆ Ω) :
    IsKQuasiregularOn K f Ω' := by
  rw [isKQuasiregularOn_iff] at hf ⊢
  rcases hf with ⟨hK, hcont, hacl, hloc, hdiff, hjac, hbel⟩
  exact ⟨hK, hcont.mono hsub, hacl.mono hsub, hloc.mono_set hsub,
    ae_restrict_of_ae_restrict_of_subset hsub hdiff,
    ae_restrict_of_ae_restrict_of_subset hsub hjac,
    ae_restrict_of_ae_restrict_of_subset hsub hbel⟩

end WirtingerFrechetBridge

section IsolatedSingularityBridge

/-- If `f : ℂ → ℂ` is `ℝ`-`C^1` on `Ω \ {p}`, then `f` satisfies `IsACLOn Ω f`: at most one
horizontal line `y = p.im` and at most one vertical line `x = p.re` pass through the isolated
point `p`, and singletons have one-dimensional Lebesgue measure zero. -/
theorem isACLOn_of_contDiffOn_sdiff_singleton {Ω : Set ℂ} {f : ℂ → ℂ} (p : ℂ)
    (hf : ContDiffOn ℝ 1 f (Ω \ {p})) :
    IsACLOn Ω f := by
  intro a₁ b₁ a₂ b₂ ha₁ ha₂ hrect
  have hslice_x : ∀ y ∈ Icc a₂ b₂, y ≠ p.im →
      AbsolutelyContinuousOnInterval (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) a₁ b₁ := by
    intro y hy hy_ne
    let γ : ℝ → ℂ := fun x ↦ (x : ℂ) + (y : ℂ) * I
    have hγ : ContDiff ℝ 1 γ := (ofRealCLM.contDiff).add contDiff_const
    have hmaps : MapsTo γ (uIcc a₁ b₁) (Ω \ {p}) := by
      rw [uIcc_of_le ha₁]
      intro x hx
      refine ⟨hrect ⟨by simpa [γ] using hx, by simpa [γ] using hy⟩, ?_⟩
      intro hmem
      apply hy_ne
      have him := congrArg Complex.im (mem_singleton_iff.mp hmem)
      simpa [γ] using him
    exact ((hf.mono hmaps.image_subset).comp hγ.contDiffOn
      (mapsTo_image γ _)).absolutelyContinuousOnInterval
  have hslice_y : ∀ x ∈ Icc a₁ b₁, x ≠ p.re →
      AbsolutelyContinuousOnInterval (fun y : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) a₂ b₂ := by
    intro x hx hx_ne
    let γ : ℝ → ℂ := fun y ↦ (x : ℂ) + (y : ℂ) * I
    have hγ : ContDiff ℝ 1 γ := contDiff_const.add ((ofRealCLM.contDiff).mul contDiff_const)
    have hmaps : MapsTo γ (uIcc a₂ b₂) (Ω \ {p}) := by
      rw [uIcc_of_le ha₂]
      intro y hy
      refine ⟨hrect ⟨by simpa [γ] using hx, by simpa [γ] using hy⟩, ?_⟩
      intro hmem
      apply hx_ne
      have hre := congrArg Complex.re (mem_singleton_iff.mp hmem)
      simpa [γ] using hre
    exact ((hf.mono hmaps.image_subset).comp hγ.contDiffOn
      (mapsTo_image γ _)).absolutelyContinuousOnInterval
  have hae_y : ∀ᵐ y : ℝ ∂volume.restrict (Icc a₂ b₂), y ≠ p.im :=
    ae_restrict_of_ae (ae_iff.mpr (by
      simp only [ne_eq, Classical.not_not, ofPred_eq_eq_singleton]
      exact measure_singleton p.im))
  have hae_x : ∀ᵐ x : ℝ ∂volume.restrict (Icc a₁ b₁), x ≠ p.re :=
    ae_restrict_of_ae (ae_iff.mpr (by
      simp only [ne_eq, Classical.not_not, ofPred_eq_eq_singleton]
      exact measure_singleton p.re))
  refine ⟨?_, ?_⟩
  · rw [ae_restrict_iff' measurableSet_Icc] at hae_y ⊢
    filter_upwards [hae_y] with y hy hy_mem using hslice_x y hy_mem (hy hy_mem)
  · rw [ae_restrict_iff' measurableSet_Icc] at hae_x ⊢
    filter_upwards [hae_x] with x hx hx_mem using hslice_y x hx_mem (hx hx_mem)

/-- Local $L^2$-integrability of `fderiv ℝ f` on an open planar set `Ω` for a map `f` that is
`C^1` on `Ω \ {p}` and satisfies a sub-critical growth bound `‖fderiv ℝ f z‖ ≤ C * ‖z - p‖ ^ α`
(`α > -1`, so `2 * α > -2 = -dim_ℝ ℂ`) on `Ω \ {p}`. -/
theorem locallyIntegrableOn_norm_fderiv_sq_of_contDiffOn_sdiff_singleton
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ} (p : ℂ)
    (hf : ContDiffOn ℝ 1 f (Ω \ {p})) {C α : ℝ} (hα : -1 < α)
    (hbound : ∀ z ∈ Ω \ {p}, ‖fderiv ℝ f z‖ ≤ C * ‖z - p‖ ^ α) :
    LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Ω volume := by
  have hmeas_sq : Measurable (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) :=
    ((measurable_fderiv ℝ f).norm).pow_const 2
  by_cases hp : p ∈ Ω
  · obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hΩ p hp
    intro z hz
    by_cases hzp : z = p
    · rw [hzp]
      have hs : -(Module.finrank ℝ ℂ : ℝ) < 2 * α := by
        rw [Complex.finrank_real_complex]
        push_cast
        linarith
      have hint_rpow : IntegrableOn (fun w : ℂ ↦ ‖p - w‖ ^ (2 * α)) (ball p r) volume :=
        TauCeti.integrableOn_norm_sub_rpow_ball hs p
      have hint_maj : IntegrableOn (fun w : ℂ ↦ C ^ 2 * ‖p - w‖ ^ (2 * α)) (ball p r) volume :=
        hint_rpow.const_mul (C ^ 2)
      refine ⟨ball p r, nhdsWithin_le_nhds (ball_mem_nhds p hr_pos), ?_⟩
      rw [IntegrableOn]
      refine hint_maj.integrable.mono hmeas_sq.aestronglyMeasurable ?_
      have hp_null : ∀ᵐ w : ℂ ∂volume.restrict (ball p r), w ≠ p :=
        ae_restrict_of_ae (ae_iff.mpr (by
          simp only [ne_eq, Classical.not_not, ofPred_eq_eq_singleton]
          exact measure_singleton p))
      rw [ae_restrict_iff' isOpen_ball.measurableSet] at hp_null ⊢
      filter_upwards [hp_null] with w hw hw_ball
      have hw_sdiff : w ∈ Ω \ {p} := ⟨hball_sub hw_ball, hw hw_ball⟩
      have hle := hbound w hw_sdiff
      have hsq : ‖fderiv ℝ f w‖ ^ 2 ≤ C ^ 2 * ‖p - w‖ ^ (2 * α) := by
        calc ‖fderiv ℝ f w‖ ^ 2 ≤ (C * ‖w - p‖ ^ α) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hle 2
          _ = C ^ 2 * (‖w - p‖ ^ α) ^ 2 := by ring
          _ = C ^ 2 * ‖w - p‖ ^ (2 * α) := by
            rw [← Real.rpow_natCast (‖w - p‖ ^ α) 2,
              ← Real.rpow_mul (norm_nonneg _)]
            ring_nf
          _ = C ^ 2 * ‖p - w‖ ^ (2 * α) := by rw [norm_sub_rev]
      have hmaj_nn : 0 ≤ C ^ 2 * ‖p - w‖ ^ (2 * α) :=
        mul_nonneg (sq_nonneg C) (Real.rpow_nonneg (norm_nonneg _) _)
      simpa [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg hmaj_nn] using hsq
    · have hΩ' : IsOpen (Ω \ {p}) := hΩ.sdiff isClosed_singleton
      have hz' : z ∈ Ω \ {p} := ⟨hz, hzp⟩
      have hcont_sdiff : ContinuousOn (fun w : ℂ ↦ ‖fderiv ℝ f w‖ ^ 2) (Ω \ {p}) := by
        have hdf : ContinuousOn (fderiv ℝ f) (Ω \ {p}) := fun w hw ↦
          ((hf.contDiffAt (hΩ'.mem_nhds hw)).continuousAt_fderiv one_ne_zero).continuousWithinAt
        exact (continuous_norm.comp_continuousOn hdf).pow 2
      have hint := hcont_sdiff.locallyIntegrableOn (μ := volume) hΩ'.measurableSet z hz'
      rwa [nhdsWithin_eq_nhds.mpr (hΩ'.mem_nhds hz'),
        ← nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hz)] at hint
  · have hsame : Ω \ {p} = Ω := sdiff_eq_left.mpr (disjoint_singleton_right.mpr hp)
    rw [hsame] at hf
    have hdf : ContinuousOn (fderiv ℝ f) Ω := fun w hw ↦
      ((hf.contDiffAt (hΩ.mem_nhds hw)).continuousAt_fderiv one_ne_zero).continuousWithinAt
    exact ((continuous_norm.comp_continuousOn hdf).pow 2).locallyIntegrableOn hΩ.measurableSet

/-- Reusable planar `K`-quasiregularity criterion for maps with an isolated non-smooth point: if
`Ω ⊆ ℂ` is open, `K ≥ 1`, `f` is continuous on `Ω` and `ℝ`-`C^1` on `Ω \ {p}`, its derivative
satisfies a sub-critical bound `‖fderiv ℝ f z‖ ≤ C * ‖z - p‖ ^ α` (`α > -1`) on `Ω \ {p}`, and
`‖fderiv ℝ f z‖ ^ 2 ≤ K * (fderiv ℝ f z).det` holds on `Ω \ {p}`, then `IsKQuasiregularOn K f Ω`. -/
theorem isKQuasiregularOn_of_contDiffOn_sdiff_singleton
    {K : ℝ} (hK : 1 ≤ K) {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ} (p : ℂ)
    (hf_cont : ContinuousOn f Ω) (hf_c1 : ContDiffOn ℝ 1 f (Ω \ {p}))
    {C α : ℝ} (hα : -1 < α)
    (hbound : ∀ z ∈ Ω \ {p}, ‖fderiv ℝ f z‖ ≤ C * ‖z - p‖ ^ α)
    (hdil : ∀ z ∈ Ω \ {p}, ‖fderiv ℝ f z‖ ^ 2 ≤ K * (fderiv ℝ f z).det) :
    IsKQuasiregularOn K f Ω := by
  rw [isKQuasiregularOn_iff_ae_norm_fderiv_sq_le]
  have hΩ' : IsOpen (Ω \ {p}) := hΩ.sdiff isClosed_singleton
  have hp_ae : ∀ᵐ z : ℂ ∂volume.restrict Ω, z ≠ p :=
    ae_restrict_of_ae (ae_iff.mpr (by
      simp only [ne_eq, Classical.not_not, ofPred_eq_eq_singleton]
      exact measure_singleton p))
  refine ⟨hK, hf_cont, isACLOn_of_contDiffOn_sdiff_singleton p hf_c1,
    locallyIntegrableOn_norm_fderiv_sq_of_contDiffOn_sdiff_singleton hΩ p hf_c1 hα hbound,
    ?_, ?_⟩
  · rw [ae_restrict_iff' hΩ.measurableSet] at hp_ae ⊢
    filter_upwards [hp_ae] with z hz hzΩ
    exact (hf_c1.contDiffAt (hΩ'.mem_nhds ⟨hzΩ, hz hzΩ⟩)).differentiableAt one_ne_zero
  · rw [ae_restrict_iff' hΩ.measurableSet] at hp_ae ⊢
    filter_upwards [hp_ae] with z hz hzΩ
    exact hdil z ⟨hzΩ, hz hzΩ⟩

/-- Reusable planar `K`-quasiconformal homeomorphism criterion for maps with an isolated non-smooth
point: if `Ω ⊆ ℂ` is open, `K ≥ 1`, `e : Ω ≃ₜ Ω'` restricts `f` on `Ω`, `f` is `ℝ`-`C^1` on
`Ω \ {p}` with sub-critical derivative bound `‖fderiv ℝ f z‖ ≤ C * ‖z - p‖ ^ α` (`α > -1`),
`0 < (fderiv ℝ f z).det` on `Ω \ {p}`, and `‖fderiv ℝ f z‖ ^ 2 ≤ K * (fderiv ℝ f z).det` on
`Ω \ {p}`, then `IsQuasiconformalHomeomorphOn K f Ω Ω'`. -/
theorem isQuasiconformalHomeomorphOn_of_contDiffOn_sdiff_singleton
    {K : ℝ} (hK : 1 ≤ K) {Ω Ω' : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℂ}
    (e : Ω ≃ₜ Ω') (he : ∀ z : Ω, (e z : ℂ) = f z.1) (p : ℂ)
    (hf_c1 : ContDiffOn ℝ 1 f (Ω \ {p}))
    {C α : ℝ} (hα : -1 < α)
    (hbound : ∀ z ∈ Ω \ {p}, ‖fderiv ℝ f z‖ ≤ C * ‖z - p‖ ^ α)
    (hdet_pos : ∀ z ∈ Ω \ {p}, 0 < (fderiv ℝ f z).det)
    (hdil : ∀ z ∈ Ω \ {p}, ‖fderiv ℝ f z‖ ^ 2 ≤ K * (fderiv ℝ f z).det) :
    IsQuasiconformalHomeomorphOn K f Ω Ω' := by
  rw [isQuasiconformalHomeomorphOn_iff_ae_norm_fderiv_sq_le]
  have hΩ' : IsOpen (Ω \ {p}) := hΩ.sdiff isClosed_singleton
  have hp_ae : ∀ᵐ z : ℂ ∂volume.restrict Ω, z ≠ p :=
    ae_restrict_of_ae (ae_iff.mpr (by
      simp only [ne_eq, Classical.not_not, ofPred_eq_eq_singleton]
      exact measure_singleton p))
  refine ⟨hK, ⟨e, he⟩, isACLOn_of_contDiffOn_sdiff_singleton p hf_c1,
    locallyIntegrableOn_norm_fderiv_sq_of_contDiffOn_sdiff_singleton hΩ p hf_c1 hα hbound,
    ?_, ?_, ?_⟩
  · rw [ae_restrict_iff' hΩ.measurableSet] at hp_ae ⊢
    filter_upwards [hp_ae] with z hz hzΩ
    exact (hf_c1.contDiffAt (hΩ'.mem_nhds ⟨hzΩ, hz hzΩ⟩)).differentiableAt one_ne_zero
  · rw [ae_restrict_iff' hΩ.measurableSet] at hp_ae ⊢
    filter_upwards [hp_ae] with z hz hzΩ
    exact hdet_pos z ⟨hzΩ, hz hzΩ⟩
  · rw [ae_restrict_iff' hΩ.measurableSet] at hp_ae ⊢
    filter_upwards [hp_ae] with z hz hzΩ
    exact hdil z ⟨hzΩ, hz hzΩ⟩

/-- Sharpness of the critical exponent `α > -1`: at `α = -1`, the squared inverse-norm kernel
`z ↦ ‖z‖ ^ (-2 : ℝ)` fails `LocallyIntegrableOn` on `ball (0 : ℂ) 1`. -/
theorem not_locallyIntegrableOn_inv_norm_sq_ball :
    ¬ LocallyIntegrableOn (fun z : ℂ ↦ ‖z‖ ^ (-2 : ℝ)) (ball (0 : ℂ) 1) volume := by
  intro hloc
  have hcomp : IsCompact (closedBall (0 : ℂ) (1 / 2)) := isCompact_closedBall 0 (1 / 2)
  have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ ball (0 : ℂ) 1 :=
    closedBall_subset_ball (by norm_num)
  have hint_closed : IntegrableOn (fun z : ℂ ↦ ‖z‖ ^ (-2 : ℝ)) (closedBall (0 : ℂ) (1 / 2))
      volume :=
    hloc.integrableOn_compact_subset hsub hcomp
  have hint_ball : IntegrableOn (fun z : ℂ ↦ ‖z‖ ^ (-2 : ℝ)) (ball (0 : ℂ) (1 / 2)) volume :=
    hint_closed.mono_set ball_subset_closedBall
  have hlt := (TauCeti.integrableOn_norm_rpow_ball_iff (E := ℂ) (mu := volume) (s := -2)
    (by norm_num : (0 : ℝ) < 1 / 2)).mp hint_ball
  rw [Complex.finrank_real_complex] at hlt
  norm_num at hlt

end IsolatedSingularityBridge

end Complex
