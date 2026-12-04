module

public import PaperLib.Analysis.FractionalSobolev.FractionalLaplacian

import PaperLib.Analysis.FractionalSobolev.PointwiseC11
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fractional Torsion Identities

This module computes the exact pointwise fractional Laplacian `(-Δ)^s` (`0 < s < 1`) of the
one-dimensional and `n`-dimensional unit-ball torsion profiles `(1 - ‖y‖^2)_+^s`:

1. **Exact 1D fractional torsion identity (`oneDimTorsion`,
   `fracLaplacianPointwise_oneDimTorsion`)**:
   for `φ(y) = (max (1 - y^2) 0)^s` and every `x ∈ (-1, 1)`, the symmetric second-difference
   integrand is absolutely integrable and satisfies
   `(-Δ)^s φ(x) = c_{1, 2s} * (π / sin (π * s))`, proved by a pure-real principal-value computation
   via the Möbius substitution `y = x ± R / z`, Tonelli cancellation, integration by parts, and
   Euler's beta reflection integral.
2. **Exact `n`-dimensional ball torsion identity (`ballTorsion`,
   `fracLaplacianPointwise_ballTorsion`, `fracLaplacianPointwise_ballTorsion_rescaled`)**:
   for `ψ(y) = (max (1 - ‖y‖^2) 0)^s` on any nontrivial finite-dimensional real inner product space
   `E`, polar coordinates reduce every radial slice through `x ∈ ball 0 1` to the 1D torsion
   identity, yielding the constant `ballTorsionConst (Module.finrank ℝ E) s` and its rescaled
   version on arbitrary balls `ball x₀ r`.

## Main declarations

* `MeasureTheory.oneDimTorsion`,
  `MeasureTheory.oneDimTorsion_def`,
  `MeasureTheory.oneDimTorsion_nonneg`,
  `MeasureTheory.oneDimTorsion_le_one`,
  `MeasureTheory.oneDimTorsion_neg`,
  `MeasureTheory.oneDimTorsion_zero`,
  `MeasureTheory.oneDimTorsion_eq_zero_of_one_le_abs`,
  `MeasureTheory.continuous_oneDimTorsion`,
  `MeasureTheory.memWeightedLs_oneDimTorsion`,
  `MeasureTheory.integrable_second_diff_oneDimTorsion`,
  `MeasureTheory.fracLaplacianPointwise_oneDimTorsion`:
  the 1D torsion profile, basic API, integrability, and exact constant fractional Laplacian.
* `MeasureTheory.ballTorsion`,
  `MeasureTheory.ballTorsion_def`,
  `MeasureTheory.ballTorsionConst`,
  `MeasureTheory.ballTorsionConst_def`,
  `MeasureTheory.ballTorsionConst_pos`,
  `MeasureTheory.ballTorsion_nonneg`,
  `MeasureTheory.ballTorsion_le_one`,
  `MeasureTheory.ballTorsion_zero`,
  `MeasureTheory.ballTorsion_eq_zero_of_one_le_norm`,
  `MeasureTheory.continuous_ballTorsion`,
  `MeasureTheory.memWeightedLs_ballTorsion`,
  `MeasureTheory.fracLaplacianPointwise_ballTorsion`,
  `MeasureTheory.fracLaplacianPointwise_ballTorsion_rescaled`:
  the `n`-dimensional ball torsion profile, positivity of its constant, and exact/rescaled
  fractional Laplacian identities.
-/

public section

namespace MeasureTheory

open Filter MeasureTheory Metric Set TauCeti.RealFracSobolev
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped ENNReal InnerProductSpace NNReal Real Topology

/-! ### Part 0: Compact Integral Helpers -/

section Helpers

private lemma setIntegral_subset_of_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s ⊆ t) {f : α → ℝ}
    (h0 : ∀ x ∈ t \ s, f x = 0) :
    ∫ x in s, f x ∂μ = ∫ x in t, f x ∂μ := by
  rw [← integral_indicator hs, ← integral_indicator ht]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hxs : x ∈ s
  · rw [indicator_of_mem hxs, indicator_of_mem (hst hxs)]
  · by_cases hxt : x ∈ t
    · rw [indicator_of_notMem hxs, indicator_of_mem hxt, h0 x ⟨hxt, hxs⟩]
    · rw [indicator_of_notMem hxs, indicator_of_notMem hxt]

private lemma integrableOn_quad_rpow_div_Ioo {s c M : ℝ} (hs₀ : 0 < s) (hM : 0 < M) :
    IntegrableOn (fun z : ℝ ↦ (max (z ^ 2 + c * z - 1) 0) ^ s / z) (Ioo (0 : ℝ) M) volume := by
  set r₀ : ℝ := √(1 + c ^ 2 / 4) - c / 2
  have hsq1 : (0 : ℝ) ≤ 1 + c ^ 2 / 4 := by positivity
  have hr₀ : 0 < r₀ := by
    dsimp only [r₀]; nlinarith [Real.sq_sqrt hsq1, Real.sqrt_nonneg (1 + c ^ 2 / 4)]
  set δ₀ : ℝ := min (r₀ / 2) (M / 2)
  have hδ₀ : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hcont : ContinuousOn (fun z : ℝ ↦ (max (z ^ 2 + c * z - 1) 0) ^ s / z) (Icc δ₀ M) :=
    ContinuousOn.div ((((continuous_id.pow 2).add (continuous_const.mul continuous_id)).sub
      continuous_const).max continuous_const |>.rpow_const (fun _ ↦ Or.inr hs₀.le)).continuousOn
      continuousOn_id fun z hz ↦ (hδ₀.trans_le hz.1).ne'
  refine (IntegrableOn.union
    ((integrableOn_zero (μ := volume) (s := Ioo 0 δ₀)).congr_fun (fun z hz ↦ by
      have hz_lt : z < r₀ :=
        lt_trans hz.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀))
      have h1 : z + c / 2 < √(1 + c ^ 2 / 4) := by
        linarith [hz_lt, show r₀ = √(1 + c ^ 2 / 4) - c / 2 from rfl]
      have h2 : -√(1 + c ^ 2 / 4) < z + c / 2 := by
        nlinarith [Real.sq_sqrt hsq1, Real.sqrt_nonneg (1 + c ^ 2 / 4), hz.1]
      have hq : z ^ 2 + c * z - 1 ≤ 0 := by nlinarith [Real.sq_sqrt hsq1]
      simp [max_eq_right hq, Real.zero_rpow hs₀.ne']) measurableSet_Ioo)
    hcont.integrableOn_Icc).mono_set fun z hz ↦ by
      rcases lt_or_ge z δ₀ with h | h; exacts [Or.inl ⟨hz.1, h⟩, Or.inr ⟨h, hz.2.le⟩]

private lemma integrableOn_rpow_sq_sub_sq {s r B : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hr : 0 < r) (hB : r < B) :
    IntegrableOn (fun u : ℝ ↦ s * (u ^ 2 - r ^ 2) ^ (s - 1)) (Ioo r B) volume := by
  have h0 : IntegrableOn (fun t : ℝ ↦ t ^ (s - 1)) (Ioo 0 (B - r)) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by linarith)).mpr (by linarith)
  have hpre : (fun u : ℝ ↦ u - r) ⁻¹' Ioo 0 (B - r) = Ioo r B := by
    ext u; simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  have h1 := ((measurePreserving_sub_right (volume : Measure ℝ) r).integrableOn_comp_preimage
    (MeasurableEquiv.subRight r).measurableEmbedding).mpr h0
  rw [hpre] at h1
  refine (h1.const_mul (s * r ^ (s - 1))).mono'
    (measurable_const.mul (((continuous_id.pow 2).sub
      continuous_const).measurable.pow_const _)).aestronglyMeasurable.restrict
    ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun u hu ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg hs₀.le (Real.rpow_nonneg (by nlinarith [hu.1]) _))]
      calc s * (u ^ 2 - r ^ 2) ^ (s - 1)
          ≤ s * (r * (u - r)) ^ (s - 1) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (mul_pos hr (by linarith [hu.1])) (by nlinarith [hu.1])
              (by linarith)) hs₀.le
        _ = s * r ^ (s - 1) * (u - r) ^ (s - 1) := by
            rw [Real.mul_rpow hr.le (by linarith [hu.1]), mul_assoc]))

private lemma integral_rpow_sub_const_Ioo {s r B : ℝ} (hs₀ : 0 < s) (hB : r < B) :
    IntegrableOn (fun u : ℝ ↦ s * (u - r) ^ (s - 1)) (Ioo r B) volume ∧
      ∫ u in Ioo r B, s * (u - r) ^ (s - 1) = (B - r) ^ s := by
  have h0 : IntegrableOn (fun t : ℝ ↦ t ^ (s - 1)) (Ioo 0 (B - r)) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by linarith)).mpr (by linarith)
  have hpre : (fun u : ℝ ↦ u - r) ⁻¹' Ioo 0 (B - r) = Ioo r B := by
    ext u; simp only [mem_preimage, mem_Ioo]
    constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  have h1 := ((measurePreserving_sub_right (volume : Measure ℝ) r).integrableOn_comp_preimage
    (MeasurableEquiv.subRight r).measurableEmbedding).mpr h0
  rw [hpre] at h1
  refine ⟨h1.const_mul s, ?_⟩
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hB.le,
    intervalIntegral.integral_comp_sub_right (f := fun t : ℝ ↦ t ^ (s - 1)), sub_self,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hs₀.ne', sub_zero]
  field_simp [hs₀.ne']

end Helpers

/-! ### Part 1: Exact 1D Fractional Torsion Identity -/

section OneDimTorsion

/-- The one-dimensional fractional torsion profile `y ↦ (max (1 - y ^ 2) 0) ^ s`. -/
noncomputable def oneDimTorsion (s : ℝ) (y : ℝ) : ℝ :=
  (max (1 - y ^ 2) 0) ^ s

/-- Definitional formula for `oneDimTorsion`. -/
theorem oneDimTorsion_def (s y : ℝ) :
    oneDimTorsion s y = (max (1 - y ^ 2) 0) ^ s := by rfl

/-- Nonnegativity of `oneDimTorsion`. -/
theorem oneDimTorsion_nonneg (s y : ℝ) : 0 ≤ oneDimTorsion s y :=
  Real.rpow_nonneg (le_max_right _ _) s

/-- Upper bound `oneDimTorsion s y ≤ 1` for `0 ≤ s`. -/
theorem oneDimTorsion_le_one {s : ℝ} (hs : 0 ≤ s) (y : ℝ) : oneDimTorsion s y ≤ 1 :=
  Real.rpow_le_one (le_max_right _ _) (max_le (by nlinarith [sq_nonneg y]) zero_le_one) hs

@[simp, grind =]
theorem oneDimTorsion_neg (s y : ℝ) : oneDimTorsion s (-y) = oneDimTorsion s y := by
  simp [oneDimTorsion_def]

@[simp, grind =]
theorem oneDimTorsion_zero (s : ℝ) : oneDimTorsion s 0 = 1 := by
  simp [oneDimTorsion_def]

/-- Vanishing of `oneDimTorsion s` outside `(-1, 1)` for `0 < s`. -/
theorem oneDimTorsion_eq_zero_of_one_le_abs {s : ℝ} (hs : 0 < s) {y : ℝ} (hy : 1 ≤ |y|) :
    oneDimTorsion s y = 0 := by
  rw [oneDimTorsion_def, max_eq_right (by nlinarith [sq_abs y] : 1 - y ^ 2 ≤ 0),
    Real.zero_rpow hs.ne']

/-- Continuity of `oneDimTorsion s` for `0 ≤ s`. -/
theorem continuous_oneDimTorsion {s : ℝ} (hs : 0 ≤ s) : Continuous (oneDimTorsion s) :=
  ((continuous_const.sub (continuous_id.pow 2)).max continuous_const).rpow_const fun _ ↦ Or.inr hs

/-- Membership of `oneDimTorsion s` in the weighted tail space `L_s(ℝ)` for `0 < s`. -/
theorem memWeightedLs_oneDimTorsion {s : ℝ} (hs : 0 < s) :
    MemWeightedLs (E := ℝ) s (oneDimTorsion s) :=
  MemWeightedLs.of_bounded hs (continuous_oneDimTorsion hs.le).aestronglyMeasurable (C := 1)
    (.of_forall fun y ↦ by
      rw [abs_of_nonneg (oneDimTorsion_nonneg s y)]; exact oneDimTorsion_le_one hs.le y)

private lemma isLocC11On_oneDimTorsion (s : ℝ) :
    IsLocC11On (oneDimTorsion s) (Ioo (-1 : ℝ) 1) :=
  IsLocC11On.of_contDiffOn_two isOpen_Ioo
    (((contDiff_const.sub (contDiff_id.pow 2)).contDiffOn.rpow_const_of_ne (p := s)
      fun y hy ↦ (by nlinarith [hy.1, hy.2] : (0 : ℝ) < 1 - y ^ 2).ne').congr
      fun y hy ↦ by rw [oneDimTorsion_def, max_eq_left (by nlinarith [hy.1, hy.2])]; rfl)

/-- Absolute integrability of the symmetric second-difference kernel for `oneDimTorsion s` at
every interior point `x ∈ (-1, 1)` (`0 < s < 1`). -/
theorem integrable_second_diff_oneDimTorsion {s x : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Integrable (fun h : ℝ ↦
      (oneDimTorsion s (x + h) + oneDimTorsion s (x - h) - 2 * oneDimTorsion s x) /
        |h| ^ (1 + 2 * s)) volume := by
  simpa [Module.finrank_self, Real.norm_eq_abs] using
    integrable_second_diff_of_isLocC11On hs₀ hs₁ (isLocC11On_oneDimTorsion s)
      (memWeightedLs_oneDimTorsion hs₀) hx

/-- Möbius substitution `y = x + R / z` for the right-hand truncated torsion integral. -/
private lemma integral_oneDimTorsion_right_sub {s x ε : ℝ} (hs₀ : 0 < s)
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hε₀ : 0 < ε) (hε₁ : ε < 1 - x) :
    let R := √(1 - x ^ 2); let lam := 2 * x / R; let M := R / ε
    ∫ y in Ioi (x + ε), oneDimTorsion s y / |x - y| ^ (1 + 2 * s) =
      ∫ z in Ioo (0 : ℝ) M, (max (z ^ 2 - lam * z - 1) 0) ^ s / z := by
  intro R lam M
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hR : 0 < R := Real.sqrt_pos.mpr h1x2
  have hR2 : R ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x2.le
  set z₀ : ℝ := R / (1 - x)
  have hz₀ : 0 < z₀ := div_pos hR (by linarith [hx.2])
  have hsplit_y : ∫ y in Ioi (x + ε), oneDimTorsion s y / |x - y| ^ (1 + 2 * s) =
      ∫ y in Ioo (x + ε) 1, (1 - y ^ 2) ^ s / (y - x) ^ (1 + 2 * s) := by
    rw [← setIntegral_subset_of_zero measurableSet_Ioo measurableSet_Ioi (fun _ hy ↦ hy.1)]
    · exact setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
        rw [oneDimTorsion_def, max_eq_left (by nlinarith [hx.1, hy.1, hy.2, hε₀]), abs_sub_comm,
          abs_of_pos (by linarith [hy.1, hε₀])]
    · intro y hy
      have hy1 : 1 ≤ y := by by_contra hlt; exact hy.2 ⟨hy.1, lt_of_not_ge hlt⟩
      rw [oneDimTorsion_eq_zero_of_one_le_abs hs₀ (hy1.trans (le_abs_self y)), zero_div]
  let f : ℝ → ℝ := fun z ↦ x + R / z
  have hf_img : f '' Ioo z₀ M = Ioo (x + ε) 1 := by
    ext y; simp only [mem_image, mem_Ioo, f]; constructor
    · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
      have hz : 0 < z := hz₀.trans hz1
      have h1 : ε < R / z := (lt_div_iff₀ hz).mpr (by have := (lt_div_iff₀ hε₀).mp hz2; linarith)
      have h2 : R / z < 1 - x := (div_lt_iff₀ hz).mpr
        (by have := (div_lt_iff₀ (by linarith [hx.2] : 0 < 1 - x)).mp hz1; linarith)
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hy1, hy2⟩
      refine ⟨R / (y - x), ⟨div_lt_div_of_pos_left hR (by linarith) (by linarith),
        div_lt_div_of_pos_left hR hε₀ (by linarith)⟩, ?_⟩
      field_simp [(by linarith : y - x ≠ 0), hR.ne']; ring
  have hf_inj : InjOn f (Ioo z₀ M) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    dsimp only [f] at heq; have h1 : R / z₁ = R / z₂ := by linarith
    field_simp [(hz₀.trans hz₁.1).ne', (hz₀.trans hz₂.1).ne', hR.ne'] at h1; exact h1.symm
  have hf_deriv : ∀ z ∈ Ioo z₀ M, HasDerivWithinAt f (-R / z ^ 2) (Ioo z₀ M) z := fun z hz ↦ by
    have hd : HasDerivAt f (-(R / z ^ 2)) z := by
      have hd0 := ((hasDerivAt_inv (hz₀.trans hz.1).ne').const_mul R).const_add x
      refine (hd0.congr_of_eventuallyEq (.of_forall fun t ↦ ?_)).congr_deriv (by ring)
      simp only [f, div_eq_mul_inv]
    exact (hd.congr_deriv (by ring)).hasDerivWithinAt
  have hfac : ∀ z : ℝ, z ^ 2 - lam * z - 1 = (z - z₀) * (z + R / (1 + x)) := fun z ↦ by
    dsimp only [lam, z₀]
    field_simp [hR.ne', (by linarith [hx.2] : 1 - x ≠ 0), (by linarith [hx.1] : 1 + x ≠ 0)]
    calc (z * (z * R - 2 * x) - R) * (1 - x) * (1 + x)
        = (z ^ 2 * R - 2 * x * z - R) * R ^ 2 := by rw [hR2]; ring
      _ = R * (z * (1 - x) - R) * (z * (1 + x) + R) := by
          rw [show R * (z * (1 - x) - R) * (z * (1 + x) + R) =
            R * (z ^ 2 * (1 - x ^ 2) - 2 * x * R * z - R ^ 2) by ring, ← hR2]; ring
  rw [hsplit_y, ← hf_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    hf_deriv hf_inj]
  symm
  rw [← setIntegral_subset_of_zero measurableSet_Ioo measurableSet_Ioo
      (fun _ hz ↦ ⟨hz₀.trans hz.1, hz.2⟩)]
  · refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
    have hz_pos : 0 < z := hz₀.trans hz.1
    have hq_pos : 0 < z ^ 2 - lam * z - 1 := by
      rw [hfac]; exact mul_pos (sub_pos.mpr hz.1) (add_pos hz_pos (div_pos hR (by linarith [hx.1])))
    have hq_eq : 1 - (x + R / z) ^ 2 = (R / z) ^ 2 * (z ^ 2 - lam * z - 1) := by
      dsimp only [lam]; field_simp [hz_pos.ne', hR.ne']; nlinarith [hR2]
    rw [max_eq_left hq_pos.le, smul_eq_mul, abs_div, abs_neg, abs_of_pos hR,
      abs_of_pos (sq_pos_of_pos hz_pos)]
    dsimp only [f]
    rw [add_sub_cancel_left, hq_eq, Real.mul_rpow (sq_nonneg _) hq_pos.le,
      ← Real.rpow_two (R / z), ← Real.rpow_mul (div_pos hR hz_pos).le]
    have hpd : (R / z) ^ (2 * s) / (R / z) ^ (1 + 2 * s) = z / R := by
      rw [← Real.rpow_sub (div_pos hR hz_pos), show 2 * s - (1 + 2 * s) = -1 by ring,
        Real.rpow_neg_one, inv_div]
    calc (z ^ 2 - lam * z - 1) ^ s / z
        = (R / z ^ 2) * ((z / R) * (z ^ 2 - lam * z - 1) ^ s) := by field_simp [hR.ne', hz_pos.ne']
      _ = R / z ^ 2 * ((R / z) ^ (2 * s) * (z ^ 2 - lam * z - 1) ^ s /
            (R / z) ^ (1 + 2 * s)) := by rw [mul_div_right_comm, hpd]
  · intro z hz
    have hz_le : z ≤ z₀ := by by_contra hlt; exact hz.2 ⟨lt_of_not_ge hlt, hz.1.2⟩
    have hle : z ^ 2 - lam * z - 1 ≤ 0 := by
      rw [hfac]; exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz_le)
        (add_pos hz.1.1 (div_pos hR (by linarith [hx.1]))).le
    rw [max_eq_right hle, Real.zero_rpow hs₀.ne', zero_div]

/-- Exact formula for the truncated 1D torsion integral in terms of `M = R / ε` and
`lam = 2x / R`. -/
private lemma truncated_oneDimTorsion_eq {s x ε : ℝ} (hs₀ : 0 < s) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hε₀ : 0 < ε) (hε₁ : ε < 1 - x) :
    let R := √(1 - x ^ 2); let lam := 2 * x / R; let M := R / ε
    ∫ y in (closedBall x ε)ᶜ, (oneDimTorsion s x - oneDimTorsion s y) / |x - y| ^ (1 + 2 * s) =
      M ^ (2 * s) / s - ∫ z in Ioo (0 : ℝ) M,
        ((max (z ^ 2 - lam * z - 1) 0) ^ s + (max (z ^ 2 + lam * z - 1) 0) ^ s) / z := by
  intro R lam M
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
  have hR : 0 < R := Real.sqrt_pos.mpr h1x2
  have hR2 : R ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x2.le
  have hM : 0 < M := div_pos hR hε₀
  have hcompl_eq : (closedBall x ε)ᶜ = Iio (x - ε) ∪ Ioi (x + ε) := by
    ext y; simp only [mem_compl_iff, mem_closedBall, Real.dist_eq, mem_union, mem_Iio, mem_Ioi,
      not_le, lt_abs, lt_sub_iff_add_lt]
    constructor <;> rintro (h | h) <;> [exact Or.inr (by linarith); exact Or.inl (by linarith);
      exact Or.inr (by linarith); exact Or.inl (by linarith)]
  have hint_const : IntegrableOn (fun y : ℝ ↦ oneDimTorsion s x / |x - y| ^ (1 + 2 * s))
      (closedBall x ε)ᶜ volume := by
    have hpre : (fun h : ℝ ↦ x + h) ⁻¹' (closedBall x ε)ᶜ = (closedBall (0 : ℝ) ε)ᶜ := by
      ext h; simp [mem_closedBall, dist_eq_norm]
    have hp := (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := (volume : Measure ℝ))
      (s := -(1 + 2 * s)) hε₀).mpr (by simp [Module.finrank_self]; linarith)
    refine ((measurePreserving_add_left (volume : Measure ℝ) x).integrableOn_comp_preimage
      (MeasurableEquiv.addLeft x).measurableEmbedding).mp (by
        rw [hpre]; exact (hp.const_mul _).congr (.of_forall fun h ↦ by
          dsimp only [Function.comp_apply]
          rw [sub_add_cancel_left, abs_neg, Real.norm_eq_abs, Real.rpow_neg (abs_nonneg h),
            div_eq_mul_inv]))
  have hint_phi : IntegrableOn (fun y : ℝ ↦ oneDimTorsion s y / |x - y| ^ (1 + 2 * s))
      (closedBall x ε)ᶜ volume := by
    have hφx : 0 < oneDimTorsion s x := by
      rw [oneDimTorsion_def, max_eq_left h1x2.le]; exact Real.rpow_pos_of_pos h1x2 s
    refine (hint_const.norm.const_mul (oneDimTorsion s x)⁻¹).mono'
      ((((continuous_oneDimTorsion hs₀.le).aestronglyMeasurable.mul
        (((continuous_const.sub continuous_id).abs.measurable.pow_const _).inv.aestronglyMeasurable)
        ).congr (.of_forall fun y ↦ (div_eq_mul_inv _ _).symm)).restrict)
      ((ae_restrict_iff' isClosed_closedBall.measurableSet.compl).mpr (.of_forall fun y _ ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (oneDimTorsion_nonneg s y),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.norm_eq_abs, abs_div,
          abs_of_pos hφx, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← mul_div_assoc, inv_mul_cancel₀ hφx.ne']
        exact div_le_div_of_nonneg_right (oneDimTorsion_le_one hs₀.le y)
          (Real.rpow_nonneg (abs_nonneg _) _)))
  have hterm1 : ∫ y in (closedBall x ε)ᶜ, oneDimTorsion s x / |x - y| ^ (1 + 2 * s) =
      M ^ (2 * s) / s := by
    have hshift : ∫ y in (closedBall x ε)ᶜ, oneDimTorsion s x / |x - y| ^ (1 + 2 * s) =
        oneDimTorsion s x * ∫ h in (closedBall (0 : ℝ) ε)ᶜ, |h| ^ (-(1 + 2 * s)) := by
      have hpre : (fun h : ℝ ↦ x + h) ⁻¹' (closedBall x ε)ᶜ = (closedBall (0 : ℝ) ε)ᶜ := by
        ext h; simp [mem_closedBall, dist_eq_norm]
      have h := (measurePreserving_add_left (volume : Measure ℝ) x).setIntegral_preimage_emb
        (MeasurableEquiv.addLeft x).measurableEmbedding
        (fun y : ℝ ↦ oneDimTorsion s x / |x - y| ^ (1 + 2 * s)) (closedBall x ε)ᶜ
      rw [hpre] at h; rw [← h, ← integral_const_mul]
      exact setIntegral_congr_fun isClosed_closedBall.measurableSet.compl fun h _ ↦ by
        rw [sub_add_cancel_left, abs_neg, Real.rpow_neg (abs_nonneg h), div_eq_mul_inv]
    have hcompl0 : (closedBall (0 : ℝ) ε)ᶜ = Iio (-ε) ∪ Ioi ε := by
      ext h; simp only [mem_compl_iff, mem_closedBall, dist_zero_right, Real.norm_eq_abs,
        mem_union, mem_Iio, mem_Ioi, not_le, lt_abs]; constructor <;> rintro (h | h) <;>
        [exact Or.inr h; exact Or.inl (by linarith); exact Or.inr (by linarith); exact Or.inl h]
    have hp : IntegrableOn (fun h : ℝ ↦ |h| ^ (-(1 + 2 * s))) (closedBall (0 : ℝ) ε)ᶜ volume := by
      simpa [Real.norm_eq_abs] using (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
        (mu := (volume : Measure ℝ)) (s := -(1 + 2 * s)) hε₀).mpr
        (by simp [Module.finrank_self]; linarith)
    have hr_int : ∫ h in Ioi ε, |h| ^ (-(1 + 2 * s)) = ε ^ (-2 * s) / (2 * s) := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun h hh ↦ by rw [abs_of_pos (hε₀.trans hh)]),
        integral_Ioi_rpow_of_lt (by linarith) hε₀, show -(1 + 2 * s) + 1 = -2 * s by ring]; ring
    have hl_int : ∫ h in Iio (-ε), |h| ^ (-(1 + 2 * s)) = ε ^ (-2 * s) / (2 * s) := by
      have hpre : Neg.neg ⁻¹' Iio (-ε) = Ioi ε := by
        ext h; simp only [mem_preimage, mem_Iio, mem_Ioi]; constructor <;> intro h <;> linarith
      have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun y : ℝ ↦ |y| ^ (-(1 + 2 * s))) (Iio (-ε))
      rw [hpre] at h; rw [← h, ← hr_int]
      exact setIntegral_congr_fun measurableSet_Ioi fun h _ ↦ by simp
    rw [hshift, hcompl0, setIntegral_union
        (Set.disjoint_left.mpr fun h h1 h2 ↦ by linarith [h1.out, h2.out]) measurableSet_Ioi
        (hp.mono_set (by rw [hcompl0]; exact subset_union_left))
        (hp.mono_set (by rw [hcompl0]; exact subset_union_right)),
      hl_int, hr_int, oneDimTorsion_def, max_eq_left h1x2.le, ← hR2, ← Real.rpow_two R,
      ← Real.rpow_mul hR.le, show -2 * s = -(2 * s) by ring, Real.rpow_neg hε₀.le]
    dsimp only [M]; rw [Real.div_rpow hR.le hε₀.le]
    field_simp [hs₀.ne', (Real.rpow_pos_of_pos hε₀ (2 * s)).ne']; ring
  have hterm2 : ∫ y in (closedBall x ε)ᶜ, oneDimTorsion s y / |x - y| ^ (1 + 2 * s) =
      ∫ z in Ioo (0 : ℝ) M,
        ((max (z ^ 2 - lam * z - 1) 0) ^ s + (max (z ^ 2 + lam * z - 1) 0) ^ s) / z := by
    rw [hcompl_eq, setIntegral_union
      (Set.disjoint_left.mpr fun y h1 h2 ↦ by linarith [h1.out, h2.out]) measurableSet_Ioi
      (hint_phi.mono_set (by rw [hcompl_eq]; exact subset_union_left))
      (hint_phi.mono_set (by rw [hcompl_eq]; exact subset_union_right))]
    have hright := integral_oneDimTorsion_right_sub hs₀ ⟨by linarith, hx1⟩ hε₀ hε₁
    have hleft : ∫ y in Iio (x - ε), oneDimTorsion s y / |x - y| ^ (1 + 2 * s) =
        ∫ z in Ioo (0 : ℝ) M, (max (z ^ 2 + lam * z - 1) 0) ^ s / z := by
      have hpre : Neg.neg ⁻¹' Iio (x - ε) = Ioi (-x + ε) := by
        ext y; simp only [mem_preimage, mem_Iio, mem_Ioi]; constructor <;> intro h <;> linarith
      have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun y : ℝ ↦ oneDimTorsion s y / |x - y| ^ (1 + 2 * s)) (Iio (x - ε))
      rw [hpre] at h; rw [← h, setIntegral_congr_fun measurableSet_Ioi (fun y _ ↦ by
        rw [oneDimTorsion_neg, show x - -y = -(-x - y) by ring, abs_neg])]
      have hrn := integral_oneDimTorsion_right_sub (x := -x) hs₀ ⟨by linarith, by linarith⟩
        hε₀ (by linarith)
      simp only [show √(1 - (-x) ^ 2) = R by simp [R]] at hrn; rw [hrn]
      exact setIntegral_congr_fun measurableSet_Ioo fun z _ ↦ by congr 3; dsimp only [lam]; ring
    rw [hleft, hright, add_comm]
    have him : IntegrableOn (fun z : ℝ ↦ (max (z ^ 2 - lam * z - 1) 0) ^ s / z) (Ioo 0 M) volume :=
      (integrableOn_quad_rpow_div_Ioo (c := -lam) hs₀ hM).congr_fun
        (fun _ _ ↦ by dsimp only; ring_nf) measurableSet_Ioo
    rw [← integral_add him (integrableOn_quad_rpow_div_Ioo hs₀ hM)]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ (add_div _ _ _).symm
  simp_rw [sub_div]; rw [integral_sub hint_const hint_phi, hterm1, hterm2]

/-- Exact 1D power integral writing `(max a 0)^s - (max (a - lam z) 0)^s` and
`(max (a + lam z) 0)^s - (max a 0)^s` as `μ`-integrals on `Ioo 0 lam`. -/
private lemma integral_Ioo_linear_rpow_sub_one {s z lam a : ℝ} (hs₀ : 0 < s) (hz : 0 < z)
    (hlam : 0 < lam) :
    (∫ μ in Ioo (0 : ℝ) lam,
        if 0 < a - μ * z then s * (a - μ * z) ^ (s - 1) else 0) =
      ((max a 0) ^ s - (max (a - lam * z) 0) ^ s) / z ∧
    (∫ μ in Ioo (0 : ℝ) lam,
        if 0 < a + μ * z then s * (a + μ * z) ^ (s - 1) else 0) =
      ((max (a + lam * z) 0) ^ s - (max a 0) ^ s) / z := by
  have hs1 : (-1 : ℝ) < s - 1 := by linarith
  constructor
  · by_cases ha : a ≤ 0
    · rw [setIntegral_congr_fun measurableSet_Ioo (fun _ hμ ↦
            ite_eq_right (fun _ ↦ by linarith [mul_pos hμ.1 hz])),
        integral_zero, max_eq_right ha, max_eq_right (by nlinarith), sub_self, zero_div]
    · push Not at ha
      set μ₁ : ℝ := min lam (a / z)
      have hcut : ∫ μ in Ioo (0 : ℝ) lam,
          (if 0 < a - μ * z then s * (a - μ * z) ^ (s - 1) else 0) =
          ∫ μ in Ioo (0 : ℝ) μ₁, s * (a - μ * z) ^ (s - 1) := by
        rw [← setIntegral_subset_of_zero measurableSet_Ioo measurableSet_Ioo
            (Ioo_subset_Ioo_right (min_le_left _ _))]
        · exact setIntegral_congr_fun measurableSet_Ioo fun μ hμ ↦ ite_eq_left_iff.mpr fun h ↦
            False.elim (h (by
              have := (lt_div_iff₀ hz).mp (hμ.2.trans_le (min_le_right _ _)); linarith))
        · intro μ hμ
          have hge : μ₁ ≤ μ := by by_contra hlt; exact hμ.2 ⟨hμ.1.1, lt_of_not_ge hlt⟩
          have hge' : a / z ≤ μ := by
            rcases le_or_gt lam (a / z) with h | h
            · linarith [hμ.1.2, show μ₁ = lam from min_eq_left h]
            · linarith [show μ₁ = a / z from min_eq_right h.le]
          exact ite_eq_right (fun _ ↦ by have := (div_le_iff₀ hz).mp hge'; linarith)
      rw [hcut, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (lt_min hlam (div_pos ha hz)).le,
        intervalIntegral.integral_const_mul]
      have hcomp := intervalIntegral.integral_comp_sub_mul (a := 0) (b := μ₁) (c := z) (d := a)
        (f := fun t : ℝ ↦ t ^ (s - 1)) hz.ne'
      simp only [mul_zero, sub_zero, smul_eq_mul] at hcomp
      rw [show (∫ μ in (0 : ℝ)..μ₁, (a - μ * z) ^ (s - 1)) =
            z⁻¹ * ∫ t in (a - μ₁ * z)..a, t ^ (s - 1) by simpa [mul_comm] using hcomp,
        integral_rpow (Or.inl hs1), sub_add_cancel]
      have htop : a - μ₁ * z = max (a - lam * z) 0 := by
        dsimp only [μ₁]; rcases le_total lam (a / z) with h | h
        · rw [min_eq_left h, max_eq_left (by have := (le_div_iff₀ hz).mp h; linarith)]
        · rw [min_eq_right h, div_mul_cancel₀ a hz.ne', sub_self,
            max_eq_right (by have := (div_le_iff₀ hz).mp h; linarith)]
      rw [htop, max_eq_left ha.le]; field_simp [hs₀.ne', hz.ne']
  · by_cases ha : a + lam * z ≤ 0
    · rw [setIntegral_congr_fun measurableSet_Ioo (fun _ hμ ↦
            ite_eq_right (fun _ ↦ by nlinarith [hμ.2])),
        integral_zero, max_eq_right ha, max_eq_right (by nlinarith), sub_self, zero_div]
    · push Not at ha
      set μ₀ : ℝ := max 0 (-a / z)
      have hcut : ∫ μ in Ioo (0 : ℝ) lam,
          (if 0 < a + μ * z then s * (a + μ * z) ^ (s - 1) else 0) =
          ∫ μ in Ioo μ₀ lam, s * (a + μ * z) ^ (s - 1) := by
        rw [← setIntegral_subset_of_zero measurableSet_Ioo measurableSet_Ioo
            (Ioo_subset_Ioo_left (le_max_left _ _))]
        · exact setIntegral_congr_fun measurableSet_Ioo fun μ hμ ↦ ite_eq_left_iff.mpr fun h ↦
            False.elim (h (by
              have := (div_lt_iff₀ hz).mp ((le_max_right _ _).trans_lt hμ.1); linarith))
        · intro μ hμ
          have hle : μ ≤ μ₀ := by by_contra hlt; exact hμ.2 ⟨lt_of_not_ge hlt, hμ.1.2⟩
          have hle' : μ ≤ -a / z := by
            rcases le_or_gt (-a / z) 0 with h | h
            · linarith [hμ.1.1, show μ₀ = 0 from max_eq_left h]
            · linarith [show μ₀ = -a / z from max_eq_right h.le]
          exact ite_eq_right (fun _ ↦ by have := (le_div_iff₀ hz).mp hle'; linarith)
      rw [hcut, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (max_lt hlam ((div_lt_iff₀ hz).mpr (by linarith))).le,
        intervalIntegral.integral_const_mul]
      have hcomp := intervalIntegral.integral_comp_mul_add (a := μ₀) (b := lam) (c := z) (d := a)
        (f := fun t : ℝ ↦ t ^ (s - 1)) hz.ne'
      simp only [smul_eq_mul] at hcomp
      rw [show (∫ μ in μ₀..lam, (a + μ * z) ^ (s - 1)) =
            z⁻¹ * ∫ t in (a + μ₀ * z)..(a + lam * z), t ^ (s - 1) by
              simpa [add_comm, mul_comm] using hcomp,
        integral_rpow (Or.inl hs1), sub_add_cancel]
      have hbot : a + μ₀ * z = max a 0 := by
        dsimp only [μ₀]; rcases le_total (-a / z) 0 with h | h
        · rw [max_eq_left h, zero_mul, add_zero,
            max_eq_left (by have := (div_le_iff₀ hz).mp h; linarith)]
        · rw [max_eq_right h, div_mul_cancel₀ (-a) hz.ne', add_neg_cancel,
            max_eq_right (by have := (le_div_iff₀ hz).mp h; linarith)]
      rw [hbot, max_eq_left ha.le]; field_simp [hs₀.ne', hz.ne']

/-- Tonelli swap for the shifted quadratic kernel in Step (c). -/
private lemma tonelli_shifted_quad_Ioo {s lam M σ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hlam : 0 < lam) (hM : 4 * (1 + lam) ≤ M) (hσ : σ = -1 ∨ σ = 1) :
    IntegrableOn (fun μ : ℝ ↦
      ∫ u in Ioo (√(1 + μ ^ 2 / 4)) (M + σ * μ / 2),
        s * (u ^ 2 - (1 + μ ^ 2 / 4)) ^ (s - 1)) (Ioo (0 : ℝ) lam) volume ∧
    (∫ z in Ioo (0 : ℝ) M, ∫ μ in Ioo (0 : ℝ) lam,
      if 0 < z ^ 2 + σ * μ * z - 1 then s * (z ^ 2 + σ * μ * z - 1) ^ (s - 1) else 0) =
    ∫ μ in Ioo (0 : ℝ) lam, ∫ u in Ioo (√(1 + μ ^ 2 / 4)) (M + σ * μ / 2),
      s * (u ^ 2 - (1 + μ ^ 2 / 4)) ^ (s - 1) := by
  let F : ℝ × ℝ → ℝ := fun p ↦
    if 0 < p.1 ^ 2 + σ * p.2 * p.1 - 1 then s * (p.1 ^ 2 + σ * p.2 * p.1 - 1) ^ (s - 1) else 0
  have hF_nn : ∀ p, 0 ≤ F p := fun p ↦ by
    dsimp only [F]; split_ifs with h
    · exact mul_nonneg hs₀.le (Real.rpow_nonneg h.le _)
    · exact le_rfl
  have hF_meas : Measurable F := by
    have hq : Measurable (fun p : ℝ × ℝ ↦ p.1 ^ 2 + σ * p.2 * p.1 - 1) := by fun_prop
    exact Measurable.ite (measurableSet_lt measurable_const hq)
      (measurable_const.mul (hq.pow_const _)) measurable_const
  have hinner : ∀ μ ∈ Ioo (0 : ℝ) lam,
      IntegrableOn (fun z : ℝ ↦ F (z, μ)) (Ioo (0 : ℝ) M) volume ∧
      (∫ z in Ioo (0 : ℝ) M, F (z, μ)) =
        ∫ u in Ioo (√(1 + μ ^ 2 / 4)) (M + σ * μ / 2),
          s * (u ^ 2 - (1 + μ ^ 2 / 4)) ^ (s - 1) := fun μ hμ ↦ by
    set r := √(1 + μ ^ 2 / 4)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr2 : r ^ 2 = 1 + μ ^ 2 / 4 := Real.sq_sqrt (by positivity)
    have hr_le : r ≤ 1 + μ / 2 := Real.sqrt_le_iff.mpr ⟨by linarith [hμ.1], by nlinarith [hμ.1]⟩
    have hr_lt_hi : r < M + σ * μ / 2 := by rcases hσ with rfl | rfl <;> linarith [hμ.1, hμ.2]
    have hr_gt_lo : σ * μ / 2 < r := by
      rcases hσ with rfl | rfl <;> [linarith [hμ.1, hr_pos]; nlinarith [hr2, hr_pos]]
    have hshift : ∀ z : ℝ, z ^ 2 + σ * μ * z - 1 = (z + σ * μ / 2) ^ 2 - r ^ 2 := fun z ↦ by
      rcases hσ with rfl | rfl <;> (rw [hr2]; ring)
    let G : ℝ → ℝ := fun u ↦ if 0 < u ^ 2 - r ^ 2 then s * (u ^ 2 - r ^ 2) ^ (s - 1) else 0
    have hG0 : ∀ u ∈ Ioo (σ * μ / 2) (M + σ * μ / 2) \ Ioo r (M + σ * μ / 2), G u = 0 :=
      fun u hu ↦ by
        have hu_le : u ≤ r := by by_contra hlt; exact hu.2 ⟨lt_of_not_ge hlt, hu.1.2⟩
        have hu_gt : -r < u := by
          rcases hσ with rfl | rfl <;> [nlinarith [hr2, hr_pos, hu.1.1];
            linarith [hr_pos, hμ.1, hu.1.1]]
        exact ite_eq_right (fun _ ↦ by nlinarith)
    have hG_int : IntegrableOn G (Ioo (σ * μ / 2) (M + σ * μ / 2)) volume := by
      rw [← union_sdiff_cancel (Ioo_subset_Ioo_left hr_gt_lo.le)]
      exact IntegrableOn.union
        ((integrableOn_rpow_sq_sub_sq hs₀ hs₁ hr_pos hr_lt_hi).congr_fun (fun u hu ↦
          (ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by nlinarith [hu.1])))).symm)
          measurableSet_Ioo)
        (integrableOn_zero.congr_fun (fun u hu ↦ (hG0 u hu).symm)
          (measurableSet_Ioo.diff measurableSet_Ioo))
    have hmp := measurePreserving_add_right (volume : Measure ℝ) (σ * μ / 2)
    have hpre : (fun z : ℝ ↦ z + σ * μ / 2) ⁻¹' Ioo (σ * μ / 2) (M + σ * μ / 2) = Ioo 0 M := by
      ext z; simp only [mem_preimage, mem_Ioo]
      constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    have hF_int : IntegrableOn (fun z : ℝ ↦ F (z, μ)) (Ioo 0 M) volume := by
      have h1 := (hmp.integrableOn_comp_preimage
        (MeasurableEquiv.addRight (σ * μ / 2)).measurableEmbedding).mpr hG_int
      rw [hpre] at h1
      exact h1.congr_fun (fun z _ ↦ by dsimp only [Function.comp_apply, F, G]; rw [hshift])
        measurableSet_Ioo
    refine ⟨hF_int, ?_⟩
    have heq1 := hmp.setIntegral_preimage_emb
      (MeasurableEquiv.addRight (σ * μ / 2)).measurableEmbedding G (Ioo (σ * μ / 2) (M + σ * μ / 2))
    rw [hpre] at heq1
    have hFG : ∀ z ∈ Ioo (0 : ℝ) M, F (z, μ) = G (z + σ * μ / 2) := fun z _ ↦ by
      dsimp only [F, G]; rw [hshift]
    rw [setIntegral_congr_fun measurableSet_Ioo hFG, heq1,
      ← setIntegral_subset_of_zero measurableSet_Ioo measurableSet_Ioo
        (Ioo_subset_Ioo_left hr_gt_lo.le) hG0]
    exact setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      dsimp only [G]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by nlinarith [hu.1]))), hr2]
  have hprod : Integrable F ((volume.restrict (Ioo (0 : ℝ) M)).prod
      (volume.restrict (Ioo (0 : ℝ) lam))) := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hF_meas.eNorm.aemeasurable]
    have hle : ∀ μ ∈ Ioo (0 : ℝ) lam,
        (∫⁻ z in Ioo (0 : ℝ) M, ‖F (z, μ)‖ₑ) ≤ ENNReal.ofReal ((M + lam) ^ s) := fun μ hμ ↦ by
      set r := √(1 + μ ^ 2 / 4)
      have hr_ge1 : 1 ≤ r := Real.one_le_sqrt.mpr (by linarith [sq_nonneg μ])
      have hr2 : r ^ 2 = 1 + μ ^ 2 / 4 := Real.sq_sqrt (by positivity)
      have hr_lt : r < M + σ * μ / 2 := by
        have : r ≤ 1 + μ / 2 := Real.sqrt_le_iff.mpr ⟨by linarith [hμ.1], by nlinarith [hμ.1]⟩
        rcases hσ with rfl | rfl <;> linarith [hμ.1, hμ.2]
      rw [lintegral_congr (fun z ↦ Real.eNorm_eq_ofReal (hF_nn _)),
        ← ofReal_integral_eq_lintegral_ofReal (hinner μ hμ).1 (.of_forall fun z ↦ hF_nn _),
        (hinner μ hμ).2]
      refine ENNReal.ofReal_le_ofReal ?_
      have hi : IntegrableOn (fun u : ℝ ↦ s * (u ^ 2 - (1 + μ ^ 2 / 4)) ^ (s - 1))
          (Ioo r (M + σ * μ / 2)) volume := by
        simpa only [hr2] using
          integrableOn_rpow_sq_sub_sq hs₀ hs₁ (zero_lt_one.trans_le hr_ge1) hr_lt
      have hdu := integral_rpow_sub_const_Ioo hs₀ hr_lt
      calc ∫ u in Ioo r (M + σ * μ / 2), s * (u ^ 2 - (1 + μ ^ 2 / 4)) ^ (s - 1)
          ≤ ∫ u in Ioo r (M + σ * μ / 2), s * (u - r) ^ (s - 1) := by
            refine setIntegral_mono_on hi hdu.1 measurableSet_Ioo fun u hu ↦
              mul_le_mul_of_nonneg_left ?_ hs₀.le
            rw [← hr2]
            exact Real.rpow_le_rpow_of_nonpos (by linarith [hu.1])
              (by nlinarith [hu.1, hr_ge1]) (by linarith)
        _ = (M + σ * μ / 2 - r) ^ s := hdu.2
        _ ≤ (M + lam) ^ s := Real.rpow_le_rpow (by linarith)
            (by rcases hσ with rfl | rfl <;> linarith [hμ.1, hμ.2]) hs₀.le
    calc (∫⁻ μ in Ioo (0 : ℝ) lam, ∫⁻ z in Ioo (0 : ℝ) M, ‖F (z, μ)‖ₑ)
        ≤ ∫⁻ _ in Ioo (0 : ℝ) lam, ENNReal.ofReal ((M + lam) ^ s) :=
          setLIntegral_mono_ae (by measurability) (.of_forall hle)
      _ < ⊤ := by
          rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top
  have hmarg : IntegrableOn (fun μ : ℝ ↦ ∫ z in Ioo (0 : ℝ) M, F (z, μ)) (Ioo (0 : ℝ) lam) volume :=
    hprod.integral_prod_right
  refine ⟨hmarg.congr_fun (fun μ hμ ↦ (hinner μ hμ).2) measurableSet_Ioo, ?_⟩
  rw [integral_integral_swap hprod]
  exact setIntegral_congr_fun measurableSet_Ioo fun μ hμ ↦ (hinner μ hμ).2

/-- Step (c): the `lam`-dependence in `G M lam` vanishes as `M → ∞`. -/
private lemma tendsto_G_sub_G_zero {s lam : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hlam : 0 ≤ lam) :
    Tendsto (fun M : ℝ ↦
        (∫ z in Ioo (0 : ℝ) M,
          ((max (z ^ 2 - 1) 0) ^ s - (max (z ^ 2 - lam * z - 1) 0) ^ s) / z) -
        (∫ z in Ioo (0 : ℝ) M,
          ((max (z ^ 2 + lam * z - 1) 0) ^ s - (max (z ^ 2 - 1) 0) ^ s) / z))
      atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp
  have hbound : Tendsto (fun M : ℝ ↦ -(s * lam ^ 2 * (M / 2) ^ (2 * s - 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ ↦ (M / 2) ^ (2 * s - 2)) atTop (𝓝 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < 2 - 2 * s)).comp
        (tendsto_id.atTop_div_const two_pos)).congr fun M ↦ by
        dsimp only [Function.comp_apply, id_eq]; congr 1; ring
    simpa using (h1.const_mul (s * lam ^ 2)).neg
  have hboth : ∀ᶠ M in atTop,
      -(s * lam ^ 2 * (M / 2) ^ (2 * s - 2)) ≤
        (∫ z in Ioo (0 : ℝ) M,
          ((max (z ^ 2 - 1) 0) ^ s - (max (z ^ 2 - lam * z - 1) 0) ^ s) / z) -
        (∫ z in Ioo (0 : ℝ) M,
          ((max (z ^ 2 + lam * z - 1) 0) ^ s - (max (z ^ 2 - 1) 0) ^ s) / z) ∧
      (∫ z in Ioo (0 : ℝ) M,
        ((max (z ^ 2 - 1) 0) ^ s - (max (z ^ 2 - lam * z - 1) 0) ^ s) / z) -
      (∫ z in Ioo (0 : ℝ) M,
        ((max (z ^ 2 + lam * z - 1) 0) ^ s - (max (z ^ 2 - 1) 0) ^ s) / z) ≤ 0 := by
    filter_upwards [eventually_ge_atTop (4 * (1 + lam))] with M hM
    have hTm := tonelli_shifted_quad_Ioo hs₀ hs₁ hlam_pos hM (Or.inl rfl)
    have hTp := tonelli_shifted_quad_Ioo hs₀ hs₁ hlam_pos hM (Or.inr rfl)
    have hlo : IntegrableOn (fun μ : ℝ ↦
        ∫ u in Ioo (√(1 + μ ^ 2 / 4)) (M - μ / 2), s * (u ^ 2 - (1 + μ ^ 2 / 4)) ^ (s - 1))
        (Ioo (0 : ℝ) lam) volume :=
      hTm.1.congr_fun
        (fun μ _ ↦ by dsimp only; rw [show M + (-1 : ℝ) * μ / 2 = M - μ / 2 by ring])
        measurableSet_Ioo
    have hhi : IntegrableOn (fun μ : ℝ ↦
        ∫ u in Ioo (√(1 + μ ^ 2 / 4)) (M + μ / 2), s * (u ^ 2 - (1 + μ ^ 2 / 4)) ^ (s - 1))
        (Ioo (0 : ℝ) lam) volume :=
      hTp.1.congr_fun (fun _ _ ↦ by dsimp only; rw [one_mul]) measurableSet_Ioo
    have hKm : (∫ z in Ioo (0 : ℝ) M,
        ((max (z ^ 2 - 1) 0) ^ s - (max (z ^ 2 - lam * z - 1) 0) ^ s) / z) =
        ∫ μ in Ioo (0 : ℝ) lam, ∫ u in Ioo (√(1 + μ ^ 2 / 4)) (M - μ / 2),
          s * (u ^ 2 - (1 + μ ^ 2 / 4)) ^ (s - 1) := by
      have heq : (∫ z in Ioo (0 : ℝ) M,
          ((max (z ^ 2 - 1) 0) ^ s - (max (z ^ 2 - lam * z - 1) 0) ^ s) / z) =
          ∫ z in Ioo (0 : ℝ) M, ∫ μ in Ioo (0 : ℝ) lam,
            if 0 < z ^ 2 + (-1 : ℝ) * μ * z - 1 then
              s * (z ^ 2 + (-1 : ℝ) * μ * z - 1) ^ (s - 1) else 0 :=
        setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ by
          have h := (integral_Ioo_linear_rpow_sub_one (a := z ^ 2 - 1) hs₀ hz.1 hlam_pos).1
          rw [show z ^ 2 - 1 - lam * z = z ^ 2 - lam * z - 1 by ring] at h; rw [← h]
          exact setIntegral_congr_fun measurableSet_Ioo fun μ _ ↦ by
            rw [show z ^ 2 - 1 - μ * z = z ^ 2 + (-1 : ℝ) * μ * z - 1 by ring]
      rw [heq, hTm.2]
      exact setIntegral_congr_fun measurableSet_Ioo fun μ _ ↦ by
        rw [show M + (-1 : ℝ) * μ / 2 = M - μ / 2 by ring]
    have hKp : (∫ z in Ioo (0 : ℝ) M,
        ((max (z ^ 2 + lam * z - 1) 0) ^ s - (max (z ^ 2 - 1) 0) ^ s) / z) =
        ∫ μ in Ioo (0 : ℝ) lam, ∫ u in Ioo (√(1 + μ ^ 2 / 4)) (M + μ / 2),
          s * (u ^ 2 - (1 + μ ^ 2 / 4)) ^ (s - 1) := by
      have heq : (∫ z in Ioo (0 : ℝ) M,
          ((max (z ^ 2 + lam * z - 1) 0) ^ s - (max (z ^ 2 - 1) 0) ^ s) / z) =
          ∫ z in Ioo (0 : ℝ) M, ∫ μ in Ioo (0 : ℝ) lam,
            if 0 < z ^ 2 + (1 : ℝ) * μ * z - 1 then
              s * (z ^ 2 + (1 : ℝ) * μ * z - 1) ^ (s - 1) else 0 :=
        setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ by
          have h := (integral_Ioo_linear_rpow_sub_one (a := z ^ 2 - 1) hs₀ hz.1 hlam_pos).2
          rw [show z ^ 2 - 1 + lam * z = z ^ 2 + lam * z - 1 by ring] at h; rw [← h]
          exact setIntegral_congr_fun measurableSet_Ioo fun μ _ ↦ by
            rw [show z ^ 2 - 1 + μ * z = z ^ 2 + (1 : ℝ) * μ * z - 1 by ring]
      rw [heq, hTp.2]
      exact setIntegral_congr_fun measurableSet_Ioo fun μ _ ↦ by rw [one_mul]
    rw [hKm, hKp]
    have hmu : ∀ μ ∈ Ioo (0 : ℝ) lam,
        let d := (∫ u in Ioo (√(1 + μ ^ 2 / 4)) (M + μ / 2),
          s * (u ^ 2 - (1 + μ ^ 2 / 4)) ^ (s - 1)) -
          ∫ u in Ioo (√(1 + μ ^ 2 / 4)) (M - μ / 2), s * (u ^ 2 - (1 + μ ^ 2 / 4)) ^ (s - 1)
        0 ≤ d ∧ d ≤ s * lam * (M / 2) ^ (2 * s - 2) := fun μ hμ ↦ by
      set r := √(1 + μ ^ 2 / 4)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hr2 : r ^ 2 = 1 + μ ^ 2 / 4 := Real.sq_sqrt (by positivity)
      have hr_le : r ≤ 1 + μ / 2 := Real.sqrt_le_iff.mpr ⟨by linarith [hμ.1], by nlinarith [hμ.1]⟩
      have hlt1 : r < M - μ / 2 := by linarith [hμ.1, hμ.2]
      have hlt2 : M - μ / 2 < M + μ / 2 := by linarith [hμ.1]
      have hi : IntegrableOn (fun u : ℝ ↦ s * (u ^ 2 - (1 + μ ^ 2 / 4)) ^ (s - 1))
          (Ioo r (M + μ / 2)) volume := by
        simpa only [hr2] using integrableOn_rpow_sq_sub_sq hs₀ hs₁ hr_pos (hlt1.trans hlt2)
      have hdiff : (∫ u in Ioo r (M + μ / 2), s * (u ^ 2 - (1 + μ ^ 2 / 4)) ^ (s - 1)) -
          (∫ u in Ioo r (M - μ / 2), s * (u ^ 2 - (1 + μ ^ 2 / 4)) ^ (s - 1)) =
          ∫ u in Ioo (M - μ / 2) (M + μ / 2), s * (u ^ 2 - (1 + μ ^ 2 / 4)) ^ (s - 1) := by
        have hsp : ∫ u in Ioo r (M + μ / 2), s * (u ^ 2 - (1 + μ ^ 2 / 4)) ^ (s - 1) =
            (∫ u in Ioo r (M - μ / 2), s * (u ^ 2 - (1 + μ ^ 2 / 4)) ^ (s - 1)) +
            ∫ u in Ioo (M - μ / 2) (M + μ / 2), s * (u ^ 2 - (1 + μ ^ 2 / 4)) ^ (s - 1) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
            ← integral_Ioc_eq_integral_Ioo,
            ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
              ((hi.mono_set (Ioo_subset_Ioo_right hlt2.le)).congr_set_ae Ioo_ae_eq_Ioc.symm)
              ((hi.mono_set (Ioo_subset_Ioo_left hlt1.le)).congr_set_ae Ioo_ae_eq_Ioc.symm),
            Ioc_union_Ioc_eq_Ioc hlt1.le hlt2.le]
        linarith
      have hge : ∀ u ∈ Icc (M - μ / 2) (M + μ / 2), (M / 2) ^ 2 ≤ u ^ 2 - (1 + μ ^ 2 / 4) := by
        intro u hu
        have : 1 + μ ^ 2 / 4 ≤ (1 + lam) ^ 2 := by nlinarith [hμ.1, hμ.2]
        nlinarith [hu.1, hμ.1, hμ.2]
      dsimp only; rw [hdiff]
      refine ⟨setIntegral_nonneg measurableSet_Ioo fun u hu ↦ mul_nonneg hs₀.le
          (Real.rpow_nonneg
            (by linarith [hge u (Ioo_subset_Icc_self hu), sq_nonneg (M / 2)]) _), ?_⟩
      have hcont : ContinuousOn (fun u : ℝ ↦ s * (u ^ 2 - (1 + μ ^ 2 / 4)) ^ (s - 1))
          (Icc (M - μ / 2) (M + μ / 2)) :=
        ContinuousOn.mul continuousOn_const (((continuous_id.pow 2).sub
          continuous_const).continuousOn.rpow_const fun u hu ↦ Or.inl (by
            change u ^ 2 - (1 + μ ^ 2 / 4) ≠ 0
            linarith [hge u hu, sq_pos_of_pos (by linarith : 0 < M / 2)]))
      have hm := setIntegral_mono_on (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (integrableOn_const (μ := volume) (C := s * (M / 2) ^ (2 * s - 2))
          (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun u hu ↦ by
          refine mul_le_mul_of_nonneg_left ?_ hs₀.le
          calc (u ^ 2 - (1 + μ ^ 2 / 4)) ^ (s - 1)
              ≤ ((M / 2) ^ 2) ^ (s - 1) := Real.rpow_le_rpow_of_nonpos
                (sq_pos_of_pos (by linarith)) (hge u (Ioo_subset_Icc_self hu)) (by linarith)
            _ = (M / 2) ^ (2 * s - 2) := by
                rw [← Real.rpow_two, ← Real.rpow_mul (by linarith)]; congr 1; ring
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
        show M + μ / 2 - (M - μ / 2) = μ by ring, ENNReal.toReal_ofReal hμ.1.le] at hm
      exact hm.trans ((mul_le_mul_of_nonneg_right hμ.2.le
        (mul_nonneg hs₀.le (Real.rpow_nonneg (by linarith) _))).trans_eq (by ring))
    have hnn : 0 ≤ (∫ μ in Ioo (0 : ℝ) lam, ∫ u in Ioo (√(1 + μ ^ 2 / 4)) (M + μ / 2),
        s * (u ^ 2 - (1 + μ ^ 2 / 4)) ^ (s - 1)) -
        ∫ μ in Ioo (0 : ℝ) lam, ∫ u in Ioo (√(1 + μ ^ 2 / 4)) (M - μ / 2),
        s * (u ^ 2 - (1 + μ ^ 2 / 4)) ^ (s - 1) := by
      rw [← integral_sub hhi hlo]
      exact setIntegral_nonneg measurableSet_Ioo fun μ hμ ↦ (hmu μ hμ).1
    have hle : (∫ μ in Ioo (0 : ℝ) lam, ∫ u in Ioo (√(1 + μ ^ 2 / 4)) (M + μ / 2),
        s * (u ^ 2 - (1 + μ ^ 2 / 4)) ^ (s - 1)) -
        ∫ μ in Ioo (0 : ℝ) lam, ∫ u in Ioo (√(1 + μ ^ 2 / 4)) (M - μ / 2),
        s * (u ^ 2 - (1 + μ ^ 2 / 4)) ^ (s - 1) ≤ s * lam ^ 2 * (M / 2) ^ (2 * s - 2) := by
      rw [← integral_sub hhi hlo]
      have hm := setIntegral_mono_on (hhi.sub hlo)
        (integrableOn_const (μ := volume) (C := s * lam * (M / 2) ^ (2 * s - 2))
          (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo fun μ hμ ↦ (hmu μ hμ).2
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hlam_pos.le] at hm
      exact hm.trans_eq (by ring)
    exact ⟨by linarith, by linarith⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hbound tendsto_const_nhds
    (hboth.mono fun _ h ↦ h.1) (hboth.mono fun _ h ↦ h.2)

/-- Step (d): limit of the symmetric truncated integral `G M 0` as `M → ∞`. -/
private lemma tendsto_G_zero {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    Tendsto (fun M : ℝ ↦
        M ^ (2 * s) / s - ∫ z in Ioo (0 : ℝ) M, (2 * (max (z ^ 2 - 1) 0) ^ s) / z)
      atTop (𝓝 (Real.pi / Real.sin (Real.pi * s))) := by
  have hbeta_int : IntegrableOn (fun t : ℝ ↦ t ^ (-s) * (1 - t) ^ (s - 1))
      (Ioo (0 : ℝ) 1) volume :=
    ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 1 - s) (b := s)).mpr
      ⟨sub_pos.mpr hs₁, hs₀⟩).congr_fun
      (fun _ _ ↦ by dsimp only; rw [show (1 - s) - 1 = -s by ring]) measurableSet_Ioo
  have hbeta_val : ∫ t in Ioo (0 : ℝ) 1, t ^ (-s) * (1 - t) ^ (s - 1) =
      Real.pi / Real.sin (Real.pi * s) := by
    have h := TauCeti.integral_rpow_mul_one_sub_rpow (a := 1 - s) (b := s) (sub_pos.mpr hs₁) hs₀
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ProbabilityTheory.beta, show (1 - s) + s = 1 by ring, Real.Gamma_one, div_one, mul_comm,
      Real.Gamma_mul_Gamma_one_sub] at h
    rw [← h]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [show (1 - s) - 1 = -s by ring]
  have hM2_lim : Tendsto (fun M : ℝ ↦ M ^ (-(2 : ℝ))) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_rpow_neg_atTop two_pos,
      (eventually_gt_atTop (0 : ℝ)).mono fun _ hM ↦ Real.rpow_pos_of_pos hM _⟩
  have hrem_lim : Tendsto (fun M : ℝ ↦
      (1 / s) * (1 - (1 - M ^ (-(2 : ℝ))) ^ s) * (M ^ (-(2 : ℝ))) ^ (-s)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun M : ℝ ↦ (1 / s) * (M ^ (-(2 : ℝ))) ^ (1 - s)) atTop (𝓝 0) := by
      have hc := (Real.continuousAt_rpow_const 0 (1 - s) (Or.inr (sub_pos.mpr hs₁).le)).tendsto
      rw [Real.zero_rpow (sub_pos.mpr hs₁).ne'] at hc
      simpa using ((hc.mono_left nhdsWithin_le_nhds).comp hM2_lim).const_mul (1 / s)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with M hM
      have ha_pos : 0 < M ^ (-(2 : ℝ)) := Real.rpow_pos_of_pos (zero_lt_one.trans hM) _
      have ha_lt1 : M ^ (-(2 : ℝ)) < 1 := by
        rw [Real.rpow_neg (zero_lt_one.trans hM).le, Real.rpow_two]
        exact inv_lt_one_of_one_lt₀ (by nlinarith)
      have := Real.rpow_le_one (by linarith : 0 ≤ 1 - M ^ (-(2 : ℝ))) (by linarith) hs₀.le
      exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.rpow_nonneg ha_pos.le _)
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with M hM
      set a := M ^ (-(2 : ℝ))
      have ha_pos : 0 < a := Real.rpow_pos_of_pos (zero_lt_one.trans hM) _
      have ha_lt1 : a < 1 := by
        dsimp only [a]; rw [Real.rpow_neg (zero_lt_one.trans hM).le, Real.rpow_two]
        exact inv_lt_one_of_one_lt₀ (by nlinarith)
      have hconc : 1 - a ≤ (1 - a) ^ s := by
        simpa using Real.rpow_le_rpow_of_exponent_ge (by linarith : 0 < 1 - a)
          (by linarith : 1 - a ≤ 1) hs₁.le
      calc (1 / s) * (1 - (1 - a) ^ s) * a ^ (-s)
          ≤ (1 / s) * a * a ^ (-s) := by gcongr; linarith
        _ = (1 / s) * (a ^ (1 : ℝ) * a ^ (-s)) := by rw [Real.rpow_one]; ring
        _ = (1 / s) * a ^ (1 - s) := by
            rw [← Real.rpow_add ha_pos, show (1 : ℝ) + -s = 1 - s by ring]
  have hint_lim : Tendsto (fun M : ℝ ↦
      ∫ t in Ioo (M ^ (-(2 : ℝ))) 1, t ^ (-s) * (1 - t) ^ (s - 1))
      atTop (𝓝 (Real.pi / Real.sin (Real.pi * s))) := by
    rw [← hbeta_val]
    have hdom := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioo (0 : ℝ) 1)) (l := atTop)
      (F := fun M t ↦ (Ioo (M ^ (-(2 : ℝ))) 1).indicator (fun τ ↦ τ ^ (-s) * (1 - τ) ^ (s - 1)) t)
      (f := fun t ↦ t ^ (-s) * (1 - t) ^ (s - 1))
      (bound := fun t ↦ ‖t ^ (-s) * (1 - t) ^ (s - 1)‖)
      (.of_forall fun _ ↦ hbeta_int.aestronglyMeasurable.indicator measurableSet_Ioo)
      (.of_forall fun _ ↦ .of_forall fun t ↦ by
        rw [norm_indicator_eq_indicator_norm]; exact indicator_le_self' (fun _ _ ↦ norm_nonneg _) t)
      hbeta_int.norm
      ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun t ht ↦
        tendsto_const_nhds.congr'
          (((tendsto_rpow_neg_atTop two_pos).eventually (gt_mem_nhds ht.1)).mono fun M hM ↦
            (indicator_of_mem (⟨hM, ht.2⟩ : t ∈ Ioo (M ^ (-(2 : ℝ))) 1)
              (fun τ : ℝ ↦ τ ^ (-s) * (1 - τ) ^ (s - 1))).symm)))
    refine hdom.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun M hM ↦ ?_)
    rw [setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioo_left (Real.rpow_pos_of_pos (zero_lt_one.trans hM) _).le)]
  have hsum := hrem_lim.add hint_lim
  rw [zero_add] at hsum
  refine hsum.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun M hM ↦ ?_)
  have hM_pos : 0 < M := zero_lt_one.trans hM
  set a : ℝ := M ^ (-(2 : ℝ))
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hM_pos _
  have ha_lt1 : a < 1 := by
    dsimp only [a]; rw [Real.rpow_neg hM_pos.le, Real.rpow_two]
    exact inv_lt_one_of_one_lt₀ (by nlinarith)
  have hcut_z : ∫ z in Ioo (0 : ℝ) M, (2 * (max (z ^ 2 - 1) 0) ^ s) / z =
      2 * ∫ z in Ioo (1 : ℝ) M, (z ^ 2 - 1) ^ s / z := by
    rw [← setIntegral_subset_of_zero measurableSet_Ioo measurableSet_Ioo
        (Ioo_subset_Ioo_left zero_le_one)]
    · rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ by
        rw [max_eq_left (by nlinarith [hz.1]), mul_div_assoc]
    · intro z hz
      have hz1 : z ≤ 1 := by by_contra hlt; exact hz.2 ⟨lt_of_not_ge hlt, hz.1.2⟩
      rw [max_eq_right (by nlinarith [hz.1.1]), Real.zero_rpow hs₀.ne', mul_zero, zero_div]
  have hpow_z : M ^ (2 * s) / s = 1 / s + 2 * ∫ z in Ioo (1 : ℝ) M, z ^ (2 * s - 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hM.le,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow]
    field_simp [hs₀.ne']; ring
  have hcombine_z : M ^ (2 * s) / s - ∫ z in Ioo (0 : ℝ) M, (2 * (max (z ^ 2 - 1) 0) ^ s) / z =
      1 / s + 2 * ∫ z in Ioo (1 : ℝ) M, (z ^ (2 * s) - (z ^ 2 - 1) ^ s) / z := by
    have hz1 : IntegrableOn (fun z : ℝ ↦ z ^ (2 * s - 1)) (Ioo (1 : ℝ) M) volume :=
      (ContinuousOn.rpow_const continuousOn_id fun z (hz : z ∈ Icc 1 M) ↦
        Or.inl (zero_lt_one.trans_le hz.1).ne').integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hz2 : IntegrableOn (fun z : ℝ ↦ (z ^ 2 - 1) ^ s / z) (Ioo (1 : ℝ) M) volume :=
      (ContinuousOn.div (((continuous_id.pow 2).sub continuous_const).continuousOn.rpow_const
        fun _ _ ↦ Or.inr hs₀.le) continuousOn_id fun z (hz : z ∈ Icc 1 M) ↦
          (zero_lt_one.trans_le hz.1).ne').integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [hcut_z, hpow_z, show 1 / s + 2 * (∫ z in Ioo (1 : ℝ) M, z ^ (2 * s - 1)) -
        2 * (∫ z in Ioo (1 : ℝ) M, (z ^ 2 - 1) ^ s / z) =
        1 / s + 2 * ((∫ z in Ioo (1 : ℝ) M, z ^ (2 * s - 1)) -
          ∫ z in Ioo (1 : ℝ) M, (z ^ 2 - 1) ^ s / z) by ring, ← integral_sub hz1 hz2]
    congr 2
    exact setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ by
      rw [sub_div, show z ^ (2 * s) / z = z ^ (2 * s - 1) by
        rw [Real.rpow_sub (zero_lt_one.trans hz.1), Real.rpow_one]]
  let g : ℝ → ℝ := fun t ↦ t ^ (-(1 / 2 : ℝ))
  have hg_img : g '' Ioo a 1 = Ioo (1 : ℝ) M := by
    ext z; simp only [mem_image, mem_Ioo, g]; constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have h1 : (1 : ℝ) < t ^ (-(1 / 2 : ℝ)) := by
        simpa using Real.rpow_lt_rpow_of_neg (ha_pos.trans ht1) ht2 (by norm_num : -(1 / 2 : ℝ) < 0)
      have h2 : t ^ (-(1 / 2 : ℝ)) < M := by
        have := Real.rpow_lt_rpow_of_neg ha_pos ht1 (by norm_num : -(1 / 2 : ℝ) < 0)
        have hae : a ^ (-(1 / 2 : ℝ)) = M := by
          dsimp only [a]; rw [← Real.rpow_mul hM_pos.le]; norm_num
        rwa [hae] at this
      exact ⟨h1, h2⟩
    · rintro ⟨hz1, hz2⟩
      refine ⟨z ^ (-(2 : ℝ)), ⟨Real.rpow_lt_rpow_of_neg (zero_lt_one.trans hz1) hz2
          (by norm_num : -(2 : ℝ) < 0),
        by simpa using Real.rpow_lt_rpow_of_neg zero_lt_one hz1 (by norm_num : -(2 : ℝ) < 0)⟩, ?_⟩
      rw [← Real.rpow_mul (zero_lt_one.trans hz1).le]; norm_num
  have hg_inj : InjOn g (Ioo a 1) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    dsimp only [g] at heq
    have h := congrArg (fun x : ℝ ↦ x ^ (-(2 : ℝ))) heq
    have h1 := (ha_pos.trans ht₁.1).le; have h2 := (ha_pos.trans ht₂.1).le
    simp only [← Real.rpow_mul h1, ← Real.rpow_mul h2] at h; norm_num at h; exact h
  have hg_deriv : ∀ t ∈ Ioo a 1,
      HasDerivWithinAt g (-(1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ))) (Ioo a 1) t := fun t ht ↦ by
    have hd := Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (x := t)
      (Or.inl (ha_pos.trans ht.1).ne')
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num] at hd; exact hd.hasDerivWithinAt
  have hsub_t : 2 * ∫ z in Ioo (1 : ℝ) M, (z ^ (2 * s) - (z ^ 2 - 1) ^ s) / z =
      ∫ t in Ioo a 1, (1 - (1 - t) ^ s) * t ^ (-s - 1) := by
    rw [← hg_img, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hg_deriv hg_inj,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht_pos : 0 < t := ha_pos.trans ht.1
    rw [smul_eq_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_pos (Real.rpow_pos_of_pos ht_pos _)]
    dsimp only [g]
    have hgt2 : (t ^ (-(1 / 2 : ℝ))) ^ 2 = t⁻¹ := by
      rw [← Real.rpow_two, ← Real.rpow_mul ht_pos.le, show -(1 / 2 : ℝ) * 2 = -1 by norm_num,
        Real.rpow_neg_one]
    rw [show (t ^ (-(1 / 2 : ℝ))) ^ (2 * s) = t ^ (-s) by
          rw [← Real.rpow_mul ht_pos.le]; congr 1; ring,
      show (t ^ (-(1 / 2 : ℝ))) ^ 2 - 1 = t⁻¹ * (1 - t) by rw [hgt2]; field_simp [ht_pos.ne'],
      Real.mul_rpow (inv_pos.mpr ht_pos).le (sub_pos.mpr ht.2).le, Real.inv_rpow ht_pos.le,
      ← Real.rpow_neg ht_pos.le]
    have hcomb : t ^ (-(3 / 2 : ℝ)) / t ^ (-(1 / 2 : ℝ)) = t ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_sub ht_pos]; congr 1; norm_num
    calc 2 * (1 / 2 * t ^ (-(3 / 2 : ℝ)) *
            ((t ^ (-s) - t ^ (-s) * (1 - t) ^ s) / t ^ (-(1 / 2 : ℝ))))
        = (t ^ (-(3 / 2 : ℝ)) / t ^ (-(1 / 2 : ℝ))) * (t ^ (-s) * (1 - (1 - t) ^ s)) := by ring
      _ = (1 - (1 - t) ^ s) * (t ^ (-s) * t ^ (-(1 : ℝ))) := by rw [hcomb]; ring
      _ = (1 - (1 - t) ^ s) * t ^ (-s - 1) := by
          rw [← Real.rpow_add ht_pos, show -s + -(1 : ℝ) = -s - 1 by ring]
  let u : ℝ → ℝ := fun t ↦ 1 - (1 - t) ^ s
  let u' : ℝ → ℝ := fun t ↦ s * (1 - t) ^ (s - 1)
  let v : ℝ → ℝ := fun t ↦ -(1 / s) * t ^ (-s)
  let v' : ℝ → ℝ := fun t ↦ t ^ (-s - 1)
  have hu'_int : IntervalIntegrable u' volume a 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha_lt1.le]
    have h0 : IntegrableOn (fun τ : ℝ ↦ τ ^ (s - 1)) (Ioo 0 (1 - a)) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff (by linarith)).mpr (by linarith)
    have hmp : MeasurePreserving (fun t : ℝ ↦ 1 - t) volume volume := by
      have hc := (measurePreserving_add_left (volume : Measure ℝ) (1 : ℝ)).comp
        (Measure.measurePreserving_neg volume)
      simpa [Function.comp_def, sub_eq_add_neg] using hc
    have hpre : (fun t : ℝ ↦ 1 - t) ⁻¹' Ioo 0 (1 - a) = Ioo a 1 := by
      ext t; simp only [mem_preimage, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have h1 := (hmp.integrableOn_comp_preimage
      (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding).mpr h0
    rw [hpre] at h1; exact h1.const_mul s
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (u := u) (u' := u')
    (v := v) (v' := v')
    (continuous_const.sub ((continuous_const.sub continuous_id).rpow_const
      fun _ ↦ Or.inr hs₀.le)).continuousOn
    (by
      rw [uIcc_of_le ha_lt1.le]
      exact ContinuousOn.mul continuousOn_const
        (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ha_pos.trans_le ht.1).ne'))
    (fun t ht ↦ by
      rw [min_eq_left ha_lt1.le, max_eq_right ha_lt1.le] at ht
      exact (((Real.hasDerivAt_rpow_const (p := s) (x := 1 - t)
        (Or.inl (sub_pos.mpr ht.2).ne')).comp t ((hasDerivAt_id t).const_sub 1)).const_sub
        1).congr_deriv (by dsimp only [u']; ring))
    (fun t ht ↦ by
      rw [min_eq_left ha_lt1.le, max_eq_right ha_lt1.le] at ht
      exact ((Real.hasDerivAt_rpow_const (p := -s) (x := t)
        (Or.inl (ha_pos.trans ht.1).ne')).const_mul (-(1 / s))).congr_deriv
        (by dsimp only [v']; field_simp [hs₀.ne']))
    hu'_int
    (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le ha_lt1.le]
      exact continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ha_pos.trans_le ht.1).ne'))
  rw [intervalIntegral.integral_of_le ha_lt1.le, intervalIntegral.integral_of_le ha_lt1.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hibp
  have hrhs_ibp : ∫ t in Ioo a 1, u' t * v t = -(∫ t in Ioo a 1, t ^ (-s) * (1 - t) ^ (s - 1)) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
      dsimp only [u', v]; field_simp [hs₀.ne']
  have hub : u 1 * v 1 = -(1 / s) := by
    dsimp only [u, v]; rw [sub_self, Real.zero_rpow hs₀.ne', sub_zero, Real.one_rpow]; ring
  dsimp only
  rw [hcombine_z, hsub_t]
  change (1 / s) * (1 - (1 - a) ^ s) * a ^ (-s) + ∫ t in Ioo a 1, t ^ (-s) * (1 - t) ^ (s - 1) =
    1 / s + ∫ t in Ioo a 1, u t * v' t
  rw [hibp, hrhs_ibp, hub, sub_neg_eq_add]; dsimp only [u, v]; ring

/-- **Exact 1D fractional torsion identity**: for `0 < s < 1` and every `x ∈ (-1, 1)`,
`fracLaplacianPointwise s (oneDimTorsion s) x` equals
`fractionalKernelConst 1 (2 * s) * (π / sin (π * s))`. -/
theorem fracLaplacianPointwise_oneDimTorsion {s x : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    fracLaplacianPointwise s (oneDimTorsion s) x =
      MeasureTheory.fractionalKernelConst 1 (2 * s) * (Real.pi / Real.sin (Real.pi * s)) := by
  wlog hx0 : 0 ≤ x generalizing x
  · have hneg : fracLaplacianPointwise s (oneDimTorsion s) (-x) =
        fracLaplacianPointwise s (oneDimTorsion s) x := by
      rw [fracLaplacianPointwise_def, fracLaplacianPointwise_def]; congr 1
      rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        (MeasurableEquiv.neg ℝ).measurableEmbedding]
      exact integral_congr_ae (.of_forall fun h ↦ by
        dsimp only; rw [show -x + -h = -(x + h) by ring, show -x - -h = -(x - h) by ring,
          oneDimTorsion_neg, oneDimTorsion_neg, oneDimTorsion_neg, norm_neg])
    rw [← hneg]; exact this ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)
  have hpv := tendsto_cauchyPV_fracLaplacianPointwise hs₀ hs₁ (isLocC11On_oneDimTorsion s)
    (memWeightedLs_oneDimTorsion hs₀) hx
  simp only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs] at hpv
  set R : ℝ := √(1 - x ^ 2)
  have hR : 0 < R := Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
  set lam : ℝ := 2 * x / R
  have hG_lim : Tendsto (fun M : ℝ ↦
      M ^ (2 * s) / s - ∫ z in Ioo (0 : ℝ) M,
        ((max (z ^ 2 - lam * z - 1) 0) ^ s + (max (z ^ 2 + lam * z - 1) 0) ^ s) / z)
      atTop (𝓝 (Real.pi / Real.sin (Real.pi * s))) := by
    have hadd := (tendsto_G_sub_G_zero (lam := lam) hs₀ hs₁ (div_nonneg (by linarith) hR.le)).add
      (tendsto_G_zero hs₀ hs₁)
    rw [zero_add] at hadd
    refine hadd.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun M hM ↦ ?_)
    have hM_pos : 0 < M := zero_lt_one.trans hM
    have hi0 : IntegrableOn (fun z : ℝ ↦ (max (z ^ 2 - 1) 0) ^ s / z) (Ioo 0 M) volume :=
      (integrableOn_quad_rpow_div_Ioo (c := 0) hs₀ hM_pos).congr_fun
        (fun _ _ ↦ by simp) measurableSet_Ioo
    have him : IntegrableOn (fun z : ℝ ↦ (max (z ^ 2 - lam * z - 1) 0) ^ s / z)
        (Ioo 0 M) volume :=
      (integrableOn_quad_rpow_div_Ioo (c := -lam) hs₀ hM_pos).congr_fun
        (fun _ _ ↦ by dsimp only; ring_nf) measurableSet_Ioo
    have hip := integrableOn_quad_rpow_div_Ioo (c := lam) hs₀ hM_pos
    simp_rw [sub_div, add_div, mul_div_assoc]
    rw [integral_sub hi0 him, integral_sub hip hi0, integral_const_mul 2, integral_add him hip]
    ring
  have hM_lim : Tendsto (fun ε : ℝ ↦ R / ε) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.const_mul_atTop hR)
  have hpv2 : Tendsto (fun ε : ℝ ↦
      MeasureTheory.fractionalKernelConst 1 (2 * s) *
        ∫ y in (closedBall x ε)ᶜ, (oneDimTorsion s x - oneDimTorsion s y) / |x - y| ^ (1 + 2 * s))
      (𝓝[>] 0) (𝓝 (MeasureTheory.fractionalKernelConst 1 (2 * s) *
        (Real.pi / Real.sin (Real.pi * s)))) :=
    ((hG_lim.comp hM_lim).const_mul _).congr'
      (Filter.Eventually.mono (Ioo_mem_nhdsGT (sub_pos.mpr hx.2)) fun ε hε ↦ by
        dsimp only [Function.comp_apply]
        rw [← truncated_oneDimTorsion_eq hs₀ hx0 hx.2 hε.1 hε.2])
  exact tendsto_nhds_unique hpv hpv2

/-- Exact 1D radial second-difference integral for `(1 - (x + r)^2)_+^s` on `(0, ∞)`. -/
private lemma integral_Ioi_oneDimTorsion_second_diff {s x : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ∫ r in Ioi (0 : ℝ),
      (oneDimTorsion s (x + r) + oneDimTorsion s (x - r) - 2 * oneDimTorsion s x) /
        r ^ (1 + 2 * s) = -(Real.pi / Real.sin (Real.pi * s)) := by
  have h1d := fracLaplacianPointwise_oneDimTorsion hs₀ hs₁ hx
  rw [fracLaplacianPointwise_def, Module.finrank_self, Nat.cast_one] at h1d
  simp_rw [Real.norm_eq_abs] at h1d
  have hc_pos : 0 < MeasureTheory.fractionalKernelConst 1 (2 * s) :=
    MeasureTheory.fractionalKernelConst_pos 1 (by linarith) (by linarith)
  have hfull : ∫ h : ℝ,
      (oneDimTorsion s (x + h) + oneDimTorsion s (x - h) - 2 * oneDimTorsion s x) /
        |h| ^ (1 + 2 * s) = -(2 * (Real.pi / Real.sin (Real.pi * s))) := by
    have hmul : MeasureTheory.fractionalKernelConst 1 (2 * s) *
        (-(1 / 2 : ℝ) * ∫ h : ℝ,
          (oneDimTorsion s (x + h) + oneDimTorsion s (x - h) - 2 * oneDimTorsion s x) /
            |h| ^ (1 + 2 * s)) =
        MeasureTheory.fractionalKernelConst 1 (2 * s) * (Real.pi / Real.sin (Real.pi * s)) := by
      linarith
    have := mul_left_cancel₀ hc_pos.ne' hmul; linarith
  have hint := integrable_second_diff_oneDimTorsion hs₀ hs₁ hx
  have heven : ∫ h : ℝ,
      (oneDimTorsion s (x + h) + oneDimTorsion s (x - h) - 2 * oneDimTorsion s x) /
        |h| ^ (1 + 2 * s) =
      2 * ∫ r in Ioi (0 : ℝ),
        (oneDimTorsion s (x + r) + oneDimTorsion s (x - r) - 2 * oneDimTorsion s x) /
          r ^ (1 + 2 * s) := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn, integral_Iic_eq_integral_Iio]
    have hpos : ∫ r in Ioi (0 : ℝ),
        (oneDimTorsion s (x + r) + oneDimTorsion s (x - r) - 2 * oneDimTorsion s x) /
          |r| ^ (1 + 2 * s) =
        ∫ r in Ioi (0 : ℝ),
          (oneDimTorsion s (x + r) + oneDimTorsion s (x - r) - 2 * oneDimTorsion s x) /
            r ^ (1 + 2 * s) :=
      setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by rw [abs_of_pos hr.out]
    have hneg : ∫ r in Iio (0 : ℝ),
        (oneDimTorsion s (x + r) + oneDimTorsion s (x - r) - 2 * oneDimTorsion s x) /
          |r| ^ (1 + 2 * s) =
        ∫ r in Ioi (0 : ℝ),
          (oneDimTorsion s (x + r) + oneDimTorsion s (x - r) - 2 * oneDimTorsion s x) /
            r ^ (1 + 2 * s) := by
      have hpre : Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi (0 : ℝ) := by ext r; simp
      have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun h : ℝ ↦ (oneDimTorsion s (x + h) + oneDimTorsion s (x - h) - 2 * oneDimTorsion s x) /
          |h| ^ (1 + 2 * s)) (Iio 0)
      rw [hpre] at h; rw [← h]
      exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
        rw [abs_neg, abs_of_pos hr.out, show x + -r = x - r by ring, show x - -r = x + r by ring,
          add_comm (oneDimTorsion s (x - r))]
    rw [hpos, hneg]; ring
  linarith

end OneDimTorsion

/-! ### Part 2: Exact `n`-Dimensional Ball Torsion Identity -/

section BallTorsionBasic

variable {E : Type*} [NormedAddCommGroup E]

/-- The `n`-dimensional unit-ball fractional torsion profile `y ↦ (max (1 - ‖y‖ ^ 2) 0) ^ s`. -/
noncomputable def ballTorsion (s : ℝ) (y : E) : ℝ :=
  (max (1 - ‖y‖ ^ 2) 0) ^ s

/-- Definitional formula for `ballTorsion`. -/
theorem ballTorsion_def (s : ℝ) (y : E) :
    ballTorsion s y = (max (1 - ‖y‖ ^ 2) 0) ^ s := by rfl

/-- Exact constant value of `(-Δ)^s (1 - ‖·‖^2)_+^s` on the unit ball of dimension `n`. -/
noncomputable def ballTorsionConst (n : ℕ) (s : ℝ) : ℝ :=
  MeasureTheory.fractionalKernelConst n (2 * s) *
    ((n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 1) / 2) *
    (Real.pi / Real.sin (Real.pi * s))

/-- Definitional formula for `ballTorsionConst`. -/
theorem ballTorsionConst_def (n : ℕ) (s : ℝ) :
    ballTorsionConst n s =
      MeasureTheory.fractionalKernelConst n (2 * s) *
        ((n : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 1) / 2) *
        (Real.pi / Real.sin (Real.pi * s)) := by rfl

/-- Strict positivity of `ballTorsionConst n s` for `1 ≤ n` and `0 < s < 1`. -/
theorem ballTorsionConst_pos {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) :
    0 < ballTorsionConst n s := by
  rw [ballTorsionConst_def]
  have hc := MeasureTheory.fractionalKernelConst_pos n (α := 2 * s) (by linarith) (by linarith)
  have hvol : 0 < (volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one).ne'
      measure_ball_lt_top.ne
  have hsin : 0 < Real.sin (Real.pi * s) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  exact mul_pos (mul_pos hc (div_pos (mul_pos hn' hvol) two_pos)) (div_pos Real.pi_pos hsin)

/-- Nonnegativity of `ballTorsion`. -/
theorem ballTorsion_nonneg (s : ℝ) (y : E) : 0 ≤ ballTorsion s y :=
  Real.rpow_nonneg (le_max_right _ _) s

/-- Upper bound `ballTorsion s y ≤ 1` for `0 ≤ s`. -/
theorem ballTorsion_le_one {s : ℝ} (hs : 0 ≤ s) (y : E) : ballTorsion s y ≤ 1 :=
  Real.rpow_le_one (le_max_right _ _) (max_le (by nlinarith [sq_nonneg ‖y‖]) zero_le_one) hs

/-- Evaluation of `ballTorsion` at the origin. -/
@[simp, grind =]
theorem ballTorsion_zero (s : ℝ) : ballTorsion s (0 : E) = 1 := by simp [ballTorsion_def]

/-- Vanishing of `ballTorsion s` outside the open unit ball for `0 < s`. -/
theorem ballTorsion_eq_zero_of_one_le_norm {s : ℝ} (hs : 0 < s) {y : E} (hy : 1 ≤ ‖y‖) :
    ballTorsion s y = 0 := by
  rw [ballTorsion_def, max_eq_right (by nlinarith : 1 - ‖y‖ ^ 2 ≤ 0), Real.zero_rpow hs.ne']

/-- Continuity of `ballTorsion s` for `0 ≤ s`. -/
theorem continuous_ballTorsion {s : ℝ} (hs : 0 ≤ s) : Continuous (ballTorsion (E := E) s) :=
  ((continuous_const.sub (continuous_norm.pow 2)).max continuous_const).rpow_const fun _ ↦ Or.inr hs

end BallTorsionBasic

section BallTorsionFrac

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Membership of `ballTorsion s` in the weighted tail space `L_s(E)` for `0 < s`. -/
theorem memWeightedLs_ballTorsion {s : ℝ} (hs : 0 < s) :
    MemWeightedLs s (ballTorsion (E := E) s) :=
  MemWeightedLs.of_bounded hs (continuous_ballTorsion hs.le).aestronglyMeasurable (C := 1)
    (.of_forall fun y ↦ by
      rw [abs_of_nonneg (ballTorsion_nonneg s y)]; exact ballTorsion_le_one hs.le y)

private lemma volume_real_ball_eq_euclidean :
    (volume : Measure E).real (ball (0 : E) 1) =
      (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).real (ball 0 1) := by
  have hpre : (stdOrthonormalBasis ℝ E).repr ⁻¹'
      ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 = ball (0 : E) 1 := by
    ext y; simp [mem_ball, dist_zero_right]
  rw [Measure.real, Measure.real, ← hpre,
    (stdOrthonormalBasis ℝ E).measurePreserving_repr.measure_preimage isOpen_ball.nullMeasurableSet]

/-- **Exact `n`-dimensional ball torsion identity**: for any nontrivial finite-dimensional real
inner product space `E`, `0 < s < 1`, and `x ∈ ball (0 : E) 1`,
`fracLaplacianPointwise s (ballTorsion s) x = ballTorsionConst (Module.finrank ℝ E) s`. -/
theorem fracLaplacianPointwise_ballTorsion [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    {x : E} (hx : x ∈ ball (0 : E) 1) :
    fracLaplacianPointwise s (ballTorsion s) x = ballTorsionConst (Module.finrank ℝ E) s := by
  have hc11 : IsLocC11On (ballTorsion s) (ball (0 : E) 1) :=
    IsLocC11On.of_contDiffOn_two isOpen_ball
      ((ContDiffOn.rpow_const_of_ne (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffOn
        fun y hy ↦ by
          have : ‖y‖ < 1 := by simpa [mem_ball, dist_zero_right] using hy
          exact (by nlinarith [norm_nonneg y] : (0 : ℝ) < 1 - ‖y‖ ^ 2).ne').congr fun y hy ↦ by
        have : ‖y‖ < 1 := by simpa [mem_ball, dist_zero_right] using hy
        rw [ballTorsion_def, max_eq_left (by nlinarith [norm_nonneg y])])
  have hint := integrable_second_diff_of_isLocC11On hs₀ hs₁ hc11 (memWeightedLs_ballTorsion hs₀) hx
  set n : ℕ := Module.finrank ℝ E
  have hn : 1 ≤ n := Module.finrank_pos
  have hx_lt : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
  have hpol := TauCeti.integral_eq_integral_toSphere_integral_Ioi (μ := (volume : Measure E)) _ hint
  have hslice : ∀ ω : sphere (0 : E) 1,
      ∫ r in Ioi (0 : ℝ), r ^ (n - 1) •
        ((ballTorsion s (x + r • (ω : E)) + ballTorsion s (x - r • (ω : E)) -
          2 * ballTorsion s x) / ‖r • (ω : E)‖ ^ ((n : ℝ) + 2 * s)) =
      -(Real.pi / Real.sin (Real.pi * s)) := fun ω ↦ by
    have hω : ‖(ω : E)‖ = 1 := mem_sphere_zero_iff_norm.mp ω.2
    set c : ℝ := ⟪x, (ω : E)⟫_ℝ
    have hR2_pos : 0 < 1 - ‖x‖ ^ 2 + c ^ 2 := by nlinarith [norm_nonneg x, sq_nonneg c]
    set R : ℝ := √(1 - ‖x‖ ^ 2 + c ^ 2)
    have hR : 0 < R := Real.sqrt_pos.mpr hR2_pos
    have hR2 : R ^ 2 = 1 - ‖x‖ ^ 2 + c ^ 2 := Real.sq_sqrt hR2_pos.le
    set ξ : ℝ := c / R
    have hξ : ξ ∈ Ioo (-1 : ℝ) 1 := by
      have h1x : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      have hsq : c ^ 2 < R ^ 2 := by linarith [hR2]
      have habs : |c| < R := by nlinarith [sq_abs c, abs_nonneg c]
      exact ⟨by rw [lt_div_iff₀ hR]; linarith [(abs_lt.mp habs).1],
        by rw [div_lt_iff₀ hR]; linarith [(abs_lt.mp habs).2]⟩
    have hline : ∀ t : ℝ, ballTorsion s (x + t • (ω : E)) =
        R ^ (2 * s) * oneDimTorsion s (ξ + t / R) := fun t ↦ by
      have hnorm : 1 - ‖x + t • (ω : E)‖ ^ 2 = R ^ 2 * (1 - (ξ + t / R) ^ 2) := by
        rw [norm_add_sq_real, norm_smul, hω, mul_one, Real.norm_eq_abs, sq_abs,
          real_inner_smul_right]; dsimp only [ξ, c]; field_simp [hR.ne']; rw [hR2]; ring
      have hmax : max (R ^ 2 * (1 - (ξ + t / R) ^ 2)) 0 =
          R ^ 2 * max (1 - (ξ + t / R) ^ 2) 0 := by
        rw [mul_max_of_nonneg _ _ (sq_nonneg R), mul_zero]
      rw [ballTorsion_def, oneDimTorsion_def, hnorm, hmax,
        Real.mul_rpow (sq_nonneg R) (le_max_right _ _), ← Real.rpow_two R, ← Real.rpow_mul hR.le]
    have hcongr : ∫ r in Ioi (0 : ℝ), r ^ (n - 1) •
        ((ballTorsion s (x + r • (ω : E)) + ballTorsion s (x - r • (ω : E)) -
          2 * ballTorsion s x) / ‖r • (ω : E)‖ ^ ((n : ℝ) + 2 * s)) =
        ∫ r in Ioi (0 : ℝ), R ^ (2 * s) *
          ((oneDimTorsion s (ξ + r / R) + oneDimTorsion s (ξ - r / R) - 2 * oneDimTorsion s ξ) /
            r ^ (1 + 2 * s)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr0 : 0 < r := hr.out
      have hm := hline (-r); have hz := hline 0
      rw [neg_smul, ← sub_eq_add_neg, neg_div, ← sub_eq_add_neg] at hm
      rw [zero_smul, add_zero, zero_div, add_zero] at hz
      rw [hline r, hm, hz, smul_eq_mul, norm_smul, hω, mul_one, Real.norm_of_nonneg hr0.le,
        ← Real.rpow_natCast r (n - 1), Nat.cast_sub hn, Nat.cast_one]
      have hrp : r ^ ((n : ℝ) - 1) / r ^ ((n : ℝ) + 2 * s) = (r ^ (1 + 2 * s))⁻¹ := by
        rw [← Real.rpow_sub hr0, ← Real.rpow_neg hr0.le]; congr 1; ring
      calc r ^ ((n : ℝ) - 1) *
            ((R ^ (2 * s) * oneDimTorsion s (ξ + r / R) +
              R ^ (2 * s) * oneDimTorsion s (ξ - r / R) -
              2 * (R ^ (2 * s) * oneDimTorsion s ξ)) / r ^ ((n : ℝ) + 2 * s))
          = R ^ (2 * s) * (oneDimTorsion s (ξ + r / R) + oneDimTorsion s (ξ - r / R) -
              2 * oneDimTorsion s ξ) * (r ^ ((n : ℝ) - 1) / r ^ ((n : ℝ) + 2 * s)) := by ring
        _ = R ^ (2 * s) *
              ((oneDimTorsion s (ξ + r / R) + oneDimTorsion s (ξ - r / R) -
                2 * oneDimTorsion s ξ) / r ^ (1 + 2 * s)) := by rw [hrp, div_eq_mul_inv]; ring
    rw [hcongr, integral_const_mul]
    have hcomp := integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ (oneDimTorsion s (ξ + u) + oneDimTorsion s (ξ - u) - 2 * oneDimTorsion s ξ) /
        u ^ (1 + 2 * s)) 0 (inv_pos.mpr hR)
    rw [mul_zero, smul_eq_mul, inv_inv, integral_Ioi_oneDimTorsion_second_diff hs₀ hs₁ hξ] at hcomp
    have hsub : ∫ r in Ioi (0 : ℝ),
        (oneDimTorsion s (ξ + r / R) + oneDimTorsion s (ξ - r / R) - 2 * oneDimTorsion s ξ) /
          r ^ (1 + 2 * s) =
        R ^ (-(1 + 2 * s)) * ∫ r in Ioi (0 : ℝ),
          (oneDimTorsion s (ξ + R⁻¹ * r) + oneDimTorsion s (ξ - R⁻¹ * r) - 2 * oneDimTorsion s ξ) /
            (R⁻¹ * r) ^ (1 + 2 * s) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      rw [Real.mul_rpow (inv_pos.mpr hR).le hr.out.le, Real.inv_rpow hR.le,
        Real.rpow_neg hR.le, div_eq_mul_inv r R, mul_comm r R⁻¹]
      field_simp [(Real.rpow_pos_of_pos hR (1 + 2 * s)).ne']
    rw [hsub, hcomp, ← mul_assoc, ← mul_assoc, ← Real.rpow_add hR,
      show 2 * s + -(1 + 2 * s) = -1 by ring, Real.rpow_neg_one, inv_mul_cancel₀ hR.ne', one_mul]
  rw [fracLaplacianPointwise_def, ballTorsionConst_def, hpol,
    integral_congr_ae (.of_forall hslice), integral_const, smul_eq_mul,
    Measure.toSphere_real_apply_univ, volume_real_ball_eq_euclidean]
  ring

/-- **Rescaled `n`-dimensional ball torsion identity**: for `0 < s < 1`, `0 < r`, `x₀ : E`, and
`x ∈ ball x₀ r`,
`(-Δ)^s (ballTorsion s (r⁻¹ • (· - x₀))) x = r ^ (-2 * s) * ballTorsionConst n s`. -/
theorem fracLaplacianPointwise_ballTorsion_rescaled [Nontrivial E] {s r : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (hr : 0 < r) (x₀ : E) {x : E} (hx : x ∈ ball x₀ r) :
    fracLaplacianPointwise s (fun y ↦ ballTorsion s (r⁻¹ • (y - x₀))) x =
      r ^ (-2 * s) * ballTorsionConst (Module.finrank ℝ E) s := by
  have h1 := fracLaplacianPointwise_comp_sub_right s (fun z : E ↦ ballTorsion s (r⁻¹ • z)) x₀ x
  have h2 := fracLaplacianPointwise_comp_inv_smul s hr (ballTorsion s) (x - x₀)
  have hz : r⁻¹ • (x - x₀) ∈ ball (0 : E) 1 := by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
    have hx' : ‖x - x₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hx
    exact (inv_mul_lt_iff₀ hr).mpr (by linarith)
  rw [h1, h2, fracLaplacianPointwise_ballTorsion hs₀ hs₁ hz]

end BallTorsionFrac

end MeasureTheory
