module

public import PaperLib.Analysis.InnerFunctionRegularity.GarnettCarlesonContour
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.InnerFunctionRegularity.FineContourSeparation
import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.OuterCircleLimit
import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.FineGridTelescoping
import PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity.PolarBoxCauchy
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Cohn's Cauchy Contour Derivative Bound on the Garnett–Cohn Contour

Formalizes Cohn's Cauchy contour derivative estimate for `1 / Θ` off the level-`1 / 2`
Garnett–Cohn Carleson contour of an inner function `Θ` on `Metric.ball (0 : ℂ) 1` under
standard Lean axioms.

## Main definitions

- `PaperLib.Analysis.InnerFunctionRegularity.FineContourHalfEdge`: boundary edges of the
  `ε = 1 / 2` adaptive fine polar grid separating the sublevel and superlevel regions of `Θ`.
- `PaperLib.Analysis.InnerFunctionRegularity.fineContourHalfMidpoint`: midpoint of each boundary
  edge subarc in `Metric.ball (0 : ℂ) 1`.

## Main results

- `PaperLib.Analysis.InnerFunctionRegularity.fineContourHalf_properties`: countability, unit-disc
  membership, strict modulus bound `‖Θ(z_e)‖ < 1 / 2`, uniform pseudohyperbolic separation, and
  the Carleson sequence property for `fineContourHalfMidpoint`.
- `PaperLib.Analysis.InnerFunctionRegularity.norm_iteratedDeriv_inv_inner_le_carlesonKernel`:
  for any inner function `Θ` and integer `m ≥ 1`, there exists `C > 0` such that on
  `{z ∈ 𝔻 : 3 / 4 < ‖Θ(z)‖}`, the `m`-th derivative of `Θ⁻¹` is bounded by `C` times the
  Carleson kernel sum over `FineContourHalfEdge Θ`.

## References

- W. S. Cohn, *Radial imbedding theorems for invariant subspaces*, Complex Variables Theory Appl.
  17 (1991), 33–42.
- J. B. Garnett, *Bounded Analytic Functions*, Revised 1st ed., Graduate Texts in Mathematics 236,
  Springer, 2007, Chapter VIII.
-/

public section

namespace PaperLib.Analysis.InnerFunctionRegularity

open Complex Filter Function MeasureTheory Metric Real Set Topology
open PaperLib.Analysis.FunctionSpace.InnerFunctionRegularity
open scoped ENNReal Interval

lemma fineInnerNRad_half_ge_two : 2 ≤ fineInnerNRad (1 / 2) := by
  have := fineInnerNRad_ge (ε := 1 / 2) (by norm_num) (by norm_num)
  omega

lemma fineNRad_half_ge_two : 2 ≤ fineNSub (1 / 2) := by
  have := fineNSub_ge (ε := 1 / 2) (by norm_num) (by norm_num)
  omega

/-- Index type of boundary edges of the `ε = 1 / 2` adaptive fine polar contour of `Θ`. -/
abbrev FineContourHalfEdge (Θ : ℂ → ℂ) : Type :=
  {e : GarnettFineEdge (fineInnerNRad (1 / 2))
        (fineNSub (1 / 2)) (fineNSub (1 / 2)) //
    garnettFineColor Θ (1 / 2)
      (e.leftCell fineInnerNRad_half_ge_two fineNRad_half_ge_two
        (fineNSub_pos (1 / 2))) ≠
    garnettFineColor Θ (1 / 2)
      (e.rightCell fineInnerNRad_half_ge_two fineNRad_half_ge_two
        (fineNSub_pos (1 / 2)))}

/-- Midpoint of a boundary edge subarc of the `ε = 1 / 2` fine polar contour. -/
noncomputable def fineContourHalfMidpoint {Θ : ℂ → ℂ} (e : FineContourHalfEdge Θ) : ℂ :=
  (e.1.toSubarc (fineCoreRadius (1 / 2))).midpoint

lemma fineContourHalfMidpoint_def {Θ : ℂ → ℂ} (e : FineContourHalfEdge Θ) :
    fineContourHalfMidpoint e = (e.1.toSubarc (fineCoreRadius (1 / 2))).midpoint := by
  rfl

/-- Fundamental geometric, separation, and Carleson-sequence properties of the `ε = 1 / 2`
Garnett–Cohn contour midpoints of an inner function `Θ`. -/
theorem fineContourHalf_properties {Θ : ℂ → ℂ} (hΘ : Complex.IsDiskInnerFunction Θ) :
    Countable (FineContourHalfEdge Θ) ∧
      (∀ e : FineContourHalfEdge Θ, fineContourHalfMidpoint e ∈ Metric.ball (0 : ℂ) 1) ∧
      (∀ e : FineContourHalfEdge Θ, ‖Θ (fineContourHalfMidpoint e)‖ < 1 / 2) ∧
      Complex.IsDiskSeparatedSequence (fineContourHalfMidpoint (Θ := Θ)) ∧
      ∃ C > (0 : ℝ), Complex.IsDiskCarlesonSequence (fineContourHalfMidpoint (Θ := Θ)) C := by
  have hε₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hε₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hr₀ : 0 < fineCoreRadius (1 / 2) := fineCoreRadius_pos hε₀
  have hr₁ : fineCoreRadius (1 / 2) < annulusRadLo :=
    fineCoreRadius_lt_annulusRadLo (1 / 2)
  have hband := (garnettFineContour_modulus_band hΘ.differentiableOn
    (fun w hw ↦ hΘ.norm_le_one hw) hε₀ hε₁).2.2.2.2.2.1
  obtain ⟨hm_ball, δ_sep, hδ_sep, hsep⟩ :=
    garnettFineEdge_midpoint_separated hr₀ hr₁
  obtain ⟨C, hC_pos, hcarl⟩ := Complex.garnettFineContour_carlesonSequence hε₀ hε₁
  refine ⟨inferInstance, fun e ↦ hm_ball e.1, fun e ↦ ?_,
    ⟨fun e ↦ hm_ball e.1, δ_sep, hδ_sep,
      fun e₁ e₂ hne ↦ hsep (Subtype.coe_ne_coe.mpr hne)⟩,
    C, hC_pos, hcarl hΘ.differentiableOn (fun w hw ↦ hΘ.norm_le_one hw)⟩
  have hmem : fineContourHalfMidpoint e ∈
      (e.1.toSubarc (fineCoreRadius (1 / 2))).arc :=
    DiskCarlesonSubarc.openArc_subset_arc _
      (fineEdge_inUnitDisc hr₀ hr₁ e.1).midpoint_mem_openArc
  exact (hband e.1 e.2 _ hmem).2

/-! ### 1. Subarc Geometric Bounds, Schwarz–Pick Separation, and Interior-Point Bound -/

section EdgeEstimates

private noncomputable abbrev M_h : ℕ := fineInnerNRad (1 / 2)

private noncomputable abbrev N_h : ℕ := fineNSub (1 / 2)

private noncomputable abbrev S_h : ℕ := fineNSub (1 / 2)

private noncomputable abbrev r0_h : ℝ := fineCoreRadius (1 / 2)

private lemma hM353 : 353 ≤ M_h :=
  fineInnerNRad_ge (ε := 1 / 2) (by norm_num) (by norm_num)

private lemma hS65 : 65 ≤ S_h :=
  fineNSub_ge (ε := 1 / 2) (by norm_num) (by norm_num)

private lemma hN65 : 65 ≤ N_h := hS65

private lemma hM0 : 0 < M_h := by have := hM353; omega

private lemma hN0 : 0 < N_h := by have := hN65; omega

private lemma hS0 : 0 < S_h := by have := hS65; omega

private lemma hr0_pos : 0 < r0_h := fineCoreRadius_pos (by norm_num)

private lemma hr0_lt : r0_h < annulusRadLo :=
  fineCoreRadius_lt_annulusRadLo (1 / 2)

private noncomputable abbrev pcirc (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private lemma norm_pcirc {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖pcirc r θ‖ = r := by
  rw [pcirc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma norm_exp_I_sub_le (θ₁ θ₂ : ℝ) :
    ‖Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I)‖ ≤
      |θ₁ - θ₂| := by
  have hd : ∀ θ ∈ (univ : Set ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) univ θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
    exact (h1.cexp).hasDerivWithinAt
  have hbound : ∀ θ ∈ (univ : Set ℝ),
      ‖Complex.exp ((θ : ℂ) * Complex.I) * Complex.I‖ ≤ (1 : ℝ) := fun θ _ ↦ by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one]
  simpa [Real.dist_eq] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hbound (mem_univ θ₂) (mem_univ θ₁)

/-- Every fine polar edge subarc has length `≤ 1 - ‖z_e‖` and every point `w` on the arc
satisfies `‖w - z_e‖ ≤ (1 / 4) * (1 - ‖z_e‖)`, where `z_e` is the subarc midpoint. -/
private lemma fineEdge_geom_bounds (e : GarnettFineEdge M_h N_h S_h) :
    let s := e.toSubarc r0_h
    (∀ (g : ℂ → ℂ) (M : ℝ), 0 ≤ M → (∀ w ∈ s.arc, ‖g w‖ ≤ M) →
      ‖subarcIntegral s g‖ ≤ (1 - ‖s.midpoint‖) * M) ∧
    (∀ w ∈ s.arc, ‖w - s.midpoint‖ ≤ (1 / 4) * (1 - ‖s.midpoint‖)) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hS : (65 : ℝ) ≤ (S_h : ℝ) := by exact_mod_cast hS65
  have hN : (65 : ℝ) ≤ (N_h : ℝ) := by exact_mod_cast hN65
  have hM : (353 : ℝ) ≤ (M_h : ℝ) := by exact_mod_cast hM353
  have hdθ_in_nn : 0 ≤ fineInnerAngStep S_h := by
    rw [fineInnerAngStep_def]; positivity
  have hcirc : ∀ {r θ₁ θ₂ : ℝ}, 0 ≤ r → r ≤ 1 → θ₁ ≤ θ₂ →
      r * (θ₂ - θ₁) ≤ (1 / 2) * (1 - r) →
      (∀ (g : ℂ → ℂ) (M : ℝ), 0 ≤ M →
          (∀ w ∈ (DiskCarlesonSubarc.circular r θ₁ θ₂).arc, ‖g w‖ ≤ M) →
          ‖subarcIntegral (.circular r θ₁ θ₂) g‖ ≤
            (1 - ‖(DiskCarlesonSubarc.circular r θ₁ θ₂).midpoint‖) * M) ∧
      (∀ w ∈ (DiskCarlesonSubarc.circular r θ₁ θ₂).arc,
          ‖w - (DiskCarlesonSubarc.circular r θ₁ θ₂).midpoint‖ ≤
            (1 / 4) * (1 - ‖(DiskCarlesonSubarc.circular r θ₁ θ₂).midpoint‖)) := by
    intro r θ₁ θ₂ hr0 hr1 hθ hlen
    have hmid : ‖(DiskCarlesonSubarc.circular r θ₁ θ₂).midpoint‖ = r := by
      rw [DiskCarlesonSubarc.midpoint_circular]; exact norm_pcirc hr0 _
    rw [hmid]
    refine ⟨fun g M hM_nn hg ↦ ?_, fun w hw ↦ ?_⟩
    · rw [subarcIntegral_circular]
      have hle : ‖∫ θ in θ₁..θ₂, g (pcirc r θ) * (Complex.I * pcirc r θ)‖ ≤
          (M * r) * |θ₂ - θ₁| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ' ↦ by
          rw [uIoc_of_le hθ] at hθ'
          have hw : pcirc r θ ∈ (DiskCarlesonSubarc.circular r θ₁ θ₂).arc := by
            rw [DiskCarlesonSubarc.arc_circular]; exact ⟨θ, ⟨hθ'.1.le, hθ'.2⟩, rfl⟩
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_pcirc hr0]
          exact mul_le_mul_of_nonneg_right (hg _ hw) hr0
      rw [abs_of_nonneg (sub_nonneg.mpr hθ)] at hle
      nlinarith
    · rw [DiskCarlesonSubarc.arc_circular] at hw
      rcases hw with ⟨θ, ⟨h1, h2⟩, rfl⟩
      rw [DiskCarlesonSubarc.midpoint_circular]
      have hsub : pcirc r θ - pcirc r ((θ₁ + θ₂) / 2) =
          (r : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) -
            Complex.exp ((((θ₁ + θ₂) / 2 : ℝ) : ℂ) * Complex.I)) := by
        dsimp [pcirc]; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
      have habs : |θ - (θ₁ + θ₂) / 2| ≤ (θ₂ - θ₁) / 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      calc r * ‖Complex.exp ((θ : ℂ) * Complex.I) -
              Complex.exp ((((θ₁ + θ₂) / 2 : ℝ) : ℂ) * Complex.I)‖
          ≤ r * |θ - (θ₁ + θ₂) / 2| :=
            mul_le_mul_of_nonneg_left (norm_exp_I_sub_le _ _) hr0
        _ ≤ r * ((θ₂ - θ₁) / 2) := mul_le_mul_of_nonneg_left habs hr0
        _ ≤ (1 / 4) * (1 - r) := by linarith
  have hrad : ∀ {r₁ r₂ θ : ℝ}, 0 ≤ r₁ → r₁ ≤ r₂ →
      r₂ - r₁ ≤ (1 / 2) * (1 - (r₁ + r₂) / 2) →
      (∀ (g : ℂ → ℂ) (M : ℝ), 0 ≤ M →
          (∀ w ∈ (DiskCarlesonSubarc.radial r₁ r₂ θ).arc, ‖g w‖ ≤ M) →
          ‖subarcIntegral (.radial r₁ r₂ θ) g‖ ≤
            (1 - ‖(DiskCarlesonSubarc.radial r₁ r₂ θ).midpoint‖) * M) ∧
      (∀ w ∈ (DiskCarlesonSubarc.radial r₁ r₂ θ).arc,
          ‖w - (DiskCarlesonSubarc.radial r₁ r₂ θ).midpoint‖ ≤
            (1 / 4) * (1 - ‖(DiskCarlesonSubarc.radial r₁ r₂ θ).midpoint‖)) := by
    intro r₁ r₂ θ hr1 hr12 hlen
    have hmid : ‖(DiskCarlesonSubarc.radial r₁ r₂ θ).midpoint‖ = (r₁ + r₂) / 2 := by
      rw [DiskCarlesonSubarc.midpoint_radial]; exact norm_pcirc (by linarith) _
    rw [hmid]
    refine ⟨fun g M hM_nn hg ↦ ?_, fun w hw ↦ ?_⟩
    · rw [subarcIntegral_radial]
      have hle :
          ‖∫ r in r₁..r₂, g (pcirc r θ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤
          M * |r₂ - r₁| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun r hr' ↦ by
          rw [uIoc_of_le hr12] at hr'
          have hw : pcirc r θ ∈ (DiskCarlesonSubarc.radial r₁ r₂ θ).arc := by
            rw [DiskCarlesonSubarc.arc_radial]; exact ⟨r, ⟨hr'.1.le, hr'.2⟩, rfl⟩
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hg _ hw
      rw [abs_of_nonneg (sub_nonneg.mpr hr12)] at hle
      nlinarith
    · rw [DiskCarlesonSubarc.arc_radial] at hw
      rcases hw with ⟨r, ⟨h1, h2⟩, rfl⟩
      rw [DiskCarlesonSubarc.midpoint_radial]
      have hsub : pcirc r θ - pcirc ((r₁ + r₂) / 2) θ =
          ((r - (r₁ + r₂) / 2 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
        dsimp [pcirc]; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I,
        mul_one]
      have habs : |r - (r₁ + r₂) / 2| ≤ (r₂ - r₁) / 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
  have hann_lt : annulusRadLo ≤ 1 - Real.pi / 16 := by
    rw [annulusRadLo_def]; linarith
  have hdθ_in : fineInnerAngStep S_h ≤ Real.pi / 2000 := by
    rw [fineInnerAngStep_def, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  cases e with
  | coreCirc j =>
      rw [fineEdge_toSubarc_coreCirc]
      have h1 : r0_h ≤ 1 := by linarith [hr0_lt]
      refine hcirc hr0_pos.le h1 (by linarith) ?_
      have : ((j.1 : ℝ) + 1) * fineInnerAngStep S_h -
          (j.1 : ℝ) * fineInnerAngStep S_h = fineInnerAngStep S_h := by ring
      rw [this]; nlinarith [hr0_lt]
  | innerCirc k j =>
      rw [fineEdge_toSubarc_innerCirc]
      have hdr : 0 ≤ fineInnerRadStep r0_h M_h := by
        rw [fineInnerRadStep_def]
        exact div_nonneg (by linarith [hr0_lt]) (Nat.cast_nonneg _)
      have hr_le : r0_h + ((k.1 : ℝ) + 1) * fineInnerRadStep r0_h M_h ≤
          annulusRadLo := by
        rw [fineInnerRadStep_def]
        have hk : (k.1 : ℝ) + 1 ≤ (M_h : ℝ) := by
          exact_mod_cast (by have := k.isLt; omega : k.1 + 1 ≤ M_h)
        rw [← le_sub_iff_add_le', mul_div_assoc', div_le_iff₀ (Nat.cast_pos.mpr hM0)]
        nlinarith [hr0_lt]
      refine hcirc (by nlinarith [hr0_pos, Nat.cast_nonneg (α := ℝ) k.1])
        (by linarith) (by linarith) ?_
      have : ((j.1 : ℝ) + 1) * fineInnerAngStep S_h -
          (j.1 : ℝ) * fineInnerAngStep S_h = fineInnerAngStep S_h := by ring
      rw [this]; nlinarith
  | annCirc j =>
      rw [fineEdge_toSubarc_annCirc]
      refine hcirc (by linarith [hr0_pos, hr0_lt]) (by linarith) (by linarith) ?_
      have : ((j.1 : ℝ) + 1) * fineInnerAngStep S_h -
          (j.1 : ℝ) * fineInnerAngStep S_h = fineInnerAngStep S_h := by ring
      rw [this]; nlinarith
  | innerRad k j =>
      rw [fineEdge_toSubarc_innerRad]
      have hdr : 0 ≤ fineInnerRadStep r0_h M_h := by
        rw [fineInnerRadStep_def]
        exact div_nonneg (by linarith [hr0_lt]) (Nat.cast_nonneg _)
      have hr2_le : r0_h + ((k.1 : ℝ) + 1) * fineInnerRadStep r0_h M_h ≤
          annulusRadLo := by
        rw [fineInnerRadStep_def]
        have hk : (k.1 : ℝ) + 1 ≤ (M_h : ℝ) := by exact_mod_cast k.isLt
        rw [← le_sub_iff_add_le', mul_div_assoc', div_le_iff₀ (Nat.cast_pos.mpr hM0)]
        nlinarith [hr0_lt]
      have hstep_le : fineInnerRadStep r0_h M_h ≤ 1 / 353 := by
        rw [fineInnerRadStep_def, div_le_div_iff₀ (Nat.cast_pos.mpr hM0) (by norm_num)]
        nlinarith [hr0_pos]
      refine hrad (by nlinarith [hr0_pos, Nat.cast_nonneg (α := ℝ) k.1]) (by linarith) ?_
      linarith
  | outerCirc b i j =>
      rw [fineEdge_toSubarc_outerCirc]
      have hw_pos : 0 < b.width := b.width_pos
      have hdθ_nn : 0 ≤ fineOuterAngStep b S_h := by
        rw [fineOuterAngStep_def]; positivity
      have hNpos : (0 : ℝ) < (N_h : ℝ) := Nat.cast_pos.mpr hN0
      have hr_le : b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_h ≤ b.radHi := by
        rw [fineOuterRadStep_def, Complex.GarnettDyadicBox.radLo_def,
          Complex.GarnettDyadicBox.radHi_def]
        have hi : (i.1 : ℝ) + 1 ≤ (N_h : ℝ) := by
          exact_mod_cast (by have := i.isLt; omega : i.1 + 1 ≤ N_h)
        rw [mul_div_assoc', ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
        nlinarith
      have hradHi : b.radHi = 1 - b.width / 2 := Complex.GarnettDyadicBox.radHi_def b
      have hdθ : fineOuterAngStep b S_h ≤ b.width / 130 := by
        rw [fineOuterAngStep_def,
          div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      refine hcirc (by nlinarith [b.radLo_pos, fineOuterRadStep_nonneg b N_h,
          Nat.cast_nonneg (α := ℝ) i.1]) (by linarith) (by linarith) ?_
      have : (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b S_h) -
          (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b S_h) = fineOuterAngStep b S_h := by ring
      rw [this]; nlinarith
  | outerTransCirc b hb j =>
      rw [fineEdge_toSubarc_outerTransCirc]
      have hw_pos : 0 < b.width := b.width_pos
      have hdθ_nn : 0 ≤ fineOuterAngStep b S_h := by
        rw [fineOuterAngStep_def]; positivity
      have hradLo : b.radLo = 1 - b.width := Complex.GarnettDyadicBox.radLo_def b
      have hdθ : fineOuterAngStep b S_h ≤ b.width / 130 := by
        rw [fineOuterAngStep_def,
          div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      refine hcirc b.radLo_pos.le (by linarith) (by linarith) ?_
      have : (b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b S_h) -
          (b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b S_h) = fineOuterAngStep b S_h := by ring
      rw [this]; nlinarith
  | outerRad b i j =>
      rw [fineEdge_toSubarc_outerRad]
      have hw_pos : 0 < b.width := b.width_pos
      have hNpos : (0 : ℝ) < (N_h : ℝ) := Nat.cast_pos.mpr hN0
      have hr2_le : b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_h ≤ b.radHi := by
        rw [fineOuterRadStep_def, Complex.GarnettDyadicBox.radLo_def,
          Complex.GarnettDyadicBox.radHi_def]
        have hi : (i.1 : ℝ) + 1 ≤ (N_h : ℝ) := by exact_mod_cast i.isLt
        rw [mul_div_assoc', ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
        nlinarith
      have hradHi : b.radHi = 1 - b.width / 2 := Complex.GarnettDyadicBox.radHi_def b
      have hstep_le : fineOuterRadStep b N_h ≤ b.width / 130 := by
        rw [fineOuterRadStep_def,
          div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      refine hrad (by nlinarith [b.radLo_pos, fineOuterRadStep_nonneg b N_h,
          Nat.cast_nonneg (α := ℝ) i.1])
        (by linarith [fineOuterRadStep_nonneg b N_h]) ?_
      linarith

/-- Per-edge Cauchy integrand bound via Schwarz–Pick separation (`‖Θ w‖ < 1 / 2`,
`3 / 4 < ‖Θ z‖`) and `‖w - z_e‖ ≤ (1 / 4) * (1 - ‖z_e‖)`. -/
private lemma norm_subarcIntegral_edge_le {Θ : ℂ → ℂ} (hΘ : Complex.IsDiskInnerFunction Θ)
    (hmaps : MapsTo Θ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz_mod : 3 / 4 < ‖Θ z‖) (m : ℕ)
    (e : FineContourHalfEdge Θ) :
    ‖subarcIntegral (e.1.toSubarc r0_h) (fun ξ ↦ (Θ ξ)⁻¹ / (ξ - z) ^ (m + 1))‖ ≤
      (16 * (32 / 3 : ℝ) ^ (m + 1)) *
        ((1 - ‖fineContourHalfMidpoint e‖) /
          ‖1 - star (fineContourHalfMidpoint e) * z‖ ^ (m + 1)) := by
  have hε₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hε₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hband := (garnettFineContour_modulus_band hΘ.differentiableOn
    (fun w hw ↦ hΘ.norm_le_one hw) hε₀ hε₁).2.2.2.2.2.1 e.1 e.2
  have hgeom := fineEdge_geom_bounds e.1
  set z_e := fineContourHalfMidpoint e
  have hze_ball : z_e ∈ ball (0 : ℂ) 1 := (fineContourHalf_properties hΘ).2.1 e
  have hze_lt : ‖z_e‖ < 1 := mem_ball_zero_iff.mp hze_ball
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden_ge : 1 - ‖z_e‖ ≤ ‖1 - star z_e * z‖ := by
    have h1 : 1 - ‖star z_e * z‖ ≤ ‖1 - star z_e * z‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) (star z_e * z)
    rw [norm_mul, norm_star] at h1
    nlinarith [norm_nonneg z_e, norm_nonneg z]
  have hden_pos : 0 < ‖1 - star z_e * z‖ := by linarith
  have hM : ∀ w ∈ (e.1.toSubarc r0_h).arc,
      ‖(Θ w)⁻¹ / (w - z) ^ (m + 1)‖ ≤
        16 * (32 / 3 : ℝ) ^ (m + 1) / ‖1 - star z_e * z‖ ^ (m + 1) := by
    intro w hw
    have ⟨hΘ_gt, hΘ_lt⟩ := hband w hw
    have hw_ball : w ∈ ball (0 : ℂ) 1 :=
      (fineEdge_inUnitDisc hr0_pos hr0_lt e.1).arc_subset_ball hw
    have hsp := TauCeti.pseudoHyperbolicExpr_map_le hΘ.differentiableOn hmaps hz hw_ball
    rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm,
      TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm] at hsp
    have hnum_Θ : (1 / 4 : ℝ) ≤ ‖Θ z - Θ w‖ := by
      have := norm_sub_norm_le (Θ z) (Θ w); linarith
    have hden_Θ : ‖1 - (starRingEnd ℂ) (Θ w) * Θ z‖ ≤ 2 := by
      calc ‖1 - (starRingEnd ℂ) (Θ w) * Θ z‖
          ≤ ‖(1 : ℂ)‖ + ‖(starRingEnd ℂ) (Θ w) * Θ z‖ := norm_sub_le _ _
        _ = 1 + ‖Θ w‖ * ‖Θ z‖ := by rw [norm_one, norm_mul, Complex.norm_conj]
        _ ≤ 2 := by nlinarith [hΘ.norm_le_one hz, norm_nonneg (Θ w), norm_nonneg (Θ z)]
    have hden_Θ_pos : 0 < ‖1 - (starRingEnd ℂ) (Θ w) * Θ z‖ := by
      have h1 : 1 - ‖(starRingEnd ℂ) (Θ w) * Θ z‖ ≤
          ‖1 - (starRingEnd ℂ) (Θ w) * Θ z‖ := by
        simpa using norm_sub_norm_le (1 : ℂ) ((starRingEnd ℂ) (Θ w) * Θ z)
      rw [norm_mul, Complex.norm_conj] at h1
      nlinarith [hΘ.norm_le_one hz, norm_nonneg (Θ z)]
    have hden_w_pos : 0 < ‖1 - (starRingEnd ℂ) w * z‖ := by
      have h1 : 1 - ‖(starRingEnd ℂ) w * z‖ ≤ ‖1 - (starRingEnd ℂ) w * z‖ := by
        simpa using norm_sub_norm_le (1 : ℂ) ((starRingEnd ℂ) w * z)
      rw [norm_mul, Complex.norm_conj] at h1
      nlinarith [mem_ball_zero_iff.mp hw_ball, norm_nonneg w, norm_nonneg z]
    have hsp_lb : (1 / 8 : ℝ) ≤ ‖z - w‖ / ‖1 - (starRingEnd ℂ) w * z‖ :=
      le_trans (by rw [div_le_div_iff₀ (by norm_num) hden_Θ_pos]; nlinarith) hsp
    have hwz_ge1 : (1 / 8 : ℝ) * ‖1 - star w * z‖ ≤ ‖w - z‖ := by
      rw [norm_sub_rev w z, Complex.star_def]
      exact (le_div_iff₀ hden_w_pos).mp hsp_lb
    have hdist_ze : ‖w - z_e‖ ≤ (1 / 4) * (1 - ‖z_e‖) := hgeom.2 w hw
    have hden_cmp : (3 / 4 : ℝ) * ‖1 - star z_e * z‖ ≤ ‖1 - star w * z‖ := by
      have hid : 1 - star z_e * z = (1 - star w * z) + star (w - z_e) * z := by
        rw [star_sub]; ring
      have htri : ‖1 - star z_e * z‖ ≤ ‖1 - star w * z‖ + ‖w - z_e‖ * ‖z‖ := by
        calc ‖1 - star z_e * z‖
            = ‖(1 - star w * z) + star (w - z_e) * z‖ := by rw [hid]
          _ ≤ ‖1 - star w * z‖ + ‖star (w - z_e) * z‖ := norm_add_le _ _
          _ = ‖1 - star w * z‖ + ‖w - z_e‖ * ‖z‖ := by rw [norm_mul, norm_star]
      nlinarith [norm_nonneg (w - z_e)]
    have hwz_ge : (3 / 32 : ℝ) * ‖1 - star z_e * z‖ ≤ ‖w - z‖ := by linarith
    have hinv_le : ‖(Θ w)⁻¹‖ ≤ 16 := by
      rw [norm_inv, inv_le_iff_one_le_mul₀ (by linarith)]; linarith
    have hpow_ge : ((3 / 32 : ℝ) * ‖1 - star z_e * z‖) ^ (m + 1) ≤ ‖w - z‖ ^ (m + 1) :=
      pow_le_pow_left₀ (by positivity) hwz_ge _
    rw [norm_div, norm_pow]
    calc ‖(Θ w)⁻¹‖ / ‖w - z‖ ^ (m + 1)
        ≤ 16 / ((3 / 32 : ℝ) * ‖1 - star z_e * z‖) ^ (m + 1) :=
          div_le_div₀ (by norm_num) hinv_le (by positivity) hpow_ge
      _ = 16 * (32 / 3 : ℝ) ^ (m + 1) / ‖1 - star z_e * z‖ ^ (m + 1) := by
          rw [mul_pow, ← div_div, div_eq_mul_inv (16 : ℝ), ← inv_pow,
            show (3 / 32 : ℝ)⁻¹ = 32 / 3 by norm_num]
  have hsub := hgeom.1 (fun ξ ↦ (Θ ξ)⁻¹ / (ξ - z) ^ (m + 1))
    (16 * (32 / 3 : ℝ) ^ (m + 1) / ‖1 - star z_e * z‖ ^ (m + 1)) (by positivity) hM
  calc ‖subarcIntegral (e.1.toSubarc r0_h) (fun ξ ↦ (Θ ξ)⁻¹ / (ξ - z) ^ (m + 1))‖
      ≤ (1 - ‖z_e‖) *
          (16 * (32 / 3 : ℝ) ^ (m + 1) / ‖1 - star z_e * z‖ ^ (m + 1)) := hsub
    _ = (16 * (32 / 3 : ℝ) ^ (m + 1)) *
          ((1 - ‖z_e‖) / ‖1 - star z_e * z‖ ^ (m + 1)) := by ring

/-- Summability of `1 - ‖z_e‖` over all boundary edges (from `IsDiskCarlesonSequence`). -/
private lemma summable_one_sub_norm_midpoint {Θ : ℂ → ℂ}
    (hΘ : Complex.IsDiskInnerFunction Θ) :
    Summable (fun e : FineContourHalfEdge Θ ↦ 1 - ‖fineContourHalfMidpoint e‖) := by
  obtain ⟨_, hball, _, _, C, hC_pos, hcarl⟩ := fineContourHalf_properties hΘ
  have hnn : ∀ e : FineContourHalfEdge Θ, 0 ≤ 1 - ‖fineContourHalfMidpoint e‖ := fun e ↦
    sub_nonneg.mpr (mem_ball_zero_iff.mp (hball e)).le
  refine summable_of_sum_le hnn (c := C * (2 * Real.pi)) fun s ↦ ?_
  have hs : (∑ e ∈ s, ENNReal.ofReal (1 - ‖fineContourHalfMidpoint e‖)) ≤
      ENNReal.ofReal (C * (2 * Real.pi)) :=
    (sum_le_tsum s).trans hcarl.2.1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ hnn e)] at hs
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hs

/-- Summability of the Carleson kernel series at any `z ∈ ball 0 1`. -/
private lemma summable_carlesonKernel {Θ : ℂ → ℂ} (hΘ : Complex.IsDiskInnerFunction Θ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (m : ℕ) :
    Summable (fun e : FineContourHalfEdge Θ ↦
      (1 - ‖fineContourHalfMidpoint e‖) /
        ‖1 - star (fineContourHalfMidpoint e) * z‖ ^ (m + 1)) := by
  have hball := (fineContourHalf_properties hΘ).2.1
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  refine Summable.of_nonneg_of_le (fun e ↦ div_nonneg
      (sub_nonneg.mpr (mem_ball_zero_iff.mp (hball e)).le) (by positivity))
    (fun e ↦ ?_) ((summable_one_sub_norm_midpoint hΘ).div_const ((1 - ‖z‖) ^ (m + 1)))
  have hden : 1 - ‖z‖ ≤ ‖1 - star (fineContourHalfMidpoint e) * z‖ := by
    have h1 : 1 - ‖star (fineContourHalfMidpoint e) * z‖ ≤
        ‖1 - star (fineContourHalfMidpoint e) * z‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) (star (fineContourHalfMidpoint e) * z)
    rw [norm_mul, norm_star] at h1
    nlinarith [mem_ball_zero_iff.mp (hball e), norm_nonneg z]
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr (mem_ball_zero_iff.mp (hball e)).le)
    (pow_pos (by linarith) _) (pow_le_pow_left₀ (by linarith) hden _)

/-- Cohn's derivative bound on every interior grid point `z ∈ ball 0 1` with
`3 / 4 < ‖Θ z‖`. -/
private lemma norm_iteratedDeriv_le_of_interiorPoint {Θ : ℂ → ℂ}
    (hΘ : Complex.IsDiskInnerFunction Θ) (hmaps : MapsTo Θ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hz_mod : 3 / 4 < ‖Θ z‖)
    (hz_int : FineInteriorPoint M_h N_h S_h r0_h z) :
    ‖iteratedDeriv m (fun w ↦ (Θ w)⁻¹) z‖ ≤
      ((m.factorial : ℝ) / (2 * Real.pi) * (16 * (32 / 3 : ℝ) ^ (m + 1))) *
        ∑' e : FineContourHalfEdge Θ,
          (1 - ‖fineContourHalfMidpoint e‖) /
            ‖1 - star (fineContourHalfMidpoint e) * z‖ ^ (m + 1) := by
  let col := garnettFineColor Θ (1 / 2)
  let g : ℂ → ℂ := fun ξ ↦ (Θ ξ)⁻¹ / (ξ - z) ^ (m + 1)
  let S_ker := ∑' e : FineContourHalfEdge Θ,
    (1 - ‖fineContourHalfMidpoint e‖) / ‖1 - star (fineContourHalfMidpoint e) * z‖ ^ (m + 1)
  have hsum := summable_carlesonKernel hΘ hz m
  have hbound_D : ∀ᶠ D : ℕ in atTop,
      ‖(2 * Real.pi * Complex.I / (m.factorial : ℂ)) *
          iteratedDeriv m (fun w ↦ (Θ w)⁻¹) z‖ ≤
        (16 * (32 / 3 : ℝ) ^ (m + 1)) * S_ker +
          ‖fineOuterCircleSum D col g‖ := by
    have hR_lim : Tendsto fineOuterRadius atTop (nhds 1) :=
      tendsto_fineOuterRadius_nhdsWithin.mono_right nhdsWithin_le_nhds
    filter_upwards [hR_lim.eventually (Ioi_mem_nhds (mem_ball_zero_iff.mp hz))] with D hD
    have heq := garnettFine_inner_cauchy_whiteCells_eq hΘ (ε := 1 / 2)
      (by norm_num) (by norm_num) (by linarith : (1 / 2 : ℝ) ≤ ‖Θ z‖) hz_int m D hD
    dsimp only at heq
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    set E_D := (fineFinsetEdgesUpTo M_h N_h S_h D).filter (fun e ↦
      col (e.leftCell fineInnerNRad_half_ge_two fineNRad_half_ge_two
          (fineNSub_pos (1 / 2))) ≠
      col (e.rightCell fineInnerNRad_half_ge_two fineNRad_half_ge_two
          (fineNSub_pos (1 / 2))))
    let E_D' : Finset (FineContourHalfEdge Θ) :=
      E_D.attach.map ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp (show x.1 ∈ _ from x.2)).2⟩,
        fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    have hsum_le : ‖∑ e ∈ E_D,
        ((if col (e.leftCell fineInnerNRad_half_ge_two fineNRad_half_ge_two
            (fineNSub_pos (1 / 2))) = false then (1 : ℂ) else 0) -
         (if col (e.rightCell fineInnerNRad_half_ge_two fineNRad_half_ge_two
            (fineNSub_pos (1 / 2))) = false then (1 : ℂ) else 0)) *
          fineEdgeSign e * subarcIntegral (e.toSubarc r0_h) g‖ ≤
        ∑ e ∈ E_D', (16 * (32 / 3 : ℝ) ^ (m + 1)) *
          ((1 - ‖fineContourHalfMidpoint e‖) /
            ‖1 - star (fineContourHalfMidpoint e) * z‖ ^ (m + 1)) := by
      refine (norm_sum_le _ _).trans ?_
      rw [← Finset.sum_attach E_D, Finset.sum_map]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [norm_mul, norm_mul, norm_fineEdgeSign, mul_one]
      have hw_le : ‖(if col (x.1.leftCell fineInnerNRad_half_ge_two fineNRad_half_ge_two
              (fineNSub_pos (1 / 2))) = false then (1 : ℂ) else 0) -
            (if col (x.1.rightCell fineInnerNRad_half_ge_two fineNRad_half_ge_two
              (fineNSub_pos (1 / 2))) = false then (1 : ℂ) else 0)‖ ≤ 1 := by
        split_ifs <;> norm_num
      exact (mul_le_of_le_one_left (norm_nonneg _) hw_le).trans
        (norm_subarcIntegral_edge_le hΘ hmaps hz hz_mod m
          ⟨x.1, (Finset.mem_filter.mp (show x.1 ∈ _ from x.2)).2⟩)
    refine hsum_le.trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (hsum.sum_le_tsum E_D' fun e _ ↦ div_nonneg
      (sub_nonneg.mpr (mem_ball_zero_iff.mp ((fineContourHalf_properties hΘ).2.1 e)).le)
      (by positivity)) (by positivity)
  have hlim : Tendsto (fun D : ℕ ↦ (16 * (32 / 3 : ℝ) ^ (m + 1)) * S_ker +
      ‖fineOuterCircleSum D col g‖)
      atTop (nhds ((16 * (32 / 3 : ℝ) ^ (m + 1)) * S_ker)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_fineHalfOuterCircleSum_zero hΘ hz hm).norm
  have hle_mul : ‖(2 * Real.pi * Complex.I / (m.factorial : ℂ)) *
      iteratedDeriv m (fun w ↦ (Θ w)⁻¹) z‖ ≤ (16 * (32 / 3 : ℝ) ^ (m + 1)) * S_ker :=
    ge_of_tendsto hlim hbound_D
  rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_natCast,
    Complex.norm_ofNat] at hle_mul
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  calc ‖iteratedDeriv m (fun w ↦ (Θ w)⁻¹) z‖
      = (m.factorial : ℝ) / (2 * Real.pi) *
          ((2 * Real.pi / (m.factorial : ℝ)) *
            ‖iteratedDeriv m (fun w ↦ (Θ w)⁻¹) z‖) := by
        field_simp [hfac_pos.ne', Real.pi_pos.ne']
    _ ≤ (m.factorial : ℝ) / (2 * Real.pi) * ((16 * (32 / 3 : ℝ) ^ (m + 1)) * S_ker) :=
        mul_le_mul_of_nonneg_left hle_mul (by positivity)
    _ = ((m.factorial : ℝ) / (2 * Real.pi) * (16 * (32 / 3 : ℝ) ^ (m + 1))) * S_ker := by ring

end EdgeEstimates

/-! ### 2. Density of Interior Grid Points and Main Theorem -/

section MainTheorem

private lemma exists_mem_Ioo_not_mem_countable {a b : ℝ} (hab : a < b) {S : Set ℝ}
    (hS : S.Countable) : ∃ x ∈ Ioo a b, x ∉ S := by
  by_contra hall; push Not at hall
  have hsub : Ioo a b ⊆ S := hall
  have hpos : (0 : ℝ≥0∞) < volume (Ioo a b) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have h0 : volume S = 0 := hS.measure_zero volume
  exact hpos.ne' (le_antisymm ((measure_mono hsub).trans h0.le) bot_le)

private lemma polar_eq_iff {r θ r₁ θ₁ : ℝ} (hr0 : 0 < r) (hθ0 : 0 < θ)
    (hθ2 : θ < 2 * Real.pi) (hr1 : 0 ≤ r₁) (hθ1 : θ₁ ∈ Icc (0 : ℝ) (2 * Real.pi))
    (heq : pcirc r₁ θ₁ = pcirc r θ) : r₁ = r ∧ θ₁ = θ := by
  have hr_eq : r₁ = r := by
    have hn := congrArg norm heq; rwa [norm_pcirc hr1, norm_pcirc hr0.le] at hn
  subst hr_eq
  have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr0.ne') heq
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hdiff : θ₁ - θ = (n : ℝ) * (2 * Real.pi) := by
    have h1 : ((θ₁ - θ : ℝ) : ℂ) * Complex.I =
        (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; linear_combination hn
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h1)
  have hn0 : n = 0 := by
    have hpi := Real.pi_pos
    have h1 : n < 1 := by exact_mod_cast (by nlinarith [hθ1.1, hθ1.2] : (n : ℝ) < 1)
    have h2 : -1 < n := by exact_mod_cast (by nlinarith [hθ1.1, hθ1.2] : (-1 : ℝ) < (n : ℝ))
    omega
  exact ⟨rfl, by rw [hn0, Int.cast_zero, zero_mul] at hdiff; linarith⟩

private lemma find_band {N : ℕ} {step a u : ℝ} (hst : 0 < step) (hau : a < u)
    (huN : u < a + (N : ℝ) * step) (hne : ∀ k : Fin (N + 1), u ≠ a + (k.1 : ℝ) * step) :
    ∃ k : Fin N, a + (k.1 : ℝ) * step < u ∧ u < a + ((k.1 : ℝ) + 1) * step := by
  let k := Nat.floor ((u - a) / step)
  have hq_nn : 0 ≤ (u - a) / step := div_nonneg (by linarith) hst.le
  have hk_lt : k < N := (Nat.floor_lt hq_nn).mpr ((div_lt_iff₀ hst).mpr (by linarith))
  have hk_le : (k : ℝ) * step ≤ u - a := (le_div_iff₀ hst).mp (Nat.floor_le hq_nn)
  have hk_gt : u - a < ((k : ℝ) + 1) * step := (div_lt_iff₀ hst).mp (Nat.lt_floor_add_one _)
  have hneq := hne ⟨k, by omega⟩
  exact ⟨⟨k, hk_lt⟩, lt_of_le_of_ne (by linarith) hneq.symm, by linarith⟩

private lemma annulusRadLo_le_box_radLo (b : Complex.GarnettDyadicBox) :
    annulusRadLo ≤ b.radLo := by
  rw [annulusRadLo_def, Complex.GarnettDyadicBox.radLo_def,
    Complex.GarnettDyadicBox.width_def]
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ b.depth := one_le_pow₀ one_le_two
  have hdiv : 2 * Real.pi / (32 * (2 : ℝ) ^ b.depth) ≤ 2 * Real.pi / 32 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  linarith

private lemma fineHalfInteriorPoint_core_of_lt {r θ : ℝ} (hr0 : 0 < r) (hlt : r < r0_h) :
    FineInteriorPoint M_h N_h S_h r0_h (pcirc r θ) := by
  refine ⟨.core, ?_, fun c hc hmem ↦ ?_⟩
  · rw [fineCellInterior_core, mem_ball_zero_iff, norm_pcirc hr0.le]; exact hlt
  · cases c with
    | core => exact hc rfl
    | inner k j =>
        rw [fineCell_cellSet_inner] at hmem
        rw [Complex.mem_garnettPolarBox_iff] at hmem
        rcases hmem with ⟨r₁, ⟨hr1', _⟩, θ₁, _, heq⟩
        have hdr : 0 ≤ fineInnerRadStep r0_h M_h := by
          rw [fineInnerRadStep_def]
          exact div_nonneg (by linarith [hr0_lt]) (Nat.cast_nonneg _)
        have hr1_nn : 0 ≤ r₁ := by nlinarith [hr0_pos, Nat.cast_nonneg (α := ℝ) k.1]
        have hn := congrArg norm heq; rw [norm_pcirc hr1_nn, norm_pcirc hr0.le] at hn
        nlinarith [Nat.cast_nonneg (α := ℝ) k.1]
    | outer b i j =>
        rw [fineCell_cellSet_outer] at hmem
        rw [Complex.mem_garnettPolarBox_iff] at hmem
        rcases hmem with ⟨r₁, ⟨hr1', _⟩, θ₁, _, heq⟩
        have hr1_nn : 0 ≤ r₁ := by
          nlinarith [b.radLo_pos, fineOuterRadStep_nonneg b N_h,
            Nat.cast_nonneg (α := ℝ) i.1]
        have hn := congrArg norm heq; rw [norm_pcirc hr1_nn, norm_pcirc hr0.le] at hn
        nlinarith [annulusRadLo_le_box_radLo b, fineOuterRadStep_nonneg b N_h,
          Nat.cast_nonneg (α := ℝ) i.1, hr0_lt]

private lemma fineHalfInteriorPoint_inner_of_mem {r θ : ℝ} (hr0 : 0 < r) (hr_gt : r0_h < r)
    (hr_lt : r < annulusRadLo) (hθ0 : 0 < θ) (hθ2 : θ < 2 * Real.pi)
    (hr_avoid : ∀ k : Fin (M_h + 1), r ≠ r0_h + (k.1 : ℝ) * fineInnerRadStep r0_h M_h)
    (hθ_avoid : ∀ j : Fin (64 * S_h + 1), θ ≠ (j.1 : ℝ) * fineInnerAngStep S_h) :
    FineInteriorPoint M_h N_h S_h r0_h (pcirc r θ) := by
  have hdr_pos : 0 < fineInnerRadStep r0_h M_h := by
    rw [fineInnerRadStep_def]
    exact div_pos (by linarith [hr0_lt]) (Nat.cast_pos.mpr hM0)
  have hdθ_pos : 0 < fineInnerAngStep S_h := by
    rw [fineInnerAngStep_def]; have : (0 : ℝ) < (S_h : ℝ) := Nat.cast_pos.mpr hS0
    positivity
  have hr_top : r0_h + (M_h : ℝ) * fineInnerRadStep r0_h M_h =
      annulusRadLo := by
    rw [fineInnerRadStep_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hM0.ne')]; ring
  have hθ_top : 0 + ((64 * S_h : ℕ) : ℝ) * fineInnerAngStep S_h = 2 * Real.pi := by
    rw [zero_add, fineInnerAngStep_def]; push_cast
    field_simp [Nat.cast_ne_zero.mpr hS0.ne']
  obtain ⟨k₀, hk1, hk2⟩ := find_band hdr_pos hr_gt (by rw [hr_top]; exact hr_lt) hr_avoid
  obtain ⟨j₀, hj1, hj2⟩ := find_band hdθ_pos hθ0 (by rw [hθ_top]; exact hθ2)
    fun j h ↦ hθ_avoid j (by simpa using h)
  rw [zero_add] at hj1 hj2
  refine ⟨.inner k₀ j₀, ?_, fun c hc hmem ↦ ?_⟩
  · rw [fineCellInterior_inner]
    exact ⟨(r, θ), ⟨⟨hk1, hk2⟩, ⟨hj1, hj2⟩⟩, rfl⟩
  · cases c with
    | core =>
        rw [GarnettFineCell.cellSet_core, mem_closedBall_zero_iff,
          norm_pcirc hr0.le] at hmem
        linarith
    | inner k j =>
        rw [fineCell_cellSet_inner] at hmem
        rw [Complex.mem_garnettPolarBox_iff] at hmem
        rcases hmem with ⟨r₁, ⟨hr1', hr2'⟩, θ₁, ⟨hθ1', hθ2'⟩, heq⟩
        have hθ1_mem : θ₁ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
          have hj_le : (j.1 : ℝ) + 1 ≤ ((64 * S_h : ℕ) : ℝ) := by exact_mod_cast j.isLt
          exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) j.1], by nlinarith [hθ_top]⟩
        obtain ⟨rfl, rfl⟩ := polar_eq_iff hr0 hθ0 hθ2
          (by nlinarith [hr0_pos, Nat.cast_nonneg (α := ℝ) k.1]) hθ1_mem heq
        have hk_eq : k = k₀ := Fin.ext (by
          have h1 : (k.1 : ℝ) < (k₀.1 : ℝ) + 1 := by
            nlinarith only [hk1, hk2, hr1', hr2', hdr_pos]
          have h2 : (k₀.1 : ℝ) < (k.1 : ℝ) + 1 := by
            nlinarith only [hk1, hk2, hr1', hr2', hdr_pos]
          have h1' : k.1 < k₀.1 + 1 := by exact_mod_cast h1
          have h2' : k₀.1 < k.1 + 1 := by exact_mod_cast h2
          omega)
        have hj_eq : j = j₀ := Fin.ext (by
          have h1 : (j.1 : ℝ) < (j₀.1 : ℝ) + 1 := by
            nlinarith only [hj1, hj2, hθ1', hθ2', hdθ_pos]
          have h2 : (j₀.1 : ℝ) < (j.1 : ℝ) + 1 := by
            nlinarith only [hj1, hj2, hθ1', hθ2', hdθ_pos]
          have h1' : j.1 < j₀.1 + 1 := by exact_mod_cast h1
          have h2' : j₀.1 < j.1 + 1 := by exact_mod_cast h2
          omega)
        exact hc (by rw [hk_eq, hj_eq])
    | outer b i j =>
        rw [fineCell_cellSet_outer] at hmem
        rw [Complex.mem_garnettPolarBox_iff] at hmem
        rcases hmem with ⟨r₁, ⟨hr1', _⟩, θ₁, _, heq⟩
        have hr1_nn : 0 ≤ r₁ := by
          nlinarith [b.radLo_pos, fineOuterRadStep_nonneg b N_h,
            Nat.cast_nonneg (α := ℝ) i.1]
        have hn := congrArg norm heq; rw [norm_pcirc hr1_nn, norm_pcirc hr0.le] at hn
        nlinarith [annulusRadLo_le_box_radLo b, fineOuterRadStep_nonneg b N_h,
          Nat.cast_nonneg (α := ℝ) i.1]

private lemma fineHalfInteriorPoint_outer_of_mem {r θ : ℝ} (hr0 : 0 < r)
    (hr_gt : annulusRadLo < r) (hr_lt1 : r < 1) (hθ0 : 0 < θ) (hθ2 : θ < 2 * Real.pi)
    (hr_avoid : ∀ (d : ℕ) (i : Fin (N_h + 1)),
      r ≠ (1 - 2 * Real.pi / (32 * (2 : ℝ) ^ d)) +
        (i.1 : ℝ) * (2 * Real.pi / (32 * (2 : ℝ) ^ d) / (2 * (N_h : ℝ))))
    (hθ_avoid : ∀ (d n : ℕ),
      θ ≠ (n : ℝ) * (2 * Real.pi / (32 * (2 : ℝ) ^ d * (2 * (S_h : ℝ))))) :
    FineInteriorPoint M_h N_h S_h r0_h (pcirc r θ) := by
  have hS0' := hS0
  have hd_ex : ∃ d : ℕ, 1 - 2 * Real.pi / (32 * (2 : ℝ) ^ d) < r ∧
      r < 1 - 2 * Real.pi / (32 * (2 : ℝ) ^ (d + 1)) := by
    have hreach : ∃ d : ℕ, r < 1 - 2 * Real.pi / (32 * (2 : ℝ) ^ (d + 1)) := by
      obtain ⟨d, hd⟩ := (tendsto_fineOuterRadius_nhdsWithin.mono_right
        nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hr_lt1) |> Filter.eventually_atTop.mp
      refine ⟨d, ?_⟩
      have h1 := hd d le_rfl
      rw [fineOuterRadius_def] at h1
      have : 2 * Real.pi / (32 * (2 : ℝ) ^ (d + 1)) = Real.pi / (32 * (2 : ℝ) ^ d) := by
        rw [pow_succ]; ring
      linarith
    let d₀ := Nat.find hreach
    have hd_hi : r < 1 - 2 * Real.pi / (32 * (2 : ℝ) ^ (d₀ + 1)) := Nat.find_spec hreach
    have hd_lo : 1 - 2 * Real.pi / (32 * (2 : ℝ) ^ d₀) < r := by
      cases hd0 : d₀ with
      | zero => simpa [annulusRadLo_def] using hr_gt
      | succ d' =>
          have hnot : ¬(r < 1 - 2 * Real.pi / (32 * (2 : ℝ) ^ (d' + 1))) :=
            Nat.find_min hreach (by omega)
          have hne : r ≠ 1 - 2 * Real.pi / (32 * (2 : ℝ) ^ (d' + 1)) := by
            simpa using hr_avoid (d' + 1) ⟨0, by omega⟩
          exact lt_of_le_of_ne (not_lt.mp hnot) hne.symm
    exact ⟨d₀, hd_lo, hd_hi⟩
  obtain ⟨d₀, hd_lo, hd_hi⟩ := hd_ex
  set w_d : ℝ := 2 * Real.pi / (32 * (2 : ℝ) ^ d₀)
  have hw_d_pos : 0 < w_d := by dsimp [w_d]; positivity
  have hstep_r_pos : 0 < w_d / (2 * (N_h : ℝ)) := by
    have : (0 : ℝ) < (N_h : ℝ) := Nat.cast_pos.mpr hN0; positivity
  have hstep_θ_pos : 0 < w_d / (2 * (S_h : ℝ)) := by
    have : (0 : ℝ) < (S_h : ℝ) := Nat.cast_pos.mpr hS0'; positivity
  have hr_top : (1 - w_d) + (N_h : ℝ) * (w_d / (2 * (N_h : ℝ))) =
      1 - 2 * Real.pi / (32 * (2 : ℝ) ^ (d₀ + 1)) := by
    dsimp [w_d]; rw [pow_succ]
    field_simp [Nat.cast_ne_zero.mpr hN0.ne', pow_ne_zero d₀ two_ne_zero]; ring
  obtain ⟨i₀, hi1, hi2⟩ := find_band hstep_r_pos hd_lo (by rw [hr_top]; exact hd_hi)
    fun i ↦ hr_avoid d₀ i
  set Ntot := 32 * 2 ^ d₀ * (2 * S_h)
  have hθ_top : 0 + (Ntot : ℝ) * (w_d / (2 * (S_h : ℝ))) = 2 * Real.pi := by
    rw [zero_add]; dsimp [Ntot, w_d]; push_cast
    field_simp [Nat.cast_ne_zero.mpr hS0'.ne', pow_ne_zero d₀ two_ne_zero]
  obtain ⟨m₀, hm1, hm2⟩ := find_band hstep_θ_pos hθ0 (by rw [hθ_top]; exact hθ2)
    fun m_i h ↦ hθ_avoid d₀ m_i.1 (by
      have hdiv : w_d / (2 * (S_h : ℝ)) =
          2 * Real.pi / (32 * (2 : ℝ) ^ d₀ * (2 * (S_h : ℝ))) := by
        dsimp [w_d]; rw [div_div]
      rwa [zero_add, hdiv] at h)
  rw [zero_add] at hm1 hm2
  let k₀ : Fin (32 * 2 ^ d₀) := ⟨m₀.1 / (2 * S_h),
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [Ntot, mul_comm] using m₀.isLt)⟩
  let j₀ : Fin (2 * S_h) := ⟨m₀.1 % (2 * S_h), Nat.mod_lt _ (by omega)⟩
  let b₀ : Complex.GarnettDyadicBox := ⟨d₀, k₀.1, k₀.isLt⟩
  have hb₀_rlo : b₀.radLo = 1 - w_d := by
    rw [Complex.GarnettDyadicBox.radLo_def, Complex.GarnettDyadicBox.width_def]
  have hb₀_rstep : fineOuterRadStep b₀ N_h = w_d / (2 * (N_h : ℝ)) := by
    rw [fineOuterRadStep_def, Complex.GarnettDyadicBox.width_def]
  have hb₀_astep : fineOuterAngStep b₀ S_h = w_d / (2 * (S_h : ℝ)) := by
    rw [fineOuterAngStep_def, Complex.GarnettDyadicBox.width_def]
  have hb₀_ang : b₀.angleLeft + (j₀.1 : ℝ) * fineOuterAngStep b₀ S_h =
      (m₀.1 : ℝ) * (w_d / (2 * (S_h : ℝ))) := by
    rw [Complex.GarnettDyadicBox.angleLeft_def, hb₀_astep, Complex.GarnettDyadicBox.width_def]
    have hdm : ((m₀.1 / (2 * S_h) : ℕ) : ℝ) * (2 * (S_h : ℝ)) +
        ((m₀.1 % (2 * S_h) : ℕ) : ℝ) = (m₀.1 : ℝ) := by
      exact_mod_cast (by linarith [Nat.div_add_mod m₀.1 (2 * S_h)] :
        m₀.1 / (2 * S_h) * (2 * S_h) + m₀.1 % (2 * S_h) = m₀.1)
    dsimp [b₀, k₀, j₀, w_d]
    field_simp [Nat.cast_ne_zero.mpr hS0'.ne', pow_ne_zero d₀ two_ne_zero]
    nlinarith only [hdm, Real.pi_pos]
  refine ⟨.outer b₀ i₀ j₀, ?_, fun c hc hmem ↦ ?_⟩
  · rw [fineCellInterior_outer]
    refine ⟨(r, θ), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩
    · rwa [hb₀_rlo, hb₀_rstep]
    · rwa [hb₀_rlo, hb₀_rstep]
    · rwa [hb₀_ang]
    · rw [add_mul, one_mul, ← add_assoc, hb₀_ang, hb₀_astep]; linarith
  · cases c with
    | core =>
        rw [GarnettFineCell.cellSet_core, mem_closedBall_zero_iff,
          norm_pcirc hr0.le] at hmem
        linarith [hr0_lt]
    | inner k j =>
        rw [fineCell_cellSet_inner] at hmem
        rw [Complex.mem_garnettPolarBox_iff] at hmem
        rcases hmem with ⟨r₁, ⟨hr1', hr2'⟩, θ₁, _, heq⟩
        have hdr : 0 ≤ fineInnerRadStep r0_h M_h := by
          rw [fineInnerRadStep_def]
          exact div_nonneg (by linarith [hr0_lt]) (Nat.cast_nonneg _)
        have hr2_le : r₁ ≤ annulusRadLo := by
          have hk : (k.1 : ℝ) + 1 ≤ (M_h : ℝ) := by exact_mod_cast k.isLt
          have : r0_h + ((k.1 : ℝ) + 1) * fineInnerRadStep r0_h M_h ≤
              annulusRadLo := by
            rw [fineInnerRadStep_def, ← le_sub_iff_add_le', mul_div_assoc',
              div_le_iff₀ (Nat.cast_pos.mpr hM0)]
            nlinarith [hr0_lt]
          linarith
        have hr1_nn : 0 ≤ r₁ := by nlinarith [hr0_pos, Nat.cast_nonneg (α := ℝ) k.1]
        have hn := congrArg norm heq; rw [norm_pcirc hr1_nn, norm_pcirc hr0.le] at hn
        linarith
    | outer b i j =>
        rw [fineCell_cellSet_outer] at hmem
        rw [Complex.mem_garnettPolarBox_iff] at hmem
        rcases hmem with ⟨r₁, ⟨hr1', hr2'⟩, θ₁, ⟨hθ1', hθ2'⟩, heq⟩
        have hr1_nn : 0 ≤ r₁ := by
          have : 0 ≤ (i.1 : ℝ) * fineOuterRadStep b N_h :=
            mul_nonneg (Nat.cast_nonneg _) (fineOuterRadStep_nonneg b N_h)
          linarith only [hr1', b.radLo_pos, this]
        have hθ1_mem : θ₁ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
          have hstep_nn : 0 ≤ fineOuterAngStep b S_h := by
            rw [fineOuterAngStep_def,
              Complex.GarnettDyadicBox.width_def]; positivity
          have hlo_nn : 0 ≤ b.angleLeft := by
            rw [Complex.GarnettDyadicBox.angleLeft_def,
              Complex.GarnettDyadicBox.width_def]; positivity
          have hhi_le : b.angleLeft + ((j.1 : ℝ) + 1) * fineOuterAngStep b S_h ≤
              2 * Real.pi := by
            rw [Complex.GarnettDyadicBox.angleLeft_def,
              fineOuterAngStep_def,
              Complex.GarnettDyadicBox.width_def]
            have hj_le : (j.1 : ℝ) + 1 ≤ 2 * (S_h : ℝ) := by exact_mod_cast j.isLt
            have hk_le : (b.idx : ℝ) + 1 ≤ 32 * (2 : ℝ) ^ b.depth := by
              exact_mod_cast b.idx_lt
            have hSpos : (0 : ℝ) < (S_h : ℝ) := Nat.cast_pos.mpr hS0'
            have h1 : ((j.1 : ℝ) + 1) *
                (2 * Real.pi / (32 * (2 : ℝ) ^ b.depth) / (2 * (S_h : ℝ))) ≤
                2 * Real.pi / (32 * (2 : ℝ) ^ b.depth) := by
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              have hw_nn : 0 ≤ 2 * Real.pi / (32 * (2 : ℝ) ^ b.depth) := by positivity
              nlinarith only [hj_le, hw_nn]
            have h2 : ((b.idx : ℝ) + 1) * (2 * Real.pi / (32 * (2 : ℝ) ^ b.depth)) ≤
                2 * Real.pi := by
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]
              nlinarith only [hk_le, Real.pi_pos]
            linarith only [h1, h2]
          have hmul_nn : 0 ≤ (j.1 : ℝ) * fineOuterAngStep b S_h :=
            mul_nonneg (Nat.cast_nonneg _) hstep_nn
          exact ⟨by linarith only [hθ1', hlo_nn, hmul_nn], hθ2'.trans hhi_le⟩
        obtain ⟨rfl, rfl⟩ := polar_eq_iff hr0 hθ0 hθ2 hr1_nn hθ1_mem heq
        have hrb_lo : b.radLo ≤ r₁ := by
          have : 0 ≤ (i.1 : ℝ) * fineOuterRadStep b N_h :=
            mul_nonneg (Nat.cast_nonneg _) (fineOuterRadStep_nonneg b N_h)
          linarith only [hr1', this]
        have hrb_hi : r₁ ≤ b.radHi := by
          have hi : (i.1 : ℝ) + 1 ≤ (N_h : ℝ) := by exact_mod_cast i.isLt
          have hNpos : (0 : ℝ) < (N_h : ℝ) := Nat.cast_pos.mpr hN0
          have h1 : b.radLo + ((i.1 : ℝ) + 1) * fineOuterRadStep b N_h ≤ b.radHi := by
            rw [fineOuterRadStep_def,
              Complex.GarnettDyadicBox.radLo_def, Complex.GarnettDyadicBox.radHi_def,
              mul_div_assoc', ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
            nlinarith only [hi, b.width_pos]
          linarith only [hr2', h1]
        have hd_eq : b.depth = d₀ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hpow : (2 : ℝ) ^ (b.depth + 1) ≤ (2 : ℝ) ^ d₀ :=
              pow_le_pow_right₀ one_le_two (by omega)
            have hle : b.radHi ≤ 1 - 2 * Real.pi / (32 * (2 : ℝ) ^ d₀) := by
              rw [Complex.GarnettDyadicBox.radHi_def, Complex.GarnettDyadicBox.width_def]
              have hdiv : 2 * Real.pi / (32 * (2 : ℝ) ^ d₀) ≤
                  2 * Real.pi / (32 * (2 : ℝ) ^ (b.depth + 1)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
              have h2 : 2 * Real.pi / (32 * (2 : ℝ) ^ b.depth) / 2 =
                  2 * Real.pi / (32 * (2 : ℝ) ^ (b.depth + 1)) := by rw [pow_succ]; ring
              linarith
            dsimp only [w_d] at hd_lo
            linarith only [hrb_hi, hle, hd_lo]
          · have hpow : (2 : ℝ) ^ (d₀ + 1) ≤ (2 : ℝ) ^ b.depth :=
              pow_le_pow_right₀ one_le_two (by omega)
            have hge : 1 - 2 * Real.pi / (32 * (2 : ℝ) ^ (d₀ + 1)) ≤ b.radLo := by
              rw [Complex.GarnettDyadicBox.radLo_def, Complex.GarnettDyadicBox.width_def]
              have hdiv : 2 * Real.pi / (32 * (2 : ℝ) ^ b.depth) ≤
                  2 * Real.pi / (32 * (2 : ℝ) ^ (d₀ + 1)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
              linarith
            linarith only [hrb_lo, hge, hd_hi]
        have hb_rlo : b.radLo = 1 - w_d := by
          rw [Complex.GarnettDyadicBox.radLo_def, Complex.GarnettDyadicBox.width_def, hd_eq]
        have hb_rstep : fineOuterRadStep b N_h = w_d / (2 * (N_h : ℝ)) := by
          rw [fineOuterRadStep_def,
            Complex.GarnettDyadicBox.width_def, hd_eq]
        have hi_eq : i = i₀ := Fin.ext (by
          rw [hb_rlo, hb_rstep] at hr1' hr2'
          have h1 : (i.1 : ℝ) < (i₀.1 : ℝ) + 1 := by
            nlinarith only [hi1, hi2, hr1', hr2', hstep_r_pos]
          have h2 : (i₀.1 : ℝ) < (i.1 : ℝ) + 1 := by
            nlinarith only [hi1, hi2, hr1', hr2', hstep_r_pos]
          have h1' : i.1 < i₀.1 + 1 := by exact_mod_cast h1
          have h2' : i₀.1 < i.1 + 1 := by exact_mod_cast h2
          omega)
        have hb_astep : fineOuterAngStep b S_h = w_d / (2 * (S_h : ℝ)) := by
          rw [fineOuterAngStep_def,
            Complex.GarnettDyadicBox.width_def, hd_eq]
        have hb_ang : b.angleLeft + (j.1 : ℝ) * fineOuterAngStep b S_h =
            ((b.idx * (2 * S_h) + j.1 : ℕ) : ℝ) * (w_d / (2 * (S_h : ℝ))) := by
          rw [Complex.GarnettDyadicBox.angleLeft_def, hb_astep,
            Complex.GarnettDyadicBox.width_def, hd_eq]
          dsimp [w_d]; push_cast
          field_simp [Nat.cast_ne_zero.mpr hS0'.ne', pow_ne_zero d₀ two_ne_zero]
        have hm_eq : b.idx * (2 * S_h) + j.1 = m₀.1 := by
          rw [hb_ang] at hθ1'
          rw [add_mul, one_mul, ← add_assoc, hb_ang, hb_astep] at hθ2'
          have h1 : ((b.idx * (2 * S_h) + j.1 : ℕ) : ℝ) < (m₀.1 : ℝ) + 1 := by
            nlinarith only [hm1, hm2, hθ1', hθ2', hstep_θ_pos]
          have h2 : (m₀.1 : ℝ) < ((b.idx * (2 * S_h) + j.1 : ℕ) : ℝ) + 1 := by
            nlinarith only [hm1, hm2, hθ1', hθ2', hstep_θ_pos]
          have h1' : b.idx * (2 * S_h) + j.1 < m₀.1 + 1 := by exact_mod_cast h1
          have h2' : m₀.1 < b.idx * (2 * S_h) + j.1 + 1 := by exact_mod_cast h2
          omega
        have hk_eq : b.idx = b₀.idx := by
          have h1 : (b.idx * (2 * S_h) + j.1) / (2 * S_h) = b.idx := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt j.isLt,
              zero_add]
          rw [← h1, hm_eq]
        have hj_eq : j = j₀ := Fin.ext (by
          have h1 : (b.idx * (2 * S_h) + j.1) % (2 * S_h) = j.1 :=
            Nat.mul_add_mod_of_lt j.isLt
          rw [← h1, hm_eq])
        have hb_eq : b = b₀ := Complex.GarnettDyadicBox.ext hd_eq hk_eq
        exact hc (by rw [hb_eq, hi_eq, hj_eq])

/-- The set of interior grid points is dense in `Metric.ball (0 : ℂ) 1`. -/
private lemma exists_fineHalfInteriorPoint_near {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ ball z ε ∩ ball (0 : ℂ) 1, FineInteriorPoint M_h N_h S_h r0_h w := by
  let badRad : Set ℝ :=
    {r0_h, annulusRadLo} ∪
    Set.range (fun k : Fin (M_h + 1) ↦ r0_h + (k.1 : ℝ) * fineInnerRadStep r0_h M_h) ∪
    Set.range (fun p : ℕ × Fin (N_h + 1) ↦
      (1 - 2 * Real.pi / (32 * (2 : ℝ) ^ p.1)) +
        (p.2.1 : ℝ) * (2 * Real.pi / (32 * (2 : ℝ) ^ p.1) / (2 * (N_h : ℝ))))
  let badAng : Set ℝ :=
    {0, 2 * Real.pi} ∪
    Set.range (fun j : Fin (64 * S_h + 1) ↦ (j.1 : ℝ) * fineInnerAngStep S_h) ∪
    Set.range (fun p : ℕ × ℕ ↦
      (p.2 : ℝ) * (2 * Real.pi / (32 * (2 : ℝ) ^ p.1 * (2 * (S_h : ℝ)))))
  have hbadRad_cnt : badRad.Countable :=
    ((Set.to_countable _).union (Set.countable_range _)).union (Set.countable_range _)
  have hbadAng_cnt : badAng.Countable :=
    ((Set.to_countable _).union (Set.countable_range _)).union (Set.countable_range _)
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set δ₀ := min (ε / 4) ((1 - ‖z‖) / 4)
  have hδ₀ : 0 < δ₀ := lt_min (by linarith) (by linarith)
  let z' : ℂ := if z.im = 0 then z + (δ₀ : ℂ) * Complex.I else z
  have hz'_dist : ‖z' - z‖ < ε / 2 := by
    dsimp [z']; split_ifs
    · rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ₀.le,
        Complex.norm_I, mul_one]
      exact (min_le_left _ _).trans_lt (by linarith)
    · rw [sub_self, norm_zero]; linarith
  have hz'_ball : z' ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    dsimp [z']; split_ifs
    · calc ‖z + (δ₀ : ℂ) * Complex.I‖
          ≤ ‖z‖ + ‖(δ₀ : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = ‖z‖ + δ₀ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ₀.le,
            Complex.norm_I, mul_one]
        _ ≤ ‖z‖ + (1 - ‖z‖) / 4 := by linarith [min_le_right (ε / 4) ((1 - ‖z‖) / 4)]
        _ < 1 := by linarith
    · exact hz_lt
  have hz'_im : z'.im ≠ 0 := by
    dsimp [z']; split_ifs with h0
    · simp [h0, hδ₀.ne']
    · exact h0
  have hz'_ne : z' ≠ 0 := fun h0 ↦ hz'_im (by rw [h0]; simp)
  let r' := ‖z'‖
  have hr'_pos : 0 < r' := norm_pos_iff.mpr hz'_ne
  have hr'_lt : r' < 1 := mem_ball_zero_iff.mp hz'_ball
  let θ' := if 0 < z'.arg then z'.arg else z'.arg + 2 * Real.pi
  have hθ'_mem : θ' ∈ Ioo (0 : ℝ) (2 * Real.pi) := by
    dsimp [θ']; split_ifs with hpos
    · exact ⟨hpos, (Complex.arg_le_pi z').trans_lt (by linarith [Real.pi_pos])⟩
    · have hgt : -Real.pi < z'.arg := Complex.neg_pi_lt_arg z'
      have hne0 : z'.arg ≠ 0 := fun h0 ↦ hz'_im (by
        have h1 := Complex.sin_arg z'; rw [h0, Real.sin_zero] at h1
        rcases div_eq_zero_iff.mp h1.symm with h | h
        · exact h
        · exact absurd h hr'_pos.ne')
      exact ⟨by linarith [Real.pi_pos], by linarith [lt_of_le_of_ne (not_lt.mp hpos) hne0]⟩
  have hz'_eq : pcirc r' θ' = z' := by
    dsimp [pcirc, r', θ']; split_ifs
    · exact Complex.norm_mul_exp_arg_mul_I z'
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        show (2 : ℂ) * (Real.pi : ℂ) * Complex.I = 2 * Real.pi * Complex.I from rfl,
        Complex.exp_two_pi_mul_I, mul_one]
      exact Complex.norm_mul_exp_arg_mul_I z'
  set δ := min (ε / 8) (min (min r' (1 - r')) (min θ' (2 * Real.pi - θ')) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by
    have := hθ'_mem.1; have := hθ'_mem.2
    exact half_pos (lt_min (lt_min hr'_pos (by linarith)) (lt_min (by linarith) (by linarith))))
  obtain ⟨r, ⟨hr1, hr2⟩, hr_good⟩ :=
    exists_mem_Ioo_not_mem_countable (by linarith : r' - δ < r' + δ) hbadRad_cnt
  obtain ⟨θ, ⟨hθ1, hθ2⟩, hθ_good⟩ :=
    exists_mem_Ioo_not_mem_countable (by linarith : θ' - δ < θ' + δ) hbadAng_cnt
  have hδ_r : δ ≤ min r' (1 - r') / 2 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
  have hδ_θ : δ ≤ min θ' (2 * Real.pi - θ') / 2 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
  have hr0 : 0 < r := by linarith [min_le_left r' (1 - r')]
  have hr_lt1 : r < 1 := by linarith [min_le_right r' (1 - r')]
  have hθ0 : 0 < θ := by linarith [min_le_left θ' (2 * Real.pi - θ')]
  have hθ_lt2 : θ < 2 * Real.pi := by linarith [min_le_right θ' (2 * Real.pi - θ')]
  refine ⟨pcirc r θ, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_ball, dist_eq_norm]
    have hsub : pcirc r θ - z' =
        ((r - r' : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
        (r' : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) -
          Complex.exp ((θ' : ℂ) * Complex.I)) := by
      rw [← hz'_eq]; dsimp [pcirc]; push_cast; ring
    have hdist1 : ‖pcirc r θ - z'‖ ≤ |r - r'| + |θ - θ'| := by
      calc ‖pcirc r θ - z'‖
          ≤ ‖((r - r' : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ +
              ‖(r' : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) -
                Complex.exp ((θ' : ℂ) * Complex.I))‖ := by rw [hsub]; exact norm_add_le _ _
        _ = |r - r'| + r' * ‖Complex.exp ((θ : ℂ) * Complex.I) -
              Complex.exp ((θ' : ℂ) * Complex.I)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I,
              mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr'_pos.le]
        _ ≤ |r - r'| + 1 * |θ - θ'| :=
            add_le_add le_rfl (mul_le_mul hr'_lt.le (norm_exp_I_sub_le _ _)
              (norm_nonneg _) zero_le_one)
        _ = |r - r'| + |θ - θ'| := by ring
    have habs_r : |r - r'| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    have habs_θ : |θ - θ'| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hδ_ε : δ ≤ ε / 8 := min_le_left _ _
    have htri := norm_sub_le_norm_sub_add_norm_sub (pcirc r θ) z' z
    linarith
  · exact mem_ball_zero_iff.mpr (by rw [norm_pcirc hr0.le]; exact hr_lt1)
  · have hr_ne_r0 : r ≠ r0_h := fun h ↦ hr_good (Or.inl (Or.inl (Or.inl h)))
    have hr_ne_ann : r ≠ annulusRadLo := fun h ↦ hr_good (Or.inl (Or.inl (Or.inr h)))
    by_cases hlt_r0 : r < r0_h
    · exact fineHalfInteriorPoint_core_of_lt hr0 hlt_r0
    · have hr_gt_r0 : r0_h < r := lt_of_le_of_ne (not_lt.mp hlt_r0) hr_ne_r0.symm
      by_cases hlt_ann : r < annulusRadLo
      · exact fineHalfInteriorPoint_inner_of_mem hr0 hr_gt_r0 hlt_ann hθ0 hθ_lt2
          (fun k h ↦ hr_good (Or.inl (Or.inr ⟨k, h.symm⟩)))
          (fun j h ↦ hθ_good (Or.inl (Or.inr ⟨j, h.symm⟩)))
      · have hr_gt_ann : annulusRadLo < r :=
          lt_of_le_of_ne (not_lt.mp hlt_ann) hr_ne_ann.symm
        exact fineHalfInteriorPoint_outer_of_mem hr0 hr_gt_ann hr_lt1 hθ0 hθ_lt2
          (fun d i h ↦ hr_good (Or.inr ⟨(d, i), h.symm⟩))
          (fun d n h ↦ hθ_good (Or.inr ⟨(d, n), h.symm⟩))

/-- **Cohn's Cauchy contour derivative bound on the Garnett–Cohn contour**: for any inner function
`Θ` on `𝔻 = Metric.ball (0 : ℂ) 1` and any integer `m ≥ 1`, there exists `C > 0` such that for
every `z ∈ 𝔻` with `3 / 4 < ‖Θ z‖`, the `m`-th derivative of `Θ⁻¹` at `z` is bounded by `C`
times the Carleson kernel sum over `FineContourHalfEdge Θ`. -/
theorem norm_iteratedDeriv_inv_inner_le_carlesonKernel
    {Θ : ℂ → ℂ} (hΘ : Complex.IsDiskInnerFunction Θ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C > (0 : ℝ), ∀ z ∈ Metric.ball (0 : ℂ) 1, 3 / 4 < ‖Θ z‖ →
      ‖iteratedDeriv m (fun w ↦ (Θ w)⁻¹) z‖ ≤
        C * ∑' e : FineContourHalfEdge Θ,
          (1 - ‖fineContourHalfMidpoint e‖) /
            ‖1 - star (fineContourHalfMidpoint e) * z‖ ^ (m + 1) := by
  refine ⟨(m.factorial : ℝ) / (2 * Real.pi) * (16 * (32 / 3 : ℝ) ^ (m + 1)), by positivity,
    fun z hz hz_mod ↦ ?_⟩
  by_cases hex : ∃ z₀ ∈ ball (0 : ℂ) 1, ‖Θ z₀‖ = 1
  · rcases hex with ⟨z₀, hz₀, hz₀_norm⟩
    have hconst : Set.EqOn Θ (Function.const ℂ (Θ z₀)) (ball (0 : ℂ) 1) :=
      Complex.eq_const_of_exists_max hΘ.differentiableOn hz₀
        fun w hw ↦ (hΘ.norm_le_one hw).trans_eq hz₀_norm.symm
    have hev : (fun w ↦ (Θ w)⁻¹) =ᶠ[𝓝 z] fun _ ↦ (Θ z₀)⁻¹ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (0 : ℂ) 1, isOpen_ball.mem_nhds hz,
        fun w hw ↦ congrArg Inv.inv (hconst hw)⟩
    rw [hev.iteratedDeriv_eq, iteratedDeriv_const,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), norm_zero]
    refine mul_nonneg (by positivity) (tsum_nonneg fun e ↦ div_nonneg
      (sub_nonneg.mpr (mem_ball_zero_iff.mp ((fineContourHalf_properties hΘ).2.1 e)).le)
      (by positivity))
  push Not at hex
  have hmaps : MapsTo Θ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦
    mem_ball_zero_iff.mpr ((hΘ.norm_le_one hw).lt_of_ne (hex w hw))
  set r := (1 + ‖z‖) / 2
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hz_r : z ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr (by dsimp [r]; linarith)
  have hΘ_cont_z : ContinuousAt (fun w ↦ ‖Θ w‖) z :=
    (hΘ.differentiableOn.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).norm
  have hU_nhds : ball (0 : ℂ) r ∩ {w : ℂ | 3 / 4 < ‖Θ w‖} ∈ 𝓝 z :=
    Filter.inter_mem (isOpen_ball.mem_nhds hz_r)
      (hΘ_cont_z.preimage_mem_nhds (Ioi_mem_nhds hz_mod))
  obtain ⟨δ_u, hδ_u_pos, hδ_u_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hinv_diff : DifferentiableOn ℂ (fun w ↦ (Θ w)⁻¹) (ball z δ_u) := by
    intro w hw
    have ⟨hw_r, hw_mod⟩ := hδ_u_sub hw
    change 3 / 4 < ‖Θ w‖ at hw_mod
    have hw_ball : w ∈ ball (0 : ℂ) 1 := ball_subset_ball hr_lt.le hw_r
    have hne : Θ w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_mod; linarith
    exact ((hΘ.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw_ball)).inv
      hne).differentiableWithinAt
  have hLHS_cont :
      ContinuousAt (fun w ↦ ‖iteratedDeriv m (fun ξ ↦ (Θ ξ)⁻¹) w‖) z := by
    have hcd : ContDiffOn ℂ ⊤ (fun ξ ↦ (Θ ξ)⁻¹) (ball z δ_u) :=
      (hinv_diff.analyticOnNhd isOpen_ball).contDiffOn isOpen_ball.uniqueDiffOn
    have hcd_m : ContinuousOn (iteratedDerivWithin m (fun ξ ↦ (Θ ξ)⁻¹) (ball z δ_u))
        (ball z δ_u) :=
      hcd.continuousOn_iteratedDerivWithin (by simp) isOpen_ball.uniqueDiffOn
    have heq_on : Set.EqOn (iteratedDerivWithin m (fun ξ ↦ (Θ ξ)⁻¹) (ball z δ_u))
        (iteratedDeriv m (fun ξ ↦ (Θ ξ)⁻¹)) (ball z δ_u) :=
      fun w hw ↦ iteratedDerivWithin_of_isOpen isOpen_ball hw
    exact ((hcd_m.congr heq_on.symm).continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self hδ_u_pos))).norm
  have hRHS_cont : ContinuousAt (fun w ↦
      ((m.factorial : ℝ) / (2 * Real.pi) * (16 * (32 / 3 : ℝ) ^ (m + 1))) *
        ∑' e : FineContourHalfEdge Θ,
          (1 - ‖fineContourHalfMidpoint e‖) /
            ‖1 - star (fineContourHalfMidpoint e) * w‖ ^ (m + 1)) z := by
    have hball_e := (fineContourHalf_properties hΘ).2.1
    have htsum_cont : ContinuousOn (fun w ↦ ∑' e : FineContourHalfEdge Θ,
        (1 - ‖fineContourHalfMidpoint e‖) /
          ‖1 - star (fineContourHalfMidpoint e) * w‖ ^ (m + 1)) (ball (0 : ℂ) r) := by
      refine continuousOn_tsum (u := fun e : FineContourHalfEdge Θ ↦
          (1 - ‖fineContourHalfMidpoint e‖) / (1 - r) ^ (m + 1)) ?_
        ((summable_one_sub_norm_midpoint hΘ).div_const _) ?_
      · intro e
        refine continuousOn_const.div (ContinuousOn.pow (ContinuousOn.norm ?_) _) fun w hw ↦ ?_
        · exact continuousOn_const.sub (continuousOn_const.mul continuousOn_id)
        · refine pow_ne_zero _ (norm_ne_zero_iff.mpr fun h0 ↦ ?_)
          have heq : (1 : ℂ) = star (fineContourHalfMidpoint e) * w := sub_eq_zero.mp h0
          have hn := congrArg norm heq
          rw [norm_one, norm_mul, norm_star] at hn
          have h1 : ‖fineContourHalfMidpoint e‖ < 1 := mem_ball_zero_iff.mp (hball_e e)
          have h2 : ‖w‖ < r := mem_ball_zero_iff.mp hw
          nlinarith [norm_nonneg (fineContourHalfMidpoint e), norm_nonneg w]
      · intro e w hw
        have h1 : ‖fineContourHalfMidpoint e‖ < 1 := mem_ball_zero_iff.mp (hball_e e)
        have h2 : ‖w‖ < r := mem_ball_zero_iff.mp hw
        have hden : 1 - r ≤ ‖1 - star (fineContourHalfMidpoint e) * w‖ := by
          have ha : 1 - ‖star (fineContourHalfMidpoint e) * w‖ ≤
              ‖1 - star (fineContourHalfMidpoint e) * w‖ := by
            simpa using norm_sub_norm_le (1 : ℂ) (star (fineContourHalfMidpoint e) * w)
          rw [norm_mul, norm_star] at ha
          nlinarith [norm_nonneg (fineContourHalfMidpoint e), norm_nonneg w]
        rw [Real.norm_of_nonneg (div_nonneg (by linarith) (by positivity))]
        exact div_le_div_of_nonneg_left (by linarith) (pow_pos (by linarith) _)
          (pow_le_pow_left₀ (by linarith) hden _)
    exact continuousAt_const.mul (htsum_cont.continuousAt (isOpen_ball.mem_nhds hz_r))
  have hex_seq : ∀ n : ℕ,
      ∃ w ∈ ball z (min δ_u (1 / ((n : ℝ) + 1))) ∩ ball (0 : ℂ) 1,
        FineInteriorPoint M_h N_h S_h r0_h w := fun n ↦
    exists_fineHalfInteriorPoint_near hz (lt_min hδ_u_pos (by positivity))
  choose seq hseq_mem hseq_int using hex_seq
  have hseq_lim : Tendsto seq atTop (nhds z) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt : dist (seq n) z < min δ_u (1 / ((n : ℝ) + 1)) := mem_ball.mp (hseq_mem n).1
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    exact hlt.trans_le ((min_le_right _ _).trans (hle.trans hN.le))
  have hle_seq : ∀ n : ℕ,
      ‖iteratedDeriv m (fun ξ ↦ (Θ ξ)⁻¹) (seq n)‖ ≤
        ((m.factorial : ℝ) / (2 * Real.pi) * (16 * (32 / 3 : ℝ) ^ (m + 1))) *
          ∑' e : FineContourHalfEdge Θ,
            (1 - ‖fineContourHalfMidpoint e‖) /
              ‖1 - star (fineContourHalfMidpoint e) * seq n‖ ^ (m + 1) := fun n ↦ by
    have hmem_u : seq n ∈ ball z δ_u :=
      ball_subset_ball (min_le_left _ _) (hseq_mem n).1
    exact norm_iteratedDeriv_le_of_interiorPoint hΘ hmaps hm (hseq_mem n).2
      (hδ_u_sub hmem_u).2 (hseq_int n)
  exact le_of_tendsto_of_tendsto (hLHS_cont.tendsto.comp hseq_lim)
    (hRHS_cont.tendsto.comp hseq_lim) (Filter.Eventually.of_forall hle_seq)

end MainTheorem

end PaperLib.Analysis.InnerFunctionRegularity
