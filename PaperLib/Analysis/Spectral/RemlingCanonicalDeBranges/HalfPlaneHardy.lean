module

public import PaperLib.Analysis.Complex.DeBranges.Hardy
public import PaperLib.Analysis.Spectral.RemlingCanonicalDeBranges.HermiteBiehlerEntire
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Upper-Half-Plane Hardy Space `H²(ℂ₊)` and Quotient Theory

This module develops the upper-half-plane Hardy space `PaperLib.DeBranges.IsInUpperHalfPlaneHardy`
(defined as `PaperLib.Complex.IsInUpperHalfPlaneHardy 2` from
`PaperLib.Analysis.Complex.DeBranges.Hardy`), Poisson boundary integral representation,
Hermite–Biehler inner quotients, Blaschke multipliers, and interior `dslope` invariance on top of
`HermiteBiehlerEntire` under standard Lean axioms.

## Main definitions

* `PaperLib.DeBranges.IsInUpperHalfPlaneHardy`: holomorphic functions on `openUpperHalfPlane` with
  uniformly bounded horizontal `L²` norms (`PaperLib.Complex.IsInUpperHalfPlaneHardy 2`).
* `PaperLib.DeBranges.blaschkeFactor`: elementary upper-half-plane Blaschke factor
  `(z - w) / (z - star w)`.

## Main results

* `PaperLib.DeBranges.isInUpperHalfPlaneHardy_def`,
  `PaperLib.DeBranges.IsInUpperHalfPlaneHardy.mul_bounded`,
  `PaperLib.DeBranges.isInUpperHalfPlaneHardy_of_norm_le_div`: `L²`-slice characterization,
  algebraic and bounded-multiplier closure, and rational decay criterion.
* `PaperLib.DeBranges.IsInUpperHalfPlaneHardy.integrable_sq_boundary`,
  `PaperLib.DeBranges.IsInUpperHalfPlaneHardy.integral_div_sub_eq_of_mem_openUpperHalfPlane`,
  `PaperLib.DeBranges.IsInUpperHalfPlaneHardy.integral_div_sub_eq_zero_of_mem_openLowerHalfPlane`,
  `PaperLib.DeBranges.IsInUpperHalfPlaneHardy.poisson_integral`,
  `PaperLib.DeBranges.IsInUpperHalfPlaneHardy.integral_norm_sq_horizontal_le_boundary`:
  Fatou boundary `L²` integrability, boundary Cauchy and Poisson integral formulas, and horizontal
  `L²` monotonicity.
* `PaperLib.DeBranges.IsHermiteBiehler.ne_zero_of_im_nonneg`,
  `PaperLib.DeBranges.IsHermiteBiehler.deBrangesA_ne_zero_of_im_ne_zero`,
  `PaperLib.DeBranges.IsInUpperHalfPlaneHardy.mul_conjMirror_div`,
  `PaperLib.DeBranges.IsInUpperHalfPlaneHardy.mul_blaschkeFactor`,
  `PaperLib.DeBranges.IsInUpperHalfPlaneHardy.dslope_mem_of_mem_openUpperHalfPlane`: quotient,
  Blaschke, and interior division properties.
* `PaperLib.DeBranges.isInUpperHalfPlaneHardy_inv_add_I` and
  `PaperLib.DeBranges.not_isInUpperHalfPlaneHardy_const_one`: concrete non-vacuity and sharpness
  witnesses.

## References

* L. de Branges, *Hilbert Spaces of Entire Functions*, Prentice–Hall, 1968.
* C. Remling, *Spectral Theory of Canonical Systems*, De Gruyter Studies in Mathematics 70, 2018.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology

namespace PaperLib.DeBranges

/-! ### 1. Upper-Half-Plane Hardy Space `H²(ℂ₊)` -/

section UpperHalfPlaneHardy

/-- A function `F : ℂ → ℂ` belongs to the upper-half-plane Hardy space `H²(ℂ₊)` if it is
holomorphic on `openUpperHalfPlane` and has uniformly bounded horizontal `L²(ℝ)` norms on lines
`Im z = y` (`y > 0`). -/
public abbrev IsInUpperHalfPlaneHardy (F : ℂ → ℂ) : Prop :=
  Complex.IsInUpperHalfPlaneHardy 2 F

/-- Characterization of `IsInUpperHalfPlaneHardy` via complex differentiability on
`openUpperHalfPlane` and uniformly bounded horizontal `L²` integral norms. -/
theorem isInUpperHalfPlaneHardy_def (F : ℂ → ℂ) :
    IsInUpperHalfPlaneHardy F ↔
      DifferentiableOn ℂ F openUpperHalfPlane ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 0 < y →
          Integrable (fun x : ℝ ↦ ‖F ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2) volume ∧
            (∫ x : ℝ, ‖F ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2) ≤ M := by
  rw [IsInUpperHalfPlaneHardy, Complex.isInUpperHalfPlaneHardy_def]
  constructor
  · rintro ⟨hA, M, hM, hb⟩
    refine ⟨hA.differentiableOn, ⟨M ^ 2, sq_nonneg M, fun y hy ↦ ?_⟩⟩
    obtain ⟨hm, he⟩ := hb y hy
    exact ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm,
      (Complex.eLpNorm_two_le_iff_integral_sq_le hM hm).mp he⟩
  · rintro ⟨hD, M', hM', hb⟩
    refine ⟨hD.analyticOnNhd isOpen_openUpperHalfPlane,
      ⟨Real.sqrt M', Real.sqrt_nonneg M', fun y hy ↦ ?_⟩⟩
    obtain ⟨hint, hle⟩ := hb y hy
    have hcont : Continuous (fun x : ℝ ↦ F ((x : ℂ) + Complex.I * (y : ℂ))) :=
      hD.continuousOn.comp_continuous (Complex.continuous_ofReal.add continuous_const) fun _ ↦ by
        simp [hy]
    have hm : MemLp (fun x : ℝ ↦ F ((x : ℂ) + Complex.I * (y : ℂ))) 2 volume :=
      (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr hint
    exact ⟨hm, (Complex.eLpNorm_two_le_iff_integral_sq_le (Real.sqrt_nonneg M') hm).mpr
      (hle.trans_eq (Real.sq_sqrt hM').symm)⟩

/-- Any function in `H²(ℂ₊)` is complex differentiable on `openUpperHalfPlane`. -/
theorem IsInUpperHalfPlaneHardy.differentiableOn {F : ℂ → ℂ} (hF : IsInUpperHalfPlaneHardy F) :
    DifferentiableOn ℂ F openUpperHalfPlane :=
  Complex.IsInUpperHalfPlaneHardy.differentiableOn hF

/-- Any function in `H²(ℂ₊)` has uniformly bounded horizontal `L²` square integrals. -/
theorem IsInUpperHalfPlaneHardy.exists_bound {F : ℂ → ℂ} (hF : IsInUpperHalfPlaneHardy F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, 0 < y →
      Integrable (fun x : ℝ ↦ ‖F ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2) volume ∧
        (∫ x : ℝ, ‖F ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2) ≤ M :=
  ((isInUpperHalfPlaneHardy_def F).mp hF).2

/-- Horizontal slices `x ↦ F (x + i y)` (`y > 0`) of `F ∈ H²(ℂ₊)` are continuous on `ℝ`. -/
theorem IsInUpperHalfPlaneHardy.continuous_horizontal {F : ℂ → ℂ}
    (hF : IsInUpperHalfPlaneHardy F) {y : ℝ} (hy : 0 < y) :
    Continuous (fun x : ℝ ↦ F ((x : ℂ) + Complex.I * (y : ℂ))) :=
  hF.differentiableOn.continuousOn.comp_continuous
    (Complex.continuous_ofReal.add continuous_const) fun _ ↦ by simp [hy]

/-- Horizontal slices `x ↦ ‖F (x + i y)‖²` (`y > 0`) of `F ∈ H²(ℂ₊)` are integrable on `ℝ`. -/
theorem IsInUpperHalfPlaneHardy.integrable_sq_horizontal {F : ℂ → ℂ}
    (hF : IsInUpperHalfPlaneHardy F) {y : ℝ} (hy : 0 < y) :
    Integrable (fun x : ℝ ↦ ‖F ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2) volume :=
  Complex.IsInUpperHalfPlaneHardy.integrable_sq_horizontal hF hy

/-- Horizontal slices `x ↦ F (x + i y)` (`y > 0`) of `F ∈ H²(ℂ₊)` lie in `L²(ℝ)`. -/
theorem IsInUpperHalfPlaneHardy.memLp_horizontal {F : ℂ → ℂ}
    (hF : IsInUpperHalfPlaneHardy F) {y : ℝ} (hy : 0 < y) :
    MemLp (fun x : ℝ ↦ F ((x : ℂ) + Complex.I * (y : ℂ))) 2 volume :=
  let ⟨_, _, hM⟩ := Complex.IsInUpperHalfPlaneHardy.exists_bound hF
  (hM y hy).1

/-- The zero function belongs to `H²(ℂ₊)`. -/
theorem isInUpperHalfPlaneHardy_zero : IsInUpperHalfPlaneHardy (0 : ℂ → ℂ) :=
  Complex.isInUpperHalfPlaneHardy_zero 2

/-- Multiplying an `H²(ℂ₊)` function by a complex scalar preserves `H²(ℂ₊)`. -/
theorem IsInUpperHalfPlaneHardy.smul (c : ℂ) {F : ℂ → ℂ} (hF : IsInUpperHalfPlaneHardy F) :
    IsInUpperHalfPlaneHardy (fun z ↦ c * F z) :=
  Complex.IsInUpperHalfPlaneHardy.smul c hF

/-- Negating an `H²(ℂ₊)` function preserves `H²(ℂ₊)`. -/
theorem IsInUpperHalfPlaneHardy.neg {F : ℂ → ℂ} (hF : IsInUpperHalfPlaneHardy F) :
    IsInUpperHalfPlaneHardy (-F) :=
  Complex.IsInUpperHalfPlaneHardy.neg hF

/-- The sum of two `H²(ℂ₊)` functions belongs to `H²(ℂ₊)`. -/
theorem IsInUpperHalfPlaneHardy.add {F G : ℂ → ℂ} (hF : IsInUpperHalfPlaneHardy F)
    (hG : IsInUpperHalfPlaneHardy G) : IsInUpperHalfPlaneHardy (F + G) :=
  Complex.IsInUpperHalfPlaneHardy.add one_le_two hF hG

/-- The difference of two `H²(ℂ₊)` functions belongs to `H²(ℂ₊)`. -/
theorem IsInUpperHalfPlaneHardy.sub {F G : ℂ → ℂ} (hF : IsInUpperHalfPlaneHardy F)
    (hG : IsInUpperHalfPlaneHardy G) : IsInUpperHalfPlaneHardy (F - G) :=
  Complex.IsInUpperHalfPlaneHardy.sub one_le_two hF hG

/-- Membership in `H²(ℂ₊)` is invariant under equality on `openUpperHalfPlane`. -/
theorem IsInUpperHalfPlaneHardy.congr {F G : ℂ → ℂ} (hF : IsInUpperHalfPlaneHardy F)
    (hEq : EqOn F G openUpperHalfPlane) : IsInUpperHalfPlaneHardy G :=
  Complex.IsInUpperHalfPlaneHardy.congr hF hEq

/-- Bounded holomorphic multiplication preserves `H²(ℂ₊)`. -/
theorem IsInUpperHalfPlaneHardy.mul_bounded {H G : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H openUpperHalfPlane) {C : ℝ}
    (hH_bd : ∀ z ∈ openUpperHalfPlane, ‖H z‖ ≤ C) (hG : IsInUpperHalfPlaneHardy G) :
    IsInUpperHalfPlaneHardy (fun z ↦ H z * G z) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hH_bd Complex.I (by simp))
  exact Complex.IsInUpperHalfPlaneHardy.mul_bounded
    (hH.analyticOnNhd isOpen_openUpperHalfPlane) hC hH_bd hG

/-- A function continuous on `closedUpperHalfPlane`, holomorphic on `openUpperHalfPlane`, and
satisfying `‖F z‖ ≤ C / (1 + |z.re|)` on `closedUpperHalfPlane` belongs to `H²(ℂ₊)`. -/
theorem isInUpperHalfPlaneHardy_of_norm_le_div {F : ℂ → ℂ}
    (hcont : ContinuousOn F closedUpperHalfPlane)
    (hdiff : DifferentiableOn ℂ F openUpperHalfPlane)
    {C : ℝ} (hbd : ∀ z ∈ closedUpperHalfPlane, ‖F z‖ ≤ C / (1 + |z.re|)) :
    IsInUpperHalfPlaneHardy F := by
  have hC : 0 ≤ C := by
    simpa using (norm_nonneg (F 0)).trans (hbd 0 (by simp [mem_closedUpperHalfPlane]))
  refine (isInUpperHalfPlaneHardy_def F).mpr
    ⟨hdiff, ⟨C ^ 2 * 2, mul_nonneg (pow_nonneg hC 2) zero_le_two, fun y hy ↦ ?_⟩⟩
  have hcont_y : Continuous (fun x : ℝ ↦ F ((x : ℂ) + Complex.I * (y : ℂ))) :=
    hcont.comp_continuous (Complex.continuous_ofReal.add continuous_const) fun _ ↦ by
      simp [mem_closedUpperHalfPlane, hy.le]
  have hint_u : Integrable (fun x : ℝ ↦ (1 + |x|)⁻¹ ^ 2) volume := by
    refine (integrable_inv_one_add_sq.const_mul 2).mono'
      (((continuous_const.add continuous_abs).inv₀ fun x ↦ by
        dsimp; linarith [abs_nonneg x]).pow 2 |>.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), inv_pow]
    have hge : 1 + x ^ 2 ≤ 2 * (1 + |x|) ^ 2 := by
      have : (1 + |x|) ^ 2 = 1 + 2 * |x| + x ^ 2 := by rw [add_sq]; simp [sq_abs]
      nlinarith [abs_nonneg x]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℝ) = (1 + x ^ 2) * (1 + x ^ 2)⁻¹ := by
          field_simp [(by positivity : 0 < 1 + x ^ 2).ne']
      _ ≤ 2 * (1 + |x|) ^ 2 * (1 + x ^ 2)⁻¹ := by gcongr
      _ = 2 * (1 + x ^ 2)⁻¹ * (1 + |x|) ^ 2 := by ring
  have hint_inv : Integrable (fun x : ℝ ↦ C ^ 2 * (1 + |x|)⁻¹ ^ 2) volume :=
    hint_u.const_mul _
  have hdom : ∀ x : ℝ, ‖F ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2 ≤ C ^ 2 * (1 + |x|)⁻¹ ^ 2 :=
    fun x ↦ by
      have hx : (x : ℂ) + Complex.I * (y : ℂ) ∈ closedUpperHalfPlane := by
        simp [mem_closedUpperHalfPlane, hy.le]
      have h1 := hbd _ hx
      have hre : ((x : ℂ) + Complex.I * (y : ℂ)).re = x := by simp
      rw [hre, div_eq_mul_inv] at h1
      calc ‖F ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2
          ≤ (C * (1 + |x|)⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = C ^ 2 * (1 + |x|)⁻¹ ^ 2 := by ring
  have hint : Integrable (fun x : ℝ ↦ ‖F ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2) volume := by
    refine hint_inv.mono' (hcont_y.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hdom x
  refine ⟨hint, ?_⟩
  have h1 : ∫ x : ℝ, (1 + |x|)⁻¹ ^ 2 ≤ 2 := by
    have heven : ∫ x : ℝ, (1 + |x|)⁻¹ ^ 2 = 2 * ∫ x in Ioi (0 : ℝ), (1 + x)⁻¹ ^ 2 := by
      have hsplit : ∫ x : ℝ, (1 + |x|)⁻¹ ^ 2 =
          (∫ x in Iic (0 : ℝ), (1 + |x|)⁻¹ ^ 2) + ∫ x in Ioi (0 : ℝ), (1 + |x|)⁻¹ ^ 2 := by
        simpa [Set.compl_Iic] using (integral_add_compl (s := Iic 0) measurableSet_Iic hint_u).symm
      have hleft : ∫ x in Iic (0 : ℝ), (1 + |x|)⁻¹ ^ 2 = ∫ x in Ioi (0 : ℝ), (1 + x)⁻¹ ^ 2 := by
        have h1' : ∫ x in Iic (0 : ℝ), (1 + |x|)⁻¹ ^ 2 =
            ∫ x in Ioi (0 : ℝ), (1 + |-x|)⁻¹ ^ 2 := by
          simpa only [neg_zero] using
            (integral_comp_neg_Ioi (0 : ℝ) (fun x : ℝ ↦ (1 + |x|)⁻¹ ^ 2)).symm
        rw [h1']
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        rw [abs_neg, abs_of_pos hx]
      have hright : ∫ x in Ioi (0 : ℝ), (1 + |x|)⁻¹ ^ 2 = ∫ x in Ioi (0 : ℝ), (1 + x)⁻¹ ^ 2 :=
        setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [abs_of_pos hx]
      linarith
    have hIoi : ∫ x in Ioi (0 : ℝ), (1 + x)⁻¹ ^ 2 = 1 := by
      have hlim : Tendsto (fun b : ℝ ↦ ∫ x in (0 : ℝ)..b, (1 + x)⁻¹ ^ 2) atTop (𝓝 1) := by
        have heval : ∀ b : ℝ, 0 ≤ b → ∫ x in (0 : ℝ)..b, (1 + x)⁻¹ ^ 2 = 1 - (1 + b)⁻¹ := by
          intro b hb
          have hder : ∀ x ∈ uIcc (0 : ℝ) b,
              HasDerivAt (fun t : ℝ ↦ -(1 + t)⁻¹) ((1 + x)⁻¹ ^ 2) x := fun x hx ↦ by
            have hx0 : 0 ≤ x := by
              rcases hx with ⟨h1', _⟩; simpa [min_eq_left hb] using h1'
            have hne : 1 + x ≠ 0 := by linarith
            have hd := ((hasDerivAt_id x).const_add 1).inv hne
            convert hd.neg using 1
            · rfl
            · dsimp [id]; field_simp [hne]
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder]
          · norm_num; ring
          · exact ContinuousOn.intervalIntegrable (fun x hx ↦ by
              have hx0 : 0 ≤ x := by
                rcases hx with ⟨h1', _⟩; simpa [min_eq_left hb] using h1'
              exact (((continuous_const.add continuous_id).continuousAt).inv₀
                (by dsimp; linarith)).pow 2 |>.continuousWithinAt)
        have hsub_t : Tendsto (fun b : ℝ ↦ 1 - (1 + b)⁻¹) atTop (𝓝 1) := by
          have hinv : Tendsto (fun x : ℝ ↦ 1 / (1 + x)) atTop (𝓝 0) :=
            (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
              (tendsto_const_nhds.add_atTop (tendsto_id (x := atTop)))
          simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
        refine hsub_t.congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
        exact (heval b hb).symm
      have hint_Ioi : IntegrableOn (fun x : ℝ ↦ (1 + x)⁻¹ ^ 2) (Ioi 0) volume := by
        have := hint_u.integrableOn (s := Ioi 0)
        exact this.congr_fun (fun x hx ↦ by simp [abs_of_pos hx]) measurableSet_Ioi
      have hlim2 := intervalIntegral_tendsto_integral_Ioi 0 hint_Ioi tendsto_id
      exact tendsto_nhds_unique hlim2 hlim
    rw [heven, hIoi, mul_one]
  calc ∫ x : ℝ, ‖F ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2
      ≤ ∫ x : ℝ, C ^ 2 * (1 + |x|)⁻¹ ^ 2 := integral_mono hint hint_inv hdom
    _ = C ^ 2 * ∫ x : ℝ, (1 + |x|)⁻¹ ^ 2 := integral_const_mul _ _
    _ ≤ C ^ 2 * 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

/-- Boundary `L²(ℝ)` membership for `F ∈ H²(ℂ₊)` continuous on `closedUpperHalfPlane`. -/
theorem IsInUpperHalfPlaneHardy.memLp_boundary {F : ℂ → ℂ} (hF : IsInUpperHalfPlaneHardy F)
    (hcont : ContinuousOn F closedUpperHalfPlane) :
    MemLp (fun x : ℝ ↦ F (x : ℂ)) 2 volume := by
  obtain ⟨M, hM, hb⟩ := Complex.IsInUpperHalfPlaneHardy.exists_bound hF
  rw [closedUpperHalfPlane_def] at hcont
  exact (Complex.IsInUpperHalfPlaneHardy.memLp_boundary_of_continuousOn hF hM hb hcont).1

/-- Fatou boundary `L²` integrability for `F ∈ H²(ℂ₊)` continuous on `{0 ≤ Im z}`. -/
theorem IsInUpperHalfPlaneHardy.integrable_sq_boundary {F : ℂ → ℂ}
    (hF : IsInUpperHalfPlaneHardy F) (hcont : ContinuousOn F closedUpperHalfPlane) :
    Integrable (fun x : ℝ ↦ ‖F (x : ℂ)‖ ^ 2) volume :=
  let hmem := hF.memLp_boundary hcont
  (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem

/-- Shifted-line Cauchy integral formula on `openUpperHalfPlane`: for `F ∈ H²(ℂ₊)` and
`0 < y < w.im`, `∫ x : ℝ, F (x + i y) / (x + i y - w) = 2 * π * i * F w`. -/
theorem IsInUpperHalfPlaneHardy.integral_div_sub_horizontal_eq {F : ℂ → ℂ}
    (hF : IsInUpperHalfPlaneHardy F) {w : ℂ} {y : ℝ} (hy : 0 < y) (hyw : y < w.im) :
    ∫ x : ℝ, F ((x : ℂ) + Complex.I * (y : ℂ)) / ((x : ℂ) + Complex.I * (y : ℂ) - w) =
      2 * Real.pi * Complex.I * F w :=
  (Complex.IsInUpperHalfPlaneHardy.integral_div_sub_eq_of_lt_im hF hy hyw).2

/-- Shifted-line Cauchy vanishing formula: for `F ∈ H²(ℂ₊)`, `w ∈ openLowerHalfPlane`,
and `y > 0`, `∫ x : ℝ, F (x + i y) / (x + i y - w) = 0`. -/
theorem IsInUpperHalfPlaneHardy.integral_div_sub_horizontal_eq_zero {F : ℂ → ℂ}
    (hF : IsInUpperHalfPlaneHardy F) {w : ℂ} (hw : w ∈ openLowerHalfPlane) {y : ℝ}
    (hy : 0 < y) :
    ∫ x : ℝ, F ((x : ℂ) + Complex.I * (y : ℂ)) / ((x : ℂ) + Complex.I * (y : ℂ) - w) = 0 :=
  (Complex.IsInUpperHalfPlaneHardy.integral_div_sub_eq_zero_of_im_lt hF hy
    ((mem_openLowerHalfPlane.mp hw).trans hy)).2

/-- Boundary Cauchy formula on `openUpperHalfPlane`: for `F ∈ H²(ℂ₊)` continuous on
`closedUpperHalfPlane` and `w ∈ openUpperHalfPlane`,
`∫ x : ℝ, F x / (x - w) = 2 * π * i * F w`. -/
theorem IsInUpperHalfPlaneHardy.integral_div_sub_eq_of_mem_openUpperHalfPlane {F : ℂ → ℂ}
    (hF : IsInUpperHalfPlaneHardy F) (hcont : ContinuousOn F closedUpperHalfPlane) {w : ℂ}
    (hw : w ∈ openUpperHalfPlane) :
    Integrable (fun x : ℝ ↦ F (x : ℂ) / ((x : ℂ) - w)) volume ∧
      ∫ x : ℝ, F (x : ℂ) / ((x : ℂ) - w) = 2 * Real.pi * Complex.I * F w := by
  rw [closedUpperHalfPlane_def] at hcont
  exact Complex.IsInUpperHalfPlaneHardy.integral_div_sub_eq_of_mem_openUpperHalfPlane hF hcont hw

/-- Boundary Cauchy vanishing on `openLowerHalfPlane`: for `F ∈ H²(ℂ₊)` continuous on
`closedUpperHalfPlane` and `w ∈ openLowerHalfPlane`, `∫ x : ℝ, F x / (x - w) = 0`. -/
theorem IsInUpperHalfPlaneHardy.integral_div_sub_eq_zero_of_mem_openLowerHalfPlane {F : ℂ → ℂ}
    (hF : IsInUpperHalfPlaneHardy F) (hcont : ContinuousOn F closedUpperHalfPlane) {w : ℂ}
    (hw : w ∈ openLowerHalfPlane) :
    Integrable (fun x : ℝ ↦ F (x : ℂ) / ((x : ℂ) - w)) volume ∧
      ∫ x : ℝ, F (x : ℂ) / ((x : ℂ) - w) = 0 := by
  rw [closedUpperHalfPlane_def] at hcont
  exact Complex.IsInUpperHalfPlaneHardy.integral_div_sub_eq_zero_of_mem_openLowerHalfPlane
    hF hcont hw

/-- **Poisson integral representation** on `openUpperHalfPlane` for `F ∈ H²(ℂ₊)` continuous on
`closedUpperHalfPlane`. -/
theorem IsInUpperHalfPlaneHardy.poisson_integral {F : ℂ → ℂ}
    (hF : IsInUpperHalfPlaneHardy F) (hcont : ContinuousOn F closedUpperHalfPlane)
    (x₀ : ℝ) {y : ℝ} (hy : 0 < y) :
    F ((x₀ : ℂ) + Complex.I * (y : ℂ)) =
      ∫ t : ℝ, ((Real.pi⁻¹ * (y / (y ^ 2 + (x₀ - t) ^ 2)) : ℝ) : ℂ) * F (t : ℂ) := by
  set w : ℂ := (x₀ : ℂ) + Complex.I * (y : ℂ)
  have hw_u : w ∈ openUpperHalfPlane := by simp [w, hy]
  have hws_l : starRingEnd ℂ w ∈ openLowerHalfPlane :=
    star_mem_openLowerHalfPlane_iff.mpr hw_u
  obtain ⟨h1_int, h1_eq⟩ := hF.integral_div_sub_eq_of_mem_openUpperHalfPlane hcont hw_u
  obtain ⟨h2_int, h2_eq⟩ := hF.integral_div_sub_eq_zero_of_mem_openLowerHalfPlane hcont hws_l
  have hdiff : ∫ t : ℝ, (F (t : ℂ) / ((t : ℂ) - w) - F (t : ℂ) / ((t : ℂ) - starRingEnd ℂ w)) =
      2 * Real.pi * Complex.I * F w := by
    rw [integral_sub h1_int h2_int, h1_eq, h2_eq, sub_zero]
  have hker : ∀ t : ℝ,
      F (t : ℂ) / ((t : ℂ) - w) - F (t : ℂ) / ((t : ℂ) - starRingEnd ℂ w) =
      (2 * Real.pi * Complex.I) *
        (((Real.pi⁻¹ * (y / (y ^ 2 + (x₀ - t) ^ 2)) : ℝ) : ℂ) * F (t : ℂ)) := fun t ↦ by
    have htw1 : (t : ℂ) - w ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.im h0; simp [w] at this; linarith
    have htw2 : (t : ℂ) - starRingEnd ℂ w ≠ 0 := fun h0 ↦ by
      have := congrArg Complex.im h0; simp [w] at this; linarith
    have hw_eq : w = (x₀ : ℂ) + Complex.I * (y : ℂ) := rfl
    have hw_star : starRingEnd ℂ w = (x₀ : ℂ) - Complex.I * (y : ℂ) := by
      simp [w, sub_eq_add_neg]
    have hprod : ((t : ℂ) - w) * ((t : ℂ) - starRingEnd ℂ w) =
        ((y ^ 2 + (x₀ - t) ^ 2 : ℝ) : ℂ) := by
      rw [hw_eq, hw_star]; push_cast; ring_nf; simp [Complex.I_sq]
    have hdiff_w : w - starRingEnd ℂ w = 2 * Complex.I * (y : ℂ) := by
      rw [hw_eq, hw_star]; ring
    have hden_r : (y ^ 2 + (x₀ - t) ^ 2 : ℝ) ≠ 0 := by positivity
    have hden_c : ((y ^ 2 + (x₀ - t) ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_r
    rw [div_sub_div _ _ htw1 htw2, hprod]
    have hnum : F (t : ℂ) * ((t : ℂ) - starRingEnd ℂ w) - ((t : ℂ) - w) * F (t : ℂ) =
        F (t : ℂ) * (w - starRingEnd ℂ w) := by ring
    rw [hnum, hdiff_w]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, hden_c]
  simp_rw [hker, integral_const_mul] at hdiff
  have hcoeff : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact mul_left_cancel₀ hcoeff hdiff.symm

/-- Horizontal `L²` norm monotonicity: `∫ ‖F(x + i y)‖² ≤ ∫ ‖F x‖²` for `F ∈ H²(ℂ₊)`
continuous on `closedUpperHalfPlane`. -/
theorem IsInUpperHalfPlaneHardy.integral_norm_sq_horizontal_le_boundary {F : ℂ → ℂ}
    (hF : IsInUpperHalfPlaneHardy F) (hcont : ContinuousOn F closedUpperHalfPlane)
    {y : ℝ} (hy : 0 < y) :
    ∫ x : ℝ, ‖F ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2 ≤ ∫ x : ℝ, ‖F (x : ℂ)‖ ^ 2 := by
  rw [closedUpperHalfPlane_def] at hcont
  exact Complex.IsInUpperHalfPlaneHardy.integral_norm_sq_horizontal_le_boundary hF hcont hy

/-- Sharp pointwise evaluation bound on `openUpperHalfPlane` for `F ∈ H²(ℂ₊)` continuous on
`closedUpperHalfPlane`. -/
theorem IsInUpperHalfPlaneHardy.norm_le_of_mem_openUpperHalfPlane {F : ℂ → ℂ}
    (hF : IsInUpperHalfPlaneHardy F) (hcont : ContinuousOn F closedUpperHalfPlane) {w : ℂ}
    (hw : w ∈ openUpperHalfPlane) :
    ‖F w‖ ≤ Real.sqrt ((∫ x : ℝ, ‖F (x : ℂ)‖ ^ 2) / (4 * Real.pi * w.im)) := by
  set B : ℝ := Real.sqrt (∫ x : ℝ, ‖F (x : ℂ)‖ ^ 2)
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hb : ∀ y : ℝ, 0 < y →
      MemLp (fun x : ℝ ↦ F ((x : ℂ) + Complex.I * (y : ℂ))) 2 volume ∧
        eLpNorm (fun x : ℝ ↦ F ((x : ℂ) + Complex.I * (y : ℂ))) 2 volume ≤ ENNReal.ofReal B := by
    intro y hy
    have hm := hF.memLp_horizontal hy
    refine ⟨hm, (Complex.eLpNorm_two_le_iff_integral_sq_le hB0 hm).mpr ?_⟩
    have hsq : B ^ 2 = ∫ x : ℝ, ‖F (x : ℂ)‖ ^ 2 :=
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
    exact hsq ▸ hF.integral_norm_sq_horizontal_le_boundary hcont hy
  have hle := Complex.IsInUpperHalfPlaneHardy.norm_le_of_mem_openUpperHalfPlane hF hB0 hb hw
  exact hle.trans_eq (Real.sqrt_div (integral_nonneg fun _ ↦ sq_nonneg _) _).symm

end UpperHalfPlaneHardy

/-! ### 2. Hermite–Biehler Quotients, Blaschke Multipliers, and Division Invariance -/

section QuotientAndBlaschke

/-- A Hermite–Biehler function without real zeros never vanishes on `closedUpperHalfPlane`. -/
theorem IsHermiteBiehler.ne_zero_of_im_nonneg {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0) {z : ℂ} (hz : 0 ≤ z.im) : E z ≠ 0 :=
  Complex.IsHermiteBiehler.ne_zero_of_im_nonneg hE hE0 hz

/-- On `openUpperHalfPlane`, the Hermite–Biehler inner quotient `E# / E` has modulus `< 1`. -/
theorem IsHermiteBiehler.norm_conjMirror_div_lt_one {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    {z : ℂ} (hz : 0 < z.im) : ‖Complex.conjMirror E z / E z‖ < 1 := by
  rw [norm_div, div_lt_one (norm_pos_iff.mpr (hE.ne_zero_of_im_pos hz))]
  exact hE.norm_conjMirror_lt hz

/-- At any nonvanishing real point, `E# / E` has unit modulus. -/
theorem IsHermiteBiehler.norm_conjMirror_div_eq_one_ofReal {E : ℂ → ℂ} {x : ℝ}
    (hx : E (x : ℂ) ≠ 0) : ‖Complex.conjMirror E (x : ℂ) / E (x : ℂ)‖ = 1 := by
  rw [norm_div, Complex.conjMirror_apply, Complex.conj_ofReal, Complex.norm_conj,
    div_self (norm_ne_zero_iff.mpr hx)]

/-- A Hermite–Biehler inner quotient `E# / E` with no real zeros has modulus `≤ 1` on
`closedUpperHalfPlane`. -/
theorem IsHermiteBiehler.norm_conjMirror_div_le_one {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hE0 : ∀ x : ℝ, E (x : ℂ) ≠ 0) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖Complex.conjMirror E z / E z‖ ≤ 1 :=
  Complex.IsHermiteBiehler.norm_conjMirror_div_le_one hE hE0 hz

/-- For any Hermite–Biehler function `E`, `deBrangesA E` never vanishes off `ℝ`. -/
theorem IsHermiteBiehler.deBrangesA_ne_zero_of_im_ne_zero {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    {z : ℂ} (hz : z.im ≠ 0) : deBrangesA E z ≠ 0 :=
  Complex.IsHermiteBiehler.deBrangesA_ne_zero_of_im_ne_zero hE hz

/-- Any zero of `deBrangesA E` for a Hermite–Biehler function `E` is real. -/
theorem IsHermiteBiehler.im_eq_zero_of_deBrangesA_eq_zero {E : ℂ → ℂ} (hE : IsHermiteBiehler E)
    {z : ℂ} (hz : deBrangesA E z = 0) : z.im = 0 :=
  Complex.IsHermiteBiehler.im_eq_zero_of_deBrangesA_eq_zero hE hz

/-- Multiplying an `H²(ℂ₊)` function by the inner ratio `E# / E` preserves `H²(ℂ₊)`. -/
theorem IsInUpperHalfPlaneHardy.mul_conjMirror_div {E F : ℂ → ℂ} (hE : IsHermiteBiehler E)
    (hF : IsInUpperHalfPlaneHardy F) :
    IsInUpperHalfPlaneHardy (fun z ↦ (Complex.conjMirror E z / E z) * F z) := by
  have hcm_diff : Differentiable ℂ (Complex.conjMirror E) := by
    have hrew : Complex.conjMirror E = fun z ↦ deBrangesA E z + Complex.I * deBrangesB E z := by
      ext z; exact (deBrangesA_add_I_mul_deBrangesB E z).symm
    rw [hrew]
    exact (differentiable_deBrangesA hE.differentiable).add
      ((differentiable_const _).mul (differentiable_deBrangesB hE.differentiable))
  refine hF.mul_bounded (C := 1) ?_ (fun z hz ↦ ?_)
  · exact hcm_diff.differentiableOn.div hE.differentiable.differentiableOn
      fun z hz ↦ hE.ne_zero_of_im_pos (mem_openUpperHalfPlane.mp hz)
  · exact (hE.norm_conjMirror_div_lt_one (mem_openUpperHalfPlane.mp hz)).le

/-- Elementary upper-half-plane Blaschke factor `(z - w) / (z - star w)`. -/
@[expose] def blaschkeFactor (w z : ℂ) : ℂ :=
  (z - w) / (z - starRingEnd ℂ w)

/-- Definitional evaluation formula for `blaschkeFactor`. -/
theorem blaschkeFactor_def (w z : ℂ) :
    blaschkeFactor w z = (z - w) / (z - starRingEnd ℂ w) :=
  rfl

/-- For points `w, z ∈ ℂ₊`, `|z - w|² < |z - w̄|²`. -/
theorem normSq_sub_conj_gt_of_mem_openUpperHalfPlane {w z : ℂ} (hw : 0 < w.im) (hz : 0 < z.im) :
    Complex.normSq (z - w) < Complex.normSq (z - starRingEnd ℂ w) := by
  have hdiff : Complex.normSq (z - starRingEnd ℂ w) - Complex.normSq (z - w) = 4 * z.im * w.im := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im]
    ring
  nlinarith

/-- For `w ∈ ℂ₊` and `z ∈ closedUpperHalfPlane`, the denominator `z - w̄` is nonzero. -/
theorem sub_conj_ne_zero_of_im_nonneg {w z : ℂ} (hw : 0 < w.im) (hz : 0 ≤ z.im) :
    z - starRingEnd ℂ w ≠ 0 := fun h0 ↦ by
  have him := congrArg Complex.im h0
  simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him
  linarith

/-- The elementary Blaschke factor `blaschkeFactor w` has modulus `< 1` on `openUpperHalfPlane`
when `w ∈ openUpperHalfPlane`. -/
theorem norm_blaschkeFactor_lt_one {w z : ℂ} (hw : w ∈ openUpperHalfPlane)
    (hz : z ∈ openUpperHalfPlane) : ‖blaschkeFactor w z‖ < 1 := by
  have hw0 : 0 < w.im := mem_openUpperHalfPlane.mp hw
  have hz0 : 0 < z.im := mem_openUpperHalfPlane.mp hz
  have hden : z - starRingEnd ℂ w ≠ 0 := sub_conj_ne_zero_of_im_nonneg hw0 hz0.le
  rw [blaschkeFactor_def, norm_div, div_lt_one (norm_pos_iff.mpr hden)]
  have hsq : ‖z - w‖ ^ 2 < ‖z - starRingEnd ℂ w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    exact normSq_sub_conj_gt_of_mem_openUpperHalfPlane hw0 hz0
  nlinarith [norm_nonneg (z - w), norm_nonneg (z - starRingEnd ℂ w)]

/-- For any non-real `w`, `blaschkeFactor w` has unit modulus along the real axis `ℝ`. -/
theorem norm_blaschkeFactor_eq_one_ofReal (w : ℂ) (hw : w.im ≠ 0) (x : ℝ) :
    ‖blaschkeFactor w (x : ℂ)‖ = 1 := by
  have hden : (x : ℂ) - starRingEnd ℂ w ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.conj_im, Complex.zero_im,
      zero_sub, neg_neg] at him
    exact hw him
  have hnum_eq : ‖(x : ℂ) - w‖ = ‖(x : ℂ) - starRingEnd ℂ w‖ := by
    have hstar : starRingEnd ℂ ((x : ℂ) - w) = (x : ℂ) - starRingEnd ℂ w := by simp
    rw [← hstar, Complex.norm_conj]
  rw [blaschkeFactor_def, norm_div, hnum_eq, div_self (norm_ne_zero_iff.mpr hden)]

/-- Multiplying an `H²(ℂ₊)` function by `blaschkeFactor w` (`w ∈ ℂ₊`) preserves `H²(ℂ₊)`. -/
theorem IsInUpperHalfPlaneHardy.mul_blaschkeFactor {w : ℂ} (hw : w ∈ openUpperHalfPlane)
    {F : ℂ → ℂ} (hF : IsInUpperHalfPlaneHardy F) :
    IsInUpperHalfPlaneHardy (fun z ↦ blaschkeFactor w z * F z) := by
  have hw0 : 0 < w.im := mem_openUpperHalfPlane.mp hw
  refine hF.mul_bounded (C := 1) ?_ fun z hz ↦ (norm_blaschkeFactor_lt_one hw hz).le
  exact (differentiableOn_id.sub (differentiableOn_const w)).div
    (differentiableOn_id.sub (differentiableOn_const (starRingEnd ℂ w)))
    fun z hz ↦ sub_conj_ne_zero_of_im_nonneg hw0 (mem_openUpperHalfPlane.mp hz).le

/-- Dividing out a zero `F w = 0` (`w ∈ ℂ₊`) by a Blaschke factor preserves `H²(ℂ₊)`:
`z ↦ (z - star w) * dslope F w z` belongs to `H²(ℂ₊)`. -/
theorem IsInUpperHalfPlaneHardy.dslope_mem_of_mem_openUpperHalfPlane {F : ℂ → ℂ}
    (hF : IsInUpperHalfPlaneHardy F) {w : ℂ} (hw : w ∈ openUpperHalfPlane) (hFw : F w = 0) :
    IsInUpperHalfPlaneHardy (fun z ↦ (z - starRingEnd ℂ w) * dslope F w z) := by
  have hw0 : 0 < w.im := mem_openUpperHalfPlane.mp hw
  let g : ℂ → ℂ := fun z ↦ (z - starRingEnd ℂ w) * dslope F w z
  have hg_diff : DifferentiableOn ℂ g openUpperHalfPlane :=
    (differentiableOn_id.sub (differentiableOn_const (starRingEnd ℂ w))).mul
      fun z hz ↦ ((hF.differentiableOn.analyticAt
        (isOpen_openUpperHalfPlane.mem_nhds hz)).dslope w).differentiableAt.differentiableWithinAt
  obtain ⟨M, _, hbd⟩ := hF.exists_bound
  let r : ℝ := w.im / 2
  have hr : 0 < r := half_pos hw0
  let K : Set ℂ := (Icc (w.re - 1) (w.re + 1)) ×ℂ (Icc r (3 * r))
  have hK_sub : K ⊆ openUpperHalfPlane := fun z hz ↦ mem_openUpperHalfPlane.mpr (hr.trans_le hz.2.1)
  obtain ⟨B, hB⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn
    (hg_diff.continuousOn.mono hK_sub)
  set B₀ : ℝ := max B 0
  have hK_bd : ∀ z ∈ K, ‖g z‖ ≤ B₀ := fun z hz ↦ (hB z hz).trans (le_max_left B 0)
  let I : Set ℝ := Icc (w.re - 1) (w.re + 1)
  have hg_ratio_bd : ∀ {z : ℂ} {c : ℝ}, 0 < c → c ≤ ‖z - w‖ →
      ‖g z‖ ≤ (1 + (2 * w.im) / c) * ‖F z‖ := fun {z c} hc hcz ↦ by
    have hzw : z ≠ w := fun h ↦ by rw [h, sub_self, norm_zero] at hcz; linarith
    have hdz : dslope F w z = F z / (z - w) := by
      rw [dslope_of_ne F hzw, slope_def_field, hFw, sub_zero]
    have hgap : ‖(z - starRingEnd ℂ w) - (z - w)‖ = 2 * w.im := by
      have hsub : (z - starRingEnd ℂ w) - (z - w) = 2 * Complex.I * (w.im : ℂ) := by
        apply Complex.ext <;> simp; ring
      rw [hsub, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hw0.le]
    have hnum : ‖z - starRingEnd ℂ w‖ ≤ ‖z - w‖ + 2 * w.im := by
      calc ‖z - starRingEnd ℂ w‖ = ‖(z - w) + ((z - starRingEnd ℂ w) - (z - w))‖ := by ring_nf
        _ ≤ ‖z - w‖ + ‖(z - starRingEnd ℂ w) - (z - w)‖ := norm_add_le _ _
        _ = ‖z - w‖ + 2 * w.im := by rw [hgap]
    have hfac : ‖z - starRingEnd ℂ w‖ / ‖z - w‖ ≤ 1 + (2 * w.im) / c := by
      have hpos : 0 < ‖z - w‖ := lt_of_lt_of_le hc hcz
      calc ‖z - starRingEnd ℂ w‖ / ‖z - w‖
          ≤ (‖z - w‖ + 2 * w.im) / ‖z - w‖ := div_le_div_of_nonneg_right hnum hpos.le
        _ = 1 + (2 * w.im) / ‖z - w‖ := by rw [add_div, div_self hpos.ne']
        _ ≤ 1 + (2 * w.im) / c := add_le_add_right
            (div_le_div_of_nonneg_left (by positivity) hc hcz) 1
    calc ‖g z‖ = ‖(z - starRingEnd ℂ w) * (F z / (z - w))‖ := by simp [g, hdz]
      _ = (‖z - starRingEnd ℂ w‖ / ‖z - w‖) * ‖F z‖ := by rw [norm_mul, norm_div]; ring
      _ ≤ (1 + (2 * w.im) / c) * ‖F z‖ := mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
  refine (isInUpperHalfPlaneHardy_def _).mpr
    ⟨hg_diff, ⟨(5 + 2 * w.im) ^ 2 * M + 2 * B₀ ^ 2, by positivity, fun y hy ↦ ?_⟩⟩
  have hcont_y : Continuous (fun x : ℝ ↦ g ((x : ℂ) + Complex.I * (y : ℂ))) :=
    hg_diff.continuousOn.comp_continuous (Complex.continuous_ofReal.add continuous_const)
      fun _ ↦ by simp [hy]
  have hind_int : Integrable (I.indicator fun _ : ℝ ↦ B₀ ^ 2) volume :=
    (integrableOn_const (by simp [I, Real.volume_Icc])).integrable_indicator measurableSet_Icc
  have hdom_all : ∀ x : ℝ, ‖g ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2 ≤
      (5 + 2 * w.im) ^ 2 * ‖F ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2 +
        (I.indicator fun _ : ℝ ↦ B₀ ^ 2) x := fun x ↦ by
    by_cases hy_band : y ∈ Icc r (3 * r)
    · by_cases hxI : x ∈ I
      · have hzK : (x : ℂ) + Complex.I * (y : ℂ) ∈ K := ⟨by simpa [I] using hxI, by
          simpa using hy_band⟩
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hK_bd _ hzK) 2
        rw [Set.indicator_of_mem hxI]
        linarith [show 0 ≤ (5 + 2 * w.im) ^ 2 * ‖F ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2 by
          positivity]
      · have hxabs : 1 ≤ |x - w.re| := by
          simp only [I, mem_Icc, not_and, not_le] at hxI
          by_cases h1 : w.re - 1 ≤ x
          · exact (show 1 ≤ x - w.re by linarith [hxI h1]).trans (le_abs_self _)
          · exact (show 1 ≤ -(x - w.re) by linarith).trans (neg_le_abs _)
        have hbd_pt := hg_ratio_bd zero_lt_one (hxabs.trans (by
          simpa using Complex.abs_re_le_norm ((x : ℂ) + Complex.I * (y : ℂ) - w)))
        have hbd_le : ‖g ((x : ℂ) + Complex.I * (y : ℂ))‖ ≤
            (5 + 2 * w.im) * ‖F ((x : ℂ) + Complex.I * (y : ℂ))‖ :=
          hbd_pt.trans (mul_le_mul_of_nonneg_right (by rw [div_one]; linarith) (norm_nonneg _))
        rw [Set.indicator_of_notMem hxI, add_zero]
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hbd_le 2
    · have hy_gap : r ≤ |y - w.im| := by
        simp only [mem_Icc, not_and, not_le] at hy_band
        have hr_eq : r = w.im / 2 := rfl
        by_cases h1 : r ≤ y
        · exact (show r ≤ y - w.im by linarith [hy_band h1, hr_eq]).trans (le_abs_self _)
        · exact (show r ≤ -(y - w.im) by linarith [hr_eq]).trans (neg_le_abs _)
      have hbd_pt := hg_ratio_bd hr (hy_gap.trans (by
        simpa using Complex.abs_im_le_norm ((x : ℂ) + Complex.I * (y : ℂ) - w)))
      have hr5 : 1 + (2 * w.im) / r = 5 := by
        have hr_eq : r = w.im / 2 := rfl; rw [hr_eq]; field_simp [hw0.ne']; ring
      have hbd_le : ‖g ((x : ℂ) + Complex.I * (y : ℂ))‖ ≤
          (5 + 2 * w.im) * ‖F ((x : ℂ) + Complex.I * (y : ℂ))‖ :=
        hbd_pt.trans (mul_le_mul_of_nonneg_right (by rw [hr5]; linarith [hw0.le]) (norm_nonneg _))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hbd_le 2
      rw [mul_pow] at hsq
      linarith [Set.indicator_nonneg (s := I) (fun _ _ ↦ sq_nonneg B₀) x]
  have hdom_int : Integrable (fun x : ℝ ↦
      (5 + 2 * w.im) ^ 2 * ‖F ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2 +
        (I.indicator fun _ : ℝ ↦ B₀ ^ 2) x) volume :=
    ((hbd y hy).1.const_mul _).add hind_int
  have hint_g : Integrable (fun x : ℝ ↦ ‖g ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2) volume :=
    hdom_int.mono' (hcont_y.norm.pow 2).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hdom_all x)
  refine ⟨hint_g, ?_⟩
  have hind_val : ∫ x : ℝ, (I.indicator fun _ : ℝ ↦ B₀ ^ 2) x = 2 * B₀ ^ 2 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  calc ∫ x : ℝ, ‖g ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2
      ≤ ∫ x : ℝ, ((5 + 2 * w.im) ^ 2 * ‖F ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2 +
          (I.indicator fun _ : ℝ ↦ B₀ ^ 2) x) := integral_mono hint_g hdom_int hdom_all
    _ = (5 + 2 * w.im) ^ 2 * (∫ x : ℝ, ‖F ((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2) +
          2 * B₀ ^ 2 := by
        rw [integral_add ((hbd y hy).1.const_mul _) hind_int, integral_const_mul, hind_val]
    _ ≤ (5 + 2 * w.im) ^ 2 * M + 2 * B₀ ^ 2 := by gcongr; exact (hbd y hy).2

/-- If `F ∈ H²(ℂ₊)` vanishes at `w ∈ ℂ₊` and extends continuously to `closedUpperHalfPlane`,
then `z ↦ (z - star w) * dslope F w z` also extends continuously to `closedUpperHalfPlane`. -/
theorem IsInUpperHalfPlaneHardy.continuousOn_dslope_mul {F : ℂ → ℂ}
    (hF : IsInUpperHalfPlaneHardy F) (hcont : ContinuousOn F closedUpperHalfPlane) {w : ℂ}
    (hw : w ∈ openUpperHalfPlane) (hFw : F w = 0) :
    ContinuousOn (fun z ↦ (z - starRingEnd ℂ w) * dslope F w z) closedUpperHalfPlane := by
  have hw0 : 0 < w.im := mem_openUpperHalfPlane.mp hw
  let g : ℂ → ℂ := fun z ↦ (z - starRingEnd ℂ w) * dslope F w z
  have hg_open : ContinuousOn g openUpperHalfPlane :=
    ((continuous_id.sub continuous_const).continuousOn).mul
      (DifferentiableOn.continuousOn fun z hz ↦
        ((hF.differentiableOn.analyticAt (isOpen_openUpperHalfPlane.mem_nhds hz)).dslope
          w).differentiableAt.differentiableWithinAt)
  intro z hz
  rcases (mem_closedUpperHalfPlane.mp hz).lt_or_eq with hz_pos | hz_eq
  · exact (hg_open.continuousAt (isOpen_openUpperHalfPlane.mem_nhds
      (mem_openUpperHalfPlane.mpr hz_pos))).continuousWithinAt
  · have hzw : z ≠ w := fun h ↦ by linarith [congrArg Complex.im h]
    have hc_eq : ContinuousWithinAt (fun u ↦ (u - starRingEnd ℂ w) * (F u / (u - w)))
        closedUpperHalfPlane z :=
      ((continuous_id.sub continuous_const).continuousWithinAt).mul
        ((hcont z hz).div (continuous_id.sub continuous_const).continuousWithinAt
          (sub_ne_zero.mpr hzw))
    refine hc_eq.congr_of_eventuallyEq ?_ (by simp [dslope_of_ne F hzw, slope_def_field, hFw])
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hzw)] with u hu
    simp [dslope_of_ne F hu, slope_def_field, hFw]

/-- On `ℝ`, dividing out a zero `F w = 0` (`w.im ≠ 0`) via `(x - star w) * dslope F w x`
preserves the pointwise modulus `‖F x‖`. -/
theorem norm_dslope_mul_ofReal {F : ℂ → ℂ} {w : ℂ} (hw : w.im ≠ 0) (hFw : F w = 0) (x : ℝ) :
    ‖((x : ℂ) - starRingEnd ℂ w) * dslope F w (x : ℂ)‖ = ‖F (x : ℂ)‖ := by
  have hxw : (x : ℂ) ≠ w := fun h ↦ hw (by simpa using (congrArg Complex.im h).symm)
  have hstar : ‖(x : ℂ) - starRingEnd ℂ w‖ = ‖(x : ℂ) - w‖ := by
    have hs : starRingEnd ℂ ((x : ℂ) - w) = (x : ℂ) - starRingEnd ℂ w := by simp
    rw [← hs, Complex.norm_conj]
  rw [dslope_of_ne F hxw, slope_def_field, hFw, sub_zero, norm_mul, norm_div, hstar,
    mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxw))]

/-- Non-vacuity witness: the function `z ↦ (z + i)⁻¹` belongs to `H²(ℂ₊)`. -/
theorem isInUpperHalfPlaneHardy_inv_add_I :
    IsInUpperHalfPlaneHardy (fun z : ℂ ↦ (z + Complex.I)⁻¹) := by
  have hne : ∀ z ∈ closedUpperHalfPlane, z + Complex.I ≠ 0 := fun z hz h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at him
    linarith [mem_closedUpperHalfPlane.mp hz]
  refine isInUpperHalfPlaneHardy_of_norm_le_div
    ((continuous_id.add continuous_const).continuousOn.inv₀ hne)
    ((differentiableOn_id.add (differentiableOn_const Complex.I)).inv
      fun z hz ↦ hne z (openUpperHalfPlane_subset_closedUpperHalfPlane hz))
    (C := Real.sqrt 2) fun z hz ↦ ?_
  have hz_im : 0 ≤ z.im := mem_closedUpperHalfPlane.mp hz
  have hnorm_sq : 1 + z.re ^ 2 ≤ ‖z + Complex.I‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.I_re, add_zero, Complex.add_im, Complex.I_im]; nlinarith
  have hre_sq : (1 + |z.re|) ^ 2 ≤ (Real.sqrt 2 * ‖z + Complex.I‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), add_sq, sq_abs]
    nlinarith [sq_abs z.re, sq_nonneg (|z.re| - 1)]
  have hden_le : 1 + |z.re| ≤ Real.sqrt 2 * ‖z + Complex.I‖ := by
    have := Real.sqrt_le_sqrt hre_sq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at this
  have hnorm_pos : 0 < ‖z + Complex.I‖ := norm_pos_iff.mpr (hne z hz)
  rw [norm_inv, le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hden_le (inv_nonneg.mpr hnorm_pos.le)).trans_eq
    (by field_simp [hnorm_pos.ne'])

/-- Sharpness witness: nonzero constants do not belong to `H²(ℂ₊)`. -/
theorem not_isInUpperHalfPlaneHardy_const_one :
    ¬ IsInUpperHalfPlaneHardy (fun _ : ℂ ↦ (1 : ℂ)) := fun h ↦ by
  have hint1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) volume := by
    simpa using h.integrable_sq_horizontal zero_lt_one
  rcases integrable_const_iff.mp hint1 with h0 | hfin
  · norm_num at h0
  · exact not_isFiniteMeasure_iff.mpr (by simp) hfin

end QuotientAndBlaschke

end PaperLib.DeBranges
