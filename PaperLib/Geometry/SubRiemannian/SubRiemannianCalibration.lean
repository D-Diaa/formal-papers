module

public import PaperLib.Geometry.SubRiemannian.LevelSetCurvature

import PaperLib.Geometry.SubRiemannian.HorizontalIsoperimetry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Foliated Sub-Riemannian Calibrations and Quantitative Outward Minimality in `ℍ¹`

Homogeneous foliated calibration fields `U_B(p) = ν_ℍ^F(δ_{ρ_B(p)⁻¹}(p))`, `C²` regularity of
`starGauge` away from the vertical axis, and exact perimeter saturation on parabolic dilations
`δ_λ(B)` for domains in the horizontal calibration class `ℬ` (`IsClassB`).

## Main declarations

- `Heisenberg.contDiffOn_starGauge_of_dilationInvariant`,
  `Heisenberg.contDiffOn_starGauge`.
- `Heisenberg.calibField`, `Heisenberg.calibField_def`, `Heisenberg.calibField_fst`,
  `Heisenberg.calibField_snd`, `Heisenberg.calibField_symmDilation`,
  `Heisenberg.horizNorm_calibField`, `Heisenberg.horizNorm_calibField_le_one`,
  `Heisenberg.contDiffOn_calibField`, `Heisenberg.horizDiv_calibField`,
  `Heisenberg.horizDiv_calibField_bounds`, `Heisenberg.integrableOn_horizDiv_calibField`,
  `Heisenberg.locallyIntegrable_horizDiv_calibField`,
  `Heisenberg.horizPerim_symmDilation_eq_lintegral_horizDiv_calibField`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Real

noncomputable section

namespace Heisenberg

/-! ### 1. Smoothness of `starGauge` and Homogeneous Foliated Calibration Field -/

section FoliatedCalibration

private def dilCLM (r : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  { toFun := symmDilation r
    map_add' := fun _ _ ↦ by ext <;> simp <;> ring
    map_smul' := fun _ _ ↦ by ext <;> simp <;> ring
    cont := by
      change Continuous (fun p : ℝ × ℝ × ℝ ↦ (r * p.1, r * p.2.1, r ^ 2 * p.2.2))
      fun_prop }

private lemma isOpen_offZAxis : IsOpen {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≠ 0} :=
  isOpen_ne_fun (by fun_prop) continuous_const

private lemma mem_offZAxis_symmDilation {r : ℝ} (hr : r ≠ 0) {p : ℝ × ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2.1 ^ 2 ≠ 0) :
    (symmDilation r p).1 ^ 2 + (symmDilation r p).2.1 ^ 2 ≠ 0 := by
  rw [symmDilation_def]; dsimp only
  rw [show (r * p.1) ^ 2 + (r * p.2.1) ^ 2 = r ^ 2 * (p.1 ^ 2 + p.2.1 ^ 2) by ring]
  exact mul_ne_zero (pow_ne_zero 2 hr) hp

private lemma symmDilation_inv_cancel {r : ℝ} (hr : r ≠ 0) (p : ℝ × ℝ × ℝ) :
    symmDilation r (symmDilation r⁻¹ p) = p := by
  rw [symmDilation_symmDilation, mul_inv_cancel₀ hr, symmDilation_one]

private lemma inv_symmDilation_cancel {r : ℝ} (hr : r ≠ 0) (p : ℝ × ℝ × ℝ) :
    symmDilation r⁻¹ (symmDilation r p) = p := by
  rw [symmDilation_symmDilation, inv_mul_cancel₀ hr, symmDilation_one]

private lemma ae_offZAxis : ∀ᵐ p : ℝ × ℝ × ℝ ∂volume, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 := by
  have hx : ∀ᵐ p : ℝ × ℝ × ℝ ∂volume, p.1 ≠ 0 := by
    rw [ae_iff, show {a : ℝ × ℝ × ℝ | ¬ a.1 ≠ 0} = ({0} : Set ℝ) ×ˢ (univ : Set (ℝ × ℝ)) by
      ext ⟨x, y, z⟩; simp, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton,
      zero_mul]
  exact hx.mono fun p hp h0 ↦ hp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg p.2.1]))

private lemma hasDerivAt_symmDilation_left (p : ℝ × ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ symmDilation s p) (p.1, p.2.1, 2 * t * p.2.2) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s * p.1) p.1 t := by
    simpa using (hasDerivAt_id t).mul_const p.1
  have h2 : HasDerivAt (fun s : ℝ ↦ s * p.2.1) p.2.1 t := by
    simpa using (hasDerivAt_id t).mul_const p.2.1
  have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * p.2.2) (2 * t * p.2.2) t := by
    simpa [pow_one] using (hasDerivAt_pow 2 t).mul_const p.2.2
  exact h1.prodMk (h2.prodMk h3)

private lemma symmDilation_contDiffAt_prod {k : ℕ∞ω} (q₀ : ℝ × ℝ × ℝ) (l₀ : ℝ) :
    ContDiffAt ℝ k (fun x : (ℝ × ℝ × ℝ) × ℝ ↦ symmDilation x.2 x.1) (q₀, l₀) := by
  change ContDiffAt ℝ k (fun x : (ℝ × ℝ × ℝ) × ℝ ↦
    (x.2 * x.1.1, x.2 * x.1.2.1, x.2 ^ 2 * x.1.2.2)) (q₀, l₀)
  fun_prop

/-- If `B` is strictly parabolic starshaped with defining function `F`, and `F` is `C^k` (`1 ≤ k`)
on a dilation-invariant open set `U ⊆ {0}ᶜ`, then `starGauge B` is `C^k` on `U`. -/
theorem contDiffOn_starGauge_of_dilationInvariant {B : Set (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ}
    (hB : IsStrictlyParabolicStarshaped B F) {k : ℕ∞ω} (hk : (1 : ℕ∞ω) ≤ k)
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hU0 : (0 : ℝ × ℝ × ℝ) ∉ U)
    (hU_dil : ∀ r : ℝ, 0 < r → ∀ q ∈ U, symmDilation r q ∈ U)
    (hFk : ContDiffOn ℝ k F U) : ContDiffOn ℝ k (starGauge B) U := by
  refine fun q₀ hq₀ ↦ ContDiffAt.contDiffWithinAt ?_
  have hq_ne : q₀ ≠ 0 := fun h ↦ hU0 (h ▸ hq₀)
  set l₀ : ℝ := starGauge B q₀
  have hl₀ : 0 < l₀ := starGauge_pos_of_ne_zero hB hq_ne
  let w₀ : ℝ × ℝ × ℝ := symmDilation l₀⁻¹ q₀
  have hw₀_U : w₀ ∈ U := hU_dil l₀⁻¹ (inv_pos.mpr hl₀) q₀ hq₀
  have hw₀_Fr : w₀ ∈ frontier B := (starGauge_eq_iff_mem_frontier hB hl₀).mp rfl
  have hF_w₀_0 : F w₀ = 0 := by rw [hB.2.2.2.2.1] at hw₀_Fr; exact hw₀_Fr
  let Φ : (ℝ × ℝ × ℝ) × ℝ → ℝ := fun x ↦ F (symmDilation x.2⁻¹ x.1)
  have hk0 : k ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hk).ne'
  have hinv_cd : ContDiffAt ℝ k (fun x : (ℝ × ℝ × ℝ) × ℝ ↦ x.2⁻¹) (q₀, l₀) :=
    contDiffAt_snd.inv hl₀.ne'
  have hΦ_cd : ContDiffAt ℝ k Φ (q₀, l₀) := by
    have hcomp_prod : ContDiffAt ℝ k (fun x : (ℝ × ℝ × ℝ) × ℝ ↦ symmDilation x.2⁻¹ x.1)
        (q₀, l₀) := by
      change ContDiffAt ℝ k ((fun x : (ℝ × ℝ × ℝ) × ℝ ↦ symmDilation x.2 x.1) ∘
        fun x : (ℝ × ℝ × ℝ) × ℝ ↦ (x.1, x.2⁻¹)) (q₀, l₀)
      exact (symmDilation_contDiffAt_prod q₀ l₀⁻¹).comp (q₀, l₀) (contDiffAt_fst.prodMk hinv_cd)
    exact (hFk.contDiffAt (hU.mem_nhds hw₀_U)).comp (q₀, l₀) hcomp_prod
  have hderiv_l : HasDerivAt (fun l : ℝ ↦ Φ (q₀, l))
      (-l₀⁻¹ * fderiv ℝ F w₀ (parabolicRadialField w₀)) l₀ := by
    have hcomp : HasDerivAt (fun l : ℝ ↦ symmDilation l⁻¹ q₀)
        (-l₀⁻¹ • parabolicRadialField w₀) l₀ := by
      have hhd := (hasDerivAt_symmDilation_left q₀ l₀⁻¹).scomp l₀ (hasDerivAt_inv hl₀.ne')
      refine hhd.congr_deriv ?_
      ext <;> simp [w₀, symmDilation_def, parabolicRadialField_def, smul_eq_mul] <;>
        field_simp [hl₀.ne']
    have hF_d := ((hFk.contDiffAt (hU.mem_nhds hw₀_U)).differentiableAt hk0).hasFDerivAt
    have hres := hF_d.comp_hasDerivAt l₀ hcomp
    change HasDerivAt (fun l : ℝ ↦ Φ (q₀, l))
      (fderiv ℝ F w₀ (-l₀⁻¹ • parabolicRadialField w₀)) l₀ at hres
    simpa [map_smul, smul_eq_mul] using hres
  have hinv_clm :
      (fderiv ℝ Φ (q₀, l₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) ℝ).IsInvertible := by
    have h1 : (fderiv ℝ Φ (q₀, l₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) ℝ) 1 =
        -l₀⁻¹ * fderiv ℝ F w₀ (parabolicRadialField w₀) := by
      have hline : HasDerivAt (fun t : ℝ ↦ Φ (q₀, l₀ + t))
          ((fderiv ℝ Φ (q₀, l₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) ℝ) 1) 0 := by
        have hd : HasFDerivAt Φ (fderiv ℝ Φ (q₀, l₀)) (q₀, l₀ + 0) := by
          simpa using (hΦ_cd.differentiableAt hk0).hasFDerivAt
        have harg : HasDerivAt (fun t : ℝ ↦ (q₀, l₀ + t)) (0, (1 : ℝ)) 0 :=
          (hasDerivAt_const (0 : ℝ) q₀).prodMk ((hasDerivAt_id (0 : ℝ)).const_add l₀)
        exact hd.comp_hasDerivAt (0 : ℝ) harg
      have hline2 : HasDerivAt (fun t : ℝ ↦ Φ (q₀, l₀ + t))
          (-l₀⁻¹ * fderiv ℝ F w₀ (parabolicRadialField w₀)) 0 := by
        have h' : HasDerivAt (fun l : ℝ ↦ Φ (q₀, l))
            (-l₀⁻¹ * fderiv ℝ F w₀ (parabolicRadialField w₀)) (l₀ + 0) := by
          simpa using hderiv_l
        have hc := h'.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add l₀)
        simpa [Function.comp_def] using hc
      exact hline.unique hline2
    have hne : (fderiv ℝ Φ (q₀, l₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) ℝ) 1 ≠ 0 := by
      rw [h1]; exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hl₀.ne'))
        (hB.2.2.2.2.2 w₀ hw₀_Fr).ne'
    refine ⟨(LinearEquiv.smulOfNeZero ℝ ℝ
      ((fderiv ℝ Φ (q₀, l₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) ℝ) 1) hne
      ).toContinuousLinearEquiv, ContinuousLinearMap.ext fun t ↦ ?_⟩
    change (fderiv ℝ Φ (q₀, l₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) ℝ) 1 * t =
      (fderiv ℝ Φ (q₀, l₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ × ℝ) ℝ) t
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  let g := hΦ_cd.implicitFunction hk0 hinv_clm
  have hg_cd : ContDiffAt ℝ k g q₀ := hΦ_cd.contDiffAt_implicitFunction hk0 hinv_clm
  have hg_eq : starGauge B =ᶠ[𝓝 q₀] g := by
    have hg_cont : ContinuousAt g q₀ := (hg_cd.differentiableAt hk0).continuousAt
    have hg_pos : ∀ᶠ q in 𝓝 q₀, 0 < g q := by
      have : g q₀ = l₀ := hΦ_cd.implicitFunction_apply_self hk0 hinv_clm
      exact hg_cont.eventually (Ioi_mem_nhds (this ▸ hl₀))
    have hΦ_ev : ∀ᶠ q in 𝓝 q₀, Φ (q, g q) = 0 := by
      simpa [Φ, w₀, hF_w₀_0] using hΦ_cd.eventually_apply_implicitFunction hk0 hinv_clm
    filter_upwards [hg_pos, hΦ_ev] with q hgq hΦq
    have hzero : F (symmDilation (g q)⁻¹ q) = 0 := hΦq
    exact (starGauge_eq_iff_mem_frontier hB hgq).mpr
      (by rw [hB.2.2.2.2.1]; exact hzero)
  exact hg_cd.congr_of_eventuallyEq hg_eq

/-- For `B ∈ ℬ` with defining function `F`, `starGauge B` is `C²` away from the vertical axis. -/
theorem contDiffOn_starGauge {B : Set (ℝ × ℝ × ℝ)} {δ H₀ : ℝ} (hB : IsClassB B δ H₀) :
    ContDiffOn ℝ 2 (starGauge B) {p | p.1 ^ 2 + p.2.1 ^ 2 ≠ 0} := by
  rcases hB with ⟨_, _, _, _, F, _, _, _, _, _, _, _, hSt, hF2, _⟩
  exact contDiffOn_starGauge_of_dilationInvariant hSt (by decide) isOpen_offZAxis
    (by simp) (fun r hr q hq ↦ mem_offZAxis_symmDilation hr.ne' hq) hF2

private lemma starGauge_frontier_offZAxis {B : Set (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ}
    (hSt : IsStrictlyParabolicStarshaped B F) {p : ℝ × ℝ × ℝ} (hp : p.1 ^ 2 + p.2.1 ^ 2 ≠ 0) :
    0 < starGauge B p ∧ symmDilation (starGauge B p)⁻¹ p ∈ frontier B ∧
      (symmDilation (starGauge B p)⁻¹ p).1 ^ 2 +
        (symmDilation (starGauge B p)⁻¹ p).2.1 ^ 2 ≠ 0 := by
  have hp0 : p ≠ 0 := fun h0 ↦ hp (by simp [h0])
  have hl0 : 0 < starGauge B p := starGauge_pos_of_ne_zero hSt hp0
  exact ⟨hl0, (starGauge_eq_iff_mem_frontier hSt hl0).mp rfl,
    mem_offZAxis_symmDilation (inv_ne_zero hl0.ne') hp⟩

/-- Homogeneous foliated calibration field `U_B(p) = ν_ℍ^F(δ_{ρ_B(p)⁻¹}(p))` associated with
`B ⊆ ℝ × ℝ × ℝ` and its defining function `F`. -/
def calibField (B : Set (ℝ × ℝ × ℝ)) (F : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  levelSetHorizNormal F (symmDilation (starGauge B p)⁻¹ p)

lemma calibField_def (B : Set (ℝ × ℝ × ℝ)) (F : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    calibField B F p = levelSetHorizNormal F (symmDilation (starGauge B p)⁻¹ p) := rfl

@[simp, grind =] lemma calibField_fst (B : Set (ℝ × ℝ × ℝ)) (F : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) :
    (calibField B F p).1 =
      (levelSetHorizNormal F (symmDilation (starGauge B p)⁻¹ p)).1 := rfl

@[simp, grind =] lemma calibField_snd (B : Set (ℝ × ℝ × ℝ)) (F : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) :
    (calibField B F p).2 =
      (levelSetHorizNormal F (symmDilation (starGauge B p)⁻¹ p)).2 := rfl

/-- Parabolic `0`-homogeneity of `calibField`: `U_B(δ_r(p)) = U_B(p)` for `r > 0`. -/
theorem calibField_symmDilation {B : Set (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ}
    (hSt : IsStrictlyParabolicStarshaped B F) {r : ℝ} (hr : 0 < r) (p : ℝ × ℝ × ℝ) :
    calibField B F (symmDilation r p) = calibField B F p := by
  rw [calibField_def, calibField_def]
  have hsg : starGauge B (symmDilation r p) = r * starGauge B p := by
    rw [symmDilation_def]; exact starGauge_dilation hSt hr.le p
  rw [hsg, mul_inv, symmDilation_symmDilation, mul_assoc,
    mul_comm (starGauge B p)⁻¹ r, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

/-- Away from the vertical axis, `calibField B F p` has unit horizontal norm. -/
theorem horizNorm_calibField {B : Set (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ}
    (hSt : IsStrictlyParabolicStarshaped B F)
    (hgrad : ∀ p ∈ frontier B, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 → horizGrad F p ≠ 0)
    {p : ℝ × ℝ × ℝ} (hp : p.1 ^ 2 + p.2.1 ^ 2 ≠ 0) :
    horizNorm (calibField B F p) = 1 := by
  obtain ⟨_, hwFr, hw_ne⟩ := starGauge_frontier_offZAxis hSt hp
  exact horizNorm_levelSetHorizNormal (hgrad _ hwFr hw_ne)

/-- Everywhere in `ℝ³`, `horizNorm (calibField B F p) ≤ 1`. -/
theorem horizNorm_calibField_le_one (B : Set (ℝ × ℝ × ℝ)) (F : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : horizNorm (calibField B F p) ≤ 1 :=
  horizNorm_levelSetHorizNormal_le_one F (symmDilation (starGauge B p)⁻¹ p)

/-- On `{x² + y² ≠ 0}`, the foliated calibration field `calibField B F` is `C¹`. -/
theorem contDiffOn_calibField {B : Set (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ}
    (hSt : IsStrictlyParabolicStarshaped B F)
    (hF2 : ContDiffOn ℝ 2 F {p | p.1 ^ 2 + p.2.1 ^ 2 ≠ 0})
    (hgrad : ∀ p ∈ frontier B, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 → horizGrad F p ≠ 0) :
    ContDiffOn ℝ 1 (calibField B F) {p | p.1 ^ 2 + p.2.1 ^ 2 ≠ 0} := by
  refine fun p hp ↦ ContDiffAt.contDiffWithinAt ?_
  obtain ⟨hl0, hwFr, hw_ne⟩ := starGauge_frontier_offZAxis hSt hp
  have hsg_cd : ContDiffAt ℝ 2 (starGauge B) p :=
    (contDiffOn_starGauge_of_dilationInvariant hSt (by decide) isOpen_offZAxis (by simp)
      (fun r hr q hq ↦ mem_offZAxis_symmDilation hr.ne' hq) hF2).contDiffAt
      (isOpen_offZAxis.mem_nhds hp)
  have hν_cd : ContDiffAt ℝ 1 (levelSetHorizNormal F) (symmDilation (starGauge B p)⁻¹ p) :=
    contDiffAt_levelSetHorizNormal (hF2.contDiffAt (isOpen_offZAxis.mem_nhds hw_ne))
      (hgrad _ hwFr hw_ne)
  have hmap_cd : ContDiffAt ℝ 1 (fun q ↦ symmDilation (starGauge B q)⁻¹ q) p := by
    have hinv : ContDiffAt ℝ 1 (fun q ↦ (starGauge B q)⁻¹) p :=
      (hsg_cd.of_le (by decide)).inv hl0.ne'
    change ContDiffAt ℝ 1 ((fun x : (ℝ × ℝ × ℝ) × ℝ ↦ symmDilation x.2 x.1) ∘
      fun q : ℝ × ℝ × ℝ ↦ (q, (starGauge B q)⁻¹)) p
    exact (symmDilation_contDiffAt_prod p (starGauge B p)⁻¹).comp p (contDiffAt_id.prodMk hinv)
  exact ContDiffAt.comp (g := levelSetHorizNormal F)
    (f := fun q : ℝ × ℝ × ℝ ↦ symmDilation (starGauge B q)⁻¹ q) p hν_cd hmap_cd

private lemma calibField_eq_on_level {B : Set (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ}
    (hSt : IsStrictlyParabolicStarshaped B F)
    (hF2 : ContDiffOn ℝ 2 F {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≠ 0})
    {p₀ : ℝ × ℝ × ℝ} (hp₀ : p₀.1 ^ 2 + p₀.2.1 ^ 2 ≠ 0) :
    let l₀ := starGauge B p₀
    let F₀ : ℝ × ℝ × ℝ → ℝ := F ∘ symmDilation l₀⁻¹
    ∀ᶠ q in 𝓝 p₀, starGauge B q = l₀ → calibField B F q = levelSetHorizNormal F₀ q := by
  intro l₀ F₀
  obtain ⟨hl₀, _, hw₀_ne⟩ := starGauge_frontier_offZAxis hSt hp₀
  have hF_cd := hF2.contDiffAt (isOpen_offZAxis.mem_nhds hw₀_ne)
  have hF_ev := (hF_cd.eventually (by decide)).mono fun y hy ↦ hy.differentiableAt (by decide)
  filter_upwards [(dilCLM l₀⁻¹).continuous.continuousAt.eventually hF_ev] with q hFq hql
  rw [calibField_def, hql]
  exact (levelSetHorizNormal_comp_symmDilation (inv_pos.mpr hl₀) hFq).symm

/-- Exact divergence identity on `{x² + y² ≠ 0}`:
`div_ℍ(U_B)(p) = ρ_B(p)⁻¹ * H_ℍ^F(δ_{ρ_B(p)⁻¹}(p))`. -/
theorem horizDiv_calibField {B : Set (ℝ × ℝ × ℝ)} {F : ℝ × ℝ × ℝ → ℝ}
    (hSt : IsStrictlyParabolicStarshaped B F)
    (hF2 : ContDiffOn ℝ 2 F {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≠ 0})
    (hgrad : ∀ p ∈ frontier B, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 → horizGrad F p ≠ 0)
    {p₀ : ℝ × ℝ × ℝ} (hp₀ : p₀.1 ^ 2 + p₀.2.1 ^ 2 ≠ 0) :
    horizDiv (calibField B F) p₀ =
      (starGauge B p₀)⁻¹ * levelSetHorizMeanCurv F (symmDilation (starGauge B p₀)⁻¹ p₀) := by
  set l₀ := starGauge B p₀
  obtain ⟨hl₀, hw₀_Fr, hw₀_ne⟩ := starGauge_frontier_offZAxis hSt hp₀
  have hF_cd := hF2.contDiffAt (isOpen_offZAxis.mem_nhds hw₀_ne)
  have hU_cd := (contDiffOn_calibField hSt hF2 hgrad).contDiffAt (isOpen_offZAxis.mem_nhds hp₀)
  let F₀ : ℝ × ℝ × ℝ → ℝ := F ∘ symmDilation l₀⁻¹
  have hF₀_cd : ContDiffAt ℝ 2 F₀ p₀ := hF_cd.comp p₀ (dilCLM l₀⁻¹).contDiff.contDiffAt
  have hF₀_grad : horizGrad F₀ p₀ ≠ 0 := by
    have hgeq : horizGrad F₀ p₀ = l₀⁻¹ • horizGrad F (symmDilation l₀⁻¹ p₀) := by
      rw [horizGrad_def, horizGrad_def]
      exact Prod.ext (derivX_comp_symmDilation l₀⁻¹ p₀ (hF_cd.differentiableAt (by decide)))
        (derivY_comp_symmDilation l₀⁻¹ p₀ (hF_cd.differentiableAt (by decide)))
    rw [hgeq]; exact smul_ne_zero (inv_ne_zero hl₀.ne') (hgrad _ hw₀_Fr hw₀_ne)
  let ν₁ := calibField B F
  let ν₂ := levelSetHorizNormal F₀
  have hν₂_cd : ContDiffAt ℝ 1 ν₂ p₀ := contDiffAt_levelSetHorizNormal hF₀_cd hF₀_grad
  let e : ℝ × ℝ := ν₂ p₀
  have he : e.1 ^ 2 + e.2 ^ 2 = 1 := by
    rw [← horizNorm_sq, horizNorm_levelSetHorizNormal hF₀_grad]; norm_num
  have hν_eq0 : ν₁ p₀ = e := (calibField_eq_on_level hSt hF2 hp₀).self_of_nhds rfl
  let V₁ : ℝ × ℝ × ℝ := e.1 • vecX p₀ + e.2 • vecY p₀
  let V₂ : ℝ × ℝ × ℝ := (-e.2) • vecX p₀ + e.1 • vecY p₀
  have horth : ∀ φ : ℝ × ℝ × ℝ → ℝ × ℝ, DifferentiableAt ℝ φ p₀ →
      horizDiv φ p₀ =
        fderiv ℝ (fun q ↦ e.1 * (φ q).1 + e.2 * (φ q).2) p₀ V₁ +
          fderiv ℝ (fun q ↦ (-e.2) * (φ q).1 + e.1 * (φ q).2) p₀ V₂ := fun φ hφ ↦ by
    have h1 : DifferentiableAt ℝ (fun q ↦ (φ q).1) p₀ := differentiableAt_fst.comp p₀ hφ
    have h2 : DifferentiableAt ℝ (fun q ↦ (φ q).2) p₀ := differentiableAt_snd.comp p₀ hφ
    have hf1 := ((h1.hasFDerivAt.const_mul e.1).fun_add (h2.hasFDerivAt.const_mul e.2)).fderiv
    have hf2 := ((h1.hasFDerivAt.const_mul (-e.2)).fun_add (h2.hasFDerivAt.const_mul e.1)).fderiv
    change fderiv ℝ (fun q ↦ e.1 * (φ q).1 + e.2 * (φ q).2) p₀ = _ at hf1
    change fderiv ℝ (fun q ↦ (-e.2) * (φ q).1 + e.1 * (φ q).2) p₀ = _ at hf2
    rw [hf1, hf2, horizDiv_def, derivX_def, derivY_def]
    simp only [add_apply, smul_apply, smul_eq_mul, map_add, map_smul, V₁, V₂]
    linear_combination -(fderiv ℝ (fun q ↦ (φ q).1) p₀ (vecX p₀) +
      fderiv ℝ (fun q ↦ (φ q).2) p₀ (vecY p₀)) * he
  have hmax_zero : ∀ ν : ℝ × ℝ × ℝ → ℝ × ℝ, ν p₀ = e → (∀ q, horizNorm (ν q) ≤ 1) →
      fderiv ℝ (fun q ↦ e.1 * (ν q).1 + e.2 * (ν q).2) p₀ = 0 := fun ν hνp hνb ↦ by
    refine IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun q ↦ ?_)
    have hcs := (le_abs_self _).trans (abs_inner_le_horizNorm e (ν q))
    have hne : horizNorm e = 1 := by rw [horizNorm_def, he]; simp
    have hmul : horizNorm e * horizNorm (ν q) ≤ 1 := by rw [hne, one_mul]; exact hνb q
    have hval : e.1 * (ν p₀).1 + e.2 * (ν p₀).2 = 1 := by rw [hνp]; linarith [sq e.1, sq e.2]
    change e.1 * (ν q).1 + e.2 * (ν q).2 ≤ e.1 * (ν p₀).1 + e.2 * (ν p₀).2
    rw [hval]; exact hcs.trans hmul
  have hdiv_eq : horizDiv ν₁ p₀ = horizDiv ν₂ p₀ := by
    rw [horth ν₁ (hU_cd.differentiableAt one_ne_zero),
      horth ν₂ (hν₂_cd.differentiableAt one_ne_zero),
      hmax_zero ν₁ hν_eq0 (horizNorm_calibField_le_one B F),
      hmax_zero ν₂ rfl (horizNorm_levelSetHorizNormal_le_one F₀)]
    simp only [zero_apply, zero_add]
    let arg : ℝ × ℝ → ℝ × ℝ × ℝ := fun ts ↦ p₀ + ts.1 • V₂ + ts.2 • V₁
    let φ : ℝ × ℝ → ℝ := F₀ ∘ arg
    let L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight V₂ +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight V₁
    let x₀ : ℝ × ℝ := (0, 0)
    have harg0 : arg x₀ = p₀ := by simp [arg, x₀]
    have hL : HasFDerivAt arg L x₀ :=
      (((hasFDerivAt_const p₀ x₀).fun_add
        ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).smul_const V₂)).fun_add
        ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).smul_const V₁)).congr_fderiv (by simp [L])
    have hφ_cd : ContDiffAt ℝ 1 φ x₀ := by
      have hF₀' : ContDiffAt ℝ 1 F₀ (arg x₀) := by
        rw [harg0]; exact hF₀_cd.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
      have harg_cd : ContDiffAt ℝ 1 arg x₀ := by
        change ContDiffAt ℝ 1 (fun ts : ℝ × ℝ ↦ p₀ + ts.1 • V₂ + ts.2 • V₁) x₀
        fun_prop
      exact hF₀'.comp x₀ harg_cd
    have hφ_fd : HasFDerivAt φ ((fderiv ℝ F₀ p₀).comp L) x₀ := by
      have hF₀_fd : HasFDerivAt F₀ (fderiv ℝ F₀ p₀) (arg x₀) := by
        rw [harg0]; exact (hF₀_cd.differentiableAt (by decide)).hasFDerivAt
      exact hF₀_fd.comp x₀ hL
    have he1 : e.1 = (horizNorm (horizGrad F₀ p₀))⁻¹ * derivX F₀ p₀ := rfl
    have he2 : e.2 = (horizNorm (horizGrad F₀ p₀))⁻¹ * derivY F₀ p₀ := rfl
    have hφ_V₁ : fderiv ℝ F₀ p₀ V₁ = horizNorm (horizGrad F₀ p₀) := by
      have hpos : 0 < horizNorm (horizGrad F₀ p₀) := by
        rw [horizNorm_def]; refine Real.sqrt_pos.mpr ?_
        by_contra hle; push Not at hle
        have hsq0 : (horizGrad F₀ p₀).1 ^ 2 + (horizGrad F₀ p₀).2 ^ 2 = 0 :=
          le_antisymm hle (by positivity)
        exact hF₀_grad (Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (horizGrad F₀ p₀).2]))
          (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (horizGrad F₀ p₀).1])))
      have hsq : derivX F₀ p₀ ^ 2 + derivY F₀ p₀ ^ 2 = horizNorm (horizGrad F₀ p₀) ^ 2 := by
        rw [horizNorm_sq, horizGrad_def]
      rw [show fderiv ℝ F₀ p₀ V₁ = e.1 * derivX F₀ p₀ + e.2 * derivY F₀ p₀ by
        simp [V₁, derivX_def, derivY_def, smul_eq_mul], he1, he2]
      field_simp [hpos.ne']; linarith
    have hφ_V₂ : fderiv ℝ F₀ p₀ V₂ = 0 := by
      rw [show fderiv ℝ F₀ p₀ V₂ = (-e.2) * derivX F₀ p₀ + e.1 * derivY F₀ p₀ by
        simp [V₂, derivX_def, derivY_def, smul_eq_mul], he1, he2]; ring
    have hif₂ : (fderiv ℝ φ (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
      have hne : (fderiv ℝ φ (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 ≠ 0 := by
        change (fderiv ℝ φ x₀) (0, 1) ≠ 0
        have hL01 : L (0, 1) = V₁ := by simp [L]
        rw [hφ_fd.fderiv, ContinuousLinearMap.comp_apply, hL01, hφ_V₁]
        intro h0
        have hsq0 : (horizGrad F₀ p₀).1 ^ 2 + (horizGrad F₀ p₀).2 ^ 2 = 0 := by
          rw [← horizNorm_sq, h0]; norm_num
        exact hF₀_grad (Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (horizGrad F₀ p₀).2]))
          (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (horizGrad F₀ p₀).1])))
      refine ⟨(LinearEquiv.smulOfNeZero ℝ ℝ
        ((fderiv ℝ φ (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1) hne).toContinuousLinearEquiv,
        ContinuousLinearMap.ext fun t ↦ ?_⟩
      change (fderiv ℝ φ (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 * t =
        (fderiv ℝ φ (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) t
      rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    let s : ℝ → ℝ := hφ_cd.implicitFunction one_ne_zero hif₂
    have hs0 : s 0 = 0 := hφ_cd.implicitFunction_apply_self one_ne_zero hif₂
    have hs_hd : HasDerivAt s 0 0 := by
      refine ((hφ_cd.hasStrictFDerivAt_implicitFunction one_ne_zero
        hif₂).hasFDerivAt.hasDerivAt).congr_deriv ?_
      have hzero : (fderiv ℝ φ x₀) (1, 0) = 0 := by
        have hL10 : L (1, 0) = V₂ := by simp [L]
        rw [hφ_fd.fderiv, ContinuousLinearMap.comp_apply, hL10, hφ_V₂]
      simp [hzero]
    let γ : ℝ → ℝ × ℝ × ℝ := fun t ↦ p₀ + t • V₂ + s t • V₁
    have hγ0 : γ 0 = p₀ := by simp [γ, hs0]
    have hγ_hd : HasDerivAt γ V₂ 0 :=
      ((((hasDerivAt_id (0 : ℝ)).smul_const V₂).const_add p₀).fun_add
        (hs_hd.smul_const V₁)).congr_deriv (by simp)
    let g₁ : ℝ × ℝ × ℝ → ℝ := fun q ↦ (-e.2) * (ν₁ q).1 + e.1 * (ν₁ q).2
    let g₂ : ℝ × ℝ × ℝ → ℝ := fun q ↦ (-e.2) * (ν₂ q).1 + e.1 * (ν₂ q).2
    have hgd : ∀ {ν : ℝ × ℝ × ℝ → ℝ × ℝ}, DifferentiableAt ℝ ν p₀ →
        DifferentiableAt ℝ (fun q ↦ (-e.2) * (ν q).1 + e.1 * (ν q).2) (γ 0) := fun {ν} hν ↦ by
      rw [hγ0]; exact ((differentiableAt_fst.comp p₀ hν).const_mul (-e.2)).add
        ((differentiableAt_snd.comp p₀ hν).const_mul e.1)
    have hev_g : (g₁ ∘ γ) =ᶠ[𝓝 (0 : ℝ)] (g₂ ∘ γ) := by
      have hγ_cont : Tendsto γ (𝓝 0) (𝓝 p₀) := by simpa [hγ0] using hγ_hd.continuousAt.tendsto
      have hF₀0 : F₀ p₀ = 0 := by rw [hSt.2.2.2.2.1] at hw₀_Fr; exact hw₀_Fr
      have hs_ev : ∀ᶠ t in 𝓝 (0 : ℝ), φ (t, s t) = 0 := by
        simpa [φ, arg, x₀, s, hF₀0] using hφ_cd.eventually_apply_implicitFunction one_ne_zero hif₂
      filter_upwards [hs_ev, hγ_cont.eventually (calibField_eq_on_level hSt hF2 hp₀)]
        with t ht hνt
      have hρt : starGauge B (γ t) = l₀ := (starGauge_eq_iff_mem_frontier hSt hl₀).mpr
        (by rw [hSt.2.2.2.2.1]; exact ht)
      have heq_t := hνt hρt
      dsimp only [Function.comp_apply, g₁, g₂, ν₁, ν₂]
      rw [heq_t]
    have hres := (((hgd (hU_cd.differentiableAt one_ne_zero)).hasFDerivAt.comp_hasDerivAt 0
      hγ_hd).congr_of_eventuallyEq hev_g.symm).unique
      ((hgd (hν₂_cd.differentiableAt one_ne_zero)).hasFDerivAt.comp_hasDerivAt 0 hγ_hd)
    change (fderiv ℝ g₁ (γ 0)) V₂ = (fderiv ℝ g₂ (γ 0)) V₂ at hres
    rwa [hγ0] at hres
  rw [hdiv_eq]
  change levelSetHorizMeanCurv (F ∘ symmDilation l₀⁻¹) p₀ = _
  exact levelSetHorizMeanCurv_comp_symmDilation (inv_pos.mpr hl₀) hF_cd (hgrad _ hw₀_Fr hw₀_ne)

/-- Two-sided divergence bounds `δ / ρ_B(p) ≤ div_ℍ(U_B)(p) ≤ H₀ / ρ_B(p)` away from `𝒵`. -/
theorem horizDiv_calibField_bounds {B : Set (ℝ × ℝ × ℝ)} {δ H₀ : ℝ}
    {F : ℝ × ℝ × ℝ → ℝ} (hSt : IsStrictlyParabolicStarshaped B F)
    (hF2 : ContDiffOn ℝ 2 F {p | p.1 ^ 2 + p.2.1 ^ 2 ≠ 0})
    (hcurv : ∀ p ∈ frontier B, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 →
      horizGrad F p ≠ 0 ∧ δ ≤ levelSetHorizMeanCurv F p ∧ levelSetHorizMeanCurv F p ≤ H₀)
    {p : ℝ × ℝ × ℝ} (hp : p.1 ^ 2 + p.2.1 ^ 2 ≠ 0) :
    δ / starGauge B p ≤ horizDiv (calibField B F) p ∧
      horizDiv (calibField B F) p ≤ H₀ / starGauge B p := by
  obtain ⟨hl0, hwFr, hw_ne⟩ := starGauge_frontier_offZAxis hSt hp
  obtain ⟨_, hlo, hhi⟩ := hcurv _ hwFr hw_ne
  rw [horizDiv_calibField hSt hF2 (fun q hq hqne ↦ (hcurv q hq hqne).1) hp,
    inv_mul_eq_div]
  exact ⟨div_le_div_of_nonneg_right hlo hl0.le, div_le_div_of_nonneg_right hhi hl0.le⟩

/-- On every bounded set `S`, `div_ℍ(U_B)` is Lebesgue integrable (and hence locally integrable on
`ℝ × ℝ × ℝ`). -/
theorem integrableOn_horizDiv_calibField {B : Set (ℝ × ℝ × ℝ)} {δ H₀ : ℝ}
    (hδ : 0 ≤ δ) {F : ℝ × ℝ × ℝ → ℝ} (hSt : IsStrictlyParabolicStarshaped B F)
    (hF2 : ContDiffOn ℝ 2 F {p | p.1 ^ 2 + p.2.1 ^ 2 ≠ 0})
    (hcurv : ∀ p ∈ frontier B, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 →
      horizGrad F p ≠ 0 ∧ δ ≤ levelSetHorizMeanCurv F p ∧ levelSetHorizMeanCurv F p ≤ H₀)
    {S : Set (ℝ × ℝ × ℝ)} (hS : Bornology.IsBounded S) :
    IntegrableOn (horizDiv (calibField B F)) S volume := by
  have hH₀ : 0 ≤ H₀ := by
    obtain ⟨_, hwFr, hw_ne⟩ := starGauge_frontier_offZAxis hSt (p := ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      (by norm_num)
    obtain ⟨_, hlo, hhi⟩ := hcurv _ hwFr hw_ne
    linarith
  have hgrad : ∀ p ∈ frontier B, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 → horizGrad F p ≠ 0 :=
    fun p hp hne ↦ (hcurv p hp hne).1
  have hU_cd := contDiffOn_calibField hSt hF2 hgrad
  have hcont : ContinuousOn (horizDiv (calibField B F))
      {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≠ 0} := fun p hp ↦ by
    have hcd := hU_cd.contDiffAt (isOpen_offZAxis.mem_nhds hp)
    have h1 := ((contDiffAt_fst.comp p hcd).fderiv_right (m := 0) le_rfl).continuousAt
    have h2 := ((contDiffAt_snd.comp p hcd).fderiv_right (m := 0) le_rfl).continuousAt
    have hX : ContinuousAt vecX p := by rw [funext vecX_def]; fun_prop
    have hY : ContinuousAt vecY p := by rw [funext vecY_def]; fun_prop
    rw [funext (horizDiv_def (calibField B F))]
    exact ((h1.clm_apply hX).add (h2.clm_apply hY)).continuousWithinAt
  have hae_off : ∀ᵐ p : ℝ × ℝ × ℝ ∂volume.restrict S, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 :=
    ae_restrict_of_ae ae_offZAxis
  have hmeas : AEStronglyMeasurable (horizDiv (calibField B F)) (volume.restrict S) := by
    let U : Set (ℝ × ℝ × ℝ) := {p | p.1 ^ 2 + p.2.1 ^ 2 ≠ 0}
    have hU_m : MeasurableSet U := isOpen_offZAxis.measurableSet
    have hae_ind : U.indicator (horizDiv (calibField B F)) =ᵐ[volume.restrict S]
        horizDiv (calibField B F) :=
      hae_off.mono fun p hp ↦ indicator_of_mem hp _
    exact (aestronglyMeasurable_indicator_iff hU_m).mpr
      (hcont.aestronglyMeasurable hU_m) |>.congr hae_ind
  refine ((integrableOn_inv_starGauge hSt hS).const_mul H₀).mono' hmeas ?_
  filter_upwards [hae_off] with p hp
  have hbd := horizDiv_calibField_bounds hSt hF2 hcurv hp
  have hp_ne : p ≠ 0 := by rintro rfl; exact hp (by norm_num)
  have hsg := starGauge_pos_of_ne_zero hSt hp_ne
  have hnn : 0 ≤ horizDiv (calibField B F) p := (div_nonneg hδ hsg.le).trans hbd.1
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  simpa [Real.norm_eq_abs, abs_of_nonneg hH₀, div_eq_mul_inv] using hbd.2

/-- `div_ℍ(U_B)` is locally Lebesgue integrable on `ℝ × ℝ × ℝ`. -/
theorem locallyIntegrable_horizDiv_calibField {B : Set (ℝ × ℝ × ℝ)} {δ H₀ : ℝ}
    (hδ : 0 ≤ δ) {F : ℝ × ℝ × ℝ → ℝ} (hSt : IsStrictlyParabolicStarshaped B F)
    (hF2 : ContDiffOn ℝ 2 F {p | p.1 ^ 2 + p.2.1 ^ 2 ≠ 0})
    (hcurv : ∀ p ∈ frontier B, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 →
      horizGrad F p ≠ 0 ∧ δ ≤ levelSetHorizMeanCurv F p ∧ levelSetHorizMeanCurv F p ≤ H₀) :
    LocallyIntegrable (horizDiv (calibField B F)) volume :=
  locallyIntegrable_iff.mpr fun _ hK ↦
    integrableOn_horizDiv_calibField hδ hSt hF2 hcurv hK.isBounded

/-- **Exact calibration saturation on parabolic dilations**: for every `B ∈ ℬ` with defining
function `F` and every `λ > 0`, `δ_λ(B)` saturates the calibration bound:
`P_ℍ(δ_λ(B)) = ∫⁻_{δ_λ(B)} ENNReal.ofReal (div_ℍ(U_B))`. -/
theorem horizPerim_symmDilation_eq_lintegral_horizDiv_calibField
    {B : Set (ℝ × ℝ × ℝ)} {δ H₀ : ℝ} (hB : IsClassB B δ H₀)
    {F : ℝ × ℝ × ℝ → ℝ} (hSt : IsStrictlyParabolicStarshaped B F)
    (hF2 : ContDiffOn ℝ 2 F {p | p.1 ^ 2 + p.2.1 ^ 2 ≠ 0})
    (hcurv : ∀ p ∈ frontier B, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 →
      horizGrad F p ≠ 0 ∧ δ ≤ levelSetHorizMeanCurv F p ∧ levelSetHorizMeanCurv F p ≤ H₀)
    {r : ℝ} (hr : 0 < r) :
    horizPerim (symmDilation r '' B) univ =
      ∫⁻ p in symmDilation r '' B, ENNReal.ofReal (horizDiv (calibField B F) p) ∂volume := by
  have hδ0 : 0 ≤ δ := hB.1
  have hgrad : ∀ p ∈ frontier B, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 → horizGrad F p ≠ 0 :=
    fun p hp hne ↦ (hcurv p hp hne).1
  have hU_cd := contDiffOn_calibField hSt hF2 hgrad
  have hU_norm : ∀ p, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 → horizNorm (calibField B F p) ≤ 1 :=
    fun p hp ↦ (horizNorm_calibField hSt hgrad hp).le
  have hU_div : ∀ p, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 → 0 ≤ horizDiv (calibField B F) p :=
    fun p hp ↦ (div_nonneg hδ0 (starGauge_nonneg hSt p)).trans
      (horizDiv_calibField_bounds hSt hF2 hcurv hp).1
  have hBr : IsClassB (symmDilation r '' B) (δ / r) (H₀ / r) := hB.symmDilation hr
  have hBr_cacc : IsCaccioppoliSet (symmDilation r '' B) := hBr.isCaccioppoliSet
  refine le_antisymm ?_ (lintegral_horizDiv_le_horizPerim hU_cd hU_norm hU_div
    hBr_cacc.1 hBr_cacc.2.1)
  rcases hBr with ⟨_, _, R', f', _, hR', hBr_eq, hf'_cont, hf'_pos, hf'_R', hf'_cd2, hint_f', _⟩
  have hBr_bdd : Bornology.IsBounded (symmDilation r '' B) := by
    rw [hBr_eq]; exact isBounded_axialDomain hR' hf'_cont
  have hdiv_int : IntegrableOn (horizDiv (calibField B F)) (symmDilation r '' B) volume :=
    integrableOn_horizDiv_calibField hδ0 hSt hF2 hcurv hBr_bdd
  have hdiv_nn : 0 ≤ᵐ[volume.restrict (symmDilation r '' B)] horizDiv (calibField B F) :=
    (ae_restrict_of_ae ae_offZAxis).mono fun p hp ↦ hU_div p hp
  rw [← ofReal_integral_eq_lintegral_ofReal hdiv_int hdiv_nn,
    hBr_eq, horizPerim_axialDomain hR' hf'_cont hf'_pos hf'_R' (hf'_cd2.of_le (by decide)) hint_f']
  refine ENNReal.ofReal_le_ofReal ?_
  have hK_cl : IsCompact (closure (axialDomain R' f')) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (hBr_eq ▸ hBr_bdd).closure
  obtain ⟨ψ, hψ_top, hψ_rng, hψ_one, hψ_supp, _⟩ :=
    hK_cl.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (subset_univ _)
  have hψ1 : ContDiff ℝ 1 ψ := hψ_top.of_le (by simp)
  let ε : ℕ → ℝ := fun n ↦ min R' 1 / ((n : ℝ) + 4)
  have hε0 : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_half : ∀ n, ε n ≤ 1 / 4 := fun n ↦ by
    have : min R' 1 ≤ 1 := min_le_right R' 1
    dsimp [ε]; rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let χ : ℕ → ℝ × ℝ × ℝ → ℝ := fun n p ↦
    Real.smoothTransition ((p.1 ^ 2 + p.2.1 ^ 2 - (ε n) ^ 4) / ((ε n) ^ 2 - (ε n) ^ 4))
  have hden_pos : ∀ n, 0 < (ε n) ^ 2 - (ε n) ^ 4 := fun n ↦ by
    have h1 := hε0 n; have h2 := hε_half n
    nlinarith [sq_pos_of_pos h1, show (ε n) ^ 2 ≤ 1 / 16 by nlinarith]
  have hχ_cd : ∀ n, ContDiff ℝ 1 (χ n) := fun n ↦
    (Real.smoothTransition.contDiff (n := 1)).comp (by fun_prop)
  have hχ_rng : ∀ n p, 0 ≤ χ n p ∧ χ n p ≤ 1 := fun n p ↦
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hχ_zero : ∀ n (p : ℝ × ℝ × ℝ), p.1 ^ 2 + p.2.1 ^ 2 = 0 → ∀ᶠ q in 𝓝 p, χ n q = 0 :=
    fun n p hp ↦ by
      filter_upwards [(isOpen_lt (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ ↦ q.1 ^ 2 + q.2.1 ^ 2)
        continuous_const).mem_nhds (show p.1 ^ 2 + p.2.1 ^ 2 < (ε n) ^ 4 by
          rw [hp]; exact pow_pos (hε0 n) 4)] with q hq
      exact Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq.le) (hden_pos n).le)
  let U := calibField B F
  let Φ : ℕ → ℝ × ℝ × ℝ → ℝ × ℝ := fun n p ↦ (ψ p * χ n p) • U p
  have hΦ_test : ∀ n, IsHorizTestField univ (Φ n) := fun n ↦ by
    refine ⟨contDiff_iff_contDiffAt.mpr fun p ↦ ?_, ?_, subset_univ _, fun p ↦ ?_⟩
    · by_cases hp : p.1 ^ 2 + p.2.1 ^ 2 ≠ 0
      · exact ((hψ1.contDiffAt).mul (hχ_cd n).contDiffAt).smul
          (hU_cd.contDiffAt (isOpen_offZAxis.mem_nhds hp))
      · exact (contDiffAt_const (c := (0 : ℝ × ℝ))).congr_of_eventuallyEq
          ((hχ_zero n p (not_ne_iff.mp hp)).mono fun q hq ↦ by simp [Φ, hq])
    · exact hψ_supp.mul_right.smul_right
    · rw [horizNorm_smul]
      by_cases hp : p.1 ^ 2 + p.2.1 ^ 2 ≠ 0
      · have h1 := hψ_rng ⟨p, rfl⟩; have h2 := hχ_rng n p
        rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
        exact (mul_le_mul ((mul_le_of_le_one_right h1.1 h2.2).trans h1.2) (hU_norm p hp)
          (horizNorm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      · have h0 : χ n p = 0 := (hχ_zero n p (not_ne_iff.mp hp)).self_of_nhds
        simp [h0]
  let D' : Set (ℝ × ℝ) := {q | q.1 ^ 2 + q.2 ^ 2 < R' ^ 2}
  have hD'_open : IsOpen D' := isOpen_lt (by fun_prop) continuous_const
  let dom : ℝ × ℝ → ℝ := fun q ↦
    2 * √((deriv f' √(q.1 ^ 2 + q.2 ^ 2)) ^ 2 + (q.1 ^ 2 + q.2 ^ 2) / 4)
  have hdom_int : IntegrableOn dom D' volume := by
    have hD'_meas := hD'_open.measurableSet
    have hsq_c : Continuous (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2) := by fun_prop
    let Dpos : Set (ℝ × ℝ) := {q | 0 < q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 < R' ^ 2}
    have hc_dom : ContinuousOn dom Dpos :=
      continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
        ((((hf'_cd2.of_le (by decide)).continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).comp
          (by fun_prop : ContinuousOn (fun q : ℝ × ℝ ↦ √(q.1 ^ 2 + q.2 ^ 2)) Dpos)
          fun q hq ↦ ⟨Real.sqrt_pos.mpr hq.1, (Real.sqrt_lt' hR').mpr hq.2⟩).pow 2 |>.add
          (hsq_c.continuousOn.div_const 4)))
    have hmeas_dom : AEStronglyMeasurable dom (volume.restrict D') := by
      have hnull0 : volume {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 = 0} = 0 := by
        rw [show {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 = 0} = ({0} : Set ℝ) ×ˢ ({0} : Set ℝ) by
          ext ⟨x, y⟩; simp only [mem_ofPred_eq, mem_prod, mem_singleton_iff]
          exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨hx, hy⟩ ↦ by simp [hx, hy]⟩,
          Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
      have hae_set : Dpos =ᵐ[volume] D' :=
        eventually_of_mem (compl_mem_ae_iff.mpr hnull0) fun q hq ↦
          ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_ne (by positivity) (Ne.symm (by simpa using hq)), h⟩⟩
      rw [← Measure.restrict_congr_set hae_set]
      exact hc_dom.aestronglyMeasurable (isOpen_Ioo.preimage hsq_c).measurableSet
    refine ⟨hmeas_dom, ?_⟩
    rw [HasFiniteIntegral, ← lintegral_indicator hD'_meas, ← lintegral_comp_polarCoord_symm]
    have hpol : EqOn (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 •
          D'.indicator (fun q ↦ ‖dom q‖ₑ) (polarCoord.symm p))
        (Set.indicator (Ioo 0 R' ×ˢ Ioo (-π) π)
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (2 * p.1 * √(deriv f' p.1 ^ 2 + p.1 ^ 2 / 4))))
        polarCoord.target := fun ⟨t, θ⟩ hp ↦ by
      have hsq : (polarCoord.symm (t, θ)).1 ^ 2 + (polarCoord.symm (t, θ)).2 ^ 2 = t ^ 2 := by
        simp only [polarCoord_symm_apply]; nlinarith [Real.sin_sq_add_cos_sq θ]
      by_cases ht : t < R'
      · have hmD : polarCoord.symm (t, θ) ∈ D' := by
          change (polarCoord.symm (t, θ)).1 ^ 2 + (polarCoord.symm (t, θ)).2 ^ 2 < R' ^ 2
          rw [hsq]; exact pow_lt_pow_left₀ ht hp.1.le two_ne_zero
        have hmI : (t, θ) ∈ Ioo 0 R' ×ˢ Ioo (-π) π := ⟨⟨hp.1, ht⟩, hp.2⟩
        dsimp only
        rw [indicator_of_mem hmD, indicator_of_mem hmI, smul_eq_mul,
          Real.eNorm_eq_ofReal (by dsimp [dom]; positivity), ← ENNReal.ofReal_mul hp.1.le]
        congr 1; dsimp [dom]; rw [hsq, Real.sqrt_sq hp.1.le]; ring
      · have hnmD : polarCoord.symm (t, θ) ∉ D' := fun h ↦ by
          change (polarCoord.symm (t, θ)).1 ^ 2 + (polarCoord.symm (t, θ)).2 ^ 2 < R' ^ 2 at h
          rw [hsq] at h
          exact not_lt.mpr (pow_le_pow_left₀ hR'.le (not_lt.mp ht) 2) h
        have hnmI : (t, θ) ∉ Ioo 0 R' ×ˢ Ioo (-π) π := fun h ↦ ht h.1.2
        dsimp only
        rw [indicator_of_notMem hnmD, indicator_of_notMem hnmI, smul_zero]
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpol,
      lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      Measure.restrict_restrict (measurableSet_Ioo.prod measurableSet_Ioo),
      polarCoord_target, inter_eq_left.mpr (Set.prod_mono Ioo_subset_Ioi_self Subset.rfl),
      Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hmeas_int : Measurable (fun t : ℝ ↦ 2 * t * √(deriv f' t ^ 2 + t ^ 2 / 4)) := by fun_prop
    rw [lintegral_prod (f := fun p : ℝ × ℝ ↦
        ENNReal.ofReal (2 * p.1 * √(deriv f' p.1 ^ 2 + p.1 ^ 2 / 4)))
        (hmeas_int.comp continuous_fst.measurable).ennreal_ofReal.aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    have hnn_int : 0 ≤ᵐ[volume.restrict (Ioo 0 R')]
        fun t ↦ 2 * t * √(deriv f' t ^ 2 + t ^ 2 / 4) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact mul_nonneg (mul_nonneg zero_le_two ht.1.le) (Real.sqrt_nonneg _)
    have hint_2 : IntegrableOn (fun t ↦ 2 * t * √(deriv f' t ^ 2 + t ^ 2 / 4)) (Ioo 0 R') volume :=
      IntegrableOn.congr_fun (hint_f'.const_mul 2) (fun t _ ↦ by ring) measurableSet_Ioo
    rw [lintegral_mul_const _ hmeas_int.ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal hint_2 hnn_int]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hF_r_diff : DifferentiableOn ℝ (F ∘ symmDilation r⁻¹) {p | p.1 ^ 2 + p.2.1 ^ 2 ≠ 0} :=
    (hF2.comp ((dilCLM r⁻¹).contDiff.contDiffOn) fun p hp ↦ by
      rw [mem_ofPred_eq] at hp ⊢
      exact mem_offZAxis_symmDilation (inv_ne_zero hr.ne') hp).differentiableOn (by decide)
  have hBeq_r : axialDomain R' f' = {p | (F ∘ symmDilation r⁻¹) p < 0} := by
    rw [← hBr_eq]; ext q
    simp only [mem_image, mem_ofPred_eq, Function.comp_apply]
    refine ⟨?_, fun hq ↦ ⟨symmDilation r⁻¹ q, by rw [hSt.2.2.2.1]; exact hq,
      symmDilation_inv_cancel hr.ne' q⟩⟩
    rintro ⟨p, hp, rfl⟩; rw [inv_symmDilation_cancel hr.ne']; rw [hSt.2.2.2.1] at hp; exact hp
  have hpair_eq : ∀ n (q : ℝ × ℝ), q ∈ D' → q.1 ^ 2 + q.2 ^ 2 ≠ 0 →
      (((Φ n (q.1, q.2, f' √(q.1 ^ 2 + q.2 ^ 2))).1 * (axialUpperGrad f' q).1 +
          (Φ n (q.1, q.2, f' √(q.1 ^ 2 + q.2 ^ 2))).2 * (axialUpperGrad f' q).2) +
        ((Φ n (q.1, q.2, -f' √(q.1 ^ 2 + q.2 ^ 2))).1 * (axialLowerGrad f' q).1 +
          (Φ n (q.1, q.2, -f' √(q.1 ^ 2 + q.2 ^ 2))).2 * (axialLowerGrad f' q).2)) =
      χ n (q.1, q.2, 0) * dom q := fun n q hqD hq0 ↦ by
    have hrad0 : 0 < √(q.1 ^ 2 + q.2 ^ 2) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hq0))
    have hradR' : √(q.1 ^ 2 + q.2 ^ 2) < R' := (Real.sqrt_lt' hR').mpr hqD
    have hpt_U : ∀ s : ℝ, s = 1 ∨ s = -1 →
        ψ (q.1, q.2, s * f' √(q.1 ^ 2 + q.2 ^ 2)) = 1 ∧
        χ n (q.1, q.2, s * f' √(q.1 ^ 2 + q.2 ^ 2)) = χ n (q.1, q.2, 0) ∧
        U (q.1, q.2, s * f' √(q.1 ^ 2 + q.2 ^ 2)) =
          (horizNorm (if s = 1 then axialUpperGrad f' q else axialLowerGrad f' q))⁻¹ •
            (if s = 1 then axialUpperGrad f' q else axialLowerGrad f' q) := by
      intro s hs
      let pt : ℝ × ℝ × ℝ := (q.1, q.2, s * f' √(q.1 ^ 2 + q.2 ^ 2))
      have hpt_ne : pt.1 ^ 2 + pt.2.1 ^ 2 ≠ 0 := hq0
      have hpt_pos : 0 < √(pt.1 ^ 2 + pt.2.1 ^ 2) := hrad0
      have hpt_lt : √(pt.1 ^ 2 + pt.2.1 ^ 2) < R' := hradR'
      have hpt_fr : pt ∈ frontier (axialDomain R' f') := by
        rw [(isOpen_axialDomain hR' hf'_cont).frontier_eq, Set.mem_sdiff, mem_axialDomain_iff]
        have hf_p := hf'_pos _ ⟨Real.sqrt_nonneg _, hradR'⟩
        have habs : |s * f' √(q.1 ^ 2 + q.2 ^ 2)| = f' √(q.1 ^ 2 + q.2 ^ 2) := by
          rcases hs with rfl | rfl <;> simpa using abs_of_pos hf_p
        refine ⟨mem_closure_iff_seq_limit.mpr ⟨fun k : ℕ ↦
          (q.1, q.2, (1 - 1 / ((k : ℝ) + 2)) * (s * f' √(q.1 ^ 2 + q.2 ^ 2))), fun k ↦ ?_, ?_⟩,
          fun h ↦ lt_irrefl (f' √(q.1 ^ 2 + q.2 ^ 2)) (by simpa [pt, habs] using h.2)⟩
        · rw [mem_axialDomain_iff]; refine ⟨hqD, ?_⟩
          have ht0 : 0 < 1 - 1 / ((k : ℝ) + 2) :=
            sub_pos.mpr ((div_lt_one (by positivity)).mpr
              (by linarith [Nat.cast_nonneg (α := ℝ) k]))
          have ht1 : 1 - 1 / ((k : ℝ) + 2) < 1 := by
            linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
          rw [abs_mul, abs_of_pos ht0, habs]; nlinarith
        · have htlim : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
            have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
              (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
                fun k ↦ by simp [Nat.cast_add]; ring
            simpa using tendsto_const_nhds.sub hinv
          exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
            (by simpa using htlim.mul_const (s * f' √(q.1 ^ 2 + q.2 ^ 2))))
      have hψ_pt : ψ pt = 1 := (hψ_one pt (frontier_subset_closure hpt_fr)).self_of_nhds
      have hχ_pt : χ n pt = χ n (q.1, q.2, 0) := rfl
      have hsg_pt : starGauge B pt = r := by
        rw [starGauge_eq_iff_mem_frontier hSt hr]
        have hfrB : symmDilation r⁻¹ pt ∈ frontier B := by
          let hhom : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) :=
            { toFun := symmDilation r⁻¹, invFun := symmDilation r
              left_inv := symmDilation_inv_cancel hr.ne'
              right_inv := inv_symmDilation_cancel hr.ne'
              continuous_toFun := (dilCLM r⁻¹).continuous
              continuous_invFun := (dilCLM r).continuous }
          change ⇑hhom pt ∈ frontier B
          have hmem_fr : pt ∈ frontier (⇑hhom.symm '' B) := hBr_eq ▸ hpt_fr
          rw [← hhom.symm.image_frontier] at hmem_fr
          rcases hmem_fr with ⟨w, hw, hwpt⟩
          have : ⇑hhom pt = w := by rw [← hwpt]; exact hhom.apply_symm_apply w
          rwa [this]
        simpa [symmDilation_def] using hfrB
      have hU_pt : U pt = levelSetHorizNormal (F ∘ symmDilation r⁻¹) pt := by
        have hw_ne := mem_offZAxis_symmDilation (inv_ne_zero hr.ne') hpt_ne
        have hFd := (hF2.contDiffAt (isOpen_offZAxis.mem_nhds hw_ne)).differentiableAt (by decide)
        dsimp only [U]; rw [calibField_def, hsg_pt]
        exact (levelSetHorizNormal_comp_symmDilation (inv_pos.mpr hr) hFd).symm
      have hFr_diff : DifferentiableAt ℝ (F ∘ symmDilation r⁻¹) pt :=
        hF_r_diff.differentiableAt (isOpen_offZAxis.mem_nhds hpt_ne)
      have hFr_grad : horizGrad (F ∘ symmDilation r⁻¹) pt ≠ 0 := by
        have hwFr : symmDilation r⁻¹ pt ∈ frontier B := by
          simpa [symmDilation_def] using (starGauge_eq_iff_mem_frontier hSt hr).mp hsg_pt
        have hw_ne := mem_offZAxis_symmDilation (inv_ne_zero hr.ne') hpt_ne
        have hFd := (hF2.contDiffAt (isOpen_offZAxis.mem_nhds hw_ne)).differentiableAt (by decide)
        have hgeq : horizGrad (F ∘ symmDilation r⁻¹) pt = r⁻¹ • horizGrad F (symmDilation r⁻¹ pt) :=
          Prod.ext (derivX_comp_symmDilation r⁻¹ pt hFd) (derivY_comp_symmDilation r⁻¹ pt hFd)
        rw [hgeq]; exact smul_ne_zero (inv_ne_zero hr.ne') (hgrad _ hwFr hw_ne)
      have hU_ax := levelSetHorizNormal_eq_axialGrad hf'_pos hf'_cd2 hs hpt_pos hpt_lt rfl
        hFr_diff hFr_grad (Eventually.of_forall fun y ↦ by rw [hBeq_r]; rfl)
      exact ⟨hψ_pt, hχ_pt, hU_pt.trans hU_ax⟩
    obtain ⟨hψ1p, hχ1p, hU1⟩ := hpt_U 1 (Or.inl rfl)
    obtain ⟨hψ2p, hχ2p, hU2⟩ := hpt_U (-1) (Or.inr rfl)
    simp only [one_mul, ↓reduceIte] at hψ1p hχ1p hU1
    have hneg1_ne : (-1 : ℝ) ≠ 1 := by norm_num
    simp only [neg_one_mul, hneg1_ne, ↓reduceIte] at hψ2p hχ2p hU2
    have hnorm1 := horizNorm_axialUpperGrad (f := f') hq0
    have hnorm2 := horizNorm_axialLowerGrad (f := f') hq0
    have hpos_v : 0 < √((deriv f' √(q.1 ^ 2 + q.2 ^ 2)) ^ 2 + (q.1 ^ 2 + q.2 ^ 2) / 4) :=
      Real.sqrt_pos.mpr (by positivity)
    have hdot1 : (U (q.1, q.2, f' √(q.1 ^ 2 + q.2 ^ 2))).1 * (axialUpperGrad f' q).1 +
        (U (q.1, q.2, f' √(q.1 ^ 2 + q.2 ^ 2))).2 * (axialUpperGrad f' q).2 =
        √((deriv f' √(q.1 ^ 2 + q.2 ^ 2)) ^ 2 + (q.1 ^ 2 + q.2 ^ 2) / 4) := by
      let w := axialUpperGrad f' q
      rw [hU1, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
        show (horizNorm w)⁻¹ * w.1 * w.1 + (horizNorm w)⁻¹ * w.2 * w.2 =
          (horizNorm w)⁻¹ * (w.1 ^ 2 + w.2 ^ 2) by ring,
        ← horizNorm_sq, hnorm1, inv_mul_eq_div, sq, mul_div_cancel_right₀ _ hpos_v.ne']
    have hdot2 : (U (q.1, q.2, -f' √(q.1 ^ 2 + q.2 ^ 2))).1 * (axialLowerGrad f' q).1 +
        (U (q.1, q.2, -f' √(q.1 ^ 2 + q.2 ^ 2))).2 * (axialLowerGrad f' q).2 =
        √((deriv f' √(q.1 ^ 2 + q.2 ^ 2)) ^ 2 + (q.1 ^ 2 + q.2 ^ 2) / 4) := by
      let w := axialLowerGrad f' q
      rw [hU2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
        show (horizNorm w)⁻¹ * w.1 * w.1 + (horizNorm w)⁻¹ * w.2 * w.2 =
          (horizNorm w)⁻¹ * (w.1 ^ 2 + w.2 ^ 2) by ring,
        ← horizNorm_sq, hnorm2, inv_mul_eq_div, sq, mul_div_cancel_right₀ _ hpos_v.ne']
    simp only [Φ, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hψ1p, hχ1p, hψ2p, hχ2p, one_mul]
    calc (χ n (q.1, q.2, 0) * (U (q.1, q.2, f' √(q.1 ^ 2 + q.2 ^ 2))).1 * (axialUpperGrad f' q).1 +
          χ n (q.1, q.2, 0) * (U (q.1, q.2, f' √(q.1 ^ 2 + q.2 ^ 2))).2 * (axialUpperGrad f' q).2) +
         (χ n (q.1, q.2, 0) * (U (q.1, q.2, -f' √(q.1 ^ 2 + q.2 ^ 2))).1 * (axialLowerGrad f' q).1 +
          χ n (q.1, q.2, 0) * (U (q.1, q.2, -f' √(q.1 ^ 2 + q.2 ^ 2))).2 * (axialLowerGrad f' q).2)
        = χ n (q.1, q.2, 0) *
            (((U (q.1, q.2, f' √(q.1 ^ 2 + q.2 ^ 2))).1 * (axialUpperGrad f' q).1 +
              (U (q.1, q.2, f' √(q.1 ^ 2 + q.2 ^ 2))).2 * (axialUpperGrad f' q).2) +
             ((U (q.1, q.2, -f' √(q.1 ^ 2 + q.2 ^ 2))).1 * (axialLowerGrad f' q).1 +
              (U (q.1, q.2, -f' √(q.1 ^ 2 + q.2 ^ 2))).2 * (axialLowerGrad f' q).2)) := by ring
      _ = χ n (q.1, q.2, 0) * dom q := by rw [hdot1, hdot2]; dsimp [dom]; ring
  have hsurf_eq : ∫ t in Ioo 0 R', 4 * π * t * √(deriv f' t ^ 2 + t ^ 2 / 4) ∂volume =
      ∫ q in D', dom q ∂volume := by
    rw [← integral_indicator hD'_open.measurableSet, ← integral_comp_polarCoord_symm]
    have hpol : EqOn (fun p : ℝ × ℝ ↦ p.1 • D'.indicator dom (polarCoord.symm p))
        (Set.indicator (Ioo 0 R' ×ˢ Ioo (-π) π)
          (fun p : ℝ × ℝ ↦ 2 * p.1 * √(deriv f' p.1 ^ 2 + p.1 ^ 2 / 4)))
        polarCoord.target := fun ⟨t, θ⟩ hp ↦ by
      have hsq : (polarCoord.symm (t, θ)).1 ^ 2 + (polarCoord.symm (t, θ)).2 ^ 2 = t ^ 2 := by
        simp only [polarCoord_symm_apply]; nlinarith [Real.sin_sq_add_cos_sq θ]
      by_cases ht : t < R'
      · have hmD : polarCoord.symm (t, θ) ∈ D' := by
          change (polarCoord.symm (t, θ)).1 ^ 2 + (polarCoord.symm (t, θ)).2 ^ 2 < R' ^ 2
          rw [hsq]; exact pow_lt_pow_left₀ ht hp.1.le two_ne_zero
        have hmI : (t, θ) ∈ Ioo 0 R' ×ˢ Ioo (-π) π := ⟨⟨hp.1, ht⟩, hp.2⟩
        dsimp only
        rw [indicator_of_mem hmD, indicator_of_mem hmI, smul_eq_mul]
        dsimp [dom]; rw [hsq, Real.sqrt_sq hp.1.le]; ring
      · have hnmD : polarCoord.symm (t, θ) ∉ D' := fun h ↦ by
          change (polarCoord.symm (t, θ)).1 ^ 2 + (polarCoord.symm (t, θ)).2 ^ 2 < R' ^ 2 at h
          rw [hsq] at h
          exact not_lt.mpr (pow_le_pow_left₀ hR'.le (not_lt.mp ht) 2) h
        have hnmI : (t, θ) ∉ Ioo 0 R' ×ˢ Ioo (-π) π := fun h ↦ ht h.1.2
        dsimp only
        rw [indicator_of_notMem hnmD, indicator_of_notMem hnmI, smul_zero]
    rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpol,
      setIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), polarCoord_target,
      inter_eq_right.mpr (Set.prod_mono Ioo_subset_Ioi_self Subset.rfl),
      Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hmul_one : (fun p : ℝ × ℝ ↦ 2 * p.1 * √(deriv f' p.1 ^ 2 + p.1 ^ 2 / 4)) =
        fun p : ℝ × ℝ ↦ (2 * p.1 * √(deriv f' p.1 ^ 2 + p.1 ^ 2 / 4)) * (1 : ℝ) :=
      funext fun _ ↦ (mul_one _).symm
    rw [hmul_one, integral_prod_mul (f := fun t : ℝ ↦ 2 * t * √(deriv f' t ^ 2 + t ^ 2 / 4))
        (g := fun _ : ℝ ↦ (1 : ℝ)),
      setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos] : 0 ≤ π - -π), smul_eq_mul, mul_one,
      ← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by ring
  have hae_D' : ∀ᵐ q : ℝ × ℝ ∂volume.restrict D', q.1 ^ 2 + q.2 ^ 2 ≠ 0 := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff, show {q : ℝ × ℝ | ¬ q.1 ^ 2 + q.2 ^ 2 ≠ 0} = ({0} : Set ℝ) ×ˢ ({0} : Set ℝ) by
      ext ⟨x, y⟩; simp only [mem_ofPred_eq, not_ne_iff, mem_prod, mem_singleton_iff]
      exact ⟨fun h ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨hx, hy⟩ ↦ by simp [hx, hy]⟩,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hLHS_lim : Tendsto (fun n ↦ ∫ p in axialDomain R' f', horizDiv (Φ n) p ∂volume)
      atTop (𝓝 (∫ q in D', dom q ∂volume)) := by
    have heq_int : ∀ n, ∫ p in axialDomain R' f', horizDiv (Φ n) p ∂volume =
        ∫ q in D', χ n (q.1, q.2, 0) * dom q ∂volume := fun n ↦ by
      rw [integral_horizDiv_axialDomain hR' hf'_cont hf'_pos hf'_R' (hf'_cd2.of_le (by decide))
        hint_f' (hΦ_test n)]
      exact integral_congr_ae (((ae_restrict_mem hD'_open.measurableSet).and hae_D').mono
        fun q ⟨hqD, hq0⟩ ↦ hpair_eq n q hqD hq0)
    simp_rw [heq_int]
    refine tendsto_integral_of_dominated_convergence dom
      (fun n ↦ (((hχ_cd n).continuous.comp (by fun_prop : Continuous fun q : ℝ × ℝ ↦
        (q.1, q.2, (0 : ℝ)))).aestronglyMeasurable).mul hdom_int.aestronglyMeasurable)
      hdom_int (fun n ↦ Eventually.of_forall fun q ↦ ?_) ?_
    · have h1 := hχ_rng n (q.1, q.2, 0)
      have hdom_nn : 0 ≤ dom q := by dsimp [dom]; positivity
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg hdom_nn]
      exact mul_le_of_le_one_left hdom_nn h1.2
    · filter_upwards [hae_D'] with q hq0
      have hq_pos : 0 < q.1 ^ 2 + q.2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hq0)
      have hε_lim : Tendsto ε atTop (𝓝 0) := by
        simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 3)).const_mul (min R' 1) |>.congr fun n ↦ by
          dsimp [ε]; push_cast; ring_nf
      have hε2_lim : Tendsto (fun n ↦ (ε n) ^ 2) atTop (𝓝 0) := by simpa using hε_lim.pow 2
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hε2_lim.eventually (Iio_mem_nhds hq_pos)] with n (hn : (ε n) ^ 2 < _)
      have h1 : χ n (q.1, q.2, 0) = 1 := Real.smoothTransition.one_of_one_le
        (by rw [le_div_iff₀ (hden_pos n)]; dsimp only; linarith)
      rw [h1, one_mul]
  have hχ_int : ∀ n, IntegrableOn (fun p ↦ horizNorm (horizGrad (χ n) p))
      (axialDomain R' f') volume := fun n ↦ by
    have hc : Continuous (fun p ↦ horizNorm (horizGrad (χ n) p)) :=
      continuous_horizNorm.comp
        ((((hχ_cd n).continuous_fderiv one_ne_zero).clm_apply
          (by rw [funext vecX_def]; fun_prop : Continuous vecX)).prodMk
          (((hχ_cd n).continuous_fderiv one_ne_zero).clm_apply
            (by rw [funext vecY_def]; fun_prop : Continuous vecY)))
    exact hc.continuousOn.integrableOn_compact hK_cl |>.mono_set subset_closure
  have hRHS_lim : Tendsto (fun n ↦ ∫ p in axialDomain R' f', horizNorm (horizGrad (χ n) p) ∂volume)
      atTop (𝓝 0) := by
    obtain ⟨M, hM⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    obtain ⟨M_f, hM_f⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'_cont
    let Z₀ : ℝ := max M_f 0 + 1
    have hZ₀_pos : 0 < Z₀ := by dsimp [Z₀]; positivity
    have hgrad_bd : ∀ n p, horizNorm (horizGrad (χ n) p) ≤
        if p.1 ^ 2 + p.2.1 ^ 2 ≤ (ε n) ^ 2 then 4 * M / ε n else 0 := fun n p ↦ by
      let g₁ : ℝ → ℝ := fun u ↦
        Real.smoothTransition ((u - (ε n) ^ 4) / ((ε n) ^ 2 - (ε n) ^ 4))
      have hst := (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      have hg₁ : Differentiable ℝ g₁ := hst.comp (by fun_prop)
      have hquad : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ q.1 ^ 2 + q.2.1 ^ 2) p := by fun_prop
      have hfd := ((hg₁ (p.1 ^ 2 + p.2.1 ^ 2)).hasDerivAt.hasFDerivAt.comp p
        hquad.hasFDerivAt).fderiv
      have h1 := ((hasDerivAt_pow 2 p.1).hasFDerivAt.comp p
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt)
      have h2 := ((hasDerivAt_pow 2 p.2.1).hasFDerivAt.comp p
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt)
      have hsum := (h1.add h2).fderiv
      change fderiv ℝ (χ n) p = _ at hfd
      change fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ q.1 ^ 2 + q.2.1 ^ 2) p = _ at hsum
      have hgrad_eq : horizGrad (χ n) p = (2 * deriv g₁ (p.1 ^ 2 + p.2.1 ^ 2)) • (p.1, p.2.1) := by
        rw [horizGrad_def, derivX_def, derivY_def, hfd, hsum]
        ext <;> simp [vecX_def, vecY_def] <;> ring
      have hdg₁ : deriv g₁ (p.1 ^ 2 + p.2.1 ^ 2) =
          deriv Real.smoothTransition ((p.1 ^ 2 + p.2.1 ^ 2 - (ε n) ^ 4) /
            ((ε n) ^ 2 - (ε n) ^ 4)) / ((ε n) ^ 2 - (ε n) ^ 4) := by
        have ha : HasDerivAt (fun t : ℝ ↦ (t - (ε n) ^ 4) / ((ε n) ^ 2 - (ε n) ^ 4))
            (1 / ((ε n) ^ 2 - (ε n) ^ 4)) (p.1 ^ 2 + p.2.1 ^ 2) := by
          simpa using ((hasDerivAt_id (p.1 ^ 2 + p.2.1 ^ 2)).sub_const ((ε n) ^ 4)).div_const
            ((ε n) ^ 2 - (ε n) ^ 4)
        have hc := (hst _).hasDerivAt.comp (p.1 ^ 2 + p.2.1 ^ 2) ha
        rw [show g₁ = Real.smoothTransition ∘ fun t ↦ (t - (ε n) ^ 4) / ((ε n) ^ 2 - (ε n) ^ 4)
          from rfl, hc.deriv]; ring
      have hnorm_eq : horizNorm (horizGrad (χ n) p) =
          2 * |deriv Real.smoothTransition ((p.1 ^ 2 + p.2.1 ^ 2 - (ε n) ^ 4) /
            ((ε n) ^ 2 - (ε n) ^ 4))| / ((ε n) ^ 2 - (ε n) ^ 4) * √(p.1 ^ 2 + p.2.1 ^ 2) := by
        rw [hgrad_eq, horizNorm_smul, hdg₁, horizNorm_def, abs_mul, abs_div,
          abs_of_pos two_pos, abs_of_pos (hden_pos n)]; ring
      by_cases hr_le : p.1 ^ 2 + p.2.1 ^ 2 ≤ (ε n) ^ 2
      · simp only [hr_le, ↓reduceIte]; rw [hnorm_eq]
        have hrt : √(p.1 ^ 2 + p.2.1 ^ 2) ≤ ε n :=
          (Real.sqrt_le_sqrt hr_le).trans_eq (Real.sqrt_sq (hε0 n).le)
        have hdle : |deriv Real.smoothTransition ((p.1 ^ 2 + p.2.1 ^ 2 - (ε n) ^ 4) /
            ((ε n) ^ 2 - (ε n) ^ 4))| ≤ M := by
          simpa [Real.norm_eq_abs] using hM _
        have hden_ge : (1 / 2) * (ε n) ^ 2 ≤ (ε n) ^ 2 - (ε n) ^ 4 := by
          have h2 := hε_half n
          nlinarith [sq_nonneg (ε n), show (ε n) ^ 2 ≤ 1 / 2 by nlinarith [hε0 n]]
        calc 2 * |deriv Real.smoothTransition ((p.1 ^ 2 + p.2.1 ^ 2 - (ε n) ^ 4) /
              ((ε n) ^ 2 - (ε n) ^ 4))| / ((ε n) ^ 2 - (ε n) ^ 4) * √(p.1 ^ 2 + p.2.1 ^ 2)
            ≤ 2 * M / ((1 / 2) * (ε n) ^ 2) * ε n :=
              mul_le_mul (div_le_div₀ (by positivity) (by linarith) (by positivity) hden_ge)
                hrt (Real.sqrt_nonneg _) (by positivity)
          _ = 4 * M / ε n := by field_simp [(hε0 n).ne']; ring
      · simp only [hr_le, ↓reduceIte]; push Not at hr_le
        rw [hnorm_eq, Real.smoothTransition.deriv_of_one_lt
          (by rw [one_lt_div (hden_pos n)]; linarith)]; simp
    have hε_lim : Tendsto (fun n ↦ 32 * M * Z₀ * ε n) atTop (𝓝 0) := by
      have h0 : Tendsto ε atTop (𝓝 0) := by
        simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 3)).const_mul (min R' 1) |>.congr fun n ↦ by
          dsimp [ε]; push_cast; ring_nf
      simpa using h0.const_mul (32 * M * Z₀)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε_lim
      (fun _ ↦ integral_nonneg fun _ ↦ horizNorm_nonneg _) fun n ↦ ?_
    let S₁ : Set (ℝ × ℝ × ℝ) :=
      {p | p.1 ^ 2 + p.2.1 ^ 2 ≤ (ε n) ^ 2 ∧ |p.2.2| ≤ Z₀}
    have hS₁_meas : MeasurableSet S₁ :=
      (isClosed_le (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ ↦ p.1 ^ 2 + p.2.1 ^ 2)
        continuous_const).measurableSet.inter
      (isClosed_le (continuous_abs.comp (continuous_snd.comp continuous_snd))
        continuous_const).measurableSet
    have hS₁_sub : S₁ ⊆ Icc (-ε n) (ε n) ×ˢ (Icc (-ε n) (ε n) ×ˢ Icc (-Z₀) Z₀) := fun p hp ↦
      ⟨abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.2.1, hp.1]) (hε0 n).le),
       abs_le.mp (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1, hp.1]) (hε0 n).le),
       abs_le.mp hp.2⟩
    have hvol_S₁ : volume S₁ ≤ ENNReal.ofReal (8 * (ε n) ^ 2 * Z₀) := by
      refine (measure_mono hS₁_sub).trans ?_
      simp only [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      rw [← ENNReal.ofReal_mul (by linarith [hε0 n]),
        ← ENNReal.ofReal_mul (by linarith [hε0 n, hZ₀_pos])]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
    have hint_dom : IntegrableOn (S₁.indicator (fun _ ↦ 4 * M / ε n))
        (axialDomain R' f') volume :=
      (integrableOn_const (hBr_eq ▸ hBr_bdd).measure_lt_top.ne).indicator hS₁_meas
    have hmono := integral_mono_ae (hχ_int n) hint_dom
      ((ae_restrict_mem (isOpen_axialDomain hR' hf'_cont).measurableSet).mono fun p hp ↦ by
        have hfz : |p.2.2| ≤ Z₀ := by
          have hr_mem : √(p.1 ^ 2 + p.2.1 ^ 2) ∈ Icc 0 R' :=
            ⟨Real.sqrt_nonneg _, ((Real.sqrt_lt' hR').mpr hp.1).le⟩
          have hf_bd : f' √(p.1 ^ 2 + p.2.1 ^ 2) ≤ max M_f 0 :=
            ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM_f _ hr_mem)).trans
              (le_max_left _ _)
          exact hp.2.le.trans (hf_bd.trans (by dsimp [Z₀]; linarith))
        have hb := hgrad_bd n p
        by_cases hr_le : p.1 ^ 2 + p.2.1 ^ 2 ≤ (ε n) ^ 2
        · have hpS : p ∈ S₁ := ⟨hr_le, hfz⟩
          rw [indicator_of_mem hpS]; simpa [hr_le] using hb
        · have hpS : p ∉ S₁ := fun h ↦ hr_le h.1
          rw [indicator_of_notMem hpS]; simpa [hr_le] using hb)
    rw [integral_indicator hS₁_meas, setIntegral_const, smul_eq_mul, Measure.real] at hmono
    have hvol_le : (volume.restrict (axialDomain R' f') S₁).toReal ≤ 8 * (ε n) ^ 2 * Z₀ :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        ((by rw [Measure.restrict_apply hS₁_meas]; exact measure_mono inter_subset_left
          : volume.restrict (axialDomain R' f') S₁ ≤ volume S₁).trans hvol_S₁)).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    calc ∫ p in axialDomain R' f', horizNorm (horizGrad (χ n) p) ∂volume
        ≤ (volume.restrict (axialDomain R' f') S₁).toReal * (4 * M / ε n) := hmono
      _ ≤ (8 * (ε n) ^ 2 * Z₀) * (4 * M / ε n) :=
          mul_le_mul_of_nonneg_right hvol_le (by positivity)
      _ = 32 * M * Z₀ * ε n := by field_simp [(hε0 n).ne']; ring
  have hstep_le : ∀ n, ∫ p in axialDomain R' f', horizDiv (Φ n) p ∂volume ≤
      (∫ p in axialDomain R' f', horizDiv U p ∂volume) +
      (∫ p in axialDomain R' f', horizNorm (horizGrad (χ n) p) ∂volume) := fun n ↦ by
    have hΦ_int : IntegrableOn (horizDiv (Φ n)) (axialDomain R' f') volume :=
      (hΦ_test n).integrable_horizDiv.integrableOn
    have hU_int : IntegrableOn (horizDiv U) (axialDomain R' f') volume := hBr_eq ▸ hdiv_int
    rw [← integral_add hU_int (hχ_int n)]
    refine integral_mono_ae hΦ_int (hU_int.add (hχ_int n)) ?_
    filter_upwards [ae_restrict_mem (isOpen_axialDomain hR' hf'_cont).measurableSet,
      ae_restrict_of_ae ae_offZAxis] with p hpB hp0
    have hev_Φ : Φ n =ᶠ[𝓝 p] fun q ↦ χ n q • U q :=
      (hψ_one p (subset_closure hpB)).mono fun q hq ↦ by simp [Φ, hq]
    have h1 : DifferentiableAt ℝ (χ n) p := (hχ_cd n).differentiable one_ne_zero p
    have h2 : DifferentiableAt ℝ U p :=
      (hU_cd.contDiffAt (isOpen_offZAxis.mem_nhds hp0)).differentiableAt one_ne_zero
    have hcongr_div : horizDiv (Φ n) p = horizDiv (fun q ↦ χ n q • U q) p := by
      have ha : (fun q ↦ (Φ n q).1) =ᶠ[𝓝 p] fun q ↦ (χ n q • U q).1 :=
        hev_Φ.mono fun q hq ↦ congrArg Prod.fst hq
      have hb : (fun q ↦ (Φ n q).2) =ᶠ[𝓝 p] fun q ↦ (χ n q • U q).2 :=
        hev_Φ.mono fun q hq ↦ congrArg Prod.snd hq
      rw [horizDiv_def, horizDiv_def, derivX_def, derivX_def, derivY_def, derivY_def,
        ha.fderiv_eq, hb.fderiv_eq]
    rw [hcongr_div, horizDiv_smul h1 h2]
    have hU_nn : 0 ≤ horizDiv U p := hU_div p hp0
    have hχ_01 := hχ_rng n p
    have h1_bd : χ n p * horizDiv U p ≤ horizDiv U p :=
      mul_le_of_le_one_left hU_nn hχ_01.2
    have hcs : derivX (χ n) p * (U p).1 + derivY (χ n) p * (U p).2 ≤
        horizNorm (horizGrad (χ n) p) := by
      simpa [horizGrad_def] using (le_abs_self _).trans
        ((abs_inner_le_horizNorm (horizGrad (χ n) p) (U p)).trans
          (mul_le_of_le_one_right (horizNorm_nonneg _) (hU_norm p hp0)))
    linarith [h1_bd, hcs]
  have hlim_rhs : Tendsto (fun n ↦ (∫ p in axialDomain R' f', horizDiv U p ∂volume) +
      (∫ p in axialDomain R' f', horizNorm (horizGrad (χ n) p) ∂volume))
      atTop (𝓝 (∫ p in axialDomain R' f', horizDiv U p ∂volume)) := by
    simpa using (tendsto_const_nhds (x := ∫ p in axialDomain R' f', horizDiv U p ∂volume)).add
      hRHS_lim
  rw [hsurf_eq]
  exact le_of_tendsto_of_tendsto' hLHS_lim hlim_rhs hstep_le

end FoliatedCalibration

end Heisenberg
